import CODE.Leangrep.GrepRegex
import CODE.Leangrep.Printer
import CODE.Leangrep.Printer.IO
import CODE.Leangrep.Searcher.IO
import CODE.Leangrep.Cli.Wtr
import CODE.Leangrep.Core.Haystack

/-!
Port of `ripgrep/crates/core/search.rs`: the search worker, which ties the matcher, the
searcher and the printer together and searches one haystack at a time.

Deliberate differences from the Rust:

- `PatternMatcher` has one variant (PCRE2 is out of scope), so it is the Rust regex matcher.
- Rust's `Printer` writer parameter `W` is gone: a printer
  owns its `Output` (D-005), and the worker holds the `StandardStream` it hands the output to:
  `DrainSink` writes what the printer built after every event, as Rust's printer writes as it
  goes. A search that fails part way has written what it had drained by then.
- Left out with their skip-tier flags (SCOPE.md): the preprocessor (`--pre`, `--pre-glob`),
  decompression (`-z`), and so `CommandReaderBuilder`, `should_preprocess`,
  `search_preprocessor`, `should_decompress`, `search_decompress`.
- `search_path` and `search_reader` (the free functions) are one `searchWith`, which takes the
  search to run on the printer's sink; Rust repeats the same body per printer and reader.
- `search` returns the updated worker (Rust's `&mut self`), and errors as their message.
- The worker keeps the searcher's line buffer between searches (`lineBuffer`; in Rust it is
  inside the `Searcher`, see `Leangrep/Searcher.lean`).
- The matcher's cache (P17.6b, PR-12, A-22; Lean-specific, `Matcher.lean` header): Rust's
  `meta::Regex` keeps a pool of caches that every search of a thread shares. Here the worker
  holds two, `searcherCache` for the searcher's searches and `sinkCache` for the printer's sink
  (the `Sink` class has no way to pass one along), each made once by `Matcher.newCache` and
  kept from file to file. `searchWith` takes the worker apart first and hands both caches to
  the search by value, so that the search is each one's only owner (P12.3: a cache that
  another reference holds is copied on its first write); it never keeps the worker, a cache or
  the sink across the search. A search that fails returns no cache, so the worker it returns
  then has new ones from the same matcher: the next file starts with empty tables, nothing
  else changes.
- `search` returns the worker beside its outcome, and never throws what the search raises: a
  write error is `Except.error` in the outcome, as Rust matches on the error `search` returns.
  The driver keeps no reference to the worker across the call, so the search owns it, and a
  failed file leaves it a usable worker (with the printer as it was before the file, as when
  the driver kept the old worker).
- One copy of the search for each printer's sink (P18.2b): `search` hands `searchWith` the
  definitions `searchPathOn` and `searchStdinOn`, not a `fun`, and `searchWith` and
  `DrainSink.step` are `@[inline]`. The compiler then specialises the searcher for the standard,
  the summary and the JSON sink, and a sink event is a direct call, not a call through the
  `Sink` instance's closure. `LeangrepProofs/Core/Search.lean` proves each definition equal to
  the `fun` it replaced.
-/
namespace Leangrep.Core

/-- `PatternMatcher`: only `RustRegex`. -/
abbrev PatternMatcher := GrepRegex.RegexMatcher

/-- `Printer`: the printer for the search mode. -/
inductive Printer where
  | standard (p : Leangrep.Printer.Standard)
  | summary (p : Leangrep.Printer.Summary)
  | json (p : Leangrep.Printer.JSON)
  deriving Inhabited

/-- `Config` of the search worker (binary detection only; see the module header). -/
structure SearchWorkerConfig where
  binaryImplicit : Searcher.BinaryDetection := .none
  binaryExplicit : Searcher.BinaryDetection := .none
  deriving Inhabited

/-- `SearchWorkerBuilder` (its setters are field updates of `config`). -/
structure SearchWorkerBuilder where
  config : SearchWorkerConfig := {}

/-- `SearchResult`. -/
structure SearchResult where
  hasMatch : Bool := false
  /-- The statistics of this one search, if the printer keeps them (`--stats`). -/
  stats : Option Leangrep.Printer.Stats := none
  deriving Inhabited

/-- What `PatternMatcher`'s searches keep between calls (`Matcher.newCache`). -/
abbrev PatternCache := GrepRegex.RegexCache

/-- A new cache for the matcher. Every call must make an object of its own: the compiler merges
two calls with the same argument into one (common subexpression elimination), and two holders of
one cache copy it at the first write. `never_extract` stops that. -/
@[never_extract, noinline] def newCache (matcher : PatternMatcher) : PatternCache :=
  Matcher.newCache matcher

/-- `SearchWorker`. -/
structure SearchWorker where
  config : SearchWorkerConfig
  matcher : PatternMatcher
  searcher : Searcher
  /-- The cache of the searcher's searches, from `matcher`, kept from file to file. -/
  searcherCache : PatternCache
  /-- The cache of the printer's sink's own searches, from `matcher`: another value. -/
  sinkCache : PatternCache
  /-- Rust's `Searcher.line_buffer`: it keeps the size one search grew it to for the next. -/
  lineBuffer : Searcher.LineBuffer
  printer : Printer
  wtr : Cli.StandardStream

/-- `SearchWorkerBuilder::build`. -/
def SearchWorkerBuilder.build (self : SearchWorkerBuilder) (matcher : PatternMatcher)
    (searcher : Searcher) (printer : Printer) (wtr : Cli.StandardStream) : SearchWorker :=
  -- Two calls, so two caches: one value used twice would be shared, and copied when written.
  { config := self.config, matcher, searcher, searcherCache := newCache matcher,
    sinkCache := newCache matcher, lineBuffer := searcher.config.lineBuffer, printer, wtr }

namespace SearchWorker

/-- Rust's printer writes into stdout as each event happens. Ours builds the bytes in its own
`Output` (D-005), so this wraps a printer's sink: after every event it takes what the printer
has built (`take`) and writes it to stdout (`write`). Counts and the rest of the printer's
state stay in `inner`. A write error is an `IO` error thrown out of the search, where Rust's is
the error `search` returns. -/
structure DrainSink (S : Type) where
  inner : S
  take : S → ByteArray × S
  write : ByteArray → IO Unit

namespace DrainSink

/-- Run the event on the inner sink, then write the output it made. The caller has taken the
sink apart, so the event is the inner sink's only user (and its cache's: see the header). -/
@[inline]
private def step {S : Type} (take : S → ByteArray × S) (write : ByteArray → IO Unit)
    (ev : IO (Except Searcher.SinkError (Bool × S))) :
    IO (Except Searcher.SinkError (Bool × DrainSink S)) := do
  match ← ev with
  | .error e => return .error e
  | .ok (more, inner) =>
    let (bytes, inner) := take inner
    unless bytes.isEmpty do write bytes
    return .ok (more, { inner, take, write })

instance {S : Type} [Searcher.Sink S IO] : Searcher.Sink (DrainSink S) IO where
  matched s searcher mat :=
    match s with | { inner, take, write } => step take write (Searcher.Sink.matched inner searcher mat)
  context s searcher ctx :=
    match s with | { inner, take, write } => step take write (Searcher.Sink.context inner searcher ctx)
  contextBreak s searcher :=
    match s with | { inner, take, write } => step take write (Searcher.Sink.contextBreak inner searcher)
  binaryData s searcher off :=
    match s with
    | { inner, take, write } => step take write (Searcher.Sink.binaryData inner searcher off)
  begin s searcher :=
    match s with | { inner, take, write } => step take write (Searcher.Sink.begin inner searcher)
  -- A run is one event: one take and one write (PLAN.md Phase 21, step 2, P21.6).
  matchedRun s searcher mat :=
    match s with
    | { inner, take, write } => do
      match ← Searcher.Sink.matchedRun inner searcher mat with
      | .error e => return .error e
      | .ok (more, e, inner) =>
        let (bytes, inner) := take inner
        unless bytes.isEmpty do write bytes
        return .ok (more, e, { inner, take, write })
  mayQuit s searcher := Searcher.Sink.mayQuit (m := IO) s.inner searcher
  finish s searcher fin :=
    match s with
    | { inner, take, write } => do
      match ← Searcher.Sink.finish inner searcher fin with
      | .error e => return .error e
      | .ok inner =>
        let (bytes, inner) := take inner
        unless bytes.isEmpty do write bytes
        return .ok { inner, take, write }

end DrainSink

/-- What one search came to: an `IO` error (a write error, say), the search's own error message,
or its result. -/
abbrev SearchOutcome := Except IO.Error (Except String SearchResult)

/-- `search_path` / `search_reader`: run `run` on the printer's sink for `path`, writing the
output to `wtr` as the search produces it, and keep the new state of the printer, the line buffer
and the two caches. `run` gets the sink, the searcher's cache and the line buffer as arguments, so
that the search owns them (see the header). The worker comes back with the outcome even when the
search fails: then with the printer and the line buffer as they were, and new caches. -/
@[inline]
def searchWith (self : SearchWorker) (path : String)
    (run : {S : Type} → [Searcher.Sink S IO] → S → PatternCache → Searcher.LineBuffer →
      IO (Except Searcher.SinkError (S × Searcher.LineBuffer × PatternCache))) :
    IO (SearchWorker × SearchOutcome) := do
  -- Take the worker apart: nothing of it may hold a cache while the search runs. The caches go
  -- to the search below, and the worker does not come back to this function's callers by any
  -- other path.
  let { config, matcher, searcher, searcherCache, sinkCache, lineBuffer, printer, wtr } := self
  let write := wtr.write
  -- The worker after a failed search, made only then (a function of `Unit`: new caches cost).
  -- ponytail: the line buffer and the printer are held across the search to give back as they
  -- were, so the first write of each search copies the buffer (as when the driver kept the old
  -- worker); the caches are not held.
  let recover : Unit → SearchWorker := fun _ =>
    { config, matcher, searcher, searcherCache := newCache matcher,
      sinkCache := newCache matcher, lineBuffer, printer, wtr }
  match printer with
  | .standard p =>
    let take := fun sink : Leangrep.Printer.StandardSink PatternMatcher PatternCache =>
      let (bytes, std) := sink.standard.takeOutput
      (bytes, { sink with standard := std })
    let r ← try
        pure (Except.ok (← run (DrainSink.mk (p.sinkWithPath matcher sinkCache path) take write)
          searcherCache lineBuffer))
      catch e => pure (Except.error e)
    match r with
    | .error e => return (recover (), .error e)
    | .ok (.error e) => return (recover (), .ok (.error e))
    | .ok (.ok (sink, lineBuffer, searcherCache)) =>
      let sink := sink.inner
      return ({ config, matcher, searcher, searcherCache, lineBuffer, wtr,
                sinkCache := sink.cache.getD (newCache matcher),
                printer := .standard sink.standard },
        .ok (.ok { hasMatch := sink.hasMatch, stats := sink.stats }))
  | .summary p =>
    let take := fun sink : Leangrep.Printer.SummarySink PatternMatcher PatternCache =>
      let (bytes, summary) := sink.summary.takeOutput
      (bytes, { sink with summary })
    let r ← try
        pure (Except.ok (← run (DrainSink.mk (p.sinkWithPath matcher sinkCache path) take write)
          searcherCache lineBuffer))
      catch e => pure (Except.error e)
    match r with
    | .error e => return (recover (), .error e)
    | .ok (.error e) => return (recover (), .ok (.error e))
    | .ok (.ok (sink, lineBuffer, searcherCache)) =>
      let sink := sink.inner
      return ({ config, matcher, searcher, searcherCache, lineBuffer, wtr,
                sinkCache := sink.cache.getD (newCache matcher),
                printer := .summary sink.summary },
        .ok (.ok { hasMatch := sink.hasMatch, stats := sink.stats }))
  | .json p =>
    let take := fun sink : Leangrep.Printer.JSONSink PatternMatcher PatternCache =>
      let (bytes, json) := sink.json.takeOutput
      (bytes, { sink with json })
    let r ← try
        pure (Except.ok (← run (DrainSink.mk (p.sinkWithPath matcher sinkCache (Os.lossyOnWindows path)) take write)
          searcherCache lineBuffer))
      catch e => pure (Except.error e)
    match r with
    | .error e => return (recover (), .error e)
    | .ok (.error e) => return (recover (), .ok (.error e))
    | .ok (.ok (sink, lineBuffer, searcherCache)) =>
      let sink := sink.inner
      -- The JSON printer always keeps statistics.
      return ({ config, matcher, searcher, searcherCache, lineBuffer, wtr,
                sinkCache := sink.cache.getD (newCache matcher),
                printer := .json sink.json },
        .ok (.ok { hasMatch := sink.hasMatch, stats := some sink.stats }))

/-- The search of a file, in the shape `searchWith` runs it. A definition of its own, and
`@[specialize]`, so that its body stays generic in the sink until `search` (with `searchWith`
inlined into it) names the printer's sink: the compiler then makes one copy of the whole search
for each of the three sinks, and a sink event is a direct call (PLAN.md P18.2b). A `fun` at the
call is compiled once, for an unknown sink. -/
@[specialize] def searchPathOn (searcher : Searcher) (matcher : PatternMatcher) (path : String)
    {S : Type} [Searcher.Sink S IO] (sink : S) (cache : PatternCache)
    (lineBuffer : Searcher.LineBuffer) :
    IO (Except Searcher.SinkError (S × Searcher.LineBuffer × PatternCache)) :=
  searcher.searchPath matcher cache path sink lineBuffer

/-- The search of stdin, in the shape `searchWith` runs it (see `searchPathOn`). -/
@[specialize] def searchStdinOn (searcher : Searcher) (matcher : PatternMatcher)
    {S : Type} [Searcher.Sink S IO] (sink : S) (cache : PatternCache)
    (lineBuffer : Searcher.LineBuffer) :
    IO (Except Searcher.SinkError (S × Searcher.LineBuffer × PatternCache)) :=
  searcher.searchReaderWith matcher cache Searcher.Stdin.mk sink lineBuffer

/-- Rust's `{:?}` of the searcher's `BinaryDetection`: `BinaryDetection(Convert(0))`. -/
private def debugBinaryDetection : Searcher.BinaryDetection → String
  | .none => "BinaryDetection(None)"
  | .quit b => s!"BinaryDetection(Quit({b}))"
  | .convert b => s!"BinaryDetection(Convert({b}))"

/-- `search`: binary detection by whether the haystack was given explicitly, then stdin or
the file. Returns the worker with the outcome (see the header). -/
def search (self : SearchWorker) (haystack : Haystack) : IO (SearchWorker × SearchOutcome) := do
  let path := haystack.path
  -- Before the worker is taken apart, so that an error here still has it to give back.
  let pre ← try
      let bin := if ← haystack.isExplicit then self.config.binaryExplicit
        else self.config.binaryImplicit
      -- `enabled` first: the message is built for every haystack otherwise.
      if ← Logger.enabled .trace then
        Logger.trace "Leangrep.Core.Search" "SRC/LEAN/CODE/Leangrep/Core/Search.lean" 284
          s!"{path}: binary detection: {debugBinaryDetection bin}"
      pure (Except.ok bin)
    catch e => pure (Except.error e)
  match pre with
  | .error e => return (self, .error e)
  | .ok bin =>
    let self := { self with searcher := self.searcher.setBinaryDetection bin }
    let searcher := self.searcher
    let matcher := self.matcher
    if haystack.isStdin then
      self.searchWith path (searchStdinOn searcher matcher)
    else
      self.searchWith path (searchPathOn searcher matcher path)

end SearchWorker

end Leangrep.Core
