import Leangrep.GrepRegex
import Leangrep.Printer
import Leangrep.Printer.IO
import Leangrep.Searcher.IO
import Leangrep.Cli.Wtr
import Leangrep.Core.Haystack

/-!
Port of `ripgrep/crates/core/search.rs`: the search worker, which ties the matcher, the
searcher and the printer together and searches one haystack at a time.

Deliberate differences from the Rust:

- `PatternMatcher` has one variant (PCRE2 is out of scope), so it is the Rust regex matcher.
- Rust's `Printer` writer parameter `W` is gone: a printer
  owns its `Output` (D-005), and the worker holds the `StandardStream` it hands each search's
  output to once the search ends. A search that fails part way loses that file's output.
- Left out with their skip-tier flags (SCOPE.md): the preprocessor (`--pre`, `--pre-glob`),
  decompression (`-z`), and so `CommandReaderBuilder`, `should_preprocess`,
  `search_preprocessor`, `should_decompress`, `search_decompress`.
- `search_path` and `search_reader` (the free functions) are one `searchWith`, which takes the
  search to run on the printer's sink; Rust repeats the same body per printer and reader.
- `search` returns the updated worker (Rust's `&mut self`), and errors as their message.
- The worker keeps the searcher's line buffer between searches (`lineBuffer`; in Rust it is
  inside the `Searcher`, see `Leangrep/Searcher.lean`).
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

/-- `SearchWorker`. -/
structure SearchWorker where
  config : SearchWorkerConfig
  matcher : PatternMatcher
  searcher : Searcher
  /-- Rust's `Searcher.line_buffer`: it keeps the size one search grew it to for the next. -/
  lineBuffer : Searcher.LineBuffer
  printer : Printer
  wtr : Cli.StandardStream

/-- `SearchWorkerBuilder::build`. -/
def SearchWorkerBuilder.build (self : SearchWorkerBuilder) (matcher : PatternMatcher)
    (searcher : Searcher) (printer : Printer) (wtr : Cli.StandardStream) : SearchWorker :=
  { config := self.config, matcher, searcher, lineBuffer := searcher.config.lineBuffer, printer,
    wtr }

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

private def drain {S : Type} (self : DrainSink S) (inner : S) : IO (DrainSink S) := do
  let (bytes, inner) := self.take inner
  unless bytes.isEmpty do self.write bytes
  return { self with inner }

/-- Run the event on the inner sink, then write the output it made. -/
private def step {S : Type} (self : DrainSink S)
    (ev : IO (Except Searcher.SinkError (Bool × S))) :
    IO (Except Searcher.SinkError (Bool × DrainSink S)) := do
  match ← ev with
  | .error e => return .error e
  | .ok (more, inner) => return .ok (more, ← self.drain inner)

instance {S : Type} [Searcher.Sink S IO] : Searcher.Sink (DrainSink S) IO where
  matched s searcher mat := s.step (Searcher.Sink.matched s.inner searcher mat)
  context s searcher ctx := s.step (Searcher.Sink.context s.inner searcher ctx)
  contextBreak s searcher := s.step (Searcher.Sink.contextBreak s.inner searcher)
  binaryData s searcher off := s.step (Searcher.Sink.binaryData s.inner searcher off)
  begin s searcher := s.step (Searcher.Sink.begin s.inner searcher)
  finish s searcher fin := do
    match ← Searcher.Sink.finish s.inner searcher fin with
    | .error e => return .error e
    | .ok inner => return .ok (← s.drain inner)

end DrainSink

/-- `search_path` / `search_reader`: run `run` on the printer's sink for `path`, writing the
output to `wtr` as the search produces it, and keep the new state of the printer and the line
buffer. -/
def searchWith (self : SearchWorker) (path : String)
    (run : {S : Type} → [Searcher.Sink S IO] → S →
      IO (Except Searcher.SinkError (S × Searcher.LineBuffer))) :
    IO (Except String (SearchResult × SearchWorker)) := do
  let write := self.wtr.write
  match self.printer with
  | .standard p =>
    let take := fun sink : Leangrep.Printer.StandardSink PatternMatcher =>
      let (bytes, std) := sink.standard.takeOutput
      (bytes, { sink with standard := std })
    match ← run (DrainSink.mk (p.sinkWithPath self.matcher path) take write) with
    | .error e => return .error e
    | .ok (sink, lineBuffer) =>
      let sink := sink.inner
      return .ok ({ hasMatch := sink.hasMatch, stats := sink.stats },
        { self with printer := .standard sink.standard, lineBuffer })
  | .summary p =>
    let take := fun sink : Leangrep.Printer.SummarySink PatternMatcher =>
      let (bytes, summary) := sink.summary.takeOutput
      (bytes, { sink with summary })
    match ← run (DrainSink.mk (p.sinkWithPath self.matcher path) take write) with
    | .error e => return .error e
    | .ok (sink, lineBuffer) =>
      let sink := sink.inner
      return .ok ({ hasMatch := sink.hasMatch, stats := sink.stats },
        { self with printer := .summary sink.summary, lineBuffer })
  | .json p =>
    let take := fun sink : Leangrep.Printer.JSONSink PatternMatcher =>
      let (bytes, json) := sink.json.takeOutput
      (bytes, { sink with json })
    match ← run (DrainSink.mk (p.sinkWithPath self.matcher path) take write) with
    | .error e => return .error e
    | .ok (sink, lineBuffer) =>
      let sink := sink.inner
      -- The JSON printer always keeps statistics.
      return .ok ({ hasMatch := sink.hasMatch, stats := some sink.stats },
        { self with printer := .json sink.json, lineBuffer })

/-- Rust's `{:?}` of the searcher's `BinaryDetection`: `BinaryDetection(Convert(0))`. -/
private def debugBinaryDetection : Searcher.BinaryDetection → String
  | .none => "BinaryDetection(None)"
  | .quit b => s!"BinaryDetection(Quit({b}))"
  | .convert b => s!"BinaryDetection(Convert({b}))"

/-- `search`: binary detection by whether the haystack was given explicitly, then stdin or
the file. -/
def search (self : SearchWorker) (haystack : Haystack) :
    IO (Except String (SearchResult × SearchWorker)) := do
  let bin := if ← haystack.isExplicit then self.config.binaryExplicit
    else self.config.binaryImplicit
  let path := haystack.path
  -- `enabled` first: the message is built for every haystack otherwise.
  if ← Logger.enabled .trace then
    Logger.trace "rg::search" "crates/core/search.rs" 255
      s!"{path}: binary detection: {debugBinaryDetection bin}"
  let self := { self with searcher := self.searcher.setBinaryDetection bin }
  let searcher := self.searcher
  let matcher := self.matcher
  -- ponytail: `self` still holds the buffer while the search writes to it, so the first write
  -- of each search copies it whole; take it out of the worker for the search (Phase 12).
  let lineBuffer := self.lineBuffer
  if haystack.isStdin then
    self.searchWith path fun sink =>
      searcher.searchReaderWith matcher Searcher.Stdin.mk sink lineBuffer
  else
    self.searchWith path fun sink => searcher.searchPath matcher path sink lineBuffer

end SearchWorker

end Leangrep.Core
