import CODE.Leangrep.Printer.Util
import CODE.Leangrep.Printer.Stats
import CODE.Leangrep.Printer.Counter
import CODE.Leangrep.Printer.Api

/-!
Port of `ripgrep/crates/printer/src/summary.rs`: `Summary` and `SummarySink`. The builder is
`SummaryConfig` (`Printer/Api.lean`) with `build`; `SummaryKind` is in `Printer/Api.lean` too.

Deliberate differences from Rust:
- No hyperlinks (SCOPE.md): `write_path` only colours the path.
- Time: `begin` and `finish` take the time as an argument, and the `Sink` instance reads it from
  a `MonadClock` (`Printer/Stats.lean`, DECISIONS.md PR-4), where Rust calls `Instant::now()`.
- The writes go straight to the printer's `CounterWriter` (Rust's `RefCell`): none can fail.
- `binary_data` only logs in Rust; logging is not ported, so it does nothing.
- `u64` counts are `Nat` (D-021).
- `matchedRun` and `mayQuit` (PLAN.md Phase 21, step 2, P21.6; not Rust's: `Searcher/Sink.lean`
  header): counting lines with no statistics, a run of matching lines is one addition, where Rust's
  sink is called once a line.
- The matcher's cache (P17.6b, PR-12, A-22; Lean-specific, `Matcher.lean` header): Rust's pool
  serves the printer's searches (`find_iter_at_in_context`, the replacer) as it serves the
  searcher's. Here the sink holds a cache of its own, made by the caller (`sink`, `sinkWithPath`
  take it), in `cache`, and the caller reads it back with the sink after the search. It is an
  `Option` so that a search can take it out of the sink first (`takeCache`, `putCache`): the
  search is then the cache's only owner, and a `Meta.Cache` that another reference holds is
  copied on its first write (P12.3). `none` is only ever seen between the two calls; `takeCache`
  would make a new cache from the matcher then. The searcher's cache is another value (the
  `Sink` class has no way to pass one along).
-/
namespace Leangrep.Printer

open Leangrep.Searcher (SinkMatch SinkFinish SinkError)
open Leangrep.Termcolor (WriteColor ColorSpec)

/-- `{:?}` of a `SummaryKind`, for the error message. -/
def SummaryKind.debugName : SummaryKind → String
  | .count => "Count" | .countMatches => "CountMatches"
  | .pathWithMatch => "PathWithMatch" | .pathWithoutMatch => "PathWithoutMatch"
  | .quietWithMatch => "QuietWithMatch" | .quietWithoutMatch => "QuietWithoutMatch"

/-- The summary printer: counts, or the paths of files with or without a match. -/
structure Summary where
  config : SummaryConfig
  wtr : CounterWriter
  deriving Inhabited

/-- `SummaryBuilder::build`. -/
def SummaryConfig.build (config : SummaryConfig) (wtr : Output) : Summary :=
  { config, wtr := CounterWriter.new wtr }

/-- A sink for one search at a time, holding the printer (Rust's `&mut Summary`). -/
structure SummarySink (M Cache : Type) where
  matcher : M
  /-- The cache of the sink's own searches; `none` only while a search has it. -/
  cache : Option Cache
  summary : Summary
  path : Option PrinterPath
  matchCount : Nat := 0
  binaryByteOffset : Option Nat := none
  /-- When `begin` ran, in nanoseconds on the clock. -/
  startTime : Nat := 0
  /-- The statistics of the searches on this sink; `some` when the configuration asks for them
  or the kind needs them (`CountMatches` reads its count from them). -/
  stats : Option Stats

namespace Summary

def newStats (self : Summary) : Option Stats :=
  if self.config.stats || self.config.kind.requiresStats then some Stats.new else none

def sink {M Cache : Type} (self : Summary) (matcher : M) (cache : Cache) : SummarySink M Cache :=
  { matcher, cache := some cache, summary := self, path := none, stats := self.newStats }

def sinkWithPath {M Cache : Type} (self : Summary) (matcher : M) (cache : Cache) (path : String) :
    SummarySink M Cache :=
  if !self.config.path && !self.config.kind.requiresPath then self.sink matcher cache
  else
    { matcher, cache := some cache, summary := self, stats := self.newStats,
      path := some ((PrinterPath.new path).withSeparator self.config.separatorPath) }

def hasWritten (self : Summary) : Bool := self.wtr.totalCount > 0

/-- The output written so far, leaving it empty; the counts are kept. -/
def takeOutput (self : Summary) : ByteArray × Summary :=
  let (bytes, wtr) := self.wtr.takeOutput
  (bytes, { self with wtr })

end Summary

namespace SummarySink

variable {M Caps MErr Cache : Type} [Matcher M Caps MErr Cache] [ToString MErr]

/-- Did the last search match? For the `...WithoutMatch` kinds, did it *not* match? -/
def hasMatch (self : SummarySink M Cache) : Bool :=
  match self.summary.config.kind with
  | .pathWithoutMatch | .quietWithoutMatch => self.matchCount == 0
  | _ => self.matchCount > 0

def multiLine (self : SummarySink M Cache) (searcher : Searcher) : Bool :=
  searcher.multiLineWithMatcher self.matcher

def write (self : SummarySink M Cache) (buf : ByteArray) : SummarySink M Cache :=
  { self with summary := { self.summary with wtr := self.summary.wtr.write buf } }

def writeLineTerm (self : SummarySink M Cache) (searcher : Searcher) : SummarySink M Cache :=
  self.write searcher.lineTerminator.asBytes

/-- Write `buf` in the style `spec`. -/
def writeSpec (self : SummarySink M Cache) (spec : ColorSpec) (buf : ByteArray) : SummarySink M Cache :=
  { self with summary := { self.summary with
      wtr := WriteColor.reset ((WriteColor.setColor self.summary.wtr spec).write buf) } }

def writePath (self : SummarySink M Cache) : SummarySink M Cache :=
  match self.path with
  | some p => self.writeSpec self.summary.config.colors.path p.asBytes
  | none => self

def writePathLine (self : SummarySink M Cache) (searcher : Searcher) : SummarySink M Cache :=
  if self.path.isNone then self
  else
    let self := self.writePath
    match self.summary.config.pathTerminator with
    | some term => self.write (ByteArray.mk #[term])
    | none => self.writeLineTerm searcher

def writePathField (self : SummarySink M Cache) : SummarySink M Cache :=
  if self.path.isNone then self
  else
    let self := self.writePath
    match self.summary.config.pathTerminator with
    | some term => self.write (ByteArray.mk #[term])
    | none => self.write self.summary.config.separatorField

/-- The sink's cache, taken out of the sink, which keeps `none` until `putCache`: the search
that follows is the cache's only owner. A sink that has none (it never does between searches)
gets a new one. -/
def takeCache (self : SummarySink M Cache) : Cache × SummarySink M Cache :=
  (self.cache.getD (Matcher.newCache self.matcher), { self with cache := none })

def putCache (self : SummarySink M Cache) (cache : Cache) : SummarySink M Cache :=
  { self with cache := some cache }

def matched (self : SummarySink M Cache) (searcher : Searcher) (mat : SinkMatch) :
    Except SinkError (Bool × SummarySink M Cache) := do
  let isMultiLine := self.multiLine searcher
  let (sinkMatchCount, self) ← if self.stats.isNone && !isMultiLine then pure (1, self) else do
    let (cache, self) := self.takeCache
    let ((cache, r), count) := (findIterAtInContext (m := StateM Nat) searcher self.matcher cache
      mat.buffer mat.bytesRangeInBuffer fun _ => do modify (· + 1); pure true).run 0 |>.run
    r
    -- `find_iter_at_in_context` may find none, though there is at least one.
    pure (max count 1, self.putCache cache)
  let self := { self with
    matchCount := self.matchCount + (if isMultiLine then sinkMatchCount else 1) }
  match self.stats with
  | some st =>
    let st := (st.addMatches sinkMatchCount).addMatchedLines mat.lines.count
    return (true, { self with stats := some st })
  | none => return (!self.summary.config.kind.quitEarly, self)

/-- `begin`, at time `now` of the clock. -/
def begin (self : SummarySink M Cache) (_searcher : Searcher) (now : Nat) :
    Except SinkError (Bool × SummarySink M Cache) :=
  if self.path.isNone && self.summary.config.kind.requiresPath then
    .error s!"output kind {self.summary.config.kind.debugName} requires a file path"
  else
    .ok (true, { self with
      summary := { self.summary with wtr := self.summary.wtr.resetCount },
      startTime := now, matchCount := 0, binaryByteOffset := none })

/-- `finish`, at time `now` of the clock. -/
def finish (self : SummarySink M Cache) (searcher : Searcher) (finish : SinkFinish) (now : Nat) :
    Except SinkError (SummarySink M Cache) := do
  let self := { self with binaryByteOffset := finish.binaryByteOffset }
  -- Statistics first, as Rust does: a file that is squashed below still counts in them.
  let self := match self.stats with
    | none => self
    | some st =>
      let st := st.addElapsed (now - self.startTime) |>.addSearches 1
      let st := if self.matchCount > 0 then st.addSearchesWithMatch 1 else st
      let st := (st.addBytesSearched finish.byteCount).addBytesPrinted self.summary.wtr.count
      { self with stats := some st }
  -- With binary detection set to quit, a file with binary data prints nothing, as a filter.
  if self.binaryByteOffset.isSome && searcher.binaryDetection.quitByte.isSome then
    return { self with matchCount := 0 }
  let showCount := !self.summary.config.excludeZero || self.matchCount > 0
  match self.summary.config.kind with
  | .count =>
    if !showCount then return self
    return (self.writePathField.write (DecimalFormatter.new self.matchCount)).writeLineTerm
      searcher
  | .countMatches =>
    if !showCount then return self
    let some st := self.stats | unreachable! -- unreachable: CountMatches requires stats
    return (self.writePathField.write (DecimalFormatter.new st.«matches»)).writeLineTerm searcher
  | .pathWithMatch => return if self.matchCount > 0 then self.writePathLine searcher else self
  | .pathWithoutMatch =>
    return if self.matchCount == 0 then self.writePathLine searcher else self
  | .quietWithMatch | .quietWithoutMatch => return self

instance {m : Type → Type} [Monad m] [MonadClock m] : Searcher.Sink (SummarySink M Cache) m where
  matched s searcher mat := pure (s.matched searcher mat)
  -- A run of lines (PLAN.md Phase 21, step 2, P21.6): a sink that only counts lines adds the run's
  -- lines at once, its terminators counted and a last line without one; any other takes the lines
  -- one by one, as the default does. `LeangrepProofs/Printer/Summary.lean` proves the two equal.
  matchedRun s searcher mat :=
    let r := mat.bytesRangeInBuffer
    if s.stats.isNone && !s.multiLine searcher && !s.summary.config.kind.quitEarly then
      let lt := mat.lineTerm.asByte
      let n := Searcher.Lines.countRange mat.buffer lt r.start r.end +
        (if r.end > r.start && mat.buffer[r.end - 1]! != lt then 1 else 0)
      pure (.ok (true, r.end, { s with matchCount := s.matchCount + n }))
    else
      Searcher.Sink.matchedRunLines (fun s se mat => pure (s.matched se mat)) searcher mat (r.len + 1) r.start
        mat.lineNumber s
  -- `matched` answers `false` only without statistics, for the kinds that quit at the first match.
  mayQuit s _ := s.stats.isNone && s.summary.config.kind.quitEarly
  begin s searcher := do pure (s.begin searcher (← MonadClock.monoNanosNow))
  finish s searcher fin := do pure (s.finish searcher fin (← MonadClock.monoNanosNow))

end SummarySink

end Leangrep.Printer
