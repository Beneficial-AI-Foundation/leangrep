import Leangrep.Printer.Util
import Leangrep.Printer.Stats
import Leangrep.Printer.Counter
import Leangrep.Printer.Api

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
structure SummarySink (M : Type) where
  matcher : M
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

def sink {M : Type} (self : Summary) (matcher : M) : SummarySink M :=
  { matcher, summary := self, path := none, stats := self.newStats }

def sinkWithPath {M : Type} (self : Summary) (matcher : M) (path : String) : SummarySink M :=
  if !self.config.path && !self.config.kind.requiresPath then self.sink matcher
  else
    { matcher, summary := self, stats := self.newStats,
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
def hasMatch (self : SummarySink M) : Bool :=
  match self.summary.config.kind with
  | .pathWithoutMatch | .quietWithoutMatch => self.matchCount == 0
  | _ => self.matchCount > 0

def multiLine (self : SummarySink M) (searcher : Searcher) : Bool :=
  searcher.multiLineWithMatcher self.matcher

def write (self : SummarySink M) (buf : ByteArray) : SummarySink M :=
  { self with summary := { self.summary with wtr := self.summary.wtr.write buf } }

def writeLineTerm (self : SummarySink M) (searcher : Searcher) : SummarySink M :=
  self.write searcher.lineTerminator.asBytes

/-- Write `buf` in the style `spec`. -/
def writeSpec (self : SummarySink M) (spec : ColorSpec) (buf : ByteArray) : SummarySink M :=
  { self with summary := { self.summary with
      wtr := WriteColor.reset ((WriteColor.setColor self.summary.wtr spec).write buf) } }

def writePath (self : SummarySink M) : SummarySink M :=
  match self.path with
  | some p => self.writeSpec self.summary.config.colors.path p.asBytes
  | none => self

def writePathLine (self : SummarySink M) (searcher : Searcher) : SummarySink M :=
  if self.path.isNone then self
  else
    let self := self.writePath
    match self.summary.config.pathTerminator with
    | some term => self.write (ByteArray.mk #[term])
    | none => self.writeLineTerm searcher

def writePathField (self : SummarySink M) : SummarySink M :=
  if self.path.isNone then self
  else
    let self := self.writePath
    match self.summary.config.pathTerminator with
    | some term => self.write (ByteArray.mk #[term])
    | none => self.write self.summary.config.separatorField

def matched (self : SummarySink M) (searcher : Searcher) (mat : SinkMatch) :
    Except SinkError (Bool × SummarySink M) := do
  let isMultiLine := self.multiLine searcher
  let sinkMatchCount ← if self.stats.isNone && !isMultiLine then pure 1 else do
    let (r, count) := (findIterAtInContext (m := StateM Nat) searcher self.matcher mat.buffer
      mat.bytesRangeInBuffer fun _ => do modify (· + 1); pure true).run 0 |>.run
    r
    -- `find_iter_at_in_context` may find none, though there is at least one.
    pure (max count 1)
  let self := { self with
    matchCount := self.matchCount + (if isMultiLine then sinkMatchCount else 1) }
  match self.stats with
  | some st =>
    let st := (st.addMatches sinkMatchCount).addMatchedLines mat.lines.count
    return (true, { self with stats := some st })
  | none => return (!self.summary.config.kind.quitEarly, self)

/-- `begin`, at time `now` of the clock. -/
def begin (self : SummarySink M) (_searcher : Searcher) (now : Nat) :
    Except SinkError (Bool × SummarySink M) :=
  if self.path.isNone && self.summary.config.kind.requiresPath then
    .error s!"output kind {self.summary.config.kind.debugName} requires a file path"
  else
    .ok (true, { self with
      summary := { self.summary with wtr := self.summary.wtr.resetCount },
      startTime := now, matchCount := 0, binaryByteOffset := none })

/-- `finish`, at time `now` of the clock. -/
def finish (self : SummarySink M) (searcher : Searcher) (finish : SinkFinish) (now : Nat) :
    Except SinkError (SummarySink M) := do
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

instance {m : Type → Type} [Monad m] [MonadClock m] : Searcher.Sink (SummarySink M) m where
  matched s searcher mat := pure (s.matched searcher mat)
  begin s searcher := do pure (s.begin searcher (← MonadClock.monoNanosNow))
  finish s searcher fin := do pure (s.finish searcher fin (← MonadClock.monoNanosNow))

end SummarySink

end Leangrep.Printer
