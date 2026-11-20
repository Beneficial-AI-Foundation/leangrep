import Leangrep.Printer.Util
import Leangrep.Printer.Stats
import Leangrep.Printer.Counter
import Leangrep.Printer.Api
import Leangrep.Printer.Jsont

/-!
Port of `ripgrep/crates/printer/src/json.rs`: `JSON` and `JSONSink`. The builder is
`JSONConfig` (`Printer/Api.lean`) with `build`; its `pretty` is not ported (rg always passes
`false`, D-025).

Deliberate differences from Rust:
- Time: `begin` and `finish` take the time as an argument, and the `Sink` instance reads it from
  a `MonadClock` (`Printer/Stats.lean`, DECISIONS.md PR-4), where Rust calls `Instant::now()`.
- The writes go straight to the printer's `CounterWriter` (Rust's `io::Write`): none can fail.
- `SubMatches` (an enum that avoids an allocation for one match) is an `Array Jsont.SubMatch`.
- `binary_data` only logs in Rust; logging is not ported, so it does nothing. `finish` reads the
  binary offset from its argument, as Rust's does.
- The sink's statistics are a `Stats`, not an `Option` (Rust's JSON sink always keeps them).
- `u64` counts are `Nat` (D-021).
-/
namespace Leangrep.Printer

open Leangrep.Matcher (Match)
open Leangrep.Searcher (SinkMatch SinkContext SinkFinish SinkError)

/-- The JSON printer: one message per line, for each search. -/
structure JSON where
  config : JSONConfig
  wtr : CounterWriter
  /-- The matches of the line being printed, relative to its start. -/
  «matches» : Array Match := #[]
  deriving Inhabited

/-- `JSONBuilder::build`. -/
def JSONConfig.build (config : JSONConfig) (wtr : Output) : JSON :=
  { config, wtr := CounterWriter.new wtr }

/-- A sink for one search at a time, holding the printer (Rust's `&mut JSON`). -/
structure JSONSink (M : Type) where
  matcher : M
  json : JSON
  path : Option String
  /-- Replacements are read with `replacer.replacement`. -/
  replacer : Replacer := Replacer.new
  /-- When `begin` ran, in nanoseconds on the clock. -/
  startTime : Nat := 0
  matchCount : Nat := 0
  binaryByteOffset : Option Nat := none
  beginPrinted : Bool := false
  stats : Stats := Stats.new

namespace JSON

def sink {M : Type} (self : JSON) (matcher : M) : JSONSink M :=
  { matcher, json := self, path := none }

def sinkWithPath {M : Type} (self : JSON) (matcher : M) (path : String) : JSONSink M :=
  { matcher, json := self, path := some path }

-- ponytail: callers write `{ self with json := self.json.writeMessage msg }`, so the writer
-- is shared during the write and the whole output so far is copied per message: quadratic in
-- one file's output (P12.1). Take the `JSON` value out of the sink first (P12.2).
/-- `write_message`: the message, then a line break. -/
def writeMessage (self : JSON) (message : Jsont.Message) : JSON :=
  { self with wtr := self.wtr.write (message.toBytes.push '\n'.toUInt8) }

def hasWritten (self : JSON) : Bool := self.wtr.totalCount > 0

/-- The output written so far, leaving it empty; the counts are kept. -/
def takeOutput (self : JSON) : ByteArray × JSON :=
  let (bytes, wtr) := self.wtr.takeOutput
  (bytes, { self with wtr })

end JSON

/-- `SubMatches::new`: one `SubMatch` per match in `bytes`, with its replacement, if any. -/
def subMatches (bytes : ByteArray) («matches» : Array Match)
    (replacement : Option (ByteArray × Array Match)) : Array Jsont.SubMatch :=
  «matches».mapIdx fun i mat =>
    { m := bytes.extract mat.start mat.end,
      replacement := replacement.map fun (rbuf, rmatches) =>
        let r := rmatches[i]! -- unreachable: replacing finds every match that is recorded
        rbuf.extract r.start r.end,
      start := mat.start, «end» := mat.end }

namespace JSONSink

variable {M Caps MErr : Type} [Matcher M Caps MErr] [Matcher.Captures Caps] [ToString MErr]

def hasMatch (self : JSONSink M) : Bool := self.matchCount > 0

/-- Store in the printer the matches in `bytes[range]`, relative to the range's start. -/
def recordMatches (self : JSONSink M) (searcher : Searcher) (bytes : ByteArray)
    (range : Match) : Except SinkError (JSONSink M) := do
  let setMatches (ms : Array Match) : JSONSink M :=
    { self with json := { self.json with «matches» := ms } }
  let (r, ms) := (findIterAtInContext (m := StateM (Array Match)) searcher self.matcher bytes
    range fun m => do
      modify (·.push (Match.new (m.start - range.start) (m.end - range.start)))
      pure true).run #[] |>.run
  r
  -- Don't report empty matches appearing at the end of the bytes. As in Rust, the match's
  -- start (relative to the range) is compared with the length of all of `bytes`.
  let ms := match ms.back? with
    | some last => if last.isEmpty && last.start >= bytes.size then ms.pop else ms
    | none => ms
  return setMatches ms

/-- Replace the matches in `bytes[range]`, if the configuration asks for it; the result is
read with `replacer.replacement`. -/
def replace (self : JSONSink M) (searcher : Searcher) (bytes : ByteArray) (range : Match) :
    Except SinkError (JSONSink M) := do
  let self := { self with replacer := self.replacer.clear }
  match self.json.config.replacement with
  | none => return self
  | some replacement =>
    return { self with
      replacer := ← self.replacer.replaceAll searcher self.matcher bytes range replacement }

/-- `write_begin_message`: once per search. -/
def writeBeginMessage (self : JSONSink M) : JSONSink M :=
  if self.beginPrinted then self
  else { self with
    json := self.json.writeMessage (.begin { path := self.path }), beginPrinted := true }

def matched (self : JSONSink M) (searcher : Searcher) (mat : SinkMatch) :
    Except SinkError (Bool × JSONSink M) := do
  let self := { self with matchCount := self.matchCount + 1 }
  let self := self.writeBeginMessage
  let self ← self.recordMatches searcher mat.buffer mat.bytesRangeInBuffer
  let self ← self.replace searcher mat.buffer mat.bytesRangeInBuffer
  let self := { self with stats :=
    (self.stats.addMatches self.json.«matches».size).addMatchedLines mat.lines.count }
  let bytes := mat.bytes
  let msg := Jsont.Message.«match» {
    path := self.path, lines := bytes, lineNumber := mat.lineNumber,
    absoluteOffset := mat.absoluteByteOffset,
    submatches := subMatches bytes self.json.«matches» self.replacer.replacement }
  return (true, { self with json := self.json.writeMessage msg })

def context (self : JSONSink M) (searcher : Searcher) (ctx : SinkContext) :
    Except SinkError (Bool × JSONSink M) := do
  let self := self.writeBeginMessage
  let self := { self with json := { self.json with «matches» := #[] } }
  let (self, submatches) ← if searcher.invertMatch then do
      let range := Match.new 0 ctx.bytes.size
      let self ← self.recordMatches searcher ctx.bytes range
      let self ← self.replace searcher ctx.bytes range
      pure (self, subMatches ctx.bytes self.json.«matches» self.replacer.replacement)
    else pure (self, #[])
  let msg := Jsont.Message.context {
    path := self.path, lines := ctx.bytes, lineNumber := ctx.lineNumber,
    absoluteOffset := ctx.absoluteByteOffset, submatches }
  return (true, { self with json := self.json.writeMessage msg })

/-- `begin`, at time `now` of the clock. -/
def begin (self : JSONSink M) (_searcher : Searcher) (now : Nat) :
    Except SinkError (Bool × JSONSink M) :=
  let self := { self with
    json := { self.json with wtr := self.json.wtr.resetCount },
    startTime := now, matchCount := 0, binaryByteOffset := none }
  .ok (true, if self.json.config.alwaysBeginEnd then self.writeBeginMessage else self)

/-- `finish`, at time `now` of the clock. -/
def finish (self : JSONSink M) (_searcher : Searcher) (finish : SinkFinish) (now : Nat) :
    Except SinkError (JSONSink M) := do
  let st := self.stats.addElapsed (now - self.startTime) |>.addSearches 1
  let st := if self.matchCount > 0 then st.addSearchesWithMatch 1 else st
  let st := (st.addBytesSearched finish.byteCount).addBytesPrinted self.json.wtr.count
  let self := { self with binaryByteOffset := finish.binaryByteOffset, stats := st }
  if !self.beginPrinted then return self
  let msg := Jsont.Message.«end» {
    path := self.path, binaryOffset := finish.binaryByteOffset, stats := st }
  return { self with json := self.json.writeMessage msg }

instance {m : Type → Type} [Monad m] [MonadClock m] : Searcher.Sink (JSONSink M) m where
  matched s searcher mat := pure (s.matched searcher mat)
  context s searcher ctx := pure (s.context searcher ctx)
  begin s searcher := do pure (s.begin searcher (← MonadClock.monoNanosNow))
  finish s searcher fin := do pure (s.finish searcher fin (← MonadClock.monoNanosNow))

end JSONSink

end Leangrep.Printer
