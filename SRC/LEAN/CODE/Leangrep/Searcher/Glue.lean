import CODE.Leangrep.Searcher.Core
import CODE.Leangrep.Searcher.LineBuffer

/-!
Port of `ripgrep/crates/searcher/src/searcher/glue.rs`: the strategies that drive `Core`.
`ReadByLine` (P5.7), `SliceByLine` (P5.3) and `MultiLine` (P11.6).

Deliberate differences from Rust:
- `run` returns the sink's final value (D-005). `ReadByLine.run` also returns the line buffer
  as the search left it, for the next search (P10R.3; see `searchReaderWith`).
- `ReadByLine` owns its `LineBufferReader`; its `fill` runs in `CoreM` and returns the new
  reader. Its loop over `fill` is a `repeat`: how many fills a reader needs is unknown.
- `ReadByLine.fill`'s `assert!` (the core consumed the whole buffer) is not checked.
- The loop over `match_by_line` has fuel `slice.size + 1`: each round that continues moves
  `pos` to the end of the slice. `MultiLine`'s loop over `sink` has the same fuel: each round
  moves `pos` forward (a match to its end, an empty match one byte further, no match to the end
  of the slice).
- `MultiLine`'s `last_match` is a value that `sink` takes and returns, not a field it mutates.
- The matcher's cache (P17.6b, PR-12, A-22; Lean-specific, `Matcher.lean` header): `Core` holds
  it, `new` takes it, and `run` returns it beside the sink (and the line buffer) when the search
  succeeds. A failed search returns no cache: the state is lost with the error, and the caller
  makes a new one. `ReadByLine.run` takes its parts out of `self` first, so that the closure that
  searches does not hold the core, and with it the cache and the sink, while it runs.
- `MultiLine::find` searches the window `slice[pos..]` (`Matcher.findWindow`, P12.8b), as
  Rust searches `&slice[pos..]`, and not `findAt` on the whole slice, which would see the
  bytes before `pos`: `^`, `\A` and `\b` can match right after the previous match (D-025).
  Until P12.8b it searched a copy, quadratic in the matches of one slice.
-/
namespace Leangrep.Searcher

open Leangrep.Matcher (Match)

/-- Search a reader incrementally, line by line, through a rolling line buffer. -/
structure ReadByLine (M Cache R S : Type) where
  core : Core M Cache S
  rdr : LineBufferReader R

namespace ReadByLine

variable {M Caps MErr Cache R S : Type} {m : Type → Type} [Monad m] [Matcher M Caps MErr Cache]
  [ToString MErr] [Reader R m] [Sink S m]

def new (searcher : Searcher) (matcher : M) (cache : Cache) (readFrom : LineBufferReader R)
    (writeTo : S) : ReadByLine M Cache R S :=
  { core := Core.new searcher matcher cache writeTo false, rdr := readFrom }

private def shouldBinaryQuit (config : Config) (rdr : LineBufferReader R) : Bool :=
  rdr.binaryByteOffset.isSome && config.binary.quitByte.isSome

/-- Roll the buffer and read more; `false` means the search is over. Returns the new reader. -/
private def fill (rdr : LineBufferReader R) : CoreM M Cache S m (Bool × LineBufferReader R) := do
  let alreadyBinary := rdr.binaryByteOffset.isSome
  let oldBufLen := rdr.lineBuffer.bufferLen
  let consumed ← Core.roll rdr.buffer
  let rdr := rdr.consume consumed
  let (didread, rdr) ← (monadLift (rdr.fill : m _) : CoreM M Cache S m _)
  let didread ← match didread with
    | .ok d => pure d
    | .error e => throw e
  if !alreadyBinary then
    if let some offset := rdr.binaryByteOffset then
      if !(← Core.binaryData offset) then return (false, rdr)
  if !didread || shouldBinaryQuit (← get).config rdr then return (false, rdr)
  -- Rolling consumed nothing and filling added nothing: the buffer holds only leftover
  -- context, and there is nothing left to search.
  if consumed == 0 && oldBufLen == rdr.lineBuffer.bufferLen then
    return (false, rdr.consume oldBufLen)
  return (true, rdr)

def run (self : ReadByLine M Cache R S) :
    m (Except SinkError (S × LineBuffer × Cache)) := do
  -- Take `self` apart: the closure below would otherwise hold it, and so the core, all along.
  let { core, rdr := rdr0 } := self
  let search : CoreM M Cache S m LineBuffer := do
    let mut rdr := rdr0
    if ← Core.begin then
      repeat
        let (more, r) ← fill rdr
        rdr := r
        if !more then break
        if !(← Core.matchByLine rdr.buffer) then
          rdr := rdr.consume (← get).pos
          break
    Core.finish rdr.absoluteByteOffset rdr.binaryByteOffset
    return rdr.lineBuffer
  -- ponytail: a failed search returns no line buffer, so its caller keeps the one from before
  -- the search, and Rust keeps what the failed search grew (seen only after a read error past
  -- a line longer than the buffer). Upgrade: return the buffer beside the error, up to
  -- `SearchWorker.search`.
  return (← (search.run core).run).map fun (lineBuffer, core) =>
    (core.sink, lineBuffer, core.cache)

end ReadByLine

/-- Search a whole slice line by line. -/
structure SliceByLine (M Cache S : Type) where
  core : Core M Cache S
  slice : ByteArray

namespace SliceByLine

variable {M Caps MErr Cache S : Type} {m : Type → Type} [Monad m] [Matcher M Caps MErr Cache]
  [ToString MErr] [Sink S m]

def new (searcher : Searcher) (matcher : M) (cache : Cache) (slice : ByteArray) (writeTo : S) :
    SliceByLine M Cache S :=
  { core := Core.new searcher matcher cache writeTo true, slice }

/-- The bytes searched: up to the binary byte if the search stopped there. -/
def byteCount (c : Core M Cache S) : Nat :=
  match c.binaryByteOffset with
  | some offset => if offset < c.pos then offset else c.pos
  | none => c.pos

def run (self : SliceByLine M Cache S) : m (Except SinkError (S × Cache)) := do
  let slice := self.slice
  let search : CoreM M Cache S m Unit := do
    if ← Core.begin then
      let binaryUpto := min slice.size DEFAULT_BUFFER_CAPACITY
      if !(← Core.detectBinary slice (Match.new 0 binaryUpto)) then
        for _ in [0:slice.size + 1] do
          if (← get).pos ≥ slice.size then break
          if !(← Core.matchByLine slice) then break
    let c ← get
    Core.finish (byteCount c) c.binaryByteOffset
  return (← (search.run self.core).run).map fun (_, core) => (core.sink, core.cache)

end SliceByLine

/-- Search a whole slice at once, matches that may span lines. -/
structure MultiLine (M Cache S : Type) where
  core : Core M Cache S
  slice : ByteArray

namespace MultiLine

variable {M Caps MErr Cache S : Type} {m : Type → Type} [Monad m] [Matcher M Caps MErr Cache]
  [ToString MErr] [Sink S m]

def new (searcher : Searcher) (matcher : M) (cache : Cache) (slice : ByteArray) (writeTo : S) :
    MultiLine M Cache S :=
  { core := Core.new searcher matcher cache writeTo true, slice }

/-- Report the context before `range`: all of the context lines in passthru mode, otherwise
what follows the last match and what precedes this one. -/
private def sinkContext (slice : ByteArray) (range : Match) : CoreM M Cache S m Bool := do
  if (← get).config.passthru then
    return ← Core.otherContextByLine slice range.start
  if !(← Core.afterContextByLine slice range.start) then return false
  Core.beforeContextByLine slice range.start

/-- Report `range` as a match. An empty range is the position just after the last byte of a
slice that ends in a line terminator, which is never reported: the search is over. -/
@[inline]
private def sinkMatched (slice : ByteArray) (range : Match) : CoreM M Cache S m Bool := do
  if range.isEmpty then return false
  Core.matched slice range

/-- The next match in the rest of the slice, as a range of the whole slice. -/
@[inline]
private def find (slice : ByteArray) : CoreM M Cache S m (Option Match) := do
  Core.find slice (← get).pos

/-- Advance the search position past `range`; one byte further if it is empty. -/
@[inline]
private def advance (slice : ByteArray) (range : Match) : CoreM M Cache S m Unit := do
  Core.setPos range.end
  if range.isEmpty && range.end < slice.size then Core.setPos (range.end + 1)

/-- The `-v` case of `sink`: report the lines between the position and the next match. -/
private def sinkMatchedInverted (slice : ByteArray) : CoreM M Cache S m Bool := do
  let lineTerm := (← get).config.lineTerm.asByte
  let invertMatch ← match ← find slice with
    | none =>
      let range := Match.new (← get).pos slice.size
      Core.setPos range.end
      pure range
    | some mat =>
      let line := Lines.locate slice lineTerm mat
      let range := Match.new (← get).pos line.start
      advance slice line
      pure range
  if invertMatch.isEmpty then return true
  if !(← sinkContext slice invertMatch) then return false
  let stepper := LineStep.new lineTerm invertMatch.start invertMatch.end
  for line in stepper.matches slice do
    if !(← sinkMatched slice line) then return false
  return true

/-- Find the next match and report the one before it. Takes and returns `last_match`, the
lines of the match whose report is delayed. Returns whether to go on. -/
private def sink (slice : ByteArray) (lastMatch : Option Match) :
    CoreM M Cache S m (Bool × Option Match) := do
  if (← get).config.invertMatch then return (← sinkMatchedInverted slice, lastMatch)
  let some mat ← find slice
    | do Core.setPos slice.size; return (true, lastMatch)
  advance slice mat
  let line := Lines.locate slice (← get).config.lineTerm.asByte mat
  -- Matches whose lines are adjacent are reported together, so a line is never reported more
  -- than once (and a replacement sees the whole block, ripgrep's #1311).
  match lastMatch with
  | none => return (true, some line)
  | some last =>
    if last.end ≥ line.start then return (true, some (last.withEnd line.end))
    if !(← sinkContext slice last) then return (false, some line)
    return (← sinkMatched slice last, some line)

def run (self : MultiLine M Cache S) : m (Except SinkError (S × Cache)) := do
  let slice := self.slice
  let search : CoreM M Cache S m Unit := do
    if ← Core.begin then
      -- Only the first `DEFAULT_BUFFER_CAPACITY` bytes are searched for the binary byte.
      let binaryUpto := min slice.size DEFAULT_BUFFER_CAPACITY
      if !(← Core.detectBinary slice (Match.new 0 binaryUpto)) then
        let mut keepgoing := true
        let mut lastMatch : Option Match := none
        for _ in [0:slice.size + 1] do
          if (← get).pos ≥ slice.size || !keepgoing then break
          (keepgoing, lastMatch) ← sink slice lastMatch
        if keepgoing then
          -- The result of reporting the last match is not looked at, as in Rust.
          if let some last := lastMatch then
            if ← sinkContext slice last then discard (sinkMatched slice last)
          -- Take care of any remaining context after the last match.
          if (← get).config.passthru then discard (Core.otherContextByLine slice slice.size)
          else discard (Core.afterContextByLine slice slice.size)
    let c ← get
    Core.finish (SliceByLine.byteCount c) c.binaryByteOffset
  return (← (search.run self.core).run).map fun (_, core) => (core.sink, core.cache)

end MultiLine

end Leangrep.Searcher
