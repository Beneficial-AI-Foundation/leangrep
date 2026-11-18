import Leangrep.Searcher.Core
import Leangrep.Searcher.LineBuffer

/-!
Port of `ripgrep/crates/searcher/src/searcher/glue.rs`: the strategies that drive `Core`.
`ReadByLine` (P5.7) and `SliceByLine` (P5.3); `MultiLine` comes with P11.6.

Deliberate differences from Rust:
- `run` returns the sink's final value (D-005). `ReadByLine.run` also returns the line buffer
  as the search left it, for the next search (P10R.3; see `searchReaderWith`).
- `ReadByLine` owns its `LineBufferReader`; its `fill` runs in `CoreM` and returns the new
  reader. Its loop over `fill` is a `repeat`: how many fills a reader needs is unknown.
- `ReadByLine.fill`'s `assert!` (the core consumed the whole buffer) is not checked.
- The loop over `match_by_line` has fuel `slice.size + 1`: each round that continues moves
  `pos` to the end of the slice.
-/
namespace Leangrep.Searcher

open Leangrep.Matcher (Match)

/-- Search a reader incrementally, line by line, through a rolling line buffer. -/
structure ReadByLine (M R S : Type) where
  core : Core M S
  rdr : LineBufferReader R

namespace ReadByLine

variable {M Caps MErr R S : Type} {m : Type → Type} [Monad m] [Matcher M Caps MErr]
  [ToString MErr] [Reader R m] [Sink S m]

def new (searcher : Searcher) (matcher : M) (readFrom : LineBufferReader R) (writeTo : S) :
    ReadByLine M R S :=
  { core := Core.new searcher matcher writeTo false, rdr := readFrom }

private def shouldBinaryQuit (config : Config) (rdr : LineBufferReader R) : Bool :=
  rdr.binaryByteOffset.isSome && config.binary.quitByte.isSome

/-- Roll the buffer and read more; `false` means the search is over. Returns the new reader. -/
private def fill (rdr : LineBufferReader R) : CoreM M S m (Bool × LineBufferReader R) := do
  let alreadyBinary := rdr.binaryByteOffset.isSome
  let oldBufLen := rdr.lineBuffer.bufferLen
  let consumed ← Core.roll rdr.buffer
  let rdr := rdr.consume consumed
  let (didread, rdr) ← (monadLift (rdr.fill : m _) : CoreM M S m _)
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

def run (self : ReadByLine M R S) : m (Except SinkError (S × LineBuffer)) := do
  let search : CoreM M S m LineBuffer := do
    let mut rdr := self.rdr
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
  return (← (search.run self.core).run).map fun (lineBuffer, core) => (core.sink, lineBuffer)

end ReadByLine

/-- Search a whole slice line by line. -/
structure SliceByLine (M S : Type) where
  core : Core M S
  slice : ByteArray

namespace SliceByLine

variable {M Caps MErr S : Type} {m : Type → Type} [Monad m] [Matcher M Caps MErr]
  [ToString MErr] [Sink S m]

def new (searcher : Searcher) (matcher : M) (slice : ByteArray) (writeTo : S) :
    SliceByLine M S :=
  { core := Core.new searcher matcher writeTo true, slice }

/-- The bytes searched: up to the binary byte if the search stopped there. -/
private def byteCount (c : Core M S) : Nat :=
  match c.binaryByteOffset with
  | some offset => if offset < c.pos then offset else c.pos
  | none => c.pos

def run (self : SliceByLine M S) : m (Except SinkError S) := do
  let slice := self.slice
  let search : CoreM M S m Unit := do
    if ← Core.begin then
      let binaryUpto := min slice.size DEFAULT_BUFFER_CAPACITY
      if !(← Core.detectBinary slice (Match.new 0 binaryUpto)) then
        for _ in [0:slice.size + 1] do
          if (← get).pos ≥ slice.size then break
          if !(← Core.matchByLine slice) then break
    let c ← get
    Core.finish (byteCount c) c.binaryByteOffset
  return (← (search.run self.core).run).map (·.2.sink)

end SliceByLine

end Leangrep.Searcher
