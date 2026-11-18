import Leangrep.Searcher.Core

/-!
Port of `ripgrep/crates/searcher/src/searcher/glue.rs`: the strategies that drive `Core`.
So far `SliceByLine` (P5.3); `ReadByLine` comes with P5.7, `MultiLine` with P11.6.

Deliberate differences from Rust:
- `run` returns the sink's final value (D-005).
- `DEFAULT_BUFFER_CAPACITY` is defined here until `line_buffer.rs` is ported (P5.6), which
  takes it over.
- The loop over `match_by_line` has fuel `slice.size + 1`: each round that continues moves
  `pos` to the end of the slice.
-/
namespace Leangrep.Searcher

open Leangrep.Matcher (Match)

/-- The line buffer's default capacity, 64 KB (`line_buffer.rs`). -/
def DEFAULT_BUFFER_CAPACITY : Nat := 64 * (1 <<< 10)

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
