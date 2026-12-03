import CODE.Leangrep.RegexAutomata.Util.Wire

/-!
Port of `regex-automata-0.4.15/src/dfa/start.rs`: which kinds of start state (anchored,
unanchored or both) a DFA holds.

Deliberate differences from Rust: `fromBytes` takes a buffer and an offset
(`Util/Wire.lean`); `write_to` comes with P16.4.
-/
namespace Leangrep.RegexAutomata.Dfa
open Util.Wire

/-- The start states a DFA was built with. -/
inductive StartKind where
  | both
  | unanchored
  | anchored
  deriving BEq, Repr, Inhabited

namespace StartKind

/-- `from_bytes`: a `u32` at `off`, 0, 1 or 2. -/
def fromBytes (slice : ByteArray) (off : Nat) : Except DeserializeError (StartKind × Nat) := do
  checkSliceLen slice off 4 "start kind bytes"
  let (n, nr) ← tryReadU32 slice off "start kind integer"
  match n with
  | 0 => return (.both, nr)
  | 1 => return (.unanchored, nr)
  | 2 => return (.anchored, nr)
  | _ => throw (.generic "unrecognized start kind")

def writeToLen (_ : StartKind) : Nat := 4

/-- `write_to`: the `u32` 0, 1 or 2. -/
def writeTo (self : StartKind) (dst : ByteArray) (off : Nat) :
    Except SerializeError (ByteArray × Nat) :=
  let n : UInt32 := match self with | .both => 0 | .unanchored => 1 | .anchored => 2
  if dst.size - off < self.writeToLen then .error (.bufferTooSmall "start kind")
  else .ok (writeU32 n dst off, self.writeToLen)

def hasUnanchored : StartKind → Bool
  | .both | .unanchored => true
  | .anchored => false

def hasAnchored : StartKind → Bool
  | .both | .anchored => true
  | .unanchored => false

end StartKind

end Leangrep.RegexAutomata.Dfa
