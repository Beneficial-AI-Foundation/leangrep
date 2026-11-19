import Leangrep.RegexAutomata.Util.Wire

/-!
Port of `regex-automata-0.4.15/src/dfa/dense.rs`. Started by P15.2 with `Flags` only
(`dense.rs:4700-4747`), because Rust defines it here and the sparse DFA reads it; the dense
DFA itself comes with Phase 16.

Deliberate differences from Rust: `Flags.fromBytes` takes a buffer and an offset
(`Util/Wire.lean`); `from_nfa` and `write_to` come with P16.1 and P16.4.
-/
namespace Leangrep.RegexAutomata.Dfa
open Util.Wire

/-- The flags dense and sparse DFAs share, serialised as a bit set. -/
structure Flags where
  /-- The DFA can match the empty string. -/
  hasEmpty : Bool
  /-- Matches must be spans of valid UTF-8. -/
  isUtf8 : Bool
  /-- Every search is anchored, whatever the `Input` says. -/
  isAlwaysStartAnchored : Bool
  deriving BEq, Repr, Inhabited

namespace Flags

/-- `from_bytes`: a `u32` bit set at `off`; bits above 2 are ignored. -/
def fromBytes (slice : ByteArray) (off : Nat) : Except DeserializeError (Flags × Nat) := do
  let (bits, nread) ← tryReadU32 slice off "flag bitset"
  return ({ hasEmpty := bits &&& 1 != 0, isUtf8 := bits &&& 2 != 0,
            isAlwaysStartAnchored := bits &&& 4 != 0 }, nread)

def writeToLen (_ : Flags) : Nat := 4

end Flags

end Leangrep.RegexAutomata.Dfa
