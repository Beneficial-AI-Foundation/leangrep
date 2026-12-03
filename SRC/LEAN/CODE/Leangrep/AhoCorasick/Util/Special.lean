/-!
Port of `aho-corasick-1.1.4/src/util/special.rs`: the IDs of an automaton's special states.
After the shuffle of `Nfa/Noncontiguous.lean`, the dead state is 0, the fail state is 1, the
match states are the IDs from 2 to `maxMatchId`, and the two start states follow them (a DFA
has the same order, each ID multiplied by its stride).

Deliberate differences from Rust:
- A state ID is a `Nat` (Rust: `StateID`, a `u32` below `i32::MAX`), so no build fails with
  `state_id_overflow`: rg's needle sets cannot reach two thousand million states.
-/
namespace Leangrep.AhoCorasick.Util

/-- `Special`: every state at or below `maxSpecialId` is dead, a match state or (with a
prefilter, which the port does not have) a start state. -/
structure Special where
  maxSpecialId : Nat := 0
  maxMatchId : Nat := 0
  startUnanchoredId : Nat := 0
  startAnchoredId : Nat := 0
  deriving Inhabited, Repr, BEq

/-- `Special::zero`. -/
def Special.zero : Special := {}

end Leangrep.AhoCorasick.Util
