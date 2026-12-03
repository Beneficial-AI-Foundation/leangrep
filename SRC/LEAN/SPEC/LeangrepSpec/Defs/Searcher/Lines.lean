import CODE.Leangrep.Searcher.Lines
import SPEC.LeangrepSpec.Defs.Memchr

/-!
Definitions the specs are stated with, moved here from `PROOF/LeangrepProofs/Searcher/Lines.lean` (the proofs about them
stay there). Their names and namespaces are unchanged.
-/

namespace Leangrep.Searcher
open Leangrep.Matcher
/-- `[s, e)` is a line of `bytes[.. stop]` for the terminator `t`: not empty, no terminator before
its last byte, and it ends with a terminator or at `stop`. -/
def IsLine (t : UInt8) (bytes : ByteArray) (stop s e : Nat) : Prop :=
  s < e ∧ e ≤ stop ∧ (∀ j, s ≤ j → j + 1 < e → bytes[j]! ≠ t) ∧ (bytes[e - 1]! = t ∨ e = stop)

end Leangrep.Searcher
