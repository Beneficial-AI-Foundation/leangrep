import CODE.Leangrep.Memchr

/-!
Definitions the specs are stated with, moved here from `PROOF/LeangrepProofs/Memchr.lean` (the proofs about them
stay there). Their names and namespaces are unchanged.
-/

namespace Leangrep.Memchr
/-- `i` is the first index of `[start, stop)` whose byte satisfies `p`. -/
def IsFirst (p : UInt8 → Bool) (hay : ByteArray) (start stop i : Nat) : Prop :=
  start ≤ i ∧ i < stop ∧ p hay[i]! = true ∧ ∀ j, start ≤ j → j < i → p hay[j]! = false

end Leangrep.Memchr

namespace Leangrep.Memchr
/-- `i` is the last index of `[start, stop)` whose byte satisfies `p`. -/
def IsLast (p : UInt8 → Bool) (hay : ByteArray) (start stop i : Nat) : Prop :=
  start ≤ i ∧ i < stop ∧ p hay[i]! = true ∧ ∀ j, i < j → j < stop → p hay[j]! = false

end Leangrep.Memchr
