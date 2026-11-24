import Leangrep.Globset
import LeangrepProofs.Basic

/-!
# Proofs about `Leangrep/Globset.lean` (PLAN.md P13.50 to P13.56)

The glob set's bookkeeping. Main theorem so far, in plain words:

* `addTo_getD`: `GlobSet.addTo m key i`, the function that files a glob's index under a key, pushes
  `i` onto the array of `key.toUTF8` and leaves every other key alone.

The `ByteArray` instances `Std.HashMap`'s lemmas ask for (`LawfulBEq`, `LawfulHashable`) are in
`LeangrepProofs/Basic.lean`.
-/

namespace Leangrep.Globset

theorem addTo_getD (m : Std.HashMap ByteArray (Array Nat)) (key : String) (i : Nat) (k : ByteArray) :
    (GlobSet.addTo m key i).getD k #[] = if key.toUTF8 = k then (m.getD k #[]).push i else m.getD k #[] := by
  unfold GlobSet.addTo
  rw [Std.HashMap.getD_alter]
  by_cases h : key.toUTF8 = k
  · subst h; simp [Std.HashMap.getD_eq_getD_getElem?]
  · have h' : ¬ (key.toUTF8 == k) = true := by simpa using h
    simp only [h', h, Bool.false_eq_true, ite_false]

end Leangrep.Globset
