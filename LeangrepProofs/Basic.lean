/-!
# Shared helpers of the proofs

Helpers used by several proof modules: `i + 1` does not wrap below a bound (`toNat_succ_of_lt`),
a `uget` is the `get!` the specifications use (`uget_eq`), and `Nat.all` is a `∀`
(`nat_all_eq_true`). No port module is imported.
-/

namespace Leangrep.Proofs

/-- `i + 1` does not wrap below a bound. -/
theorem toNat_succ_of_lt (i lim : USize) (hi : i < lim) : (i + 1).toNat = i.toNat + 1 := by
  have hlt := USize.lt_iff_toNat_lt.mp hi
  have hsz := lim.toNat_lt_size
  rw [USize.toNat_add]
  have h1 : (1 : USize).toNat = 1 := by simp
  rw [h1]
  exact Nat.mod_eq_of_lt (by have := USize.size_eq_two_pow; omega)

/-- A `uget` is the `get!` the specifications use. -/
theorem uget_eq (hay : ByteArray) (i : USize) (h : i.toNat < hay.size) :
    hay.uget i h = hay[i.toNat]! := by
  simp [ByteArray.uget, getElem!_pos, h]
  rfl

/-- `Nat.all` as a `∀` (core has `Nat.all_succ` only). -/
theorem nat_all_eq_true {n : Nat} {f : (i : Nat) → i < n → Bool} :
    n.all f = true ↔ ∀ i (h : i < n), f i h = true := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.all_succ, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      by_cases hin : i = n
      · subst hin; exact h2
      · exact h1 i (by omega)
    · intro h
      exact ⟨fun i hi => h i (by omega), h n (by omega)⟩

end Leangrep.Proofs
