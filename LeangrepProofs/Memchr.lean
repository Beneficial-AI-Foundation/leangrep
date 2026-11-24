import Leangrep.Memchr
import LeangrepProofs.Basic

/-!
# Proofs about `Leangrep/Memchr.lean` (PLAN.md P13.9)

The six byte searches `memchr`, `memchr2`, `memchr3`, `memrchr`, `memrchr2` and `memrchr3`
return the first (the last) index of the clamped range `[start, min stop hay.size)` whose byte
satisfies the predicate, and `none` exactly when there is no such index. The theorems carry the
hypothesis `hay.size < USize.size`: it is true of every array at run time and not provable in
Lean (it is the `-- unreachable` branch of `findByte`).

Main theorems: `memchr_eq_some_iff`, `memchr_eq_none_iff`, `memchr2_eq_some_iff`,
`memchr3_eq_some_iff`, `memrchr_eq_some_iff`, `memrchr_eq_none_iff`, `memrchr2_eq_some_iff`,
`memrchr3_eq_some_iff`. Helpers: `findByteFrom_spec` and `rfindByteFrom_spec` (the two loops),
`findByte_eq_some_iff`, `findByte_eq_none_iff`, `rfindByte_eq_some_iff`,
`rfindByte_eq_none_iff` (the five-line wrappers with a general predicate).
-/

namespace Leangrep.Memchr
open Leangrep.Proofs

/-- `i` is the first index of `[start, stop)` whose byte satisfies `p`. -/
def IsFirst (p : UInt8 → Bool) (hay : ByteArray) (start stop i : Nat) : Prop :=
  start ≤ i ∧ i < stop ∧ p hay[i]! = true ∧ ∀ j, start ≤ j → j < i → p hay[j]! = false

/-- `i` is the last index of `[start, stop)` whose byte satisfies `p`. -/
def IsLast (p : UInt8 → Bool) (hay : ByteArray) (start stop i : Nat) : Prop :=
  start ≤ i ∧ i < stop ∧ p hay[i]! = true ∧ ∀ j, i < j → j < stop → p hay[j]! = false

/-- The loop returns the first index in `[i, stop)` whose byte satisfies `p`, or `stop`. -/
theorem findByteFrom_spec (p : UInt8 → Bool) (hay : ByteArray) (stop : USize) (h : stop.toNat ≤ hay.size) :
    ∀ (n : Nat) (i : USize), stop.toNat - i.toNat = n → i.toNat ≤ stop.toNat →
      let r := Memchr.findByteFrom p hay i stop h
      i.toNat ≤ r.toNat ∧ r.toNat ≤ stop.toNat ∧ (r.toNat < stop.toNat → p hay[r.toNat]! = true) ∧
        ∀ j, i.toNat ≤ j → j < r.toNat → p hay[j]! = false := by
  intro n
  induction n with
  | zero =>
    intro i hn hle
    have hi : ¬ i < stop := by rw [USize.lt_iff_toNat_lt]; omega
    rw [Memchr.findByteFrom]; simp only [hi, dite_false]
    refine ⟨hle, Nat.le_refl _, fun h => absurd h (Nat.lt_irrefl _), fun j h1 h2 => by omega⟩
  | succ n ih =>
    intro i hn hle
    have hi : i < stop := by rw [USize.lt_iff_toNat_lt]; omega
    have hlt := USize.lt_iff_toNat_lt.mp hi
    rw [Memchr.findByteFrom]; simp only [hi, dite_true]
    have hs := toNat_succ_of_lt i stop hi
    have hu := uget_eq hay i (Nat.lt_of_lt_of_le hlt h)
    split
    · next hp =>
      refine ⟨Nat.le_refl _, hle, fun _ => by rw [← hu]; exact hp, fun j h1 h2 => by omega⟩
    · next hp =>
      obtain ⟨a, b, c, d⟩ := ih (i + 1) (by omega) (by omega)
      refine ⟨by omega, b, c, fun j h1 h2 => ?_⟩
      by_cases hj : j = i.toNat
      · subst hj; rw [← hu]; simpa using hp
      · exact d j (by omega) h2

/-- The reverse loop returns the last index in `[start, stop)` whose byte satisfies `p`, or
`none` (which lies at or above `stop`) if there is no such index. -/
theorem rfindByteFrom_spec (p : UInt8 → Bool) (hay : ByteArray) (start none : USize) :
    ∀ (n : Nat) (stop : USize) (h : stop.toNat ≤ hay.size), stop.toNat = n → stop.toNat ≤ none.toNat →
      let r := Memchr.rfindByteFrom p hay start stop none h
      (start.toNat ≤ r.toNat ∧ r.toNat < stop.toNat ∧ p hay[r.toNat]! = true ∧
          ∀ j, r.toNat < j → j < stop.toNat → p hay[j]! = false) ∨
        (r = none ∧ ∀ j, start.toNat ≤ j → j < stop.toNat → p hay[j]! = false) := by
  intro n
  induction n with
  | zero =>
    intro stop h hn hle
    have hi : ¬ start < stop := by rw [USize.lt_iff_toNat_lt]; omega
    have e : Memchr.rfindByteFrom p hay start stop none h = none := by
      rw [Memchr.rfindByteFrom]; simp [hi]
    simp only [e]
    exact Or.inr ⟨trivial, fun j _ h2 => by omega⟩
  | succ n ih =>
    intro stop h hn hle
    by_cases hi : start < stop
    · have hlt := USize.lt_iff_toNat_lt.mp hi
      have h1 : (1 : USize) ≤ stop := USize.le_iff_toNat_le.mpr (by simp; omega)
      have hs : (stop - 1).toNat = stop.toNat - 1 := by
        rw [USize.toNat_sub_of_le _ _ h1]; simp
      have hu := uget_eq hay (stop - 1) (by omega)
      rw [Memchr.rfindByteFrom]; simp only [hi, dite_true]
      split
      · next hp =>
        refine Or.inl ⟨by omega, by omega, by rw [← hu]; exact hp, fun j h1 h2 => by omega⟩
      · next hp =>
        rcases ih (stop - 1) (by omega) (by omega) (by omega) with ⟨a, b, c, d⟩ | ⟨a, b⟩
        · refine Or.inl ⟨a, by omega, c, fun j h1 h2 => ?_⟩
          by_cases hj : j = stop.toNat - 1
          · subst hj; rw [← hs, ← hu]; simpa using hp
          · exact d j h1 (by omega)
        · refine Or.inr ⟨a, fun j h1 h2 => ?_⟩
          by_cases hj : j = stop.toNat - 1
          · subst hj; rw [← hs, ← hu]; simpa using hp
          · exact b j h1 (by omega)
    · have e : Memchr.rfindByteFrom p hay start stop none h = none := by
        rw [Memchr.rfindByteFrom]; simp [hi]
      have hi' : ¬ start.toNat < stop.toNat := fun h => hi (USize.lt_iff_toNat_lt.mpr h)
      simp only [e]
      exact Or.inr ⟨trivial, fun j h1 h2 => by omega⟩

/-- A `Nat` below `USize.size` survives the round trip through `USize`. -/
theorem toUSize_toNat (n : Nat) (h : n < USize.size) : n.toUSize.toNat = n := by
  simp [Nat.toUSize, Nat.mod_eq_of_lt h]

theorem findByte_eq_some_iff (p : UInt8 → Bool) (hay : ByteArray) (start stop i : Nat)
    (hsz : hay.size < USize.size) :
    Memchr.findByte p hay start stop = some i ↔ IsFirst p hay start (min stop hay.size) i := by
  have ht : min stop hay.size < USize.size := by omega
  have hs : min start (min stop hay.size) < USize.size := by omega
  have e1 := toUSize_toNat _ ht
  have e2 := toUSize_toNat _ hs
  have hle : (min stop hay.size).toUSize.toNat ≤ hay.size := by omega
  have key := findByteFrom_spec p hay (min stop hay.size).toUSize hle _
    (min start (min stop hay.size)).toUSize rfl (by omega)
  unfold Memchr.findByte Memchr.clamp
  simp only [hle, dite_true]
  generalize Memchr.findByteFrom p hay (min start (min stop hay.size)).toUSize
    (min stop hay.size).toUSize hle = r at key
  obtain ⟨k1, k2, k3, k4⟩ := key
  simp only [e1, e2] at k1 k2 k3 k4
  have hc : r < (min stop hay.size).toUSize ↔ r.toNat < min stop hay.size := by
    rw [USize.lt_iff_toNat_lt, e1]
  simp only [hc]
  unfold IsFirst
  constructor
  · intro h
    split at h
    · next hr =>
      cases h
      exact ⟨by omega, hr, k3 hr, fun j h1 h2 => k4 j (by omega) h2⟩
    · simp at h
  · rintro ⟨a, b, c, d⟩
    have hr : r.toNat = i := by
      rcases Nat.lt_trichotomy r.toNat i with hlt | heq | hgt
      · have h1 := k3 (by omega)
        have h2 := d r.toNat (by omega) hlt
        rw [h1] at h2; exact absurd h2 (by decide)
      · exact heq
      · have h1 := k4 i (by omega) hgt
        rw [c] at h1; exact absurd h1 (by decide)
    rw [hr]
    simp [b]

theorem findByte_eq_none_iff (p : UInt8 → Bool) (hay : ByteArray) (start stop : Nat)
    (hsz : hay.size < USize.size) :
    Memchr.findByte p hay start stop = none ↔
      ∀ j, start ≤ j → j < min stop hay.size → p hay[j]! = false := by
  have ht : min stop hay.size < USize.size := by omega
  have hs : min start (min stop hay.size) < USize.size := by omega
  have e1 := toUSize_toNat _ ht
  have e2 := toUSize_toNat _ hs
  have hle : (min stop hay.size).toUSize.toNat ≤ hay.size := by omega
  have key := findByteFrom_spec p hay (min stop hay.size).toUSize hle _
    (min start (min stop hay.size)).toUSize rfl (by omega)
  unfold Memchr.findByte Memchr.clamp
  simp only [hle, dite_true]
  generalize Memchr.findByteFrom p hay (min start (min stop hay.size)).toUSize
    (min stop hay.size).toUSize hle = r at key
  obtain ⟨k1, k2, k3, k4⟩ := key
  simp only [e1, e2] at k1 k2 k3 k4
  have hc : r < (min stop hay.size).toUSize ↔ r.toNat < min stop hay.size := by
    rw [USize.lt_iff_toNat_lt, e1]
  simp only [hc]
  constructor
  · intro h j h1 h2
    split at h
    · simp at h
    · exact k4 j (by omega) (by omega)
  · intro h
    split
    · next hr =>
      have := h r.toNat (by omega) hr
      rw [k3 hr] at this; exact absurd this (by decide)
    · rfl

theorem rfindByte_eq_some_iff (p : UInt8 → Bool) (hay : ByteArray) (start stop i : Nat)
    (hsz : hay.size < USize.size) :
    Memchr.rfindByte p hay start stop = some i ↔ IsLast p hay start (min stop hay.size) i := by
  have ht : min stop hay.size < USize.size := by omega
  have hs : min start (min stop hay.size) < USize.size := by omega
  have e1 := toUSize_toNat _ ht
  have e2 := toUSize_toNat _ hs
  have hle : (min stop hay.size).toUSize.toNat ≤ hay.size := by omega
  have key := rfindByteFrom_spec p hay (min start (min stop hay.size)).toUSize
    (min stop hay.size).toUSize _ (min stop hay.size).toUSize hle rfl (Nat.le_refl _)
  unfold Memchr.rfindByte Memchr.clamp
  simp only [hle, dite_true]
  generalize Memchr.rfindByteFrom p hay (min start (min stop hay.size)).toUSize
    (min stop hay.size).toUSize (min stop hay.size).toUSize hle = r at key
  have hc : r < (min stop hay.size).toUSize ↔ r.toNat < min stop hay.size := by
    rw [USize.lt_iff_toNat_lt, e1]
  simp only [e1, e2] at key
  simp only [hc]
  unfold IsLast
  constructor
  · intro h
    split at h
    · next hr =>
      cases h
      rcases key with ⟨a, b, c, d⟩ | ⟨a, b⟩
      · exact ⟨by omega, b, c, d⟩
      · rw [a, e1] at hr
        exact absurd hr (Nat.lt_irrefl _)
    · simp at h
  · rintro ⟨a, b, c, d⟩
    rcases key with ⟨k1, k2, k3, k4⟩ | ⟨k1, k2⟩
    · have hr : r.toNat = i := by
        rcases Nat.lt_trichotomy r.toNat i with hlt | heq | hgt
        · have h2 := k4 i hlt b
          rw [c] at h2; exact absurd h2 (by decide)
        · exact heq
        · have h1 := d r.toNat hgt k2
          rw [k3] at h1; exact absurd h1 (by decide)
      simp [hr, b]
    · have := k2 i (by omega) b
      rw [c] at this; exact absurd this (by decide)

theorem rfindByte_eq_none_iff (p : UInt8 → Bool) (hay : ByteArray) (start stop : Nat)
    (hsz : hay.size < USize.size) :
    Memchr.rfindByte p hay start stop = none ↔
      ∀ j, start ≤ j → j < min stop hay.size → p hay[j]! = false := by
  have ht : min stop hay.size < USize.size := by omega
  have hs : min start (min stop hay.size) < USize.size := by omega
  have e1 := toUSize_toNat _ ht
  have e2 := toUSize_toNat _ hs
  have hle : (min stop hay.size).toUSize.toNat ≤ hay.size := by omega
  have key := rfindByteFrom_spec p hay (min start (min stop hay.size)).toUSize
    (min stop hay.size).toUSize _ (min stop hay.size).toUSize hle rfl (Nat.le_refl _)
  unfold Memchr.rfindByte Memchr.clamp
  simp only [hle, dite_true]
  generalize Memchr.rfindByteFrom p hay (min start (min stop hay.size)).toUSize
    (min stop hay.size).toUSize (min stop hay.size).toUSize hle = r at key
  have hc : r < (min stop hay.size).toUSize ↔ r.toNat < min stop hay.size := by
    rw [USize.lt_iff_toNat_lt, e1]
  simp only [e1, e2] at key
  simp only [hc]
  constructor
  · intro h j h1 h2
    split at h
    · simp at h
    · rcases key with ⟨a, b, c, d⟩ | ⟨a, b⟩
      · omega
      · exact b j (by omega) h2
  · intro h
    split
    · next hr =>
      rcases key with ⟨a, b, c, d⟩ | ⟨a, b⟩
      · have := h r.toNat (by omega) hr
        rw [c] at this; exact absurd this (by decide)
      · rw [a, e1] at hr
        exact absurd hr (Nat.lt_irrefl _)
    · rfl

theorem memchr_eq_some_iff (b : UInt8) (hay : ByteArray) (start stop i : Nat)
    (hsz : hay.size < USize.size) :
    memchr b hay start stop = some i ↔ IsFirst (· == b) hay start (min stop hay.size) i := by
  unfold memchr
  exact findByte_eq_some_iff _ hay start stop i hsz

/-- info: 'Leangrep.Memchr.memchr_eq_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms memchr_eq_some_iff

theorem memchr_eq_none_iff (b : UInt8) (hay : ByteArray) (start stop : Nat)
    (hsz : hay.size < USize.size) :
    memchr b hay start stop = none ↔ ∀ j, start ≤ j → j < min stop hay.size → hay[j]! ≠ b := by
  unfold memchr
  rw [findByte_eq_none_iff _ hay start stop hsz]
  simp [beq_eq_false_iff_ne]

/-- info: 'Leangrep.Memchr.memchr_eq_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms memchr_eq_none_iff

theorem memchr2_eq_some_iff (b1 b2 : UInt8) (hay : ByteArray) (start stop i : Nat)
    (hsz : hay.size < USize.size) :
    memchr2 b1 b2 hay start stop = some i ↔
      IsFirst (fun x => x == b1 || x == b2) hay start (min stop hay.size) i := by
  unfold memchr2
  exact findByte_eq_some_iff _ hay start stop i hsz

/-- info: 'Leangrep.Memchr.memchr2_eq_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms memchr2_eq_some_iff

theorem memchr3_eq_some_iff (b1 b2 b3 : UInt8) (hay : ByteArray) (start stop i : Nat)
    (hsz : hay.size < USize.size) :
    memchr3 b1 b2 b3 hay start stop = some i ↔
      IsFirst (fun x => x == b1 || x == b2 || x == b3) hay start (min stop hay.size) i := by
  unfold memchr3
  exact findByte_eq_some_iff _ hay start stop i hsz

/-- info: 'Leangrep.Memchr.memchr3_eq_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms memchr3_eq_some_iff

theorem memrchr_eq_some_iff (b : UInt8) (hay : ByteArray) (start stop i : Nat)
    (hsz : hay.size < USize.size) :
    memrchr b hay start stop = some i ↔ IsLast (· == b) hay start (min stop hay.size) i := by
  unfold memrchr
  exact rfindByte_eq_some_iff _ hay start stop i hsz

/-- info: 'Leangrep.Memchr.memrchr_eq_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms memrchr_eq_some_iff

theorem memrchr_eq_none_iff (b : UInt8) (hay : ByteArray) (start stop : Nat)
    (hsz : hay.size < USize.size) :
    memrchr b hay start stop = none ↔ ∀ j, start ≤ j → j < min stop hay.size → hay[j]! ≠ b := by
  unfold memrchr
  rw [rfindByte_eq_none_iff _ hay start stop hsz]
  simp [beq_eq_false_iff_ne]

/-- info: 'Leangrep.Memchr.memrchr_eq_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms memrchr_eq_none_iff

theorem memrchr2_eq_some_iff (b1 b2 : UInt8) (hay : ByteArray) (start stop i : Nat)
    (hsz : hay.size < USize.size) :
    memrchr2 b1 b2 hay start stop = some i ↔
      IsLast (fun x => x == b1 || x == b2) hay start (min stop hay.size) i := by
  unfold memrchr2
  exact rfindByte_eq_some_iff _ hay start stop i hsz

/-- info: 'Leangrep.Memchr.memrchr2_eq_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms memrchr2_eq_some_iff

theorem memrchr3_eq_some_iff (b1 b2 b3 : UInt8) (hay : ByteArray) (start stop i : Nat)
    (hsz : hay.size < USize.size) :
    memrchr3 b1 b2 b3 hay start stop = some i ↔
      IsLast (fun x => x == b1 || x == b2 || x == b3) hay start (min stop hay.size) i := by
  unfold memrchr3
  exact rfindByte_eq_some_iff _ hay start stop i hsz

/-- info: 'Leangrep.Memchr.memrchr3_eq_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms memrchr3_eq_some_iff

end Leangrep.Memchr
