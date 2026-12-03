import CODE.Leangrep.Memchr
import PROOF.LeangrepProofs.Basic
import SPEC.LeangrepSpec.Defs.Memchr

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

PLAN.md P13.28: `Prefilter.find_le_of_occurs` (namespace `Leangrep.Memchr.memmem`, at the end): the
packed-pair prefilter inside Two-Way returns a candidate in `[pos, p]` whenever the needle occurs
at `p` and the pair is well formed (`hpf`); the proof is an induction on `stop - i` over
`Prefilter.find.go`, from `memchr_eq_some_iff` and `memchr_eq_none_iff`.

PLAN.md P13.29: the prefilters `Finder.new` builds are well formed, so the statement applies to them.
`Pair.new_lt` (the loop of `Pair.new` keeps both indices below `needle.size`, by `forIn_id_invariant`, an
induction on the list), `Prefilter.fallback_wf` (by unfolding), and `Finder.new_find_le_of_occurs`
(`find_le_of_occurs` for every prefilter of a `Finder.new` two-way kind).
-/

namespace Leangrep.Memchr
open Leangrep.Proofs

-- (a definition the specs are stated with: moved to `SPEC/LeangrepSpec/Defs/Memchr.lean`)

-- (a definition the specs are stated with: moved to `SPEC/LeangrepSpec/Defs/Memchr.lean`)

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

/-- primary-spec (memchr): `memchr` returns exactly the first position in the range that holds the byte (so `none` when
none does). -/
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

/-- primary-spec (memchr): `memchr2` returns exactly the first position in the range that holds either byte. -/
theorem memchr2_eq_some_iff (b1 b2 : UInt8) (hay : ByteArray) (start stop i : Nat)
    (hsz : hay.size < USize.size) :
    memchr2 b1 b2 hay start stop = some i ↔
      IsFirst (fun x => x == b1 || x == b2) hay start (min stop hay.size) i := by
  unfold memchr2
  exact findByte_eq_some_iff _ hay start stop i hsz

/-- info: 'Leangrep.Memchr.memchr2_eq_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms memchr2_eq_some_iff

/-- primary-spec (memchr): `memchr3` returns exactly the first position in the range that holds one of the
three bytes. -/
theorem memchr3_eq_some_iff (b1 b2 b3 : UInt8) (hay : ByteArray) (start stop i : Nat)
    (hsz : hay.size < USize.size) :
    memchr3 b1 b2 b3 hay start stop = some i ↔
      IsFirst (fun x => x == b1 || x == b2 || x == b3) hay start (min stop hay.size) i := by
  unfold memchr3
  exact findByte_eq_some_iff _ hay start stop i hsz

/-- info: 'Leangrep.Memchr.memchr3_eq_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms memchr3_eq_some_iff

/-- primary-spec (memchr): `memrchr` returns exactly the last position in the range that holds the byte (so `none` when
none does). -/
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

/-- primary-spec (memchr): `memrchr2` returns exactly the last position in the range that holds either byte. -/
theorem memrchr2_eq_some_iff (b1 b2 : UInt8) (hay : ByteArray) (start stop i : Nat)
    (hsz : hay.size < USize.size) :
    memrchr2 b1 b2 hay start stop = some i ↔
      IsLast (fun x => x == b1 || x == b2) hay start (min stop hay.size) i := by
  unfold memrchr2
  exact rfindByte_eq_some_iff _ hay start stop i hsz

/-- info: 'Leangrep.Memchr.memrchr2_eq_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms memrchr2_eq_some_iff

/-- primary-spec (memchr): `memrchr3` returns exactly the last position in the range that holds one of the
three bytes. -/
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

namespace Leangrep.Memchr.memmem

/-- primary-spec (memchr): the packed-pair prefilter of a well-formed pair returns a candidate at or before the needle's
first occurrence, so it never skips one.
The packed-pair prefilter's candidate is not after the first occurrence: if the needle occurs at
`p ≥ pos` inside `hay[pos:stop]` and `pf` is a well-formed pair of the needle (two indices inside it,
two bytes the needle's), `Prefilter.find` returns some `c` with `pos ≤ c ≤ p`. -/
theorem Prefilter.find_le_of_occurs (pf : Prefilter) (needle hay : ByteArray) (pos stop p : Nat)
    (hpf : pf.index1 < needle.size ∧ pf.index2 < needle.size ∧
      pf.byte1 = needle[pf.index1]! ∧ pf.byte2 = needle[pf.index2]!)
    (hsz : hay.size < USize.size) (hstop : stop ≤ hay.size)
    (hocc : pos ≤ p ∧ p + needle.size ≤ stop ∧ ∀ j, j < needle.size → hay[p + j]! = needle[j]!) :
    ∃ c, pf.find hay pos stop = some c ∧ pos ≤ c ∧ c ≤ p := by
  obtain ⟨hpos, hps, hmatch⟩ := hocc
  obtain ⟨h1, h2, hb1, hb2⟩ := hpf
  have e1 : hay[p + pf.index1]! = pf.byte1 := by rw [hmatch _ h1, hb1]
  have e2 : hay[p + pf.index2]! = pf.byte2 := by rw [hmatch _ h2, hb2]
  have key : ∀ (n i : Nat), stop - i ≤ n → i ≤ p + pf.index1 →
      ∃ c, Prefilter.find.go pf hay pos stop i = some c ∧ pos ≤ c ∧ c ≤ p := by
    intro n
    induction n with
    | zero => intro i hn hi; omega
    | succ n ih =>
      intro i hn hi
      have hlt : i < stop := by omega
      have hmem : memchr pf.byte1 hay i stop ≠ none := by
        intro hnone
        rw [memchr_eq_none_iff _ _ _ _ hsz] at hnone
        exact hnone (p + pf.index1) hi (by omega) e1
      obtain ⟨found, hf⟩ := Option.ne_none_iff_exists'.mp hmem
      obtain ⟨hF1, hF2, hF3, hF4⟩ := (memchr_eq_some_iff _ _ _ _ _ hsz).mp hf
      have hfp : found ≤ p + pf.index1 := by
        rcases Nat.lt_or_ge (p + pf.index1) found with hc | hc
        · have := hF4 (p + pf.index1) hi hc
          rw [e1] at this; simp at this
        · exact hc
      rw [Prefilter.find.go]
      simp only [hlt, ite_true, hf]
      have hmax : max (found + 1) (i + 1) = found + 1 := by omega
      simp only [hmax]
      split
      · exact ih (found + 1) (by omega) (by omega)
      · next hge =>
        split
        · next ht => exact ⟨found - pf.index1, rfl, by omega, by omega⟩
        · next ht =>
          have hne : found ≠ p + pf.index1 := by
            intro heq
            apply ht
            have hal : found - pf.index1 + pf.index2 = p + pf.index2 := by omega
            rw [hal, e2]
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_self_eq_true, and_true]
            omega
          exact ih (found + 1) (by omega) (by omega)
  unfold Prefilter.find
  exact key _ pos (Nat.le_refl _) (by omega)

/-- info: 'Leangrep.Memchr.memmem.Prefilter.find_le_of_occurs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Prefilter.find_le_of_occurs

/-- An invariant `P` of a `forIn` over a list in `Id` whose body always yields: if every step from a
state satisfying `P` yields a state satisfying `P`, the result satisfies `P`. (The loop of `Pair.new` is
not a fold: its `if` is outside the `pure`.) -/
theorem forIn_id_invariant {α : Type} (P : α → Prop) (f : Nat → α → Id (ForInStep α)) (l : List Nat)
    (hf : ∀ i ∈ l, ∀ s, P s → ∃ s', f i s = pure (ForInStep.yield s') ∧ P s') (s : α) (hs : P s) :
    P (forIn l s f : Id α) := by
  induction l generalizing s with
  | nil => exact hs
  | cons a l ih =>
    obtain ⟨s', he, hp⟩ := hf a (List.mem_cons_self ..) s hs
    rw [List.forIn_cons, he]
    exact ih (fun i hi => hf i (List.mem_cons_of_mem _ hi)) s' hp

theorem Pair.new_lt (needle : ByteArray) (pair : Pair) (h : Pair.new needle = some pair) :
    pair.index1 < needle.size ∧ pair.index2 < needle.size := by
  unfold Pair.new at h
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, bind_pure_comp] at h
  have key : ∀ (s0 : UInt8 × Nat × UInt8 × Nat), s0.2.1 < needle.size → s0.2.2.2 < needle.size →
      (fun s : UInt8 × Nat × UInt8 × Nat => s.2.1 < needle.size ∧ s.2.2.2 < needle.size)
      (forIn (List.range' 2 ((min needle.size 255 - 2 + 1 - 1) / 1)) s0
        fun i (__s : UInt8 × Nat × UInt8 × Nat) =>
          if rank needle[i]! < rank __s.fst then
            pure (ForInStep.yield (needle[i]!, i, __s.fst, __s.snd.fst))
          else
            if (needle[i]! != __s.fst && decide (rank needle[i]! < rank __s.snd.snd.fst)) = true then
              pure (ForInStep.yield (__s.fst, __s.snd.fst, needle[i]!, i))
            else pure (ForInStep.yield (__s.fst, __s.snd.fst, __s.snd.snd.fst, __s.snd.snd.snd)) :
        Id _) := by
    intro s0 h1 h2
    refine forIn_id_invariant
      (fun s : UInt8 × Nat × UInt8 × Nat => s.2.1 < needle.size ∧ s.2.2.2 < needle.size) _ _ ?_ s0
      ⟨h1, h2⟩
    intro i hi s hs
    have hi' := List.mem_range'.mp hi
    have : i < needle.size := by omega
    split
    · exact ⟨_, rfl, this, hs.1⟩
    · split
      · exact ⟨_, rfl, hs.1, this⟩
      · exact ⟨_, rfl, hs⟩
  split at h
  · simp at h
  · have h2 : 1 < needle.size := by omega
    have h0 : 0 < needle.size := by omega
    split at h
    · have := key (needle[1]!, 1, needle[0]!, 0) h2 h0
      cases (Option.some.inj h)
      exact this
    · have := key (needle[0]!, 0, needle[1]!, 1) h0 h2
      cases (Option.some.inj h)
      exact this

/-- info: 'Leangrep.Memchr.memmem.Pair.new_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pair.new_lt

theorem Prefilter.fallback_wf (pair : Pair) (needle : ByteArray) (pf : Prefilter)
    (h : Prefilter.fallback pair needle = some pf)
    (h1 : pair.index1 < needle.size) (h2 : pair.index2 < needle.size) :
    pf.index1 < needle.size ∧ pf.index2 < needle.size ∧
      pf.byte1 = needle[pf.index1]! ∧ pf.byte2 = needle[pf.index2]! := by
  unfold Prefilter.fallback at h
  dsimp only at h
  split at h
  · simp at h
  · cases (Option.some.inj h)
    exact ⟨h1, h2, rfl, rfl⟩

/-- info: 'Leangrep.Memchr.memmem.Prefilter.fallback_wf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Prefilter.fallback_wf

/-- primary-spec (memchr): the prefilter that `Finder.new` builds never skips an occurrence of the needle; the finder's
own search is not covered (it is assumed, `TwoWayAgrees`). -/
theorem Finder.new_find_le_of_occurs (needle : ByteArray) (tw : TwoWay) (pf : Prefilter)
    (hk : (Finder.new needle).kind = .twoWay tw (some pf)) (hay : ByteArray) (pos stop p : Nat)
    (hsz : hay.size < USize.size) (hstop : stop ≤ hay.size)
    (hocc : pos ≤ p ∧ p + needle.size ≤ stop ∧ ∀ j, j < needle.size → hay[p + j]! = needle[j]!) :
    ∃ c, pf.find hay pos stop = some c ∧ pos ≤ c ∧ c ≤ p := by
  unfold Finder.new at hk
  dsimp only at hk
  split at hk
  · cases hk
  · split at hk
    · cases hk
    · have hpre : (Pair.new needle).bind (Prefilter.fallback · needle) = some pf := by
        injection hk with _ h
      obtain ⟨pair, hp, hf⟩ := Option.bind_eq_some_iff.mp hpre
      obtain ⟨h1, h2⟩ := Pair.new_lt needle pair hp
      exact Prefilter.find_le_of_occurs pf needle hay pos stop p
        (Prefilter.fallback_wf pair needle pf hf h1 h2) hsz hstop hocc

/-- info: 'Leangrep.Memchr.memmem.Finder.new_find_le_of_occurs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Finder.new_find_le_of_occurs

end Leangrep.Memchr.memmem
