import Leangrep.Searcher.Lines
import LeangrepProofs.Memchr

/-!
# Lines: `LineStep.next`, `Lines.locate` and `Lines.countRange`

Proofs about `Leangrep/Searcher/Lines.lean` (`searcher/src/lines.rs`). `IsLine t bytes stop s e`
says `[s, e)` is a line of `bytes[.. stop]`: not empty, no terminator before its last byte, and
it ends with a terminator or at `stop`.

Main theorems:
* `LineStep.next_spec`: `next` returns `none` exactly when the range is empty, and otherwise the
  line that starts at `pos` (an `IsLine`) with the stepper moved to its end.
* `locate_zero_spec`: `Lines.locate` on the zero-width range at `i` returns the line that holds
  `i`: an `IsLine` that starts at 0 or just after a terminator.

* `countRange_eq` and `count_eq` (P13.11): `Lines.countRange` and `Lines.count` count the bytes equal
  to the terminator in the range, by induction on the `USize` loop `Lines.countFrom` (its result is
  `acc` plus the matches, and does not wrap).

The two line theorems go through `memchr_eq_some_iff`, `memchr_eq_none_iff`, `memrchr_eq_some_iff` and
`memrchr_eq_none_iff` of `LeangrepProofs/Memchr.lean`.
-/

namespace Leangrep.Searcher
open Leangrep.Matcher

/-- `[s, e)` is a line of `bytes[.. stop]` for the terminator `t`: not empty, no terminator before
its last byte, and it ends with a terminator or at `stop`. -/
def IsLine (t : UInt8) (bytes : ByteArray) (stop s e : Nat) : Prop :=
  s < e ∧ e ≤ stop ∧ (∀ j, s ≤ j → j + 1 < e → bytes[j]! ≠ t) ∧ (bytes[e - 1]! = t ∨ e = stop)

theorem LineStep.next_spec (st : LineStep) (bytes : ByteArray) (h : st.end ≤ bytes.size)
    (hsz : bytes.size < USize.size) :
    (st.next bytes = none ↔ st.end ≤ st.pos) ∧
    (∀ s e st', st.next bytes = some ((s, e), st') →
      s = st.pos ∧ IsLine st.lineTerm bytes st.end s e ∧ st' = { st with pos := e }) := by
  have hmin : min st.end bytes.size = st.end := Nat.min_eq_left h
  unfold LineStep.next
  cases hm : Memchr.memchr st.lineTerm bytes st.pos st.end with
  | some i =>
    rw [Memchr.memchr_eq_some_iff _ _ _ _ _ hsz, hmin] at hm
    obtain ⟨h1, h2, h3, h4⟩ := hm
    refine ⟨?_, ?_⟩
    · simp only [reduceCtorEq, false_iff]; omega
    · intro s e st' hs
      simp only [Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hs
      refine ⟨rfl, ⟨by omega, by omega, ?_, Or.inl ?_⟩, rfl⟩
      · intro j hj1 hj2
        have := h4 j hj1 (by omega)
        simpa using this
      · simpa using h3
  | none =>
    rw [Memchr.memchr_eq_none_iff _ _ _ _ hsz, hmin] at hm
    by_cases hp : st.pos < st.end
    · simp only [hp, ite_true]
      refine ⟨by simp; omega, ?_⟩
      intro s e st' hs
      simp only [Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hs
      refine ⟨rfl, ⟨hp, Nat.le_refl _, ?_, Or.inr rfl⟩, rfl⟩
      intro j hj1 hj2
      exact hm j hj1 (by omega)
    · simp only [hp, ite_false]
      refine ⟨by simp; omega, ?_⟩
      intro s e st' hs
      simp at hs

/-- info: 'Leangrep.Searcher.LineStep.next_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LineStep.next_spec

/-- `locate` on the zero-width range the fast path passes: the line that holds offset `i`. -/
theorem locate_zero_spec (bytes : ByteArray) (t : UInt8) (i : Nat) (hi : i < bytes.size)
    (hsz : bytes.size < USize.size) :
    let l := Lines.locate bytes t (Match.zero i)
    l.start ≤ i ∧ i < l.end ∧ IsLine t bytes bytes.size l.start l.end ∧
      (l.start = 0 ∨ bytes[l.start - 1]! = t) := by
  have hmin : min i bytes.size = i := Nat.min_eq_left (Nat.le_of_lt hi)
  have hmin2 : min bytes.size bytes.size = bytes.size := Nat.min_self _
  -- the start `a`
  obtain ⟨a, ha, haI, haT, hP⟩ : ∃ a, ((Memchr.memrchr t bytes 0 i).map (· + 1) |>.getD 0) = a ∧
      a ≤ i ∧ (a = 0 ∨ bytes[a - 1]! = t) ∧ ∀ j, a ≤ j → j < i → bytes[j]! ≠ t := by
    cases hr : Memchr.memrchr t bytes 0 i with
    | some k =>
      rw [Memchr.memrchr_eq_some_iff _ _ _ _ _ hsz, hmin] at hr
      obtain ⟨_, h2, h3, h4⟩ := hr
      refine ⟨k + 1, rfl, by omega, Or.inr (by simpa using h3), ?_⟩
      intro j hj1 hj2
      have := h4 j (by omega) hj2
      simpa using this
    | none =>
      rw [Memchr.memrchr_eq_none_iff _ _ _ _ hsz, hmin] at hr
      exact ⟨0, rfl, by omega, Or.inl rfl, fun j _ hj => hr j (by omega) hj⟩
  have hc : ¬ (i > a ∧ bytes[i - 1]! == t) := by
    rintro ⟨h1, h2⟩
    exact hP (i - 1) (by omega) (by omega) (by simpa using h2)
  -- the end `e`
  obtain ⟨e, he, haE, heS, hQ, hT⟩ : ∃ e, ((Memchr.memchr t bytes i).map (· + 1) |>.getD bytes.size) = e ∧
      i < e ∧ e ≤ bytes.size ∧ (∀ j, i ≤ j → j + 1 < e → bytes[j]! ≠ t) ∧
      (bytes[e - 1]! = t ∨ e = bytes.size) := by
    cases hr : Memchr.memchr t bytes i with
    | some k =>
      rw [Memchr.memchr_eq_some_iff _ _ _ _ _ hsz, hmin2] at hr
      obtain ⟨h1, h2, h3, h4⟩ := hr
      refine ⟨k + 1, rfl, by omega, by omega, ?_, Or.inl (by simpa using h3)⟩
      intro j hj1 hj2
      have := h4 j hj1 (by omega)
      simpa using this
    | none =>
      rw [Memchr.memchr_eq_none_iff _ _ _ _ hsz, hmin2] at hr
      exact ⟨bytes.size, rfl, hi, Nat.le_refl _, fun j hj1 hj2 => hr j hj1 (by omega), Or.inr rfl⟩
  intro l
  have hl : l = Match.new a e := by
    show Lines.locate bytes t (Match.zero i) = _
    unfold Lines.locate
    simp only [Match.zero]
    have hc' : ¬ ((decide (i > a) && bytes[i - 1]! == t) = true) := by simpa using hc
    simp only [ha, he, hc', Bool.false_eq_true, ite_false]
  rw [hl]
  have hae : a ≤ e := by omega
  simp only [Match.new, hae, ite_true]
  refine ⟨haI, haE, ⟨by omega, heS, ?_, hT⟩, haT⟩
  intro j hj1 hj2
  by_cases hji : j < i
  · exact hP j hj1 hji
  · exact hQ j (by omega) hj2

/-- info: 'Leangrep.Searcher.locate_zero_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms locate_zero_spec

/-- A list count over `range (m + 1)` peels its first index. -/
private theorem length_filter_range_succ (p : Nat → Bool) (m : Nat) :
    ((List.range (m + 1)).filter p).length =
      (if p 0 then 1 else 0) + ((List.range m).filter fun d => p (d + 1)).length := by
  rw [List.range_succ_eq_map, List.filter_cons]
  by_cases h : p 0 = true
  · simp [h, List.filter_map, Function.comp_def]; omega
  · simp [h, List.filter_map, Function.comp_def]

/-- `Lines.countFrom` adds the matching indices of `[i, stop)` to `acc`; the sum stays below
`USize.size`, so it does not wrap. -/
private theorem countFrom_spec (t : UInt8) (bytes : ByteArray) (stop : USize)
    (h : stop.toNat ≤ bytes.size) :
    ∀ (n : Nat) (i acc : USize), stop.toNat - i.toNat = n → i.toNat ≤ stop.toNat →
      acc.toNat + n < USize.size →
      (Lines.countFrom t bytes i stop h acc).toNat =
        acc.toNat + ((List.range n).filter fun d => bytes[i.toNat + d]! == t).length := by
  intro n
  induction n with
  | zero =>
    intro i acc hn hle _
    have hi : ¬ i < stop := by rw [USize.lt_iff_toNat_lt]; omega
    rw [Lines.countFrom]; simp [hi]
  | succ n ih =>
    intro i acc hn hle hacc
    have hi : i < stop := by rw [USize.lt_iff_toNat_lt]; omega
    have hlt := USize.lt_iff_toNat_lt.mp hi
    have hs := Leangrep.Proofs.toNat_succ_of_lt i stop hi
    have hu := Leangrep.Proofs.uget_eq bytes i (Nat.lt_of_lt_of_le hlt h)
    rw [Lines.countFrom]; simp only [hi, dite_true, hu]
    rw [length_filter_range_succ]
    have e : ∀ d, bytes[(i + 1).toNat + d]! = bytes[i.toNat + (d + 1)]! := by
      intro d; rw [hs]; congr 1; omega
    by_cases hb : (bytes[i.toNat]! == t) = true
    · have hacc1 : (acc + 1).toNat = acc.toNat + 1 := by
        rw [USize.toNat_add]
        have h1 : (1 : USize).toNat = 1 := by simp
        rw [h1]; exact Nat.mod_eq_of_lt (by have := USize.size_eq_two_pow; omega)
      simp only [hb, ite_true, Nat.add_zero]
      rw [ih (i + 1) (acc + 1) (by omega) (by omega) (by omega), hacc1]
      simp only [e]; omega
    · have hb' : (bytes[i.toNat]! == t) = false := by simpa using hb
      simp only [hb', Bool.false_eq_true, ite_false]
      rw [ih (i + 1) acc (by omega) (by omega) (by omega)]
      simp only [e, hb', Bool.false_eq_true, ite_false, Nat.add_zero]
      omega

theorem countRange_eq (bytes : ByteArray) (t : UInt8) (start stop : Nat) (hsz : bytes.size < USize.size) :
    Lines.countRange bytes t start stop =
      ((List.range (min stop bytes.size - start)).filter fun d => bytes[start + d]! == t).length := by
  have ht : min stop bytes.size < USize.size := by omega
  have hs : min start (min stop bytes.size) < USize.size := by omega
  have e1 : (min stop bytes.size).toUSize.toNat = min stop bytes.size := by
    simp [Nat.toUSize, Nat.mod_eq_of_lt ht]
  have e2 : (min start (min stop bytes.size)).toUSize.toNat = min start (min stop bytes.size) := by
    simp [Nat.toUSize, Nat.mod_eq_of_lt hs]
  have hle : (min stop bytes.size).toUSize.toNat ≤ bytes.size := by omega
  unfold Lines.countRange
  simp only [hle, dite_true]
  have hn : (min stop bytes.size).toUSize.toNat - (min start (min stop bytes.size)).toUSize.toNat =
      min stop bytes.size - start := by rw [e1, e2]; omega
  rw [countFrom_spec t bytes _ hle (min stop bytes.size - start) _ 0 hn (by rw [e1, e2]; omega) (by simp; omega), e2]
  have hst : min start (min stop bytes.size) = start ∨ min stop bytes.size - start = 0 := by omega
  rcases hst with h | h
  · rw [h]; simp
  · rw [h]; simp

/-- info: 'Leangrep.Searcher.countRange_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms countRange_eq

/-- For P13.11, where `count` becomes `countRange`: a `USize` loop, exact below `USize.size`. -/
theorem count_eq (bytes : ByteArray) (t : UInt8) (hsz : bytes.size < USize.size) :
    Lines.count bytes t = ((List.range bytes.size).filter fun i => bytes[i]! == t).length := by
  show Lines.countRange bytes t = _
  rw [countRange_eq bytes t 0 bytes.size hsz]
  simp

/-- info: 'Leangrep.Searcher.count_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms count_eq

end Leangrep.Searcher
