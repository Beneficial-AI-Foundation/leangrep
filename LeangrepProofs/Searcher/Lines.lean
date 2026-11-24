import Leangrep.Searcher.Lines
import LeangrepProofs.Memchr

/-!
# Lines: `LineStep.next` and `Lines.locate`

Proofs about `Leangrep/Searcher/Lines.lean` (`searcher/src/lines.rs`). `IsLine t bytes stop s e`
says `[s, e)` is a line of `bytes[.. stop]`: not empty, no terminator before its last byte, and
it ends with a terminator or at `stop`.

Main theorems:
* `LineStep.next_spec`: `next` returns `none` exactly when the range is empty, and otherwise the
  line that starts at `pos` (an `IsLine`) with the stepper moved to its end.
* `locate_zero_spec`: `Lines.locate` on the zero-width range at `i` returns the line that holds
  `i`: an `IsLine` that starts at 0 or just after a terminator.

Both go through `memchr_eq_some_iff`, `memchr_eq_none_iff`, `memrchr_eq_some_iff` and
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

end Leangrep.Searcher
