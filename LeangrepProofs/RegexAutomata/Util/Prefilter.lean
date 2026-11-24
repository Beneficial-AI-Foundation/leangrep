import Leangrep.RegexAutomata.Util.Prefilter
import LeangrepProofs.Memchr

/-!
# Proofs about `Leangrep/RegexAutomata/Util/Prefilter.lean` (PLAN.md P13.13 and its tasks)

A prefilter's `find` has three kinds of caller, and each needs a different fact (PLAN.md P13.13):
`OccursIn` says what it is for a needle to occur in a span, `Choice.find_exact` is the exact
leftmost-first span, `Choice.find_sound_skip` is "no needle occurs before the candidate".

P13.13 proves the first case, `Choice.find_memchr_exact`: `find_exact` for a `Choice.memchr`
(one needle of one byte). It carries the hypothesis `hay.size < USize.size` that
`Memchr.memchr_eq_some_iff` needs (true of every array at run time, not provable in Lean); the
general statement needs it too (DECISIONS.md PR-17).

Main theorem: `Choice.find_memchr_exact`. Helpers: `Choice.new_eq_memchr` (what `Choice.new`
returning `.memchr b` says of the needles) and `occursIn_single` (`OccursIn` for a one-byte needle).
-/

namespace Leangrep.RegexAutomata.Util

/-- A needle occurs in `hay` at `p`, inside `span`. -/
def OccursIn (needle hay : ByteArray) (span : Span) (p : Nat) : Prop :=
  span.start ≤ p ∧ p + needle.size ≤ min span.end hay.size ∧ ∀ j, j < needle.size → hay[p + j]! = needle[j]!

/-- `OccursIn` for a needle of one byte `b`. -/
theorem occursIn_single (needle hay : ByteArray) (span : Span) (p : Nat) (hn : needle.size = 1) :
    OccursIn needle hay span p ↔ span.start ≤ p ∧ p < min span.end hay.size ∧ hay[p]! = needle[0]! := by
  unfold OccursIn
  rw [hn]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, by omega, by simpa using h3 0 (by omega)⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, by omega, fun j hj => ?_⟩
    have : j = 0 := by omega
    subst this
    simpa using h3

private theorem failure_none {α : Type} : (failure : Option α) = none := rfl

private theorem memchrNew_eq (needles : Array ByteArray) (b : UInt8)
    (h : Prefilter.Choice.memchrNew needles = some (.memchr b)) :
    needles.size = 1 ∧ needles[0]!.size = 1 ∧ needles[0]![0]! = b := by
  unfold Prefilter.Choice.memchrNew at h
  by_cases hg : (needles.size == 1 && needles[0]!.size == 1) = true
  · simp [guard, hg] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at hg
    exact ⟨hg.1, hg.2, h⟩
  · simp [guard, hg, failure_none] at h

private theorem memchr2New_ne (needles : Array ByteArray) (b : UInt8) :
    Prefilter.Choice.memchr2New needles ≠ some (.memchr b) := by
  unfold Prefilter.Choice.memchr2New
  by_cases hg : (needles.size == 2 && needles.all (·.size == 1)) = true <;> simp [guard, hg, failure_none]

private theorem memchr3New_ne (needles : Array ByteArray) (b : UInt8) :
    Prefilter.Choice.memchr3New needles ≠ some (.memchr b) := by
  unfold Prefilter.Choice.memchr3New
  by_cases hg : (needles.size == 3 && needles.all (·.size == 1)) = true <;> simp [guard, hg, failure_none]

private theorem memmemNew_ne (needles : Array ByteArray) (b : UInt8) :
    Prefilter.Choice.memmemNew needles ≠ some (.memchr b) := by
  unfold Prefilter.Choice.memmemNew
  by_cases hg : (needles.size == 1) = true <;> simp [guard, hg, failure_none]

private theorem byteSetNew_ne (needles : Array ByteArray) (b : UInt8) :
    Prefilter.Choice.byteSetNew needles ≠ some (.memchr b) := by
  unfold Prefilter.Choice.byteSetNew
  by_cases hg : (needles.all (·.size == 1)) = true <;> simp [guard, hg, failure_none]

private theorem rabinKarpNew_ne (needles : Array ByteArray) (b : UInt8) :
    Prefilter.Choice.rabinKarpNew needles ≠ some (.memchr b) := by
  unfold Prefilter.Choice.rabinKarpNew
  cases AhoCorasick.Packed.RabinKarp.new needles <;> simp

/-- `Choice.new` returns `.memchr b` only for one needle of one byte, `b`. -/
theorem Choice.new_eq_memchr (kind : MatchKind) (needles : Array ByteArray) (b : UInt8)
    (hc : Prefilter.Choice.new kind needles = some (.memchr b)) :
    needles.size = 1 ∧ needles[0]!.size = 1 ∧ needles[0]![0]! = b := by
  unfold Prefilter.Choice.new at hc
  split at hc
  · exact absurd hc (by simp)
  · cases h1 : Prefilter.Choice.memchrNew needles with
    | some x =>
      rw [h1] at hc
      simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.some_or, Option.some.injEq] at hc
      rw [hc] at h1
      exact memchrNew_eq needles b h1
    | none =>
      rw [h1] at hc
      simp [memchr2New_ne, memchr3New_ne, memmemNew_ne, byteSetNew_ne, rabinKarpNew_ne] at hc

/-- `Choice.find_exact` (PLAN.md P13.13, not proved in general yet: P13.26) for the `.memchr` prefilter, which `Choice.new` builds for one needle
of one byte. The choice is `c`, with `hb : c = .memchr b`, so that the conclusion is `find_exact`'s,
word for word, and the general theorem will be `cases c` with `rfl` here. `hsz` is the one addition. -/
theorem Choice.find_memchr_exact (kind : MatchKind) (needles : Array ByteArray) (c : Prefilter.Choice)
    (hc : Prefilter.Choice.new kind needles = some c) (b : UInt8) (hb : c = .memchr b)
    (hay : ByteArray) (span sp : Span) (hsz : hay.size < USize.size) :
    c.find hay span = some sp ↔
      ∃ id, id < needles.size ∧ OccursIn needles[id]! hay span sp.start ∧
        sp.end = sp.start + needles[id]!.size ∧
        (∀ p id', p < sp.start → id' < needles.size → ¬ OccursIn needles[id']! hay span p) ∧
        (∀ id', id' < id → ¬ OccursIn needles[id']! hay span sp.start) := by
  subst hb
  obtain ⟨hsize, hn, hb0⟩ := Choice.new_eq_memchr kind needles b hc
  have hocc : ∀ p, OccursIn needles[0]! hay span p ↔
      span.start ≤ p ∧ p < min span.end hay.size ∧ hay[p]! = b := by
    intro p
    rw [occursIn_single _ _ _ _ hn, hb0]
  have hmem := Memchr.memchr_eq_some_iff b hay span.start span.end
  simp only [Prefilter.Choice.find]
  constructor
  · intro h
    cases hm : Memchr.memchr b hay span.start span.end with
    | none => simp [hm] at h
    | some i =>
      rw [hm] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      obtain ⟨h1, h2, h3, h4⟩ := (hmem i hsz).1 hm
      refine ⟨0, by omega, ?_, ?_, ?_, fun id' hid' => absurd hid' (Nat.not_lt_zero _)⟩
      · exact (hocc i).2 ⟨h1, h2, by simpa using h3⟩
      · simp [hn]
      · intro p id' hp hid' ho
        have : id' = 0 := by omega
        subst this
        obtain ⟨g1, g2, g3⟩ := (hocc p).1 ho
        have := h4 p g1 hp
        simp [g3] at this
  · rintro ⟨id, hid, ho, he, hno, -⟩
    have hid0 : id = 0 := by omega
    subst hid0
    obtain ⟨g1, g2, g3⟩ := (hocc sp.start).1 ho
    have hm : Memchr.memchr b hay span.start span.end = some sp.start := by
      refine (hmem sp.start hsz).2 ⟨g1, g2, by simpa using g3, fun j hj1 hj2 => ?_⟩
      show (hay[j]! == b) = false
      cases hh : (hay[j]! == b)
      · rfl
      · have hjb : hay[j]! = b := by simpa using hh
        exact absurd ((hocc j).2 ⟨hj1, by omega, hjb⟩) (hno j 0 hj2 (by omega))
    rw [hm]
    have : sp.end = sp.start + 1 := by simpa [hn] using he
    cases sp
    simp_all

/-- info: 'Leangrep.RegexAutomata.Util.Choice.find_memchr_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Choice.find_memchr_exact

end Leangrep.RegexAutomata.Util
