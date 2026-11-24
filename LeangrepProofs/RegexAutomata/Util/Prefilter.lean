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

P13.22 adds `Choice.find_memchr2_exact` and `Choice.find_memchr3_exact`, the same statement for
`.memchr2` (two one-byte needles) and `.memchr3` (three); with equal bytes (needles `a`, `a`) the
span's `id` is the first needle, as the last conjunct needs.

Main theorems: `Choice.find_memchr_exact`, `Choice.find_memchr2_exact`, `Choice.find_memchr3_exact`.
Helpers: `Choice.new_eq_memchr`, `Choice.new_eq_memchr2`, `Choice.new_eq_memchr3` (what `Choice.new`
returning that constructor says of the needles) and `occursIn_single` (`OccursIn` for a one-byte needle).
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

private theorem memchrNew_ne2 (needles : Array ByteArray) (b1 b2 : UInt8) :
    Prefilter.Choice.memchrNew needles ≠ some (.memchr2 b1 b2) := by
  unfold Prefilter.Choice.memchrNew
  by_cases hg : (needles.size == 1 && needles[0]!.size == 1) = true <;> simp [guard, hg, failure_none]

private theorem memchrNew_ne3 (needles : Array ByteArray) (b1 b2 b3 : UInt8) :
    Prefilter.Choice.memchrNew needles ≠ some (.memchr3 b1 b2 b3) := by
  unfold Prefilter.Choice.memchrNew
  by_cases hg : (needles.size == 1 && needles[0]!.size == 1) = true <;> simp [guard, hg, failure_none]

private theorem memchr2New_ne3 (needles : Array ByteArray) (b1 b2 b3 : UInt8) :
    Prefilter.Choice.memchr2New needles ≠ some (.memchr3 b1 b2 b3) := by
  unfold Prefilter.Choice.memchr2New
  by_cases hg : (needles.size == 2 && needles.all (·.size == 1)) = true <;> simp [guard, hg, failure_none]

private theorem memchr3New_ne2 (needles : Array ByteArray) (b1 b2 : UInt8) :
    Prefilter.Choice.memchr3New needles ≠ some (.memchr2 b1 b2) := by
  unfold Prefilter.Choice.memchr3New
  by_cases hg : (needles.size == 3 && needles.all (·.size == 1)) = true <;> simp [guard, hg, failure_none]

private theorem memmemNew_ne2 (needles : Array ByteArray) (b1 b2 : UInt8) :
    Prefilter.Choice.memmemNew needles ≠ some (.memchr2 b1 b2) := by
  unfold Prefilter.Choice.memmemNew
  by_cases hg : (needles.size == 1) = true <;> simp [guard, hg, failure_none]

private theorem memmemNew_ne3 (needles : Array ByteArray) (b1 b2 b3 : UInt8) :
    Prefilter.Choice.memmemNew needles ≠ some (.memchr3 b1 b2 b3) := by
  unfold Prefilter.Choice.memmemNew
  by_cases hg : (needles.size == 1) = true <;> simp [guard, hg, failure_none]

private theorem byteSetNew_ne2 (needles : Array ByteArray) (b1 b2 : UInt8) :
    Prefilter.Choice.byteSetNew needles ≠ some (.memchr2 b1 b2) := by
  unfold Prefilter.Choice.byteSetNew
  by_cases hg : (needles.all (·.size == 1)) = true <;> simp [guard, hg, failure_none]

private theorem byteSetNew_ne3 (needles : Array ByteArray) (b1 b2 b3 : UInt8) :
    Prefilter.Choice.byteSetNew needles ≠ some (.memchr3 b1 b2 b3) := by
  unfold Prefilter.Choice.byteSetNew
  by_cases hg : (needles.all (·.size == 1)) = true <;> simp [guard, hg, failure_none]

private theorem rabinKarpNew_ne2 (needles : Array ByteArray) (b1 b2 : UInt8) :
    Prefilter.Choice.rabinKarpNew needles ≠ some (.memchr2 b1 b2) := by
  unfold Prefilter.Choice.rabinKarpNew
  cases AhoCorasick.Packed.RabinKarp.new needles <;> simp

private theorem rabinKarpNew_ne3 (needles : Array ByteArray) (b1 b2 b3 : UInt8) :
    Prefilter.Choice.rabinKarpNew needles ≠ some (.memchr3 b1 b2 b3) := by
  unfold Prefilter.Choice.rabinKarpNew
  cases AhoCorasick.Packed.RabinKarp.new needles <;> simp

private theorem memchr2New_eq (needles : Array ByteArray) (b1 b2 : UInt8)
    (h : Prefilter.Choice.memchr2New needles = some (.memchr2 b1 b2)) :
    needles.size = 2 ∧ (∀ i, i < needles.size → needles[i]!.size = 1) ∧
      needles[0]![0]! = b1 ∧ needles[1]![0]! = b2 := by
  unfold Prefilter.Choice.memchr2New at h
  by_cases hg : (needles.size == 2 && needles.all (·.size == 1)) = true
  · simp [guard, hg] at h
    simp only [Bool.and_eq_true, beq_iff_eq, Array.all_eq_true] at hg
    refine ⟨hg.1, fun i hi => ?_, h.1, h.2⟩
    simpa [getElem!_pos, hi] using hg.2 i hi
  · simp [guard, hg, failure_none] at h

private theorem memchr3New_eq (needles : Array ByteArray) (b1 b2 b3 : UInt8)
    (h : Prefilter.Choice.memchr3New needles = some (.memchr3 b1 b2 b3)) :
    needles.size = 3 ∧ (∀ i, i < needles.size → needles[i]!.size = 1) ∧
      needles[0]![0]! = b1 ∧ needles[1]![0]! = b2 ∧ needles[2]![0]! = b3 := by
  unfold Prefilter.Choice.memchr3New at h
  by_cases hg : (needles.size == 3 && needles.all (·.size == 1)) = true
  · simp [guard, hg] at h
    simp only [Bool.and_eq_true, beq_iff_eq, Array.all_eq_true] at hg
    refine ⟨hg.1, fun i hi => ?_, h.1, h.2.1, h.2.2⟩
    simpa [getElem!_pos, hi] using hg.2 i hi
  · simp [guard, hg, failure_none] at h

/-- `Choice.new` returns `.memchr2 b1 b2` only for two needles of one byte, `b1` and `b2`. -/
theorem Choice.new_eq_memchr2 (kind : MatchKind) (needles : Array ByteArray) (b1 b2 : UInt8)
    (hc : Prefilter.Choice.new kind needles = some (.memchr2 b1 b2)) :
    needles.size = 2 ∧ (∀ i, i < needles.size → needles[i]!.size = 1) ∧
      needles[0]![0]! = b1 ∧ needles[1]![0]! = b2 := by
  unfold Prefilter.Choice.new at hc
  split at hc
  · exact absurd hc (by simp)
  · cases h1 : Prefilter.Choice.memchrNew needles with
    | some x =>
      rw [h1] at hc
      simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.some_or, Option.some.injEq] at hc
      rw [hc] at h1
      exact absurd h1 (memchrNew_ne2 needles b1 b2)
    | none =>
      rw [h1] at hc
      cases h2 : Prefilter.Choice.memchr2New needles with
      | some x =>
        rw [h2] at hc
        simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.none_or, Option.some_or,
          Option.some.injEq] at hc
        rw [hc] at h2
        exact memchr2New_eq needles b1 b2 h2
      | none =>
        rw [h2] at hc
        simp [memchr3New_ne2, memmemNew_ne2, byteSetNew_ne2, rabinKarpNew_ne2] at hc

/-- `Choice.new` returns `.memchr3 b1 b2 b3` only for three needles of one byte, `b1`, `b2`, `b3`. -/
theorem Choice.new_eq_memchr3 (kind : MatchKind) (needles : Array ByteArray) (b1 b2 b3 : UInt8)
    (hc : Prefilter.Choice.new kind needles = some (.memchr3 b1 b2 b3)) :
    needles.size = 3 ∧ (∀ i, i < needles.size → needles[i]!.size = 1) ∧
      needles[0]![0]! = b1 ∧ needles[1]![0]! = b2 ∧ needles[2]![0]! = b3 := by
  unfold Prefilter.Choice.new at hc
  split at hc
  · exact absurd hc (by simp)
  · cases h1 : Prefilter.Choice.memchrNew needles with
    | some x =>
      rw [h1] at hc
      simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.some_or, Option.some.injEq] at hc
      rw [hc] at h1
      exact absurd h1 (memchrNew_ne3 needles b1 b2 b3)
    | none =>
      rw [h1] at hc
      cases h2 : Prefilter.Choice.memchr2New needles with
      | some x =>
        rw [h2] at hc
        simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.none_or, Option.some_or,
          Option.some.injEq] at hc
        rw [hc] at h2
        exact absurd h2 (memchr2New_ne3 needles b1 b2 b3)
      | none =>
        rw [h2] at hc
        cases h3 : Prefilter.Choice.memchr3New needles with
        | some x =>
          rw [h3] at hc
          simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.none_or, Option.some_or,
            Option.some.injEq] at hc
          rw [hc] at h3
          exact memchr3New_eq needles b1 b2 b3 h3
        | none =>
          rw [h3] at hc
          simp [memmemNew_ne3, byteSetNew_ne3, rabinKarpNew_ne3] at hc

/-- `Choice.find_exact` (PLAN.md P13.13, not proved in general yet: P13.26) for the `.memchr2` prefilter, which `Choice.new` builds for two needles
of one byte each. As `find_memchr_exact`: `hb : c = .memchr2 b1 b2` restricts the choice, `hsz` is the addition. -/
theorem Choice.find_memchr2_exact (kind : MatchKind) (needles : Array ByteArray) (c : Prefilter.Choice)
    (hc : Prefilter.Choice.new kind needles = some c) (b1 b2 : UInt8) (hb : c = .memchr2 b1 b2)
    (hay : ByteArray) (span sp : Span) (hsz : hay.size < USize.size) :
    c.find hay span = some sp ↔
      ∃ id, id < needles.size ∧ OccursIn needles[id]! hay span sp.start ∧
        sp.end = sp.start + needles[id]!.size ∧
        (∀ p id', p < sp.start → id' < needles.size → ¬ OccursIn needles[id']! hay span p) ∧
        (∀ id', id' < id → ¬ OccursIn needles[id']! hay span sp.start) := by
  subst hb
  obtain ⟨hsize, hn, h0, h1⟩ := Choice.new_eq_memchr2 kind needles b1 b2 hc
  have hocc : ∀ p id, id < needles.size → (OccursIn needles[id]! hay span p ↔
      span.start ≤ p ∧ p < min span.end hay.size ∧ hay[p]! = needles[id]![0]!) :=
    fun p id hid => occursIn_single _ _ _ _ (hn id hid)
  have hmem := Memchr.memchr2_eq_some_iff b1 b2 hay span.start span.end
  simp only [Prefilter.Choice.find]
  constructor
  · intro h
    cases hm : Memchr.memchr2 b1 b2 hay span.start span.end with
    | none => simp [hm] at h
    | some i =>
      rw [hm] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      obtain ⟨g1, g2, g3, g4⟩ := (hmem i hsz).1 hm
      have key : ∀ id, id < 2 → hay[i]! = needles[id]![0]! →
          (∀ id', id' < id → ¬ OccursIn needles[id']! hay span i) →
          ∃ id, id < needles.size ∧ OccursIn needles[id]! hay span i ∧
            i + 1 = i + needles[id]!.size ∧
            (∀ p id', p < i → id' < needles.size → ¬ OccursIn needles[id']! hay span p) ∧
            (∀ id', id' < id → ¬ OccursIn needles[id']! hay span i) := by
        intro id hid he hlt
        refine ⟨id, by omega, (hocc i id (by omega)).2 ⟨g1, g2, he⟩, by simp [hn id (by omega)], ?_, hlt⟩
        intro p id' hp hid' ho
        obtain ⟨q1, q2, q3⟩ := (hocc p id' hid').1 ho
        have := g4 p q1 hp
        have : id' = 0 ∨ id' = 1 := by omega
        rcases this with rfl | rfl <;> simp_all
      by_cases e1 : hay[i]! = b1
      · exact key 0 (by omega) (by rw [h0, e1]) (fun id' h => absurd h (Nat.not_lt_zero _))
      · have e2 : hay[i]! = b2 := by simpa [e1] using g3
        refine key 1 (by omega) (by rw [h1, e2]) ?_
        intro id' hid' ho
        have : id' = 0 := by omega
        subst this
        obtain ⟨-, -, q3⟩ := (hocc i 0 (by omega)).1 ho
        exact e1 (by rw [q3, h0])
  · rintro ⟨id, hid, ho, he, hno, hlt⟩
    obtain ⟨g1, g2, g3⟩ := (hocc sp.start id hid).1 ho
    have hm : Memchr.memchr2 b1 b2 hay span.start span.end = some sp.start := by
      refine (hmem sp.start hsz).2 ⟨g1, g2, ?_, fun j hj1 hj2 => ?_⟩
      · have : id = 0 ∨ id = 1 := by omega
        rcases this with rfl | rfl
        · rw [h0] at g3; simp [g3]
        · rw [h1] at g3; simp [g3]
      · show (hay[j]! == b1 || hay[j]! == b2) = false
        cases hh : (hay[j]! == b1 || hay[j]! == b2)
        · rfl
        · exfalso
          simp only [Bool.or_eq_true, beq_iff_eq] at hh
          rcases hh with hh | hh
          · exact hno j 0 hj2 (by omega) ((hocc j 0 (by omega)).2 ⟨hj1, by omega, by rw [h0, hh]⟩)
          · exact hno j 1 hj2 (by omega) ((hocc j 1 (by omega)).2 ⟨hj1, by omega, by rw [h1, hh]⟩)
    rw [hm]
    have : sp.end = sp.start + 1 := by simpa [hn id hid] using he
    cases sp
    simp_all

/-- info: 'Leangrep.RegexAutomata.Util.Choice.find_memchr2_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Choice.find_memchr2_exact

/-- `Choice.find_exact` (PLAN.md P13.13, not proved in general yet: P13.26) for the `.memchr3` prefilter, which `Choice.new` builds for three needles
of one byte each. As `find_memchr_exact`: `hb : c = .memchr3 b1 b2 b3` restricts the choice, `hsz` is the addition. -/
theorem Choice.find_memchr3_exact (kind : MatchKind) (needles : Array ByteArray) (c : Prefilter.Choice)
    (hc : Prefilter.Choice.new kind needles = some c) (b1 b2 b3 : UInt8) (hb : c = .memchr3 b1 b2 b3)
    (hay : ByteArray) (span sp : Span) (hsz : hay.size < USize.size) :
    c.find hay span = some sp ↔
      ∃ id, id < needles.size ∧ OccursIn needles[id]! hay span sp.start ∧
        sp.end = sp.start + needles[id]!.size ∧
        (∀ p id', p < sp.start → id' < needles.size → ¬ OccursIn needles[id']! hay span p) ∧
        (∀ id', id' < id → ¬ OccursIn needles[id']! hay span sp.start) := by
  subst hb
  obtain ⟨hsize, hn, h0, h1, h2⟩ := Choice.new_eq_memchr3 kind needles b1 b2 b3 hc
  have hocc : ∀ p id, id < needles.size → (OccursIn needles[id]! hay span p ↔
      span.start ≤ p ∧ p < min span.end hay.size ∧ hay[p]! = needles[id]![0]!) :=
    fun p id hid => occursIn_single _ _ _ _ (hn id hid)
  have hmem := Memchr.memchr3_eq_some_iff b1 b2 b3 hay span.start span.end
  simp only [Prefilter.Choice.find]
  constructor
  · intro h
    cases hm : Memchr.memchr3 b1 b2 b3 hay span.start span.end with
    | none => simp [hm] at h
    | some i =>
      rw [hm] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      obtain ⟨g1, g2, g3, g4⟩ := (hmem i hsz).1 hm
      have key : ∀ id, id < 3 → hay[i]! = needles[id]![0]! →
          (∀ id', id' < id → ¬ OccursIn needles[id']! hay span i) →
          ∃ id, id < needles.size ∧ OccursIn needles[id]! hay span i ∧
            i + 1 = i + needles[id]!.size ∧
            (∀ p id', p < i → id' < needles.size → ¬ OccursIn needles[id']! hay span p) ∧
            (∀ id', id' < id → ¬ OccursIn needles[id']! hay span i) := by
        intro id hid he hlt
        refine ⟨id, by omega, (hocc i id (by omega)).2 ⟨g1, g2, he⟩, by simp [hn id (by omega)], ?_, hlt⟩
        intro p id' hp hid' ho
        obtain ⟨q1, q2, q3⟩ := (hocc p id' hid').1 ho
        have := g4 p q1 hp
        have : id' = 0 ∨ id' = 1 ∨ id' = 2 := by omega
        rcases this with rfl | rfl | rfl <;> simp_all
      by_cases e1 : hay[i]! = b1
      · exact key 0 (by omega) (by rw [h0, e1]) (fun id' h => absurd h (Nat.not_lt_zero _))
      · by_cases e2 : hay[i]! = b2
        · refine key 1 (by omega) (by rw [h1, e2]) ?_
          intro id' hid' ho
          have : id' = 0 := by omega
          subst this
          obtain ⟨-, -, q3⟩ := (hocc i 0 (by omega)).1 ho
          exact e1 (by rw [q3, h0])
        · have e3 : hay[i]! = b3 := by simpa [e1, e2] using g3
          refine key 2 (by omega) (by rw [h2, e3]) ?_
          intro id' hid' ho
          have : id' = 0 ∨ id' = 1 := by omega
          rcases this with rfl | rfl
          · obtain ⟨-, -, q3⟩ := (hocc i 0 (by omega)).1 ho
            exact e1 (by rw [q3, h0])
          · obtain ⟨-, -, q3⟩ := (hocc i 1 (by omega)).1 ho
            exact e2 (by rw [q3, h1])
  · rintro ⟨id, hid, ho, he, hno, hlt⟩
    obtain ⟨g1, g2, g3⟩ := (hocc sp.start id hid).1 ho
    have hm : Memchr.memchr3 b1 b2 b3 hay span.start span.end = some sp.start := by
      refine (hmem sp.start hsz).2 ⟨g1, g2, ?_, fun j hj1 hj2 => ?_⟩
      · have : id = 0 ∨ id = 1 ∨ id = 2 := by omega
        rcases this with rfl | rfl | rfl
        · rw [h0] at g3; simp [g3]
        · rw [h1] at g3; simp [g3]
        · rw [h2] at g3; simp [g3]
      · show (hay[j]! == b1 || hay[j]! == b2 || hay[j]! == b3) = false
        cases hh : (hay[j]! == b1 || hay[j]! == b2 || hay[j]! == b3)
        · rfl
        · exfalso
          simp only [Bool.or_eq_true, beq_iff_eq] at hh
          rcases hh with (hh | hh) | hh
          · exact hno j 0 hj2 (by omega) ((hocc j 0 (by omega)).2 ⟨hj1, by omega, by rw [h0, hh]⟩)
          · exact hno j 1 hj2 (by omega) ((hocc j 1 (by omega)).2 ⟨hj1, by omega, by rw [h1, hh]⟩)
          · exact hno j 2 hj2 (by omega) ((hocc j 2 (by omega)).2 ⟨hj1, by omega, by rw [h2, hh]⟩)
    rw [hm]
    have : sp.end = sp.start + 1 := by simpa [hn id hid] using he
    cases sp
    simp_all

/-- info: 'Leangrep.RegexAutomata.Util.Choice.find_memchr3_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Choice.find_memchr3_exact

end Leangrep.RegexAutomata.Util
