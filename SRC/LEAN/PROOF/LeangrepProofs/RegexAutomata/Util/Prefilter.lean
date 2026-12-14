import CODE.Leangrep.RegexAutomata.Util.Prefilter
import PROOF.LeangrepProofs.Memchr
import PROOF.LeangrepProofs.Basic
import PROOF.LeangrepProofs.AhoCorasick.Packed.RabinKarp
import PROOF.LeangrepProofs.AhoCorasick.Ahocorasick
import PROOF.LeangrepProofs.RegexSyntax.Hir.Literal
import SPEC.LeangrepSpec.Defs.RegexAutomata.Util.Prefilter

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

P13.23 adds `Choice.find_byteSet_exact` for `.byteSet` (any number of one-byte needles that no earlier
alternative took). Its `find` is the plain total loop `byteSetFind`, so there is no `hsz`; the span's `id`
is the first needle with the byte (`exists_least`).

P13.24 adds `Choice.find_rabinKarp_exact` for `.rabinKarp rk skip` (a bounded number of needles of any length, built
by `RabinKarp.new`). `find` is `findAtSkip` (when the skip table exists) or `findAt`; `findAtSkip_eq` (P13.7) makes
both `findAt`, and `findAt_spec` (P13.4) is `IsLeftmostFirst`, whose six fields are the six conjuncts. No `hsz`.

P13.25 adds `Choice.find_memmem_exact` for `.memmem finder` (one needle of two or more bytes, Two-Way behind the
packed-pair prefilter). Two-Way is not proved: the theorem takes `hTW`, `finder.find = findNaive` for every haystack of
fewer than `USize.size` bytes and every range (bounded since session 439, A-58, PR-60: `memchr` reads `stop.toUSize`, so an
unbounded `hTW` cannot hold; the theorem also takes `hsz` for the haystack it searches) (run by the suite: 94,648
comparisons, 0 mismatches), and proves everything else: `findNaive_eq_some_iff` (the
naive search is the leftmost occurrence in the clamped range, from the `rfl` lemmas `go_succ` and `go_zero` and an
induction on the loop), then the id is 0. No `hsz`.

P13.26 adds `Choice.find_exact`, the assembled theorem for every `Choice`: one `cases c` over the six constructor
theorems. It takes `hsz : hay.size < USize.size` (used by `.memchr`, `.memchr2`, `.memchr3`) and `hTW` (the Two-Way
hypothesis, for every finder `c` could hold, so vacuous unless `c = .memmem finder`); the other constructors use neither
(DECISIONS.md PR-17, A-26).

P13.27 adds `Choice.find_sound_skip`, a corollary of `find_exact` (same `hsz` and `hTW`): if a needle occurs at `p`, `find` returns
a span starting at or before `p`. The least start `q ≤ p` and then the least id at `q` (`exists_least`, twice) give the span
`find_exact` says `find` returns; no new fact about any `Choice`.

P20.11 adds `prefixes_sound` and `prefixes_exact` (PLAN.md Phase 20), at the end of the file in the namespace
`Leangrep.RegexAutomata.Util.Prefilter`, about `prefixes .leftmostFirst`. The sound one: every match of `hirs[pid]` starts
with one of the literals (`SeqCovers` of each pattern's `Extractor.extract`, from `Literal.Extractor.extract_covers`
in `LeangrepProofs/RegexSyntax/Hir/Literal.lean`; the fold of `Seq.union` by `foldl_union_covers`; then
`optimizeForPrefixByPreference_refines`, P20.10). The exact one (one pattern with an empty look set, every literal
exact): a literal's bytes standing anywhere in the haystack are a match, from `Literal.Extractor.extract_exactIs`
(`Everywhere`: an exact literal is a match in every context) and `foldl_union_exactIs`.

Main theorems: `Choice.find_exact` (assembled), `Choice.find_sound_skip` (corollary), `Choice.find_memchr_exact`, `Choice.find_memchr2_exact`, `Choice.find_memchr3_exact`,
`Choice.find_byteSet_exact`, `Choice.find_rabinKarp_exact`, `Choice.find_memmem_exact` (relative to `hTW`).
Helpers: `findNaive_eq_some_iff`, `findNaive_go_eq_some_iff`, `go_succ`, `go_zero`, `Choice.new_eq_memmem`, `Choice.new_eq_rabinKarp`, `Choice.find_rabinKarp_eq_some_iff`, `byteSetFind_eq_some_iff`, `Choice.new_eq_byteSet`, `Choice.new_eq_memchr`, `Choice.new_eq_memchr2`, `Choice.new_eq_memchr3` (what `Choice.new`
returning that constructor says of the needles) and `occursIn_single` (`OccursIn` for a one-byte needle).
-/

namespace Leangrep.RegexAutomata.Util

-- (a definition the specs are stated with: moved to `SPEC/LeangrepSpec/Defs/RegexAutomata/Util/Prefilter.lean`)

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

/-- The choices of the last branch of `Choice.new` (P18.6h): Rabin-Karp (with or without a skip table) or
Aho-Corasick. The earlier builders never return one. -/
private def IsLate : Prefilter.Choice → Prop
  | .rabinKarp .. => True
  | .ahoCorasick .. => True
  | _ => False

/-- `rabinKarpNew` returns a late choice. -/
private theorem rabinKarpNew_isLate (needles : Array ByteArray) (c : Prefilter.Choice)
    (h : Prefilter.Choice.rabinKarpNew needles = some c) : IsLate c := by
  unfold Prefilter.Choice.rabinKarpNew at h
  cases hn : AhoCorasick.Packed.RabinKarp.new needles with
  | none => simp [hn] at h
  | some rk =>
    rw [hn] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    split
    · trivial
    · unfold Prefilter.Choice.fromRabinKarp
      dsimp only
      split
      · trivial
      · split <;> trivial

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
  intro h
  exact rabinKarpNew_isLate needles _ h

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
  intro h
  exact rabinKarpNew_isLate needles _ h

private theorem rabinKarpNew_ne3 (needles : Array ByteArray) (b1 b2 b3 : UInt8) :
    Prefilter.Choice.rabinKarpNew needles ≠ some (.memchr3 b1 b2 b3) := by
  intro h
  exact rabinKarpNew_isLate needles _ h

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

/-- The first byte in `hay[start:stop]` that is in `set`: the index, and no earlier index in the range is in `set`. -/
theorem byteSetFind_eq_some_iff (set hay : ByteArray) : ∀ (n start stop i : Nat), stop - start = n →
    (Prefilter.Choice.byteSetFind set hay start stop = some i ↔
      start ≤ i ∧ i < stop ∧ set[hay[i]!.toNat]! ≠ 0 ∧
        ∀ j, start ≤ j → j < i → set[hay[j]!.toNat]! = 0) := by
  intro n
  induction n with
  | zero =>
    intro start stop i hn
    rw [Prefilter.Choice.byteSetFind]
    have : ¬ start < stop := by omega
    simp only [this, ite_false]
    constructor
    · intro h; cases h
    · rintro ⟨h1, h2, -⟩; omega
  | succ n ih =>
    intro start stop i hn
    rw [Prefilter.Choice.byteSetFind]
    have hlt : start < stop := by omega
    simp only [hlt, ite_true]
    by_cases hs : set[hay[start]!.toNat]! ≠ 0
    · have hs' : (set[hay[start]!.toNat]! != 0) = true := by simpa using hs
      simp only [hs', ite_true, Option.some.injEq]
      constructor
      · intro h
        subst h
        exact ⟨Nat.le_refl _, hlt, hs, fun j h1 h2 => by omega⟩
      · rintro ⟨h1, h2, h3, h4⟩
        by_cases hi : i = start
        · exact hi.symm
        · exact absurd (h4 start (Nat.le_refl _) (by omega)) hs
    · have hs' : (set[hay[start]!.toNat]! != 0) = false := by simpa using hs
      have hs0 : set[hay[start]!.toNat]! = 0 := by simpa using hs
      simp only [hs', Bool.false_eq_true, ite_false]
      rw [ih (start + 1) stop i (by omega)]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        refine ⟨by omega, h2, h3, fun j hj1 hj2 => ?_⟩
        by_cases hj : j = start
        · subst hj; exact hs0
        · exact h4 j (by omega) hj2
      · rintro ⟨h1, h2, h3, h4⟩
        have : start ≠ i := fun h => by subst h; exact hs h3
        exact ⟨by omega, h2, h3, fun j hj1 hj2 => h4 j (by omega) hj2⟩

private theorem byteSet_set!_get (ba : ByteArray) (i b : Nat) (v : UInt8) (hb : b < ba.size) :
    (ba.set! i v)[b]! = if i = b then v else ba[b]! := by
  have h2 : b < (ba.set! i v).size := by rw [ByteArray.size_set!]; exact hb
  rw [getElem!_pos (ba.set! i v) b h2, getElem!_pos ba b hb]
  cases ba with
  | mk d =>
    simp only [ByteArray.set!, ByteArray.getElem_eq_getElem_data]
    simp only [Array.set!]
    exact Array.getElem_setIfInBounds (by simpa [ByteArray.size] using hb)

/-- The fold `byteSetNew` makes: the size stays, and a slot is nonzero when it was or a needle of the list
has that first byte (the shape of `offsetSet_foldl`, P13.7, at `k = 0`). -/
private theorem byteSet_foldl (l : List ByteArray) : ∀ init : ByteArray,
    (l.foldl (fun set n => set.set! n[0]!.toNat 1) init).size = init.size ∧
    ∀ b, b < init.size →
      ((l.foldl (fun set n => set.set! n[0]!.toNat 1) init)[b]! ≠ 0 ↔
        (init[b]! ≠ 0 ∨ ∃ p ∈ l, (p[0]!).toNat = b)) := by
  induction l with
  | nil => intro init; simp
  | cons a l ih =>
    intro init
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (init.set! a[0]!.toNat 1)
    refine ⟨by rw [h1, ByteArray.size_set!], fun b hb => ?_⟩
    rw [h2 b (by rw [ByteArray.size_set!]; exact hb), byteSet_set!_get _ _ _ _ hb]
    by_cases hab : a[0]!.toNat = b
    · simp [hab]
    · simp only [hab, ite_false, List.mem_cons]
      constructor
      · rintro (h | ⟨p, hp, hpb⟩)
        · exact Or.inl h
        · exact Or.inr ⟨p, Or.inr hp, hpb⟩
      · rintro (h | ⟨p, hp | hp, hpb⟩)
        · exact Or.inl h
        · subst hp; exact absurd hpb hab
        · exact Or.inr ⟨p, hp, hpb⟩

private theorem byteSet_mem_toList_iff (pats : Array ByteArray) (P : ByteArray → Prop) :
    (∃ p ∈ pats.toList, P p) ↔ ∃ id, id < pats.size ∧ P pats[id]! := by
  constructor
  · rintro ⟨p, hp, hP⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    have hi' : i < pats.size := by simpa using hi
    exact ⟨i, hi', by rw [getElem!_pos pats i hi']; simpa using hP⟩
  · rintro ⟨id, hid, hP⟩
    rw [getElem!_pos pats id hid] at hP
    exact ⟨pats[id], Array.getElem_mem_toList hid, hP⟩

private theorem memchrNew_ne_bs (needles : Array ByteArray) (set : ByteArray) :
    Prefilter.Choice.memchrNew needles ≠ some (.byteSet set) := by
  unfold Prefilter.Choice.memchrNew
  by_cases hg : (needles.size == 1 && needles[0]!.size == 1) = true <;> simp [guard, hg, failure_none]

private theorem memchr2New_ne_bs (needles : Array ByteArray) (set : ByteArray) :
    Prefilter.Choice.memchr2New needles ≠ some (.byteSet set) := by
  unfold Prefilter.Choice.memchr2New
  by_cases hg : (needles.size == 2 && needles.all (·.size == 1)) = true <;> simp [guard, hg, failure_none]

private theorem memchr3New_ne_bs (needles : Array ByteArray) (set : ByteArray) :
    Prefilter.Choice.memchr3New needles ≠ some (.byteSet set) := by
  unfold Prefilter.Choice.memchr3New
  by_cases hg : (needles.size == 3 && needles.all (·.size == 1)) = true <;> simp [guard, hg, failure_none]

private theorem memmemNew_ne_bs (needles : Array ByteArray) (set : ByteArray) :
    Prefilter.Choice.memmemNew needles ≠ some (.byteSet set) := by
  unfold Prefilter.Choice.memmemNew
  by_cases hg : (needles.size == 1) = true <;> simp [guard, hg, failure_none]

private theorem rabinKarpNew_ne_bs (needles : Array ByteArray) (set : ByteArray) :
    Prefilter.Choice.rabinKarpNew needles ≠ some (.byteSet set) := by
  intro h
  exact rabinKarpNew_isLate needles _ h

private theorem byteSetNew_eq (needles : Array ByteArray) (set : ByteArray)
    (h : Prefilter.Choice.byteSetNew needles = some (.byteSet set)) :
    (∀ i, i < needles.size → needles[i]!.size = 1) ∧
      set.size = 256 ∧ ∀ b, b < 256 →
        (set[b]! ≠ 0 ↔ ∃ id, id < needles.size ∧ (needles[id]![0]!).toNat = b) := by
  unfold Prefilter.Choice.byteSetNew at h
  by_cases hg : (needles.all (·.size == 1)) = true
  · simp [guard, hg] at h
    simp only [Array.all_eq_true] at hg
    refine ⟨fun i hi => ?_, ?_⟩
    · simpa [getElem!_pos, hi] using hg i hi
    · rw [← h, ← Array.foldl_toList]
      have hinit : (ByteArray.mk (Array.replicate 256 0)).size = 256 := by simp [ByteArray.size]
      obtain ⟨h1, h2⟩ := byteSet_foldl needles.toList (ByteArray.mk (Array.replicate 256 0))
      refine ⟨by rw [h1, hinit], fun b hb => ?_⟩
      rw [h2 b (by rw [hinit]; exact hb), byteSet_mem_toList_iff needles (fun p => (p[0]!).toNat = b)]
      have : (ByteArray.mk (Array.replicate 256 0))[b]! = 0 := by
        rw [getElem!_pos _ _ (by rw [hinit]; exact hb)]
        simp [ByteArray.getElem_eq_getElem_data]
      rw [this]
      simp
  · simp [guard, hg, failure_none] at h

/-- `Choice.new` returns `.byteSet set` only for needles of one byte each, and then `set` has 256 slots, the
slot of `b` nonzero exactly when some needle's byte is `b`. -/
theorem Choice.new_eq_byteSet (kind : MatchKind) (needles : Array ByteArray) (set : ByteArray)
    (hc : Prefilter.Choice.new kind needles = some (.byteSet set)) :
    (∀ i, i < needles.size → needles[i]!.size = 1) ∧
      set.size = 256 ∧ ∀ b, b < 256 →
        (set[b]! ≠ 0 ↔ ∃ id, id < needles.size ∧ (needles[id]![0]!).toNat = b) := by
  unfold Prefilter.Choice.new at hc
  split at hc
  · exact absurd hc (by simp)
  · cases h1 : Prefilter.Choice.memchrNew needles with
    | some x =>
      rw [h1] at hc
      simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.some_or, Option.some.injEq] at hc
      rw [hc] at h1
      exact absurd h1 (memchrNew_ne_bs needles set)
    | none =>
      rw [h1] at hc
      cases h2 : Prefilter.Choice.memchr2New needles with
      | some x =>
        rw [h2] at hc
        simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.none_or, Option.some_or,
          Option.some.injEq] at hc
        rw [hc] at h2
        exact absurd h2 (memchr2New_ne_bs needles set)
      | none =>
        rw [h2] at hc
        cases h3 : Prefilter.Choice.memchr3New needles with
        | some x =>
          rw [h3] at hc
          simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.none_or, Option.some_or,
            Option.some.injEq] at hc
          rw [hc] at h3
          exact absurd h3 (memchr3New_ne_bs needles set)
        | none =>
          rw [h3] at hc
          cases h4 : Prefilter.Choice.memmemNew needles with
          | some x =>
            rw [h4] at hc
            simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.none_or, Option.some_or,
              Option.some.injEq] at hc
            rw [hc] at h4
            exact absurd h4 (memmemNew_ne_bs needles set)
          | none =>
            rw [h4] at hc
            cases h5 : Prefilter.Choice.byteSetNew needles with
            | some x =>
              rw [h5] at hc
              simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.none_or, Option.some_or,
                Option.some.injEq] at hc
              rw [hc] at h5
              exact byteSetNew_eq needles set h5
            | none =>
              rw [h5] at hc
              simp [rabinKarpNew_ne_bs] at hc

/-- `Choice.find_exact` (PLAN.md P13.13, not proved in general yet: P13.26) for the `.byteSet` prefilter, which `Choice.new` builds for
one-byte needles that no earlier alternative took. As `find_memchr_exact`, `hb : c = .byteSet set` restricts the choice;
`byteSetFind` is a total loop, so there is no `hsz`. -/
theorem Choice.find_byteSet_exact (kind : MatchKind) (needles : Array ByteArray) (c : Prefilter.Choice)
    (hc : Prefilter.Choice.new kind needles = some c) (set : ByteArray) (hb : c = .byteSet set)
    (hay : ByteArray) (span sp : Span) :
    c.find hay span = some sp ↔
      ∃ id, id < needles.size ∧ OccursIn needles[id]! hay span sp.start ∧
        sp.end = sp.start + needles[id]!.size ∧
        (∀ p id', p < sp.start → id' < needles.size → ¬ OccursIn needles[id']! hay span p) ∧
        (∀ id', id' < id → ¬ OccursIn needles[id']! hay span sp.start) := by
  subst hb
  obtain ⟨hn, -, hset⟩ := Choice.new_eq_byteSet kind needles set hc
  have hocc : ∀ p id, id < needles.size → (OccursIn needles[id]! hay span p ↔
      span.start ≤ p ∧ p < min span.end hay.size ∧ hay[p]! = needles[id]![0]!) :=
    fun p id hid => occursIn_single _ _ _ _ (hn id hid)
  -- the slot of a byte is nonzero exactly when some needle has that byte
  have hslot : ∀ b : UInt8, set[b.toNat]! ≠ 0 ↔ ∃ id, id < needles.size ∧ needles[id]![0]! = b := by
    intro b
    rw [hset b.toNat (UInt8.toNat_lt b)]
    simp only [UInt8.toNat_inj]
  have hfind := byteSetFind_eq_some_iff set hay
  simp only [Prefilter.Choice.find]
  constructor
  · intro h
    cases hm : Prefilter.Choice.byteSetFind set hay span.start (min span.end hay.size) with
    | none => simp [hm] at h
    | some i =>
      rw [hm] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      obtain ⟨g1, g2, g3, g4⟩ :=
        (hfind _ span.start (min span.end hay.size) i rfl).1 hm
      obtain ⟨id0, hid0, hb0⟩ := (hslot hay[i]!).1 g3
      obtain ⟨q, -, ⟨hq, hqb⟩, hmin⟩ := Leangrep.Proofs.exists_least
        (fun id => id < needles.size ∧ needles[id]![0]! = hay[i]!) id0 ⟨hid0, hb0⟩
      refine ⟨q, hq, (hocc i q hq).2 ⟨g1, g2, hqb.symm⟩, by simp [hn q hq], ?_, ?_⟩
      · intro p id' hp hid' ho
        obtain ⟨q1, q2, q3⟩ := (hocc p id' hid').1 ho
        have := (hslot hay[p]!).2 ⟨id', hid', q3.symm⟩
        exact this (g4 p q1 hp)
      · intro id' hid' ho
        obtain ⟨-, -, q3⟩ := (hocc i id' (by omega)).1 ho
        exact hmin id' hid' ⟨by omega, q3.symm⟩
  · rintro ⟨id, hid, ho, he, hno, hlt⟩
    obtain ⟨g1, g2, g3⟩ := (hocc sp.start id hid).1 ho
    have hm : Prefilter.Choice.byteSetFind set hay span.start (min span.end hay.size) = some sp.start := by
      refine (hfind _ span.start (min span.end hay.size) sp.start rfl).2
        ⟨g1, g2, (hslot hay[sp.start]!).2 ⟨id, hid, g3.symm⟩, fun j hj1 hj2 => ?_⟩
      by_cases hz : set[hay[j]!.toNat]! = 0
      · exact hz
      · obtain ⟨id', hid', hb'⟩ := (hslot hay[j]!).1 hz
        exact absurd ((hocc j id' hid').2 ⟨hj1, by omega, hb'.symm⟩) (hno j id' hj2 hid')
    rw [hm]
    have : sp.end = sp.start + 1 := by simpa [hn id hid] using he
    cases sp
    simp_all

/-- info: 'Leangrep.RegexAutomata.Util.Choice.find_byteSet_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Choice.find_byteSet_exact

private theorem memchrNew_ne_late (needles : Array ByteArray) (c : Prefilter.Choice) (hc : IsLate c) :
    Prefilter.Choice.memchrNew needles ≠ some c := by
  unfold Prefilter.Choice.memchrNew
  by_cases hg : (needles.size == 1 && needles[0]!.size == 1) = true
  · simp only [guard, hg, failure_none]
    rintro h
    cases h
    exact hc
  · simp [guard, hg, failure_none]

private theorem memchr2New_ne_late (needles : Array ByteArray) (c : Prefilter.Choice) (hc : IsLate c) :
    Prefilter.Choice.memchr2New needles ≠ some c := by
  unfold Prefilter.Choice.memchr2New
  by_cases hg : (needles.size == 2 && needles.all (·.size == 1)) = true
  · simp only [guard, hg, failure_none]
    rintro h
    cases h
    exact hc
  · simp [guard, hg, failure_none]

private theorem memchr3New_ne_late (needles : Array ByteArray) (c : Prefilter.Choice) (hc : IsLate c) :
    Prefilter.Choice.memchr3New needles ≠ some c := by
  unfold Prefilter.Choice.memchr3New
  by_cases hg : (needles.size == 3 && needles.all (·.size == 1)) = true
  · simp only [guard, hg, failure_none]
    rintro h
    cases h
    exact hc
  · simp [guard, hg, failure_none]

private theorem memmemNew_ne_late (needles : Array ByteArray) (c : Prefilter.Choice) (hc : IsLate c) :
    Prefilter.Choice.memmemNew needles ≠ some c := by
  unfold Prefilter.Choice.memmemNew
  by_cases hg : (needles.size == 1) = true
  · simp only [guard, hg, failure_none]
    rintro h
    cases h
    exact hc
  · simp [guard, hg, failure_none]

private theorem byteSetNew_ne_late (needles : Array ByteArray) (c : Prefilter.Choice) (hc : IsLate c) :
    Prefilter.Choice.byteSetNew needles ≠ some c := by
  unfold Prefilter.Choice.byteSetNew
  by_cases hg : (needles.all (·.size == 1)) = true
  · simp only [guard, hg, failure_none]
    rintro h
    cases h
    exact hc
  · simp [guard, hg, failure_none]

private theorem rabinKarpNew_eq (needles : Array ByteArray) (rk : AhoCorasick.Packed.RabinKarp)
    (skip : Option AhoCorasick.Packed.RabinKarp.Skip)
    (h : Prefilter.Choice.rabinKarpNew needles = some (.rabinKarp rk skip)) :
    AhoCorasick.Packed.RabinKarp.new needles = some rk ∧
      skip = AhoCorasick.Packed.RabinKarp.Skip.new rk := by
  unfold Prefilter.Choice.rabinKarpNew at h
  cases hn : AhoCorasick.Packed.RabinKarp.new needles with
  | none => simp [hn] at h
  | some r =>
    rw [hn] at h
    simp only [Option.map_some, Option.some.injEq] at h
    cases hs : AhoCorasick.Packed.RabinKarp.Skip.new r with
    | some t =>
      rw [hs] at h
      simp only [Prefilter.Choice.rabinKarp.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, hs.symm⟩
    | none =>
      rw [hs] at h
      unfold Prefilter.Choice.fromRabinKarp at h
      dsimp only at h
      split at h
      · simp only [Prefilter.Choice.rabinKarp.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, hs.symm⟩
      · split at h <;> cases h

/-- `rabinKarpNew` returns `.ahoCorasick ac rk` only for `rk` its searcher with no skip table, and then it is
`fromRabinKarp rk`. -/
private theorem rabinKarpNew_ac (needles : Array ByteArray) (ac : AhoCorasick.AhoCorasick)
    (rk : AhoCorasick.Packed.RabinKarp)
    (h : Prefilter.Choice.rabinKarpNew needles = some (.ahoCorasick ac rk)) :
    AhoCorasick.Packed.RabinKarp.new needles = some rk ∧
      AhoCorasick.Packed.RabinKarp.Skip.new rk = none ∧
      Prefilter.Choice.fromRabinKarp rk = .ahoCorasick ac rk := by
  unfold Prefilter.Choice.rabinKarpNew at h
  cases hn : AhoCorasick.Packed.RabinKarp.new needles with
  | none => simp [hn] at h
  | some r =>
    rw [hn] at h
    simp only [Option.map_some, Option.some.injEq] at h
    cases hs : AhoCorasick.Packed.RabinKarp.Skip.new r with
    | some t =>
      rw [hs] at h
      cases h
    | none =>
      rw [hs] at h
      have hr : r = rk := by
        have h' := h
        unfold Prefilter.Choice.fromRabinKarp at h'
        dsimp only at h'
        split at h'
        · cases h'
        · split at h' <;> (simp only [Prefilter.Choice.ahoCorasick.injEq] at h'; exact h'.2)
      subst hr
      exact ⟨rfl, hs, h⟩

/-- `Choice.new` returns `.rabinKarp rk skip` only when `RabinKarp.new needles = some rk`, and then `skip` is
`Skip.new rk`. -/
theorem Choice.new_eq_rabinKarp (kind : MatchKind) (needles : Array ByteArray)
    (rk : AhoCorasick.Packed.RabinKarp) (skip : Option AhoCorasick.Packed.RabinKarp.Skip)
    (hc : Prefilter.Choice.new kind needles = some (.rabinKarp rk skip)) :
    AhoCorasick.Packed.RabinKarp.new needles = some rk ∧
      skip = AhoCorasick.Packed.RabinKarp.Skip.new rk := by
  unfold Prefilter.Choice.new at hc
  split at hc
  · exact absurd hc (by simp)
  · cases h1 : Prefilter.Choice.memchrNew needles with
    | some x =>
      rw [h1] at hc
      simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.some_or, Option.some.injEq] at hc
      rw [hc] at h1
      exact absurd h1 (memchrNew_ne_late needles _ trivial)
    | none =>
      rw [h1] at hc
      cases h2 : Prefilter.Choice.memchr2New needles with
      | some x =>
        rw [h2] at hc
        simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.none_or, Option.some_or,
          Option.some.injEq] at hc
        rw [hc] at h2
        exact absurd h2 (memchr2New_ne_late needles _ trivial)
      | none =>
        rw [h2] at hc
        cases h3 : Prefilter.Choice.memchr3New needles with
        | some x =>
          rw [h3] at hc
          simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.none_or, Option.some_or,
            Option.some.injEq] at hc
          rw [hc] at h3
          exact absurd h3 (memchr3New_ne_late needles _ trivial)
        | none =>
          rw [h3] at hc
          cases h4 : Prefilter.Choice.memmemNew needles with
          | some x =>
            rw [h4] at hc
            simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.none_or, Option.some_or,
              Option.some.injEq] at hc
            rw [hc] at h4
            exact absurd h4 (memmemNew_ne_late needles _ trivial)
          | none =>
            rw [h4] at hc
            cases h5 : Prefilter.Choice.byteSetNew needles with
            | some x =>
              rw [h5] at hc
              simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.none_or, Option.some_or,
                Option.some.injEq] at hc
              rw [hc] at h5
              exact absurd h5 (byteSetNew_ne_late needles _ trivial)
            | none =>
              rw [h5] at hc
              simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.none_or] at hc
              exact rabinKarpNew_eq needles rk skip hc

/-- The `find` of a `.rabinKarp rk skip` built by `Choice.new` is `findAt` on `[span.start, min span.end hay.size)`,
mapped to a span: the skip scan is `findAt` (`findAtSkip_eq`). -/
theorem Choice.find_rabinKarp_eq_some_iff (needles : Array ByteArray) (rk : AhoCorasick.Packed.RabinKarp)
    (skip : Option AhoCorasick.Packed.RabinKarp.Skip) (hrk : AhoCorasick.Packed.RabinKarp.new needles = some rk)
    (hskip : skip = AhoCorasick.Packed.RabinKarp.Skip.new rk) (hay : ByteArray) (span sp : Span) :
    (Prefilter.Choice.rabinKarp rk skip).find hay span = some sp ↔
      ∃ m, rk.findAt hay span.start (min span.end hay.size) = some m ∧ sp = ⟨m.start, m.stop⟩ := by
  have tail : ∀ m0 : Option AhoCorasick.Packed.Match,
      m0 = rk.findAt hay span.start (min span.end hay.size) →
      (m0.map (fun m => (⟨m.start, m.stop⟩ : Span)) = some sp ↔
        ∃ m, rk.findAt hay span.start (min span.end hay.size) = some m ∧ sp = ⟨m.start, m.stop⟩) := by
    intro m0 h
    subst h
    cases hf : rk.findAt hay span.start (min span.end hay.size) with
    | none => simp
    | some m =>
      simp only [Option.map_some, Option.some.injEq]
      constructor
      · intro h; exact ⟨m, rfl, h.symm⟩
      · rintro ⟨m', hm', h⟩
        cases hm'
        exact h.symm
  simp only [Prefilter.Choice.find]
  cases skip with
  | some s => exact tail _ (AhoCorasick.Packed.findAtSkip_eq needles rk hrk s hskip.symm hay _ _)
  | none => exact tail _ rfl

/-- `findAt` on the clipped range, as a span, is the exact-search right side of `find_exact`: the part of
`find_rabinKarp_exact` that does not depend on the choice (P18.6h: shared with the Aho-Corasick arm). -/
private theorem Choice.rk_find_iff_exact (needles : Array ByteArray) (rk : AhoCorasick.Packed.RabinKarp)
    (hrk : AhoCorasick.Packed.RabinKarp.new needles = some rk) (hay : ByteArray) (span sp : Span) :
    (∃ m, rk.findAt hay span.start (min span.end hay.size) = some m ∧ sp = ⟨m.start, m.stop⟩) ↔
      ∃ id, id < needles.size ∧ OccursIn needles[id]! hay span sp.start ∧
        sp.end = sp.start + needles[id]!.size ∧
        (∀ p id', p < sp.start → id' < needles.size → ¬ OccursIn needles[id']! hay span p) ∧
        (∀ id', id' < id → ¬ OccursIn needles[id']! hay span sp.start) := by
  have hmin : min (min span.end hay.size) hay.size = min span.end hay.size := by omega
  have hspec := AhoCorasick.Packed.findAt_spec needles rk hrk hay span.start (min span.end hay.size)
  rw [hmin] at hspec
  constructor
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨hid, hge, hstop, hocc, hleft, hfirst⟩ := (hspec m).1 hm
    obtain ⟨ho1, ho2⟩ := hocc
    refine ⟨m.id, hid, ⟨hge, ho1, ho2⟩, hstop, ?_, ?_⟩
    · rintro p id' hp hid' ⟨h1, h2, h3⟩
      exact hleft p id' h1 hp hid' ⟨h2, h3⟩
    · rintro id' hid' ⟨h1, h2, h3⟩
      exact hfirst id' hid' ⟨h2, h3⟩
  · rintro ⟨id, hid, ⟨ho0, ho1, ho2⟩, he, hno, hlt⟩
    refine ⟨⟨id, sp.start, sp.end⟩, ?_, by cases sp; rfl⟩
    refine (hspec _).2 ⟨hid, ho0, he, ⟨ho1, ho2⟩, ?_, ?_⟩
    · rintro p id' hp hlt' hid' ⟨h1, h2⟩
      exact hno p id' hlt' hid' ⟨hp, h1, h2⟩
    · rintro id' hid' ⟨h1, h2⟩
      exact hlt id' hid' ⟨ho0, h1, h2⟩

/-- `Choice.find_exact` (PLAN.md P13.13, not proved in general yet: P13.26) for the `.rabinKarp` prefilter, which `Choice.new`
builds when `RabinKarp.new` accepts the needles. As `find_memchr_exact`, `hb : c = .rabinKarp rk skip` restricts the
choice; no `hsz`: `findAt` and `findAtSkip` are the packed search of P13.4 and P13.7. -/
theorem Choice.find_rabinKarp_exact (kind : MatchKind) (needles : Array ByteArray) (c : Prefilter.Choice)
    (hc : Prefilter.Choice.new kind needles = some c) (rk : AhoCorasick.Packed.RabinKarp)
    (skip : Option AhoCorasick.Packed.RabinKarp.Skip) (hb : c = .rabinKarp rk skip)
    (hay : ByteArray) (span sp : Span) :
    c.find hay span = some sp ↔
      ∃ id, id < needles.size ∧ OccursIn needles[id]! hay span sp.start ∧
        sp.end = sp.start + needles[id]!.size ∧
        (∀ p id', p < sp.start → id' < needles.size → ¬ OccursIn needles[id']! hay span p) ∧
        (∀ id', id' < id → ¬ OccursIn needles[id']! hay span sp.start) := by
  subst hb
  obtain ⟨hrk, hskip⟩ := Choice.new_eq_rabinKarp kind needles rk skip hc
  rw [Choice.find_rabinKarp_eq_some_iff needles rk skip hrk hskip hay span sp]
  exact Choice.rk_find_iff_exact needles rk hrk hay span sp

/-- info: 'Leangrep.RegexAutomata.Util.Choice.find_rabinKarp_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Choice.find_rabinKarp_exact


/-- One step of `findNaive`'s loop: by `rfl` (`matchesAt` is `private`, `rfl` sees through it). -/
theorem go_succ (hay needle : ByteArray) (last k : Nat) :
    Memchr.memmem.findNaive.go hay needle last (k + 1) =
      (if (needle.size.all fun j _ => hay[last + 1 - (k + 1) + j]! == needle[j]!) = true
        then some (last + 1 - (k + 1)) else Memchr.memmem.findNaive.go hay needle last k) := by
  rfl

/-- The loop ends with `none`. -/
theorem go_zero (hay needle : ByteArray) (last : Nat) :
    Memchr.memmem.findNaive.go hay needle last 0 = none := rfl

/-- `findNaive`'s loop `go hay needle last k` tries `last + 1 - k, ..., last` in order: it returns `some i`
exactly when the needle occurs at `i` in that range and at no earlier `j` of it. -/
theorem findNaive_go_eq_some_iff (hay needle : ByteArray) (last : Nat) :
    ∀ (k i : Nat), k ≤ last + 1 →
      (Memchr.memmem.findNaive.go hay needle last k = some i ↔
        last + 1 - k ≤ i ∧ i ≤ last ∧ (∀ j, j < needle.size → hay[i + j]! = needle[j]!) ∧
          ∀ j, last + 1 - k ≤ j → j < i → ¬ ∀ l, l < needle.size → hay[j + l]! = needle[l]!) := by
  intro k
  induction k with
  | zero => intro i _; rw [go_zero]; simp; omega
  | succ k ih =>
    intro i hk
    rw [go_succ]
    have hall : ∀ q, ((needle.size.all fun j _ => hay[q + j]! == needle[j]!) = true ↔
        ∀ j, j < needle.size → hay[q + j]! = needle[j]!) := by
      intro q
      rw [Leangrep.Proofs.nat_all_eq_true]
      simp
    by_cases h0 : ∀ j, j < needle.size → hay[last + 1 - (k + 1) + j]! = needle[j]!
    · simp only [(hall _).2 h0, ↓reduceIte]
      simp only [Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨Nat.le_refl _, by omega, h0, fun j hj1 hj2 => by omega⟩
      · rintro ⟨h1, h2, h3, h4⟩
        by_cases hi : i = last + 1 - (k + 1)
        · exact hi.symm
        · exact absurd h0 (h4 _ (Nat.le_refl _) (by omega))
    · simp only [show ¬ ((needle.size.all fun j _ => hay[last + 1 - (k + 1) + j]! == needle[j]!) = true) from fun h => h0 ((hall _).1 h), Bool.false_eq_true, ↓reduceIte]
      rw [ih i (by omega)]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        refine ⟨by omega, h2, h3, fun j hj1 hj2 => ?_⟩
        by_cases hj : j = last + 1 - (k + 1)
        · subst hj; exact h0
        · exact h4 j (by omega) hj2
      · rintro ⟨h1, h2, h3, h4⟩
        have : i ≠ last + 1 - (k + 1) := by
          rintro rfl; exact h0 h3
        exact ⟨by omega, h2, h3, fun j hj1 hj2 => h4 j (by omega) hj2⟩

/-- `findNaive` is `some i` exactly when the needle occurs at `i` inside the clamped range and not earlier
from its start. -/
theorem findNaive_eq_some_iff (hay needle : ByteArray) (start stop i : Nat) :
    Memchr.memmem.findNaive hay needle start stop = some i ↔
      min start (min stop hay.size) ≤ i ∧ i + needle.size ≤ min stop hay.size ∧
        (∀ j, j < needle.size → hay[i + j]! = needle[j]!) ∧
        ∀ j, min start (min stop hay.size) ≤ j → j < i →
          ¬ ∀ l, l < needle.size → hay[j + l]! = needle[l]! := by
  have hcl : Memchr.clamp hay start stop = (min start (min stop hay.size), min stop hay.size) := rfl
  unfold Memchr.memmem.findNaive
  rw [hcl]
  dsimp only
  by_cases hlt : min stop hay.size - min start (min stop hay.size) < needle.size
  · simp only [hlt, ↓reduceIte]
    simp only [reduceCtorEq, false_iff]
    rintro ⟨h1, h2, -⟩
    omega
  · simp only [hlt, ↓reduceIte]
    rw [findNaive_go_eq_some_iff _ _ _ _ _ (by omega)]
    have e : min stop hay.size - needle.size + 1 - (min stop hay.size - needle.size + 1 - min start (min stop hay.size))
        = min start (min stop hay.size) := by omega
    rw [e]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h1, by omega, h3, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h1, by omega, h3, h4⟩


private theorem memchrNew_ne_mm (needles : Array ByteArray) (finder : Memchr.memmem.Finder) :
    Prefilter.Choice.memchrNew needles ≠ some (.memmem finder) := by
  unfold Prefilter.Choice.memchrNew
  by_cases hg : (needles.size == 1 && needles[0]!.size == 1) = true <;> simp [guard, hg, failure_none]

private theorem memchr2New_ne_mm (needles : Array ByteArray) (finder : Memchr.memmem.Finder) :
    Prefilter.Choice.memchr2New needles ≠ some (.memmem finder) := by
  unfold Prefilter.Choice.memchr2New
  by_cases hg : (needles.size == 2 && needles.all (·.size == 1)) = true <;> simp [guard, hg, failure_none]

private theorem memchr3New_ne_mm (needles : Array ByteArray) (finder : Memchr.memmem.Finder) :
    Prefilter.Choice.memchr3New needles ≠ some (.memmem finder) := by
  unfold Prefilter.Choice.memchr3New
  by_cases hg : (needles.size == 3 && needles.all (·.size == 1)) = true <;> simp [guard, hg, failure_none]

private theorem byteSetNew_ne_mm (needles : Array ByteArray) (finder : Memchr.memmem.Finder) :
    Prefilter.Choice.byteSetNew needles ≠ some (.memmem finder) := by
  unfold Prefilter.Choice.byteSetNew
  by_cases hg : (needles.all (·.size == 1)) = true <;> simp [guard, hg, failure_none]

private theorem rabinKarpNew_ne_mm (needles : Array ByteArray) (finder : Memchr.memmem.Finder) :
    Prefilter.Choice.rabinKarpNew needles ≠ some (.memmem finder) := by
  intro h
  exact rabinKarpNew_isLate needles _ h

private theorem memmemNew_eq (needles : Array ByteArray) (finder : Memchr.memmem.Finder)
    (h : Prefilter.Choice.memmemNew needles = some (.memmem finder)) :
    needles.size = 1 ∧ finder = Memchr.memmem.Finder.new needles[0]! := by
  unfold Prefilter.Choice.memmemNew at h
  by_cases hg : (needles.size == 1) = true
  · simp [guard, hg] at h
    simp only [beq_iff_eq] at hg
    exact ⟨hg, h.symm⟩
  · simp [guard, hg, failure_none] at h

/-- `Choice.new` returns `.memmem finder` only for one needle, not empty, and then `finder` is `Finder.new` of it. -/
theorem Choice.new_eq_memmem (kind : MatchKind) (needles : Array ByteArray) (finder : Memchr.memmem.Finder)
    (hc : Prefilter.Choice.new kind needles = some (.memmem finder)) :
    needles.size = 1 ∧ 0 < needles[0]!.size ∧ finder = Memchr.memmem.Finder.new needles[0]! := by
  unfold Prefilter.Choice.new at hc
  split at hc
  · exact absurd hc (by simp)
  · rename_i hne
    have key : needles.size = 1 ∧ finder = Memchr.memmem.Finder.new needles[0]! := by
      cases h1 : Prefilter.Choice.memchrNew needles with
      | some x =>
        rw [h1] at hc
        simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.some_or, Option.some.injEq] at hc
        rw [hc] at h1
        exact absurd h1 (memchrNew_ne_mm needles finder)
      | none =>
        rw [h1] at hc
        cases h2 : Prefilter.Choice.memchr2New needles with
        | some x =>
          rw [h2] at hc
          simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.none_or, Option.some_or,
            Option.some.injEq] at hc
          rw [hc] at h2
          exact absurd h2 (memchr2New_ne_mm needles finder)
        | none =>
          rw [h2] at hc
          cases h3 : Prefilter.Choice.memchr3New needles with
          | some x =>
            rw [h3] at hc
            simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.none_or, Option.some_or,
              Option.some.injEq] at hc
            rw [hc] at h3
            exact absurd h3 (memchr3New_ne_mm needles finder)
          | none =>
            rw [h3] at hc
            cases h4 : Prefilter.Choice.memmemNew needles with
            | some x =>
              rw [h4] at hc
              simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.none_or, Option.some_or,
                Option.some.injEq] at hc
              rw [hc] at h4
              exact memmemNew_eq needles finder h4
            | none =>
              rw [h4] at hc
              cases h5 : Prefilter.Choice.byteSetNew needles with
              | some x =>
                rw [h5] at hc
                simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.none_or, Option.some_or,
                  Option.some.injEq] at hc
                rw [hc] at h5
                exact absurd h5 (byteSetNew_ne_mm needles finder)
              | none =>
                rw [h5] at hc
                simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.none_or] at hc
                exact absurd hc (rabinKarpNew_ne_mm needles finder)
    refine ⟨key.1, ?_, key.2⟩
    have h0 : 0 < needles.size := by omega
    have hany : ¬ (needles.isEmpty || needles.any (·.isEmpty)) = true := hne
    simp only [Bool.or_eq_true, not_or, Array.any_eq_true, not_exists, Bool.not_eq_true] at hany
    have := hany.2 0 h0
    rw [getElem!_pos needles 0 h0]
    simp only [ByteArray.isEmpty, beq_eq_false_iff_ne] at this
    omega

/-- `Choice.find_exact` (PLAN.md P13.13; assembled in general by P13.26) for the `.memmem` prefilter, which `Choice.new` builds
for one needle that no one-byte alternative took. As `find_memchr_exact`, `hb : c = .memmem finder` restricts the choice.
`hTW` is the Two-Way hypothesis: `finder.find` is the naive search `findNaive`, for every haystack and range. It is not
proved (PLAN.md "What the phase does not plan"); the suite `automata-prefilter` runs it (94,648 comparisons, 0 mismatches). -/
theorem Choice.find_memmem_exact (kind : MatchKind) (needles : Array ByteArray) (c : Prefilter.Choice)
    (hc : Prefilter.Choice.new kind needles = some c) (finder : Memchr.memmem.Finder)
    (hb : c = .memmem finder)
    (hTW : ∀ (h : ByteArray) (start stop : Nat), h.size < USize.size →
      finder.find h start stop = Memchr.memmem.findNaive h finder.needle start stop)
    (hay : ByteArray) (span sp : Span) (hsz : hay.size < USize.size) :
    c.find hay span = some sp ↔
      ∃ id, id < needles.size ∧ OccursIn needles[id]! hay span sp.start ∧
        sp.end = sp.start + needles[id]!.size ∧
        (∀ p id', p < sp.start → id' < needles.size → ¬ OccursIn needles[id']! hay span p) ∧
        (∀ id', id' < id → ¬ OccursIn needles[id']! hay span sp.start) := by
  subst hb
  obtain ⟨hs, hne, hf⟩ := Choice.new_eq_memmem kind needles finder hc
  have hneedle : finder.needle = needles[0]! := by rw [hf]; rfl
  simp only [Prefilter.Choice.find]
  rw [hTW _ _ _ hsz, hneedle, Option.map_eq_some_iff]
  have hfind := findNaive_eq_some_iff hay needles[0]! span.start span.end
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨g1, g2, g3, g4⟩ := (hfind a).1 ha
    dsimp only
    refine ⟨0, by omega, ⟨by omega, g2, g3⟩, rfl, ?_, fun id' h => absurd h (by omega)⟩
    rintro p id' hp hid' ⟨o1, o2, o3⟩
    have : id' = 0 := by omega
    subst this
    exact g4 p (by omega) hp o3
  · rintro ⟨id, hid, ⟨o1, o2, o3⟩, he, hno, hlt⟩
    have : id = 0 := by omega
    subst this
    refine ⟨sp.start, (hfind sp.start).2 ⟨by omega, o2, o3, fun j hj1 hj2 hocc => ?_⟩, ?_⟩
    · exact hno j 0 hj2 (by omega) ⟨by omega, by omega, hocc⟩
    · cases sp
      simp only [Span.mk.injEq, true_and]
      simp only at he ⊢
      omega

/-- info: 'Leangrep.RegexAutomata.Util.Choice.find_memmem_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Choice.find_memmem_exact

/-- `fromRabinKarp` returns one of three things, whatever `rk` and the two limits are: the rolling choice, or
the searcher `AhoCorasick.new` builds for the needles `rk.patterns`, of the noncontiguous kind or of the DFA
kind, with `rk` itself in the second field (P18.6h-prep). -/
theorem Choice.fromRabinKarp_cases (rk : AhoCorasick.Packed.RabinKarp) (maxNeedleBytes maxDfaEntries : Nat) :
    Prefilter.Choice.fromRabinKarp rk maxNeedleBytes maxDfaEntries = .rabinKarp rk none ∨
    Prefilter.Choice.fromRabinKarp rk maxNeedleBytes maxDfaEntries =
      .ahoCorasick (AhoCorasick.AhoCorasick.new .noncontiguousNFA rk.patterns) rk ∨
    Prefilter.Choice.fromRabinKarp rk maxNeedleBytes maxDfaEntries =
      .ahoCorasick (AhoCorasick.AhoCorasick.new .dfa rk.patterns) rk := by
  unfold Prefilter.Choice.fromRabinKarp
  dsimp only
  split
  · exact Or.inl rfl
  · split
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)

/-- info: 'Leangrep.RegexAutomata.Util.Choice.fromRabinKarp_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Choice.fromRabinKarp_cases

/-- The form of `fromRabinKarp_cases` P18.6h uses to repair the lemmas about `Choice.new`: the rolling
choice, or an `.ahoCorasick` over `rk`. -/
theorem Choice.fromRabinKarp_rolling_or_ac (rk : AhoCorasick.Packed.RabinKarp) (maxNeedleBytes maxDfaEntries : Nat) :
    Prefilter.Choice.fromRabinKarp rk maxNeedleBytes maxDfaEntries = .rabinKarp rk none ∨
    ∃ ac, Prefilter.Choice.fromRabinKarp rk maxNeedleBytes maxDfaEntries = .ahoCorasick ac rk := by
  rcases Choice.fromRabinKarp_cases rk maxNeedleBytes maxDfaEntries with h | h | h
  · exact Or.inl h
  · exact Or.inr ⟨_, h⟩
  · exact Or.inr ⟨_, h⟩

/-- info: 'Leangrep.RegexAutomata.Util.Choice.fromRabinKarp_rolling_or_ac' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Choice.fromRabinKarp_rolling_or_ac

/-- `find` of whatever `fromRabinKarp` returns is `rk.findAt` on the clipped range, as a span: no bound on the
haystack, no assumption on the limits or the needles. -/
theorem Choice.fromRabinKarp_find (needles : Array ByteArray) (rk : AhoCorasick.Packed.RabinKarp)
    (hrk : AhoCorasick.Packed.RabinKarp.new needles = some rk) (maxNeedleBytes maxDfaEntries : Nat)
    (hay : ByteArray) (span : Span) :
    (Prefilter.Choice.fromRabinKarp rk maxNeedleBytes maxDfaEntries).find hay span =
      (rk.findAt hay span.start (min span.end hay.size)).map fun m => (⟨m.start, m.stop⟩ : Span) := by
  have hp : rk.patterns = needles := (AhoCorasick.Packed.new_wf needles rk hrk).patterns_eq
  rcases Choice.fromRabinKarp_cases rk maxNeedleBytes maxDfaEntries with h | h | h <;> rw [h]
  · simp only [Prefilter.Choice.find]
  · simp only [Prefilter.Choice.find]
    rw [hp, AhoCorasick.AhoCorasick.find_eq_findAt .noncontiguousNFA needles rk hrk]
  · simp only [Prefilter.Choice.find]
    rw [hp, AhoCorasick.AhoCorasick.find_eq_findAt .dfa needles rk hrk]

/-- info: 'Leangrep.RegexAutomata.Util.Choice.fromRabinKarp_find' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Choice.fromRabinKarp_find

/-- `prefix` of whatever `fromRabinKarp` returns is `rk.matchAt` on the clipped range, as a span: for every
`rk` and both limits, no hypothesis. -/
theorem Choice.fromRabinKarp_prefix (rk : AhoCorasick.Packed.RabinKarp) (maxNeedleBytes maxDfaEntries : Nat)
    (hay : ByteArray) (span : Span) :
    (Prefilter.Choice.fromRabinKarp rk maxNeedleBytes maxDfaEntries).«prefix» hay span =
      (rk.matchAt hay span.start (min span.end hay.size)).map fun m => (⟨m.start, m.stop⟩ : Span) := by
  rcases Choice.fromRabinKarp_cases rk maxNeedleBytes maxDfaEntries with h | h | h <;> rw [h] <;> rfl

/-- info: 'Leangrep.RegexAutomata.Util.Choice.fromRabinKarp_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Choice.fromRabinKarp_prefix

/-- Both, against the rolling choice `.rabinKarp rk none` itself. -/
theorem Choice.fromRabinKarp_eq_rolling (needles : Array ByteArray) (rk : AhoCorasick.Packed.RabinKarp)
    (hrk : AhoCorasick.Packed.RabinKarp.new needles = some rk) (maxNeedleBytes maxDfaEntries : Nat)
    (hay : ByteArray) (span : Span) :
    (Prefilter.Choice.fromRabinKarp rk maxNeedleBytes maxDfaEntries).find hay span =
        (Prefilter.Choice.rabinKarp rk none).find hay span ∧
      (Prefilter.Choice.fromRabinKarp rk maxNeedleBytes maxDfaEntries).«prefix» hay span =
        (Prefilter.Choice.rabinKarp rk none).«prefix» hay span :=
  ⟨by rw [Choice.fromRabinKarp_find needles rk hrk]; rfl,
   Choice.fromRabinKarp_prefix rk maxNeedleBytes maxDfaEntries hay span⟩

/-- info: 'Leangrep.RegexAutomata.Util.Choice.fromRabinKarp_eq_rolling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Choice.fromRabinKarp_eq_rolling

/-- The checked construction of P18.6h (replacing the scaffolding of P18.6h-prep): a choice `Choice.new`
returns as `.ahoCorasick ac rk` is `Choice.fromRabinKarp rk` (the default limits), for `rk` the packed searcher
of the needles and no skip table. -/
theorem Choice.new_eq_ahoCorasick (kind : MatchKind) (needles : Array ByteArray)
    (ac : AhoCorasick.AhoCorasick) (rk : AhoCorasick.Packed.RabinKarp)
    (hc : Prefilter.Choice.new kind needles = some (.ahoCorasick ac rk)) :
    AhoCorasick.Packed.RabinKarp.new needles = some rk ∧
      AhoCorasick.Packed.RabinKarp.Skip.new rk = none ∧
      Prefilter.Choice.fromRabinKarp rk = .ahoCorasick ac rk := by
  unfold Prefilter.Choice.new at hc
  split at hc
  · exact absurd hc (by simp)
  · simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_some_iff] at hc
    rcases hc with h | ⟨_, h | ⟨_, h | ⟨_, h | ⟨_, h | ⟨_, h⟩⟩⟩⟩⟩
    · exact absurd h (memchrNew_ne_late needles _ trivial)
    · exact absurd h (memchr2New_ne_late needles _ trivial)
    · exact absurd h (memchr3New_ne_late needles _ trivial)
    · exact absurd h (memmemNew_ne_late needles _ trivial)
    · exact absurd h (byteSetNew_ne_late needles _ trivial)
    · exact rabinKarpNew_ac needles ac rk h

/-- info: 'Leangrep.RegexAutomata.Util.Choice.new_eq_ahoCorasick' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Choice.new_eq_ahoCorasick

/-- For a choice `Choice.new` returns as `.ahoCorasick ac rk`, `find` is the rolling scan it replaced, on every
haystack and span (`hc` is the only hypothesis). -/
theorem Choice.find_ahoCorasick_eq_rabinKarp (kind : MatchKind) (needles : Array ByteArray)
    (ac : AhoCorasick.AhoCorasick) (rk : AhoCorasick.Packed.RabinKarp)
    (hc : Prefilter.Choice.new kind needles = some (.ahoCorasick ac rk))
    (hay : ByteArray) (span : Span) :
    (Prefilter.Choice.ahoCorasick ac rk).find hay span = (Prefilter.Choice.rabinKarp rk none).find hay span := by
  obtain ⟨hrk, _, hfr⟩ := Choice.new_eq_ahoCorasick kind needles ac rk hc
  rw [← hfr]
  exact (Choice.fromRabinKarp_eq_rolling needles rk hrk _ _ hay span).1

/-- info: 'Leangrep.RegexAutomata.Util.Choice.find_ahoCorasick_eq_rabinKarp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Choice.find_ahoCorasick_eq_rabinKarp

/-- `prefix` of an Aho-Corasick choice is the rolling choice's, for every `ac` and `rk`: both read `rk.matchAt`. -/
theorem Choice.prefix_ahoCorasick_eq_rabinKarp (ac : AhoCorasick.AhoCorasick) (rk : AhoCorasick.Packed.RabinKarp)
    (hay : ByteArray) (span : Span) :
    (Prefilter.Choice.ahoCorasick ac rk).«prefix» hay span = (Prefilter.Choice.rabinKarp rk none).«prefix» hay span :=
  rfl

/-- info: 'Leangrep.RegexAutomata.Util.Choice.prefix_ahoCorasick_eq_rabinKarp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Choice.prefix_ahoCorasick_eq_rabinKarp

/-- primary-spec (regex-automata): a prefilter that `Choice.new` builds returns exactly the leftmost occurrence of a
needle (the first needle there), assuming memmem's two-way finder agrees with the naive search. -/
theorem Choice.find_exact (kind : MatchKind) (needles : Array ByteArray) (c : Prefilter.Choice)
    (hc : Prefilter.Choice.new kind needles = some c) (hay : ByteArray) (span sp : Span)
    (hsz : hay.size < USize.size)
    (hTW : ∀ finder : Memchr.memmem.Finder, c = .memmem finder → ∀ (h : ByteArray) (start stop : Nat),
      h.size < USize.size → finder.find h start stop = Memchr.memmem.findNaive h finder.needle start stop) :
    c.find hay span = some sp ↔
      ∃ id, id < needles.size ∧ OccursIn needles[id]! hay span sp.start ∧
        sp.end = sp.start + needles[id]!.size ∧
        (∀ p id', p < sp.start → id' < needles.size → ¬ OccursIn needles[id']! hay span p) ∧
        (∀ id', id' < id → ¬ OccursIn needles[id']! hay span sp.start) := by
  cases c with
  | memchr b => exact Choice.find_memchr_exact kind needles _ hc b rfl hay span sp hsz
  | memchr2 b1 b2 => exact Choice.find_memchr2_exact kind needles _ hc b1 b2 rfl hay span sp hsz
  | memchr3 b1 b2 b3 =>
    exact Choice.find_memchr3_exact kind needles _ hc b1 b2 b3 rfl hay span sp hsz
  | memmem finder =>
    exact Choice.find_memmem_exact kind needles _ hc finder rfl (hTW finder rfl) hay span sp hsz
  | byteSet set => exact Choice.find_byteSet_exact kind needles _ hc set rfl hay span sp
  | rabinKarp rk skip =>
    exact Choice.find_rabinKarp_exact kind needles _ hc rk skip rfl hay span sp
  | ahoCorasick ac rk =>
    obtain ⟨hrk, hskip, _⟩ := Choice.new_eq_ahoCorasick kind needles ac rk hc
    rw [Choice.find_ahoCorasick_eq_rabinKarp kind needles ac rk hc hay span]
    exact (Choice.find_rabinKarp_eq_some_iff needles rk none hrk hskip.symm hay span sp).trans
      (Choice.rk_find_iff_exact needles rk hrk hay span sp)

/-- info: 'Leangrep.RegexAutomata.Util.Choice.find_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Choice.find_exact

/-- (b) Candidate, for `Core` (the PikeVM and the lazy DFA read only `sp.start`): no needle
occurs before the candidate, and `none` means no needle occurs at all. -/
theorem Choice.find_sound_skip (kind : MatchKind) (needles : Array ByteArray) (c : Prefilter.Choice)
    (hc : Prefilter.Choice.new kind needles = some c) (hay : ByteArray) (span : Span) (p id : Nat)
    (hid : id < needles.size) (hocc : OccursIn needles[id]! hay span p)
    (hsz : hay.size < USize.size)
    (hTW : ∀ finder : Memchr.memmem.Finder, c = .memmem finder → ∀ (h : ByteArray) (start stop : Nat),
      h.size < USize.size → finder.find h start stop = Memchr.memmem.findNaive h finder.needle start stop) :
    ∃ sp, c.find hay span = some sp ∧ sp.start ≤ p := by
  obtain ⟨q, hqp, ⟨id1, hid1, hocc1⟩, hminq⟩ := Leangrep.Proofs.exists_least
    (fun q => ∃ id, id < needles.size ∧ OccursIn needles[id]! hay span q) p ⟨id, hid, hocc⟩
  obtain ⟨id0, hle, ⟨hid0, hocc0⟩, hminid⟩ := Leangrep.Proofs.exists_least
    (fun i => i < needles.size ∧ OccursIn needles[i]! hay span q) id1 ⟨hid1, hocc1⟩
  refine ⟨⟨q, q + needles[id0]!.size⟩, ?_, hqp⟩
  refine (Choice.find_exact kind needles c hc hay span _ hsz hTW).2 ⟨id0, hid0, hocc0, rfl, ?_, ?_⟩
  · intro p' id' hp' hid' hoc'
    exact hminq p' hp' ⟨id', hid', hoc'⟩
  · intro id' hlt hoc'
    exact hminid id' hlt ⟨by omega, hoc'⟩

/-- info: 'Leangrep.RegexAutomata.Util.Choice.find_sound_skip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Choice.find_sound_skip

end Leangrep.RegexAutomata.Util

namespace Leangrep.RegexAutomata.Util.Prefilter
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir
open Leangrep.RegexAutomata.Util.Look (LookMatcher)

/-- The fold of `prefixes`, over a list: the unions cover the union of what the parts cover. -/
theorem foldl_union_covers (f : Hir → Literal.Seq) (M : Hir → Nat → List UInt8 → Prop)
    (L : List Hir) (hL : ∀ x ∈ L, SeqCovers (f x) (M x)) :
    ∀ (init : Literal.Seq) (M0 : Nat → List UInt8 → Prop), SeqCovers init M0 →
      SeqCovers (L.foldl (fun seq hir => seq.union (f hir)) init)
        (fun st w => M0 st w ∨ ∃ x ∈ L, M x st w) := by
  induction L with
  | nil =>
    intro init M0 h0
    exact h0.mono (by rintro st w (h | ⟨x, hx, _⟩); exact h; simp at hx)
  | cons y L ih =>
    intro init M0 h0
    have h1 : SeqCovers (init.union (f y)) (fun st w => M0 st w ∨ M y st w) :=
      union_covers h0 (hL y (List.mem_cons_self ..)) (fun st w h => h)
    refine (ih (fun x hx => hL x (List.mem_cons_of_mem _ hx)) _ _ h1).mono ?_
    rintro st w (h | ⟨x, hx, h⟩)
    · exact Or.inl (Or.inl h)
    · rw [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨x, hx, h⟩

/-- Every match of every pattern starts with one of the prefix literals. Part of `prefixes_spec` (A-71). -/
theorem prefixes_sound (hirs : Array Hir) (hwf : ∀ h ∈ hirs.toList, h.WF) (lits : Array Hir.Literal.Literal)
    (hl : (prefixes .leftmostFirst hirs).literals = some lits) (pid : Nat) (hp : pid < hirs.size)
    (lm : LookMatcher) (hay : ByteArray) (hs s e : Nat) (hm : Matches lm hay hs hirs[pid] s e) :
    ∃ lit ∈ lits.toList, s + lit.bytes.size ≤ e ∧ BytesAt hay s lit.bytes.data.toList := by
  unfold prefixes at hl
  dsimp only at hl
  obtain ⟨l0, hS, hr⟩ := optimizeForPrefixByPreference_refines _ lits hl
  rw [← Array.foldl_toList] at hS
  have hcov := foldl_union_covers (fun hir => ({} : Literal.Extractor).extract hir)
    (fun x => MR hay (Matches lm hay hs x)) hirs.toList
    (fun x hx => Literal.Extractor.extract_covers _ rfl lm hay hs (hwf x hx)) Literal.Seq.empty (fun _ _ => False)
    (empty_covers (by intro st w h; exact h))
  have hpc := hr.prefixCovers (hcov l0 hS).prefixCovers
  obtain ⟨lit, hlit, hpre⟩ := hpc s (spanBytes hay s e)
    (Or.inr ⟨hirs[pid], by simp, e, hm, rfl⟩)
  obtain ⟨h1, h2⟩ := prefix_span (Matches.span hm).1 (Matches.span hm).2 hpre
  exact ⟨lit, hlit, by simpa using h1, h2⟩


/-- info: 'Leangrep.RegexAutomata.Util.Prefilter.prefixes_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prefixes_sound

/-- The fold of `prefixes`, over a list: an exact literal of the unions is one of the parts. -/
theorem foldl_union_exactIs (f : Hir → Literal.Seq) (P : Hir → List UInt8 → Prop)
    (L : List Hir) (hL : ∀ x ∈ L, SeqExactIs (f x) (P x)) :
    ∀ (init : Literal.Seq) (P0 : List UInt8 → Prop), SeqExactIs init P0 →
      SeqExactIs (L.foldl (fun seq hir => seq.union (f hir)) init)
        (fun w => P0 w ∨ ∃ x ∈ L, P x w) := by
  induction L with
  | nil =>
    intro init P0 h0
    exact h0.mono (fun w h => Or.inl h)
  | cons y L ih =>
    intro init P0 h0
    have h1 : SeqExactIs (init.union (f y)) (fun w => P0 w ∨ P y w) :=
      union_exactIs h0 (hL y (List.mem_cons_self ..))
    refine (ih (fun x hx => hL x (List.mem_cons_of_mem _ hx)) _ _ h1).mono ?_
    rintro w ((h | h) | ⟨x, hx, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨y, List.mem_cons_self .., h⟩
    · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, h⟩

/-- When the prefixes are exact (one pattern, no look-around), each occurrence of one is a match. Part of
`prefixes_spec` (A-71). -/
theorem prefixes_exact (h : Hir) (hwf : h.WF) (lits : Array Hir.Literal.Literal)
    (hl : (prefixes .leftmostFirst #[h]).literals = some lits) (hx : (prefixes .leftmostFirst #[h]).isExact = true)
    (hlook : h.props.lookSet.isEmpty = true) (lit : Hir.Literal.Literal) (hlit : lit ∈ lits.toList)
    (lm : LookMatcher) (hay : ByteArray) (hs s : Nat) (hb : BytesAt hay s lit.bytes.data.toList) :
    Matches lm hay hs h s (s + lit.bytes.size) := by
  unfold prefixes at hl hx
  dsimp only at hl hx
  obtain ⟨l0, hS, hr⟩ := optimizeForPrefixByPreference_refines _ lits hl
  rw [← Array.foldl_toList] at hS
  obtain ⟨l1, hl1, hall⟩ := (isExact_iff _).1 hx
  rw [hl] at hl1
  cases hl1
  have hE := foldl_union_exactIs (fun hir => ({} : Literal.Extractor).extract hir) (fun x => Everywhere x)
    #[h].toList (fun x hx => by
      have : x = h := by simpa using hx
      subst this
      exact Literal.Extractor.extract_exactIs _ rfl hwf hlook) Literal.Seq.empty (fun _ => False)
    (empty_exactIs _)
  have hex := hr.2.exactIs (hE l0 hS)
  rcases hex lit hlit (hall lit hlit) with h1 | ⟨x, hx', h1⟩
  · exact h1.elim
  · have : x = h := by simpa using hx'
    subst this
    exact h1 lm hay hs s hb


/-- info: 'Leangrep.RegexAutomata.Util.Prefilter.prefixes_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prefixes_exact

/-- primary-spec (A4): every match of every pattern starts with one of the prefix literals, and when the prefixes are
exact (one pattern, no look-around) each occurrence of one is a match: the union of `prefixes_sound` and
`prefixes_exact`. -/
theorem prefixes_spec :
    (∀ (hirs : Array Hir), (∀ h ∈ hirs.toList, h.WF) → ∀ (lits : Array Hir.Literal.Literal),
        (prefixes .leftmostFirst hirs).literals = some lits → ∀ (pid : Nat) (hp : pid < hirs.size)
        (lm : LookMatcher) (hay : ByteArray) (hs s e : Nat), Matches lm hay hs hirs[pid] s e →
      ∃ lit ∈ lits.toList, s + lit.bytes.size ≤ e ∧ BytesAt hay s lit.bytes.data.toList) ∧
    (∀ (h : Hir), h.WF → ∀ (lits : Array Hir.Literal.Literal),
        (prefixes .leftmostFirst #[h]).literals = some lits → (prefixes .leftmostFirst #[h]).isExact = true →
        h.props.lookSet.isEmpty = true → ∀ (lit : Hir.Literal.Literal), lit ∈ lits.toList →
        ∀ (lm : LookMatcher) (hay : ByteArray) (hs s : Nat), BytesAt hay s lit.bytes.data.toList →
      Matches lm hay hs h s (s + lit.bytes.size)) :=
  ⟨prefixes_sound, prefixes_exact⟩

/-- info: 'Leangrep.RegexAutomata.Util.Prefilter.prefixes_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prefixes_spec

end Leangrep.RegexAutomata.Util.Prefilter
