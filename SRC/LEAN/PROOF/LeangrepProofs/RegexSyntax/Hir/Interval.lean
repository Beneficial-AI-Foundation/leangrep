import CODE.Leangrep.RegexSyntax.Hir
import PROOF.LeangrepProofs.Basic
import SPEC.LeangrepSpec.Defs.RegexSyntax.Hir.Interval

/-!
# Proofs about `Leangrep/RegexSyntax/Hir/Interval.lean` (PLAN.md P13.16 and the tasks it writes)

Interval sets (`IntervalSet`) are under every character class. The classes `Interval` and `Bound`
carry no laws, so the statements are for the two range types the port has: `ClassBytesRange` (bytes)
and `ClassUnicodeRange` (scalar values). `MemB`/`MemU` say a value is in some range of an array;
`ValidB`/`SortedB`/`CanonB` (and the `U` forms) say what the array's order is; `GapPair` marks a
range ending at U+D7FF directly followed by one starting at U+E000.

Main theorems: `memB_negate` (negating a canonical set of bytes is the complement), `memU_negate`
(the same for scalar values, except that a `GapPair` puts U+D7FF and U+E000 in the negation too:
rg 15.2.0 does the same, DECISIONS.md A-25, Q-23) and its corollary `memU_negate_of_no_gapPair`.
Helpers the tasks after P13.16 use: `negate_ranges_toList` (the ranges `negate` builds, as a list),
`gaps_iff` (its combinatorial core, on naturals), `memB_iff`/`memU_iff` and `validB_iff`/`validU_iff`
(the indexed forms), `canonB_lt`/`canonU_lt` (a canonical array's ranges are ordered), the
`LawfulBEq` instances of the two range types, `canonB_ext` (the canonical form is unique: same
members, same array) and its scalar-value twin `canonU_ext_of_no_gapPair` (false without `¬ GapPair`:
`[0, D7FF] [E000, 10FFFF]` and `[0, 10FFFF]` are both canonical with the same members; the proof goes through
the list lemma `CL_ext`, generic in the adjacency condition and the set of values), and for one pair of byte ranges `create_B`,
`isContiguous_B`, `isIntersectionEmpty_B`, `union_B_none`, `union_B_some`, `intersect_B_none`, `intersect_B_some` and the five
cases of `difference_B_*`.

P13.36 adds `push`: `memB_push`/`canonB_push` (bytes) and `memU_push`/`canonU_push` (scalar values): pushing a valid
range into a canonical set gives the members of both, and stays canonical. The proof is generic in the range type
(`PushView`, `push_spec`; no port change), with the scalar-value twins `isContiguous_U`, `union_U_none`, `union_U_some`
of the byte lemmas, and `lt_B`/`lt_U`.

P13.37 adds `intersect`: `memB_intersect`/`memU_intersect` (the members of the result are the common ones, for sorted
inputs: adjacent ranges allowed, so negations that crossed the gap are covered) and `canonB_intersect`/`canonU_intersect`
(canonical inputs give a canonical result). The proof is generic in the range type (`IntView`, `loop_gen`: one loop lemma
for any invariant the round keeps, run for the members `PM` and for the shape `PC`; no port change), with the scalar-value
twins `intersect_U_none` and `intersect_U_some` of the byte lemmas.

P13.38 adds `difference`: `memB_difference`/`memU_difference` (the members of the result are those of `a` that are not in `b`,
for sorted inputs) and `canonB_difference`/`canonU_difference` (canonical inputs give a canonical result). The loop in a loop
is `stepIn`/`stepO` with `inner_gen`/`loopO_gen`, one lemma for any invariant a round keeps, run for the members and for the shape;
generic in the range type (`DiffExtra`: the set `D` of values that exist, for `Char` the scalar values), with the single-range
lemma `diffspec_B` (from the `difference_B_*`) and its scalar-value twin `diffspec_U`; no port change.

P13.39 adds the shape of `negate`: `canonB_negate` (a canonical set of bytes gives a canonical result), `sortedU_negate`
(scalar values: the result is sorted and disjoint, but with a `GapPair` not always canonical) and `canonU_negate_of_no_gapPair`
(without the pair it is canonical). The output is the head, middle and tail gaps of `negate_ranges_toList`; `negShape` proves,
on naturals and for any range type, that they are valid and pairwise in order (`d = 1` canonical, `d = 0` sorted, where the
one swapped middle gap `[D7FF, E000]` is allowed); `negU_key` runs it for scalar values; no port change.

P13.33 adds `canonicalize` and `new`: `canonB_canonicalize`/`memB_canonicalize`/`canonB_new`/`memB_new` (bytes) and the four
`U` twins (scalar values): for a valid array the result is canonical and has the same members. The port change is the sort
(`Array.qsort` to `Array.mergeSort`, DECISIONS.md A-27: core has lemmas for the second only); the proof is generic in the range
type (`canonicalize_spec` over a `PushView`; `canonStep_spec` is one round of the fold, `canonFold_spec` the loop).

P13.34 adds `union`: `memB_union`/`canonB_union` (bytes) and `memU_union`/`canonU_union` (scalar values): the members of the
result are those of the two sets, and canonical inputs give a canonical result. The first branch (`other` empty, or equal)
returns `self`; the second is `canonicalize` of the append, by `memB_canonicalize`/`canonB_canonicalize` and the append
helpers `memB_append`, `validB_append`, `not_memB_of_isEmpty` (and `U` twins). No port change.

P13.40 adds `caseFoldSimple` for bytes: `memB_caseFoldSimple` says the members of `a.caseFoldSimple ClassBytesRange.caseFoldSimple`
are those of `a` and the other ASCII case (`swapCase`) of each, for a valid `a` whose flag keeps its promise (`FoldedOk`: a set
with `folded = true` is closed under ASCII case; a set whose flag lies is not covered). There is no `Char` twin (it needs the
Unicode case-folding table, which is data). The folded branch returns `a` (`swapCase_inv`); the other is `memB_canonicalize` of the
fold, whose loop is `cfFold` and whose one round is `cfr_spec` (from `lowStep`/`upStep`, which use `cfr_low`/`cfr_up`, the pushed
range of each half, and `swap_iff`). No port change.
-/
namespace Leangrep.RegexSyntax.Hir

-- (a definition the specs are stated with: moved to `SPEC/LeangrepSpec/Defs/RegexSyntax/Hir/Interval.lean`)
-- (a definition the specs are stated with: moved to `SPEC/LeangrepSpec/Defs/RegexSyntax/Hir/Interval.lean`)

-- (a definition the specs are stated with: moved to `SPEC/LeangrepSpec/Defs/RegexSyntax/Hir/Interval.lean`)
/-- Sorted and disjoint (adjacent ranges allowed). -/
def SortedB (rs : Array ClassBytesRange) : Prop :=
  ValidB rs ∧ ∀ k, k + 1 < rs.size → rs[k]!.end < rs[k + 1]!.start
-- (a definition the specs are stated with: moved to `SPEC/LeangrepSpec/Defs/RegexSyntax/Hir/Interval.lean`)

-- (a definition the specs are stated with: moved to `SPEC/LeangrepSpec/Defs/RegexSyntax/Hir/Interval.lean`)
def SortedU (rs : Array ClassUnicodeRange) : Prop :=
  ValidU rs ∧ ∀ k, k + 1 < rs.size → rs[k]!.end < rs[k + 1]!.start
-- (a definition the specs are stated with: moved to `SPEC/LeangrepSpec/Defs/RegexSyntax/Hir/Interval.lean`)
-- (a definition the specs are stated with: moved to `SPEC/LeangrepSpec/Defs/RegexSyntax/Hir/Interval.lean`)


/-! ### Equality of ranges: the derived `BEq` is lawful (core gives no instance for a derived one) -/

theorem beqB_iff (a b : ClassBytesRange) : (a == b) = true ↔ a.start = b.start ∧ a.end = b.end := by
  cases a with | mk s e => cases b with | mk s' e' =>
  show (s == s' && e == e') = true ↔ _
  simp

theorem beqU_iff (a b : ClassUnicodeRange) : (a == b) = true ↔ a.start = b.start ∧ a.end = b.end := by
  cases a with | mk s e => cases b with | mk s' e' =>
  show (s == s' && e == e') = true ↔ _
  simp

instance : LawfulBEq ClassBytesRange where
  eq_of_beq {a b} h := by
    cases a; cases b
    obtain ⟨h1, h2⟩ := (beqB_iff _ _).mp h
    simp only at h1 h2
    subst h1; subst h2; rfl
  rfl {a} := (beqB_iff a a).mpr ⟨rfl, rfl⟩

instance : LawfulBEq ClassUnicodeRange where
  eq_of_beq {a b} h := by
    cases a; cases b
    obtain ⟨h1, h2⟩ := (beqU_iff _ _).mp h
    simp only at h1 h2
    subst h1; subst h2; rfl
  rfl {a} := (beqU_iff a a).mpr ⟨rfl, rfl⟩


theorem getB {α : Type} [Inhabited α] (rs : Array α) (i : Nat) (h : i < rs.size) : rs[i]! = rs[i] := by
  simp [getElem!_pos, h]

theorem memB_iff (rs : Array ClassBytesRange) (x : UInt8) :
    MemB rs x ↔ ∃ i, i < rs.size ∧ rs[i]!.start ≤ x ∧ x ≤ rs[i]!.end := by
  unfold MemB
  constructor
  · rintro ⟨r, hr, h1, h2⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    have hi' : i < rs.size := by simpa using hi
    exact ⟨i, hi', by rw [getB rs i hi']; simpa using ⟨h1, h2⟩⟩
  · rintro ⟨i, hi, h⟩
    rw [getB rs i hi] at h
    exact ⟨rs[i], by simp, h⟩

theorem validB_iff (rs : Array ClassBytesRange) :
    ValidB rs ↔ ∀ i, i < rs.size → rs[i]!.start ≤ rs[i]!.end := by
  unfold ValidB
  constructor
  · intro h i hi
    rw [getB rs i hi]
    exact h rs[i] (by simp)
  · intro h r hr
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    have hi' : i < rs.size := by simpa using hi
    have := h i hi'
    rw [getB rs i hi'] at this
    simpa using this

/-- The combinatorial core of `negate`, on naturals: the head gap, a middle gap, or the tail gap
contains `x` exactly when no range does. The ranges are `[s i, e i]` for `i < n`. -/
theorem gaps_iff (n : Nat) (s e : Nat → Nat) (hn : 0 < n)
    (hv : ∀ i, i < n → s i ≤ e i) (hc : ∀ i j, i < j → j < n → e i < s j) (M x : Nat)
    (hM : e (n - 1) ≤ M) (hx : x ≤ M) :
    ((0 < s 0 ∧ x + 1 ≤ s 0) ∨ (∃ i, 1 ≤ i ∧ i < n ∧ e (i - 1) + 1 ≤ x ∧ x + 1 ≤ s i) ∨
        (e (n - 1) < M ∧ e (n - 1) + 1 ≤ x)) ↔
      ¬ ∃ i, i < n ∧ s i ≤ x ∧ x ≤ e i := by
  have mono_s : ∀ i j, i ≤ j → j < n → s i ≤ s j := by
    intro i j hij hj
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact Nat.le_refl _
    · have := hv i (by omega); have := hc i j hlt hj; omega
  have mono_e : ∀ i j, i ≤ j → j < n → e i ≤ e j := by
    intro i j hij hj
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact Nat.le_refl _
    · have := hv j hj; have := hc i j hlt hj; omega
  constructor
  · rintro (⟨h0, h1⟩ | ⟨j, hj1, hjn, h1, h2⟩ | ⟨h0, h1⟩) ⟨i, hi, h3, h4⟩
    · have := mono_s 0 i (by omega) hi; omega
    · by_cases hij : i ≤ j - 1
      · have := mono_e i (j - 1) hij (by omega); omega
      · have := mono_s j i (by omega) hi; omega
    · have := mono_e i (n - 1) (by omega) (by omega); omega
  · intro hno
    by_cases hx0 : x < s 0
    · exact Or.inl ⟨by omega, by omega⟩
    · have he0 : e 0 < x := by
        refine Nat.lt_of_not_le fun hcon => ?_
        exact hno ⟨0, hn, by omega, hcon⟩
      have key : ∀ d m, m + d + 1 = n → e m < x →
          (∃ i, 1 ≤ i ∧ i < n ∧ e (i - 1) + 1 ≤ x ∧ x + 1 ≤ s i) ∨
            (e (n - 1) < M ∧ e (n - 1) + 1 ≤ x) := by
        intro d
        induction d with
        | zero =>
          intro m hm hem
          right
          have : m = n - 1 := by omega
          subst this
          exact ⟨by omega, by omega⟩
        | succ d ih =>
          intro m hm hem
          by_cases hlt : e (m + 1) < x
          · exact ih (m + 1) (by omega) hlt
          · left
            refine ⟨m + 1, by omega, by omega, by simpa using Nat.succ_le_of_lt hem, ?_⟩
            refine Nat.lt_of_not_le fun hcon => ?_
            exact hno ⟨m + 1, by omega, hcon, by omega⟩
      exact Or.inr (key (n - 1) 0 (by omega) he0)

theorem negate_ranges_toList {I B : Type} [Interval I B] [Bound B] [BEq I] [Inhabited I]
    (a : IntervalSet I) (h : a.ranges ≠ #[]) :
    a.negate.ranges.toList =
      (if Bound.asU32 (Bound.minValue : B) < Interval.lo a.ranges[0]! then
        [Interval.create (Bound.minValue : B) (Bound.decrement (Interval.lower a.ranges[0]!))] else []) ++
      (List.range' 1 (a.ranges.size - 1)).map (fun i =>
        Interval.create (Bound.increment (Interval.upper a.ranges[i - 1]!))
          (Bound.decrement (Interval.lower a.ranges[i]!))) ++
      (if Interval.hi a.ranges.back! < Bound.asU32 (Bound.maxValue : B) then
        [Interval.create (Bound.increment (Interval.upper a.ranges.back!)) (Bound.maxValue : B)] else []) := by
  simp only [IntervalSet.negate, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    List.forIn_pure_yield_eq_foldl]
  simp [Id.run, h]
  split <;> split <;> simp [pure]

theorem create_B (l u : UInt8) :
    (Interval.create l u : ClassBytesRange) = if l ≤ u then ⟨l, u⟩ else ⟨u, l⟩ := by
  simp only [Interval.create, Bound.asU32, Interval.raw]
  simp [UInt8.le_iff_toNat_le]

theorem canonB_lt (rs : Array ClassBytesRange) (h : CanonB rs) :
    ∀ i j, i < j → j < rs.size → rs[i]!.end.toNat < rs[j]!.start.toNat := by
  intro i j hij
  induction j with
  | zero => omega
  | succ j ih =>
    intro hj
    have h1 := h.2 j hj
    have h2 := (validB_iff rs).mp h.1 j (by omega)
    rw [UInt8.le_iff_toNat_le] at h2
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hij) with rfl | hlt
    · omega
    · have := ih hlt (by omega); omega

theorem lower_B (r : ClassBytesRange) : Interval.lower r = r.start := rfl
theorem upper_B (r : ClassBytesRange) : Interval.upper r = r.end := rfl
theorem lo_B (r : ClassBytesRange) : Interval.lo r = r.start.toUInt32 := rfl
theorem hi_B (r : ClassBytesRange) : Interval.hi r = r.end.toUInt32 := rfl
theorem minB : (Bound.minValue : UInt8) = 0 := rfl
theorem maxB : (Bound.maxValue : UInt8) = 255 := rfl
theorem incB (b : UInt8) : (Bound.increment b : UInt8) = b + 1 := rfl
theorem decB (b : UInt8) : (Bound.decrement b : UInt8) = b - 1 := rfl
theorem asU32B (b : UInt8) : Bound.asU32 b = b.toUInt32 := rfl

theorem exists_mem_append3 {α : Type} (A B C : List α) (P : α → Prop) :
    (∃ r, r ∈ A ++ B ++ C ∧ P r) ↔ (∃ r, r ∈ A ∧ P r) ∨ (∃ r, r ∈ B ∧ P r) ∨ (∃ r, r ∈ C ∧ P r) := by
  simp only [List.mem_append, or_and_right, exists_or, or_assoc]

theorem createB_mem (l u x : UInt8) (h : l ≤ u) :
    ((Interval.create l u : ClassBytesRange).start ≤ x ∧ x ≤ (Interval.create l u : ClassBytesRange).end) ↔
      (l ≤ x ∧ x ≤ u) := by
  simp [create_B, h]

theorem midB_mem (e s x : UInt8) (h : e.toNat + 1 < s.toNat) :
    ((Interval.create (Bound.increment e) (Bound.decrement s) : ClassBytesRange).start ≤ x ∧
      x ≤ (Interval.create (Bound.increment e) (Bound.decrement s) : ClassBytesRange).end) ↔
    (e.toNat + 1 ≤ x.toNat ∧ x.toNat + 1 ≤ s.toNat) := by
  have hs := s.toNat_lt
  have h1 : (e + 1).toNat = e.toNat + 1 := by
    rw [UInt8.toNat_add]; simp; omega
  have h2 : (s - 1).toNat = s.toNat - 1 := by
    rw [UInt8.toNat_sub_of_le _ _ (by rw [UInt8.le_iff_toNat_le]; simp; omega)]; simp
  rw [incB, decB, createB_mem _ _ _ (by rw [UInt8.le_iff_toNat_le, h1, h2]; omega),
    UInt8.le_iff_toNat_le, UInt8.le_iff_toNat_le, h1, h2]
  omega

theorem tailB_mem (e x : UInt8) (h : e.toNat < 255) :
    ((Interval.create (Bound.increment e) (255 : UInt8) : ClassBytesRange).start ≤ x ∧
      x ≤ (Interval.create (Bound.increment e) (255 : UInt8) : ClassBytesRange).end) ↔
    (e.toNat + 1 ≤ x.toNat) := by
  have h1 : (e + 1).toNat = e.toNat + 1 := by
    rw [UInt8.toNat_add]; simp; omega
  rw [incB, createB_mem _ _ _ (by rw [UInt8.le_iff_toNat_le, h1]; simp; omega),
    UInt8.le_iff_toNat_le, UInt8.le_iff_toNat_le, h1]
  have := x.toNat_lt
  simp
  omega

theorem memB_negate_ne (a : IntervalSet ClassBytesRange) (ha : CanonB a.ranges) (hne : a.ranges ≠ #[])
    (x : UInt8) : MemB a.negate.ranges x ↔ ¬ MemB a.ranges x := by
  have hn : 0 < a.ranges.size := by
    rcases Nat.eq_zero_or_pos a.ranges.size with h | h
    · exact absurd (Array.eq_empty_of_size_eq_zero h) hne
    · exact h
  have hv := (validB_iff _).mp ha.1
  have hc := canonB_lt _ ha
  have hgap := ha.2
  rw [memB_iff a.ranges x]
  unfold MemB
  rw [negate_ranges_toList a hne, exists_mem_append3]
  have hs : ∀ i, i < a.ranges.size → a.ranges[i]!.start.toNat ≤ a.ranges[i]!.end.toNat := fun i hi => by
    have := hv i hi; rwa [UInt8.le_iff_toNat_le] at this
  have key := gaps_iff a.ranges.size (fun i => a.ranges[i]!.start.toNat) (fun i => a.ranges[i]!.end.toNat)
    hn hs hc 255 x.toNat (by have := (a.ranges[a.ranges.size - 1]!.end).toNat_lt; omega) (by have := x.toNat_lt; omega)
  have hback : a.ranges.back! = a.ranges[a.ranges.size - 1]! := rfl
  have hH : (∃ r : ClassBytesRange, (r ∈ if Bound.asU32 (Bound.minValue : UInt8) < Interval.lo a.ranges[0]! then
        [Interval.create (Bound.minValue : UInt8) (Bound.decrement (Interval.lower a.ranges[0]!))] else []) ∧
        r.start ≤ x ∧ x ≤ r.end) ↔ (0 < a.ranges[0]!.start.toNat ∧ x.toNat + 1 ≤ a.ranges[0]!.start.toNat) := by
    simp only [minB, asU32B, lo_B, lower_B, decB]
    have hl : (0 : UInt8).toUInt32 < a.ranges[0]!.start.toUInt32 ↔ 0 < a.ranges[0]!.start.toNat := by
      simp [UInt32.lt_iff_toNat_lt]
    by_cases h : (0 : UInt8).toUInt32 < a.ranges[0]!.start.toUInt32
    · have h0 : 0 < a.ranges[0]!.start.toNat := hl.mp h
      have h1 : (1 : UInt8) ≤ a.ranges[0]!.start := by rw [UInt8.le_iff_toNat_le]; simp; omega
      simp only [h, ↓reduceIte, List.mem_singleton, exists_eq_left]
      rw [createB_mem _ _ _ (by rw [UInt8.le_iff_toNat_le]; simp), UInt8.le_iff_toNat_le, UInt8.le_iff_toNat_le,
        UInt8.toNat_sub_of_le _ _ h1]
      simp
      omega
    · have : ¬ 0 < a.ranges[0]!.start.toNat := fun h' => h (hl.mpr h')
      simp only [h, ↓reduceIte]
      simp [this]
  have hgap' : ∀ i, 1 ≤ i → i < a.ranges.size → a.ranges[i - 1]!.end.toNat + 1 < a.ranges[i]!.start.toNat := by
    intro i h1 h2
    have := hgap (i - 1) (by omega)
    rwa [Nat.sub_add_cancel h1] at this
  have hM : (∃ r : ClassBytesRange, r ∈ List.map (fun i => Interval.create
        (Bound.increment (Interval.upper a.ranges[i - 1]!)) (Bound.decrement (Interval.lower a.ranges[i]!)))
        (List.range' 1 (a.ranges.size - 1)) ∧ r.start ≤ x ∧ x ≤ r.end) ↔
      ∃ i, 1 ≤ i ∧ i < a.ranges.size ∧ a.ranges[i - 1]!.end.toNat + 1 ≤ x.toNat ∧
        x.toNat + 1 ≤ a.ranges[i]!.start.toNat := by
    constructor
    · rintro ⟨r, hr, hp⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
      have hi' := List.mem_range'_1.mp hi
      exact ⟨i, by omega, by omega, (midB_mem _ _ _ (hgap' i (by omega) (by omega))).mp hp⟩
    · rintro ⟨i, h1, h2, h3⟩
      exact ⟨_, List.mem_map_of_mem (List.mem_range'_1.mpr ⟨h1, by omega⟩),
        (midB_mem _ _ _ (hgap' i h1 h2)).mpr h3⟩
  have hT : (∃ r : ClassBytesRange, (r ∈ if Interval.hi a.ranges.back! < Bound.asU32 (Bound.maxValue : UInt8) then
        [Interval.create (Bound.increment (Interval.upper a.ranges.back!)) (Bound.maxValue : UInt8)] else []) ∧
        r.start ≤ x ∧ x ≤ r.end) ↔
      (a.ranges[a.ranges.size - 1]!.end.toNat < 255 ∧ a.ranges[a.ranges.size - 1]!.end.toNat + 1 ≤ x.toNat) := by
    simp only [maxB, asU32B, hi_B, upper_B, hback]
    have hl : a.ranges[a.ranges.size - 1]!.end.toUInt32 < (255 : UInt8).toUInt32 ↔
        a.ranges[a.ranges.size - 1]!.end.toNat < 255 := by
      simp [UInt32.lt_iff_toNat_lt]
    by_cases h : a.ranges[a.ranges.size - 1]!.end.toUInt32 < (255 : UInt8).toUInt32
    · simp only [h, ↓reduceIte, List.mem_singleton, exists_eq_left]
      rw [tailB_mem _ _ (hl.mp h)]
      exact ⟨fun h' => ⟨hl.mp h, h'⟩, fun h' => h'.2⟩
    · have : ¬ a.ranges[a.ranges.size - 1]!.end.toNat < 255 := fun h' => h (hl.mpr h')
      simp only [h, ↓reduceIte]
      simp [this]
  rw [hH, hM, hT]
  have key' := key
  simpa [UInt8.le_iff_toNat_le] using key'

/-- Needs the canonical form, not only sortedness: on `[96,96],[97,200]` the result holds 96 and 97 (run). -/
theorem memB_negate (a : IntervalSet ClassBytesRange) (ha : CanonB a.ranges) (x : UInt8) :
    MemB a.negate.ranges x ↔ ¬ MemB a.ranges x := by
  by_cases hne : a.ranges = #[]
  · have h1 : a.negate.ranges = #[Interval.create (0 : UInt8) 255] := by
      simp [IntervalSet.negate, hne, Id.run, minB, maxB, pure]
    rw [h1]
    have h2 : ¬ MemB a.ranges x := by simp [MemB, hne]
    simp only [h2, not_false_eq_true, iff_true]
    refine ⟨Interval.create (0 : UInt8) 255, by simp, ?_⟩
    rw [createB_mem _ _ _ (by decide)]
    exact ⟨by rw [UInt8.le_iff_toNat_le]; simp, by rw [UInt8.le_iff_toNat_le]; have := x.toNat_lt; simp; omega⟩
  · exact memB_negate_ne a ha hne x

/-- info: 'Leangrep.RegexSyntax.Hir.memB_negate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms memB_negate

/-! ### One pair of byte ranges -/

theorem isContiguous_B (a b : ClassBytesRange) :
    Interval.isContiguous a b = true ↔
      max a.start.toNat b.start.toNat ≤ min a.end.toNat b.end.toNat + 1 := by
  simp only [Interval.isContiguous, lo_B, hi_B, max, min, UInt32.le_iff_toNat_le, UInt8.toNat_toUInt32,
    decide_eq_true_eq]
  by_cases h1 : a.start.toNat ≤ b.start.toNat <;> by_cases h2 : a.end.toNat ≤ b.end.toNat <;>
    simp [h1, h2, UInt8.toNat_toUInt32] <;> omega

theorem isIntersectionEmpty_B (a b : ClassBytesRange) :
    Interval.isIntersectionEmpty a b = true ↔
      min a.end.toNat b.end.toNat < max a.start.toNat b.start.toNat := by
  simp only [Interval.isIntersectionEmpty, lo_B, hi_B, max, min, UInt32.le_iff_toNat_le, UInt32.lt_iff_toNat_lt,
    UInt8.toNat_toUInt32, decide_eq_true_eq, gt_iff_lt]
  by_cases h1 : a.start.toNat ≤ b.start.toNat <;> by_cases h2 : a.end.toNat ≤ b.end.toNat <;>
    simp [h1, h2, UInt8.toNat_toUInt32] <;> omega

theorem difference_B_both (a b : ClassBytesRange) (h1 : a.start.toNat < b.start.toNat)
    (h2 : b.end.toNat < a.end.toNat) (hb : b.start.toNat ≤ b.end.toNat) :
    Interval.difference a b = (some ⟨a.start, b.start - 1⟩, some ⟨b.end + 1, a.end⟩) := by
  have hn1 : (b.start - 1).toNat = b.start.toNat - 1 := by
    rw [UInt8.toNat_sub_of_le _ _ (by rw [UInt8.le_iff_toNat_le]; simp; omega)]; simp
  have hn2 : (b.end + 1).toNat = b.end.toNat + 1 := by
    have := a.end.toNat_lt
    rw [UInt8.toNat_add]; simp; omega
  have s1 : ¬ Interval.isSubset a b = true := by
    simp [Interval.isSubset, lo_B, hi_B, UInt32.le_iff_toNat_le, UInt8.toNat_toUInt32]; omega
  have s2 : ¬ Interval.isIntersectionEmpty a b = true := by
    rw [isIntersectionEmpty_B]; omega
  simp only [Interval.difference, s1, s2, Bool.false_eq_true, ↓reduceIte, lo_B, hi_B, lower_B, upper_B, incB, decB,
    create_B]
  have c1 : a.start ≤ b.start - 1 := by rw [UInt8.le_iff_toNat_le, hn1]; omega
  have c2 : b.end + 1 ≤ a.end := by rw [UInt8.le_iff_toNat_le, hn2]; omega
  have c3 : (b.start.toUInt32 > a.start.toUInt32) := by
    rw [gt_iff_lt, UInt32.lt_iff_toNat_lt]; simpa using h1
  have c4 : (b.end.toUInt32 < a.end.toUInt32) := by
    rw [UInt32.lt_iff_toNat_lt]; simpa using h2
  simp [c1, c2, c3, c4]

theorem difference_B_subset (a b : ClassBytesRange) (h1 : b.start.toNat ≤ a.start.toNat)
    (h2 : a.end.toNat ≤ b.end.toNat) (ha : a.start.toNat ≤ a.end.toNat) :
    Interval.difference a b = (none, none) := by
  have s1 : Interval.isSubset a b = true := by
    simp [Interval.isSubset, lo_B, hi_B, UInt32.le_iff_toNat_le, UInt8.toNat_toUInt32]; omega
  simp [Interval.difference, s1]

theorem difference_B_disjoint (a b : ClassBytesRange) (h : b.end.toNat < a.start.toNat ∨ a.end.toNat < b.start.toNat)
    (ha : a.start.toNat ≤ a.end.toNat) (hb : b.start.toNat ≤ b.end.toNat) :
    Interval.difference a b = (some a, none) := by
  have s1 : ¬ Interval.isSubset a b = true := by
    simp [Interval.isSubset, lo_B, hi_B, UInt32.le_iff_toNat_le, UInt8.toNat_toUInt32]; omega
  have s2 : Interval.isIntersectionEmpty a b = true := by
    rw [isIntersectionEmpty_B]; omega
  simp [Interval.difference, s1, s2]

theorem difference_B_lower (a b : ClassBytesRange) (h1 : a.start.toNat < b.start.toNat)
    (h2 : a.end.toNat ≤ b.end.toNat) (h3 : b.start.toNat ≤ a.end.toNat) :
    Interval.difference a b = (some ⟨a.start, b.start - 1⟩, none) := by
  have hn1 : (b.start - 1).toNat = b.start.toNat - 1 := by
    rw [UInt8.toNat_sub_of_le _ _ (by rw [UInt8.le_iff_toNat_le]; simp; omega)]; simp
  have s1 : ¬ Interval.isSubset a b = true := by
    simp [Interval.isSubset, lo_B, hi_B, UInt32.le_iff_toNat_le, UInt8.toNat_toUInt32]; omega
  have s2 : ¬ Interval.isIntersectionEmpty a b = true := by
    rw [isIntersectionEmpty_B]; omega
  simp only [Interval.difference, s1, s2, Bool.false_eq_true, ↓reduceIte, lo_B, hi_B, lower_B, upper_B, incB, decB,
    create_B]
  have c1 : a.start ≤ b.start - 1 := by rw [UInt8.le_iff_toNat_le, hn1]; omega
  have c3 : (b.start.toUInt32 > a.start.toUInt32) := by
    rw [gt_iff_lt, UInt32.lt_iff_toNat_lt]; simpa using h1
  have c4 : ¬ (b.end.toUInt32 < a.end.toUInt32) := by
    rw [UInt32.lt_iff_toNat_lt]; simp; omega
  simp [c1, c3, c4]

theorem difference_B_upper (a b : ClassBytesRange) (h1 : b.start.toNat ≤ a.start.toNat)
    (h2 : b.end.toNat < a.end.toNat) (h3 : a.start.toNat ≤ b.end.toNat) :
    Interval.difference a b = (some ⟨b.end + 1, a.end⟩, none) := by
  have hn2 : (b.end + 1).toNat = b.end.toNat + 1 := by
    have := a.end.toNat_lt
    rw [UInt8.toNat_add]; simp; omega
  have s1 : ¬ Interval.isSubset a b = true := by
    simp [Interval.isSubset, lo_B, hi_B, UInt32.le_iff_toNat_le, UInt8.toNat_toUInt32]; omega
  have s2 : ¬ Interval.isIntersectionEmpty a b = true := by
    rw [isIntersectionEmpty_B]; omega
  simp only [Interval.difference, s1, s2, Bool.false_eq_true, ↓reduceIte, lo_B, hi_B, lower_B, upper_B, incB, decB,
    create_B]
  have c2 : b.end + 1 ≤ a.end := by rw [UInt8.le_iff_toNat_le, hn2]; omega
  have c3 : ¬ (b.start.toUInt32 > a.start.toUInt32) := by
    rw [gt_iff_lt, UInt32.lt_iff_toNat_lt]; simp; omega
  have c4 : (b.end.toUInt32 < a.end.toUInt32) := by
    rw [UInt32.lt_iff_toNat_lt]; simpa using h2
  simp [c2, c3, c4]

theorem union_B_none (a b : ClassBytesRange) (h : ¬ Interval.isContiguous a b = true) :
    Interval.union a b = none := by
  simp [Interval.union, h]

theorem create_B_of_le (l u : UInt8) (h : l.toNat ≤ u.toNat) :
    (Interval.create l u : ClassBytesRange) = ⟨l, u⟩ := by
  simp [create_B, UInt8.le_iff_toNat_le, h]

theorem union_B_some (a b : ClassBytesRange) (h : Interval.isContiguous a b = true)
    (ha : a.start.toNat ≤ a.end.toNat) (hb : b.start.toNat ≤ b.end.toNat) :
    ∃ r : ClassBytesRange, Interval.union a b = some r ∧ r.start.toNat = min a.start.toNat b.start.toNat ∧
      r.end.toNat = max a.end.toNat b.end.toNat := by
  simp only [Interval.union, h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, lo_B, hi_B, lower_B, upper_B]
  by_cases c1 : a.start.toUInt32 ≤ b.start.toUInt32 <;> by_cases c2 : a.end.toUInt32 ≥ b.end.toUInt32
  all_goals
    have c1' : a.start.toNat ≤ b.start.toNat ↔ a.start.toUInt32 ≤ b.start.toUInt32 := by
      simp [UInt32.le_iff_toNat_le]
    have c2' : b.end.toNat ≤ a.end.toNat ↔ a.end.toUInt32 ≥ b.end.toUInt32 := by
      simp [UInt32.le_iff_toNat_le]
    simp only [c1, c2, ↓reduceIte]
    rw [create_B_of_le _ _ (by simp only [← c1', ← c2'] at *; omega)]
    exact ⟨_, rfl, by simp only [← c1', ← c2'] at *; omega, by simp only [← c1', ← c2'] at *; omega⟩

theorem intersect_B_none (a b : ClassBytesRange)
    (h : min a.end.toNat b.end.toNat < max a.start.toNat b.start.toNat) : Interval.intersect a b = none := by
  simp only [Interval.intersect, lo_B, hi_B, lower_B, upper_B, asU32B]
  by_cases c1 : a.start.toUInt32 ≥ b.start.toUInt32 <;> by_cases c2 : a.end.toUInt32 ≤ b.end.toUInt32
  all_goals
    have c1' : b.start.toNat ≤ a.start.toNat ↔ a.start.toUInt32 ≥ b.start.toUInt32 := by
      simp [UInt32.le_iff_toNat_le]
    have c2' : a.end.toNat ≤ b.end.toNat ↔ a.end.toUInt32 ≤ b.end.toUInt32 := by
      simp [UInt32.le_iff_toNat_le]
    simp only [c1, c2, ↓reduceIte]
    split
    · rename_i hle
      simp only [UInt32.le_iff_toNat_le, UInt8.toNat_toUInt32] at hle
      simp only [← c1', ← c2'] at *
      omega
    · rfl

theorem intersect_B_some (a b : ClassBytesRange)
    (h : max a.start.toNat b.start.toNat ≤ min a.end.toNat b.end.toNat) :
    ∃ r : ClassBytesRange, Interval.intersect a b = some r ∧ r.start.toNat = max a.start.toNat b.start.toNat ∧
      r.end.toNat = min a.end.toNat b.end.toNat := by
  simp only [Interval.intersect, lo_B, hi_B, lower_B, upper_B, asU32B]
  by_cases c1 : a.start.toUInt32 ≥ b.start.toUInt32 <;> by_cases c2 : a.end.toUInt32 ≤ b.end.toUInt32
  all_goals
    have c1' : b.start.toNat ≤ a.start.toNat ↔ a.start.toUInt32 ≥ b.start.toUInt32 := by
      simp [UInt32.le_iff_toNat_le]
    have c2' : a.end.toNat ≤ b.end.toNat ↔ a.end.toUInt32 ≤ b.end.toUInt32 := by
      simp [UInt32.le_iff_toNat_le]
    simp only [c1, c2, ↓reduceIte]
    split
    · rename_i hle
      simp only [UInt32.le_iff_toNat_le, UInt8.toNat_toUInt32] at hle
      simp only [← c1', ← c2'] at *
      rw [create_B_of_le _ _ (by omega)]
      exact ⟨_, rfl, by dsimp only; omega, by dsimp only; omega⟩
    · rename_i hle
      simp only [UInt32.le_iff_toNat_le, UInt8.toNat_toUInt32, Nat.not_le] at hle
      simp only [← c1', ← c2'] at *
      omega

/-! ### Scalar values -/

theorem char_valid (c : Char) : c.toNat < 0xD800 ∨ (0xDFFF < c.toNat ∧ c.toNat < 0x110000) := c.valid

theorem char_le_iff (a b : Char) : a ≤ b ↔ a.toNat ≤ b.toNat := by
  rw [Char.le_def, UInt32.le_iff_toNat_le]; rfl

theorem char_lt_iff (a b : Char) : a < b ↔ a.toNat < b.toNat := by
  rw [Char.lt_def, UInt32.lt_iff_toNat_lt]; rfl

theorem char_toNat_ofNat (n : Nat) (h : n < 0xD800 ∨ (0xDFFF < n ∧ n < 0x110000)) :
    (Char.ofNat n).toNat = n := by
  have hv : n.isValidChar := h
  rw [Char.ofNat]
  simp only [hv, ↓reduceDIte]
  exact UInt32.toNat_ofNatLT ..

theorem memU_iff (rs : Array ClassUnicodeRange) (x : Char) :
    MemU rs x ↔ ∃ i, i < rs.size ∧ rs[i]!.start ≤ x ∧ x ≤ rs[i]!.end := by
  unfold MemU
  constructor
  · rintro ⟨r, hr, h1, h2⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    have hi' : i < rs.size := by simpa using hi
    exact ⟨i, hi', by rw [getB rs i hi']; simpa using ⟨h1, h2⟩⟩
  · rintro ⟨i, hi, h⟩
    rw [getB rs i hi] at h
    exact ⟨rs[i], by simp, h⟩

theorem validU_iff (rs : Array ClassUnicodeRange) :
    ValidU rs ↔ ∀ i, i < rs.size → rs[i]!.start ≤ rs[i]!.end := by
  unfold ValidU
  constructor
  · intro h i hi
    rw [getB rs i hi]
    exact h rs[i] (by simp)
  · intro h r hr
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    have hi' : i < rs.size := by simpa using hi
    have := h i hi'
    rw [getB rs i hi'] at this
    simpa using this

theorem canonU_lt (rs : Array ClassUnicodeRange) (h : CanonU rs) :
    ∀ i j, i < j → j < rs.size → rs[i]!.end.toNat < rs[j]!.start.toNat := by
  intro i j hij
  induction j with
  | zero => omega
  | succ j ih =>
    intro hj
    have h1 := h.2 j hj
    have h2 := (validU_iff rs).mp h.1 j (by omega)
    rw [char_le_iff] at h2
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hij) with rfl | hlt
    · omega
    · have := ih hlt (by omega); omega

theorem lower_U (r : ClassUnicodeRange) : Interval.lower r = r.start := rfl
theorem upper_U (r : ClassUnicodeRange) : Interval.upper r = r.end := rfl
theorem lo_U (r : ClassUnicodeRange) : Interval.lo r = r.start.val := rfl
theorem hi_U (r : ClassUnicodeRange) : Interval.hi r = r.end.val := rfl
theorem minU : (Bound.minValue : Char) = '\x00' := rfl
theorem maxU : (Bound.maxValue : Char) = Char.ofNat 0x10FFFF := rfl
theorem asU32U (c : Char) : Bound.asU32 c = c.val := rfl

theorem create_U (l u : Char) :
    (Interval.create l u : ClassUnicodeRange) = if l ≤ u then ⟨l, u⟩ else ⟨u, l⟩ := by
  simp only [Interval.create, asU32U, Interval.raw]
  rfl

/-- `Bound.increment` on a scalar value, as a natural: it skips the gap `D800..DFFF`. -/
theorem incU_toNat (e : Char) (h : e.toNat < 0x10FFFF) :
    (Bound.increment e : Char).toNat = if e.toNat = 0xD7FF then 0xE000 else e.toNat + 1 := by
  have he := char_valid e
  show (if e.val == 0xD7FF then Char.ofNat 0xE000 else Char.ofNat (e.val.toNat + 1)).toNat = _
  by_cases h1 : e.toNat = 0xD7FF
  · have h2 : e.val = 0xD7FF := UInt32.toNat_inj.mp (by simpa using h1)
    simp only [h2, beq_self_eq_true, ↓reduceIte, h1]
    exact char_toNat_ofNat _ (by omega)
  · have h2 : (e.val == 0xD7FF) = false := by
      cases hb : (e.val == 0xD7FF)
      · rfl
      · exact absurd (UInt32.toNat_inj.mpr (beq_iff_eq.mp hb) ▸ rfl : e.val.toNat = (0xD7FF : UInt32).toNat) (by simpa using h1)
    simp only [h2, Bool.false_eq_true, ↓reduceIte, h1]
    exact char_toNat_ofNat _ (by simp at *; omega)

/-- `Bound.decrement` on a scalar value, as a natural. -/
theorem decU_toNat (s : Char) (h : 0 < s.toNat) :
    (Bound.decrement s : Char).toNat = if s.toNat = 0xE000 then 0xD7FF else s.toNat - 1 := by
  have hs := char_valid s
  show (if s.val == 0xE000 then Char.ofNat 0xD7FF else Char.ofNat (s.val.toNat - 1)).toNat = _
  by_cases h1 : s.toNat = 0xE000
  · have h2 : s.val = 0xE000 := UInt32.toNat_inj.mp (by simpa using h1)
    simp only [h2, beq_self_eq_true, ↓reduceIte, h1]
    exact char_toNat_ofNat _ (by omega)
  · have h2 : (s.val == 0xE000) = false := by
      cases hb : (s.val == 0xE000)
      · rfl
      · exact absurd (UInt32.toNat_inj.mpr (beq_iff_eq.mp hb) ▸ rfl : s.val.toNat = (0xE000 : UInt32).toNat) (by simpa using h1)
    simp only [h2, Bool.false_eq_true, ↓reduceIte, h1]
    exact char_toNat_ofNat _ (by simp at *; omega)

theorem ite_nat (c : Prop) [Decidable c] (a b v : Nat) (h : v = if c then a else b) :
    (c ∧ v = a) ∨ (¬ c ∧ v = b) := by
  split at h <;> simp_all

/-- The gap between two ranges, as `negate` builds it, holds exactly the values strictly between
them, and, when the ranges are `..D7FF` and `E000..`, the two values `create` puts in order. -/
theorem midU_mem (e s x : Char) (h : e.toNat + 1 < s.toNat) :
    ((Interval.create (Bound.increment e) (Bound.decrement s) : ClassUnicodeRange).start ≤ x ∧
      x ≤ (Interval.create (Bound.increment e) (Bound.decrement s) : ClassUnicodeRange).end) ↔
    ((e.toNat + 1 ≤ x.toNat ∧ x.toNat + 1 ≤ s.toNat) ∨
      (e.toNat = 0xD7FF ∧ s.toNat = 0xE000 ∧ (x.toNat = 0xD7FF ∨ x.toNat = 0xE000))) := by
  have he := char_valid e
  have hs := char_valid s
  have hx := char_valid x
  have h1 := ite_nat _ _ _ _ (incU_toNat e (by omega))
  have h2 := ite_nat _ _ _ _ (decU_toNat s (by omega))
  rw [create_U]
  split
  · rename_i hle
    rw [char_le_iff] at hle
    show _ ≤ x ∧ x ≤ _ ↔ _
    simp only [char_le_iff]
    omega
  · rename_i hle
    rw [char_le_iff] at hle
    show _ ≤ x ∧ x ≤ _ ↔ _
    simp only [char_le_iff]
    omega

theorem tailU_mem (e x : Char) (h : e.toNat < 0x10FFFF) :
    ((Interval.create (Bound.increment e) (Char.ofNat 0x10FFFF) : ClassUnicodeRange).start ≤ x ∧
      x ≤ (Interval.create (Bound.increment e) (Char.ofNat 0x10FFFF) : ClassUnicodeRange).end) ↔
    ((e.toNat = 0xD7FF ∧ 0xE000 ≤ x.toNat) ∨ (¬ e.toNat = 0xD7FF ∧ e.toNat + 1 ≤ x.toNat)) := by
  have he := char_valid e
  have hx := char_valid x
  have h1 := ite_nat _ _ _ _ (incU_toNat e h)
  have h2 : (Char.ofNat 0x10FFFF).toNat = 0x10FFFF := char_toNat_ofNat _ (by omega)
  rw [create_U]
  split
  · rename_i hle
    rw [char_le_iff] at hle
    show _ ≤ x ∧ x ≤ _ ↔ _
    simp only [char_le_iff]
    omega
  · rename_i hle
    rw [char_le_iff] at hle
    omega

theorem headU_mem (s x : Char) (h : 0 < s.toNat) :
    ((Interval.create (Bound.minValue : Char) (Bound.decrement s) : ClassUnicodeRange).start ≤ x ∧
      x ≤ (Interval.create (Bound.minValue : Char) (Bound.decrement s) : ClassUnicodeRange).end) ↔
    (x.toNat + 1 ≤ s.toNat) := by
  have hs := char_valid s
  have hx := char_valid x
  have h2 := ite_nat _ _ _ _ (decU_toNat s h)
  have h1 : (Bound.minValue : Char).toNat = 0 := rfl
  rw [create_U]
  split
  · rename_i hle
    rw [char_le_iff] at hle
    show _ ≤ x ∧ x ≤ _ ↔ _
    simp only [char_le_iff]
    omega
  · rename_i hle
    rw [char_le_iff] at hle
    omega

theorem tail_arith (e x : Nat)
    (hx : x < 0xD800 ∨ 0xDFFF < x ∧ x < 0x110000) :
    ((e = 0xD7FF ∧ 0xE000 ≤ x) ∨ (¬ e = 0xD7FF ∧ e + 1 ≤ x)) ↔ e + 1 ≤ x := by
  omega

theorem memU_negate_ne (a : IntervalSet ClassUnicodeRange) (ha : CanonU a.ranges) (hne : a.ranges ≠ #[])
    (x : Char) : MemU a.negate.ranges x ↔
      ¬ MemU a.ranges x ∨ (GapPair a.ranges ∧ (x.toNat = 0xD7FF ∨ x.toNat = 0xE000)) := by
  have hn : 0 < a.ranges.size := by
    rcases Nat.eq_zero_or_pos a.ranges.size with h | h
    · exact absurd (Array.eq_empty_of_size_eq_zero h) hne
    · exact h
  have hv := (validU_iff _).mp ha.1
  have hc := canonU_lt _ ha
  have hgap := ha.2
  have hx := char_valid x
  rw [memU_iff a.ranges x]
  unfold MemU
  rw [negate_ranges_toList a hne, exists_mem_append3]
  have hs : ∀ i, i < a.ranges.size → a.ranges[i]!.start.toNat ≤ a.ranges[i]!.end.toNat := fun i hi => by
    have := hv i hi; rwa [char_le_iff] at this
  have hlast := char_valid (a.ranges[a.ranges.size - 1]!.end)
  have key := gaps_iff a.ranges.size (fun i => a.ranges[i]!.start.toNat) (fun i => a.ranges[i]!.end.toNat)
    hn hs hc 0x10FFFF x.toNat (by omega) (by omega)
  have hback : a.ranges.back! = a.ranges[a.ranges.size - 1]! := rfl
  have hgap' : ∀ i, 1 ≤ i → i < a.ranges.size → a.ranges[i - 1]!.end.toNat + 1 < a.ranges[i]!.start.toNat := by
    intro i h1 h2
    have := hgap (i - 1) (by omega)
    rwa [Nat.sub_add_cancel h1] at this
  have hH : (∃ r : ClassUnicodeRange, (r ∈ if Bound.asU32 (Bound.minValue : Char) < Interval.lo a.ranges[0]! then
        [Interval.create (Bound.minValue : Char) (Bound.decrement (Interval.lower a.ranges[0]!))] else []) ∧
        r.start ≤ x ∧ x ≤ r.end) ↔ (0 < a.ranges[0]!.start.toNat ∧ x.toNat + 1 ≤ a.ranges[0]!.start.toNat) := by
    simp only [asU32U, lo_U, lower_U]
    have hl : (Bound.minValue : Char).val < a.ranges[0]!.start.val ↔ 0 < a.ranges[0]!.start.toNat := by
      rw [UInt32.lt_iff_toNat_lt]; exact Iff.rfl
    by_cases h : (Bound.minValue : Char).val < a.ranges[0]!.start.val
    · have h0 : 0 < a.ranges[0]!.start.toNat := hl.mp h
      simp only [h, ↓reduceIte, List.mem_singleton, exists_eq_left]
      rw [headU_mem _ _ h0]
      exact ⟨fun h' => ⟨h0, h'⟩, fun h' => h'.2⟩
    · have : ¬ 0 < a.ranges[0]!.start.toNat := fun h' => h (hl.mpr h')
      simp only [h, ↓reduceIte]
      simp [this]
  have hM : (∃ r : ClassUnicodeRange, r ∈ List.map (fun i => Interval.create
        (Bound.increment (Interval.upper a.ranges[i - 1]!)) (Bound.decrement (Interval.lower a.ranges[i]!)))
        (List.range' 1 (a.ranges.size - 1)) ∧ r.start ≤ x ∧ x ≤ r.end) ↔
      (∃ i, 1 ≤ i ∧ i < a.ranges.size ∧ a.ranges[i - 1]!.end.toNat + 1 ≤ x.toNat ∧
        x.toNat + 1 ≤ a.ranges[i]!.start.toNat) ∨
      (GapPair a.ranges ∧ (x.toNat = 0xD7FF ∨ x.toNat = 0xE000)) := by
    constructor
    · rintro ⟨r, hr, hp⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
      have hi' := List.mem_range'_1.mp hi
      rcases (midU_mem _ _ _ (hgap' i (by omega) (by omega))).mp hp with h | ⟨h1, h2, h3⟩
      · exact Or.inl ⟨i, by omega, by omega, h⟩
      · exact Or.inr ⟨⟨i - 1, by omega, h1, by rwa [Nat.sub_add_cancel (by omega)]⟩, h3⟩
    · rintro (⟨i, h1, h2, h3⟩ | ⟨⟨k, hk, hk1, hk2⟩, hx'⟩)
      · exact ⟨_, List.mem_map_of_mem (List.mem_range'_1.mpr ⟨h1, by omega⟩),
          (midU_mem _ _ _ (hgap' i h1 h2)).mpr (Or.inl h3)⟩
      · have hk' : k + 1 - 1 = k := by omega
        exact ⟨_, List.mem_map_of_mem (List.mem_range'_1.mpr ⟨by omega, by omega⟩),
          (midU_mem _ _ _ (hgap' (k + 1) (by omega) hk)).mpr
            (Or.inr (by rw [hk']; exact ⟨hk1, hk2, hx'⟩))⟩
  have hT : (∃ r : ClassUnicodeRange, (r ∈ if Interval.hi a.ranges.back! < Bound.asU32 (Bound.maxValue : Char) then
        [Interval.create (Bound.increment (Interval.upper a.ranges.back!)) (Bound.maxValue : Char)] else []) ∧
        r.start ≤ x ∧ x ≤ r.end) ↔
      (a.ranges[a.ranges.size - 1]!.end.toNat < 0x10FFFF ∧ a.ranges[a.ranges.size - 1]!.end.toNat + 1 ≤ x.toNat) := by
    simp only [maxU, asU32U, hi_U, upper_U, hback]
    have hmax : (Char.ofNat 0x10FFFF).toNat = 0x10FFFF := char_toNat_ofNat _ (by omega)
    have hl : a.ranges[a.ranges.size - 1]!.end.val < (Char.ofNat 0x10FFFF).val ↔
        a.ranges[a.ranges.size - 1]!.end.toNat < 0x10FFFF := by
      rw [← Char.lt_def, char_lt_iff, hmax]
    by_cases h : a.ranges[a.ranges.size - 1]!.end.val < (Char.ofNat 0x10FFFF).val
    · have h0 := hl.mp h
      simp only [h, ↓reduceIte, List.mem_singleton, exists_eq_left]
      rw [tailU_mem _ _ h0, tail_arith _ _ hx]
      exact ⟨fun h' => ⟨h0, h'⟩, fun h' => h'.2⟩
    · have : ¬ a.ranges[a.ranges.size - 1]!.end.toNat < 0x10FFFF := fun h' => h (hl.mpr h')
      simp only [h, ↓reduceIte]
      simp [this]
  rw [hH, hM, hT]
  simp only [char_le_iff]
  constructor
  · rintro (h | (h | h) | h)
    · exact Or.inl (key.mp (Or.inl h))
    · exact Or.inl (key.mp (Or.inr (Or.inl h)))
    · exact Or.inr h
    · exact Or.inl (key.mp (Or.inr (Or.inr h)))
  · rintro (h | h)
    · rcases key.mpr h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (Or.inl h))
      · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl (Or.inr h))

/-- **What the code does** (run: 0 of 20,000 failures). rg 15.2.0 does the same:
`[^\x{D7FF}\x{E000}]` matches U+D7FF and U+E000. -/
theorem memU_negate (a : IntervalSet ClassUnicodeRange) (ha : CanonU a.ranges) (x : Char) :
    MemU a.negate.ranges x ↔
      ¬ MemU a.ranges x ∨ (GapPair a.ranges ∧ (x.toNat = 0xD7FF ∨ x.toNat = 0xE000)) := by
  by_cases hne : a.ranges = #[]
  · have h1 : a.negate.ranges = #[Interval.create (Bound.minValue : Char) (Bound.maxValue : Char)] := by
      simp [IntervalSet.negate, hne, Id.run, pure]
    rw [h1]
    have h2 : ¬ MemU a.ranges x := by simp [MemU, hne]
    simp only [h2, not_false_eq_true, true_or, iff_true]
    have hx := char_valid x
    have hmax : (Char.ofNat 0x10FFFF).toNat = 0x10FFFF := char_toNat_ofNat _ (by omega)
    refine ⟨Interval.create (Bound.minValue : Char) (Bound.maxValue : Char), by simp, ?_⟩
    rw [create_U]
    have hle : (Bound.minValue : Char) ≤ (Bound.maxValue : Char) := by
      rw [char_le_iff, maxU, hmax]; exact Nat.zero_le _
    simp only [hle, ↓reduceIte]
    show _ ≤ x ∧ x ≤ _
    rw [char_le_iff, char_le_iff, maxU, hmax]
    exact ⟨Nat.zero_le _, by omega⟩
  · exact memU_negate_ne a ha hne x

/-- info: 'Leangrep.RegexSyntax.Hir.memU_negate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms memU_negate

/-- Negation is complement exactly when no range ends at U+D7FF with the next starting at U+E000. -/
theorem memU_negate_of_no_gapPair (a : IntervalSet ClassUnicodeRange) (ha : CanonU a.ranges) (hg : ¬ GapPair a.ranges)
    (x : Char) : MemU a.negate.ranges x ↔ ¬ MemU a.ranges x := by
  rw [memU_negate a ha x]
  simp [hg]


/-! ### Uniqueness of the canonical form (P13.35)

The arrays become lists of pairs of naturals. `CL ok l` says the pairs are in order and each adjacent
pair satisfies `ok` (for bytes, "not adjacent"; for scalar values also "not the pair across the
surrogate gap"). `D` is the set of values the type has. -/

/-- Some pair of `l` holds `x`. -/
def MemL (l : List (Nat × Nat)) (x : Nat) : Prop := ∃ p, p ∈ l ∧ p.1 ≤ x ∧ x ≤ p.2

def CL (ok : Nat → Nat → Prop) : List (Nat × Nat) → Prop
  | [] => True
  | [p] => p.1 ≤ p.2
  | p :: q :: t => p.1 ≤ p.2 ∧ ok p.2 q.1 ∧ CL ok (q :: t)

theorem CL_valid {ok : Nat → Nat → Prop} {p : Nat × Nat} {t} (h : CL ok (p :: t)) : p.1 ≤ p.2 := by
  cases t with
  | nil => exact h
  | cons q t => exact h.1

theorem CL_tail {ok : Nat → Nat → Prop} {p : Nat × Nat} {t} (h : CL ok (p :: t)) : CL ok t := by
  cases t with
  | nil => trivial
  | cons q t => exact h.2.2

theorem CL_gt {ok : Nat → Nat → Prop} (hok : ∀ e s, ok e s → e + 1 < s) :
    ∀ (t : List (Nat × Nat)) (p : Nat × Nat), CL ok (p :: t) → ∀ q ∈ t, p.2 + 1 < q.1 := by
  intro t
  induction t with
  | nil => intro p _ q hq; simp at hq
  | cons q0 t ih =>
    intro p h q hq
    have h1 := hok _ _ h.2.1
    have hq0 := CL_valid h.2.2
    rcases List.mem_cons.mp hq with rfl | hq
    · exact h1
    · have := ih q0 h.2.2 q hq; omega

theorem MemL_cons_iff (p : Nat × Nat) (t : List (Nat × Nat)) (x : Nat) :
    MemL (p :: t) x ↔ (p.1 ≤ x ∧ x ≤ p.2) ∨ MemL t x := by
  unfold MemL
  constructor
  · rintro ⟨r, hr, h⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact Or.inl h
    · exact Or.inr ⟨r, hr, h⟩
  · rintro (h | ⟨r, hr, h⟩)
    · exact ⟨p, List.mem_cons_self, h⟩
    · exact ⟨r, List.mem_cons_of_mem _ hr, h⟩

theorem CL_end_le {ok : Nat → Nat → Prop} {D : Nat → Prop} (hok : ∀ e s, ok e s → e + 1 < s)
    (hw : ∀ e e' s, D e → D e' → D s → ok e s → e < e' → ∃ w, D w ∧ e < w ∧ w ≤ e' ∧ w < s)
    (hw0 : ∀ e e', D e → D e' → e < e' → ∃ w, D w ∧ e < w ∧ w ≤ e')
    (p p' : Nat × Nat) (t t' : List (Nat × Nat)) (h' : CL ok (p' :: t'))
    (hD : ∀ q ∈ p :: t, D q.1 ∧ D q.2) (hD' : ∀ q ∈ p' :: t', D q.1 ∧ D q.2)
    (hm : ∀ x, D x → (MemL (p :: t) x ↔ MemL (p' :: t') x)) (hs : p.1 = p'.1) : p.2 ≤ p'.2 := by
  refine Nat.le_of_not_lt fun hlt => ?_
  have hp' := CL_valid h'
  have hpD := hD p List.mem_cons_self
  have hpD' := hD' p' List.mem_cons_self
  -- a witness above `p'.2`, at most `p.2`, below every start of `t'`
  have : ∃ w, D w ∧ p'.2 < w ∧ w ≤ p.2 ∧ ∀ q ∈ t', w < q.1 := by
    cases t' with
    | nil =>
      obtain ⟨w, h1, h2, h3⟩ := hw0 _ _ hpD'.2 hpD.2 hlt
      exact ⟨w, h1, h2, h3, by simp⟩
    | cons q t'' =>
      have hq := hD' q (List.mem_cons_of_mem _ List.mem_cons_self)
      obtain ⟨w, h1, h2, h3, h4⟩ := hw _ _ _ hpD'.2 hpD.2 hq.1 h'.2.1 hlt
      refine ⟨w, h1, h2, h3, ?_⟩
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact h4
      · have := CL_gt hok t'' q h'.2.2 r hr
        have := CL_valid h'.2.2
        omega
  obtain ⟨w, hwD, hw1, hw2, hw3⟩ := this
  have hmem : MemL (p :: t) w := (MemL_cons_iff _ _ _).mpr (Or.inl ⟨by omega, hw2⟩)
  obtain ⟨r, hr, hr1, hr2⟩ := (hm w hwD).mp hmem
  rcases List.mem_cons.mp hr with rfl | hr
  · omega
  · have := hw3 r hr; omega

theorem CL_ext {ok : Nat → Nat → Prop} {D : Nat → Prop} (hok : ∀ e s, ok e s → e + 1 < s)
    (hw : ∀ e e' s, D e → D e' → D s → ok e s → e < e' → ∃ w, D w ∧ e < w ∧ w ≤ e' ∧ w < s)
    (hw0 : ∀ e e', D e → D e' → e < e' → ∃ w, D w ∧ e < w ∧ w ≤ e') :
    ∀ (l l' : List (Nat × Nat)), CL ok l → CL ok l' → (∀ q ∈ l, D q.1 ∧ D q.2) →
      (∀ q ∈ l', D q.1 ∧ D q.2) → (∀ x, D x → (MemL l x ↔ MemL l' x)) → l = l' := by
  intro l
  induction l with
  | nil =>
    intro l' _ h' _ hD' hm
    cases l' with
    | nil => rfl
    | cons p' t' =>
      have hp := hD' p' List.mem_cons_self
      have := (hm _ hp.1).mpr ((MemL_cons_iff _ _ _).mpr (Or.inl ⟨Nat.le_refl _, CL_valid h'⟩))
      obtain ⟨r, hr, _⟩ := this
      simp at hr
  | cons p t ih =>
    intro l' h h' hD hD' hm
    cases l' with
    | nil =>
      have hp := hD p List.mem_cons_self
      have := (hm _ hp.1).mp ((MemL_cons_iff _ _ _).mpr (Or.inl ⟨Nat.le_refl _, CL_valid h⟩))
      obtain ⟨r, hr, _⟩ := this
      simp at hr
    | cons p' t' =>
      have hp := CL_valid h
      have hp' := CL_valid h'
      have hpD := hD p List.mem_cons_self
      have hpD' := hD' p' List.mem_cons_self
      -- the first member is the first start
      have lower : ∀ (p : Nat × Nat) (t : List (Nat × Nat)), CL ok (p :: t) → ∀ x,
          MemL (p :: t) x → p.1 ≤ x := by
        intro p t h x hx
        obtain ⟨r, hr, hr1, _⟩ := hx
        have := CL_valid h
        rcases List.mem_cons.mp hr with rfl | hr
        · exact hr1
        · have := CL_gt hok t p h r hr; omega
      have e1 : p.1 = p'.1 := by
        have a1 := lower p' t' h' p.1
          ((hm _ hpD.1).mp ((MemL_cons_iff _ _ _).mpr (Or.inl ⟨Nat.le_refl _, hp⟩)))
        have a2 := lower p t h p'.1
          ((hm _ hpD'.1).mpr ((MemL_cons_iff _ _ _).mpr (Or.inl ⟨Nat.le_refl _, hp'⟩)))
        omega
      have e2 : p.2 = p'.2 := by
        have a1 := CL_end_le hok hw hw0 p p' t t' h' hD hD' hm e1
        have a2 := CL_end_le hok hw hw0 p' p t' t h hD' hD (fun x hx => (hm x hx).symm) e1.symm
        omega
      have hpp : p = p' := Prod.ext e1 e2
      subst hpp
      -- the tails have the same members
      have key : ∀ (t : List (Nat × Nat)), CL ok (p :: t) → ∀ x,
          MemL t x ↔ MemL (p :: t) x ∧ ¬ (p.1 ≤ x ∧ x ≤ p.2) := by
        intro t h x
        rw [MemL_cons_iff]
        constructor
        · intro hx
          refine ⟨Or.inr hx, ?_⟩
          obtain ⟨r, hr, hr1, _⟩ := hx
          have := CL_gt hok t p h r hr
          omega
        · rintro ⟨h1 | h1, h2⟩
          · exact absurd h1 h2
          · exact h1
      rw [ih t' (CL_tail h) (CL_tail h') (fun q hq => hD q (List.mem_cons_of_mem _ hq))
        (fun q hq => hD' q (List.mem_cons_of_mem _ hq)) ?_]
      intro x hx
      rw [key t h x, key t' h' x, hm x hx]

theorem CL_of_index (ok : Nat → Nat → Prop) (l : List (Nat × Nat))
    (h1 : ∀ i (hi : i < l.length), l[i].1 ≤ l[i].2)
    (h2 : ∀ i (hi : i + 1 < l.length), ok l[i].2 (l[i + 1]'hi).1) : CL ok l := by
  induction l with
  | nil => trivial
  | cons p t ih =>
    cases t with
    | nil => exact h1 0 (by simp)
    | cons q t =>
      refine ⟨h1 0 (by simp), h2 0 (by simp), ih ?_ ?_⟩
      · intro i hi; exact h1 (i + 1) (by simpa using hi)
      · intro i hi; exact h2 (i + 1) (by simpa using hi)

/-- The ranges of a byte array as pairs of naturals. -/
def pairsB (a : Array ClassBytesRange) : List (Nat × Nat) :=
  a.toList.map fun r => (r.start.toNat, r.end.toNat)

def pairsU (a : Array ClassUnicodeRange) : List (Nat × Nat) :=
  a.toList.map fun r => (r.start.toNat, r.end.toNat)

theorem CL_pairsB (a : Array ClassBytesRange) (h : CanonB a) :
    CL (fun e s => e + 1 < s) (pairsB a) := by
  apply CL_of_index
  · intro i hi
    have hi' : i < a.size := by simpa [pairsB] using hi
    have := (validB_iff a).mp h.1 i hi'
    rw [getB a i hi'] at this
    simpa [pairsB, UInt8.le_iff_toNat_le] using this
  · intro i hi
    have hi' : i + 1 < a.size := by simpa [pairsB] using hi
    have := h.2 i hi'
    rw [getB a i (by omega), getB a (i + 1) hi'] at this
    simpa [pairsB] using this

theorem memL_pairsB (a : Array ClassBytesRange) (u : UInt8) : MemL (pairsB a) u.toNat ↔ MemB a u := by
  unfold MemL MemB pairsB
  constructor
  · rintro ⟨p, hp, h1, h2⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
    exact ⟨r, hr, by simpa [UInt8.le_iff_toNat_le] using h1, by simpa [UInt8.le_iff_toNat_le] using h2⟩
  · rintro ⟨r, hr, h1, h2⟩
    exact ⟨_, List.mem_map_of_mem hr, by simpa [UInt8.le_iff_toNat_le] using h1,
      by simpa [UInt8.le_iff_toNat_le] using h2⟩

/-- The canonical form is unique: this is what turns "same members" into "same array". -/
theorem canonB_ext (a b : Array ClassBytesRange) (ha : CanonB a) (hb : CanonB b)
    (h : ∀ x, MemB a x ↔ MemB b x) : a = b := by
  have hD : ∀ c : Array ClassBytesRange, ∀ q ∈ pairsB c, q.1 < 256 ∧ q.2 < 256 := by
    intro c q hq
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hq
    exact ⟨r.start.toNat_lt, r.end.toNat_lt⟩
  have key := CL_ext (ok := fun e s => e + 1 < s) (D := fun x => x < 256) (fun _ _ h => h)
    (fun e e' s he he' hs hok hlt => ⟨e + 1, by omega, by omega, by omega, by omega⟩)
    (fun e e' he he' hlt => ⟨e + 1, by omega, by omega, by omega⟩)
    (pairsB a) (pairsB b) (CL_pairsB a ha) (CL_pairsB b hb) (hD a) (hD b) (by
      intro x hx
      have e1 : (UInt8.ofNat x).toNat = x := by simp; omega
      rw [← e1, memL_pairsB, memL_pairsB]
      exact h _)
  have hinj : Function.Injective fun r : ClassBytesRange => (r.start.toNat, r.end.toNat) := by
    intro r r' hr
    cases r; cases r'
    simp only [Prod.mk.injEq] at hr
    obtain ⟨h1, h2⟩ := hr
    simp only [UInt8.toNat_inj] at h1 h2
    subst h1; subst h2; rfl
  exact Array.toList_inj.mp ((List.map_inj_right (fun x y h => hinj h)).mp key)

/-- info: 'Leangrep.RegexSyntax.Hir.canonB_ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms canonB_ext

/-- The values a `Char` can have, as naturals. -/
def ValidN (x : Nat) : Prop := x < 0xD800 ∨ (0xDFFF < x ∧ x < 0x110000)

/-- Adjacent pairs of a canonical scalar-value array with no `GapPair`: not adjacent as `u32`s, and not
the pair `..D7FF`, `E000..`. -/
def okU (e s : Nat) : Prop := e + 1 < s ∧ ¬ (e = 0xD7FF ∧ s = 0xE000)

theorem CL_pairsU (a : Array ClassUnicodeRange) (h : CanonU a) (hg : ¬ GapPair a) :
    CL okU (pairsU a) := by
  apply CL_of_index
  · intro i hi
    have hi' : i < a.size := by simpa [pairsU] using hi
    have := (validU_iff a).mp h.1 i hi'
    rw [getB a i hi', char_le_iff] at this
    simpa [pairsU] using this
  · intro i hi
    have hi' : i + 1 < a.size := by simpa [pairsU] using hi
    have h1 := h.2 i hi'
    have h2 : ¬ (a[i]!.end.toNat = 0xD7FF ∧ a[i + 1]!.start.toNat = 0xE000) :=
      fun hh => hg ⟨i, hi', hh.1, hh.2⟩
    rw [getB a i (by omega), getB a (i + 1) hi'] at h1 h2
    exact ⟨by simpa [pairsU] using h1, by simpa [pairsU] using h2⟩

theorem memL_pairsU (a : Array ClassUnicodeRange) (c : Char) : MemL (pairsU a) c.toNat ↔ MemU a c := by
  unfold MemL MemU pairsU
  constructor
  · rintro ⟨p, hp, h1, h2⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
    exact ⟨r, hr, (char_le_iff _ _).mpr h1, (char_le_iff _ _).mpr h2⟩
  · rintro ⟨r, hr, h1, h2⟩
    exact ⟨_, List.mem_map_of_mem hr, (char_le_iff _ _).mp h1, (char_le_iff _ _).mp h2⟩

theorem canonU_ext_of_no_gapPair (a b : Array ClassUnicodeRange) (ha : CanonU a) (hb : CanonU b)
    (hga : ¬ GapPair a) (hgb : ¬ GapPair b) (h : ∀ x, MemU a x ↔ MemU b x) : a = b := by
  have hD : ∀ c : Array ClassUnicodeRange, ∀ q ∈ pairsU c, ValidN q.1 ∧ ValidN q.2 := by
    intro c q hq
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hq
    exact ⟨char_valid r.start, char_valid r.end⟩
  have key := CL_ext (ok := okU) (D := ValidN) (fun _ _ h => h.1)
    (by
      intro e e' s he he' hs hok hlt
      unfold ValidN at he he' hs; unfold okU at hok
      by_cases hd : e = 0xD7FF
      · refine ⟨0xE000, ?_, ?_, ?_, ?_⟩ <;> (try unfold ValidN) <;> omega
      · refine ⟨e + 1, ?_, ?_, ?_, ?_⟩ <;> (try unfold ValidN) <;> omega)
    (by
      intro e e' he he' hlt
      unfold ValidN at he he'
      by_cases hd : e = 0xD7FF
      · refine ⟨0xE000, ?_, ?_, ?_⟩ <;> (try unfold ValidN) <;> omega
      · refine ⟨e + 1, ?_, ?_, ?_⟩ <;> (try unfold ValidN) <;> omega)
    (pairsU a) (pairsU b) (CL_pairsU a ha hga) (CL_pairsU b hb hgb) (hD a) (hD b) (by
      intro x hx
      rw [← char_toNat_ofNat x hx, memL_pairsU, memL_pairsU]
      exact h _)
  have hinj : Function.Injective fun r : ClassUnicodeRange => (r.start.toNat, r.end.toNat) := by
    intro r r' hr
    cases r; cases r'
    simp only [Prod.mk.injEq] at hr
    obtain ⟨h1, h2⟩ := hr
    have e1 := Char.ext (UInt32.toNat_inj.mp h1)
    have e2 := Char.ext (UInt32.toNat_inj.mp h2)
    subst e1; subst e2; rfl
  exact Array.toList_inj.mp ((List.map_inj_right (fun x y h => hinj h)).mp key)

/-- info: 'Leangrep.RegexSyntax.Hir.canonU_ext_of_no_gapPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms canonU_ext_of_no_gapPair

/-! ### `push` (P13.36)

`IntervalSet.push` is a binary search, a left merge and a loop that absorbs the ranges the new interval
touches. The proof is generic: a `PushView` gives a range type's bounds as naturals and the laws of its
`union`, `lt` and `==`; `push_loop` is the loop (the `for` with its `break`, reduced to a list loop by
`Std.Legacy.Range.forIn_eq_forIn_range'`, by induction on the length), `push_finish` the shape of
`(rs.extract 0 m).push iv1 ++ rs.extract stop rs.size`, `push_spec` the two put together. Bytes and scalar
values are the two views. -/

section PushProof
variable {I B : Type} [Interval I B] [Bound B] [BEq I] [Inhabited I]

/-- What the proof of `push` needs of a range type: the bounds as naturals and the laws of `union`, `lt` and `==`. -/
structure PushView (I : Type) {B : Type} [Interval I B] [Bound B] [BEq I] where
  st : I → Nat
  en : I → Nat
  union_none : ∀ a b, ¬ (max (st a) (st b) ≤ min (en a) (en b) + 1) → Interval.union a b = none
  union_some : ∀ a b, max (st a) (st b) ≤ min (en a) (en b) + 1 → st a ≤ en a → st b ≤ en b →
    ∃ r, Interval.union a b = some r ∧ st r = min (st a) (st b) ∧ en r = max (en a) (en b)
  lt_iff : ∀ a b, Interval.lt a b = true ↔ st a < st b ∨ (st a = st b ∧ en a < en b)
  beq_imp : ∀ a b, (a == b) = true → st a = st b ∧ en a = en b

/-- The absorbing loop of `push`: from `(iv, j)` over `List.range' j n` it ends at `(iv', s')` with `j ≤ s' ≤ j + n`,
the start unchanged, `iv'` the members of `iv` and of `rs[j .. s' - 1]`, and either the loop ran out or `rs[s']`
starts after `iv'` ends, not adjacent. -/
theorem push_loop (V : PushView I) (rs : Array I) (hv : ∀ k, k < rs.size → V.st rs[k]! ≤ V.en rs[k]!) :
    ∀ (n j : Nat) (iv : I), j + n ≤ rs.size → V.st iv ≤ V.en iv →
      (∀ k, j ≤ k → k < j + n → V.st iv ≤ V.st rs[k]!) →
      let r : I × Nat := Id.run (forIn (List.range' j n) (iv, j) fun j s =>
        match Interval.union s.fst rs[j]! with
        | some u => pure (ForInStep.yield (u, j + 1))
        | none => pure (ForInStep.done (s.fst, s.snd)))
      j ≤ r.2 ∧ r.2 ≤ j + n ∧ V.st r.1 = V.st iv ∧ V.st r.1 ≤ V.en r.1 ∧
      (r.2 = j + n ∨ V.en r.1 + 1 < V.st rs[r.2]!) ∧
      ∀ x, (V.st r.1 ≤ x ∧ x ≤ V.en r.1) ↔ (V.st iv ≤ x ∧ x ≤ V.en iv) ∨
        ∃ k, j ≤ k ∧ k < r.2 ∧ V.st rs[k]! ≤ x ∧ x ≤ V.en rs[k]! := by
  intro n
  induction n with
  | zero =>
    intro j iv _ hiv _
    simp only [List.range'_zero, List.forIn_nil, Id.run, pure]
    refine ⟨Nat.le_refl _, by omega, trivial, hiv, Or.inl rfl, ?_⟩
    intro x
    constructor
    · exact Or.inl
    · rintro (h | ⟨k, hk1, hk2, _⟩)
      · exact h
      · omega
  | succ n ih =>
    intro j iv hj hiv hst
    have hjs : j < rs.size := by omega
    have hvj := hv j hjs
    have hstj := hst j (Nat.le_refl _) (by omega)
    simp only [List.range'_succ, List.forIn_cons]
    cases hu : Interval.union iv rs[j]! with
    | none =>
      have hnc : ¬ (max (V.st iv) (V.st rs[j]!) ≤ min (V.en iv) (V.en rs[j]!) + 1) := by
        intro hc
        obtain ⟨r, hr, _⟩ := V.union_some _ _ hc hiv hvj
        rw [hu] at hr; cases hr
      simp only [Id.run, pure, bind]
      refine ⟨Nat.le_refl _, by omega, trivial, hiv, Or.inr (by omega), ?_⟩
      intro x
      constructor
      · exact Or.inl
      · rintro (h | ⟨k, hk1, hk2, _⟩)
        · exact h
        · omega
    | some u =>
      have hc : max (V.st iv) (V.st rs[j]!) ≤ min (V.en iv) (V.en rs[j]!) + 1 := by
        refine Classical.byContradiction fun hc => ?_
        have := V.union_none _ _ hc
        rw [hu] at this; cases this
      obtain ⟨r, hr, hr1, hr2⟩ := V.union_some _ _ hc hiv hvj
      rw [hu] at hr; cases hr
      have key := ih (j + 1) u (by omega) (by omega) (by
        intro k hk1 hk2
        have := hst k (by omega) (by omega)
        omega)
      simp only [Id.run, pure, bind] at key ⊢
      obtain ⟨k1, k2, k3, k4, k5, k6⟩ := key
      refine ⟨by omega, by omega, by omega, k4, ?_, ?_⟩
      · rcases k5 with h | h
        · exact Or.inl (by omega)
        · exact Or.inr h
      · intro x
        rw [k6 x]
        constructor
        · rintro (h | ⟨k, hk1, hk2, hk3⟩)
          · by_cases hxj : V.st rs[j]! ≤ x ∧ x ≤ V.en rs[j]!
            · exact Or.inr ⟨j, Nat.le_refl _, by omega, hxj⟩
            · exact Or.inl (by omega)
          · exact Or.inr ⟨k, by omega, hk2, hk3⟩
        · rintro (h | ⟨k, hk1, hk2, hk3⟩)
          · left; omega
          · by_cases hkj : k = j
            · subst hkj; left; omega
            · exact Or.inr ⟨k, by omega, hk2, hk3⟩

/-- The array `push` builds, `(rs.extract 0 m).push iv ++ rs.extract stop rs.size`, by index. -/
theorem rget_size {α : Type} (rs : Array α) (iv : α) (m stop : Nat) (hm : m ≤ rs.size) :
    ((rs.extract 0 m).push iv ++ rs.extract stop rs.size).size = m + 1 + (rs.size - stop) := by
  simp [Array.size_extract]; omega

theorem rget_lt {α : Type} [Inhabited α] (rs : Array α) (iv : α) (m stop : Nat) (hm : m ≤ rs.size) (k : Nat)
    (hk : k < m) :
    ((rs.extract 0 m).push iv ++ rs.extract stop rs.size)[k]! = rs[k]! := by
  have h1 : k < rs.size := by omega
  have h2 : k < ((rs.extract 0 m).push iv ++ rs.extract stop rs.size).size := by rw [rget_size _ _ _ _ hm]; omega
  rw [getB _ _ h2, getB _ _ h1]
  rw [Array.getElem_append_left (by simp [Array.size_extract]; omega)]
  rw [Array.getElem_push_lt (by simp [Array.size_extract]; omega)]
  simp

theorem rget_eq {α : Type} [Inhabited α] (rs : Array α) (iv : α) (m stop : Nat) (hm : m ≤ rs.size) :
    ((rs.extract 0 m).push iv ++ rs.extract stop rs.size)[m]! = iv := by
  have h2 : m < ((rs.extract 0 m).push iv ++ rs.extract stop rs.size).size := by rw [rget_size _ _ _ _ hm]; omega
  rw [getB _ _ h2]
  rw [Array.getElem_append_left (by simp [Array.size_extract]; omega)]
  simp [Array.getElem_push, Array.size_extract]
  omega

theorem rget_gt {α : Type} [Inhabited α] (rs : Array α) (iv : α) (m stop : Nat) (hm : m ≤ rs.size)
    (hs : stop ≤ rs.size) (k : Nat) (hk : m < k) (hk2 : k < m + 1 + (rs.size - stop)) :
    ((rs.extract 0 m).push iv ++ rs.extract stop rs.size)[k]! = rs[stop + (k - m - 1)]! := by
  have h1 : stop + (k - m - 1) < rs.size := by omega
  have h2 : k < ((rs.extract 0 m).push iv ++ rs.extract stop rs.size).size := by rw [rget_size _ _ _ _ hm]; omega
  rw [getB _ _ h2, getB _ _ h1]
  rw [Array.getElem_append_right (by simp [Array.size_extract]; omega)]
  simp [Array.size_extract]
  congr 1
  omega

/-- A value is in some range of the array (in the naturals the view gives). -/
def MemG (V : PushView I) (rs : Array I) (x : Nat) : Prop :=
  ∃ k, k < rs.size ∧ V.st rs[k]! ≤ x ∧ x ≤ V.en rs[k]!

/-- Valid, sorted, disjoint and not adjacent: `CanonB` and `CanonU` for any view. -/
def CanonG (V : PushView I) (rs : Array I) : Prop :=
  (∀ k, k < rs.size → V.st rs[k]! ≤ V.en rs[k]!) ∧
    ∀ k, k + 1 < rs.size → V.en rs[k]! + 1 < V.st rs[k + 1]!

/-- The array `push` builds is canonical and has the members of `rs` and `iv`, given the facts the search, the
left merge and the loop establish (`hC` left join, `hD` right join, `hE` the members of the merged interval). -/
theorem push_finish (V : PushView I) (rs : Array I) (hc : CanonG V rs) (iv : I)
    (m stop : Nat) (iv1 : I) (hm : m ≤ stop) (hs : stop ≤ rs.size) (hb : V.st iv1 ≤ V.en iv1)
    (hC : m = 0 ∨ V.en rs[m - 1]! + 1 < V.st iv1)
    (hD : stop = rs.size ∨ V.en iv1 + 1 < V.st rs[stop]!)
    (hE : ∀ x, (V.st iv1 ≤ x ∧ x ≤ V.en iv1) ↔ (V.st iv ≤ x ∧ x ≤ V.en iv) ∨
      ∃ k, m ≤ k ∧ k < stop ∧ V.st rs[k]! ≤ x ∧ x ≤ V.en rs[k]!) :
    (∀ x, MemG V ((rs.extract 0 m).push iv1 ++ rs.extract stop rs.size) x ↔
      MemG V rs x ∨ (V.st iv ≤ x ∧ x ≤ V.en iv)) ∧
    CanonG V ((rs.extract 0 m).push iv1 ++ rs.extract stop rs.size) := by
  have hm' : m ≤ rs.size := by omega
  have hsz := rget_size rs iv1 m stop hm'
  constructor
  · intro x
    constructor
    · rintro ⟨k, hk, h1, h2⟩
      rw [hsz] at hk
      by_cases hkm : k < m
      · rw [rget_lt rs iv1 m stop hm' k hkm] at h1 h2
        exact Or.inl ⟨k, by omega, h1, h2⟩
      · by_cases hkm' : k = m
        · subst hkm'
          rw [rget_eq rs iv1 k stop hm'] at h1 h2
          rcases (hE x).mp ⟨h1, h2⟩ with h | ⟨j, hj1, hj2, hj3, hj4⟩
          · exact Or.inr h
          · exact Or.inl ⟨j, by omega, hj3, hj4⟩
        · rw [rget_gt rs iv1 m stop hm' hs k (by omega) hk] at h1 h2
          exact Or.inl ⟨_, by omega, h1, h2⟩
    · rintro (⟨k, hk, h1, h2⟩ | h)
      · by_cases hkm : k < m
        · exact ⟨k, by omega, by rwa [rget_lt rs iv1 m stop hm' k hkm], by rwa [rget_lt rs iv1 m stop hm' k hkm]⟩
        · by_cases hks : k < stop
          · have := (hE x).mpr (Or.inr ⟨k, by omega, hks, h1, h2⟩)
            exact ⟨m, by omega, by rw [rget_eq rs iv1 m stop hm']; exact this.1,
              by rw [rget_eq rs iv1 m stop hm']; exact this.2⟩
          · have e : stop + (m + 1 + (k - stop) - m - 1) = k := by omega
            have hg := rget_gt rs iv1 m stop hm' hs (m + 1 + (k - stop)) (by omega) (by omega)
            rw [e] at hg
            exact ⟨m + 1 + (k - stop), by omega, by rw [hg]; exact h1, by rw [hg]; exact h2⟩
      · have := (hE x).mpr (Or.inl h)
        exact ⟨m, by omega, by rw [rget_eq rs iv1 m stop hm']; exact this.1,
          by rw [rget_eq rs iv1 m stop hm']; exact this.2⟩
  · constructor
    · intro k hk
      rw [hsz] at hk
      by_cases hkm : k < m
      · rw [rget_lt rs iv1 m stop hm' k hkm]; exact hc.1 k (by omega)
      · by_cases hkm' : k = m
        · subst hkm'; rw [rget_eq rs iv1 k stop hm']; exact hb
        · rw [rget_gt rs iv1 m stop hm' hs k (by omega) hk]; exact hc.1 _ (by omega)
    · intro k hk
      rw [hsz] at hk
      by_cases hkm : k + 1 < m
      · rw [rget_lt rs iv1 m stop hm' k (by omega), rget_lt rs iv1 m stop hm' (k + 1) hkm]
        exact hc.2 k (by omega)
      · by_cases hkm' : k + 1 = m
        · rw [rget_lt rs iv1 m stop hm' k (by omega), hkm', rget_eq rs iv1 m stop hm']
          have : k = m - 1 := by omega
          rw [this]
          rcases hC with h | h
          · omega
          · exact h
        · by_cases hkm2 : k = m
          · subst hkm2
            rw [rget_eq rs iv1 k stop hm', rget_gt rs iv1 k stop hm' hs (k + 1) (by omega) (by omega)]
            have e : stop + (k + 1 - k - 1) = stop := by omega
            rw [e]
            rcases hD with h | h
            · omega
            · exact h
          · rw [rget_gt rs iv1 m stop hm' hs k (by omega) (by omega),
              rget_gt rs iv1 m stop hm' hs (k + 1) (by omega) (by omega)]
            have e : stop + (k + 1 - m - 1) = (stop + (k - m - 1)) + 1 := by omega
            rw [e]
            exact hc.2 _ (by omega)

/-- The binary search: `i` is at most the size, the ranges before it start at or before `iv`, the one at it at or
after. -/
theorem findIdx_facts (V : PushView I) (rs : Array I) (iv : I) :
    let i := (rs.findIdx? fun r => !Interval.lt r iv).getD rs.size
    i ≤ rs.size ∧ (∀ k, k < i → V.st rs[k]! ≤ V.st iv) ∧ (i < rs.size → V.st iv ≤ V.st rs[i]!) := by
  intro i
  cases h : rs.findIdx? (fun r => !Interval.lt r iv) with
  | none =>
    have hi : i = rs.size := by simp [i, h]
    rw [Array.findIdx?_eq_none_iff] at h
    refine ⟨by omega, ?_, by omega⟩
    intro k hk
    have := h rs[k]! (by rw [getB rs k (by omega)]; simp)
    have h2 : Interval.lt rs[k]! iv = true := by simpa using this
    rcases (V.lt_iff _ _).mp h2 with h3 | ⟨h3, _⟩ <;> omega
  | some i0 =>
    have hi : i = i0 := by simp [i, h]
    rw [Array.findIdx?_eq_some_iff_getElem] at h
    obtain ⟨h0, hp, hmin⟩ := h
    refine ⟨by omega, ?_, ?_⟩
    · intro k hk
      have := hmin k (by omega)
      have h2 : Interval.lt rs[k] iv = true := by simpa using this
      rw [getB rs k (by omega)]
      rcases (V.lt_iff _ _).mp h2 with h3 | ⟨h3, _⟩ <;> omega
    · intro _
      have h2 : Interval.lt rs[i0] iv = false := by simpa using hp
      rw [hi, getB rs i0 h0]
      have h3 : ¬ (V.st rs[i0] < V.st iv ∨ (V.st rs[i0] = V.st iv ∧ V.en rs[i0] < V.en iv)) := fun h =>
        by have := (V.lt_iff _ _).mpr h; rw [h2] at this; cases this
      omega

theorem canonG_lt (V : PushView I) (rs : Array I) (h : CanonG V rs) :
    ∀ i j, i < j → j < rs.size → V.en rs[i]! < V.st rs[j]! := by
  intro i j hij
  induction j with
  | zero => omega
  | succ j ih =>
    intro hj
    have h1 := h.2 j hj
    have h2 := h.1 j (by omega)
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hij) with rfl | hlt
    · omega
    · have := ih hlt (by omega); omega

/-- `push_loop` with the loop's result named, so that `erw` can put it in the goal (the match of the port's loop is
another auxiliary function than the one a statement elaborates to, equal only up to unfolding). -/
theorem push_loop_ex (V : PushView I) (rs : Array I) (hv : ∀ k, k < rs.size → V.st rs[k]! ≤ V.en rs[k]!)
    (n j : Nat) (iv : I) (h1 : j + n ≤ rs.size) (h2 : V.st iv ≤ V.en iv)
    (h3 : ∀ k, j ≤ k → k < j + n → V.st iv ≤ V.st rs[k]!) :
    ∃ r : I × Nat, (forIn (m := Id) (List.range' j n) (iv, j) fun j s =>
        match Interval.union s.fst rs[j]! with
        | some u => pure (ForInStep.yield (u, j + 1))
        | none => pure (ForInStep.done (s.fst, s.snd))) = r ∧
      j ≤ r.2 ∧ r.2 ≤ j + n ∧ V.st r.1 = V.st iv ∧ V.st r.1 ≤ V.en r.1 ∧
      (r.2 = j + n ∨ V.en r.1 + 1 < V.st rs[r.2]!) ∧
      ∀ x, (V.st r.1 ≤ x ∧ x ≤ V.en r.1) ↔ (V.st iv ≤ x ∧ x ≤ V.en iv) ∨
        ∃ k, j ≤ k ∧ k < r.2 ∧ V.st rs[k]! ≤ x ∧ x ≤ V.en rs[k]! :=
  ⟨_, rfl, push_loop V rs hv n j iv h1 h2 h3⟩

/-- `push`, for any view: the members of the set and the interval, and canonical. -/
theorem push_spec (V : PushView I) (a : IntervalSet I) (hc : CanonG V a.ranges) (iv : I)
    (hiv : V.st iv ≤ V.en iv) :
    (∀ x, MemG V (a.push iv).ranges x ↔ MemG V a.ranges x ∨ (V.st iv ≤ x ∧ x ≤ V.en iv)) ∧
      CanonG V (a.push iv).ranges := by
  have hf := findIdx_facts V a.ranges iv
  simp only [IntervalSet.push, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.add_sub_cancel, Nat.div_one]
  simp only [Id.run]
  generalize (a.ranges.findIdx? fun r => !Interval.lt r iv).getD a.ranges.size = i at hf ⊢
  obtain ⟨hi1, hi2, hi3⟩ := hf
  have hv := hc.1
  have hlt := canonG_lt V a.ranges hc
  have hge : ∀ k, i ≤ k → k < a.ranges.size → V.st iv ≤ V.st a.ranges[k]! := by
    intro k hk hk2
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt'
    · exact hi3 hk2
    · have h1 := hlt i k hlt' hk2
      have h2 := hv i (by omega)
      have h3 := hi3 (by omega)
      omega
  by_cases hb : (decide (i < a.ranges.size) && a.ranges[i]! == iv) = true
  · simp only [hb, ↓reduceIte]
    show (∀ x, MemG V a.ranges x ↔ _) ∧ CanonG V a.ranges
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    obtain ⟨hbi, hbe⟩ := hb
    have := V.beq_imp _ _ hbe
    refine ⟨fun x => ⟨fun h => Or.inl h, ?_⟩, hc⟩
    rintro (h | h)
    · exact h
    · exact ⟨i, hbi, by omega, by omega⟩
  · simp only [hb]
    by_cases h0 : i > 0
    · simp only [h0, ↓reduceIte]
      cases hu : Interval.union a.ranges[i - 1]! iv with
      | some u =>
        have hcg : max (V.st a.ranges[i - 1]!) (V.st iv) ≤ min (V.en a.ranges[i - 1]!) (V.en iv) + 1 := by
          refine Classical.byContradiction fun hcg => ?_
          have := V.union_none _ _ hcg
          rw [hu] at this; cases this
        obtain ⟨u', hu', hu1, hu2⟩ := V.union_some _ _ hcg (hv (i - 1) (by omega)) hiv
        rw [hu] at hu'; cases hu'
        have hs1 := hi2 (i - 1) (by omega)
        obtain ⟨r, hr, k1, k2, k3, k4, k5, k6⟩ := push_loop_ex V a.ranges hv (a.ranges.size - i) i u
          (by omega) (by have := hv (i - 1) (by omega); omega)
          (fun k hk hk2 => by have := hge k hk (by omega); omega)
        dsimp only
        erw [hr]
        refine push_finish V a.ranges hc iv (i - 1) r.2 r.1 (by omega) (by omega) k4 ?_ ?_ ?_
        · by_cases h00 : i - 1 = 0
          · exact Or.inl h00
          · right
            have h1 := hc.2 (i - 2) (by omega)
            have e : i - 2 + 1 = i - 1 := by omega
            have e2 : i - 1 - 1 = i - 2 := by omega
            rw [e] at h1; rw [e2]; omega
        · rcases k5 with h | h
          · exact Or.inl (by omega)
          · exact Or.inr h
        · intro x
          rw [k6 x]
          constructor
          · rintro (h | ⟨k, hk1, hk2, hk3⟩)
            · by_cases hx : V.st a.ranges[i - 1]! ≤ x ∧ x ≤ V.en a.ranges[i - 1]!
              · exact Or.inr ⟨i - 1, by omega, by omega, hx⟩
              · exact Or.inl (by omega)
            · exact Or.inr ⟨k, by omega, hk2, hk3⟩
          · rintro (h | ⟨k, hk1, hk2, hk3⟩)
            · left; omega
            · by_cases hk : k = i - 1
              · subst hk; left; omega
              · exact Or.inr ⟨k, by omega, hk2, hk3⟩
      | none =>
        have hnc : ¬ (max (V.st a.ranges[i - 1]!) (V.st iv) ≤ min (V.en a.ranges[i - 1]!) (V.en iv) + 1) := by
          intro hcg
          obtain ⟨r, hr, _⟩ := V.union_some _ _ hcg (hv (i - 1) (by omega)) hiv
          rw [hu] at hr; cases hr
        have hs1 := hi2 (i - 1) (by omega)
        have hv1 := hv (i - 1) (by omega)
        obtain ⟨r, hr, k1, k2, k3, k4, k5, k6⟩ := push_loop_ex V a.ranges hv (a.ranges.size - i) i iv
          (by omega) hiv (fun k hk hk2 => hge k hk (by omega))
        dsimp only
        erw [hr]
        refine push_finish V a.ranges hc iv i r.2 r.1 k1 (by omega) k4 (Or.inr (by omega)) ?_ k6
        rcases k5 with h | h
        · exact Or.inl (by omega)
        · exact Or.inr h
    · simp only [h0, ↓reduceIte]
      obtain ⟨r, hr, k1, k2, k3, k4, k5, k6⟩ := push_loop_ex V a.ranges hv (a.ranges.size - i) i iv
        (by omega) hiv (fun k hk hk2 => hge k hk (by omega))
      erw [hr]
      refine push_finish V a.ranges hc iv i r.2 r.1 k1 (by omega) k4 (Or.inl (by omega)) ?_ k6
      rcases k5 with h | h
      · exact Or.inl (by omega)
      · exact Or.inr h

end PushProof

/-! #### The scalar-value twins of the single-range lemmas, and the two views -/

theorem isContiguous_U (a b : ClassUnicodeRange) :
    Interval.isContiguous a b = true ↔
      max a.start.toNat b.start.toNat ≤ min a.end.toNat b.end.toNat + 1 := by
  have e : ∀ c : Char, c.val.toNat = c.toNat := fun _ => rfl
  simp only [Interval.isContiguous, lo_U, hi_U, max, min, UInt32.le_iff_toNat_le, decide_eq_true_eq]
  by_cases h1 : a.start.toNat ≤ b.start.toNat <;> by_cases h2 : a.end.toNat ≤ b.end.toNat <;>
    simp [h1, h2, e] <;> omega

theorem union_U_none (a b : ClassUnicodeRange) (h : ¬ Interval.isContiguous a b = true) :
    Interval.union a b = none := by
  simp [Interval.union, h]

theorem create_U_of_le (l u : Char) (h : l.toNat ≤ u.toNat) :
    (Interval.create l u : ClassUnicodeRange) = ⟨l, u⟩ := by
  simp [create_U, char_le_iff, h]

theorem union_U_some (a b : ClassUnicodeRange) (h : Interval.isContiguous a b = true)
    (ha : a.start.toNat ≤ a.end.toNat) (hb : b.start.toNat ≤ b.end.toNat) :
    ∃ r : ClassUnicodeRange, Interval.union a b = some r ∧ r.start.toNat = min a.start.toNat b.start.toNat ∧
      r.end.toNat = max a.end.toNat b.end.toNat := by
  simp only [Interval.union, h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, lo_U, hi_U, lower_U, upper_U]
  by_cases c1 : a.start.val ≤ b.start.val <;> by_cases c2 : a.end.val ≥ b.end.val
  all_goals
    have c1' : a.start.toNat ≤ b.start.toNat ↔ a.start.val ≤ b.start.val := by
      exact UInt32.le_iff_toNat_le.symm
    have c2' : b.end.toNat ≤ a.end.toNat ↔ a.end.val ≥ b.end.val := by
      exact UInt32.le_iff_toNat_le.symm
    simp only [c1, c2, ↓reduceIte]
    rw [create_U_of_le _ _ (by simp only [← c1', ← c2'] at *; omega)]
    exact ⟨_, rfl, by simp only [← c1', ← c2'] at *; omega, by simp only [← c1', ← c2'] at *; omega⟩

/-- `Interval.lt` on bytes: by start, then by end (Rust's derived `Ord`). -/
theorem lt_B (a b : ClassBytesRange) :
    Interval.lt a b = true ↔ a.start.toNat < b.start.toNat ∨ (a.start.toNat = b.start.toNat ∧ a.end.toNat < b.end.toNat) := by
  have e : a.start.toUInt32 = b.start.toUInt32 ↔ a.start.toNat = b.start.toNat := by
    rw [← UInt32.toNat_inj]; simp
  simp [Interval.lt, lo_B, hi_B, UInt32.lt_iff_toNat_lt, e]

theorem lt_U (a b : ClassUnicodeRange) :
    Interval.lt a b = true ↔ a.start.toNat < b.start.toNat ∨ (a.start.toNat = b.start.toNat ∧ a.end.toNat < b.end.toNat) := by
  have e : a.start.val = b.start.val ↔ a.start.toNat = b.start.toNat := by
    rw [← UInt32.toNat_inj]; rfl
  have e1 : a.start.val.toNat = a.start.toNat := rfl
  have e2 : b.start.val.toNat = b.start.toNat := rfl
  have e3 : a.end.val.toNat = a.end.toNat := rfl
  have e4 : b.end.val.toNat = b.end.toNat := rfl
  simp [Interval.lt, lo_U, hi_U, UInt32.lt_iff_toNat_lt, e, e1, e2, e3, e4]

/-- Bytes as a `PushView`. -/
def viewB : PushView ClassBytesRange where
  st r := r.start.toNat
  en r := r.end.toNat
  union_none a b h := union_B_none a b (fun hc => h ((isContiguous_B a b).mp hc))
  union_some a b h ha hb := union_B_some a b ((isContiguous_B a b).mpr h) ha hb
  lt_iff := lt_B
  beq_imp a b h := by
    have := (beqB_iff a b).mp h
    simp [this.1, this.2]

/-- Scalar values as a `PushView`. -/
def viewU : PushView ClassUnicodeRange where
  st r := r.start.toNat
  en r := r.end.toNat
  union_none a b h := union_U_none a b (fun hc => h ((isContiguous_U a b).mp hc))
  union_some a b h ha hb := union_U_some a b ((isContiguous_U a b).mpr h) ha hb
  lt_iff := lt_U
  beq_imp a b h := by
    have := (beqU_iff a b).mp h
    simp [this.1, this.2]

theorem memG_B (rs : Array ClassBytesRange) (x : UInt8) : MemG viewB rs x.toNat ↔ MemB rs x := by
  rw [memB_iff]
  simp only [MemG, viewB, UInt8.le_iff_toNat_le]

theorem canonG_B (rs : Array ClassBytesRange) : CanonG viewB rs ↔ CanonB rs := by
  unfold CanonG CanonB
  rw [validB_iff]
  simp only [viewB, UInt8.le_iff_toNat_le]

theorem memG_U (rs : Array ClassUnicodeRange) (x : Char) : MemG viewU rs x.toNat ↔ MemU rs x := by
  rw [memU_iff]
  simp only [MemG, viewU, char_le_iff]

theorem canonG_U (rs : Array ClassUnicodeRange) : CanonG viewU rs ↔ CanonU rs := by
  unfold CanonG CanonU
  rw [validU_iff]
  simp only [viewU, char_le_iff]

theorem memB_push (a : IntervalSet ClassBytesRange) (ha : CanonB a.ranges) (r : ClassBytesRange) (hr : r.start ≤ r.end)
    (x : UInt8) : MemB (a.push r).ranges x ↔ MemB a.ranges x ∨ (r.start ≤ x ∧ x ≤ r.end) := by
  have := (push_spec viewB a ((canonG_B _).mpr ha) r (UInt8.le_iff_toNat_le.mp hr)).1 x.toNat
  rw [memG_B, memG_B] at this
  rw [this]
  simp only [viewB, UInt8.le_iff_toNat_le]

/-- info: 'Leangrep.RegexSyntax.Hir.memB_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms memB_push

theorem canonB_push (a : IntervalSet ClassBytesRange) (ha : CanonB a.ranges) (r : ClassBytesRange)
    (hr : r.start ≤ r.end) : CanonB (a.push r).ranges :=
  (canonG_B _).mp (push_spec viewB a ((canonG_B _).mpr ha) r (UInt8.le_iff_toNat_le.mp hr)).2

/-- info: 'Leangrep.RegexSyntax.Hir.canonB_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms canonB_push

theorem memU_push (a : IntervalSet ClassUnicodeRange) (ha : CanonU a.ranges) (r : ClassUnicodeRange)
    (hr : r.start ≤ r.end) (x : Char) :
    MemU (a.push r).ranges x ↔ MemU a.ranges x ∨ (r.start ≤ x ∧ x ≤ r.end) := by
  have := (push_spec viewU a ((canonG_U _).mpr ha) r ((char_le_iff _ _).mp hr)).1 x.toNat
  rw [memG_U, memG_U] at this
  rw [this]
  simp only [viewU, char_le_iff]

/-- info: 'Leangrep.RegexSyntax.Hir.memU_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms memU_push

theorem canonU_push (a : IntervalSet ClassUnicodeRange) (ha : CanonU a.ranges) (r : ClassUnicodeRange)
    (hr : r.start ≤ r.end) : CanonU (a.push r).ranges :=
  (canonG_U _).mp (push_spec viewU a ((canonG_U _).mpr ha) r ((char_le_iff _ _).mp hr)).2

/-- info: 'Leangrep.RegexSyntax.Hir.canonU_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms canonU_push


/-! ### `intersect` (P13.37)

The loop is two pointers over the two arrays; the proof is generic in the range type (`IntView`) as `push`'s is. -/

section IntersectProof
set_option linter.unusedSectionVars false
variable {I B : Type} [Interval I B] [Bound B] [BEq I] [Inhabited I]

/-- What the proof of `intersect` needs of a range type: the bounds as naturals, `hi` as an order on them, and the
two outcomes of `Interval.intersect` on one pair. -/
structure IntView (I : Type) {B : Type} [Interval I B] [Bound B] where
  st : I → Nat
  en : I → Nat
  hi_lt : ∀ a b, Interval.hi a < Interval.hi b ↔ en a < en b
  inter_none : ∀ a b, min (en a) (en b) < max (st a) (st b) → Interval.intersect a b = none
  inter_some : ∀ a b, max (st a) (st b) ≤ min (en a) (en b) →
    ∃ r, Interval.intersect a b = some r ∧ st r = max (st a) (st b) ∧ en r = min (en a) (en b)

/-- The ranges from index `a` on contain `x`. -/
def MemFrom (V : IntView I) (rs : Array I) (a x : Nat) : Prop :=
  ∃ k, a ≤ k ∧ k < rs.size ∧ V.st rs[k]! ≤ x ∧ x ≤ V.en rs[k]!

/-- Sorted and disjoint, valid (adjacent ranges allowed). -/
def SortG (V : IntView I) (rs : Array I) : Prop :=
  (∀ k, k < rs.size → V.st rs[k]! ≤ V.en rs[k]!) ∧ ∀ k, k + 1 < rs.size → V.en rs[k]! < V.st rs[k + 1]!

theorem sortG_lt (V : IntView I) (rs : Array I) (h : SortG V rs) :
    ∀ i j, i < j → j < rs.size → V.en rs[i]! < V.st rs[j]! := by
  intro i j hij
  induction j with
  | zero => omega
  | succ j ih =>
    intro hj
    have h1 := h.2 j hj
    have h2 := h.1 j (by omega)
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hij) with rfl | hlt
    · omega
    · have := ih hlt (by omega); omega

theorem memFrom_split (V : IntView I) (rs : Array I) (a x : Nat) :
    MemFrom V rs a x ↔ (a < rs.size ∧ V.st rs[a]! ≤ x ∧ x ≤ V.en rs[a]!) ∨ MemFrom V rs (a + 1) x := by
  constructor
  · rintro ⟨k, h1, h2, h3, h4⟩
    rcases Nat.eq_or_lt_of_le h1 with rfl | h
    · exact Or.inl ⟨h2, h3, h4⟩
    · exact Or.inr ⟨k, h, h2, h3, h4⟩
  · rintro (⟨h1, h2, h3⟩ | ⟨k, h1, h2, h3, h4⟩)
    · exact ⟨a, Nat.le_refl _, h1, h2, h3⟩
    · exact ⟨k, by omega, h2, h3, h4⟩

theorem memFrom_gt (V : IntView I) (rs : Array I) (h : SortG V rs) (a x : Nat) (_ha : a < rs.size)
    (hx : MemFrom V rs (a + 1) x) : V.en rs[a]! < x := by
  obtain ⟨k, h1, h2, h3, h4⟩ := hx
  have := sortG_lt V rs h a k (by omega) h2
  omega

theorem push_get_lt (out : Array I) (J : I) (k : Nat) (h : k < out.size) : (out.push J)[k]! = out[k]! := by
  rw [getB _ _ (by simp; omega), getB _ _ h, Array.getElem_push_lt h]

theorem push_get_eq (out : Array I) (J : I) : (out.push J)[out.size]! = J := by
  rw [getB _ _ (by simp)]; simp

theorem memG_push (V : IntView I) (out : Array I) (J : I) (x : Nat) :
    (∃ k, k < (out.push J).size ∧ V.st (out.push J)[k]! ≤ x ∧ x ≤ V.en (out.push J)[k]!) ↔
      (∃ k, k < out.size ∧ V.st out[k]! ≤ x ∧ x ≤ V.en out[k]!) ∨ (V.st J ≤ x ∧ x ≤ V.en J) := by
  constructor
  · rintro ⟨k, hk, h⟩
    simp only [Array.size_push] at hk
    rcases Nat.lt_or_ge k out.size with h1 | h1
    · rw [push_get_lt _ _ _ h1] at h; exact Or.inl ⟨k, h1, h⟩
    · have : k = out.size := by omega
      subst this; rw [push_get_eq] at h; exact Or.inr h
  · rintro (⟨k, hk, h⟩ | h)
    · exact ⟨k, by simp; omega, by rw [push_get_lt _ _ _ hk]; exact h⟩
    · exact ⟨out.size, by simp, by rw [push_get_eq]; exact h⟩

/-- One round of the loop of `intersect`, as a function. -/
def stepS (xs ys : Array I) (s : Array I × Nat × Nat) : Array I × Nat × Nat :=
  let out := match Interval.intersect xs[s.2.1]! ys[s.2.2]! with | some ab => s.1.push ab | none => s.1
  if Interval.hi xs[s.2.1]! < Interval.hi ys[s.2.2]! then (out, s.2.1 + 1, s.2.2) else (out, s.2.1, s.2.2 + 1)

/-- The loop body of `intersect`, copied from the port. -/
def bodyI (xs ys : Array I) (s : Array I × Nat × Nat) : Id (ForInStep (Array I × Nat × Nat)) :=
  match Interval.intersect xs[s.snd.fst]! ys[s.snd.snd]! with
        | some ab =>
          if Interval.hi xs[s.snd.fst]! < Interval.hi ys[s.snd.snd]! then
            if s.snd.fst + 1 = xs.size then
              pure (ForInStep.done (s.fst.push ab, s.snd.fst + 1, s.snd.snd))
            else pure (ForInStep.yield (s.fst.push ab, s.snd.fst + 1, s.snd.snd))
          else
            if s.snd.snd + 1 = ys.size then
              pure (ForInStep.done (s.fst.push ab, s.snd.fst, s.snd.snd + 1))
            else pure (ForInStep.yield (s.fst.push ab, s.snd.fst, s.snd.snd + 1))
        | _ =>
          if Interval.hi xs[s.snd.fst]! < Interval.hi ys[s.snd.snd]! then
            if s.snd.fst + 1 = xs.size then pure (ForInStep.done (s.fst, s.snd.fst + 1, s.snd.snd))
            else pure (ForInStep.yield (s.fst, s.snd.fst + 1, s.snd.snd))
          else
            if s.snd.snd + 1 = ys.size then pure (ForInStep.done (s.fst, s.snd.fst, s.snd.snd + 1))
            else pure (ForInStep.yield (s.fst, s.snd.fst, s.snd.snd + 1))

theorem bodyI_eq (xs ys : Array I) (s : Array I × Nat × Nat) (ha : s.2.1 < xs.size) (hb : s.2.2 < ys.size) :
    bodyI xs ys s = if (stepS xs ys s).2.1 = xs.size ∨ (stepS xs ys s).2.2 = ys.size
      then pure (ForInStep.done (stepS xs ys s)) else pure (ForInStep.yield (stepS xs ys s)) := by
  obtain ⟨out, a, b⟩ := s
  simp only at ha hb
  unfold bodyI stepS
  rcases h : Interval.intersect xs[a]! ys[b]! with _ | ab <;>
    by_cases hh : Interval.hi xs[a]! < Interval.hi ys[b]! <;> simp [hh] <;> split <;> simp_all <;> omega


theorem stepS_ptr (xs ys : Array I) (out : Array I) (a b : Nat) :
    ((stepS xs ys (out, a, b)).2.1 = a + 1 ∧ (stepS xs ys (out, a, b)).2.2 = b) ∨
      ((stepS xs ys (out, a, b)).2.1 = a ∧ (stepS xs ys (out, a, b)).2.2 = b + 1) := by
  unfold stepS
  split <;> split <;> simp

/-- The two-pointer loop, for any invariant `P` the round keeps: it ends with a pointer at the end of its array. -/
theorem loop_gen (xs ys : Array I) (P : Array I → Nat → Nat → Prop)
    (hP : ∀ out a b, a < xs.size → b < ys.size → P out a b →
      P (stepS xs ys (out, a, b)).1 (stepS xs ys (out, a, b)).2.1 (stepS xs ys (out, a, b)).2.2) :
    ∀ (n s : Nat) (out : Array I) (a b : Nat), a < xs.size → b < ys.size →
      (xs.size - a) + (ys.size - b) ≤ n + 1 → P out a b →
      ∃ out' a' b', (forIn (m := Id) (List.range' s n) (out, a, b) fun _ st => bodyI xs ys st) = (out', a', b') ∧
        P out' a' b' ∧ (a' = xs.size ∨ b' = ys.size) := by
  intro n
  induction n with
  | zero => intro s out a b ha hb hn; omega
  | succ n ih =>
    intro s out a b ha hb hn hp
    rw [List.range'_succ, List.forIn_cons]
    have e := bodyI_eq xs ys (out, a, b) ha hb
    have hq := hP out a b ha hb hp
    generalize hS : stepS xs ys (out, a, b) = S at e hq
    obtain ⟨o', a', b'⟩ := S
    simp only at e hq
    simp only [e]
    by_cases hd : a' = xs.size ∨ b' = ys.size
    · simp only [hd, ↓reduceIte]
      exact ⟨o', a', b', rfl, hq, hd⟩
    · simp only [hd, ↓reduceIte]
      have hS' := stepS_ptr xs ys out a b
      rw [hS] at hS'
      simp only at hS'
      have h1 : a' < xs.size := by omega
      have h2 : b' < ys.size := by omega
      exact ih (s + 1) o' a' b' h1 h2 (by omega) hq


/-- `Interval.intersect` of one pair: a range with the bounds `max`, `min`, or nothing. -/
theorem inter_cases (V : IntView I) (A C : I) :
    (∃ r, Interval.intersect A C = some r ∧ max (V.st A) (V.st C) ≤ min (V.en A) (V.en C) ∧
        V.st r = max (V.st A) (V.st C) ∧ V.en r = min (V.en A) (V.en C)) ∨
      (Interval.intersect A C = none ∧ min (V.en A) (V.en C) < max (V.st A) (V.st C)) := by
  by_cases h : max (V.st A) (V.st C) ≤ min (V.en A) (V.en C)
  · obtain ⟨r, h1, h2, h3⟩ := V.inter_some A C h
    exact Or.inl ⟨r, h1, h, h2, h3⟩
  · exact Or.inr ⟨V.inter_none A C (by omega), by omega⟩

/-- Members of an array of ranges, in the naturals the view gives. -/
def MemArr (V : IntView I) (rs : Array I) (x : Nat) : Prop :=
  ∃ k, k < rs.size ∧ V.st rs[k]! ≤ x ∧ x ≤ V.en rs[k]!

/-- The invariant of the loop for the members: what is common is in `out`, or still ahead of both pointers. -/
def PM (V : IntView I) (xs ys : Array I) (out : Array I) (a b : Nat) : Prop :=
  ∀ x, (MemFrom V xs 0 x ∧ MemFrom V ys 0 x) ↔ (MemArr V out x ∨ (MemFrom V xs a x ∧ MemFrom V ys b x))

theorem stepM (V : IntView I) (xs ys : Array I) (hx : SortG V xs) (hy : SortG V ys) (out : Array I) (a b : Nat)
    (ha : a < xs.size) (hb : b < ys.size) (h : PM V xs ys out a b) :
    PM V xs ys (stepS xs ys (out, a, b)).1 (stepS xs ys (out, a, b)).2.1 (stepS xs ys (out, a, b)).2.2 := by
  have vx := hx.1 a ha
  have vy := hy.1 b hb
  have hlt := V.hi_lt xs[a]! ys[b]!
  intro x
  have h0 := h x
  have F1 := memFrom_split V xs a x
  have F2 := memFrom_split V ys b x
  have G1 := memFrom_gt V xs hx a x ha
  have G2 := memFrom_gt V ys hy b x hb
  simp only [ha, hb, true_and] at F1 F2
  unfold stepS
  simp only
  rcases inter_cases V xs[a]! ys[b]! with ⟨r, hI, hm, hs, he⟩ | ⟨hI, hm⟩ <;> rw [hI] <;>
    by_cases hh : Interval.hi xs[a]! < Interval.hi ys[b]! <;> simp only [hh, ↓reduceIte]
  · -- push, advance a
    have hlt' := hlt.mp hh
    have hg : MemArr V (out.push r) x ↔ MemArr V out x ∨ ((V.st xs[a]! ≤ x ∧ x ≤ V.en xs[a]!) ∧ (V.st ys[b]! ≤ x ∧ x ≤ V.en ys[b]!)) := by
      unfold MemArr; rw [memG_push]; apply or_congr Iff.rfl; rw [hs, he]; omega
    have k1 : (V.st xs[a]! ≤ x ∧ x ≤ V.en xs[a]!) → ¬ MemFrom V ys (b + 1) x := fun hc hq => by have := G2 hq; omega
    rw [hg]; grind
  · -- push, advance b
    have hlt' := mt hlt.mpr hh
    have hg : MemArr V (out.push r) x ↔ MemArr V out x ∨ ((V.st xs[a]! ≤ x ∧ x ≤ V.en xs[a]!) ∧ (V.st ys[b]! ≤ x ∧ x ≤ V.en ys[b]!)) := by
      unfold MemArr; rw [memG_push]; apply or_congr Iff.rfl; rw [hs, he]; omega
    have k1 : (V.st ys[b]! ≤ x ∧ x ≤ V.en ys[b]!) → ¬ MemFrom V xs (a + 1) x := fun hc hq => by have := G1 hq; omega
    rw [hg]; grind
  · -- no push, advance a
    have hlt' := hlt.mp hh
    have k1 : (V.st xs[a]! ≤ x ∧ x ≤ V.en xs[a]!) → ¬ MemFrom V ys (b + 1) x := fun hc hq => by have := G2 hq; omega
    have k2 : ¬ ((V.st xs[a]! ≤ x ∧ x ≤ V.en xs[a]!) ∧ (V.st ys[b]! ≤ x ∧ x ≤ V.en ys[b]!)) := by omega
    grind
  · -- no push, advance b
    have hlt' := mt hlt.mpr hh
    have k1 : (V.st ys[b]! ≤ x ∧ x ≤ V.en ys[b]!) → ¬ MemFrom V xs (a + 1) x := fun hc hq => by have := G1 hq; omega
    have k2 : ¬ ((V.st xs[a]! ≤ x ∧ x ≤ V.en xs[a]!) ∧ (V.st ys[b]! ≤ x ∧ x ≤ V.en ys[b]!)) := by omega
    grind


/-- Valid, sorted, disjoint and not adjacent. -/
def CanG (V : IntView I) (rs : Array I) : Prop :=
  (∀ k, k < rs.size → V.st rs[k]! ≤ V.en rs[k]!) ∧ ∀ k, k + 1 < rs.size → V.en rs[k]! + 1 < V.st rs[k + 1]!

theorem canG_sortG (V : IntView I) (rs : Array I) (h : CanG V rs) : SortG V rs :=
  ⟨h.1, fun k hk => by have := h.2 k hk; omega⟩

theorem canG_push (V : IntView I) (out : Array I) (r : I) (h : CanG V out)
    (hg : 0 < out.size → V.en out[out.size - 1]! + 1 < V.st r) (hr : V.st r ≤ V.en r) :
    CanG V (out.push r) := by
  constructor
  · intro k hk
    simp only [Array.size_push] at hk
    rcases Nat.lt_or_ge k out.size with h1 | h1
    · rw [push_get_lt _ _ _ h1]; exact h.1 k h1
    · have : k = out.size := by omega
      subst this; rw [push_get_eq]; exact hr
  · intro k hk
    simp only [Array.size_push] at hk
    rcases Nat.lt_or_ge (k + 1) out.size with h1 | h1
    · rw [push_get_lt _ _ _ (by omega), push_get_lt _ _ _ h1]; exact h.2 k h1
    · have : k + 1 = out.size := by omega
      rw [push_get_lt _ _ _ (by omega), this, push_get_eq]
      have := hg (by omega)
      have e : out.size - 1 = k := by omega
      rw [e] at this; exact this

/-- The invariant of the loop for the shape: `out` is canonical, and ends before both pointers' ranges. -/
def PC (V : IntView I) (xs ys : Array I) (out : Array I) (a b : Nat) : Prop :=
  CanG V out ∧ (a < xs.size → b < ys.size → 0 < out.size →
    V.en out[out.size - 1]! + 1 < max (V.st xs[a]!) (V.st ys[b]!))

theorem stepC (V : IntView I) (xs ys : Array I) (hx : CanG V xs) (hy : CanG V ys) (out : Array I) (a b : Nat)
    (ha : a < xs.size) (hb : b < ys.size) (h : PC V xs ys out a b) :
    PC V xs ys (stepS xs ys (out, a, b)).1 (stepS xs ys (out, a, b)).2.1 (stepS xs ys (out, a, b)).2.2 := by
  have vx := hx.1 a ha
  have vy := hy.1 b hb
  have hlt := V.hi_lt xs[a]! ys[b]!
  have T := h.2 ha hb
  unfold stepS
  simp only
  rcases inter_cases V xs[a]! ys[b]! with ⟨r, hI, hm, hs, he⟩ | ⟨hI, hm⟩ <;> rw [hI] <;>
    by_cases hh : Interval.hi xs[a]! < Interval.hi ys[b]! <;> simp only [hh, ↓reduceIte]
  · have hlt' := hlt.mp hh
    refine ⟨canG_push V out r h.1 (fun hp => by have := T hp; omega) (by omega), fun ha' hb' _ => ?_⟩
    have := hx.2 a ha'
    simp only [Array.size_push, Nat.add_sub_cancel, push_get_eq]
    omega
  · have hlt' := mt hlt.mpr hh
    refine ⟨canG_push V out r h.1 (fun hp => by have := T hp; omega) (by omega), fun ha' hb' _ => ?_⟩
    have := hy.2 b hb'
    simp only [Array.size_push, Nat.add_sub_cancel, push_get_eq]
    omega
  · refine ⟨h.1, fun ha' hb' hp => ?_⟩
    have := hx.2 a ha'
    have := T hp
    omega
  · refine ⟨h.1, fun ha' hb' hp => ?_⟩
    have := hy.2 b hb'
    have := T hp
    omega


/-- `intersect` of two non-empty sets: the loop's result, for any invariant `P` its rounds keep and the start meets. -/
theorem intersect_loop (self other : IntervalSet I) (h1 : ¬ self.ranges.isEmpty = true)
    (h2 : ¬ other.ranges.isEmpty = true) (P : Array I → Nat → Nat → Prop)
    (hP : ∀ out a b, a < self.ranges.size → b < other.ranges.size → P out a b →
      P (stepS self.ranges other.ranges (out, a, b)).1 (stepS self.ranges other.ranges (out, a, b)).2.1
        (stepS self.ranges other.ranges (out, a, b)).2.2)
    (h0 : P #[] 0 0) :
    ∃ out a b, (self.intersect other).ranges = out ∧ P out a b ∧ (a = self.ranges.size ∨ b = other.ranges.size) := by
  have ha : 0 < self.ranges.size := by simpa [Array.isEmpty, Nat.pos_iff_ne_zero] using h1
  have hb : 0 < other.ranges.size := by simpa [Array.isEmpty, Nat.pos_iff_ne_zero] using h2
  obtain ⟨out, a, b, hl, hp, he⟩ := loop_gen self.ranges other.ranges P hP (self.ranges.size + other.ranges.size) 0
    #[] 0 0 ha hb (by omega) h0
  refine ⟨out, a, b, ?_, hp, he⟩
  simp only [IntervalSet.intersect, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.add_sub_cancel,
    Nat.div_one]
  simp [Id.run, h1, h2]
  erw [hl]
  rfl


theorem memFrom_zero (V : IntView I) (rs : Array I) (x : Nat) : MemFrom V rs 0 x ↔ MemArr V rs x := by
  unfold MemFrom MemArr
  exact ⟨fun ⟨k, _, h⟩ => ⟨k, h⟩, fun ⟨k, h⟩ => ⟨k, Nat.zero_le _, h⟩⟩

/-- The members of `intersect`, for sorted inputs: the common ones. -/
theorem intersect_mem_gen (V : IntView I) (a b : IntervalSet I) (ha : SortG V a.ranges) (hb : SortG V b.ranges)
    (x : Nat) : MemArr V (a.intersect b).ranges x ↔ MemArr V a.ranges x ∧ MemArr V b.ranges x := by
  by_cases e1 : a.ranges.isEmpty = true
  · have h0 : a.ranges.size = 0 := by simpa [Array.isEmpty] using e1
    have : (a.intersect b) = a := by simp [IntervalSet.intersect, Id.run, e1]; rfl
    rw [this]
    constructor
    · intro h; exact absurd h (by unfold MemArr; rintro ⟨k, hk, _⟩; omega)
    · exact fun h => h.1
  by_cases e2 : b.ranges.isEmpty = true
  · have h0 : b.ranges.size = 0 := by simpa [Array.isEmpty] using e2
    have : (a.intersect b).ranges = #[] := by simp [IntervalSet.intersect, Id.run, e1, e2]; rfl
    rw [this]
    constructor
    · intro h; exact absurd h (by unfold MemArr; rintro ⟨k, hk, _⟩; simp at hk)
    · intro h; exact absurd h.2 (by unfold MemArr; rintro ⟨k, hk, _⟩; omega)
  obtain ⟨out, a', b', hr, hp, he⟩ := intersect_loop a b e1 e2 (PM V a.ranges b.ranges)
    (fun o p q hp hq hP => stepM V a.ranges b.ranges ha hb o p q hp hq hP)
    (fun x => by
      simp only [MemArr, Array.size_empty, Nat.not_lt_zero, false_and, exists_false, false_or])
  have key : MemArr V out x ↔ MemFrom V a.ranges 0 x ∧ MemFrom V b.ranges 0 x := by
    rw [hp x]
    rcases he with he | he
    · have : ¬ MemFrom V a.ranges a' x := by rintro ⟨k, h1, h2, _⟩; omega
      simp [this]
    · have : ¬ MemFrom V b.ranges b' x := by rintro ⟨k, h1, h2, _⟩; omega
      simp [this]
  rw [hr, key, memFrom_zero, memFrom_zero]

/-- The shape of `intersect`, for canonical inputs: canonical. -/
theorem intersect_canon_gen (V : IntView I) (a b : IntervalSet I) (ha : CanG V a.ranges) (hb : CanG V b.ranges) :
    CanG V (a.intersect b).ranges := by
  by_cases e1 : a.ranges.isEmpty = true
  · have : (a.intersect b) = a := by simp [IntervalSet.intersect, Id.run, e1]; rfl
    rw [this]; exact ha
  by_cases e2 : b.ranges.isEmpty = true
  · have : (a.intersect b).ranges = #[] := by simp [IntervalSet.intersect, Id.run, e1, e2]; rfl
    rw [this]
    exact ⟨fun k hk => by simp at hk, fun k hk => by simp at hk⟩
  obtain ⟨out, a', b', hr, hp, he⟩ := intersect_loop a b e1 e2 (PC V a.ranges b.ranges)
    (fun o p q hp hq hP => stepC V a.ranges b.ranges ha hb o p q hp hq hP)
    (⟨⟨fun k hk => by simp at hk, fun k hk => by simp at hk⟩, fun _ _ hp => by simp at hp⟩)
  rw [hr]; exact hp.1

end IntersectProof

theorem intersect_U_none (a b : ClassUnicodeRange)
    (h : min a.end.toNat b.end.toNat < max a.start.toNat b.start.toNat) : Interval.intersect a b = none := by
  have e : ∀ c : Char, c.val.toNat = c.toNat := fun _ => rfl
  simp only [Interval.intersect, lo_U, hi_U, lower_U, upper_U, asU32U]
  by_cases c1 : a.start.val ≥ b.start.val <;> by_cases c2 : a.end.val ≤ b.end.val
  all_goals
    have c1' : b.start.toNat ≤ a.start.toNat ↔ a.start.val ≥ b.start.val := UInt32.le_iff_toNat_le.symm
    have c2' : a.end.toNat ≤ b.end.toNat ↔ a.end.val ≤ b.end.val := UInt32.le_iff_toNat_le.symm
    simp only [c1, c2, ↓reduceIte]
    split
    · rename_i hle
      simp only [UInt32.le_iff_toNat_le, e] at hle
      simp only [← c1', ← c2'] at *
      omega
    · rfl

theorem intersect_U_some (a b : ClassUnicodeRange)
    (h : max a.start.toNat b.start.toNat ≤ min a.end.toNat b.end.toNat) :
    ∃ r : ClassUnicodeRange, Interval.intersect a b = some r ∧ r.start.toNat = max a.start.toNat b.start.toNat ∧
      r.end.toNat = min a.end.toNat b.end.toNat := by
  have e : ∀ c : Char, c.val.toNat = c.toNat := fun _ => rfl
  simp only [Interval.intersect, lo_U, hi_U, lower_U, upper_U, asU32U]
  by_cases c1 : a.start.val ≥ b.start.val <;> by_cases c2 : a.end.val ≤ b.end.val
  all_goals
    have c1' : b.start.toNat ≤ a.start.toNat ↔ a.start.val ≥ b.start.val := UInt32.le_iff_toNat_le.symm
    have c2' : a.end.toNat ≤ b.end.toNat ↔ a.end.val ≤ b.end.val := UInt32.le_iff_toNat_le.symm
    simp only [c1, c2, ↓reduceIte]
    split
    · rename_i hle
      simp only [UInt32.le_iff_toNat_le, e] at hle
      simp only [← c1', ← c2'] at *
      rw [create_U_of_le _ _ (by omega)]
      exact ⟨_, rfl, by dsimp only; omega, by dsimp only; omega⟩
    · rename_i hle
      simp only [UInt32.le_iff_toNat_le, e, Nat.not_le] at hle
      simp only [← c1', ← c2'] at *
      omega

/-- Bytes as an `IntView`. -/
def iviewB : IntView ClassBytesRange where
  st r := r.start.toNat
  en r := r.end.toNat
  hi_lt a b := by simp [hi_B, UInt32.lt_iff_toNat_lt]
  inter_none := intersect_B_none
  inter_some := intersect_B_some

/-- Scalar values as an `IntView`. -/
def iviewU : IntView ClassUnicodeRange where
  st r := r.start.toNat
  en r := r.end.toNat
  hi_lt a b := by rw [hi_U, UInt32.lt_iff_toNat_lt]; rfl
  inter_none := intersect_U_none
  inter_some := intersect_U_some

theorem memArr_B (rs : Array ClassBytesRange) (x : UInt8) : MemArr iviewB rs x.toNat ↔ MemB rs x := by
  rw [memB_iff]
  simp only [MemArr, iviewB, UInt8.le_iff_toNat_le]

theorem memArr_U (rs : Array ClassUnicodeRange) (x : Char) : MemArr iviewU rs x.toNat ↔ MemU rs x := by
  rw [memU_iff]
  simp only [MemArr, iviewU, char_le_iff]

theorem sortG_B (rs : Array ClassBytesRange) (h : SortedB rs) : SortG iviewB rs := by
  refine ⟨?_, fun k hk => ?_⟩
  · have := (validB_iff rs).mp h.1
    intro k hk
    have := this k hk
    simpa [iviewB, UInt8.le_iff_toNat_le] using this
  · have := h.2 k hk
    simpa [iviewB, UInt8.lt_iff_toNat_lt] using this

theorem canG_B (rs : Array ClassBytesRange) (h : CanonB rs) : CanG iviewB rs := by
  refine ⟨?_, fun k hk => h.2 k hk⟩
  have := (validB_iff rs).mp h.1
  intro k hk
  have := this k hk
  simpa [iviewB, UInt8.le_iff_toNat_le] using this

theorem canonB_of_canG (rs : Array ClassBytesRange) (h : CanG iviewB rs) : CanonB rs := by
  refine ⟨(validB_iff rs).mpr fun k hk => ?_, fun k hk => h.2 k hk⟩
  have := h.1 k hk
  simpa [iviewB, UInt8.le_iff_toNat_le] using this

theorem sortG_U (rs : Array ClassUnicodeRange) (h : SortedU rs) : SortG iviewU rs := by
  refine ⟨?_, fun k hk => ?_⟩
  · have := (validU_iff rs).mp h.1
    intro k hk
    have := this k hk
    simpa [iviewU, char_le_iff] using this
  · have := h.2 k hk
    simpa [iviewU, char_lt_iff] using this

theorem canG_U (rs : Array ClassUnicodeRange) (h : CanonU rs) : CanG iviewU rs := by
  refine ⟨?_, fun k hk => h.2 k hk⟩
  have := (validU_iff rs).mp h.1
  intro k hk
  have := this k hk
  simpa [iviewU, char_le_iff] using this

theorem canonU_of_canG (rs : Array ClassUnicodeRange) (h : CanG iviewU rs) : CanonU rs := by
  refine ⟨(validU_iff rs).mpr fun k hk => ?_, fun k hk => h.2 k hk⟩
  have := h.1 k hk
  simpa [iviewU, char_le_iff] using this

/-! #### The four printed statements -/

theorem memB_intersect (a b : IntervalSet ClassBytesRange) (ha : SortedB a.ranges) (hb : SortedB b.ranges) (x : UInt8) :
    MemB (a.intersect b).ranges x ↔ MemB a.ranges x ∧ MemB b.ranges x := by
  rw [← memArr_B, ← memArr_B, ← memArr_B]
  exact intersect_mem_gen iviewB a b (sortG_B _ ha) (sortG_B _ hb) _

/-- info: 'Leangrep.RegexSyntax.Hir.memB_intersect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms memB_intersect


theorem canonB_intersect (a b : IntervalSet ClassBytesRange) (ha : CanonB a.ranges) (hb : CanonB b.ranges) :
    CanonB (a.intersect b).ranges :=
  canonB_of_canG _ (intersect_canon_gen iviewB a b (canG_B _ ha) (canG_B _ hb))

/-- info: 'Leangrep.RegexSyntax.Hir.canonB_intersect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms canonB_intersect


theorem memU_intersect (a b : IntervalSet ClassUnicodeRange) (ha : SortedU a.ranges) (hb : SortedU b.ranges) (x : Char) :
    MemU (a.intersect b).ranges x ↔ MemU a.ranges x ∧ MemU b.ranges x := by
  rw [← memArr_U, ← memArr_U, ← memArr_U]
  exact intersect_mem_gen iviewU a b (sortG_U _ ha) (sortG_U _ hb) _

/-- info: 'Leangrep.RegexSyntax.Hir.memU_intersect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms memU_intersect


theorem canonU_intersect (a b : IntervalSet ClassUnicodeRange) (ha : CanonU a.ranges) (hb : CanonU b.ranges) :
    CanonU (a.intersect b).ranges :=
  canonU_of_canG _ (intersect_canon_gen iviewU a b (canG_U _ ha) (canG_U _ hb))

/-- info: 'Leangrep.RegexSyntax.Hir.canonU_intersect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms canonU_intersect

/-! ### `difference` (P13.38)

The loop is a loop in a loop. The inner loop (`bodyIn`, state `(out, b, range, lost)`) takes the ranges of `ys` that meet the
current range of `xs` off it; the outer loop (`bodyO`, state `(out, a, b)`) is a two-pointer sweep. Both are one round as a
function (`stepIn`, `stepO`) and one lemma for any invariant a round keeps (`inner_gen`, `loopO_gen`), run twice: for the
members (`INVm`, `PMo`: sorted inputs) and for the shape (`PCi`, `PCo`: canonical inputs). The proof is generic in the range type
(`IntView`, `DiffExtra`: the values `D` that exist, so that `Char`'s gap `D800..DFFF` is a hypothesis on `x`, not on the loop);
bytes and scalar values are two instances (`dviewB`, `dviewU`), from the single-range lemmas `diffspec_B` (the `difference_B_*`)
and `diffspec_U` (their scalar-value twins). No port change. -/

section DifferenceProof
set_option linter.unusedSectionVars false
variable {I B : Type} [Interval I B] [Bound B] [BEq I] [Inhabited I]

/-- What the proof of `difference` needs of a range type besides an `IntView`: the set `D` of values that exist
(everything for bytes, the scalar values for `Char`), `hi < lo` and the emptiness test as laws on the naturals, and the
outcomes of `Interval.difference` on a pair of valid ranges that meet. -/
structure DiffExtra (V : IntView I) where
  D : Nat → Prop
  D_en : ∀ r, D (V.en r)
  hl_lt : ∀ a b, Interval.hi a < Interval.lo b ↔ V.en a < V.st b
  empty_iff : ∀ a b, Interval.isIntersectionEmpty a b = true ↔ min (V.en a) (V.en b) < max (V.st a) (V.st b)
  diff_spec : ∀ a b, V.st a ≤ V.en a → V.st b ≤ V.en b → max (V.st a) (V.st b) ≤ min (V.en a) (V.en b) →
    (Interval.difference a b = (none, none) ∧ V.st b ≤ V.st a ∧ V.en a ≤ V.en b) ∨
    (∃ r, Interval.difference a b = (some r, none) ∧ V.st a < V.st b ∧ V.en a ≤ V.en b ∧ V.st r = V.st a ∧
      V.st r ≤ V.en r ∧ V.en r < V.st b ∧ ∀ x, D x → x < V.st b → x ≤ V.en r) ∨
    (∃ r, Interval.difference a b = (some r, none) ∧ V.st b ≤ V.st a ∧ V.en b < V.en a ∧ V.en r = V.en a ∧
      V.st r ≤ V.en r ∧ V.en b < V.st r ∧ ∀ x, D x → V.en b < x → V.st r ≤ x) ∨
    (∃ r1 r2, Interval.difference a b = (some r1, some r2) ∧ V.st a < V.st b ∧ V.en b < V.en a ∧
      V.st r1 = V.st a ∧ V.st r1 ≤ V.en r1 ∧ V.en r1 < V.st b ∧ (∀ x, D x → x < V.st b → x ≤ V.en r1) ∧
      V.en r2 = V.en a ∧ V.st r2 ≤ V.en r2 ∧ V.en b < V.st r2 ∧ ∀ x, D x → V.en b < x → V.st r2 ≤ x)

/-- The inner loop's state: `(out, b, range, lost)`. -/
abbrev InSt (I : Type) := Array I × Nat × I × Bool

/-- The inner loop stops without a round: `b` is at the end, or `range` misses `ys[b]`. -/
def EI (ys : Array I) (t : InSt I) : Prop :=
  ys.size ≤ t.2.1 ∨ Interval.isIntersectionEmpty t.2.2.1 ys[t.2.1]! = true

instance (ys : Array I) (t : InSt I) : Decidable (EI ys t) := by unfold EI; infer_instance

/-- One round of the inner loop (when `EI` is false): the new state, and whether the loop breaks after it. -/
def stepIn (ys : Array I) (t : InSt I) : InSt I × Bool :=
  match Interval.difference t.2.2.1 ys[t.2.1]! with
  | (none, none) => ((t.1, t.2.1, t.2.2.1, true), true)
  | (some r1, none) =>
    ((t.1, if Interval.hi t.2.2.1 < Interval.hi ys[t.2.1]! then t.2.1 else t.2.1 + 1, r1, t.2.2.2),
      decide (Interval.hi t.2.2.1 < Interval.hi ys[t.2.1]!))
  | (none, some r1) =>
    ((t.1, if Interval.hi t.2.2.1 < Interval.hi ys[t.2.1]! then t.2.1 else t.2.1 + 1, r1, t.2.2.2),
      decide (Interval.hi t.2.2.1 < Interval.hi ys[t.2.1]!))
  | (some r1, some r2) =>
    ((t.1.push r1, if Interval.hi t.2.2.1 < Interval.hi ys[t.2.1]! then t.2.1 else t.2.1 + 1, r2, t.2.2.2),
      decide (Interval.hi t.2.2.1 < Interval.hi ys[t.2.1]!))

/-- The inner loop body, copied from the port. -/
def bodyIn (ys : Array I) (t : InSt I) : Id (ForInStep (InSt I)) :=
  if ys.size ≤ t.snd.fst ∨ Interval.isIntersectionEmpty t.snd.snd.fst ys[t.snd.fst]! = true then
    pure (ForInStep.done (t.fst, t.snd.fst, t.snd.snd.fst, t.snd.snd.snd))
  else
    match Interval.difference t.snd.snd.fst ys[t.snd.fst]! with
    | (none, none) => pure (ForInStep.done (t.fst, t.snd.fst, t.snd.snd.fst, true))
    | (some r1, none) =>
      if Interval.hi t.snd.snd.fst < Interval.hi ys[t.snd.fst]! then
        pure (ForInStep.done (t.fst, t.snd.fst, r1, t.snd.snd.snd))
      else pure (ForInStep.yield (t.fst, t.snd.fst + 1, r1, t.snd.snd.snd))
    | (none, some r1) =>
      if Interval.hi t.snd.snd.fst < Interval.hi ys[t.snd.fst]! then
        pure (ForInStep.done (t.fst, t.snd.fst, r1, t.snd.snd.snd))
      else pure (ForInStep.yield (t.fst, t.snd.fst + 1, r1, t.snd.snd.snd))
    | (some r1, some r2) =>
      if Interval.hi t.snd.snd.fst < Interval.hi ys[t.snd.fst]! then
        pure (ForInStep.done (t.fst.push r1, t.snd.fst, r2, t.snd.snd.snd))
      else pure (ForInStep.yield (t.fst.push r1, t.snd.fst + 1, r2, t.snd.snd.snd))

theorem bodyIn_eq (ys : Array I) (t : InSt I) :
    bodyIn ys t = if EI ys t then pure (ForInStep.done t) else
      if (stepIn ys t).2 = true then pure (ForInStep.done (stepIn ys t).1)
      else pure (ForInStep.yield (stepIn ys t).1) := by
  obtain ⟨out, b, R, l⟩ := t
  unfold bodyIn stepIn EI
  by_cases hE : ys.size ≤ b ∨ Interval.isIntersectionEmpty R ys[b]! = true
  · simp only [hE, ↓reduceIte]
  · simp only [hE, ↓reduceIte]
    rcases hd : Interval.difference R ys[b]! with ⟨_ | r1, _ | r2⟩ <;>
      by_cases hh : Interval.hi R < Interval.hi ys[b]! <;> simp [hh]

theorem stepIn_b (ys : Array I) (t : InSt I) :
    t.2.1 ≤ (stepIn ys t).1.2.1 ∧ ((stepIn ys t).2 = false → (stepIn ys t).1.2.1 = t.2.1 + 1 ∧
      (stepIn ys t).1.2.2.2 = t.2.2.2) := by
  unfold stepIn
  rcases hd : Interval.difference t.2.2.1 ys[t.2.1]! with ⟨_ | r1, _ | r2⟩ <;>
    by_cases hh : Interval.hi t.2.2.1 < Interval.hi ys[t.2.1]! <;> simp [hh]

/-- The inner loop, for any invariant `P` that a round keeps. It ends by `EI` (and not lost), or by a breaking round from a
state with the invariant. -/
theorem inner_gen (ys : Array I) (P : InSt I → Prop)
    (hP : ∀ t, t.2.2.2 = false → P t → ¬ EI ys t → P (stepIn ys t).1) :
    ∀ (n s : Nat) (t : InSt I), t.2.2.2 = false → ys.size - t.2.1 ≤ n → P t →
      ∃ t', (forIn (m := Id) (List.range' s n) t fun _ st => bodyIn ys st) = t' ∧ P t' ∧
        ((EI ys t' ∧ t'.2.2.2 = false) ∨
          ∃ t0, t0.2.2.2 = false ∧ P t0 ∧ ¬ EI ys t0 ∧ (stepIn ys t0).2 = true ∧ (stepIn ys t0).1 = t') := by
  intro n
  induction n with
  | zero =>
    intro s t hl hn hp
    refine ⟨t, rfl, hp, Or.inl ⟨Or.inl (by omega), hl⟩⟩
  | succ n ih =>
    intro s t hl hn hp
    rw [List.range'_succ, List.forIn_cons]
    have e := bodyIn_eq ys t
    simp only [e]
    by_cases hE : EI ys t
    · simp only [hE, ↓reduceIte]
      exact ⟨t, rfl, hp, Or.inl ⟨hE, hl⟩⟩
    · simp only [hE, ↓reduceIte]
      have hq := hP t hl hp hE
      have hb := stepIn_b ys t
      by_cases hk : (stepIn ys t).2 = true
      · simp only [hk]
        exact ⟨_, rfl, hq, Or.inr ⟨t, hl, hp, hE, hk, rfl⟩⟩
      · have hk' : (stepIn ys t).2 = false := by simpa using hk
        obtain ⟨h1, h2⟩ := hb.2 hk'
        simp only [hk', Bool.false_eq_true, ↓reduceIte]
        exact ih (s + 1) _ (by rw [h2]; exact hl) (by omega) hq


theorem stepIn_nn (ys : Array I) (out : Array I) (b : Nat) (R : I) (l : Bool)
    (hd : Interval.difference R ys[b]! = (none, none)) :
    stepIn ys (out, b, R, l) = ((out, b, R, true), true) := by
  simp [stepIn, hd]

theorem stepIn_sn (ys : Array I) (out : Array I) (b : Nat) (R : I) (l : Bool) (r : I)
    (hd : Interval.difference R ys[b]! = (some r, none)) :
    stepIn ys (out, b, R, l) = ((out, if Interval.hi R < Interval.hi ys[b]! then b else b + 1, r, l),
      decide (Interval.hi R < Interval.hi ys[b]!)) := by
  simp [stepIn, hd]

theorem stepIn_ss (ys : Array I) (out : Array I) (b : Nat) (R : I) (l : Bool) (r1 r2 : I)
    (hd : Interval.difference R ys[b]! = (some r1, some r2)) :
    stepIn ys (out, b, R, l) = ((out.push r1, if Interval.hi R < Interval.hi ys[b]! then b else b + 1, r2, l),
      decide (Interval.hi R < Interval.hi ys[b]!)) := by
  simp [stepIn, hd]

theorem memArr_push (V : IntView I) (out : Array I) (J : I) (x : Nat) :
    MemArr V (out.push J) x ↔ MemArr V out x ∨ (V.st J ≤ x ∧ x ≤ V.en J) := memG_push V out J x

/-- The inner loop's invariant for the members: what is left of `xs[a]` (the part in `out` and in `range`) is
`xs[a]` without the ranges of `ys` from `b` on, and `range` lies inside `xs[a]`, at or before each of those. -/
def INVm (V : IntView I) (X : DiffExtra V) (xs ys : Array I) (a : Nat) (out0 out : Array I) (b : Nat) (R : I) : Prop :=
  (V.st xs[a]! ≤ V.st R ∧ V.st R ≤ V.en R ∧ V.en R ≤ V.en xs[a]!) ∧
  (∀ k, b ≤ k → k < ys.size → V.st R ≤ V.en ys[k]!) ∧
  ∀ x, X.D x → ((MemArr V out0 x ∨ (V.st xs[a]! ≤ x ∧ x ≤ V.en xs[a]! ∧ ¬ MemArr V ys x)) ↔
    (MemArr V out x ∨ (V.st R ≤ x ∧ x ≤ V.en R ∧ ¬ MemFrom V ys b x)))

/-- The same when the loop stopped because `range` was swallowed by `ys[b]`: only `out` is left. -/
def FINm (V : IntView I) (X : DiffExtra V) (xs ys : Array I) (a : Nat) (out0 out : Array I) : Prop :=
  ∀ x, X.D x → ((MemArr V out0 x ∨ (V.st xs[a]! ≤ x ∧ x ≤ V.en xs[a]! ∧ ¬ MemArr V ys x)) ↔ MemArr V out x)

/-- The pointer `b`: it only moves forward, stays in `ys`, and the ranges of `ys` before it end within `xs[a]`. -/
def PTRm (V : IntView I) (xs ys : Array I) (a b0 b : Nat) : Prop :=
  b0 ≤ b ∧ b ≤ ys.size ∧ ∀ k, k < b → V.en ys[k]! ≤ V.en xs[a]!

def PMi (V : IntView I) (X : DiffExtra V) (xs ys : Array I) (a : Nat) (out0 : Array I) (b0 : Nat) (t : InSt I) : Prop :=
  (t.2.2.2 = false → INVm V X xs ys a out0 t.1 t.2.1 t.2.2.1) ∧ (t.2.2.2 = true → FINm V X xs ys a out0 t.1) ∧
    PTRm V xs ys a b0 t.2.1

theorem stepMi (V : IntView I) (X : DiffExtra V) (xs ys : Array I) (hy : SortG V ys) (a : Nat) (out0 : Array I)
    (b0 : Nat) (t : InSt I) (hl : t.2.2.2 = false) (hp : PMi V X xs ys a out0 b0 t) (hE : ¬ EI ys t) :
    PMi V X xs ys a out0 b0 (stepIn ys t).1 := by
  obtain ⟨out, b, R, l⟩ := t
  dsimp only at hl hp hE
  subst hl
  obtain ⟨hI, -, hT⟩ := hp
  dsimp only at hI hT
  obtain ⟨⟨c1, c2, c3⟩, c4, c5⟩ := hI rfl
  obtain ⟨t1, t2, t3⟩ := hT
  simp only [EI, not_or, Nat.not_le, Bool.not_eq_true] at hE
  obtain ⟨hb, hem⟩ := hE
  have hem' : ¬ (min (V.en R) (V.en ys[b]!) < max (V.st R) (V.st ys[b]!)) := by
    rw [← X.empty_iff]; simpa using hem
  have vy := hy.1 b hb
  have F2 := memFrom_split V ys b
  have G2 := memFrom_gt V ys hy b
  rcases X.diff_spec R ys[b]! c2 vy (by omega) with
    ⟨hd, d1, d2⟩ | ⟨r, hd, d1, d2, d3, d4, d5, d6⟩ | ⟨r, hd, d1, d2, d3, d4, d5, d6⟩ |
    ⟨r1, r2, hd, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩
  · rw [stepIn_nn ys out b R false hd]
    refine ⟨fun h => by simp at h, fun _ x hx => ?_, ⟨t1, t2, t3⟩⟩
    have h0 := c5 x hx
    have hmem : V.st ys[b]! ≤ x → x ≤ V.en ys[b]! → MemFrom V ys b x := fun h1 h2 => ⟨b, Nat.le_refl _, hb, h1, h2⟩
    grind
  · -- lower piece
    have hh' := V.hi_lt R ys[b]!
    rw [stepIn_sn ys out b R false r hd]
    by_cases hh : V.en R < V.en ys[b]!
    · simp only [hh'.mpr hh, ↓reduceIte]
      simp only [PMi, INVm, PTRm]
      refine ⟨fun _ => ⟨⟨by omega, by omega, by omega⟩, fun k hk hk' => by have := c4 k hk hk'; omega, fun x hx => ?_⟩,
        fun h => by simp at h, ⟨t1, t2, t3⟩⟩
      have hmem : V.st ys[b]! ≤ x → x ≤ V.en ys[b]! → MemFrom V ys b x := fun h1 h2 => ⟨b, Nat.le_refl _, hb, h1, h2⟩
      have h0 := c5 x hx
      have := d6 x hx
      grind
    · have hnh : ¬ Interval.hi R < Interval.hi ys[b]! := fun h => hh (hh'.mp h)
      simp only [hnh, ↓reduceIte]
      have hptr : ∀ k, k < b + 1 → V.en ys[k]! ≤ V.en xs[a]! := fun k hk => by
        rcases Nat.lt_or_ge k b with h | h
        · exact t3 k h
        · have : k = b := by omega
          subst this; omega
      simp only [PMi, INVm, PTRm]
      refine ⟨fun _ => ⟨⟨by omega, by omega, by omega⟩, fun k hk hk' => by have := c4 k (by omega) hk'; omega, fun x hx => ?_⟩,
        fun h => by simp at h, ⟨by omega, by omega, hptr⟩⟩
      have hmem : V.st ys[b]! ≤ x → x ≤ V.en ys[b]! → MemFrom V ys b x := fun h1 h2 => ⟨b, Nat.le_refl _, hb, h1, h2⟩
      have h0 := c5 x hx
      have := d6 x hx
      have F := F2 x
      have G := G2 x
      simp only [hb, true_and] at F
      grind
  · -- upper piece
    have hh' := V.hi_lt R ys[b]!
    rw [stepIn_sn ys out b R false r hd]
    have hnh : ¬ Interval.hi R < Interval.hi ys[b]! := fun h => by have := hh'.mp h; omega
    simp only [hnh, ↓reduceIte]
    have hptr : ∀ k, k < b + 1 → V.en ys[k]! ≤ V.en xs[a]! := fun k hk => by
      rcases Nat.lt_or_ge k b with h | h
      · exact t3 k h
      · have : k = b := by omega
        subst this; omega
    simp only [PMi, INVm, PTRm]
    refine ⟨fun _ => ⟨⟨by omega, by omega, by omega⟩, fun k hk hk' => ?_, fun x hx => ?_⟩,
      fun h => by simp at h, ⟨by omega, by omega, hptr⟩⟩
    · have := c4 k (by omega) hk'
      have vk := hy.1 k hk'
      have hs : V.en ys[b]! < V.en ys[k]! := by
        have := sortG_lt V ys hy b k (by omega) hk'
        omega
      exact d6 _ (X.D_en _) hs
    · have hmem : V.st ys[b]! ≤ x → x ≤ V.en ys[b]! → MemFrom V ys b x := fun h1 h2 => ⟨b, Nat.le_refl _, hb, h1, h2⟩
      have h0 := c5 x hx
      have := d6 x hx
      have F := F2 x
      have G := G2 x
      simp only [hb, true_and] at F
      grind
  · -- both pieces
    have hh' := V.hi_lt R ys[b]!
    rw [stepIn_ss ys out b R false r1 r2 hd]
    have hnh : ¬ Interval.hi R < Interval.hi ys[b]! := fun h => by have := hh'.mp h; omega
    simp only [hnh, ↓reduceIte]
    have hptr : ∀ k, k < b + 1 → V.en ys[k]! ≤ V.en xs[a]! := fun k hk => by
      rcases Nat.lt_or_ge k b with h | h
      · exact t3 k h
      · have : k = b := by omega
        subst this; omega
    simp only [PMi, INVm, PTRm]
    refine ⟨fun _ => ⟨⟨by omega, by omega, by omega⟩, fun k hk hk' => ?_, fun x hx => ?_⟩,
      fun h => by simp at h, ⟨by omega, by omega, hptr⟩⟩
    · have vk := hy.1 k hk'
      have hs : V.en ys[b]! < V.en ys[k]! := by
        have := sortG_lt V ys hy b k (by omega) hk'
        omega
      exact d10 _ (X.D_en _) hs
    · have hmem : V.st ys[b]! ≤ x → x ≤ V.en ys[b]! → MemFrom V ys b x := fun h1 h2 => ⟨b, Nat.le_refl _, hb, h1, h2⟩
      have h0 := c5 x hx
      have := d6 x hx
      have := d10 x hx
      have F := F2 x
      have G := G2 x
      simp only [hb, true_and] at F
      rw [memArr_push]
      grind

/-- The inner loop's invariant for the shape: `out` is canonical and ends before `range`, `range` is valid and inside `xs[a]`,
and `out` ends before `xs[a+1]`. -/
def PCi (V : IntView I) (xs : Array I) (a : Nat) (t : InSt I) : Prop :=
  CanG V t.1 ∧ (0 < t.1.size → V.en t.1[t.1.size - 1]! + 1 < V.st t.2.2.1) ∧
    (V.st t.2.2.1 ≤ V.en t.2.2.1 ∧ V.en t.2.2.1 ≤ V.en xs[a]!) ∧
    (a + 1 < xs.size → 0 < t.1.size → V.en t.1[t.1.size - 1]! + 1 < V.st xs[a + 1]!)

theorem stepCi (V : IntView I) (X : DiffExtra V) (xs ys : Array I) (hx : CanG V xs) (hy : SortG V ys) (a : Nat)
    (_ha : a < xs.size) (t : InSt I) (hp : PCi V xs a t) (hE : ¬ EI ys t) :
    PCi V xs a (stepIn ys t).1 := by
  obtain ⟨out, b, R, l⟩ := t
  simp only [PCi] at hp
  obtain ⟨c1, c2, ⟨c3, c4⟩, c5⟩ := hp
  simp only [EI, not_or, Nat.not_le, Bool.not_eq_true] at hE
  obtain ⟨hb, hem⟩ := hE
  have hem' : ¬ (min (V.en R) (V.en ys[b]!) < max (V.st R) (V.st ys[b]!)) := by
    rw [← X.empty_iff]; simpa using hem
  have vy := hy.1 b hb
  have nx : a + 1 < xs.size → V.en xs[a]! + 1 < V.st xs[a + 1]! := fun h => hx.2 a h
  rcases X.diff_spec R ys[b]! c3 vy (by omega) with
    ⟨hd, d1, d2⟩ | ⟨r, hd, d1, d2, d3, d4, d5, d6⟩ | ⟨r, hd, d1, d2, d3, d4, d5, d6⟩ |
    ⟨r1, r2, hd, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩
  · rw [stepIn_nn ys out b R l hd]
    exact ⟨c1, c2, ⟨c3, c4⟩, c5⟩
  · rw [stepIn_sn ys out b R l r hd]
    simp only [PCi]
    exact ⟨c1, fun h => by have := c2 h; omega, ⟨by omega, by omega⟩, c5⟩
  · rw [stepIn_sn ys out b R l r hd]
    simp only [PCi]
    exact ⟨c1, fun h => by have := c2 h; omega, ⟨by omega, by omega⟩, c5⟩
  · rw [stepIn_ss ys out b R l r1 r2 hd]
    simp only [PCi]
    have hg : CanG V (out.push r1) := canG_push V out r1 c1 (fun h => by have := c2 h; omega) d4
    have hz : (out.push r1).size - 1 = out.size := by simp
    have hlast : (out.push r1)[(out.push r1).size - 1]! = r1 := by rw [hz]; exact push_get_eq out r1
    refine ⟨hg, fun _ => ?_, ⟨by omega, by omega⟩, fun h _ => ?_⟩
    all_goals rw [hlast]
    all_goals first | omega | (have := nx h; omega)

/-- The inner loop as the outer loop runs it. -/
def runIn (xs ys : Array I) (out : Array I) (a b : Nat) : InSt I :=
  Id.run (forIn (List.range' b (ys.size - b)) (out, b, xs[a]!, false) fun _ t => bodyIn ys t)

/-- A round that breaks without losing the range leaves `b` where it is and the range before `ys[b]`. -/
theorem stepIn_brk (V : IntView I) (X : DiffExtra V) (ys : Array I) (t : InSt I)
    (hR : V.st t.2.2.1 ≤ V.en t.2.2.1) (hb : t.2.1 < ys.size)
    (hvy : V.st ys[t.2.1]! ≤ V.en ys[t.2.1]!) (hE : ¬ EI ys t)
    (hk : (stepIn ys t).2 = true) (hl : (stepIn ys t).1.2.2.2 = false) :
    (stepIn ys t).1.2.1 = t.2.1 ∧ V.en (stepIn ys t).1.2.2.1 < V.st ys[t.2.1]! := by
  obtain ⟨out, b, R, l⟩ := t
  dsimp only at hR hb hvy
  simp only [EI, not_or, Nat.not_le, Bool.not_eq_true] at hE
  obtain ⟨-, hem⟩ := hE
  have hem' : ¬ (min (V.en R) (V.en ys[b]!) < max (V.st R) (V.st ys[b]!)) := by
    rw [← X.empty_iff]; simpa using hem
  have hh' := V.hi_lt R ys[b]!
  rcases X.diff_spec R ys[b]! hR hvy (by omega) with
    ⟨hd, d1, d2⟩ | ⟨r, hd, d1, d2, d3, d4, d5, d6⟩ | ⟨r, hd, d1, d2, d3, d4, d5, d6⟩ |
    ⟨r1, r2, hd, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩
  · rw [stepIn_nn ys out b R l hd] at hl
    simp at hl
  · rw [stepIn_sn ys out b R l r hd] at hk ⊢
    by_cases hh : V.en R < V.en ys[b]!
    · simp only [hh'.mpr hh]
      exact ⟨rfl, by omega⟩
    · have hnh : ¬ Interval.hi R < Interval.hi ys[b]! := fun h => hh (hh'.mp h)
      simp [hnh] at hk
  · rw [stepIn_sn ys out b R l r hd] at hk
    have hnh : ¬ Interval.hi R < Interval.hi ys[b]! := fun h => by have := hh'.mp h; omega
    simp [hnh] at hk
  · rw [stepIn_ss ys out b R l r1 r2 hd] at hk
    have hnh : ¬ Interval.hi R < Interval.hi ys[b]! := fun h => by have := hh'.mp h; omega
    simp [hnh] at hk

theorem memArr_iff_memFrom (V : IntView I) (ys : Array I) (b x : Nat) (h : ∀ k, k < b → V.en ys[k]! < x) :
    MemArr V ys x ↔ MemFrom V ys b x := by
  constructor
  · rintro ⟨k, hk, h1, h2⟩
    refine ⟨k, ?_, hk, h1, h2⟩
    rcases Nat.lt_or_ge k b with hc | hc
    · have := h k hc
      omega
    · exact hc
  · rintro ⟨k, -, hk, h1, h2⟩
    exact ⟨k, hk, h1, h2⟩

theorem not_memFrom (V : IntView I) (ys : Array I) (hy : SortG V ys) (b x : Nat)
    (h : b < ys.size → x < V.st ys[b]!) : ¬ MemFrom V ys b x := by
  rintro ⟨k, hk1, hk2, hk3, hk4⟩
  have := h (by omega)
  rcases Nat.eq_or_lt_of_le hk1 with rfl | hlt
  · omega
  · have := sortG_lt V ys hy b k hlt hk2
    have := hy.1 b (by omega)
    omega

theorem runIn_M (V : IntView I) (X : DiffExtra V) (xs ys : Array I) (hy : SortG V ys) (a : Nat) (out : Array I)
    (b : Nat) (hA : V.st xs[a]! ≤ V.en xs[a]!) (hb : b < ys.size)
    (hQ : ∀ k, k < b → V.en ys[k]! < V.st xs[a]!)
    (h1 : ¬ V.en ys[b]! < V.st xs[a]!) :
    ∃ t', runIn xs ys out a b = t' ∧ PTRm V xs ys a b t'.2.1 ∧
      (t'.2.2.2 = true → FINm V X xs ys a out t'.1) ∧
      (t'.2.2.2 = false → (V.st xs[a]! ≤ V.st t'.2.2.1 ∧ V.st t'.2.2.1 ≤ V.en t'.2.2.1 ∧ V.en t'.2.2.1 ≤ V.en xs[a]!) ∧
        ∀ x, X.D x → ((MemArr V out x ∨ (V.st xs[a]! ≤ x ∧ x ≤ V.en xs[a]! ∧ ¬ MemArr V ys x)) ↔
          (MemArr V t'.1 x ∨ (V.st t'.2.2.1 ≤ x ∧ x ≤ V.en t'.2.2.1)))) := by
  have mono : ∀ k j, k ≤ j → j < ys.size → V.en ys[k]! ≤ V.en ys[j]! := fun k j hkj hj => by
    rcases Nat.eq_or_lt_of_le hkj with rfl | h
    · exact Nat.le_refl _
    · have := sortG_lt V ys hy k j h hj
      have := hy.1 j hj
      omega
  have h0 : PMi V X xs ys a out b (out, b, xs[a]!, false) := by
    simp only [PMi, INVm, PTRm]
    refine ⟨fun _ => ⟨⟨Nat.le_refl _, hA, Nat.le_refl _⟩, fun k hk hk' => ?_, fun x hx => ?_⟩, fun h => by simp at h,
      ⟨Nat.le_refl _, by omega, fun k hk => ?_⟩⟩
    · have := mono b k hk hk'
      omega
    · constructor
      · rintro (h | ⟨h1, h2, h3⟩)
        · exact Or.inl h
        · exact Or.inr ⟨h1, h2, fun h4 => h3 ((memArr_iff_memFrom V ys b x
            (fun k hk => by have := hQ k hk; omega)).mpr h4)⟩
      · rintro (h | ⟨h1, h2, h3⟩)
        · exact Or.inl h
        · exact Or.inr ⟨h1, h2, fun h4 => h3 ((memArr_iff_memFrom V ys b x
            (fun k hk => by have := hQ k hk; omega)).mp h4)⟩
    · have := hQ k hk
      omega
  obtain ⟨t', hl, hP, hex⟩ := inner_gen ys (PMi V X xs ys a out b) (fun t hl hp hE => stepMi V X xs ys hy a out b t hl hp hE)
    (ys.size - b) b (out, b, xs[a]!, false) rfl (Nat.le_refl _) h0
  refine ⟨t', hl, hP.2.2, hP.2.1, fun hlost => ?_⟩
  obtain ⟨⟨s1, s2, s3⟩, i3, i4⟩ := hP.1 hlost
  have hcl : ∀ x, x ≤ V.en t'.2.2.1 → ¬ MemFrom V ys t'.2.1 x := by
    intro x hx
    rcases hex with ⟨hEI, -⟩ | ⟨t0, hl0, hP0, hE0, hk, he⟩
    · apply not_memFrom V ys hy
      intro hlt
      rcases hEI with h | h
      · omega
      · have h3 := i3 _ (Nat.le_refl _) hlt
        have := (X.empty_iff _ _).mp h
        have := hy.1 _ hlt
        omega
    · obtain ⟨⟨u1, u2, u3⟩, -, -⟩ := hP0.1 hl0
      have hE0' := hE0
      simp only [EI, not_or, Nat.not_le] at hE0'
      have hb0 := hE0'.1
      obtain ⟨e1, e2⟩ := stepIn_brk V X ys t0 u2 hb0 (hy.1 _ hb0) hE0 hk (by rw [he]; exact hlost)
      rw [he] at e1 e2
      apply not_memFrom V ys hy
      intro hlt
      rw [e1]
      omega
  refine ⟨⟨s1, s2, s3⟩, fun x hx => (i4 x hx).trans (or_congr Iff.rfl ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩,
    fun ⟨h1, h2⟩ => ⟨h1, h2, hcl x h2⟩⟩)⟩

theorem runIn_C (V : IntView I) (X : DiffExtra V) (xs ys : Array I) (hx : CanG V xs) (hy : SortG V ys) (a : Nat)
    (ha : a < xs.size) (out : Array I) (b : Nat) (h0 : PCi V xs a (out, b, xs[a]!, false)) :
    ∃ t', runIn xs ys out a b = t' ∧ PCi V xs a t' := by
  obtain ⟨t', hl, hP, -⟩ := inner_gen ys (PCi V xs a)
    (fun t _ hp hE => stepCi V X xs ys hx hy a ha t hp hE) (ys.size - b) b (out, b, xs[a]!, false) rfl (Nat.le_refl _) h0
  exact ⟨t', hl, hP⟩

theorem runIn_ge (xs ys : Array I) (out : Array I) (a b : Nat) : b ≤ (runIn xs ys out a b).2.1 := by
  obtain ⟨t', hl, hP, -⟩ := inner_gen ys (fun t : InSt I => b ≤ t.2.1)
    (fun t _ hp _ => Nat.le_trans hp (stepIn_b ys t).1) (ys.size - b) b (out, b, xs[a]!, false) rfl (Nat.le_refl _)
    (Nat.le_refl _)
  show b ≤ (Id.run (forIn (List.range' b (ys.size - b)) (out, b, xs[a]!, false) fun _ t => bodyIn ys t)).2.1
  rw [show Id.run (forIn (List.range' b (ys.size - b)) (out, b, xs[a]!, false) fun _ t => bodyIn ys t) = t' from hl]
  exact hP

/-- The outer loop's state: `(out, a, b)`. -/
abbrev OutSt (I : Type) := Array I × Nat × Nat

/-- One round of the outer loop (when neither pointer is at the end), as a function. -/
def stepO (xs ys : Array I) (s : OutSt I) : OutSt I :=
  if Interval.hi ys[s.2.2]! < Interval.lo xs[s.2.1]! then (s.1, s.2.1, s.2.2 + 1)
  else if Interval.hi xs[s.2.1]! < Interval.lo ys[s.2.2]! then (s.1.push xs[s.2.1]!, s.2.1 + 1, s.2.2)
  else
    if (runIn xs ys s.1 s.2.1 s.2.2).2.2.2 = false then
      ((runIn xs ys s.1 s.2.1 s.2.2).1.push (runIn xs ys s.1 s.2.1 s.2.2).2.2.1, s.2.1 + 1, (runIn xs ys s.1 s.2.1 s.2.2).2.1)
    else ((runIn xs ys s.1 s.2.1 s.2.2).1, s.2.1 + 1, (runIn xs ys s.1 s.2.1 s.2.2).2.1)

/-- The outer loop body, copied from the port. -/
def bodyO (xs ys : Array I) (s : OutSt I) : Id (ForInStep (OutSt I)) :=
  if xs.size ≤ s.snd.fst ∨ ys.size ≤ s.snd.snd then pure (ForInStep.done (s.fst, s.snd.fst, s.snd.snd))
  else
    if Interval.hi ys[s.snd.snd]! < Interval.lo xs[s.snd.fst]! then
      pure (ForInStep.yield (s.fst, s.snd.fst, s.snd.snd + 1))
    else
      if Interval.hi xs[s.snd.fst]! < Interval.lo ys[s.snd.snd]! then
        pure (ForInStep.yield (s.fst.push xs[s.snd.fst]!, s.snd.fst + 1, s.snd.snd))
      else do
        let s_1 ← forIn (List.range' s.snd.snd (ys.size - s.snd.snd)) (s.fst, s.snd.snd, xs[s.snd.fst]!, false)
          fun _ t => bodyIn ys t
        if s_1.snd.snd.snd = false then
          pure (ForInStep.yield (s_1.fst.push s_1.snd.snd.fst, s.snd.fst + 1, s_1.snd.fst))
        else pure (ForInStep.yield (s_1.fst, s.snd.fst + 1, s_1.snd.fst))

theorem bodyO_eq (xs ys : Array I) (s : OutSt I) :
    bodyO xs ys s = if xs.size ≤ s.2.1 ∨ ys.size ≤ s.2.2 then pure (ForInStep.done s)
      else pure (ForInStep.yield (stepO xs ys s)) := by
  obtain ⟨out, a, b⟩ := s
  unfold bodyO stepO
  by_cases hE : xs.size ≤ a ∨ ys.size ≤ b
  · simp only [hE, ↓reduceIte]
  · simp only [hE, ↓reduceIte]
    by_cases h1 : Interval.hi ys[b]! < Interval.lo xs[a]!
    · simp [h1]
    · by_cases h2 : Interval.hi xs[a]! < Interval.lo ys[b]!
      · simp [h1, h2]
      · simp only [h1, h2, ↓reduceIte]
        unfold runIn
        have hb : ∀ (x : Id (InSt I)) (f : InSt I → Id (ForInStep (OutSt I))), (x >>= f) = f x := fun _ _ => rfl
        simp only [Id.run]
        rw [hb]
        split <;> simp_all

theorem stepO_ptr (xs ys : Array I) (out : Array I) (a b : Nat) :
    ((stepO xs ys (out, a, b)).2.1 = a ∧ (stepO xs ys (out, a, b)).2.2 = b + 1) ∨
      ((stepO xs ys (out, a, b)).2.1 = a + 1 ∧ (stepO xs ys (out, a, b)).2.2 = b) ∨
      ((stepO xs ys (out, a, b)).2.1 = a + 1 ∧ b ≤ (stepO xs ys (out, a, b)).2.2) := by
  unfold stepO
  split
  · exact Or.inl ⟨rfl, rfl⟩
  · split
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · have := runIn_ge xs ys out a b
      split <;> exact Or.inr (Or.inr ⟨rfl, this⟩)

/-- The two-pointer loop, for any invariant `P` that a round keeps: it ends with a pointer at the end of its array. -/
theorem loopO_gen (xs ys : Array I) (P : Array I → Nat → Nat → Prop)
    (hP : ∀ out a b, a < xs.size → b < ys.size → P out a b →
      P (stepO xs ys (out, a, b)).1 (stepO xs ys (out, a, b)).2.1 (stepO xs ys (out, a, b)).2.2) :
    ∀ (n s : Nat) (out : Array I) (a b : Nat), (xs.size - a) + (ys.size - b) ≤ n → P out a b →
      ∃ out' a' b', (forIn (m := Id) (List.range' s n) (out, a, b) fun _ st => bodyO xs ys st) = (out', a', b') ∧
        P out' a' b' ∧ (xs.size ≤ a' ∨ ys.size ≤ b') := by
  intro n
  induction n with
  | zero =>
    intro s out a b hn hp
    exact ⟨out, a, b, rfl, hp, by omega⟩
  | succ n ih =>
    intro s out a b hn hp
    rw [List.range'_succ, List.forIn_cons]
    have e := bodyO_eq xs ys (out, a, b)
    simp only [e]
    by_cases hd : xs.size ≤ a ∨ ys.size ≤ b
    · simp only [hd, ↓reduceIte]
      exact ⟨out, a, b, rfl, hp, hd⟩
    · simp only [hd, ↓reduceIte]
      have ha : a < xs.size := by omega
      have hb : b < ys.size := by omega
      have hq := hP out a b ha hb hp
      have hS' := stepO_ptr xs ys out a b
      generalize hS : stepO xs ys (out, a, b) = S at hq hS'
      obtain ⟨o', a', b'⟩ := S
      simp only at hq hS'
      exact ih (s + 1) o' a' b' (by omega) hq

/-- The invariant of the outer loop for the members: `out` and what is left of `xs` from `a` on, without `ys`, are the
members of `xs` without `ys`; the ranges of `ys` before `b` end before `xs[a]`. -/
def PMo (V : IntView I) (X : DiffExtra V) (xs ys : Array I) (out : Array I) (a b : Nat) : Prop :=
  (∀ x, X.D x → ((MemArr V out x ∨ (MemFrom V xs a x ∧ ¬ MemArr V ys x)) ↔ (MemArr V xs x ∧ ¬ MemArr V ys x))) ∧
    (a < xs.size → ∀ k, k < b → V.en ys[k]! < V.st xs[a]!)

theorem stepMo (V : IntView I) (X : DiffExtra V) (xs ys : Array I) (hx : SortG V xs) (hy : SortG V ys)
    (out : Array I) (a b : Nat) (ha : a < xs.size) (hb : b < ys.size) (h : PMo V X xs ys out a b) :
    PMo V X xs ys (stepO xs ys (out, a, b)).1 (stepO xs ys (out, a, b)).2.1 (stepO xs ys (out, a, b)).2.2 := by
  obtain ⟨h1, h2⟩ := h
  have hQ := h2 ha
  have vx := hx.1 a ha
  have vy := hy.1 b hb
  have F1 := memFrom_split V xs a
  have nx : a + 1 < xs.size → V.en xs[a]! < V.st xs[a + 1]! := fun h => hx.2 a h
  unfold stepO
  dsimp only
  by_cases c1 : Interval.hi ys[b]! < Interval.lo xs[a]!
  · have c1' := (X.hl_lt _ _).mp c1
    simp only [c1, ↓reduceIte]
    refine ⟨h1, fun ha' k hk => ?_⟩
    rcases Nat.lt_or_ge k b with h | h
    · exact h2 ha' k h
    · have : k = b := by omega
      subst this; exact c1'
  by_cases c2 : Interval.hi xs[a]! < Interval.lo ys[b]!
  · have c2' := (X.hl_lt _ _).mp c2
    simp only [c1, c2, ↓reduceIte]
    refine ⟨fun x hx' => ?_, fun ha' k hk => ?_⟩
    · have hyA : V.st xs[a]! ≤ x → x ≤ V.en xs[a]! → ¬ MemArr V ys x := by
        rintro g1 g2 ⟨k, hk, k1, k2⟩
        rcases Nat.lt_or_ge k b with hlt | hge
        · have := hQ k hlt; omega
        · rcases Nat.eq_or_lt_of_le hge with rfl | hlt
          · omega
          · have := sortG_lt V ys hy b k hlt hk
            omega
      have g := h1 x hx'
      have F := F1 x
      simp only [ha, true_and] at F
      rw [memArr_push]
      grind
    · have := h2 (by omega) k hk
      have := nx ha'
      omega
  · simp only [c1, c2, ↓reduceIte]
    have c1' : ¬ V.en ys[b]! < V.st xs[a]! := fun g => c1 ((X.hl_lt _ _).mpr g)
    obtain ⟨t', hl, hT, hF, hL⟩ := runIn_M V X xs ys hy a out b vx hb hQ c1'
    rw [hl]
    have F := F1
    by_cases hlost : t'.2.2.2 = false
    · simp only [hlost, ↓reduceIte]
      obtain ⟨⟨hv1, hv2, hv3⟩, hmem⟩ := hL hlost
      refine ⟨fun x hx' => ?_, fun ha' k hk => ?_⟩
      · have g := h1 x hx'
        have F := F1 x
        have m := hmem x hx'
        simp only [ha, true_and] at F
        rw [memArr_push]
        grind
      · have := hT.2.2 k hk
        have := nx ha'
        omega
    · have hlost' : t'.2.2.2 = true := by simpa using hlost
      simp only [hlost', Bool.true_eq_false, ↓reduceIte]
      have hfin := hF hlost'
      refine ⟨fun x hx' => ?_, fun ha' k hk => ?_⟩
      · have g := h1 x hx'
        have F := F1 x
        have m := hfin x hx'
        simp only [ha, true_and] at F
        grind
      · have := hT.2.2 k hk
        have := nx ha'
        omega

theorem push_last (out : Array I) (J : I) : (out.push J)[(out.push J).size - 1]! = J := by
  have : (out.push J).size - 1 = out.size := by simp
  rw [this]; exact push_get_eq out J

/-- The invariant of the outer loop for the shape: `out` is canonical and ends before `xs[a]`. -/
def PCo (V : IntView I) (xs : Array I) (out : Array I) (a : Nat) : Prop :=
  CanG V out ∧ (a < xs.size → 0 < out.size → V.en out[out.size - 1]! + 1 < V.st xs[a]!)

theorem stepCo (V : IntView I) (X : DiffExtra V) (xs ys : Array I) (hx : CanG V xs) (hy : SortG V ys)
    (out : Array I) (a b : Nat) (ha : a < xs.size) (h : PCo V xs out a) :
    PCo V xs (stepO xs ys (out, a, b)).1 (stepO xs ys (out, a, b)).2.1 := by
  obtain ⟨h1, h2⟩ := h
  have vx := hx.1 a ha
  have nx : a + 1 < xs.size → V.en xs[a]! + 1 < V.st xs[a + 1]! := fun h => hx.2 a h
  unfold stepO
  dsimp only
  by_cases c1 : Interval.hi ys[b]! < Interval.lo xs[a]!
  · simp only [c1, ↓reduceIte]
    exact ⟨h1, h2⟩
  by_cases c2 : Interval.hi xs[a]! < Interval.lo ys[b]!
  · simp only [c1, c2, ↓reduceIte]
    refine ⟨canG_push V out xs[a]! h1 (fun hp => h2 ha hp) vx, fun ha' _ => ?_⟩
    rw [push_last out xs[a]!]
    exact nx ha'
  · simp only [c1, c2, ↓reduceIte]
    have h0 : PCi V xs a (out, b, xs[a]!, false) := by
      simp only [PCi]
      exact ⟨h1, fun hp => h2 ha hp, ⟨vx, Nat.le_refl _⟩, fun ha' hp => by have := h2 ha hp; have := nx ha'; omega⟩
    obtain ⟨t', hl, c1', c2', ⟨c3, c4⟩, c5⟩ := runIn_C V X xs ys hx hy a ha out b h0
    rw [hl]
    by_cases hlost : t'.2.2.2 = false
    · simp only [hlost, ↓reduceIte]
      refine ⟨canG_push V t'.1 t'.2.2.1 c1' c2' c3, fun ha' _ => ?_⟩
      rw [push_last]
      have := nx ha'
      omega
    · simp only [hlost]
      exact ⟨c1', fun ha' hp => c5 ha' hp⟩

theorem ite_pos' {α : Type} {c : Prop} [Decidable c] {t e : α} (h : c) : (if c then t else e) = t := by simp [h]
theorem ite_neg' {α : Type} {c : Prop} [Decidable c] {t e : α} (h : ¬ c) : (if c then t else e) = e := by simp [h]

theorem size_append_extract (out xs : Array I) (a : Nat) : (out ++ xs.extract a xs.size).size = out.size + (xs.size - a) := by
  simp

theorem append_extract_get (out xs : Array I) (a k : Nat) (hk : k < out.size + (xs.size - a)) :
    (out ++ xs.extract a xs.size)[k]! = if k < out.size then out[k]! else xs[a + (k - out.size)]! := by
  have hk' : k < (out ++ xs.extract a xs.size).size := by rw [size_append_extract]; exact hk
  rw [getB _ _ hk']
  by_cases h : k < out.size
  · rw [ite_pos' h, Array.getElem_append_left h, getB _ _ h]
  · rw [ite_neg' h, Array.getElem_append_right (by omega)]
    simp only [Array.getElem_extract]
    rw [getB]

theorem memArr_append_extract (V : IntView I) (out xs : Array I) (a x : Nat) :
    MemArr V (out ++ xs.extract a xs.size) x ↔ MemArr V out x ∨ MemFrom V xs a x := by
  unfold MemArr MemFrom
  constructor
  · rintro ⟨k, hk, h⟩
    rw [size_append_extract] at hk
    rw [append_extract_get out xs a k hk] at h
    by_cases hlt : k < out.size
    · rw [ite_pos' hlt] at h; exact Or.inl ⟨k, hlt, h⟩
    · rw [ite_neg' hlt] at h; exact Or.inr ⟨a + (k - out.size), by omega, by omega, h⟩
  · rintro (⟨k, hk, h⟩ | ⟨k, h1, h2, h3⟩)
    · refine ⟨k, by rw [size_append_extract]; omega, ?_⟩
      rw [append_extract_get out xs a k (by omega), ite_pos' hk]; exact h
    · refine ⟨out.size + (k - a), by rw [size_append_extract]; omega, ?_⟩
      rw [append_extract_get out xs a _ (by omega), ite_neg' (by omega)]
      have : a + (out.size + (k - a) - out.size) = k := by omega
      rw [this]; exact h3

theorem canG_append_extract (V : IntView I) (out xs : Array I) (a : Nat) (h1 : CanG V out) (h2 : CanG V xs)
    (h3 : a < xs.size → 0 < out.size → V.en out[out.size - 1]! + 1 < V.st xs[a]!) :
    CanG V (out ++ xs.extract a xs.size) := by
  constructor
  · intro k hk
    rw [size_append_extract] at hk
    rw [append_extract_get out xs a k hk]
    by_cases hlt : k < out.size
    · rw [ite_pos' hlt]; exact h1.1 k hlt
    · rw [ite_neg' hlt]; exact h2.1 _ (by omega)
  · intro k hk
    rw [size_append_extract] at hk
    rw [append_extract_get out xs a k (by omega), append_extract_get out xs a (k + 1) hk]
    by_cases hlt : k + 1 < out.size
    · rw [ite_pos' (by omega), ite_pos' hlt]; exact h1.2 k hlt
    · by_cases heq : k + 1 = out.size
      · rw [ite_pos' (by omega), ite_neg' hlt]
        have e : out.size - 1 = k := by omega
        have := h3 (by omega) (by omega)
        rw [e] at this
        have e2 : a + (k + 1 - out.size) = a := by omega
        rw [e2]; exact this
      · rw [ite_neg' (by omega), ite_neg' hlt]
        have e2 : a + (k + 1 - out.size) = a + (k - out.size) + 1 := by omega
        rw [e2]; exact h2.2 _ (by omega)

/-- `difference` of two non-empty sets: the loop's result, for any invariant `P` its rounds keep and the start meets. -/
theorem diff_loop (self other : IntervalSet I) (h1 : ¬ self.ranges.isEmpty = true)
    (h2 : ¬ other.ranges.isEmpty = true) (P : Array I → Nat → Nat → Prop)
    (hP : ∀ out a b, a < self.ranges.size → b < other.ranges.size → P out a b →
      P (stepO self.ranges other.ranges (out, a, b)).1 (stepO self.ranges other.ranges (out, a, b)).2.1
        (stepO self.ranges other.ranges (out, a, b)).2.2)
    (h0 : P #[] 0 0) :
    ∃ out a b, (self.difference other).ranges = out ++ self.ranges.extract a self.ranges.size ∧ P out a b ∧
      (self.ranges.size ≤ a ∨ other.ranges.size ≤ b) := by
  have ha : 0 < self.ranges.size := by simpa [Array.isEmpty, Nat.pos_iff_ne_zero] using h1
  have hb : 0 < other.ranges.size := by simpa [Array.isEmpty, Nat.pos_iff_ne_zero] using h2
  obtain ⟨out, a, b, hl, hp, he⟩ := loopO_gen self.ranges other.ranges P hP (self.ranges.size + other.ranges.size) 0
    #[] 0 0 (by omega) h0
  refine ⟨out, a, b, ?_, hp, he⟩
  simp only [IntervalSet.difference, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.add_sub_cancel,
    Nat.div_one]
  simp [Id.run, h1, h2]
  erw [hl]
  rfl

/-- The members of `difference`, for sorted inputs: those of `a` that are not in `b` (among the values of `D`). -/
theorem diff_mem_gen (V : IntView I) (X : DiffExtra V) (a b : IntervalSet I) (ha : SortG V a.ranges)
    (hb : SortG V b.ranges) (x : Nat) (hx : X.D x) :
    MemArr V (a.difference b).ranges x ↔ MemArr V a.ranges x ∧ ¬ MemArr V b.ranges x := by
  by_cases e1 : a.ranges.isEmpty = true
  · have h0 : a.ranges.size = 0 := by simpa [Array.isEmpty] using e1
    have : (a.difference b) = a := by simp [IntervalSet.difference, Id.run, e1]; rfl
    rw [this]
    have hn : ¬ MemArr V a.ranges x := by unfold MemArr; rintro ⟨k, hk, _⟩; omega
    exact ⟨fun h => absurd h hn, fun h => absurd h.1 hn⟩
  by_cases e2 : b.ranges.isEmpty = true
  · have h0 : b.ranges.size = 0 := by simpa [Array.isEmpty] using e2
    have : (a.difference b) = a := by simp [IntervalSet.difference, Id.run, e2]; rfl
    rw [this]
    have hn : ¬ MemArr V b.ranges x := by unfold MemArr; rintro ⟨k, hk, _⟩; omega
    exact ⟨fun h => ⟨h, hn⟩, fun h => h.1⟩
  obtain ⟨out, a', b', hr, hp, he⟩ := diff_loop a b e1 e2 (PMo V X a.ranges b.ranges)
    (fun o p q hp hq hP => stepMo V X a.ranges b.ranges ha hb o p q hp hq hP)
    ⟨fun x _ => by
      have hz : ¬ MemArr V #[] x := by unfold MemArr; rintro ⟨k, hk, _⟩; simp at hk
      rw [memFrom_zero]
      exact ⟨fun h => h.resolve_left hz, fun h => Or.inr h⟩, fun _ k hk => by omega⟩
  rw [hr, memArr_append_extract]
  have key := hp.1 x hx
  have hno : MemFrom V a.ranges a' x → ¬ MemArr V b.ranges x := by
    intro hm hy
    rcases he with he | he
    · obtain ⟨k, h1, h2, _⟩ := hm; omega
    · obtain ⟨k, h1, h2, h3, h4⟩ := hm
      obtain ⟨j, hj, j1, j2⟩ := hy
      have := hp.2 (by omega) j (by omega)
      have : V.st a.ranges[a']! ≤ V.st a.ranges[k]! := by
        rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
        · exact Nat.le_refl _
        · have := sortG_lt V a.ranges ha a' k hlt h2
          have := ha.1 a' (by omega)
          omega
      omega
  constructor
  · intro h
    apply key.mp
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, hno h⟩
  · intro h
    rcases key.mpr h with h | h
    · exact Or.inl h
    · exact Or.inr h.1

/-- The shape of `difference`, for canonical inputs: canonical. -/
theorem diff_canon_gen (V : IntView I) (X : DiffExtra V) (a b : IntervalSet I) (ha : CanG V a.ranges)
    (hb : CanG V b.ranges) : CanG V (a.difference b).ranges := by
  by_cases e1 : a.ranges.isEmpty = true
  · have : (a.difference b) = a := by simp [IntervalSet.difference, Id.run, e1]; rfl
    rw [this]; exact ha
  by_cases e2 : b.ranges.isEmpty = true
  · have : (a.difference b) = a := by simp [IntervalSet.difference, Id.run, e2]; rfl
    rw [this]; exact ha
  obtain ⟨out, a', b', hr, hp, he⟩ := diff_loop a b e1 e2 (fun o p _ => PCo V a.ranges o p)
    (fun o p q hp hq hP => stepCo V X a.ranges b.ranges ha (canG_sortG V _ hb) o p q hp hP)
    ⟨⟨fun k hk => by simp at hk, fun k hk => by simp at hk⟩, fun _ hp => by simp at hp⟩
  rw [hr]
  exact canG_append_extract V out a.ranges a' hp.1 ha hp.2

end DifferenceProof

/-! #### Bytes -/

theorem sub1_toNat (s : UInt8) (h : 0 < s.toNat) : (s - 1).toNat = s.toNat - 1 := by
  rw [UInt8.toNat_sub_of_le _ _ (by rw [UInt8.le_iff_toNat_le]; simp; omega)]; simp

theorem add1_toNat (e : UInt8) (h : e.toNat < 255) : (e + 1).toNat = e.toNat + 1 := by
  rw [UInt8.toNat_add]; simp; omega

theorem diffspec_B (a b : ClassBytesRange) (ha : a.start.toNat ≤ a.end.toNat) (hb : b.start.toNat ≤ b.end.toNat)
    (hi : max a.start.toNat b.start.toNat ≤ min a.end.toNat b.end.toNat) :
    (Interval.difference a b = (none, none) ∧ b.start.toNat ≤ a.start.toNat ∧ a.end.toNat ≤ b.end.toNat) ∨
    (∃ r : ClassBytesRange, Interval.difference a b = (some r, none) ∧ a.start.toNat < b.start.toNat ∧
      a.end.toNat ≤ b.end.toNat ∧ r.start.toNat = a.start.toNat ∧ r.start.toNat ≤ r.end.toNat ∧
      r.end.toNat < b.start.toNat ∧ ∀ x, True → x < b.start.toNat → x ≤ r.end.toNat) ∨
    (∃ r : ClassBytesRange, Interval.difference a b = (some r, none) ∧ b.start.toNat ≤ a.start.toNat ∧
      b.end.toNat < a.end.toNat ∧ r.end.toNat = a.end.toNat ∧ r.start.toNat ≤ r.end.toNat ∧
      b.end.toNat < r.start.toNat ∧ ∀ x, True → b.end.toNat < x → r.start.toNat ≤ x) ∨
    (∃ r1 r2 : ClassBytesRange, Interval.difference a b = (some r1, some r2) ∧ a.start.toNat < b.start.toNat ∧
      b.end.toNat < a.end.toNat ∧ r1.start.toNat = a.start.toNat ∧ r1.start.toNat ≤ r1.end.toNat ∧
      r1.end.toNat < b.start.toNat ∧ (∀ x, True → x < b.start.toNat → x ≤ r1.end.toNat) ∧
      r2.end.toNat = a.end.toNat ∧ r2.start.toNat ≤ r2.end.toNat ∧ b.end.toNat < r2.start.toNat ∧
      ∀ x, True → b.end.toNat < x → r2.start.toNat ≤ x) := by
  have e1 := a.end.toNat_lt
  by_cases c1 : a.start.toNat < b.start.toNat <;> by_cases c2 : b.end.toNat < a.end.toNat
  · right; right; right
    have hn1 := sub1_toNat b.start (by omega)
    have hn2 := add1_toNat b.end (by omega)
    refine ⟨⟨a.start, b.start - 1⟩, ⟨b.end + 1, a.end⟩, difference_B_both a b c1 c2 hb, c1, c2, rfl, ?_, ?_,
      fun x _ hx => ?_, rfl, ?_, ?_, fun x _ hx => ?_⟩
    all_goals dsimp only
    all_goals first | omega | (rw [hn1]; omega) | (rw [hn2]; omega)
  · right; left
    have hn1 := sub1_toNat b.start (by omega)
    refine ⟨⟨a.start, b.start - 1⟩, difference_B_lower a b c1 (by omega) (by omega), c1, by omega, rfl, ?_, ?_,
      fun x _ hx => ?_⟩
    all_goals dsimp only
    all_goals first | omega | (rw [hn1]; omega)
  · right; right; left
    have hn2 := add1_toNat b.end (by omega)
    refine ⟨⟨b.end + 1, a.end⟩, difference_B_upper a b (by omega) c2 (by omega), by omega, c2, rfl, ?_, ?_,
      fun x _ hx => ?_⟩
    all_goals dsimp only
    all_goals first | omega | (rw [hn2]; omega)
  · left
    exact ⟨difference_B_subset a b (by omega) (by omega) ha, by omega, by omega⟩

/-- Bytes: every value of `UInt8` exists, so `D` holds of every natural. -/
def dviewB : DiffExtra iviewB where
  D := fun _ => True
  D_en := fun _ => trivial
  hl_lt a b := by
    show _ ↔ a.end.toNat < b.start.toNat
    simp only [hi_B, lo_B, UInt32.lt_iff_toNat_lt, UInt8.toNat_toUInt32]
  empty_iff := isIntersectionEmpty_B
  diff_spec := diffspec_B

theorem memB_difference (a b : IntervalSet ClassBytesRange) (ha : SortedB a.ranges) (hb : SortedB b.ranges) (x : UInt8) :
    MemB (a.difference b).ranges x ↔ MemB a.ranges x ∧ ¬ MemB b.ranges x := by
  rw [← memArr_B, ← memArr_B, ← memArr_B]
  exact diff_mem_gen iviewB dviewB a b (sortG_B _ ha) (sortG_B _ hb) _ trivial

/-- info: 'Leangrep.RegexSyntax.Hir.memB_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms memB_difference

theorem canonB_difference (a b : IntervalSet ClassBytesRange) (ha : CanonB a.ranges) (hb : CanonB b.ranges) :
    CanonB (a.difference b).ranges :=
  canonB_of_canG _ (diff_canon_gen iviewB dviewB a b (canG_B _ ha) (canG_B _ hb))

/-- info: 'Leangrep.RegexSyntax.Hir.canonB_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms canonB_difference

/-! #### Scalar values -/

theorem isIntersectionEmpty_U (a b : ClassUnicodeRange) :
    Interval.isIntersectionEmpty a b = true ↔
      min a.end.toNat b.end.toNat < max a.start.toNat b.start.toNat := by
  have e : ∀ c : Char, c.val.toNat = c.toNat := fun _ => rfl
  simp only [Interval.isIntersectionEmpty, lo_U, hi_U, max, min, UInt32.le_iff_toNat_le, UInt32.lt_iff_toNat_lt,
    decide_eq_true_eq, gt_iff_lt, e]
  by_cases h1 : a.start.toNat ≤ b.start.toNat <;> by_cases h2 : a.end.toNat ≤ b.end.toNat <;>
    simp [h1, h2] <;> omega

theorem diffspec_U (a b : ClassUnicodeRange) (ha : a.start.toNat ≤ a.end.toNat) (hb : b.start.toNat ≤ b.end.toNat)
    (hi : max a.start.toNat b.start.toNat ≤ min a.end.toNat b.end.toNat) :
    (Interval.difference a b = (none, none) ∧ b.start.toNat ≤ a.start.toNat ∧ a.end.toNat ≤ b.end.toNat) ∨
    (∃ r : ClassUnicodeRange, Interval.difference a b = (some r, none) ∧ a.start.toNat < b.start.toNat ∧
      a.end.toNat ≤ b.end.toNat ∧ r.start.toNat = a.start.toNat ∧ r.start.toNat ≤ r.end.toNat ∧
      r.end.toNat < b.start.toNat ∧ ∀ x, ValidN x → x < b.start.toNat → x ≤ r.end.toNat) ∨
    (∃ r : ClassUnicodeRange, Interval.difference a b = (some r, none) ∧ b.start.toNat ≤ a.start.toNat ∧
      b.end.toNat < a.end.toNat ∧ r.end.toNat = a.end.toNat ∧ r.start.toNat ≤ r.end.toNat ∧
      b.end.toNat < r.start.toNat ∧ ∀ x, ValidN x → b.end.toNat < x → r.start.toNat ≤ x) ∨
    (∃ r1 r2 : ClassUnicodeRange, Interval.difference a b = (some r1, some r2) ∧ a.start.toNat < b.start.toNat ∧
      b.end.toNat < a.end.toNat ∧ r1.start.toNat = a.start.toNat ∧ r1.start.toNat ≤ r1.end.toNat ∧
      r1.end.toNat < b.start.toNat ∧ (∀ x, ValidN x → x < b.start.toNat → x ≤ r1.end.toNat) ∧
      r2.end.toNat = a.end.toNat ∧ r2.start.toNat ≤ r2.end.toNat ∧ b.end.toNat < r2.start.toNat ∧
      ∀ x, ValidN x → b.end.toNat < x → r2.start.toNat ≤ x) := by
  have e : ∀ c : Char, c.val.toNat = c.toNat := fun _ => rfl
  have va := char_valid a.start
  have vb := char_valid b.start
  have wa := char_valid a.end
  have wb := char_valid b.end
  have s2 : ¬ Interval.isIntersectionEmpty a b = true := by
    rw [isIntersectionEmpty_U]; omega
  by_cases c1 : a.start.toNat < b.start.toNat <;> by_cases c2 : b.end.toNat < a.end.toNat
  · -- both pieces
    right; right; right
    have s1 : ¬ Interval.isSubset a b = true := by
      simp [Interval.isSubset, lo_U, hi_U, UInt32.le_iff_toNat_le, e]; omega
    have hL := ite_nat _ _ _ _ (decU_toNat b.start (by omega))
    have hU := ite_nat _ _ _ _ (incU_toNat b.end (by omega))
    have eL : (Interval.create a.start (Bound.decrement b.start) : ClassUnicodeRange) =
        ⟨a.start, Bound.decrement b.start⟩ := by
      rw [create_U, ite_pos']; rw [char_le_iff]; omega
    have eU : (Interval.create (Bound.increment b.end) a.end : ClassUnicodeRange) =
        ⟨Bound.increment b.end, a.end⟩ := by
      rw [create_U, ite_pos']; rw [char_le_iff]; omega
    have c3 : b.start.val > a.start.val := by
      rw [gt_iff_lt, UInt32.lt_iff_toNat_lt, e, e]; exact c1
    have c4 : b.end.val < a.end.val := by
      rw [UInt32.lt_iff_toNat_lt, e, e]; exact c2
    refine ⟨⟨a.start, Bound.decrement b.start⟩, ⟨Bound.increment b.end, a.end⟩, ?_, c1, c2, rfl, ?_, ?_,
      fun x hx hxb => ?_, rfl, ?_, ?_, fun x hx hxb => ?_⟩
    · simp only [Interval.difference, s1, s2, Bool.false_eq_true, ↓reduceIte, lo_U, hi_U, lower_U, upper_U, eL, eU]
      simp [c3, c4]
    all_goals dsimp only
    all_goals unfold ValidN at *
    all_goals omega
  · -- lower piece
    right; left
    have s1 : ¬ Interval.isSubset a b = true := by
      simp [Interval.isSubset, lo_U, hi_U, UInt32.le_iff_toNat_le, e]; omega
    have hL := ite_nat _ _ _ _ (decU_toNat b.start (by omega))
    have eL : (Interval.create a.start (Bound.decrement b.start) : ClassUnicodeRange) =
        ⟨a.start, Bound.decrement b.start⟩ := by
      rw [create_U, ite_pos']; rw [char_le_iff]; omega
    have c3 : b.start.val > a.start.val := by
      rw [gt_iff_lt, UInt32.lt_iff_toNat_lt, e, e]; exact c1
    have c4 : ¬ b.end.val < a.end.val := by
      rw [UInt32.lt_iff_toNat_lt, e, e]; omega
    refine ⟨⟨a.start, Bound.decrement b.start⟩, ?_, c1, by omega, rfl, ?_, ?_, fun x hx hxb => ?_⟩
    · simp only [Interval.difference, s1, s2, Bool.false_eq_true, ↓reduceIte, lo_U, hi_U, lower_U, upper_U, eL]
      simp [c3, c4]
    all_goals dsimp only
    all_goals unfold ValidN at *
    all_goals omega
  · -- upper piece
    right; right; left
    have s1 : ¬ Interval.isSubset a b = true := by
      simp [Interval.isSubset, lo_U, hi_U, UInt32.le_iff_toNat_le, e]; omega
    have hU := ite_nat _ _ _ _ (incU_toNat b.end (by omega))
    have eU : (Interval.create (Bound.increment b.end) a.end : ClassUnicodeRange) =
        ⟨Bound.increment b.end, a.end⟩ := by
      rw [create_U, ite_pos']; rw [char_le_iff]; omega
    have c3 : ¬ b.start.val > a.start.val := by
      rw [gt_iff_lt, UInt32.lt_iff_toNat_lt, e, e]; omega
    have c4 : b.end.val < a.end.val := by
      rw [UInt32.lt_iff_toNat_lt, e, e]; exact c2
    refine ⟨⟨Bound.increment b.end, a.end⟩, ?_, by omega, c2, rfl, ?_, ?_, fun x hx hxb => ?_⟩
    · simp only [Interval.difference, s1, s2, Bool.false_eq_true, ↓reduceIte, lo_U, hi_U, lower_U, upper_U, eU]
      simp [c3, c4]
    all_goals dsimp only
    all_goals unfold ValidN at *
    all_goals omega
  · -- subset
    left
    have s1 : Interval.isSubset a b = true := by
      simp [Interval.isSubset, lo_U, hi_U, UInt32.le_iff_toNat_le, e]; omega
    exact ⟨by simp [Interval.difference, s1], by omega, by omega⟩

/-- Scalar values: `D` is the set of values that exist (below `D800` or from `E000` up to `10FFFF`). -/
def dviewU : DiffExtra iviewU where
  D := ValidN
  D_en := fun r => char_valid r.end
  hl_lt a b := by
    show _ ↔ a.end.toNat < b.start.toNat
    rw [hi_U, lo_U, UInt32.lt_iff_toNat_lt]; rfl
  empty_iff := isIntersectionEmpty_U
  diff_spec := diffspec_U

theorem memU_difference (a b : IntervalSet ClassUnicodeRange) (ha : SortedU a.ranges) (hb : SortedU b.ranges) (x : Char) :
    MemU (a.difference b).ranges x ↔ MemU a.ranges x ∧ ¬ MemU b.ranges x := by
  rw [← memArr_U, ← memArr_U, ← memArr_U]
  exact diff_mem_gen iviewU dviewU a b (sortG_U _ ha) (sortG_U _ hb) _ (char_valid x)

/-- info: 'Leangrep.RegexSyntax.Hir.memU_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms memU_difference

theorem canonU_difference (a b : IntervalSet ClassUnicodeRange) (ha : CanonU a.ranges) (hb : CanonU b.ranges) :
    CanonU (a.difference b).ranges :=
  canonU_of_canG _ (diff_canon_gen iviewU dviewU a b (canG_U _ ha) (canG_U _ hb))

/-- info: 'Leangrep.RegexSyntax.Hir.canonU_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms canonU_difference


/-! ### The shape of `negate` (P13.39)

The output is the head gap, the middle gaps and the tail gap (`negate_ranges_toList`). `negShape` says, on naturals, what makes
them valid and in order; it is the same for bytes and for scalar values, with a swapped middle gap allowed when `d = 0`
(the `GapPair` case: `create` puts `[D7FF, E000]` in order). -/

theorem pairwise_of_length_le_one {α : Type} (R : α → α → Prop) (l : List α) (h : l.length ≤ 1) :
    List.Pairwise R l := by
  match l, h with
  | [], _ => exact List.Pairwise.nil
  | [x], _ => exact List.pairwise_singleton _ _

/-- The shape of what `negate` builds, on naturals: valid pieces, in order. -/
theorem negShape {α : Type} (st en : α → Nat) (d : Nat) (hd : d ≤ 1) (n : Nat) (hn : 0 < n)
    (s e : Nat → Nat) (hv : ∀ i, i < n → s i ≤ e i) (hc : ∀ i j, i < j → j < n → e i + 1 < s j)
    (Hl Tl : List α) (mid : Nat → α) (hHl : Hl.length ≤ 1) (hTl : Tl.length ≤ 1)
    (hH : ∀ r, r ∈ Hl → st r ≤ en r ∧ en r < s 0)
    (hT : ∀ r, r ∈ Tl → st r ≤ en r ∧ e (n - 1) < st r)
    (hM : ∀ j, 1 ≤ j → j < n → st (mid j) ≤ en (mid j) ∧
      ((e (j - 1) < st (mid j) ∧ en (mid j) < s j) ∨
        (d = 0 ∧ e (j - 1) = 0xD7FF ∧ s j = 0xE000 ∧ st (mid j) = 0xD7FF ∧ en (mid j) = 0xE000))) :
    (∀ r, r ∈ Hl ++ (List.range' 1 (n - 1)).map mid ++ Tl → st r ≤ en r) ∧
    List.Pairwise (fun r r' => en r + d < st r') (Hl ++ (List.range' 1 (n - 1)).map mid ++ Tl) := by
  have mono : ∀ i j, i ≤ j → j < n → e i ≤ e j := by
    intro i j hij hj
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact Nat.le_refl _
    · have := hv j hj; have := hc i j hlt hj; omega
  have se : ∀ i j, i ≤ j → j < n → s i ≤ e j := by
    intro i j hij hj
    have := hv i (by omega); have := mono i j hij hj; omega
  constructor
  · intro r hr
    simp only [List.mem_append, List.mem_map, List.mem_range'_1] at hr
    rcases hr with (hr | ⟨j, hj, rfl⟩) | hr
    · exact (hH r hr).1
    · exact (hM j (by omega) (by omega)).1
    · exact (hT r hr).1
  · rw [List.pairwise_append, List.pairwise_append]
    refine ⟨⟨pairwise_of_length_le_one _ _ hHl, ?_, ?_⟩, pairwise_of_length_le_one _ _ hTl, ?_⟩
    · rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range' 1)
      intro i j hi hj hij
      simp only [List.mem_range'_1] at hi hj
      have h1 := hM i (by omega) (by omega)
      have h2 := hM j (by omega) (by omega)
      have h3 := se i (j - 1) (by omega) (by omega)
      omega
    · intro x hx y hy
      simp only [List.mem_map, List.mem_range'_1] at hy
      obtain ⟨j, hj, rfl⟩ := hy
      have h1 := hH x hx
      have h2 := hM j (by omega) (by omega)
      have h3 := se 0 (j - 1) (by omega) (by omega)
      omega
    · intro x hx y hy
      have h2 := hT y hy
      simp only [List.mem_append, List.mem_map, List.mem_range'_1] at hx
      rcases hx with hx | ⟨j, hj, rfl⟩
      · have h1 := hH x hx
        have h3 := se 0 (n - 1) (by omega) (by omega)
        omega
      · have h1 := hM j (by omega) (by omega)
        have h3 := se j (n - 1) (by omega) (by omega)
        omega

theorem canonB_of_pairwise (rs : Array ClassBytesRange) (hv : ∀ r, r ∈ rs.toList → r.start.toNat ≤ r.end.toNat)
    (hp : List.Pairwise (fun r r' => r.end.toNat + 1 < r'.start.toNat) rs.toList) : CanonB rs := by
  refine ⟨fun r hr => ?_, fun k hk => ?_⟩
  · rw [UInt8.le_iff_toNat_le]; exact hv r hr
  · have := List.pairwise_iff_getElem.mp hp k (k + 1) (by simpa using by omega) (by simpa using hk) (by omega)
    rw [getB rs k (by omega), getB rs (k + 1) hk]
    simpa using this

theorem canonU_of_pairwise (rs : Array ClassUnicodeRange) (hv : ∀ r, r ∈ rs.toList → r.start.toNat ≤ r.end.toNat)
    (hp : List.Pairwise (fun r r' => r.end.toNat + 1 < r'.start.toNat) rs.toList) : CanonU rs := by
  refine ⟨fun r hr => ?_, fun k hk => ?_⟩
  · rw [char_le_iff]; exact hv r hr
  · have := List.pairwise_iff_getElem.mp hp k (k + 1) (by simpa using by omega) (by simpa using hk) (by omega)
    rw [getB rs k (by omega), getB rs (k + 1) hk]
    simpa using this

theorem sortedU_of_pairwise (rs : Array ClassUnicodeRange) (hv : ∀ r, r ∈ rs.toList → r.start.toNat ≤ r.end.toNat)
    (hp : List.Pairwise (fun r r' => r.end.toNat + 0 < r'.start.toNat) rs.toList) : SortedU rs := by
  refine ⟨fun r hr => ?_, fun k hk => ?_⟩
  · rw [char_le_iff]; exact hv r hr
  · have := List.pairwise_iff_getElem.mp hp k (k + 1) (by simpa using by omega) (by simpa using hk) (by omega)
    rw [getB rs k (by omega), getB rs (k + 1) hk, char_lt_iff]
    simpa using this

/-! bytes: the three kinds of piece as naturals -/

theorem midB_se (e s : UInt8) (h : e.toNat + 1 < s.toNat) :
    let r : ClassBytesRange := Interval.create (Bound.increment e) (Bound.decrement s)
    r.start.toNat = e.toNat + 1 ∧ r.end.toNat = s.toNat - 1 := by
  have hs := s.toNat_lt
  have h1 : (e + 1).toNat = e.toNat + 1 := by
    rw [UInt8.toNat_add]; simp; omega
  have h2 : (s - 1).toNat = s.toNat - 1 := by
    rw [UInt8.toNat_sub_of_le _ _ (by rw [UInt8.le_iff_toNat_le]; simp; omega)]; simp
  intro r
  have hle : e + 1 ≤ s - 1 := by rw [UInt8.le_iff_toNat_le, h1, h2]; omega
  simp only [r, incB, decB, create_B, hle, ↓reduceIte, h1, h2, and_self]

theorem headB_se (s : UInt8) (h : 0 < s.toNat) :
    let r : ClassBytesRange := Interval.create (Bound.minValue : UInt8) (Bound.decrement s)
    r.start.toNat ≤ r.end.toNat ∧ r.end.toNat < s.toNat := by
  have h2 : (s - 1).toNat = s.toNat - 1 := by
    rw [UInt8.toNat_sub_of_le _ _ (by rw [UInt8.le_iff_toNat_le]; simp; omega)]; simp
  intro r
  have hle : (0 : UInt8) ≤ s - 1 := by rw [UInt8.le_iff_toNat_le]; simp
  simp only [r, minB, decB, create_B, hle, ↓reduceIte, h2]
  simp; omega

theorem tailB_se (e : UInt8) (h : e.toNat < 255) :
    let r : ClassBytesRange := Interval.create (Bound.increment e) (Bound.maxValue : UInt8)
    r.start.toNat ≤ r.end.toNat ∧ e.toNat < r.start.toNat := by
  have h1 : (e + 1).toNat = e.toNat + 1 := by
    rw [UInt8.toNat_add]; simp; omega
  intro r
  have hle : e + 1 ≤ (255 : UInt8) := by rw [UInt8.le_iff_toNat_le, h1]; simp; omega
  simp only [r, incB, maxB, create_B, hle, ↓reduceIte, h1]
  simp; omega

/-! scalar values: the three kinds of piece as naturals -/

theorem midU_se (e s : Char) (h : e.toNat + 1 < s.toNat) :
    let r : ClassUnicodeRange := Interval.create (Bound.increment e) (Bound.decrement s)
    r.start.toNat ≤ r.end.toNat ∧
      ((e.toNat < r.start.toNat ∧ r.end.toNat < s.toNat) ∨
        (e.toNat = 0xD7FF ∧ s.toNat = 0xE000 ∧ r.start.toNat = 0xD7FF ∧ r.end.toNat = 0xE000)) := by
  have he := char_valid e
  have hs := char_valid s
  have h1 := ite_nat _ _ _ _ (incU_toNat e (by omega))
  have h2 := ite_nat _ _ _ _ (decU_toNat s (by omega))
  intro r
  simp only [r]
  rw [create_U]
  split
  · rename_i hle
    rw [char_le_iff] at hle
    dsimp only
    omega
  · rename_i hle
    rw [char_le_iff] at hle
    dsimp only
    omega

theorem headU_se (s : Char) (h : 0 < s.toNat) :
    let r : ClassUnicodeRange := Interval.create (Bound.minValue : Char) (Bound.decrement s)
    r.start.toNat ≤ r.end.toNat ∧ r.end.toNat < s.toNat := by
  have hs := char_valid s
  have h2 := ite_nat _ _ _ _ (decU_toNat s h)
  have h1 : (Bound.minValue : Char).toNat = 0 := rfl
  intro r
  simp only [r]
  rw [create_U]
  split
  · rename_i hle
    rw [char_le_iff] at hle
    dsimp only
    omega
  · rename_i hle
    rw [char_le_iff] at hle
    dsimp only
    omega

theorem tailU_se (e : Char) (h : e.toNat < 0x10FFFF) :
    let r : ClassUnicodeRange := Interval.create (Bound.increment e) (Char.ofNat 0x10FFFF)
    r.start.toNat ≤ r.end.toNat ∧ e.toNat < r.start.toNat := by
  have he := char_valid e
  have h1 := ite_nat _ _ _ _ (incU_toNat e h)
  have h2 : (Char.ofNat 0x10FFFF).toNat = 0x10FFFF := char_toNat_ofNat _ (by omega)
  intro r
  simp only [r]
  rw [create_U]
  split
  · rename_i hle
    rw [char_le_iff] at hle
    dsimp only
    omega
  · rename_i hle
    rw [char_le_iff] at hle
    dsimp only
    omega

/-- Both U theorems at once: `d = 0` is the sorted form, `d = 1` the canonical one (with no `GapPair`). -/
theorem negU_key (a : IntervalSet ClassUnicodeRange) (ha : CanonU a.ranges) (d : Nat) (hd : d ≤ 1)
    (hex : d = 1 → ¬ GapPair a.ranges) :
    (∀ r, r ∈ a.negate.ranges.toList → r.start.toNat ≤ r.end.toNat) ∧
    List.Pairwise (fun r r' : ClassUnicodeRange => r.end.toNat + d < r'.start.toNat) a.negate.ranges.toList := by
  by_cases hne : a.ranges = #[]
  · have h1 : a.negate.ranges = #[Interval.create (Bound.minValue : Char) (Bound.maxValue : Char)] := by
      simp [IntervalSet.negate, hne, Id.run, pure]
    rw [h1]
    refine ⟨?_, by simp⟩
    intro r hr
    simp at hr
    subst hr
    have hmax : (Char.ofNat 0x10FFFF).toNat = 0x10FFFF := char_toNat_ofNat _ (by omega)
    have hle : (Bound.minValue : Char) ≤ (Bound.maxValue : Char) := by
      rw [char_le_iff, maxU, hmax]; exact Nat.zero_le _
    rw [create_U]
    simp only [hle, ↓reduceIte]
    show (Bound.minValue : Char).toNat ≤ (Bound.maxValue : Char).toNat
    rw [← char_le_iff]; exact hle
  have hn : 0 < a.ranges.size := by
    rcases Nat.eq_zero_or_pos a.ranges.size with h | h
    · exact absurd (Array.eq_empty_of_size_eq_zero h) hne
    · exact h
  have hv := (validU_iff _).mp ha.1
  have hgap := ha.2
  have hs : ∀ i, i < a.ranges.size → a.ranges[i]!.start.toNat ≤ a.ranges[i]!.end.toNat := fun i hi => by
    have := hv i hi; rwa [char_le_iff] at this
  have hc : ∀ i j, i < j → j < a.ranges.size → a.ranges[i]!.end.toNat + 1 < a.ranges[j]!.start.toNat := by
    intro i j hij
    induction j with
    | zero => omega
    | succ j ih =>
      intro hj
      have h1 := hgap j hj
      have h2 := hs j (by omega)
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hij) with rfl | hlt
      · exact h1
      · have := ih hlt (by omega); omega
  have hgap' : ∀ i, 1 ≤ i → i < a.ranges.size → a.ranges[i - 1]!.end.toNat + 1 < a.ranges[i]!.start.toNat := by
    intro i h1 h2
    have := hgap (i - 1) (by omega)
    rwa [Nat.sub_add_cancel h1] at this
  have hback : a.ranges.back! = a.ranges[a.ranges.size - 1]! := rfl
  have hl := negate_ranges_toList a hne
  have hlast := char_valid (a.ranges[a.ranges.size - 1]!.end)
  have key := negShape (fun r : ClassUnicodeRange => r.start.toNat) (fun r => r.end.toNat) d hd
    a.ranges.size hn (fun i => a.ranges[i]!.start.toNat) (fun i => a.ranges[i]!.end.toNat) hs hc
    (Hl := if Bound.asU32 (Bound.minValue : Char) < Interval.lo a.ranges[0]! then
        [Interval.create (Bound.minValue : Char) (Bound.decrement (Interval.lower a.ranges[0]!))] else [])
    (Tl := if Interval.hi a.ranges.back! < Bound.asU32 (Bound.maxValue : Char) then
        [Interval.create (Bound.increment (Interval.upper a.ranges.back!)) (Bound.maxValue : Char)] else [])
    (mid := fun i => Interval.create (Bound.increment (Interval.upper a.ranges[i - 1]!))
        (Bound.decrement (Interval.lower a.ranges[i]!)))
    (by split <;> simp) (by split <;> simp)
    (by
      intro r hr
      split at hr
      · rename_i h
        simp only [List.mem_singleton] at hr
        subst hr
        simp only [asU32U, lo_U, lower_U] at h ⊢
        have h0 : 0 < a.ranges[0]!.start.toNat := by
          rw [UInt32.lt_iff_toNat_lt] at h; exact h
        exact headU_se _ h0
      · simp at hr)
    (by
      intro r hr
      split at hr
      · rename_i h
        simp only [List.mem_singleton] at hr
        subst hr
        simp only [maxU, asU32U, hi_U, upper_U, hback] at h ⊢
        have hmax : (Char.ofNat 0x10FFFF).toNat = 0x10FFFF := char_toNat_ofNat _ (by omega)
        have h0 : a.ranges[a.ranges.size - 1]!.end.toNat < 0x10FFFF := by
          rw [← Char.lt_def, char_lt_iff, hmax] at h; exact h
        exact tailU_se _ h0
      · simp at hr)
    (by
      intro j hj1 hj2
      have := midU_se (a.ranges[j - 1]!.end) (a.ranges[j]!.start) (hgap' j hj1 hj2)
      simp only [upper_U, lower_U] at this ⊢
      refine ⟨this.1, ?_⟩
      rcases this.2 with h | ⟨h1, h2, h3, h4⟩
      · exact Or.inl h
      · right
        refine ⟨?_, h1, h2, h3, h4⟩
        by_cases hd1 : d = 1
        · exact absurd ⟨j - 1, by omega, h1, by rwa [Nat.sub_add_cancel hj1]⟩ (hex hd1)
        · omega)
  rw [← hl] at key
  exact key

theorem canonB_negate (a : IntervalSet ClassBytesRange) (ha : CanonB a.ranges) : CanonB a.negate.ranges := by
  by_cases hne : a.ranges = #[]
  · have h1 : a.negate.ranges = #[Interval.create (0 : UInt8) 255] := by
      simp [IntervalSet.negate, hne, Id.run, minB, maxB, pure]
    rw [h1]
    refine canonB_of_pairwise _ ?_ ?_
    · intro r hr
      simp at hr
      subst hr
      simp [create_B]
    · simp
  have hn : 0 < a.ranges.size := by
    rcases Nat.eq_zero_or_pos a.ranges.size with h | h
    · exact absurd (Array.eq_empty_of_size_eq_zero h) hne
    · exact h
  have hv := (validB_iff _).mp ha.1
  have hgap := ha.2
  have hs : ∀ i, i < a.ranges.size → a.ranges[i]!.start.toNat ≤ a.ranges[i]!.end.toNat := fun i hi => by
    have := hv i hi; rwa [UInt8.le_iff_toNat_le] at this
  have hc : ∀ i j, i < j → j < a.ranges.size → a.ranges[i]!.end.toNat + 1 < a.ranges[j]!.start.toNat := by
    intro i j hij
    induction j with
    | zero => omega
    | succ j ih =>
      intro hj
      have h1 := hgap j hj
      have h2 := hs j (by omega)
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hij) with rfl | hlt
      · exact h1
      · have := ih hlt (by omega); omega
  have hgap' : ∀ i, 1 ≤ i → i < a.ranges.size → a.ranges[i - 1]!.end.toNat + 1 < a.ranges[i]!.start.toNat := by
    intro i h1 h2
    have := hgap (i - 1) (by omega)
    rwa [Nat.sub_add_cancel h1] at this
  have hback : a.ranges.back! = a.ranges[a.ranges.size - 1]! := rfl
  have hl := negate_ranges_toList a hne
  have key := negShape (fun r : ClassBytesRange => r.start.toNat) (fun r => r.end.toNat) 1 (Nat.le_refl _)
    a.ranges.size hn (fun i => a.ranges[i]!.start.toNat) (fun i => a.ranges[i]!.end.toNat) hs hc
    (Hl := if Bound.asU32 (Bound.minValue : UInt8) < Interval.lo a.ranges[0]! then
        [Interval.create (Bound.minValue : UInt8) (Bound.decrement (Interval.lower a.ranges[0]!))] else [])
    (Tl := if Interval.hi a.ranges.back! < Bound.asU32 (Bound.maxValue : UInt8) then
        [Interval.create (Bound.increment (Interval.upper a.ranges.back!)) (Bound.maxValue : UInt8)] else [])
    (mid := fun i => Interval.create (Bound.increment (Interval.upper a.ranges[i - 1]!))
        (Bound.decrement (Interval.lower a.ranges[i]!)))
    (by split <;> simp) (by split <;> simp)
    (by
      intro r hr
      split at hr
      · rename_i h
        simp only [List.mem_singleton] at hr
        subst hr
        simp only [minB, asU32B, lo_B] at h
        have h0 : 0 < a.ranges[0]!.start.toNat := by simpa [UInt32.lt_iff_toNat_lt] using h
        exact headB_se _ h0
      · simp at hr)
    (by
      intro r hr
      split at hr
      · rename_i h
        simp only [List.mem_singleton] at hr
        subst hr
        simp only [maxB, asU32B, hi_B, upper_B, hback] at h ⊢
        have h0 : a.ranges[a.ranges.size - 1]!.end.toNat < 255 := by simpa [UInt32.lt_iff_toNat_lt] using h
        exact tailB_se _ h0
      · simp at hr)
    (by
      intro j hj1 hj2
      have := midB_se (a.ranges[j - 1]!.end) (a.ranges[j]!.start) (hgap' j hj1 hj2)
      simp only [incB, decB, upper_B, lower_B] at this ⊢
      have hs' := hs j hj2
      obtain ⟨h1, h2⟩ := this
      rw [h1, h2]
      have hg := hgap' j hj1 hj2
      refine ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩)
  rw [← hl] at key
  exact canonB_of_pairwise _ key.1 (by simpa using key.2)

/-- info: 'Leangrep.RegexSyntax.Hir.canonB_negate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms canonB_negate

/-- With the pair, the result is sorted and disjoint but not always canonical (run: 31 of 20,000). -/
theorem sortedU_negate (a : IntervalSet ClassUnicodeRange) (ha : CanonU a.ranges) : SortedU a.negate.ranges := by
  have k := negU_key a ha 0 (by omega) (by omega)
  exact sortedU_of_pairwise _ k.1 k.2

/-- info: 'Leangrep.RegexSyntax.Hir.sortedU_negate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sortedU_negate

theorem canonU_negate_of_no_gapPair (a : IntervalSet ClassUnicodeRange) (ha : CanonU a.ranges) (hg : ¬ GapPair a.ranges) :
    CanonU a.negate.ranges := by
  have k := negU_key a ha 1 (Nat.le_refl _) (fun _ => hg)
  exact canonU_of_pairwise _ k.1 k.2

/-- info: 'Leangrep.RegexSyntax.Hir.canonU_negate_of_no_gapPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms canonU_negate_of_no_gapPair


/-! ### `canonicalize` and `new` (P13.33)

The port sorts with `Array.mergeSort` (A-27), which has `Array.mergeSort_perm`/`Array.mem_mergeSort` and `Array.pairwise_mergeSort`.
The proof is generic in the range type (`PushView`). The first branch (`isCanonical`) is `canonG_of_isCanonical`. In the second,
the sorted list is ordered by start (`sle_iff`, `sle_trans`, `sle_total`), and the fold `canonStep` over it keeps the output
canonical, with the members of the ranges folded so far (`canonStep_spec`, `canonFold_spec`); `canonicalize_spec` puts them
together and the eight statements are its two views. -/

section CanonicalizeProof
set_option linter.unusedSectionVars false
variable {I B : Type} [Interval I B] [Bound B] [BEq I] [Inhabited I]

/-- A range of a valid array is valid. -/
theorem valid_of_mem (V : PushView I) (rs : Array I) (hv : ∀ k, k < rs.size → V.st rs[k]! ≤ V.en rs[k]!)
    (r : I) (hr : r ∈ rs.toList) : V.st r ≤ V.en r := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
  have hi' : i < rs.size := by simpa using hi
  have := hv i hi'
  rw [getB rs i hi'] at this
  simpa using this

/-- `MemG` as membership in the list of ranges. -/
theorem memG_iff_mem (V : PushView I) (rs : Array I) (x : Nat) :
    MemG V rs x ↔ ∃ r, r ∈ rs.toList ∧ V.st r ≤ x ∧ x ≤ V.en r := by
  constructor
  · rintro ⟨k, hk, h⟩
    rw [getB rs k hk] at h
    exact ⟨rs[k], by simp, h⟩
  · rintro ⟨r, hr, h⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    have hi' : i < rs.size := by simpa using hi
    refine ⟨i, hi', ?_⟩
    rw [getB rs i hi']
    simpa using h

/-- `push`ing one range onto an array: the shape. -/
theorem canonG_push_iff (V : PushView I) (a : Array I) (c : I) :
    CanonG V (a.push c) ↔
      CanonG V a ∧ V.st c ≤ V.en c ∧ (0 < a.size → V.en a[a.size - 1]! + 1 < V.st c) := by
  constructor
  · intro h
    refine ⟨⟨fun k hk => ?_, fun k hk => ?_⟩, ?_, fun ha => ?_⟩
    · have := h.1 k (by simp; omega)
      rwa [push_get_lt _ _ _ hk] at this
    · have := h.2 k (by simp; omega)
      rwa [push_get_lt _ _ _ (by omega), push_get_lt _ _ _ hk] at this
    · have := h.1 a.size (by simp)
      rwa [push_get_eq] at this
    · have := h.2 (a.size - 1) (by simp; omega)
      have e : a.size - 1 + 1 = a.size := by omega
      rw [e, push_get_lt _ _ _ (by omega), push_get_eq] at this
      exact this
  · rintro ⟨h, hc, hg⟩
    constructor
    · intro k hk
      simp only [Array.size_push] at hk
      rcases Nat.lt_or_ge k a.size with h1 | h1
      · rw [push_get_lt _ _ _ h1]; exact h.1 k h1
      · have : k = a.size := by omega
        subst this; rw [push_get_eq]; exact hc
    · intro k hk
      simp only [Array.size_push] at hk
      rcases Nat.lt_or_ge (k + 1) a.size with h1 | h1
      · rw [push_get_lt _ _ _ (by omega), push_get_lt _ _ _ h1]; exact h.2 k h1
      · have : k + 1 = a.size := by omega
        rw [push_get_lt _ _ _ (by omega), this, push_get_eq]
        have := hg (by omega)
        have e : a.size - 1 = k := by omega
        rw [e] at this; exact this

/-- `push`ing one range onto an array: the members. -/
theorem memG_snoc (V : PushView I) (a : Array I) (c : I) (x : Nat) :
    MemG V (a.push c) x ↔ MemG V a x ∨ (V.st c ≤ x ∧ x ≤ V.en c) := by
  unfold MemG
  constructor
  · rintro ⟨k, hk, h⟩
    simp only [Array.size_push] at hk
    rcases Nat.lt_or_ge k a.size with h1 | h1
    · rw [push_get_lt _ _ _ h1] at h; exact Or.inl ⟨k, h1, h⟩
    · have : k = a.size := by omega
      subst this; rw [push_get_eq] at h; exact Or.inr h
  · rintro (⟨k, hk, h⟩ | h)
    · exact ⟨k, by simp; omega, by rw [push_get_lt _ _ _ hk]; exact h⟩
    · exact ⟨a.size, by simp, by rw [push_get_eq]; exact h⟩

/-- The first branch of `canonicalize`: a valid array that `isCanonical` accepts is canonical. -/
theorem canonG_of_isCanonical (V : PushView I) (rs : Array I)
    (hv : ∀ k, k < rs.size → V.st rs[k]! ≤ V.en rs[k]!) (h : IntervalSet.isCanonical rs = true) :
    CanonG V rs := by
  refine ⟨hv, fun k hk => ?_⟩
  unfold IntervalSet.isCanonical at h
  rw [List.all_eq_true] at h
  have h' := h k (List.mem_range.mpr (by omega))
  rw [Bool.and_eq_true] at h'
  obtain ⟨h1, h2⟩ := h'
  have hlt := (V.lt_iff _ _).mp h1
  have hnc : ¬ (max (V.st rs[k]!) (V.st rs[k + 1]!) ≤ min (V.en rs[k]!) (V.en rs[k + 1]!) + 1) := by
    intro hc
    obtain ⟨r, hr, _⟩ := V.union_some _ _ hc (hv k (by omega)) (hv (k + 1) hk)
    have hcont : Interval.isContiguous rs[k]! rs[k + 1]! = true := by
      refine Classical.byContradiction fun hn => ?_
      have hf : Interval.isContiguous rs[k]! rs[k + 1]! = false := by simpa using hn
      simp [Interval.union, hf] at hr
    simp [hcont] at h2
  have := hv k (by omega)
  have := hv (k + 1) hk
  omega

/-- The sort's order on the naturals the view gives: by start, then by end. -/
theorem sle_iff (V : PushView I) (a b : I) :
    (!Interval.lt b a) = true ↔ V.st a < V.st b ∨ (V.st a = V.st b ∧ V.en a ≤ V.en b) := by
  have h := V.lt_iff b a
  cases hl : Interval.lt b a
  · rw [hl] at h
    have : ¬ (V.st b < V.st a ∨ (V.st b = V.st a ∧ V.en b < V.en a)) := fun hh => by
      simpa using h.mpr hh
    simp only [Bool.not_false, true_iff]
    omega
  · rw [hl] at h
    have := h.mp rfl
    simp only [Bool.not_true, Bool.false_eq_true, false_iff]
    omega

theorem sle_trans (V : PushView I) :
    ∀ a b c : I, (!Interval.lt b a) = true → (!Interval.lt c b) = true → (!Interval.lt c a) = true := by
  intro a b c h1 h2
  rw [sle_iff V] at h1 h2 ⊢
  omega

theorem sle_total (V : PushView I) : ∀ a b : I, ((!Interval.lt b a) || (!Interval.lt a b)) = true := by
  intro a b
  rw [Bool.or_eq_true, sle_iff V, sle_iff V]
  omega

/-- One round of the fold of `canonicalize`, as a function. -/
def canonStep (out : Array I) (r : I) : Array I :=
  match out.back? >>= (Interval.union · r) with
  | some u => out.pop.push u
  | none => out.push r

/-- One round: `out` stays canonical and gains the members of `r`; the start of its last range stays at
or below `r`'s. -/
theorem canonStep_spec (V : PushView I) (out : Array I) (r : I) (ho : CanonG V out)
    (hr : V.st r ≤ V.en r) (hle : 0 < out.size → V.st out[out.size - 1]! ≤ V.st r) :
    CanonG V (canonStep out r) ∧
    (∀ x, MemG V (canonStep out r) x ↔ MemG V out x ∨ (V.st r ≤ x ∧ x ≤ V.en r)) ∧
    (0 < (canonStep out r).size → V.st (canonStep out r)[(canonStep out r).size - 1]! ≤ V.st r) := by
  rcases Nat.eq_zero_or_pos out.size with h0 | hpos
  · have e : out = #[] := Array.size_eq_zero_iff.mp h0
    subst e
    have e2 : canonStep (#[] : Array I) r = (#[] : Array I).push r := by simp [canonStep]
    have h0' : ∀ x, MemG V (#[] : Array I) x ↔ False := fun x =>
      ⟨fun ⟨k, hk, _⟩ => by simp at hk, False.elim⟩
    rw [e2]
    refine ⟨(canonG_push_iff V _ r).mpr ⟨ho, hr, fun h => by simp at h⟩, fun x => ?_, fun _ => ?_⟩
    · rw [memG_snoc, h0' x, false_or]
    · have e : ((#[] : Array I).push r).size - 1 = (#[] : Array I).size := by simp
      rw [e, push_get_eq]; exact Nat.le_refl _
  · obtain ⟨a, lst, rfl⟩ : ∃ a lst, out = a.push lst :=
      ⟨out.pop, out.back!, Array.eq_push_pop_back!_of_size_ne_zero (by omega)⟩
    obtain ⟨hA, hl, hg⟩ := (canonG_push_iff V a lst).mp ho
    have hsz : (a.push lst).size - 1 = a.size := by simp
    have hlast : (a.push lst)[(a.push lst).size - 1]! = lst := by rw [hsz, push_get_eq]
    have hle' := hle (by simp)
    rw [hlast] at hle'
    cases hu : Interval.union lst r with
    | none =>
      have e1 : canonStep (a.push lst) r = (a.push lst).push r := by simp [canonStep, hu]
      have hnc : ¬ (max (V.st lst) (V.st r) ≤ min (V.en lst) (V.en r) + 1) := by
        intro hc
        obtain ⟨u, hu', _⟩ := V.union_some _ _ hc hl hr
        rw [hu] at hu'; cases hu'
      rw [e1]
      have hgap : V.en lst + 1 < V.st r := by omega
      refine ⟨(canonG_push_iff V _ r).mpr ⟨ho, hr, fun _ => by rw [hlast]; exact hgap⟩, ?_, ?_⟩
      · intro x; exact memG_snoc V _ r x
      · intro _
        have e : ((a.push lst).push r).size - 1 = (a.push lst).size := by simp
        rw [e, push_get_eq]; exact Nat.le_refl _
    | some u =>
      have e1 : canonStep (a.push lst) r = a.push u := by simp [canonStep, hu]
      have hc : max (V.st lst) (V.st r) ≤ min (V.en lst) (V.en r) + 1 := by
        refine Classical.byContradiction fun hc => ?_
        have := V.union_none _ _ hc
        rw [hu] at this; cases this
      obtain ⟨u', hu', hu1, hu2⟩ := V.union_some _ _ hc hl hr
      have hueq : u = u' := Option.some.inj (hu.symm.trans hu')
      rw [← hueq] at hu1 hu2
      rw [e1]
      have hgap' : 0 < a.size → V.en a[a.size - 1]! + 1 < V.st u := fun h => by
        have := hg h; omega
      have hv_u : V.st u ≤ V.en u := by omega
      have hrange : ∀ x, (V.st u ≤ x ∧ x ≤ V.en u) ↔
          ((V.st lst ≤ x ∧ x ≤ V.en lst) ∨ (V.st r ≤ x ∧ x ≤ V.en r)) := by
        intro x; omega
      refine ⟨(canonG_push_iff V a u).mpr ⟨hA, hv_u, hgap'⟩, ?_, ?_⟩
      · intro x
        rw [memG_snoc, memG_snoc, hrange x]
        constructor
        · rintro (h | h | h)
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr h
        · rintro ((h | h) | h)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
      · intro _
        have e : (a.push u).size - 1 = a.size := by simp
        rw [e, push_get_eq]; omega

/-- The fold of `canonicalize` over a list sorted by start. -/
theorem canonFold_spec (V : PushView I) : ∀ (l : List I) (out : Array I),
    CanonG V out → (∀ r, r ∈ l → V.st r ≤ V.en r) → l.Pairwise (fun a b => V.st a ≤ V.st b) →
    (∀ r, r ∈ l → 0 < out.size → V.st out[out.size - 1]! ≤ V.st r) →
    CanonG V (l.foldl canonStep out) ∧
      ∀ x, MemG V (l.foldl canonStep out) x ↔
        MemG V out x ∨ ∃ r, r ∈ l ∧ V.st r ≤ x ∧ x ≤ V.en r := by
  intro l
  induction l with
  | nil =>
    intro out ho _ _ _
    refine ⟨ho, fun x => ?_⟩
    simp
  | cons r t ih =>
    intro out ho hv hp hl
    rw [List.pairwise_cons] at hp
    have hr := hv r (by simp)
    obtain ⟨s1, s2, s3⟩ := canonStep_spec V out r ho hr (hl r (by simp))
    obtain ⟨i1, i2⟩ := ih (canonStep out r) s1 (fun r' h => hv r' (by simp [h])) hp.2
      (fun r' h hpos => Nat.le_trans (s3 hpos) (hp.1 r' h))
    refine ⟨i1, fun x => ?_⟩
    simp only [List.foldl_cons]
    rw [i2 x, s2 x]
    constructor
    · rintro ((h | h) | ⟨r', hr', h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨r, by simp, h⟩
      · exact Or.inr ⟨r', by simp [hr'], h⟩
    · rintro (h | ⟨r', hr', h⟩)
      · exact Or.inl (Or.inl h)
      · rcases List.mem_cons.mp hr' with rfl | hr''
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨r', hr'', h⟩

/-- `canonicalize` of a valid array is canonical and has the same members (generic in the range type). -/
theorem canonicalize_spec (V : PushView I) (rs : Array I)
    (hv : ∀ k, k < rs.size → V.st rs[k]! ≤ V.en rs[k]!) :
    CanonG V (IntervalSet.canonicalize rs) ∧
      ∀ x, MemG V (IntervalSet.canonicalize rs) x ↔ MemG V rs x := by
  by_cases h : IntervalSet.isCanonical rs = true
  · have e : IntervalSet.canonicalize rs = rs := by simp [IntervalSet.canonicalize, h]
    rw [e]
    exact ⟨canonG_of_isCanonical V rs hv h, fun x => Iff.rfl⟩
  · have e : IntervalSet.canonicalize rs =
        ((rs.mergeSort fun a b => !Interval.lt b a).toList).foldl canonStep #[] := by
      simp only [IntervalSet.canonicalize, h, Bool.false_eq_true, ↓reduceIte]
      rw [← Array.foldl_toList]
      rfl
    rw [e]
    have hmem : ∀ r, r ∈ (rs.mergeSort fun a b => !Interval.lt b a).toList ↔ r ∈ rs.toList := by
      intro r; simp
    have hvs : ∀ r, r ∈ (rs.mergeSort fun a b => !Interval.lt b a).toList → V.st r ≤ V.en r :=
      fun r hr => valid_of_mem V rs hv r ((hmem r).mp hr)
    have hp := Array.pairwise_mergeSort (le := fun a b => !Interval.lt b a) (sle_trans V)
      (sle_total V) (xs := rs)
    have hp' : (rs.mergeSort fun a b => !Interval.lt b a).toList.Pairwise
        (fun a b => V.st a ≤ V.st b) :=
      List.Pairwise.imp (fun {a b} h => by have := (sle_iff V a b).mp h; omega) hp
    obtain ⟨k1, k2⟩ := canonFold_spec V _ #[]
      ⟨fun k hk => by simp at hk, fun k hk => by simp at hk⟩ hvs hp' (fun r _ h => by simp at h)
    refine ⟨k1, fun x => ?_⟩
    rw [k2 x, memG_iff_mem V rs x]
    constructor
    · rintro (⟨k, hk, _⟩ | ⟨r, hr, h⟩)
      · simp at hk
      · exact ⟨r, (hmem r).mp hr, h⟩
    · rintro ⟨r, hr, h⟩
      exact Or.inr ⟨r, (hmem r).mpr hr, h⟩

end CanonicalizeProof

theorem canonB_canonicalize (rs : Array ClassBytesRange) (h : ValidB rs) :
    CanonB (IntervalSet.canonicalize rs) := by
  have hv : ∀ k, k < rs.size → viewB.st rs[k]! ≤ viewB.en rs[k]! := fun k hk =>
    UInt8.le_iff_toNat_le.mp ((validB_iff rs).mp h k hk)
  exact (canonG_B _).mp (canonicalize_spec viewB rs hv).1

/-- info: 'Leangrep.RegexSyntax.Hir.canonB_canonicalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms canonB_canonicalize

theorem memB_canonicalize (rs : Array ClassBytesRange) (h : ValidB rs) (x : UInt8) :
    MemB (IntervalSet.canonicalize rs) x ↔ MemB rs x := by
  have hv : ∀ k, k < rs.size → viewB.st rs[k]! ≤ viewB.en rs[k]! := fun k hk =>
    UInt8.le_iff_toNat_le.mp ((validB_iff rs).mp h k hk)
  have := (canonicalize_spec viewB rs hv).2 x.toNat
  rw [memG_B, memG_B] at this
  exact this

/-- info: 'Leangrep.RegexSyntax.Hir.memB_canonicalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms memB_canonicalize

theorem canonB_new (rs : Array ClassBytesRange) (h : ValidB rs) : CanonB (IntervalSet.new rs).ranges := by
  exact canonB_canonicalize rs h

/-- info: 'Leangrep.RegexSyntax.Hir.canonB_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms canonB_new

theorem memB_new (rs : Array ClassBytesRange) (h : ValidB rs) (x : UInt8) :
    MemB (IntervalSet.new rs).ranges x ↔ MemB rs x := by
  exact memB_canonicalize rs h x

/-- info: 'Leangrep.RegexSyntax.Hir.memB_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms memB_new

theorem canonU_canonicalize (rs : Array ClassUnicodeRange) (h : ValidU rs) :
    CanonU (IntervalSet.canonicalize rs) := by
  have hv : ∀ k, k < rs.size → viewU.st rs[k]! ≤ viewU.en rs[k]! := fun k hk =>
    (char_le_iff _ _).mp ((validU_iff rs).mp h k hk)
  exact (canonG_U _).mp (canonicalize_spec viewU rs hv).1

/-- info: 'Leangrep.RegexSyntax.Hir.canonU_canonicalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms canonU_canonicalize

theorem memU_canonicalize (rs : Array ClassUnicodeRange) (h : ValidU rs) (x : Char) :
    MemU (IntervalSet.canonicalize rs) x ↔ MemU rs x := by
  have hv : ∀ k, k < rs.size → viewU.st rs[k]! ≤ viewU.en rs[k]! := fun k hk =>
    (char_le_iff _ _).mp ((validU_iff rs).mp h k hk)
  have := (canonicalize_spec viewU rs hv).2 x.toNat
  rw [memG_U, memG_U] at this
  exact this

/-- info: 'Leangrep.RegexSyntax.Hir.memU_canonicalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms memU_canonicalize

theorem canonU_new (rs : Array ClassUnicodeRange) (h : ValidU rs) : CanonU (IntervalSet.new rs).ranges := by
  exact canonU_canonicalize rs h

/-- info: 'Leangrep.RegexSyntax.Hir.canonU_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms canonU_new

theorem memU_new (rs : Array ClassUnicodeRange) (h : ValidU rs) (x : Char) :
    MemU (IntervalSet.new rs).ranges x ↔ MemU rs x := by
  exact memU_canonicalize rs h x

/-- info: 'Leangrep.RegexSyntax.Hir.memU_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms memU_new

theorem memB_append (a b : Array ClassBytesRange) (x : UInt8) : MemB (a ++ b) x ↔ MemB a x ∨ MemB b x := by
  unfold MemB
  simp only [Array.toList_append, List.mem_append]
  constructor
  · rintro ⟨r, hr | hr, h⟩
    · exact Or.inl ⟨r, hr, h⟩
    · exact Or.inr ⟨r, hr, h⟩
  · rintro (⟨r, hr, h⟩ | ⟨r, hr, h⟩)
    · exact ⟨r, Or.inl hr, h⟩
    · exact ⟨r, Or.inr hr, h⟩

theorem validB_append (a b : Array ClassBytesRange) (ha : ValidB a) (hb : ValidB b) : ValidB (a ++ b) := by
  intro r hr
  simp only [Array.toList_append, List.mem_append] at hr
  rcases hr with hr | hr
  · exact ha r hr
  · exact hb r hr

theorem not_memB_of_isEmpty (b : Array ClassBytesRange) (h : b.isEmpty = true) (x : UInt8) : ¬ MemB b x := by
  rintro ⟨r, hr, _⟩
  have hs : b.size = 0 := by simpa [Array.isEmpty] using h
  have : b.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hs)
  rw [this] at hr
  simp at hr

theorem memU_append (a b : Array ClassUnicodeRange) (x : Char) : MemU (a ++ b) x ↔ MemU a x ∨ MemU b x := by
  unfold MemU
  simp only [Array.toList_append, List.mem_append]
  constructor
  · rintro ⟨r, hr | hr, h⟩
    · exact Or.inl ⟨r, hr, h⟩
    · exact Or.inr ⟨r, hr, h⟩
  · rintro (⟨r, hr, h⟩ | ⟨r, hr, h⟩)
    · exact ⟨r, Or.inl hr, h⟩
    · exact ⟨r, Or.inr hr, h⟩

theorem validU_append (a b : Array ClassUnicodeRange) (ha : ValidU a) (hb : ValidU b) : ValidU (a ++ b) := by
  intro r hr
  simp only [Array.toList_append, List.mem_append] at hr
  rcases hr with hr | hr
  · exact ha r hr
  · exact hb r hr

theorem not_memU_of_isEmpty (b : Array ClassUnicodeRange) (h : b.isEmpty = true) (x : Char) : ¬ MemU b x := by
  rintro ⟨r, hr, _⟩
  have hs : b.size = 0 := by simpa [Array.isEmpty] using h
  have : b.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hs)
  rw [this] at hr
  simp at hr

theorem memB_union (a b : IntervalSet ClassBytesRange) (ha : ValidB a.ranges) (hb : ValidB b.ranges) (x : UInt8) :
    MemB (a.union b).ranges x ↔ MemB a.ranges x ∨ MemB b.ranges x := by
  unfold IntervalSet.union
  split
  · rename_i h
    simp only [Bool.or_eq_true] at h
    constructor
    · exact Or.inl
    · rintro (h1 | h2)
      · exact h1
      · rcases h with h | h
        · exact absurd h2 (not_memB_of_isEmpty _ h x)
        · rw [eq_of_beq h]; exact h2
  · show MemB (IntervalSet.canonicalize (a.ranges ++ b.ranges)) x ↔ _
    rw [memB_canonicalize _ (validB_append _ _ ha hb), memB_append]

/-- info: 'Leangrep.RegexSyntax.Hir.memB_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms memB_union

theorem canonB_union (a b : IntervalSet ClassBytesRange) (ha : CanonB a.ranges) (hb : CanonB b.ranges) :
    CanonB (a.union b).ranges := by
  unfold IntervalSet.union
  split
  · exact ha
  · exact canonB_canonicalize _ (validB_append _ _ ha.1 hb.1)

/-- info: 'Leangrep.RegexSyntax.Hir.canonB_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms canonB_union

theorem memU_union (a b : IntervalSet ClassUnicodeRange) (ha : ValidU a.ranges) (hb : ValidU b.ranges) (x : Char) :
    MemU (a.union b).ranges x ↔ MemU a.ranges x ∨ MemU b.ranges x := by
  unfold IntervalSet.union
  split
  · rename_i h
    simp only [Bool.or_eq_true] at h
    constructor
    · exact Or.inl
    · rintro (h1 | h2)
      · exact h1
      · rcases h with h | h
        · exact absurd h2 (not_memU_of_isEmpty _ h x)
        · rw [eq_of_beq h]; exact h2
  · show MemU (IntervalSet.canonicalize (a.ranges ++ b.ranges)) x ↔ _
    rw [memU_canonicalize _ (validU_append _ _ ha hb), memU_append]

/-- info: 'Leangrep.RegexSyntax.Hir.memU_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms memU_union

theorem canonU_union (a b : IntervalSet ClassUnicodeRange) (ha : CanonU a.ranges) (hb : CanonU b.ranges) :
    CanonU (a.union b).ranges := by
  unfold IntervalSet.union
  split
  · exact ha
  · exact canonU_canonicalize _ (validU_append _ _ ha.1 hb.1)

/-- info: 'Leangrep.RegexSyntax.Hir.canonU_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms canonU_union

/-! ### `caseFoldSimple` (bytes) -/

/-- The other ASCII case of a letter. -/
def swapCase (x : UInt8) : Option UInt8 :=
  if 65 ≤ x ∧ x ≤ 90 then some (x + 32) else if 97 ≤ x ∧ x ≤ 122 then some (x - 32) else none

/-- What `folded = true` promises: the set is closed under ASCII case. -/
def FoldedOk (s : IntervalSet ClassBytesRange) : Prop :=
  s.folded = true → ∀ x y, MemB s.ranges x → swapCase x = some y → MemB s.ranges y

/-- `swapCase` is its own inverse. -/
theorem swapCase_inv (x y : UInt8) (h : swapCase x = some y) : swapCase y = some x := by
  unfold swapCase at h ⊢
  simp only [UInt8.le_iff_toNat_le] at h ⊢
  have e32 : (32 : UInt8).toNat = 32 := rfl
  have e65 : (65 : UInt8).toNat = 65 := rfl
  have e90 : (90 : UInt8).toNat = 90 := rfl
  have e97 : (97 : UInt8).toNat = 97 := rfl
  have e122 : (122 : UInt8).toNat = 122 := rfl
  rw [e65, e90] at h ⊢
  rw [e97, e122] at h ⊢
  split at h
  · rename_i h1
    injection h with h
    subst h
    have : (x + 32).toNat = x.toNat + 32 := by rw [UInt8.toNat_add, e32]; omega
    rw [this]
    split
    · omega
    · split
      · congr 1
        apply UInt8.toNat_inj.mp
        rw [UInt8.toNat_sub_of_le _ _ (by rw [UInt8.le_iff_toNat_le]; rw [e32]; omega), this, e32]
        omega
      · omega
  · split at h
    · rename_i h1 h2
      injection h with h
      subst h
      have : (x - 32).toNat = x.toNat - 32 := by
        rw [UInt8.toNat_sub_of_le _ _ (by rw [UInt8.le_iff_toNat_le]; rw [e32]; omega), e32]
      rw [this]
      split
      · congr 1
        apply UInt8.toNat_inj.mp
        rw [UInt8.toNat_add, e32, this]
        omega
      · omega
    · simp at h

theorem memB_push_arr (acc : Array ClassBytesRange) (q : ClassBytesRange) (x : UInt8) :
    MemB (acc.push q) x ↔ MemB acc x ∨ (q.start ≤ x ∧ x ≤ q.end) := by
  unfold MemB
  simp only [Array.toList_push, List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨r, hr | hr, h⟩
    · exact Or.inl ⟨r, hr, h⟩
    · subst hr; exact Or.inr h
  · rintro (⟨r, hr, h⟩ | h)
    · exact ⟨r, Or.inl hr, h⟩
    · exact ⟨q, Or.inr rfl, h⟩

theorem validB_push (acc : Array ClassBytesRange) (q : ClassBytesRange) (hacc : ValidB acc)
    (hq : q.start ≤ q.end) : ValidB (acc.push q) := by
  intro r hr
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hr
  rcases hr with hr | hr
  · exact hacc r hr
  · subst hr; exact hq

theorem toNat_maxB (a b : UInt8) : (max a b).toNat = max a.toNat b.toNat := by
  simp only [max]; split <;> simp_all [UInt8.le_iff_toNat_le] <;> omega

theorem toNat_minB (a b : UInt8) : (min a b).toNat = min a.toNat b.toNat := by
  simp only [min]; split <;> simp_all [UInt8.le_iff_toNat_le] <;> omega

/-- The lower case half of `ClassBytesRange.caseFoldSimple`: when it pushes, the pushed range is valid and
holds exactly the upper case twins of the lower case letters of `r`. -/
theorem cfr_low (r : ClassBytesRange) (hr : r.start ≤ r.end) :
    (!Interval.isIntersectionEmpty (ClassBytesRange.new 'a'.toUInt8 'z'.toUInt8) r) = true →
      (ClassBytesRange.new (max r.start 'a'.toUInt8 - 32) (min r.end 'z'.toUInt8 - 32)).start ≤
        (ClassBytesRange.new (max r.start 'a'.toUInt8 - 32) (min r.end 'z'.toUInt8 - 32)).end ∧
      ∀ x : UInt8, ((ClassBytesRange.new (max r.start 'a'.toUInt8 - 32) (min r.end 'z'.toUInt8 - 32)).start ≤ x ∧
        x ≤ (ClassBytesRange.new (max r.start 'a'.toUInt8 - 32) (min r.end 'z'.toUInt8 - 32)).end) ↔
          (65 ≤ x.toNat ∧ x.toNat ≤ 90 ∧ r.start.toNat ≤ x.toNat + 32 ∧ x.toNat + 32 ≤ r.end.toNat) := by
  intro h
  have hne : ¬ Interval.isIntersectionEmpty (ClassBytesRange.new 'a'.toUInt8 'z'.toUInt8) r = true := by
    simpa using h
  rw [isIntersectionEmpty_B] at hne
  have c97 : ('a'.toUInt8).toNat = 97 := rfl
  have c122 : ('z'.toUInt8).toNat = 122 := rfl
  have e32 : (32 : UInt8).toNat = 32 := rfl
  have n1 : (ClassBytesRange.new 'a'.toUInt8 'z'.toUInt8).start.toNat = 97 := rfl
  have n2 : (ClassBytesRange.new 'a'.toUInt8 'z'.toUInt8).end.toNat = 122 := rfl
  rw [n1, n2] at hne
  have hr' := UInt8.le_iff_toNat_le.mp hr
  have hs : (max r.start 'a'.toUInt8).toNat = max r.start.toNat 97 := by rw [toNat_maxB, c97]
  have he : (min r.end 'z'.toUInt8).toNat = min r.end.toNat 122 := by rw [toNat_minB, c122]
  have hs2 : 32 ≤ (max r.start 'a'.toUInt8).toNat := by rw [hs]; omega
  have he2 : 32 ≤ (min r.end 'z'.toUInt8).toNat := by rw [he]; omega
  have hs3 : (max r.start 'a'.toUInt8 - 32).toNat = max r.start.toNat 97 - 32 := by
    rw [UInt8.toNat_sub_of_le _ _ (by rw [UInt8.le_iff_toNat_le, e32]; exact hs2), hs, e32]
  have he3 : (min r.end 'z'.toUInt8 - 32).toNat = min r.end.toNat 122 - 32 := by
    rw [UInt8.toNat_sub_of_le _ _ (by rw [UInt8.le_iff_toNat_le, e32]; exact he2), he, e32]
  have hle : max r.start.toNat 97 - 32 ≤ min r.end.toNat 122 - 32 := by omega
  have hnew : ClassBytesRange.new (max r.start 'a'.toUInt8 - 32) (min r.end 'z'.toUInt8 - 32) =
      { start := max r.start 'a'.toUInt8 - 32, «end» := min r.end 'z'.toUInt8 - 32 } := by
    unfold ClassBytesRange.new
    have hc : max r.start 'a'.toUInt8 - 32 ≤ min r.end 'z'.toUInt8 - 32 :=
      UInt8.le_iff_toNat_le.mpr (by rw [hs3, he3]; exact hle)
    split
    · rfl
    · rename_i hn; exact absurd hc hn
  rw [hnew]
  simp only [UInt8.le_iff_toNat_le, hs3, he3]
  refine ⟨hle, fun x => ?_⟩
  omega

/-- The upper case half of `ClassBytesRange.caseFoldSimple`: when it pushes, the pushed range is valid and
holds exactly the lower case twins of the upper case letters of `r`. -/
theorem cfr_up (r : ClassBytesRange) (hr : r.start ≤ r.end) :
    (!Interval.isIntersectionEmpty (ClassBytesRange.new 'A'.toUInt8 'Z'.toUInt8) r) = true →
      (ClassBytesRange.new (max r.start 'A'.toUInt8 + 32) (min r.end 'Z'.toUInt8 + 32)).start ≤
        (ClassBytesRange.new (max r.start 'A'.toUInt8 + 32) (min r.end 'Z'.toUInt8 + 32)).end ∧
      ∀ x : UInt8, ((ClassBytesRange.new (max r.start 'A'.toUInt8 + 32) (min r.end 'Z'.toUInt8 + 32)).start ≤ x ∧
        x ≤ (ClassBytesRange.new (max r.start 'A'.toUInt8 + 32) (min r.end 'Z'.toUInt8 + 32)).end) ↔
          (97 ≤ x.toNat ∧ x.toNat ≤ 122 ∧ r.start.toNat + 32 ≤ x.toNat ∧ x.toNat ≤ r.end.toNat + 32) := by
  intro h
  have hne : ¬ Interval.isIntersectionEmpty (ClassBytesRange.new 'A'.toUInt8 'Z'.toUInt8) r = true := by
    simpa using h
  rw [isIntersectionEmpty_B] at hne
  have c65 : ('A'.toUInt8).toNat = 65 := rfl
  have c90 : ('Z'.toUInt8).toNat = 90 := rfl
  have e32 : (32 : UInt8).toNat = 32 := rfl
  have n1 : (ClassBytesRange.new 'A'.toUInt8 'Z'.toUInt8).start.toNat = 65 := rfl
  have n2 : (ClassBytesRange.new 'A'.toUInt8 'Z'.toUInt8).end.toNat = 90 := rfl
  rw [n1, n2] at hne
  have hr' := UInt8.le_iff_toNat_le.mp hr
  have hs : (max r.start 'A'.toUInt8).toNat = max r.start.toNat 65 := by rw [toNat_maxB, c65]
  have he : (min r.end 'Z'.toUInt8).toNat = min r.end.toNat 90 := by rw [toNat_minB, c90]
  have hs3 : (max r.start 'A'.toUInt8 + 32).toNat = max r.start.toNat 65 + 32 := by
    rw [UInt8.toNat_add, hs, e32]; omega
  have he3 : (min r.end 'Z'.toUInt8 + 32).toNat = min r.end.toNat 90 + 32 := by
    rw [UInt8.toNat_add, he, e32]; omega
  have hle : max r.start.toNat 65 + 32 ≤ min r.end.toNat 90 + 32 := by omega
  have hnew : ClassBytesRange.new (max r.start 'A'.toUInt8 + 32) (min r.end 'Z'.toUInt8 + 32) =
      { start := max r.start 'A'.toUInt8 + 32, «end» := min r.end 'Z'.toUInt8 + 32 } := by
    unfold ClassBytesRange.new
    have hc : max r.start 'A'.toUInt8 + 32 ≤ min r.end 'Z'.toUInt8 + 32 :=
      UInt8.le_iff_toNat_le.mpr (by rw [hs3, he3]; exact hle)
    split
    · rfl
    · rename_i hn; exact absurd hc hn
  rw [hnew]
  simp only [UInt8.le_iff_toNat_le, hs3, he3]
  refine ⟨hle, fun x => ?_⟩
  omega

theorem not_up_of_empty (r : ClassBytesRange) (h : ¬ ((!Interval.isIntersectionEmpty
    (ClassBytesRange.new 'A'.toUInt8 'Z'.toUInt8) r) = true)) (x : UInt8) :
    ¬ (97 ≤ x.toNat ∧ x.toNat ≤ 122 ∧ r.start.toNat + 32 ≤ x.toNat ∧ x.toNat ≤ r.end.toNat + 32) := by
  have h' : Interval.isIntersectionEmpty (ClassBytesRange.new 'A'.toUInt8 'Z'.toUInt8) r = true := by
    simpa using h
  rw [isIntersectionEmpty_B] at h'
  have n1 : (ClassBytesRange.new 'A'.toUInt8 'Z'.toUInt8).start.toNat = 65 := rfl
  have n2 : (ClassBytesRange.new 'A'.toUInt8 'Z'.toUInt8).end.toNat = 90 := rfl
  rw [n1, n2] at h'
  omega

theorem not_low_of_empty (r : ClassBytesRange) (h : ¬ ((!Interval.isIntersectionEmpty
    (ClassBytesRange.new 'a'.toUInt8 'z'.toUInt8) r) = true)) (x : UInt8) :
    ¬ (65 ≤ x.toNat ∧ x.toNat ≤ 90 ∧ r.start.toNat ≤ x.toNat + 32 ∧ x.toNat + 32 ≤ r.end.toNat) := by
  have h' : Interval.isIntersectionEmpty (ClassBytesRange.new 'a'.toUInt8 'z'.toUInt8) r = true := by
    simpa using h
  rw [isIntersectionEmpty_B] at h'
  have n1 : (ClassBytesRange.new 'a'.toUInt8 'z'.toUInt8).start.toNat = 97 := rfl
  have n2 : (ClassBytesRange.new 'a'.toUInt8 'z'.toUInt8).end.toNat = 122 := rfl
  rw [n1, n2] at h'
  omega

/-- `y` is the other case of `x` and lies in `[s, e]`, in natural numbers. -/
theorem swap_iff (s e x : UInt8) :
    (∃ y, swapCase x = some y ∧ s ≤ y ∧ y ≤ e) ↔
      (65 ≤ x.toNat ∧ x.toNat ≤ 90 ∧ s.toNat ≤ x.toNat + 32 ∧ x.toNat + 32 ≤ e.toNat) ∨
      (97 ≤ x.toNat ∧ x.toNat ≤ 122 ∧ s.toNat + 32 ≤ x.toNat ∧ x.toNat ≤ e.toNat + 32) := by
  have e32 : (32 : UInt8).toNat = 32 := rfl
  unfold swapCase
  simp only [UInt8.le_iff_toNat_le]
  have e65 : (65 : UInt8).toNat = 65 := rfl
  have e90 : (90 : UInt8).toNat = 90 := rfl
  have e97 : (97 : UInt8).toNat = 97 := rfl
  have e122 : (122 : UInt8).toNat = 122 := rfl
  rw [e65, e90, e97, e122]
  split
  · rename_i h1
    have : (x + 32).toNat = x.toNat + 32 := by rw [UInt8.toNat_add, e32]; omega
    simp only [Option.some.injEq, exists_eq_left', this]
    omega
  · split
    · rename_i h1 h2
      have : (x - 32).toNat = x.toNat - 32 := by
        rw [UInt8.toNat_sub_of_le _ _ (by rw [UInt8.le_iff_toNat_le, e32]; omega), e32]
      simp only [Option.some.injEq, exists_eq_left', this]
      omega
    · simp only [reduceCtorEq, false_and, exists_false, false_iff]
      omega

theorem lowStep (r : ClassBytesRange) (hr : r.start ≤ r.end) (acc : Array ClassBytesRange)
    (hacc : ValidB acc) :
    ValidB (if !Interval.isIntersectionEmpty (ClassBytesRange.new 'a'.toUInt8 'z'.toUInt8) r then
        acc.push (ClassBytesRange.new (max r.start 'a'.toUInt8 - 32) (min r.end 'z'.toUInt8 - 32))
      else acc) ∧ ∀ x : UInt8,
      MemB (if !Interval.isIntersectionEmpty (ClassBytesRange.new 'a'.toUInt8 'z'.toUInt8) r then
        acc.push (ClassBytesRange.new (max r.start 'a'.toUInt8 - 32) (min r.end 'z'.toUInt8 - 32))
      else acc) x ↔ MemB acc x ∨
        (65 ≤ x.toNat ∧ x.toNat ≤ 90 ∧ r.start.toNat ≤ x.toNat + 32 ∧ x.toNat + 32 ≤ r.end.toNat) := by
  by_cases c : (!Interval.isIntersectionEmpty (ClassBytesRange.new 'a'.toUInt8 'z'.toUInt8) r) = true
  · obtain ⟨hv, hm⟩ := cfr_low r hr c
    simp only [c, ite_true]
    refine ⟨validB_push _ _ hacc hv, fun x => ?_⟩
    rw [memB_push_arr, hm x]
  · simp only [c]
    exact ⟨hacc, fun x => by simp [not_low_of_empty r c x]⟩

theorem upStep (r : ClassBytesRange) (hr : r.start ≤ r.end) (acc : Array ClassBytesRange)
    (hacc : ValidB acc) :
    ValidB (if !Interval.isIntersectionEmpty (ClassBytesRange.new 'A'.toUInt8 'Z'.toUInt8) r then
        acc.push (ClassBytesRange.new (max r.start 'A'.toUInt8 + 32) (min r.end 'Z'.toUInt8 + 32))
      else acc) ∧ ∀ x : UInt8,
      MemB (if !Interval.isIntersectionEmpty (ClassBytesRange.new 'A'.toUInt8 'Z'.toUInt8) r then
        acc.push (ClassBytesRange.new (max r.start 'A'.toUInt8 + 32) (min r.end 'Z'.toUInt8 + 32))
      else acc) x ↔ MemB acc x ∨
        (97 ≤ x.toNat ∧ x.toNat ≤ 122 ∧ r.start.toNat + 32 ≤ x.toNat ∧ x.toNat ≤ r.end.toNat + 32) := by
  by_cases c : (!Interval.isIntersectionEmpty (ClassBytesRange.new 'A'.toUInt8 'Z'.toUInt8) r) = true
  · obtain ⟨hv, hm⟩ := cfr_up r hr c
    simp only [c, ite_true]
    refine ⟨validB_push _ _ hacc hv, fun x => ?_⟩
    rw [memB_push_arr, hm x]
  · simp only [c]
    exact ⟨hacc, fun x => by simp [not_up_of_empty r c x]⟩

/-- One call of `ClassBytesRange.caseFoldSimple` on a valid range: the array stays valid, and gains the
members `x` of the other case of a member of `r`. -/
theorem cfr_spec (r : ClassBytesRange) (hr : r.start ≤ r.end) (acc : Array ClassBytesRange)
    (hacc : ValidB acc) :
    ValidB (ClassBytesRange.caseFoldSimple r acc) ∧ ∀ x,
      MemB (ClassBytesRange.caseFoldSimple r acc) x ↔
        MemB acc x ∨ ∃ y, swapCase x = some y ∧ r.start ≤ y ∧ y ≤ r.end := by
  obtain ⟨hv1, hm1⟩ := lowStep r hr acc hacc
  obtain ⟨hv2, hm2⟩ := upStep r hr _ hv1
  refine ⟨hv2, fun x => ?_⟩
  unfold ClassBytesRange.caseFoldSimple
  rw [hm2 x, hm1 x, swap_iff]
  exact or_assoc

/-- The loop of `IntervalSet.caseFoldSimple`, as a fold over the list. -/
theorem cfFold (l : List ClassBytesRange) (hl : ∀ r, r ∈ l → r.start ≤ r.end) :
    ∀ acc : Array ClassBytesRange, ValidB acc →
      ValidB (l.foldl (fun acc r => ClassBytesRange.caseFoldSimple r acc) acc) ∧ ∀ x,
        MemB (l.foldl (fun acc r => ClassBytesRange.caseFoldSimple r acc) acc) x ↔
          MemB acc x ∨ ∃ r, r ∈ l ∧ ∃ y, swapCase x = some y ∧ r.start ≤ y ∧ y ≤ r.end := by
  induction l with
  | nil => intro acc hacc; exact ⟨hacc, fun x => by simp⟩
  | cons r t ih =>
    intro acc hacc
    obtain ⟨hv, hm⟩ := cfr_spec r (hl r (by simp)) acc hacc
    obtain ⟨hv', hm'⟩ := ih (fun q hq => hl q (by simp [hq])) _ hv
    refine ⟨hv', fun x => ?_⟩
    simp only [List.foldl_cons]
    rw [hm' x, hm x]
    constructor
    · rintro ((h | h) | ⟨q, hq, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨r, by simp, h⟩
      · exact Or.inr ⟨q, by simp [hq], h⟩
    · rintro (h | ⟨q, hq, h⟩)
      · exact Or.inl (Or.inl h)
      · simp only [List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨q, hq, h⟩

/-- primary-spec (regex-syntax): a byte class after simple case folding has exactly its members and the bytes whose
other case is a member; the Unicode class is not covered. -/
theorem memB_caseFoldSimple (a : IntervalSet ClassBytesRange) (ha : ValidB a.ranges) (hf : FoldedOk a) (x : UInt8) :
    MemB (a.caseFoldSimple ClassBytesRange.caseFoldSimple).ranges x ↔
      MemB a.ranges x ∨ ∃ y, swapCase x = some y ∧ MemB a.ranges y := by
  unfold IntervalSet.caseFoldSimple
  split
  · rename_i hfd
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨y, hy, hm⟩)
      · exact h
      · exact hf hfd y x hm (swapCase_inv x y hy)
  · obtain ⟨hv, hm⟩ := cfFold a.ranges.toList ha a.ranges ha
    rw [Array.foldl_toList] at hv hm
    show MemB (IntervalSet.canonicalize _) x ↔ _
    rw [memB_canonicalize _ hv x, hm x]
    constructor
    · rintro (h | ⟨r, hr, y, hy, h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨y, hy, r, hr, h1, h2⟩
    · rintro (h | ⟨y, hy, r, hr, h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨r, hr, y, hy, h1, h2⟩

/-- info: 'Leangrep.RegexSyntax.Hir.memB_caseFoldSimple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms memB_caseFoldSimple

/-- primary-spec (regex-syntax): `IntervalSet.new` of valid ranges keeps their members and is canonical, for bytes and
for Unicode: the union of `memB_new`, `canonB_new`, `memU_new` and `canonU_new`. -/
theorem IntervalSet.new_spec :
    (∀ (rs : Array ClassBytesRange), ValidB rs → ∀ (x : UInt8), MemB (IntervalSet.new rs).ranges x ↔ MemB rs x) ∧
    (∀ (rs : Array ClassBytesRange), ValidB rs → CanonB (IntervalSet.new rs).ranges) ∧
    (∀ (rs : Array ClassUnicodeRange), ValidU rs → ∀ (x : Char), MemU (IntervalSet.new rs).ranges x ↔ MemU rs x) ∧
    (∀ (rs : Array ClassUnicodeRange), ValidU rs → CanonU (IntervalSet.new rs).ranges) :=
  ⟨memB_new, canonB_new, memU_new, canonU_new⟩

/-- info: 'Leangrep.RegexSyntax.Hir.IntervalSet.new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IntervalSet.new_spec

/-- primary-spec (regex-syntax): `push` adds exactly the range's members to a canonical set and keeps it canonical, for
bytes and for Unicode: the union of `memB_push`, `canonB_push`, `memU_push` and `canonU_push`. -/
theorem IntervalSet.push_spec :
    (∀ (a : IntervalSet ClassBytesRange), CanonB a.ranges → ∀ (r : ClassBytesRange), r.start ≤ r.end →
      ∀ (x : UInt8), MemB (a.push r).ranges x ↔ MemB a.ranges x ∨ (r.start ≤ x ∧ x ≤ r.end)) ∧
    (∀ (a : IntervalSet ClassBytesRange), CanonB a.ranges → ∀ (r : ClassBytesRange), r.start ≤ r.end →
      CanonB (a.push r).ranges) ∧
    (∀ (a : IntervalSet ClassUnicodeRange), CanonU a.ranges → ∀ (r : ClassUnicodeRange), r.start ≤ r.end →
      ∀ (x : Char), MemU (a.push r).ranges x ↔ MemU a.ranges x ∨ (r.start ≤ x ∧ x ≤ r.end)) ∧
    (∀ (a : IntervalSet ClassUnicodeRange), CanonU a.ranges → ∀ (r : ClassUnicodeRange), r.start ≤ r.end →
      CanonU (a.push r).ranges) :=
  ⟨memB_push, canonB_push, memU_push, canonU_push⟩

/-- info: 'Leangrep.RegexSyntax.Hir.IntervalSet.push_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IntervalSet.push_spec

/-- primary-spec (regex-syntax): `canonicalize` of valid ranges keeps their members and is canonical, for bytes and for
Unicode: the union of `memB_canonicalize`, `canonB_canonicalize`, `memU_canonicalize` and `canonU_canonicalize`. -/
theorem IntervalSet.canonicalize_spec :
    (∀ (rs : Array ClassBytesRange), ValidB rs → ∀ (x : UInt8), MemB (IntervalSet.canonicalize rs) x ↔ MemB rs x) ∧
    (∀ (rs : Array ClassBytesRange), ValidB rs → CanonB (IntervalSet.canonicalize rs)) ∧
    (∀ (rs : Array ClassUnicodeRange), ValidU rs → ∀ (x : Char), MemU (IntervalSet.canonicalize rs) x ↔ MemU rs x) ∧
    (∀ (rs : Array ClassUnicodeRange), ValidU rs → CanonU (IntervalSet.canonicalize rs)) :=
  ⟨memB_canonicalize, canonB_canonicalize, memU_canonicalize, canonU_canonicalize⟩

/-- info: 'Leangrep.RegexSyntax.Hir.IntervalSet.canonicalize_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IntervalSet.canonicalize_spec

/-- primary-spec (regex-syntax): `union` has the members of either set (valid inputs) and is canonical (canonical
inputs), for bytes and for Unicode: the union of `memB_union`, `canonB_union`, `memU_union` and `canonU_union`. -/
theorem IntervalSet.union_spec :
    (∀ (a b : IntervalSet ClassBytesRange), ValidB a.ranges → ValidB b.ranges → ∀ (x : UInt8),
      MemB (a.union b).ranges x ↔ MemB a.ranges x ∨ MemB b.ranges x) ∧
    (∀ (a b : IntervalSet ClassBytesRange), CanonB a.ranges → CanonB b.ranges → CanonB (a.union b).ranges) ∧
    (∀ (a b : IntervalSet ClassUnicodeRange), ValidU a.ranges → ValidU b.ranges → ∀ (x : Char),
      MemU (a.union b).ranges x ↔ MemU a.ranges x ∨ MemU b.ranges x) ∧
    (∀ (a b : IntervalSet ClassUnicodeRange), CanonU a.ranges → CanonU b.ranges → CanonU (a.union b).ranges) :=
  ⟨memB_union, canonB_union, memU_union, canonU_union⟩

/-- info: 'Leangrep.RegexSyntax.Hir.IntervalSet.union_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IntervalSet.union_spec

/-- primary-spec (regex-syntax): `intersect` has the members of both sets (sorted inputs) and is canonical (canonical
inputs), for bytes and for Unicode: the union of `memB_intersect`, `canonB_intersect`, `memU_intersect` and
`canonU_intersect`. -/
theorem IntervalSet.intersect_spec :
    (∀ (a b : IntervalSet ClassBytesRange), SortedB a.ranges → SortedB b.ranges → ∀ (x : UInt8),
      MemB (a.intersect b).ranges x ↔ MemB a.ranges x ∧ MemB b.ranges x) ∧
    (∀ (a b : IntervalSet ClassBytesRange), CanonB a.ranges → CanonB b.ranges → CanonB (a.intersect b).ranges) ∧
    (∀ (a b : IntervalSet ClassUnicodeRange), SortedU a.ranges → SortedU b.ranges → ∀ (x : Char),
      MemU (a.intersect b).ranges x ↔ MemU a.ranges x ∧ MemU b.ranges x) ∧
    (∀ (a b : IntervalSet ClassUnicodeRange), CanonU a.ranges → CanonU b.ranges → CanonU (a.intersect b).ranges) :=
  ⟨memB_intersect, canonB_intersect, memU_intersect, canonU_intersect⟩

/-- info: 'Leangrep.RegexSyntax.Hir.IntervalSet.intersect_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IntervalSet.intersect_spec

/-- primary-spec (regex-syntax): `difference` has the members of the first set that are not in the second (sorted
inputs) and is canonical (canonical inputs), for bytes and for Unicode: the union of `memB_difference`,
`canonB_difference`, `memU_difference` and `canonU_difference`. -/
theorem IntervalSet.difference_spec :
    (∀ (a b : IntervalSet ClassBytesRange), SortedB a.ranges → SortedB b.ranges → ∀ (x : UInt8),
      MemB (a.difference b).ranges x ↔ MemB a.ranges x ∧ ¬ MemB b.ranges x) ∧
    (∀ (a b : IntervalSet ClassBytesRange), CanonB a.ranges → CanonB b.ranges → CanonB (a.difference b).ranges) ∧
    (∀ (a b : IntervalSet ClassUnicodeRange), SortedU a.ranges → SortedU b.ranges → ∀ (x : Char),
      MemU (a.difference b).ranges x ↔ MemU a.ranges x ∧ ¬ MemU b.ranges x) ∧
    (∀ (a b : IntervalSet ClassUnicodeRange), CanonU a.ranges → CanonU b.ranges → CanonU (a.difference b).ranges) :=
  ⟨memB_difference, canonB_difference, memU_difference, canonU_difference⟩

/-- info: 'Leangrep.RegexSyntax.Hir.IntervalSet.difference_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IntervalSet.difference_spec

/-- primary-spec (regex-syntax): `negate` of a canonical set has exactly the non-members (for Unicode also U+D7FF and
U+E000 when the set has a gap pair), is canonical for bytes, sorted for Unicode, and canonical for Unicode when there is
no gap pair: the union of `memB_negate`, `canonB_negate`, `memU_negate`, `sortedU_negate` and
`canonU_negate_of_no_gapPair`. -/
theorem IntervalSet.negate_spec :
    (∀ (a : IntervalSet ClassBytesRange), CanonB a.ranges → ∀ (x : UInt8),
      MemB a.negate.ranges x ↔ ¬ MemB a.ranges x) ∧
    (∀ (a : IntervalSet ClassBytesRange), CanonB a.ranges → CanonB a.negate.ranges) ∧
    (∀ (a : IntervalSet ClassUnicodeRange), CanonU a.ranges → ∀ (x : Char),
      MemU a.negate.ranges x ↔
        ¬ MemU a.ranges x ∨ (GapPair a.ranges ∧ (x.toNat = 0xD7FF ∨ x.toNat = 0xE000))) ∧
    (∀ (a : IntervalSet ClassUnicodeRange), CanonU a.ranges → SortedU a.negate.ranges) ∧
    (∀ (a : IntervalSet ClassUnicodeRange), CanonU a.ranges → ¬ GapPair a.ranges → CanonU a.negate.ranges) :=
  ⟨memB_negate, canonB_negate, memU_negate, sortedU_negate, canonU_negate_of_no_gapPair⟩

/-- info: 'Leangrep.RegexSyntax.Hir.IntervalSet.negate_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IntervalSet.negate_spec

end Leangrep.RegexSyntax.Hir
