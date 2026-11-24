import Leangrep.RegexSyntax.Hir
import LeangrepProofs.Basic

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
`LawfulBEq` instances of the two range types, and for one pair of byte ranges `create_B`,
`isContiguous_B`, `isIntersectionEmpty_B`, `union_B_none`, `union_B_some`, `intersect_B_none`, `intersect_B_some` and the five
cases of `difference_B_*`.
-/
namespace Leangrep.RegexSyntax.Hir

def MemB (rs : Array ClassBytesRange) (x : UInt8) : Prop := ∃ r, r ∈ rs.toList ∧ r.start ≤ x ∧ x ≤ r.end
def MemU (rs : Array ClassUnicodeRange) (x : Char) : Prop := ∃ r, r ∈ rs.toList ∧ r.start ≤ x ∧ x ≤ r.end

/-- Every range has its bounds in order. `ClassBytesRange.new` gives this; a structure literal need not. -/
def ValidB (rs : Array ClassBytesRange) : Prop := ∀ r, r ∈ rs.toList → r.start ≤ r.end
/-- Sorted and disjoint (adjacent ranges allowed). -/
def SortedB (rs : Array ClassBytesRange) : Prop :=
  ValidB rs ∧ ∀ k, k + 1 < rs.size → rs[k]!.end < rs[k + 1]!.start
/-- Rust's canonical form: sorted, disjoint, and no two ranges adjacent. -/
def CanonB (rs : Array ClassBytesRange) : Prop :=
  ValidB rs ∧ ∀ k, k + 1 < rs.size → rs[k]!.end.toNat + 1 < rs[k + 1]!.start.toNat

def ValidU (rs : Array ClassUnicodeRange) : Prop := ∀ r, r ∈ rs.toList → r.start ≤ r.end
def SortedU (rs : Array ClassUnicodeRange) : Prop :=
  ValidU rs ∧ ∀ k, k + 1 < rs.size → rs[k]!.end < rs[k + 1]!.start
/-- Canonical as Rust means it: not adjacent as `u32`s. `..D7FF` and `E000..` are adjacent scalar
values but not adjacent `u32`s, so they stay two ranges. -/
def CanonU (rs : Array ClassUnicodeRange) : Prop :=
  ValidU rs ∧ ∀ k, k + 1 < rs.size → rs[k]!.end.toNat + 1 < rs[k + 1]!.start.toNat
/-- A range ending at U+D7FF directly followed by one starting at U+E000. -/
def GapPair (rs : Array ClassUnicodeRange) : Prop :=
  ∃ k, k + 1 < rs.size ∧ rs[k]!.end.toNat = 0xD7FF ∧ rs[k + 1]!.start.toNat = 0xE000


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

end Leangrep.RegexSyntax.Hir
