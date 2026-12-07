import CODE.Leangrep.RegexAutomata.Nfa.Thompson.Nfa
import CODE.Leangrep.RegexAutomata.Util.Prefilter
import CODE.Leangrep.RegexAutomata.Util.Search
import PROOF.LeangrepProofs.RegexSyntax.Hir
import SPEC.LeangrepSpec.Defs.RegexAutomata.Nfa.Thompson.Nfa

/-!
# The NFA's semantics (PLAN.md P20.13)

P20.4 created this module early with `Input.Valid` alone, because `Meta.RegexInfo.isImpossible_spec`
takes it; P20.13 added its other definitions here, in the printed order: `State.succs`, `NFA.WF`
(what the search engines need of a compiled NFA), the semantics of a thread's moves (`NFA.Step`,
`NFA.Path`, `NFA.AcceptsFrom`), what a search matches (`NFA.InputMatch`, `NFA.StartsAnchored`,
`NFA.HalfSpec`), and `PrefilterSkips` and `NFA.Starts`, which the search tasks use. The builder's
semantics is in `Builder.lean` and the compiler's fragment lemmas are in `Compiler.lean`.

Structure after lean-regex (`reference/lean-regex`, commit `b268c97`, Apache-2.0):
`correctness/RegexCorrectness/NFA/Semantics/Path.lean` (`NFA.Step`, `NFA.Path`: one relation for a
move and its reflexive-transitive closure). Nothing is copied: that NFA has no byte ranges, sparse
states, look-around matchers or several patterns, and its library needs Mathlib (D-020).
-/
namespace Leangrep.RegexAutomata.Nfa.Thompson
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir
open Leangrep.RegexAutomata.Util.Look (LookMatcher)

-- (a definition the specs are stated with: moved to `SPEC/LeangrepSpec/Defs/RegexAutomata/Nfa/Thompson/Nfa.lean`)
-- (a definition the specs are stated with: moved to `SPEC/LeangrepSpec/Defs/RegexAutomata/Nfa/Thompson/Nfa.lean`)
-- (a definition the specs are stated with: moved to `SPEC/LeangrepSpec/Defs/RegexAutomata/Nfa/Thompson/Nfa.lean`)
-- (a definition the specs are stated with: moved to `SPEC/LeangrepSpec/Defs/RegexAutomata/Nfa/Thompson/Nfa.lean`)
-- (a definition the specs are stated with: moved to `SPEC/LeangrepSpec/Defs/RegexAutomata/Nfa/Thompson/Nfa.lean`)
-- (a definition the specs are stated with: moved to `SPEC/LeangrepSpec/Defs/RegexAutomata/Nfa/Thompson/Nfa.lean`)
-- (a definition the specs are stated with: moved to `SPEC/LeangrepSpec/Defs/RegexAutomata/Nfa/Thompson/Nfa.lean`)
-- (a definition the specs are stated with: moved to `SPEC/LeangrepSpec/Defs/RegexAutomata/Nfa/Thompson/Nfa.lean`)
-- (a definition the specs are stated with: moved to `SPEC/LeangrepSpec/Defs/RegexAutomata/Nfa/Thompson/Nfa.lean`)
-- (a definition the specs are stated with: moved to `SPEC/LeangrepSpec/Defs/RegexAutomata/Nfa/Thompson/Nfa.lean`)
-- (a definition the specs are stated with: moved to `SPEC/LeangrepSpec/Defs/RegexAutomata/Nfa/Thompson/Nfa.lean`)

end Leangrep.RegexAutomata.Nfa.Thompson

/-! ### The haystack's end (PLAN.md P21.19, A-80)

The definitions of `SPEC/LeangrepSpec/Defs/` read `input.logical`, the haystack up to `input.haystackEnd`. The
engines' own proofs are about the haystack itself: they use the definitions below, each the specification's
definition as it read before P21.19 (`input.haystack` for `input.logical`), and on `i.cut` each is the
specification's on `i` by definition (`NFA.inputMatch_cut`, ...). A search entry runs on `input.toEnd`, which is
`input.cut` for a valid input (`Input.toEnd_eq_cut`); so a specification follows from the engine's theorem on the
cut. -/

namespace Leangrep.RegexAutomata.Input

theorem logical_eq (i : Input) (h : i.haystackEnd = i.haystack.size) : i.logical = i.haystack := by
  unfold logical; rw [h]; exact ByteArray.extract_zero_size

theorem logical_size (i : Input) (h : i.haystackEnd ≤ i.haystack.size) : i.logical.size = i.haystackEnd := by
  unfold logical; rw [ByteArray.size_extract]; omega

theorem cut_eq (i : Input) (h : i.haystackEnd = i.haystack.size) : i.cut = i := by
  unfold cut; rw [logical_eq i h]; cases i; simp_all

/-- For an end at or before the haystack's size, a search entry runs on the cut. -/
theorem toEnd_eq_cut (i : Input) (h : i.haystackEnd ≤ i.haystack.size) : i.toEnd = i.cut := by
  unfold toEnd; split
  · rfl
  · rw [cut_eq i (by omega)]

/-- With no end below the size, a search entry runs on the input itself. -/
theorem toEnd_self (i : Input) (h : i.haystack.size ≤ i.haystackEnd) : i.toEnd = i := by
  unfold toEnd; split
  · omega
  · rfl

/-- The cut has its end at its size. -/
theorem cut_haystackEnd (i : Input) : i.cut.haystack.size ≤ i.cut.haystackEnd := Nat.le_refl _

theorem toEnd_cut (i : Input) : i.cut.toEnd = i.cut := toEnd_self _ (cut_haystackEnd i)

/-- What a search needs of its input, on the haystack itself: `Input.Valid` as it read before P21.19, and no
end but the haystack's size (so a search entry runs on the input itself, `toEnd_self`, and `logical` is the
haystack, `logical_eq`). -/
structure ValidH (input : Input) : Prop where
  end_le : input.end ≤ input.haystack.size
  hs_le : input.haystackStart ≤ input.start
  size_lt : input.haystack.size < USize.size
  noEnd : input.haystackEnd = input.haystack.size

theorem Valid.cut {i : Input} (h : i.Valid) : i.cut.ValidH where
  end_le := by show i.end ≤ i.logical.size; rw [logical_size i h.hend_le]; exact h.end_le
  hs_le := h.hs_le
  size_lt := by
    show i.logical.size < USize.size; rw [logical_size i h.hend_le]; exact Nat.lt_of_le_of_lt h.hend_le h.size_lt
  noEnd := rfl

theorem ValidH.toEnd {i : Input} (h : i.ValidH) : i.toEnd = i := toEnd_self i (Nat.le_of_eq h.noEnd.symm)

theorem ValidH.valid {i : Input} (h : i.ValidH) : i.Valid :=
  ⟨h.noEnd ▸ h.end_le, Nat.le_of_eq h.noEnd, h.hs_le, h.size_lt⟩

theorem toEnd_anchored (i : Input) : i.toEnd.anchored = i.anchored := by unfold toEnd; split <;> rfl
theorem toEnd_span (i : Input) : i.toEnd.span = i.span := by unfold toEnd; split <;> rfl
theorem toEnd_earliest (i : Input) : i.toEnd.earliest = i.earliest := by unfold toEnd; split <;> rfl
theorem toEnd_haystackStart (i : Input) : i.toEnd.haystackStart = i.haystackStart := by unfold toEnd; split <;> rfl

theorem Valid.toEnd {i : Input} (h : i.Valid) : i.toEnd.ValidH := by
  rw [toEnd_eq_cut i h.hend_le]; exact h.cut

theorem toEnd_size_le (i : Input) : i.toEnd.haystack.size ≤ i.haystack.size := by
  unfold toEnd; split
  · show i.logical.size ≤ i.haystack.size; unfold logical; rw [ByteArray.size_extract]; omega
  · exact Nat.le_refl _

end Leangrep.RegexAutomata.Input

namespace Leangrep.RegexAutomata.Nfa.Thompson
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir

/-- `NFA.InputMatch` on the haystack itself. -/
def NFA.InputMatchH (nfa : NFA) (input : Input) (pid : PatternID) (s e : Nat) : Prop :=
  input.start ≤ s ∧ e ≤ input.end ∧
    match input.anchored with
    | .no => NFA.AcceptsFrom nfa input.haystack input.haystackStart nfa.startAnchored pid s e
    | .yes => s = input.start ∧ NFA.AcceptsFrom nfa input.haystack input.haystackStart nfa.startAnchored pid s e
    | .pattern p => s = input.start ∧ pid = p ∧
        ∃ sid, nfa.startPattern p = some sid ∧ NFA.AcceptsFrom nfa input.haystack input.haystackStart sid pid s e

/-- `NFA.Starts` on the haystack itself. -/
def NFA.StartsH (nfa : NFA) (input : Input) (p : Nat) : Prop := ∃ pid e, nfa.InputMatchH input pid p e

/-- `NFA.HalfSpec` on the haystack itself. -/
def NFA.HalfSpecH (nfa : NFA) (input : Input) : Option HalfMatch → Prop
  | none => ∀ pid s e, ¬ nfa.InputMatchH input pid s e
  | some hm => ∃ s, nfa.InputMatchH input hm.pattern s hm.offset ∧
      ∀ pid s' e', nfa.InputMatchH input pid s' e' → s ≤ s'

/-- `PrefilterSkips` on the haystack itself. -/
def PrefilterSkipsH (pre : Util.Prefilter) (input : Input) (Starts : Nat → Prop) : Prop :=
  ∀ pos, input.start ≤ pos → pos ≤ input.end →
    match pre.find input.haystack ⟨pos, input.end⟩ with
    | none => ∀ p, pos ≤ p → ¬ Starts p
    | some sp => pos ≤ sp.start ∧ ∀ p, pos ≤ p → p < sp.start → ¬ Starts p

theorem NFA.inputMatch_cut {nfa : NFA} {i : Input} {pid : PatternID} {s e : Nat} :
    nfa.InputMatch i pid s e ↔ nfa.InputMatchH i.cut pid s e := Iff.rfl

theorem NFA.starts_cut {nfa : NFA} {i : Input} : nfa.Starts i = nfa.StartsH i.cut := rfl

theorem NFA.halfSpec_cut {nfa : NFA} {i : Input} {r : Option HalfMatch} :
    nfa.HalfSpec i r ↔ nfa.HalfSpecH i.cut r := by
  cases r <;> exact Iff.rfl

theorem prefilterSkips_cut {pre : Util.Prefilter} {i : Input} {S : Nat → Prop} :
    PrefilterSkips pre i S ↔ PrefilterSkipsH pre i.cut S := Iff.rfl

end Leangrep.RegexAutomata.Nfa.Thompson
