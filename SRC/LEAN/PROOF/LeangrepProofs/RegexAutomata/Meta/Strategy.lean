import CODE.Leangrep.RegexAutomata.Meta.Strategy
import PROOF.LeangrepProofs.Basic
import PROOF.LeangrepProofs.RegexAutomata.Nfa.Thompson.Nfa
import PROOF.LeangrepProofs.RegexSyntax.Hir

/-!
# Proofs about `Leangrep/RegexAutomata/Meta/Strategy.lean` (PLAN.md P13.14, P13.30, P13.31 and their tasks)

`Core.search` tries the lazy DFA and, when it quits or gives up, runs the PikeVM (the search that
cannot fail) on the original input and the cache the lazy DFA left. `Core.search_eq_nofail` says
that the result is the PikeVM's, whatever the lazy DFA does, and that the cache stays valid. It is
relative to `Hyp`, which packs the two facts that are not proved here (the lazy DFA agrees with
the PikeVM when it answers; the PikeVM's answer is the same on every valid cache) and the two
that say a search keeps a cache valid. The oracle suites keep testing them (`automata-meta`,
including `searchEqNofail`).

`Core.searchHalf` and `Core.isMatch` run only the forward half of the lazy DFA (a half match or a
Boolean needs the end of the match only) and fall back to the PikeVM (`searchHalfNofail`,
`isMatchNofail`) the same way. `Core.searchHalf_eq_nofail` and `Core.isMatch_eq_nofail` say that
the result is the PikeVM's whatever the forward lazy DFA does, and that the cache stays valid; their
hypotheses, `HypHalf` and `HypIsMatch`, are `Hyp`'s facts restated for the forward search
(`automata-meta`'s `halfAndIsMatchEqNofail` tests them).

`Core.searchSlots` (the search the capture group queries use) has four outcomes after the lazy DFA: with no
room for an explicit group it is `search` and the match's two slots; with room it asks the lazy DFA for the
match only, and the PikeVM's capture search answers after a give-up or quit (on the original input), after no
match (no match), and after a match (on a copy of the input whose span is the match's, anchored to its pattern).
`Core.searchSlots_eq_nofail` says that the result is the PikeVM's (`searchSlotsNofail`) whatever the lazy DFA
does, and that the cache stays valid. It is relative to `HypSlots` (`Hyp` plus the facts about the capture search;
`automata-meta`'s `searchSlotsEqNofail` tests them), and to `Core.GoodSlots` on the slots a caller gives: no more
than the regex has, none set (`Captures.all` and its kin make them so); a `Captures` reused with stale values is
not covered (PLAN.md P13.31).

Main theorems: `Core.search_eq_nofail`, `Core.searchHalf_eq_nofail`, `Core.isMatch_eq_nofail`,
`Core.searchSlots_eq_nofail`.
-/
namespace Leangrep.RegexAutomata.Meta
open Leangrep.RegexAutomata Leangrep.RegexAutomata.Meta

/-- What the wiring theorem is relative to, for a set `Valid` of caches (those `createCache` of this
regex makes and its searches leave). Not proved today: the oracle suites check `agrees`. -/
structure Hyp (core : Core) (Valid : Cache → Prop) : Prop where
  create : Valid core.createCache
  hybrid_keeps : ∀ (h : Hybrid.Regex) (input : Input) (c : Cache), core.hybrid = some h → Valid c →
    Valid ((Core.withHybrid (h.trySearch input)).run c).2
  nofail_keeps : ∀ (input : Input) (c : Cache), Valid c → Valid ((core.searchNofail input).run c).2
  /-- When the lazy DFA answers, it answers as the PikeVM does. -/
  agrees : ∀ (h : Hybrid.Regex) (input : Input) (c : Cache) (m : Option Match), core.hybrid = some h →
    Valid c → ((Core.withHybrid (h.trySearch input)).run c).1 = .ok m →
    ((core.searchNofail input).run c).1 = m
  /-- The PikeVM's answer does not depend on which valid cache it runs on (reuse across searches). -/
  independent : ∀ (input : Input) (c c' : Cache), Valid c → Valid c' →
    ((core.searchNofail input).run c).1 = ((core.searchNofail input).run c').1

/-- `search` returns the PikeVM's leftmost-first match whatever the lazy DFA does (it answers,
quits or gives up), and leaves a valid cache. -/
theorem Core.search_eq_nofail (core : Core) (Valid : Cache → Prop) (hyp : Hyp core Valid)
    (input : Input) (c : Cache) (hc : Valid c) :
    ((core.search input).run c).1 = ((core.searchNofail input).run c).1 ∧
      Valid ((core.search input).run c).2 := by
  unfold Core.search
  cases hh : core.hybrid with
  | none =>
    simp only []
    simpa using hyp.nofail_keeps input c hc
  | some h =>
    simp only []
    rw [StateT.run_bind]
    have hk := hyp.hybrid_keeps h input c hh hc
    generalize hw : (Core.withHybrid (h.trySearch input)).run c = w at hk
    obtain ⟨r, c1⟩ := w
    cases r with
    | ok m =>
      have := hyp.agrees h input c m hh hc (by rw [hw])
      simpa using ⟨this.symm, hk⟩
    | error e =>
      have hk : Valid c1 := hk
      simp only [bind]
      exact ⟨hyp.independent input c1 c hk hc, hyp.nofail_keeps input c1 hk⟩

/-- info: 'Leangrep.RegexAutomata.Meta.Core.search_eq_nofail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Core.search_eq_nofail

/-- What `Core.searchHalf_eq_nofail` is relative to: `Hyp`'s facts for the forward lazy DFA alone
(`Core.searchHalf` runs `h.forward.trySearchFwd` on the forward half of the lazy DFA's cache) and the
PikeVM's half search. Not proved today: the oracle suites check `agrees`. -/
structure HypHalf (core : Core) (Valid : Cache → Prop) : Prop where
  create : Valid core.createCache
  fwd_keeps : ∀ (h : Hybrid.Regex) (input : Input) (c : Cache), core.hybrid = some h → Valid c →
    Valid ((Core.withHybrid (Hybrid.Regex.onForward (h.forward.trySearchFwd input))).run c).2
  nofail_keeps : ∀ (input : Input) (c : Cache), Valid c → Valid ((core.searchHalfNofail input).run c).2
  /-- When the forward lazy DFA answers, it answers as the PikeVM's half search does. -/
  agrees : ∀ (h : Hybrid.Regex) (input : Input) (c : Cache) (m : Option HalfMatch), core.hybrid = some h →
    Valid c → ((Core.withHybrid (Hybrid.Regex.onForward (h.forward.trySearchFwd input))).run c).1 = .ok m →
    ((core.searchHalfNofail input).run c).1 = m
  independent : ∀ (input : Input) (c c' : Cache), Valid c → Valid c' →
    ((core.searchHalfNofail input).run c).1 = ((core.searchHalfNofail input).run c').1

/-- `searchHalf` returns the PikeVM's half match whatever the forward lazy DFA does, and leaves a valid cache. -/
theorem Core.searchHalf_eq_nofail (core : Core) (Valid : Cache → Prop) (hyp : HypHalf core Valid)
    (input : Input) (c : Cache) (hc : Valid c) :
    ((core.searchHalf input).run c).1 = ((core.searchHalfNofail input).run c).1 ∧
      Valid ((core.searchHalf input).run c).2 := by
  unfold Core.searchHalf
  cases hh : core.hybrid with
  | none =>
    simp only []
    simpa using hyp.nofail_keeps input c hc
  | some h =>
    simp only []
    rw [StateT.run_bind]
    have hk := hyp.fwd_keeps h input c hh hc
    generalize hw : (Core.withHybrid (Hybrid.Regex.onForward (h.forward.trySearchFwd input))).run c = w at hk
    obtain ⟨r, c1⟩ := w
    cases r with
    | ok m =>
      have := hyp.agrees h input c m hh hc (by rw [hw])
      simpa using ⟨this.symm, hk⟩
    | error e =>
      have hk : Valid c1 := hk
      simp only [bind]
      exact ⟨hyp.independent input c1 c hk hc, hyp.nofail_keeps input c1 hk⟩

/-- What `Core.isMatch_eq_nofail` is relative to: as `HypHalf`, for the Boolean `is_match`. -/
structure HypIsMatch (core : Core) (Valid : Cache → Prop) : Prop where
  create : Valid core.createCache
  fwd_keeps : ∀ (h : Hybrid.Regex) (input : Input) (c : Cache), core.hybrid = some h → Valid c →
    Valid ((Core.withHybrid (Hybrid.Regex.onForward (h.forward.trySearchFwd input))).run c).2
  nofail_keeps : ∀ (input : Input) (c : Cache), Valid c → Valid ((core.isMatchNofail input).run c).2
  /-- When the forward lazy DFA answers, a match exists exactly when the PikeVM's `is_match` says so. -/
  agrees : ∀ (h : Hybrid.Regex) (input : Input) (c : Cache) (m : Option HalfMatch), core.hybrid = some h →
    Valid c → ((Core.withHybrid (Hybrid.Regex.onForward (h.forward.trySearchFwd input))).run c).1 = .ok m →
    ((core.isMatchNofail input).run c).1 = m.isSome
  independent : ∀ (input : Input) (c c' : Cache), Valid c → Valid c' →
    ((core.isMatchNofail input).run c).1 = ((core.isMatchNofail input).run c').1

/-- `isMatch` returns the PikeVM's answer whatever the forward lazy DFA does, and leaves a valid cache. -/
theorem Core.isMatch_eq_nofail (core : Core) (Valid : Cache → Prop) (hyp : HypIsMatch core Valid)
    (input : Input) (c : Cache) (hc : Valid c) :
    ((core.isMatch input).run c).1 = ((core.isMatchNofail input).run c).1 ∧
      Valid ((core.isMatch input).run c).2 := by
  unfold Core.isMatch
  cases hh : core.hybrid with
  | none =>
    simp only []
    simpa using hyp.nofail_keeps input c hc
  | some h =>
    simp only []
    rw [StateT.run_bind]
    have hk := hyp.fwd_keeps h input c hh hc
    generalize hw : (Core.withHybrid (Hybrid.Regex.onForward (h.forward.trySearchFwd input))).run c = w at hk
    obtain ⟨r, c1⟩ := w
    cases r with
    | ok m =>
      have := hyp.agrees h input c m hh hc (by rw [hw])
      simpa using ⟨this.symm, hk⟩
    | error e =>
      have hk : Valid c1 := hk
      simp only [bind]
      exact ⟨hyp.independent input c1 c hk hc, hyp.nofail_keeps input c1 hk⟩

/-- info: 'Leangrep.RegexAutomata.Meta.Core.searchHalf_eq_nofail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Core.searchHalf_eq_nofail

/-- info: 'Leangrep.RegexAutomata.Meta.Core.isMatch_eq_nofail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Core.isMatch_eq_nofail

/-- The slot arrays a caller gives `search_slots`: no more slots than the regex has, none of them set
(`Captures.all` and its kin make them so). With more slots than the regex has, the PikeVM's rows of slots
overlap (Rust's `setup_search` does the same) and it leaves slot 0 unset; with stale values in them, the plain
path (`copyMatchToSlots`, as Rust's) keeps the ones outside the match's pattern, which the PikeVM clears. -/
def Core.GoodSlots (core : Core) (slots : Array (Option Nat)) : Prop :=
  slots.size ≤ core.groupInfo.slotLen ∧ ∀ (i : Nat) (h : i < slots.size), slots[i] = none

/-- What `Core.searchSlots_eq_nofail` is relative to: `Hyp` (the plain path is `Core.search`) and the facts about
the capture search. Not proved today: the oracle suites check them. -/
structure HypSlots (core : Core) (Valid : Cache → Prop) : Prop where
  base : Hyp core Valid
  slots_keeps : ∀ (input : Input) (slots : Array (Option Nat)) (c : Cache), Valid c →
    Valid ((core.searchSlotsNofail input slots).run c).2
  slots_independent : ∀ (input : Input) (slots : Array (Option Nat)) (c c' : Cache), core.GoodSlots slots →
    Valid c → Valid c' →
    ((core.searchSlotsNofail input slots).run c).1 = ((core.searchSlotsNofail input slots).run c').1
  /-- With room for no explicit group, the PikeVM's answer is the match `search` finds, copied. -/
  plain : ∀ (input : Input) (slots : Array (Option Nat)) (c : Cache), core.GoodSlots slots → Valid c →
    ¬ core.isCaptureSearchNeeded slots.size = true →
    ((core.searchSlotsNofail input slots).run c).1 =
      match ((core.searchNofail input).run c).1 with
      | none => (none, slots)
      | some m => (some m.pattern, copyMatchToSlots m slots)
  /-- When the lazy DFA finds no match, the PikeVM finds none and leaves the slots as they were. -/
  no_match : ∀ (h : Hybrid.Regex) (input : Input) (slots : Array (Option Nat)) (c : Cache), core.hybrid = some h →
    core.GoodSlots slots → Valid c → core.isCaptureSearchNeeded slots.size = true →
    ((Core.withHybrid (h.trySearch input)).run c).1 = .ok none →
    ((core.searchSlotsNofail input slots).run c).1 = (none, slots)
  /-- When the lazy DFA finds `m`, the PikeVM on `m`'s span, anchored to its pattern, gives the answer it gives
  on the whole input, and that answer names a pattern. -/
  span : ∀ (h : Hybrid.Regex) (input : Input) (slots : Array (Option Nat)) (c : Cache) (m : Match),
    core.hybrid = some h → core.GoodSlots slots → Valid c → core.isCaptureSearchNeeded slots.size = true →
    ((Core.withHybrid (h.trySearch input)).run c).1 = .ok (some m) →
    ((core.searchSlotsNofail { input with span := ⟨m.start, m.end⟩, anchored := .pattern m.pattern } slots).run c).1 =
        ((core.searchSlotsNofail input slots).run c).1 ∧
      ((core.searchSlotsNofail input slots).run c).1.1.isSome = true

/-- `searchSlots` returns the PikeVM's pattern and slots whatever the lazy DFA does (it finds a match, finds none,
quits or gives up), and leaves a valid cache. -/
theorem Core.searchSlots_eq_nofail (core : Core) (Valid : Cache → Prop) (hyp : HypSlots core Valid)
    (input : Input) (slots : Array (Option Nat)) (hs : core.GoodSlots slots) (c : Cache) (hc : Valid c) :
    ((core.searchSlots input slots).run c).1 = ((core.searchSlotsNofail input slots).run c).1 ∧
      Valid ((core.searchSlots input slots).run c).2 := by
  unfold Core.searchSlots
  by_cases hn : core.isCaptureSearchNeeded slots.size = true
  · have hn' : (!core.isCaptureSearchNeeded slots.size) = false := by simp [hn]
    simp only [hn', Bool.false_eq_true, ite_false]
    rw [StateT.run_bind]
    cases hh : core.hybrid with
    | none =>
      have : core.trySearchMayfail input = pure none := by simp [Core.trySearchMayfail, hh]
      rw [this]
      simpa using hyp.slots_keeps input slots c hc
    | some h =>
      have hk := hyp.base.hybrid_keeps h input c hh hc
      have : core.trySearchMayfail input = (fun r => some r) <$> Core.withHybrid (h.trySearch input) := by
        simp [Core.trySearchMayfail, hh]
      rw [this]
      generalize hw : (Core.withHybrid (h.trySearch input)).run c = w at hk
      obtain ⟨r, c1⟩ := w
      have hr : ((Core.withHybrid (h.trySearch input)).run c).1 = r := by rw [hw]
      rw [StateT.run_map, hw]
      have hk : Valid c1 := hk
      cases r with
      | error e =>
        simp only [Functor.map, bind]
        exact ⟨hyp.slots_independent input slots c1 c hs hk hc, hyp.slots_keeps input slots c1 hk⟩
      | ok o =>
        cases o with
        | none =>
          simp only [Functor.map, bind]
          exact ⟨(hyp.no_match h input slots c hh hs hc hn hr).symm, hk⟩
        | some m =>
          simp only [Functor.map, bind]
          have rb : ∀ {α β : Type} (x : StateM Cache α) (f : α → StateM Cache β) (s : Cache),
              (StateT.bind x f).run s = (f (x.run s).1).run (x.run s).2 := fun _ _ _ => rfl
          rw [rb]
          have hsp := hyp.span h input slots c m hh hs hc hn hr
          have hind := hyp.slots_independent
            { input with span := ⟨m.start, m.end⟩, anchored := .pattern m.pattern } slots c1 c hs hk hc
          have hkeep := hyp.slots_keeps
            { input with span := ⟨m.start, m.end⟩, anchored := .pattern m.pattern } slots c1 hk
          generalize hq : (core.searchSlotsNofail
            { input with span := ⟨m.start, m.end⟩, anchored := .pattern m.pattern } slots).run c1 = q at hind hkeep ⊢
          obtain ⟨p, c2⟩ := q
          have hp : p = ((core.searchSlotsNofail input slots).run c).1 := by
            have := hind; dsimp only at this; rw [this, hsp.1]
          have hsome : p.1.isNone = false := by
            rw [hp]; simpa using hsp.2
          dsimp only
          have hne : ¬ (p.1.isNone = true) := by simp [hsome]
          simp only [hne]
          exact ⟨hp, hkeep⟩
  · have hn' : (!core.isCaptureSearchNeeded slots.size) = true := by simpa using hn
    simp only [hn', ite_true]
    rw [StateT.run_bind]
    have hb := Core.search_eq_nofail core Valid hyp.base input c hc
    generalize hw : (core.search input).run c = w at hb
    obtain ⟨r, c1⟩ := w
    obtain ⟨hb1, hb2⟩ := hb
    have hp := hyp.plain input slots c hs hc hn
    dsimp only at hb1 hb2
    simp only [bind]
    rw [hp, ← hb1]
    cases r <;> exact ⟨rfl, hb2⟩

/-- info: 'Leangrep.RegexAutomata.Meta.Core.searchSlots_eq_nofail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Core.searchSlots_eq_nofail


section Phase20
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir
open Leangrep.RegexAutomata.Util.Look (LookMatcher)

/-- Pattern `pid` of `hirs` matches `[s, e)` inside the search `input`. -/
def InputMatch (lm : LookMatcher) (hirs : Array Hir) (input : Input) (pid s e : Nat) : Prop :=
  ∃ hp : pid < hirs.size, input.start ≤ s ∧ e ≤ input.end ∧
    (match input.anchored with
      | .no => True
      | .yes => s = input.start
      | .pattern p => s = input.start ∧ pid = p.asUsize) ∧
    Matches lm input.haystack input.haystackStart hirs[pid] s e
/-- The answer of a half search, against the HIRs. -/
def HalfSpec (lm : LookMatcher) (hirs : Array Hir) (input : Input) : Option HalfMatch → Prop
  | none => ∀ pid s e, ¬ InputMatch lm hirs input pid s e
  | some hm => ∃ s, InputMatch lm hirs input hm.pattern.asUsize s hm.offset ∧
      ∀ pid s' e', InputMatch lm hirs input pid s' e' → s ≤ s'

/-! Helpers for `isImpossible_spec`. -/

/-- What `isImpossible` returning true says, one disjunct per early `return true`. -/
theorem imp_cases (self : RegexInfo) (input : Input) (h : self.isImpossible input = true) :
    (input.haystackStart < input.start ∧ self.isAlwaysAnchoredStart = true) ∨
    (input.end < input.haystack.size ∧ self.isAlwaysAnchoredEnd = true) ∨
    (∃ m, self.propsUnion.minimumLen = some m ∧ input.end - input.start < m) ∨
    (self.isAnchoredStart input = true ∧ self.isAlwaysAnchoredEnd = true ∧
      ∃ M, self.propsUnion.maximumLen = some M ∧ M < input.end - input.start) := by
  unfold RegexInfo.isImpossible at h
  dsimp only [Id.run, bind, pure] at h
  by_cases c1 : (decide (input.start > input.haystackStart) && self.isAlwaysAnchoredStart) = true
  · left; simpa using c1
  · simp only [c1] at h
    by_cases c2 : (decide (input.end < input.haystack.size) && self.isAlwaysAnchoredEnd) = true
    · right; left; simpa using c2
    · simp only [c2] at h
      cases hm : self.propsUnion.minimumLen with
      | none => simp [hm] at h
      | some m =>
        simp only [hm] at h
        by_cases c3 : input.getSpan.len < m
        · right; right; left; exact ⟨m, rfl, by simpa [Input.getSpan, Span.len, Input.end, Input.start] using c3⟩
        · simp only [c3, ite_false] at h
          by_cases c4 : (self.isAnchoredStart input && self.isAlwaysAnchoredEnd) = true
          · simp only [c4, ite_true] at h
            cases hx : self.propsUnion.maximumLen with
            | none => simp [hx] at h
            | some M =>
              simp only [hx] at h
              by_cases c5 : input.getSpan.len > M
              · right; right; right
                refine ⟨(Bool.and_eq_true _ _ ▸ c4).1, (Bool.and_eq_true _ _ ▸ c4).2, M, rfl, ?_⟩
                simpa [Input.getSpan, Span.len, Input.end, Input.start] using c5
              · simp [c5] at h
          · simp [c4] at h

theorem union_facts (config : Config) (hirs : Array Hir) (pid : Nat) (hp : pid < hirs.size) :
    (∀ l, (RegexInfo.new config hirs).propsUnion.lookSetPrefix.contains l = true →
      hirs[pid].props.lookSetPrefix.contains l = true) ∧
    (∀ l, (RegexInfo.new config hirs).propsUnion.lookSetSuffix.contains l = true →
      hirs[pid].props.lookSetSuffix.contains l = true) ∧
    (∀ m, (RegexInfo.new config hirs).propsUnion.minimumLen = some m →
      ∃ xm, hirs[pid].props.minimumLen = some xm ∧ m ≤ xm) ∧
    (∀ m, (RegexInfo.new config hirs).propsUnion.maximumLen = some m →
      ∃ xx, hirs[pid].props.maximumLen = some xx ∧ xx ≤ m) := by
  have hU := union_inv (hirs.map (·.properties))
  have hmem : hirs[pid].properties ∈ (hirs.map (·.properties)).toList := by
    rw [Array.toList_map]
    exact List.mem_map.mpr ⟨hirs[pid], Array.getElem_mem_toList hp, rfl⟩
  exact ⟨fun l hl => hU.2.2.1 l hl _ hmem, fun l hl => hU.2.2.2 l hl _ hmem,
    fun m hm => hU.1 m hm _ hmem, fun m hm => hU.2.1 m hm _ hmem⟩

theorem lookStart_eq {lm : LookMatcher} {hay : ByteArray} {hs s : Nat}
    (h : lm.matches .start hay s hs = true) : s = hs := by
  simpa [Leangrep.RegexAutomata.Util.Look.LookMatcher.matches,
    Leangrep.RegexAutomata.Util.Look.LookMatcher.isStart] using h

theorem lookEnd_eq {lm : LookMatcher} {hay : ByteArray} {hs s : Nat}
    (h : lm.matches .end hay s hs = true) : s = hay.size := by
  simpa [Leangrep.RegexAutomata.Util.Look.LookMatcher.matches,
    Leangrep.RegexAutomata.Util.Look.LookMatcher.isEnd] using h

theorem anchored_start {input : Input} {pid s : Nat}
    (hanch : match input.anchored with
        | .no => True
        | .yes => s = input.start
        | .pattern p => s = input.start ∧ pid = p.asUsize)
    (h : input.getAnchored.isAnchored = true) : s = input.start := by
  unfold Input.getAnchored at h
  revert hanch
  cases ha : input.anchored <;> simp_all [Anchored.isAnchored]

/-- primary-spec (A5): `isImpossible` is true only when no pattern matches inside the search. -/
theorem RegexInfo.isImpossible_spec (config : Config) (hirs : Array Hir) (hwf : ∀ h ∈ hirs.toList, h.WF) (input : Input) (hin : input.Valid)
    (himp : (RegexInfo.new config hirs).isImpossible input = true) (lm : LookMatcher) :
    ∀ pid s e, ¬ InputMatch lm hirs input pid s e := by
  intro pid s e ⟨hp, hst, hen, hanch, hm⟩
  have hw : hirs[pid].WF := hwf _ (Array.getElem_mem_toList hp)
  obtain ⟨hmin, hmax, hpre, hsuf⟩ := props_sound _ hw lm input.haystack input.haystackStart s e hm
  obtain ⟨u1, u2, u3, u4⟩ := union_facts config hirs pid hp
  have hle := Matches.le hm
  obtain ⟨hv1, hv2, _⟩ := hin
  have hAS : (RegexInfo.new config hirs).isAlwaysAnchoredStart = true →
      s = input.haystackStart := fun h => lookStart_eq (hpre _ (u1 _ h))
  have hAE : (RegexInfo.new config hirs).isAlwaysAnchoredEnd = true →
      e = input.haystack.size := fun h => lookEnd_eq (hsuf _ (u2 _ h))
  rcases imp_cases _ _ himp with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨m, c1, c2⟩ | ⟨c1, c2, M, c3, c4⟩
  · have := hAS c2; omega
  · have := hAE c2; omega
  · obtain ⟨xm, hx, hxm⟩ := u3 m c1
    rw [hx] at hmin
    simp only [Option.all_some, decide_eq_true_eq] at hmin
    omega
  · have he := hAE c2
    obtain ⟨xx, hx, hxx⟩ := u4 M c3
    rw [hx] at hmax
    simp only [Option.all_some, decide_eq_true_eq] at hmax
    have hss : s = input.start := by
      unfold RegexInfo.isAnchoredStart at c1
      rcases Bool.or_eq_true_iff.mp c1 with h | h
      · exact anchored_start hanch h
      · have := hAS h; omega
    omega

/-- info: 'Leangrep.RegexAutomata.Meta.RegexInfo.isImpossible_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RegexInfo.isImpossible_spec

end Phase20

end Leangrep.RegexAutomata.Meta
