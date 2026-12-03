import CODE.Leangrep.RegexAutomata.Hybrid.Search
import PROOF.LeangrepProofs.Basic
import PROOF.LeangrepProofs.RegexAutomata.Hybrid.Dfa

/-!
# Proofs about `Leangrep/RegexAutomata/Hybrid/Search.lean` (PLAN.md P13.32)

`Search.scanFwd` follows the lazy DFA's table forward while the state is untagged and the transition is
known; `Search.scanFwdFast` is the same loop with the two lookups it makes (`DFA.nextStateUntagged`,
`ByteClasses.get`) written out, which is what `fwdLoop` calls. `scanFwdFast_eq` says they are equal.

Main theorem: `scanFwdFast_eq`. Helper: `scanFwdFast_eq_aux`.

P20.17m (session 428): the loop's second half, `fwdAfter`: `fwdAfter_spec`. Its cache half is a cache-only induction
(PR-57's note), for every input that is not anchored and every prefilter, from the weak invariant `FwdWk` (what the
cache keeps without `Rep`): `fwdLoop_out`, `fwdAfter_out` (helpers `wk_next`, `wk_step`, `wk_eoi`, `wk_scan`,
`wk_restart`, `ss_notUnknown`, `fwdFinish_out`, `fwd_out_aux`; P20.17n and P20.17o call them too). Its answer half
reads `FwdMid.exits` and the induction hypothesis `IH` (helpers `start_info`, `mid_inv`, `restart_spec`, `jump_inv`).

P20.17n5 (session 433): the loop itself, `fwdLoop_spec` and `fwd_spec` (the induction), at the end of the module (helpers
`cns_cur_ok`, `ghostId`, `ghostId_ok`, `nextState_ghost`, `FwdInv.update`, `FwdInv.ghost`, `mid_nd`, `step_run`, `step_mid`,
`fwdFinish_post`).

P20.18 (session 436): `DFA.trySearchFwd_spec` (A6's primary theorem), at the end of the module: `fwdOut_new` and
`trySearchFwd_inv` with the compiler's facts (`compile_*`), `buildFromNfa_wf` and `buildFromNfa_quit`; no helper.
-/
namespace Leangrep.RegexAutomata.Hybrid
open Leangrep.RegexAutomata.Hybrid.Search

theorem scanFwdFast_eq_aux (dfa : DFA) (cache : Cache) (hay : ByteArray) :
    ∀ (n stop pos : Nat) (sid : LazyStateID), stop - pos = n →
      scanFwdFast dfa.classes.classes cache.trans hay stop pos sid = scanFwd dfa cache hay stop pos sid := by
  intro n
  induction n with
  | zero =>
    intro stop pos sid hn
    rw [scanFwdFast, scanFwd]
    have : ¬ pos < stop := by omega
    simp [this]
  | succ n ih =>
    intro stop pos sid hn
    rw [scanFwdFast, scanFwd]
    have hp : pos < stop := by omega
    simp only [hp, ite_true]
    have key : dfa.nextStateUntagged cache sid hay[pos]! =
        cache.trans[sid.val.toNat + (dfa.classes.classes[hay[pos]!.toNat]!).toNat]! := rfl
    have key2 : (dfa.nextStateUntagged cache sid hay[pos]!).isTagged =
        decide ((dfa.nextStateUntagged cache sid hay[pos]!).val.toNat > LazyStateID.MAX) := rfl
    rw [key2, key]
    generalize cache.trans[sid.val.toNat + (dfa.classes.classes[hay[pos]!.toNat]!).toNat]! = nxt
    by_cases hg : nxt.val.toNat > LazyStateID.MAX
    · simp [hg]
    · simp only [hg, decide_false, Bool.false_eq_true, ite_false]
      exact ih stop (pos + 1) nxt (by omega)

/-- The loop `fwdLoop` calls, with the two lookups written out, is `scanFwd`. -/
theorem scanFwdFast_eq (dfa : DFA) (cache : Cache) (hay : ByteArray) (stop pos : Nat) (sid : LazyStateID) :
    scanFwdFast dfa.classes.classes cache.trans hay stop pos sid = scanFwd dfa cache hay stop pos sid :=
  scanFwdFast_eq_aux dfa cache hay _ stop pos sid rfl

/-- info: 'Leangrep.RegexAutomata.Hybrid.scanFwdFast_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms scanFwdFast_eq

end Leangrep.RegexAutomata.Hybrid

namespace Leangrep.RegexAutomata.Hybrid
open Leangrep.RegexAutomata (StateID PatternID MatchKind)
open Leangrep.RegexAutomata.Nfa.Thompson (NFA PrefilterSkips Compiler)
open Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexAutomata.Util.Start (Start StartByteMap)

theorem deadId_idOk (dfa : DFA) (c : Cache) (hc : Cache.Ok dfa c) : Cache.IdOk dfa c dfa.deadId :=
  (hc.map_sound State.dead dfa.deadId hc.dead_mapped).1

theorem quitId_unknown (dfa : DFA) (hdfa : dfa.Wf) : dfa.quitId.isUnknown = false :=
  (sentinel_tags dfa hdfa).2.2.2.2.2.2.2.2.2.2

theorem nextState_quit (dfa : DFA) (c : Cache) (b : UInt8) (hdfa : dfa.Wf) (hc : Cache.Ok dfa c) :
    (dfa.nextState dfa.quitId b).runOn c = (.ok dfa.quitId, c) := by
  have hcl := hdfa.facts.2.1 b
  have hsent := (hc.sentinels.2.2.2 (dfa.classes.get b).toNat (by omega)).2.2
  unfold DFA.nextState
  simp only [runOn_bind, runOn_get, quitId_untagged dfa hdfa, hsent]
  simp only [quitId_unknown dfa hdfa]
  rfl

theorem nextEoiState_sentinel (dfa : DFA) (c : Cache) (hdfa : dfa.Wf) (hc : Cache.Ok dfa c) :
    (dfa.nextEoiState dfa.deadId).runOn c = (.ok dfa.deadId, c) ∧
      (dfa.nextEoiState dfa.quitId).runOn c = (.ok dfa.quitId, c) := by
  obtain ⟨-, hbd, -, h2, h257, -⟩ := hdfa.facts
  have hasz : dfa.classes.eoi.asUsize = dfa.classes.alphabetLen - 1 := eoi_get _ h257
  have hcls : dfa.classes.alphabetLen - 1 < dfa.classes.alphabetLen := by omega
  have hs := hc.sentinels.2.2.2 (dfa.classes.alphabetLen - 1) hcls
  constructor
  · rw [nextEoiState_run, hasz, deadId_untagged dfa hdfa, hs.2.1, deadId_unknown dfa hdfa]
    rfl
  · rw [nextEoiState_run, hasz, quitId_untagged dfa hdfa, hs.2.2, quitId_unknown dfa hdfa]
    rfl

/-- The weak loop invariant of PR-57's note: what the cache keeps whatever the input and the prefilter, for the
ID `sid` the loop is at (an ID of the cache that is not the unknown ID; a start-tagged one is held). -/
structure FwdWk (dfa : DFA) (c : Cache) (sid : LazyStateID) : Prop where
  cache : Cache.Ok dfa c
  tags : Cache.StartTagged dfa c dfa.UStart
  held : sid.isStart = true → Cache.Held dfa c sid
  prog : c.progress.isSome = true
  id : Cache.IdOk dfa c sid
  nu : sid.isUnknown = false

/-- What the operations of the loop keep: the cache stays `Cache.Ok` with the search in progress, and the start tags
that name unanchored start states stay so (`Cache.Keeps` for `UStart` alone: `DFA.startState_spec` gives no more). -/
def FwdOp (dfa : DFA) (c c' : Cache) : Prop :=
  Cache.Pres dfa c c' ∧ (Cache.StartTagged dfa c dfa.UStart → Cache.StartTagged dfa c' dfa.UStart)

theorem FwdOp.refl (dfa : DFA) (c : Cache) (hc : Cache.Ok dfa c) : FwdOp dfa c c := ⟨⟨hc, rfl⟩, fun h => h⟩

theorem FwdOp.of_keeps {dfa : DFA} {c c' : Cache} (h : Cache.Pres dfa c c' ∧ Cache.Keeps dfa c c') : FwdOp dfa c c' :=
  ⟨h.1, h.2 _⟩

theorem FwdOp.trans {dfa : DFA} {c c' c'' : Cache} (h : FwdOp dfa c c') (h' : FwdOp dfa c' c'') : FwdOp dfa c c'' :=
  ⟨⟨h'.1.1, h'.1.2.trans h.1.2⟩, fun t => h'.2 (h.2 t)⟩

theorem FwdWk.out {dfa : DFA} {c c' : Cache} {sid : LazyStateID} (hw : FwdWk dfa c sid)
    (hop : FwdOp dfa c c') : FwdOut dfa c' :=
  ⟨hop.1.1, hop.2 hw.tags⟩

theorem FwdWk.of_op {dfa : DFA} {c c' : Cache} {sid : LazyStateID} (hw : FwdWk dfa c sid)
    (hop : FwdOp dfa c c') (j : LazyStateID) (hI : Cache.IdOk dfa c' j)
    (hH : j.isStart = true → Cache.Held dfa c' j) (hn : j.isUnknown = false) : FwdWk dfa c' j :=
  ⟨hop.1.1, hop.2 hw.tags, hH, hop.1.2.trans hw.prog, hI, hn⟩

/-- A weak ID is a row past the sentinels, or the dead ID, or the quit ID. -/
theorem FwdWk.cases {dfa : DFA} {c : Cache} {sid : LazyStateID} (hw : FwdWk dfa c sid) :
    (Cache.IdOk dfa c sid ∧ 3 ≤ sid.asUsizeUntagged / dfa.stride) ∨ sid = dfa.deadId ∨ sid = dfa.quitId := by
  by_cases hr : 3 ≤ sid.asUsizeUntagged / dfa.stride
  · exact Or.inl ⟨hw.id, hr⟩
  · right
    rcases hw.id.2.2.2.2.2.2 (by omega) with h | h | h
    · rw [hw.nu] at h; cases h
    · exact Or.inl (hw.id.2.2.2.2.1 h)
    · exact Or.inr (hw.id.2.2.2.2.2.1 h)

/-- One transition keeps the weak invariant (`DFA.nextState_spec`, and the dead and quit rows, which loop). -/
theorem wk_next (dfa : DFA) (hN : FwdNfa dfa) (c : Cache) (sid : LazyStateID) (b : UInt8) (hw : FwdWk dfa c sid) :
    FwdOp dfa c ((dfa.nextState sid b).runOn c).2 ∧
      ∀ j, ((dfa.nextState sid b).runOn c).1 = .ok j →
        FwdWk dfa ((dfa.nextState sid b).runOn c).2 j := by
  rcases hw.cases with hs | hd | hq
  · obtain ⟨hP, hK, hR⟩ := DFA.nextState_spec dfa sid b c hN.hdfa hN.hwf hN.hsz hw.cache hs hw.held
    refine ⟨.of_keeps ⟨hP, hK⟩, fun j hj => ?_⟩
    obtain ⟨hI, hH, hq1, hq2⟩ := hR j hj
    refine hw.of_op (.of_keeps ⟨hP, hK⟩) j hI (fun _ => hH) ?_
    by_cases hqb : dfa.quitset.contains b = true
    · have hjQ := hq1 hqb
      have := hI.2.2.2.2.2.1 hjQ
      rw [this]; exact quitId_unknown dfa hN.hdfa
    · exact (hq2 (by simpa using hqb)).2.1
  · subst hd
    rw [nextState_dead dfa c b hN.hdfa hw.cache]
    refine ⟨.refl dfa c hw.cache, fun j hj => ?_⟩
    have := Except.ok.inj hj
    subst this
    exact hw
  · subst hq
    rw [nextState_quit dfa c b hN.hdfa hw.cache]
    refine ⟨.refl dfa c hw.cache, fun j hj => ?_⟩
    have := Except.ok.inj hj
    subst this
    exact hw

/-- `Search.step`: the same cache, and an error exit leaves it as `nextState` does. -/
theorem wk_step (dfa : DFA) (hN : FwdNfa dfa) (c : Cache) (sid : LazyStateID) (b : UInt8) (n : Nat)
    (hw : FwdWk dfa c sid) :
    FwdOp dfa c ((Search.step dfa sid b n).runOn c).2 ∧
      ∀ j, ((Search.step dfa sid b n).runOn c).1 = .ok j → FwdWk dfa ((Search.step dfa sid b n).runOn c).2 j := by
  obtain ⟨hop, hj⟩ := wk_next dfa hN c sid b hw
  unfold Search.step
  rw [runOn_adapt]
  dsimp only
  refine ⟨hop, fun j hj' => ?_⟩
  generalize hr : ((dfa.nextState sid b).runOn c).1 = r at hj'
  cases r with
  | error e => cases hj'
  | ok a =>
    have := Except.ok.inj hj'
    subst this
    exact hj a hr


/-- info: 'Leangrep.RegexAutomata.Hybrid.wk_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wk_step

theorem wk_nextEoi (dfa : DFA) (hN : FwdNfa dfa) (c : Cache) (sid : LazyStateID) (hw : FwdWk dfa c sid) :
    FwdOp dfa c ((dfa.nextEoiState sid).runOn c).2 := by
  rcases hw.cases with hs | hd | hq
  · obtain ⟨hP, hK, -⟩ := DFA.nextEoiState_spec dfa sid c hN.hdfa hN.hwf hN.hsz hw.cache hs hw.held
    exact .of_keeps ⟨hP, hK⟩
  · subst hd
    rw [(nextEoiState_sentinel dfa c hN.hdfa hw.cache).1]
    exact .refl dfa c hw.cache
  · subst hq
    rw [(nextEoiState_sentinel dfa c hN.hdfa hw.cache).2]
    exact .refl dfa c hw.cache

/-- `eoiFwd` keeps the weak invariant's cache facts, an error exit included. -/
theorem wk_eoi (dfa : DFA) (hN : FwdNfa dfa) (input : Input) (c : Cache) (sid : LazyStateID)
    (mat : Option HalfMatch) (hw : FwdWk dfa c sid) :
    FwdOp dfa c ((Search.eoiFwd dfa input sid mat).runOn c).2 := by
  by_cases hlt : input.end < input.haystack.size
  · rw [(eoiFwd_run_lt dfa input sid mat c hlt).1]
    exact (wk_next dfa hN c sid input.haystack[input.end]! hw).1
  · rw [(eoiFwd_run_ge dfa input sid mat c hlt).1]
    exact wk_nextEoi dfa hN c sid hw

/-- info: 'Leangrep.RegexAutomata.Hybrid.wk_eoi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wk_eoi

/-- The end of `find_fwd_imp` leaves the cache `FwdOut`. -/
theorem fwdFinish_out (dfa : DFA) (hN : FwdNfa dfa) (input : Input) (sid : LazyStateID)
    (mat : Option HalfMatch) (c : Cache) (hw : FwdWk dfa c sid) :
    FwdOut dfa ((Search.fwdFinish dfa input sid mat).runOn c).2 := by
  have hop := wk_eoi dfa hN input c sid mat hw
  unfold Search.fwdFinish
  simp only [runOn_bind]
  generalize hr : (Search.eoiFwd dfa input sid mat).runOn c = r
  rw [hr] at hop
  obtain ⟨r1, c1⟩ := r
  dsimp only at hop
  cases r1 with
  | error e => exact hw.out hop
  | ok x =>
    obtain ⟨s, last⟩ := x
    simp only [runOn_lift, runOn_pure]
    obtain ⟨-, hF1, hF2⟩ := (Cache.search_ok dfa c1 input.end hop.1.1).2 (hop.1.2.trans hw.prog)
    exact ⟨hF1, hF2 _ (hop.2 hw.tags)⟩


/-- info: 'Leangrep.RegexAutomata.Hybrid.fwdFinish_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fwdFinish_out

/-- An ID of the map, whose state is the one the map has it for, is not the unknown ID: that ID's row holds the dead
state, which the map gives the dead ID. -/
theorem idOk_map_notUnknown (dfa : DFA) (hdfa : dfa.Wf) (c : Cache) (hc : Cache.Ok dfa c) (j : LazyStateID)
    (s : State) (hI : Cache.IdOk dfa c j) (hS : dfa.getCachedState c j = s)
    (hmap : c.statesToId.get? s = some j) : j.isUnknown = false := by
  refine Classical.byContradiction fun h => ?_
  have h' : j.isUnknown = true := by simpa using h
  have hj := hI.2.2.2.1 h'
  subst hj
  have hrow : dfa.unknownId.asUsizeUntagged / dfa.stride = 0 := by rw [unknownId_untagged]; simp
  have hd : dfa.getCachedState c dfa.unknownId = State.dead := by
    rw [getCachedState_eq, hrow]; exact hc.sentinels.1
  rw [hd] at hS
  subst hS
  rw [hc.dead_mapped] at hmap
  have := Option.some.inj hmap
  have h1 := deadId_isDead dfa
  have h2 := (sentinel_tags dfa hdfa).2.2.1
  rw [this] at h1
  rw [h1] at h2
  cases h2

theorem csg_notUnknown (dfa : DFA) (anch : Anchored) (hanch : anch = .no ∨ anch = .yes) (start : Start) (c : Cache)
    (hdfa : dfa.Wf) (hwf : dfa.nfa.WF) (hsz : dfa.nfa.states.size ≤ StateID.LIMIT) (hc : Cache.Ok dfa c) :
    ∀ j, ((Lazy.cacheStartGroup dfa anch start).runOn c).1 = .ok j → j.isUnknown = false := by
  have hid : (dfa.startIdOf anch).asUsize < dfa.nfa.states.size := by
    rcases hanch with rfl | rfl
    · exact hwf.unanchored_lt
    · exact hwf.anchored_lt
  obtain ⟨hset, -, hbok, -, hbeq⟩ := startBuilder_spec dfa.nfa (dfa.startIdOf anch) start { cap := c.stackCapacity }
    c.sparses.set1 hwf hsz hc.sparses_ok.1 rfl hid
  have hc2 : Cache.Ok dfa (csoC2 dfa (dfa.startIdOf anch) start c) := { hc with sparses_ok := ⟨hset, hc.sparses_ok.2⟩ }
  obtain ⟨hP, hK, hT, hspec⟩ := Lazy.addBuilderState_spec dfa
    (startBuilder dfa.nfa (dfa.startIdOf anch) start { cap := c.stackCapacity } c.sparses.set1).1
    (fun id => if dfa.config.getSpecializeStartStates then id.toStart else id) (csoC2 dfa (dfa.startIdOf anch) start c)
    hdfa hc2 hbok (fun j => by
      cases dfa.config.getSpecializeStartStates
      · exact Or.inl rfl
      · exact Or.inr rfl)
  rw [csg_run dfa anch hanch start c, cso_run]
  rcases hR : (Lazy.addBuilderState dfa
    (startBuilder dfa.nfa (dfa.startIdOf anch) start { cap := c.stackCapacity } c.sparses.set1).1
    (fun id => if dfa.config.getSpecializeStartStates then id.toStart else id)).runOn
      (csoC2 dfa (dfa.startIdOf anch) start c) with ⟨r, c3⟩
  rw [hR] at hP hspec
  cases r with
  | error e => intro j hj; cases hj
  | ok j =>
    intro j' hj'
    have := Except.ok.inj hj'
    subst this
    obtain ⟨hI, hS4, hmap⟩ := hspec j rfl
    exact idOk_map_notUnknown dfa hdfa c3 hP.1 j _ hI hS4 hmap

theorem ss_notUnknown (dfa : DFA) (config : Util.Start.Config) (c : Cache) (hdfa : dfa.Wf)
    (hwf : dfa.nfa.WF) (hsz : dfa.nfa.states.size ≤ StateID.LIMIT) (hc : Cache.Ok dfa c)
    (hanch : config.anchored = .no ∨ config.anchored = .yes) :
    ∀ j, ((dfa.startState config).runOn c).1 = .ok j → j.isUnknown = false := by
  have core : ∀ start, ∀ j, (ssCore dfa config.anchored start c).1 = .ok j → j.isUnknown = false := by
    intro start j hj
    unfold ssCore at hj
    by_cases hk : (!(ssEntry config.anchored start c).isUnknown) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hk)] at hj
      have := Except.ok.inj hj
      subst this
      simpa using hk
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hk)] at hj
      exact csg_notUnknown dfa config.anchored hanch start c hdfa hwf hsz hc j hj
  rw [ss_run dfa config c hanch]
  cases hlb : config.lookBehind with
  | none => exact core _
  | some byte =>
    dsimp only
    by_cases hq : (!dfa.quitset.isEmpty && dfa.quitset.contains byte) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hq)]; intro j hj; cases hj
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hq)]; exact core _


/-- info: 'Leangrep.RegexAutomata.Hybrid.ss_notUnknown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ss_notUnknown

theorem setStart_anchored (input : Input) (p : Nat) (h : input.anchored = .no) : (input.setStart p).anchored = .no := by
  unfold Input.setStart Input.setSpan
  split
  · exact h
  · rfl

/-- The prefilter's restart keeps the weak invariant (`DFA.startState_spec` for an unanchored configuration, and
`ss_notUnknown`). -/
theorem wk_restart (dfa : DFA) (hN : FwdNfa dfa) (input : Input) (hno : input.anchored = .no) (c : Cache)
    (sid : LazyStateID) (p : Nat) (hw : FwdWk dfa c sid) :
    FwdOp dfa c ((Search.prefilterRestart dfa input p).runOn c).2 ∧
      ∀ j, ((Search.prefilterRestart dfa input p).runOn c).1 = .ok j →
        FwdWk dfa ((Search.prefilterRestart dfa input p).runOn c).2 j := by
  have hA : (Util.Start.Config.fromInputForward (input.setStart p)).anchored = .no := setStart_anchored input p hno
  obtain ⟨hP, hK, hR⟩ := DFA.startState_spec dfa (Util.Start.Config.fromInputForward (input.setStart p)) c hN.hdfa
    hN.hwf hN.hsz hw.cache (Or.inl hA)
  have hU := ss_notUnknown dfa (Util.Start.Config.fromInputForward (input.setStart p)) c hN.hdfa hN.hwf hN.hsz
    hw.cache (Or.inl hA)
  have hop : FwdOp dfa c ((dfa.startState (Util.Start.Config.fromInputForward (input.setStart p))).runOn c).2 :=
    ⟨hP, hK dfa.UStart (Or.inr fun st => ⟨st, by rw [hA]; rfl⟩)⟩
  unfold Search.prefilterRestart Search.initFwd DFA.startStateForward
  rw [runOn_adapt]
  dsimp only
  refine ⟨hop, fun j hj => ?_⟩
  generalize hr : ((dfa.startState (Util.Start.Config.fromInputForward (input.setStart p))).runOn c).1 = r at hj
  cases r with
  | error e => cases hj
  | ok a =>
    have := Except.ok.inj hj
    subst this
    obtain ⟨hI, hH, -⟩ := hR a hr
    exact hw.of_op hop a hI (fun _ => hH) (hU a hr)

/-- info: 'Leangrep.RegexAutomata.Hybrid.wk_restart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wk_restart

theorem wk_update (dfa : DFA) (c : Cache) (pos : Nat) (sid : LazyStateID) (hw : FwdWk dfa c sid) :
    FwdWk dfa ((Cache.searchUpdate pos).run c).2 sid := by
  obtain ⟨p, hp⟩ : ∃ p, c.progress = some p := by
    cases h : c.progress with
    | none => have := hw.prog; rw [h] at this; cases this
    | some p => exact ⟨p, rfl⟩
  obtain ⟨⟨hok, hprog, hK⟩, -⟩ := (Cache.search_ok dfa c pos hw.cache).2 hw.prog
  have e := searchUpdate_some c p pos hp
  refine ⟨hok, hK _ hw.tags, ?_, hprog, ?_, hw.nu⟩
  · intro h; rw [e]; exact hw.held h
  · rw [e]; exact hw.id

theorem wk_finish (dfa : DFA) (c : Cache) (pos : Nat) (sid : LazyStateID) (hw : FwdWk dfa c sid) :
    FwdOut dfa ((Cache.searchFinish pos).run c).2 := by
  obtain ⟨-, hF1, hF2⟩ := (Cache.search_ok dfa c pos hw.cache).2 hw.prog
  exact ⟨hF1, hF2 _ hw.tags⟩


/-- The table walk, for the weak invariant: it reads the cache and does not change it, and every ID it passes or
stops at is a weak ID (a known entry of the table: `ns_entry`). -/
theorem wk_scan (dfa : DFA) (hN : FwdNfa dfa) (c : Cache) (hay : ByteArray) (stop pos : Nat) (sid : LazyStateID)
    (hw : FwdWk dfa c sid) (hu : sid.isTagged = false) :
    pos ≤ (Search.scanFwd dfa c hay stop pos sid).pos ∧
      ((Search.scanFwd dfa c hay stop pos sid).stopped = true → (Search.scanFwd dfa c hay stop pos sid).pos < stop) ∧
    FwdWk dfa c (Search.scanFwd dfa c hay stop pos sid).prev ∧
      ((Search.scanFwd dfa c hay stop pos sid).stopped = false →
        (Search.scanFwd dfa c hay stop pos sid).next = (Search.scanFwd dfa c hay stop pos sid).prev) ∧
      ((Search.scanFwd dfa c hay stop pos sid).stopped = true →
        (Search.scanFwd dfa c hay stop pos sid).next.isTagged = true ∧
        ((Search.scanFwd dfa c hay stop pos sid).next.isUnknown = true ∨
          FwdWk dfa c (Search.scanFwd dfa c hay stop pos sid).next)) := by
  have hfl := LazyStateID.untagged_flags sid hu
  rw [Search.scanFwd]
  by_cases hp0 : ¬ pos < stop
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hp0)]
    exact ⟨Nat.le_refl _, fun h => by simp at h, hw, fun _ => rfl, fun h => by simp at h⟩
  have hp : pos < stop := by omega
  rw [ite_eq_left_of_eq_true _ _ (eq_true hp)]
  have key : dfa.nextStateUntagged c sid hay[pos]! =
      c.trans[sid.asUsizeUntagged + (dfa.classes.get hay[pos]!).toNat]! := by
    unfold DFA.nextStateUntagged
    rw [hfl.2.2.2.2.2.2.1, hfl.2.2.2.2.2.2.2]
  rw [key]
  have h3 : 3 ≤ sid.asUsizeUntagged / dfa.stride := by
    refine Classical.byContradiction fun hlt => ?_
    rcases hw.id.2.2.2.2.2.2 (by omega) with h | h | h
    · rw [hfl.2.1] at h; cases h
    · rw [hfl.2.2.1] at h; cases h
    · rw [hfl.2.2.2.1] at h; cases h
  have hsid : Cache.IdOk dfa c sid ∧ 3 ≤ sid.asUsizeUntagged / dfa.stride := ⟨hw.id, h3⟩
  have hcls : (dfa.classes.get hay[pos]!).toNat < dfa.classes.alphabetLen := by
    have := hN.hdfa.facts.2.1 hay[pos]!; omega
  generalize hE : c.trans[sid.asUsizeUntagged + (dfa.classes.get hay[pos]!).toNat]! = e at *
  have hres : e.isUnknown = false → Cache.IdOk dfa c e ∧ Cache.Held dfa c e := by
    intro hk
    rw [← hE]
    obtain ⟨hI, hH, -⟩ := ns_entry dfa sid c _ hN.hdfa hw.cache hsid hcls (by rw [hE]; exact hk)
    exact ⟨hI, hH⟩
  by_cases ht : e.isTagged = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ht)]
    refine ⟨Nat.le_refl _, fun _ => hp, hw, fun h => by simp at h, fun _ => ⟨ht, ?_⟩⟩
    by_cases hk : e.isUnknown = true
    · exact Or.inl hk
    · have hk' : e.isUnknown = false := by simpa using hk
      obtain ⟨hI, hH⟩ := hres hk'
      exact Or.inr ⟨hw.cache, hw.tags, fun _ => hH, hw.prog, hI, hk'⟩
  · have ht' : e.isTagged = false := by simpa using ht
    rw [ite_eq_right_of_eq_false _ _ (eq_false ht)]
    have hfe := LazyStateID.untagged_flags e ht'
    obtain ⟨hI, hH⟩ := hres hfe.2.1
    obtain ⟨h1, h2, h3⟩ := wk_scan dfa hN c hay stop (pos + 1) e
      ⟨hw.cache, hw.tags, (fun h => by rw [hfe.2.2.2.2.1] at h; cases h), hw.prog, hI, hfe.2.1⟩ ht'
    exact ⟨by omega, h2, h3⟩
termination_by stop - pos


/-- info: 'Leangrep.RegexAutomata.Hybrid.wk_scan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wk_scan

/-- A tagged ID has one of the five tags. -/
theorem tagged_flags (s : LazyStateID) (h : s.isTagged = true) :
    s.isStart = true ∨ s.isMatch = true ∨ s.isDead = true ∨ s.isQuit = true ∨ s.isUnknown = true := by
  refine Classical.byContradiction fun hn => ?_
  have h1 : s.isStart = false := by
    cases hh : s.isStart
    · rfl
    · exact absurd (Or.inl hh) hn
  have h2 : s.isMatch = false := by
    cases hh : s.isMatch
    · rfl
    · exact absurd (Or.inr (Or.inl hh)) hn
  have h3 : s.isDead = false := by
    cases hh : s.isDead
    · rfl
    · exact absurd (Or.inr (Or.inr (Or.inl hh))) hn
  have h4 : s.isQuit = false := by
    cases hh : s.isQuit
    · rfl
    · exact absurd (Or.inr (Or.inr (Or.inr (Or.inl hh)))) hn
  have h5 : s.isUnknown = false := by
    cases hh : s.isUnknown
    · rfl
    · exact absurd (Or.inr (Or.inr (Or.inr (Or.inr hh)))) hn
  have hlt : s.val.toNat < 2^27 := by
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    by_cases h32 : 32 ≤ i
    · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le s.val_lt (Nat.pow_le_pow_right (by omega) h32))
    · have : i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl
      · rw [← LazyStateID.isMatch_eq]; exact h2
      · rw [← LazyStateID.isStart_eq]; exact h1
      · rw [← LazyStateID.isQuit_eq]; exact h4
      · rw [← LazyStateID.isDead_eq]; exact h3
      · rw [← LazyStateID.isUnknown_eq]; exact h5
  unfold LazyStateID.isTagged LazyStateID.asUsizeUnchecked LazyStateID.MAX LazyStateID.MASK_MATCH LazyStateID.MAX_BIT at h
  have h' : s.val.toNat > (1 <<< (31 - 4)) - 1 := by simpa using h
  have e : (1 <<< (31 - 4) : Nat) = 2^27 := rfl
  rw [e] at h'
  omega


theorem fwd_out_aux (dfa : DFA) (hN : FwdNfa dfa) (input : Input) (hno : input.anchored = .no)
    (pre : Option Util.Prefilter) (earliest univ : Bool) : ∀ n,
    (∀ k, input.end - k ≤ n → ∀ (hat : k < input.end) (c : Cache) (sid : LazyStateID) (mat : Option HalfMatch),
      FwdWk dfa c sid → FwdOut dfa ((Search.fwdAfter dfa input pre earliest univ k sid mat hat).runOn c).2) ∧
    (∀ k, input.end - k ≤ n → ∀ (c : Cache) (sid : LazyStateID) (mat : Option HalfMatch),
      FwdWk dfa c sid → FwdOut dfa ((Search.fwdLoop dfa input pre earliest univ k sid mat).runOn c).2) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    have hA : ∀ k, input.end - k ≤ n → ∀ (hat : k < input.end) (c : Cache) (sid : LazyStateID) (mat : Option HalfMatch),
        FwdWk dfa c sid → FwdOut dfa ((Search.fwdAfter dfa input pre earliest univ k sid mat hat).runOn c).2 := by
      intro k hk hat c sid mat hw
      have hL1 : ∀ (c : Cache) (sid : LazyStateID) (mat : Option HalfMatch), FwdWk dfa c sid →
          FwdOut dfa ((Search.fwdLoop dfa input pre earliest univ (k + 1) sid mat).runOn c).2 :=
        (ih (input.end - (k + 1)) (by omega)).2 (k + 1) (Nat.le_refl _)
      rw [Search.fwdAfter.eq_def]
      dsimp only
      by_cases ht : sid.isTagged = true
      · simp only [ht, ↓reduceIte]
        by_cases hs : sid.isStart = true
        · simp only [hs, ↓reduceIte]
          cases pre with
          | none => exact hL1 c sid mat hw
          | some p =>
            dsimp only
            split
            · simp only [runOn_bind, runOn_lift, runOn_pure]
              exact wk_finish dfa c input.end sid hw
            · rename_i span hf
              by_cases hgt : span.start > k
              · simp only [hgt, ↓reduceIte]
                have hL2 : ∀ (c : Cache) (sid : LazyStateID) (mat : Option HalfMatch), FwdWk dfa c sid →
                    FwdOut dfa ((Search.fwdLoop dfa input (some p) earliest univ span.start sid mat).runOn c).2 :=
                  (ih (input.end - span.start) (by omega)).2 span.start (Nat.le_refl _)
                by_cases hu : (!univ) = true
                · simp only [hu, ↓reduceIte, runOn_bind]
                  obtain ⟨hop, hj⟩ := wk_restart dfa hN input hno c sid span.start hw
                  generalize hr : (Search.prefilterRestart dfa input span.start).runOn c = r at hop hj
                  obtain ⟨r1, c1⟩ := r
                  cases r1 with
                  | error e => exact hw.out hop
                  | ok j => exact hL2 c1 j mat (hj j rfl)
                · simp only [hu, Bool.false_eq_true, ↓reduceIte, runOn_bind, runOn_pure]
                  exact hL2 c sid mat hw
              · simp only [hgt, ↓reduceIte]
                exact hL1 c sid mat hw
        · simp only [hs, Bool.false_eq_true, ↓reduceIte]
          by_cases hm : sid.isMatch = true
          · simp only [hm, ↓reduceIte, runOn_bind, runOn_get]
            by_cases he : earliest = true
            · simp only [he, ↓reduceIte, runOn_bind, runOn_lift, runOn_pure]
              exact wk_finish dfa c k sid hw
            · rw [ite_eq_right_of_eq_false _ _ (eq_false he)]
              exact hL1 c sid _ hw
          · simp only [hm, Bool.false_eq_true, ↓reduceIte]
            by_cases hd : sid.isDead = true
            · simp only [hd, ↓reduceIte, runOn_bind, runOn_lift, runOn_pure]
              exact wk_finish dfa c k sid hw
            · simp only [hd, Bool.false_eq_true, ↓reduceIte]
              by_cases hq : sid.isQuit = true
              · simp only [hq, ↓reduceIte, runOn_bind, runOn_lift, runOn_throw]
                exact wk_finish dfa c k sid hw
              · exfalso
                rcases tagged_flags sid ht with h | h | h | h | h
                · exact hs h
                · exact hm h
                · exact hd h
                · exact hq h
                · rw [hw.nu] at h; cases h
      · simp only [ht, Bool.false_eq_true, ↓reduceIte]
        exact (ih (input.end - (k + 1)) (by omega)).2 (k + 1) (Nat.le_refl _) c sid mat hw
    refine ⟨hA, ?_⟩
    intro k hk c sid mat hw
    rw [Search.fwdLoop.eq_def]
    by_cases hat : k < input.end
    · simp only [hat, ↓reduceDIte]
      by_cases ht : sid.isTagged = true
      · simp only [ht, ↓reduceIte, runOn_bind, runOn_lift]
        have hw1 := wk_update dfa c k sid hw
        obtain ⟨hop, hj⟩ := wk_step dfa hN _ sid input.haystack[k]! k hw1
        generalize hr : (Search.step dfa sid input.haystack[k]! k).runOn ((Cache.searchUpdate k).run c).2 = r at hop hj
        obtain ⟨r1, c1⟩ := r
        cases r1 with
        | error e => exact hw1.out hop
        | ok j => exact hA k hk hat c1 j mat (hj j rfl)
      · simp only [ht, Bool.false_eq_true, ↓reduceIte, runOn_bind, runOn_get]
        obtain ⟨hp1, hp2, hprev, hnext, hstop⟩ :=
          wk_scan dfa hN c input.haystack input.end k sid hw (by simpa using ht)
        rw [← scanFwdFast_eq dfa c input.haystack input.end k sid] at hp1 hp2 hprev hnext hstop
        by_cases hst : (Search.scanFwdFast dfa.classes.classes c.trans input.haystack input.end k sid).stopped = true
        · obtain ⟨-, hu⟩ := hstop hst
          simp only [hst, Bool.not_true, Bool.false_eq_true, ↓reduceDIte]
          by_cases hunk : (Search.scanFwdFast dfa.classes.classes c.trans input.haystack input.end k sid).next.isUnknown = true
          · simp only [hunk, ↓reduceIte, runOn_bind, runOn_lift]
            have hw1 := wk_update dfa c (Search.scanFwdFast dfa.classes.classes c.trans input.haystack input.end k sid).pos (Search.scanFwdFast dfa.classes.classes c.trans input.haystack input.end k sid).prev hprev
            obtain ⟨hop, hj⟩ := wk_step dfa hN _ (Search.scanFwdFast dfa.classes.classes c.trans input.haystack input.end k sid).prev input.haystack[(Search.scanFwdFast dfa.classes.classes c.trans input.haystack input.end k sid).pos]! (Search.scanFwdFast dfa.classes.classes c.trans input.haystack input.end k sid).pos hw1
            generalize hr : (Search.step dfa (Search.scanFwdFast dfa.classes.classes c.trans input.haystack input.end k sid).prev input.haystack[(Search.scanFwdFast dfa.classes.classes c.trans input.haystack input.end k sid).pos]! (Search.scanFwdFast dfa.classes.classes c.trans input.haystack input.end k sid).pos).runOn
              ((Cache.searchUpdate (Search.scanFwdFast dfa.classes.classes c.trans input.haystack input.end k sid).pos).run c).2 = r at hop hj
            obtain ⟨r1, c1⟩ := r
            cases r1 with
            | error e => exact hw1.out hop
            | ok j => exact hA (Search.scanFwdFast dfa.classes.classes c.trans input.haystack input.end k sid).pos (by omega) _ c1 j mat (hj j rfl)
          · simp only [hunk, Bool.false_eq_true, ↓reduceIte]
            exact hA (Search.scanFwdFast dfa.classes.classes c.trans input.haystack input.end k sid).pos (by omega) _ c (Search.scanFwdFast dfa.classes.classes c.trans input.haystack input.end k sid).next mat (hu.resolve_left hunk)
        · have hst' : (Search.scanFwdFast dfa.classes.classes c.trans input.haystack input.end k sid).stopped = false := by simpa using hst
          simp only [hst', Bool.not_false, ↓reduceDIte]
          exact fwdFinish_out dfa hN input (Search.scanFwdFast dfa.classes.classes c.trans input.haystack input.end k sid).next mat c (by rw [hnext hst']; exact hprev)
    · simp only [hat, ↓reduceDIte]
      exact fwdFinish_out dfa hN input sid mat c hw

/-- info: 'Leangrep.RegexAutomata.Hybrid.fwd_out_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fwd_out_aux

/-- `FwdMid` is a weak ID (the quit ID is allowed). -/
theorem FwdMid.wk {dfa : DFA} {input : Input} {anch : Bool} {c : Cache} {sid : LazyStateID} {k : Nat}
    {mat : Option HalfMatch} (h : FwdMid dfa input anch c sid k mat) : FwdWk dfa c sid :=
  ⟨h.cache, h.tags, h.held, h.prog, h.id.1, h.id.2.1⟩

/-- info: 'Leangrep.RegexAutomata.Hybrid.FwdMid.wk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FwdMid.wk

/-- `FwdInv` is a weak ID (the unknown ID is not a row past the sentinels, and not the dead ID). -/
theorem FwdInv.wk {dfa : DFA} (hdfa : dfa.Wf) {input : Input} {anch : Bool} {c : Cache} {sid : LazyStateID}
    {k : Nat} {mat : Option HalfMatch} (h : FwdInv dfa input anch c sid k mat) : FwdWk dfa c sid := by
  refine ⟨h.cache, h.tags, h.held, h.prog, h.id.1, ?_⟩
  refine Classical.byContradiction fun hn => ?_
  have hu : sid.isUnknown = true := by simpa using hn
  have hj := h.id.1.2.2.2.1 hu
  rcases h.id.2 with h3 | hd
  · rw [hj, unknownId_untagged] at h3
    simp at h3
  · rw [hj] at hd
    have := (sentinel_tags dfa hdfa).2.2.1
    have h2 := deadId_isDead dfa
    rw [← hd] at h2
    rw [h2] at this
    cases this

/-- info: 'Leangrep.RegexAutomata.Hybrid.FwdInv.wk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FwdInv.wk

/-- **The cache after the loop (PR-57's note)**: for every input that is not anchored and every prefilter, whatever the
position and the prefilter, `fwdLoop` leaves the cache `FwdOut` from a weak ID, `FwdInv` (or `FwdMid`) or not. -/
theorem fwdLoop_out (dfa : DFA) (hN : FwdNfa dfa) (input : Input) (hno : input.anchored = .no)
    (pre : Option Util.Prefilter) (earliest univ : Bool) (k : Nat) (c : Cache) (sid : LazyStateID)
    (mat : Option HalfMatch) (hw : FwdWk dfa c sid) :
    FwdOut dfa ((Search.fwdLoop dfa input pre earliest univ k sid mat).runOn c).2 :=
  ((fwd_out_aux dfa hN input hno pre earliest univ (input.end - k)).2 k (Nat.le_refl _)) c sid mat hw

/-- info: 'Leangrep.RegexAutomata.Hybrid.fwdLoop_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fwdLoop_out

/-- The same for `fwdAfter`, from a weak ID the transition at `k < input.end` gave. -/
theorem fwdAfter_out (dfa : DFA) (hN : FwdNfa dfa) (input : Input) (hno : input.anchored = .no)
    (pre : Option Util.Prefilter) (earliest univ : Bool) (k : Nat) (sid : LazyStateID)
    (mat : Option HalfMatch) (hat : k < input.end) (c : Cache) (hw : FwdWk dfa c sid) :
    FwdOut dfa ((Search.fwdAfter dfa input pre earliest univ k sid mat hat).runOn c).2 :=
  ((fwd_out_aux dfa hN input hno pre earliest univ (input.end - k)).1 k (Nat.le_refl _)) hat c sid mat hw

/-- info: 'Leangrep.RegexAutomata.Hybrid.fwdAfter_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fwdAfter_out

/-- A start-tagged ID the cache holds names an unanchored start state. -/
theorem held_ustart {dfa : DFA} {c : Cache} {j : LazyStateID} (hc : Cache.Ok dfa c)
    (ht : Cache.StartTagged dfa c dfa.UStart) (hj : j.isStart = true) (hh : Cache.Held dfa c j) :
    dfa.UStart (dfa.getCachedState c j) := by
  rcases hh with h | h | ⟨s, hs⟩
  · exact ht.1 j h hj
  · exact ht.2.1 j h hj
  · have := (hc.map_sound s j hs).2
    rw [this]; exact ht.2.2.1 s j hs hj

/-- What a start-tagged `sid` of a `FwdMid` is: an unanchored start state, no match ID, and a row past the
sentinels (so neither the dead nor the quit ID). -/
theorem start_info {dfa : DFA} (hN : FwdNfa dfa) {input : Input} {anch : Bool} {c : Cache} {sid : LazyStateID}
    {k : Nat} {mat : Option HalfMatch} (hmid : FwdMid dfa input anch c sid k mat) (hs : sid.isStart = true) :
    dfa.UStart (dfa.getCachedState c sid) ∧ sid.isMatch = false ∧ sid.isQuit = false ∧ sid ≠ dfa.deadId ∧
      3 ≤ sid.asUsizeUntagged / dfa.stride := by
  have hU := held_ustart hmid.cache hmid.tags hs (hmid.held hs)
  have hnm := ustart_nomatch dfa.nfa _ hN.hwf hN.hsz hU
  have hid := hmid.id.1
  obtain ⟨-, -, -, -, -, hqs, hqs'⟩ := sentinel_tags dfa hN.hdfa
  have hnd : sid ≠ dfa.deadId := fun h => by rw [h, (sentinel_tags dfa hN.hdfa).2.2.2.2.1] at hs; cases hs
  have hnq : sid.isQuit = false := by
    cases hq : sid.isQuit
    · rfl
    · have := hid.2.2.2.2.2.1 hq
      rw [this] at hs
      rw [(sentinel_tags dfa hN.hdfa).2.2.2.2.2.2.2.1] at hs; cases hs
  refine ⟨hU, ?_, hnq, hnd, ?_⟩
  · cases hm : sid.isMatch
    · rfl
    · have := hid.2.2.1.mp hm
      rw [hnm] at this; cases this
  · refine Classical.byContradiction fun hlt => ?_
    rcases hid.2.2.2.2.2.2 (by omega) with h | h | h
    · rw [hmid.id.2.1] at h; cases h
    · exact hnd (hid.2.2.2.2.1 h)
    · rw [hnq] at h; cases h

/-- info: 'Leangrep.RegexAutomata.Hybrid.start_info' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms start_info

/-- `FwdInv` at `k + 1` from `FwdMid`, for an ID that is neither the quit nor the dead ID. -/
theorem mid_inv {dfa : DFA} {input : Input} {anch : Bool} {c : Cache} {sid : LazyStateID} {k : Nat}
    {mat : Option HalfMatch} (hmid : FwdMid dfa input anch c sid k mat) (hq : sid.isQuit = false)
    (hd : sid ≠ dfa.deadId) :
    FwdInv dfa input anch c sid (k + 1)
      (if sid.isMatch then some (HalfMatch.new (dfa.matchPattern c sid 0) k) else mat) := by
  have hcases : sid.isMatch = true ∨ mat.isSome = true →
      (if sid.isMatch then some (HalfMatch.new (dfa.matchPattern c sid 0) k) else mat).isSome = true := by
    intro h
    by_cases hm : sid.isMatch = true
    · simp [hm]
    · have hm' : sid.isMatch = false := by simpa using hm
      rcases h with h | h
      · exact absurd h hm
      · simpa [hm'] using h
  have hback : (if sid.isMatch then some (HalfMatch.new (dfa.matchPattern c sid 0) k) else mat).isSome = true →
      sid.isMatch = true ∨ mat.isSome = true := by
    intro h
    by_cases hm : sid.isMatch = true
    · exact Or.inl hm
    · have hm' : sid.isMatch = false := by simpa using hm
      exact Or.inr (by simpa [hm'] using h)
  exact
    { cache := hmid.cache
      tags := hmid.tags
      held := hmid.held
      prog := hmid.prog
      id := ⟨hmid.id.1, by
        rcases hmid.id.2.2 with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · have hQ : dfa.quitId.isQuit = true := LazyStateID.isQuit_toQuit _
          rw [h, hQ] at hq; cases hq⟩
      rep := fun hvn hg => hmid.rep hvn hq hd hg
      nostart := fun hvn ha hm => hmid.nostart hvn hq ha (hback hm)
      noprefix := fun hvn ha hm => hmid.noprefix hvn hq ha (hback hm)
      dead := fun _ h => absurd h hd }


/-- info: 'Leangrep.RegexAutomata.Hybrid.mid_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mid_inv

theorem lb_eq (input : Input) (hv : input.Valid) (p : Nat) (hp : p ≤ input.end) (hlt : input.haystackStart < p) :
    (Util.Start.Config.fromInputForward (input.setStart p)).lookBehind = some input.haystack[p - 1]! := by
  have h1 : input.end ≤ input.haystack.size := hv.end_le
  have hset : input.setStart p = { input with span := { input.span with start := p } } := by
    unfold Input.setStart Input.setSpan
    have : (decide (({ input.span with start := p } : Span).end ≤ input.haystack.size) &&
        decide (({ input.span with start := p } : Span).start ≤ ({ input.span with start := p } : Span).end + 1)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨h1, by show p ≤ input.span.end + 1; have : input.end = input.span.end := rfl; omega⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true this)]
  rw [hset]
  unfold Util.Start.Config.fromInputForward
  dsimp only
  have hne : ¬ (({ input with span := { input.span with start := p } } : Input).start == input.haystackStart) = true := by
    show ¬ (p == input.haystackStart) = true
    simp only [beq_iff_eq]; omega
  rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]
  show input.haystack[p - 1]? = _
  have : p - 1 < input.haystack.size := by have : input.end = input.span.end := rfl; omega
  simp [this]

theorem ss_lb_quit (dfa : DFA) (config : Util.Start.Config) (c : Cache) (j : LazyStateID)
    (hanch : config.anchored = .no ∨ config.anchored = .yes)
    (hj : ((dfa.startState config).runOn c).1 = .ok j) :
    ∀ b, config.lookBehind = some b → dfa.quitset.contains b = false := by
  intro b hb
  rw [ss_run dfa config c hanch, hb] at hj
  dsimp only at hj
  by_cases hq : (!dfa.quitset.isEmpty && dfa.quitset.contains b) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hq)] at hj; cases hj
  · by_cases hc : dfa.quitset.contains b = true
    · exfalso; apply hq
      have : dfa.quitset.isEmpty = false := by
        cases he : dfa.quitset.isEmpty
        · rfl
        · rw [isEmpty_contains _ he] at hc; cases hc
      simp [this, hc]
    · simpa using hc

theorem restart_spec (dfa : DFA) (hN : FwdNfa dfa) (input : Input) (hno : input.anchored = .no) (c : Cache)
    (hc : Cache.Ok dfa c) (p : Nat) :
    ∀ j, ((Search.prefilterRestart dfa input p).runOn c).1 = .ok j →
      Cache.IdOk dfa ((Search.prefilterRestart dfa input p).runOn c).2 j ∧
      dfa.getCachedState ((Search.prefilterRestart dfa input p).runOn c).2 j =
        startState0 dfa.nfa dfa.nfa.startUnanchored
          (startOfLB dfa.nfa (Util.Start.Config.fromInputForward (input.setStart p)).lookBehind) ∧
      (∀ b, (Util.Start.Config.fromInputForward (input.setStart p)).lookBehind = some b →
        dfa.quitset.contains b = false) := by
  have hA : (Util.Start.Config.fromInputForward (input.setStart p)).anchored = .no := setStart_anchored input p hno
  obtain ⟨hP, hK, hR⟩ := DFA.startState_spec dfa (Util.Start.Config.fromInputForward (input.setStart p)) c hN.hdfa
    hN.hwf hN.hsz hc (Or.inl hA)
  unfold Search.prefilterRestart Search.initFwd DFA.startStateForward
  rw [runOn_adapt]
  dsimp only
  intro j hj
  generalize hr : ((dfa.startState (Util.Start.Config.fromInputForward (input.setStart p))).runOn c).1 = r at hj
  cases r with
  | error e => cases hj
  | ok a =>
    have := Except.ok.inj hj
    subst this
    obtain ⟨hI, -, hS⟩ := hR a hr
    refine ⟨hI, ?_, ss_lb_quit dfa _ c a (Or.inl hA) hr⟩
    rw [hS]
    simp only [DFA.startIdOf, hA]

/-- info: 'Leangrep.RegexAutomata.Hybrid.restart_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms restart_spec

/-- Bytes the quit set does not hold are ASCII, when the NFA has a Unicode word look. -/
theorem lt128 {dfa : DFA} (hN : FwdNfa dfa) (hw : dfa.nfa.lookSetAny.containsWordUnicode = true) (b : UInt8)
    (h : dfa.quitset.contains b = false) : b < 0x80 := by
  refine Classical.byContradiction fun hn => ?_
  have h128 : (0x80 : UInt8) ≤ b := by simpa [UInt8.lt_iff_toNat_lt, UInt8.le_iff_toNat_le] using hn
  have := hN.hquit hw b h128
  rw [h] at this; cases this

theorem row_of_ne_dead {dfa : DFA} {c : Cache} {j : LazyStateID} (hc : Cache.Ok dfa c)
    (hne : dfa.getCachedState c j ≠ State.dead) : 3 ≤ j.asUsizeUntagged / dfa.stride := by
  refine Classical.byContradiction fun hlt => hne ?_
  rw [getCachedState_eq]
  have hr : j.asUsizeUntagged / dfa.stride = 0 ∨ j.asUsizeUntagged / dfa.stride = 1 ∨
      j.asUsizeUntagged / dfa.stride = 2 := by
    generalize j.asUsizeUntagged / dfa.stride = r at hlt ⊢
    omega
  rcases hr with h | h | h
  · rw [h]; exact hc.sentinels.1
  · rw [h]; exact hc.sentinels.2.1
  · rw [h]; exact hc.sentinels.2.2.1

/-- `FwdInv` at the candidate `p0`, for the ID `j` the loop goes on with (past the sentinels), from the claim of
`FwdMid.exits`' fourth conjunct. -/
theorem jump_inv {dfa : DFA} (hN : FwdNfa dfa) {input : Input} {anch : Bool} {c : Cache} {j : LazyStateID}
    (p0 : Nat) (S2 : State) (hw : FwdWk dfa c j) (hS2 : dfa.getCachedState c j = S2)
    (hrow : 3 ≤ j.asUsizeUntagged / dfa.stride)
    (hex : (dfa.nfa.lookSetAny.containsWordUnicode = true →
        (p0 < input.haystack.size → input.haystack[p0]! < 0x80) ∧
        (dfa.nfa.lookSetPrefixAny.isEmpty = false → input.haystackStart < p0 → input.haystack[p0 - 1]! < 0x80)) →
      ∃ th rs, Rep dfa.nfa input anch p0 S2 none th rs)
    (hlb : dfa.nfa.lookSetAny.containsWordUnicode = true → dfa.nfa.lookSetPrefixAny.isEmpty = false →
      input.haystackStart < p0 → input.haystack[p0 - 1]! < 0x80) :
    FwdInv dfa input anch c j p0 none :=
  { cache := hw.cache
    tags := hw.tags
    held := hw.held
    prog := hw.prog
    id := ⟨hw.id, Or.inl hrow⟩
    rep := fun _ hg => by
      rw [hS2]
      exact hex (fun hww => ⟨fun hlt => lt128 hN hww _ (hg hlt), hlb hww⟩)
    nostart := fun _ _ h => by simp at h
    noprefix := fun _ _ h => by simp at h
    dead := fun _ h => by
      have := deadId_untagged dfa hN.hdfa
      rw [h, this, Nat.div_self (stride_pos' dfa)] at hrow
      omega }

/-- info: 'Leangrep.RegexAutomata.Hybrid.jump_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms jump_inv

theorem fwdAfter_spec (dfa : DFA) (input : Input) (anch : Bool) (pre : Option Util.Prefilter)
    (earliest univ : Bool) (k : Nat) (sid : LazyStateID) (mat : Option HalfMatch) (c : Cache)
    (hat : k < input.end) (hN : FwdNfa dfa) (hanch : anch = dfa.nfa.isAlwaysStartAnchored)
    (hno : input.anchored = .no) (hearly : earliest = input.earliest) (huni : univ = dfa.nfa.lookSetPrefixAny.isEmpty)
    (IH : ∀ k', k < k' → FwdLoopOk dfa input anch pre earliest univ k')
    (hmid : FwdMid dfa input anch c sid k mat) :
    FwdOut dfa ((Search.fwdAfter dfa input pre earliest univ k sid mat hat).runOn c).2 ∧
      (FwdIn dfa input pre → ∀ m, ((Search.fwdAfter dfa input pre earliest univ k sid mat hat).runOn c).1 = .ok m →
        FwdPost dfa.nfa input m) := by
  refine ⟨fwdAfter_out dfa hN input hno pre earliest univ k sid mat hat c hmid.wk, ?_⟩
  intro hFI m hm
  have hv := hFI.hv
  have hmv : input.Valid ∧ input.anchored = .no := ⟨hv, hno⟩
  have hL : ∀ (k' : Nat) (c' : Cache) (s' : LazyStateID) (m' : Option HalfMatch), k < k' → k' ≤ input.end →
      FwdInv dfa input anch c' s' k' m' →
      ∀ m, ((Search.fwdLoop dfa input pre earliest univ k' s' m').runOn c').1 = .ok m →
        FwdPost dfa.nfa input m :=
    fun k' c' s' m' h1 h2 hinv m hm => ((IH k' h1) h2 c' s' m' hinv).2 hFI m hm
  obtain ⟨-, -, -, -, -, hdm, hdq, -, hqm, -, -⟩ := sentinel_tags dfa hN.hdfa
  rw [Search.fwdAfter.eq_def] at hm
  dsimp only at hm
  by_cases ht : sid.isTagged = true
  · simp only [ht, ↓reduceIte] at hm
    by_cases hs : sid.isStart = true
    · simp only [hs, ↓reduceIte] at hm
      obtain ⟨hU, hnm, hnq, hnd, hrow⟩ := start_info hN hmid hs
      have hinv1 : FwdInv dfa input anch c sid (k + 1) mat := by
        have := mid_inv hmid hnq hnd
        simpa [hnm] using this
      cases pre with
      | none => exact hL (k + 1) c sid mat (by omega) (by omega) hinv1 m hm
      | some p =>
        have hA : anch = false := by
          cases ha : anch
          · rfl
          · exfalso
            have : dfa.nfa.isAlwaysStartAnchored = true := hanch.symm.trans ha
            cases hFI.hapre this
        have hmat : mat = none := by
          cases hmm : mat with
          | none => rfl
          | some x => exact absurd hU (hmid.nostart hmv hnq hA (Or.inr (by simp [hmm])))
        subst hmat
        dsimp only at hm
        split at hm
        · rename_i hf
          simp only [runOn_bind, runOn_lift, runOn_pure] at hm
          obtain rfl := Except.ok.inj hm
          exact (hmid.exits hmv hnq).2.2.1 hA hs rfl p (hFI.hskip p rfl) hf
        · rename_i span hf
          by_cases hgt : span.start > k
          · simp only [hgt, ↓reduceIte] at hm
            have hle : span.start ≤ input.end :=
              prefilter_find_le p input.haystack ⟨k, input.end⟩ span hv.end_le hv.size_lt hf
            by_cases hu : (!univ) = true
            · simp only [hu, ↓reduceIte, runOn_bind] at hm
              obtain ⟨hop, hj⟩ := wk_restart dfa hN input hno c sid span.start hmid.wk
              have hspec := restart_spec dfa hN input hno c hmid.cache span.start
              generalize hr : (Search.prefilterRestart dfa input span.start).runOn c = r at hop hj hspec hm
              obtain ⟨r1, c1⟩ := r
              cases r1 with
              | error e => cases hm
              | ok j =>
                dsimp only at hm hop hj hspec
                obtain ⟨hI, hS, hlbq⟩ := hspec j rfl
                have hw1 := hj j rfl
                have hne : dfa.nfa.startAnchored ≠ dfa.nfa.startUnanchored := fun h => by
                  have : dfa.nfa.isAlwaysStartAnchored = true := (stateID_beq_iff _ _).mpr h
                  rw [← hanch, hA] at this; cases this
                have hmem := ustart_prefix dfa.nfa (dfa.getCachedState c1 j) hN.hwf hN.hsz hN.hpre hne ⟨_, hS⟩
                have hnd' : dfa.getCachedState c1 j ≠ State.dead := fun h => by
                  rw [h, dead_ids] at hmem; cases hmem
                have hinv := jump_inv hN (input := input) (anch := anch) span.start (dfa.getCachedState c1 j) hw1 rfl
                  (row_of_ne_dead hw1.cache hnd')
                  (fun hq => (hmid.exits hmv hnq).2.2.2 hA hs rfl p span (dfa.getCachedState c1 j)
                    (hFI.hskip p rfl) hf hgt hle (Or.inr hS) hq)
                  (fun hww _ hlt => lt128 hN hww _ (hlbq _ (lb_eq input hv span.start hle hlt)))
                exact hL span.start c1 j none hgt hle hinv m hm
            · simp only [hu, Bool.false_eq_true, ↓reduceIte, runOn_bind, runOn_pure] at hm
              have hun : univ = true := by simpa using hu
              have hpe : dfa.nfa.lookSetPrefixAny.isEmpty = true := huni.symm.trans hun
              have hinv := jump_inv hN (input := input) (anch := anch) span.start (dfa.getCachedState c sid)
                hmid.wk rfl hrow
                (fun hq => (hmid.exits hmv hnq).2.2.2 hA hs rfl p span (dfa.getCachedState c sid)
                  (hFI.hskip p rfl) hf hgt hle (Or.inl ⟨hpe, rfl⟩) hq)
                (fun _ h => by rw [hpe] at h; cases h)
              exact hL span.start c sid none hgt hle hinv m hm
          · simp only [hgt, ↓reduceIte] at hm
            exact hL (k + 1) c sid none (by omega) (by omega) hinv1 m hm
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hm
      by_cases hmt : sid.isMatch = true
      · simp only [hmt, ↓reduceIte, runOn_bind, runOn_get] at hm
        have hnq : sid.isQuit = false := by
          cases hq : sid.isQuit
          · rfl
          · have := hmid.id.1.2.2.2.2.2.1 hq
            rw [this, hqm] at hmt; cases hmt
        have hnd : sid ≠ dfa.deadId := fun h => by rw [h, hdm] at hmt; cases hmt
        by_cases he : earliest = true
        · simp only [he, ↓reduceIte, runOn_bind, runOn_lift, runOn_pure] at hm
          obtain rfl := Except.ok.inj hm
          refine ⟨fun h => ?_, ?_⟩
          · have := hearly.symm.trans he
            rw [h] at this; cases this
          · simp only [Option.isSome_some, true_iff]
            exact (hmid.exits hmv hnq).2.1 hmt
        · rw [ite_eq_right_of_eq_false _ _ (eq_false he)] at hm
          exact hL (k + 1) c sid _ (by omega) (by omega) (by simpa [hmt] using mid_inv hmid hnq hnd) m hm
      · simp only [hmt, Bool.false_eq_true, ↓reduceIte] at hm
        by_cases hd : sid.isDead = true
        · simp only [hd, ↓reduceIte, runOn_bind, runOn_lift, runOn_pure] at hm
          obtain rfl := Except.ok.inj hm
          have hdeq : sid = dfa.deadId := hmid.id.1.2.2.2.2.1 hd
          have hnq : sid.isQuit = false := by rw [hdeq]; exact hdq
          exact (hmid.exits hmv hnq).1 hdeq
        · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hm
          by_cases hq : sid.isQuit = true
          · simp only [hq, ↓reduceIte, runOn_bind, runOn_lift, runOn_throw] at hm
            cases hm
          · exfalso
            rcases tagged_flags sid ht with h | h | h | h | h
            · exact hs h
            · exact hmt h
            · exact hd h
            · exact hq h
            · rw [hmid.id.2.1] at h; cases h
  · simp only [ht, Bool.false_eq_true, ↓reduceIte] at hm
    have hfl := LazyStateID.untagged_flags sid (by simpa using ht)
    have hnd : sid ≠ dfa.deadId := fun h => by
      have := deadId_isDead dfa
      rw [← h, hfl.2.2.1] at this; cases this
    have := mid_inv hmid hfl.2.2.2.1 hnd
    rw [hfl.2.2.2.2.2.1] at this
    simp only [Bool.false_eq_true, ↓reduceIte] at this
    exact hL (k + 1) c sid mat (by omega) (by omega) this m hm

/-- info: 'Leangrep.RegexAutomata.Hybrid.fwdAfter_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fwdAfter_spec

/-! ## P20.17n5 (session 433): `fwdLoop_spec` and `fwd_spec`

The cache moves from `c` to `c'` in a transition, and a clear leaves the old ID `sid` no row of `c'` (`Cache.Pres` says nothing of
it): `nextState_ghost` finds a copy of its state in `c'` (from `cns_cur`), with no start tag (`Cache.Held` of the copy is not known,
and the step lemmas read only its state), and `FwdInv.ghost` moves `FwdInv` to it, so the six step lemmas apply on `c'`
(`mid_nd`, `step_mid`). -/
/-- The ID `cacheNextState` leaves `current`'s state under (no clear: `current`; a clear: the re-added copy). -/
theorem cns_cur_ok (dfa : DFA) (current : LazyStateID) (u : Util.Alphabet.Unit) (c : Cache)
    (hdfa : dfa.Wf) (hwf : dfa.nfa.WF) (hsz : dfa.nfa.states.size ≤ StateID.LIMIT) (hc : Cache.Ok dfa c)
    (hcur : Cache.IdOk dfa c current ∧ 3 ≤ current.asUsizeUntagged / dfa.stride) :
    ∀ j, ((Lazy.cacheNextState dfa current u).runOn c).1 = .ok j →
      ∃ cur', Cache.IdOk dfa ((Lazy.cacheNextState dfa current u).runOn c).2 cur' ∧
        3 ≤ cur'.asUsizeUntagged / dfa.stride ∧
        dfa.getCachedState ((Lazy.cacheNextState dfa current u).runOn c).2 cur' = dfa.getCachedState c current := by
  have hSok : (dfa.getCachedState c current).Ok dfa.nfa := by
    rw [getCachedState_eq]; exact hc.states_ok _ hcur.1.2.1
  have hSne : dfa.getCachedState c current ≠ State.dead := by
    rw [getCachedState_eq]; exact hc.rows_ne_dead _ hcur.2 hcur.1.2.1
  have hstack : ({ cap := c.stackCapacity } : Stack).items = #[] := rfl
  have hbuild : (cnsB dfa current u c).1.toState = succState dfa.nfa dfa.config.getMatchKind
      (dfa.getCachedState c current) u :=
    next_scratch dfa.nfa dfa.config.getMatchKind c.sparses { cap := c.stackCapacity } _ u hwf hsz hSok
      hc.sparses_ok.1 hc.sparses_ok.2 hstack
  have hb : (cnsB dfa current u c).1.toState.Ok dfa.nfa := by
    rw [hbuild]; exact next_ok dfa.nfa dfa.config.getMatchKind _ u hwf hsz hSok
  have hsp := next_sparses dfa.nfa dfa.config.getMatchKind c.sparses { cap := c.stackCapacity } _ u hwf hsz hSok
    hc.sparses_ok.1 hc.sparses_ok.2 hstack
  have hc2 : Cache.Ok dfa (cnsC2 dfa current u c) := { hc with sparses_ok := hsp }
  have hc3 : Cache.Ok dfa (cnsC3 dfa current u c) := by
    unfold cnsC3
    split
    · exact Cache.Ok.setSaver hc2 _ (fun id st h => by
        obtain ⟨-, rfl⟩ := StateSaver.toSave.inj h
        exact ⟨hSok, hSne⟩)
    · exact hc2
  obtain ⟨hP, -, -, -⟩ := Lazy.addBuilderState_spec dfa (cnsB dfa current u c).1 id (cnsC3 dfa current u c)
    hdfa hc3 hb (fun _ => Or.inl rfl)
  rcases hR : (Lazy.addBuilderState dfa (cnsB dfa current u c).1 id).runOn (cnsC3 dfa current u c) with ⟨r, c4⟩
  rw [hR] at hP
  cases r with
  | error e =>
    rw [cns_err dfa current u c e c4 hR]
    intro j hj; cases hj
  | ok j =>
    intro j' hj'
    rw [cns_okc dfa current u c j c4 hR] at hj' ⊢
    obtain ⟨hcI, hcrow, hcg⟩ := cns_cur dfa hdfa current u c hcur hSne hb hc3 j c4 hR hP.1
    refine ⟨cnsCur dfa current u c c4, ?_, hcrow, ?_⟩
    · rw [cnsFin_eq]; exact IdOk_of_states dfa c4 _ rfl _ hcI
    · rw [cnsFin_eq]; exact (gcs_of_states dfa c4 _ rfl _).symm.trans hcg

/-- An ID of the same row as `i` with no tag but (when the state is a match state) the match tag. -/
def ghostId (M : Bool) (i : LazyStateID) : LazyStateID :=
  LazyStateID.newUnchecked (i.asUsizeUntagged + (if M then 134217728 else 0))

theorem ghostId_val (M : Bool) (i : LazyStateID) :
    (ghostId M i).val.toNat = i.asUsizeUntagged + (if M then 134217728 else 0) := by
  have h : i.asUsizeUntagged < 134217728 := by
    rw [LazyStateID.untagged_eq]; exact Nat.mod_lt _ (by decide)
  unfold ghostId
  apply LazyStateID.newUnchecked_val
  cases M <;> simp <;> omega

theorem ghostId_ok (dfa : DFA) (c : Cache) (i : LazyStateID) (hi : Cache.IdOk dfa c i)
    (h3 : 3 ≤ i.asUsizeUntagged / dfa.stride) :
    ∃ g, Cache.IdOk dfa c g ∧ 3 ≤ g.asUsizeUntagged / dfa.stride ∧ g.isStart = false ∧
      dfa.getCachedState c g = dfa.getCachedState c i := by
  have hn : i.asUsizeUntagged < 134217728 := by
    rw [LazyStateID.untagged_eq]; exact Nat.mod_lt _ (by decide)
  obtain ⟨M, hM⟩ : ∃ M, (dfa.getCachedState c i).isMatch = M := ⟨_, rfl⟩
  have hv := ghostId_val M i
  have hu : (ghostId M i).asUsizeUntagged = i.asUsizeUntagged := by
    rw [LazyStateID.untagged_eq, hv]
    cases M <;> simp <;> omega
  have hg : dfa.getCachedState c (ghostId M i) = dfa.getCachedState c i := by
    rw [getCachedState_eq, getCachedState_eq, hu]
  have hts : ∀ k, (k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31) → (ghostId M i).val.toNat.testBit k = false := by
    intro k hk
    rw [Nat.testBit_eq_decide_div_mod_eq, hv]
    rcases hk with rfl | rfl | rfl | rfl <;> cases M <;> simp <;> omega
  have hm : (ghostId M i).isMatch = M := by
    rw [LazyStateID.isMatch_eq, Nat.testBit_eq_decide_div_mod_eq, hv]
    cases M <;> simp <;> omega
  refine ⟨ghostId M i, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, hg⟩
  · rw [hu]; exact hi.1
  · rw [hu]; exact hi.2.1
  · rw [hg, hm, hM]
  · intro h; rw [LazyStateID.isUnknown_eq, hts 31 (by omega)] at h; cases h
  · intro h; rw [LazyStateID.isDead_eq, hts 30 (by omega)] at h; cases h
  · intro h; rw [LazyStateID.isQuit_eq, hts 29 (by omega)] at h; cases h
  · intro h; rw [hu] at h; omega
  · rw [hu]; exact h3
  · rw [LazyStateID.isStart_eq]; exact hts 28 (by omega)

/-- After a successful `nextState` from a row past the sentinels, the cache holds a copy of the state of `sid` under an
ID with no start tag (a clear moves it: `Cache.Pres` says nothing about the old ID; `Lazy.cacheNextState_spec` drops the
ID `cns_cur` finds, so it is taken from there). The tag is dropped because `Cache.Held` of the copy is not known. -/
theorem nextState_ghost (dfa : DFA) (sid : LazyStateID) (b : UInt8) (c : Cache) (hdfa : dfa.Wf)
    (hwf : dfa.nfa.WF) (hsz : dfa.nfa.states.size ≤ StateID.LIMIT) (hc : Cache.Ok dfa c)
    (hsid : Cache.IdOk dfa c sid ∧ 3 ≤ sid.asUsizeUntagged / dfa.stride) :
    ∀ j, ((dfa.nextState sid b).runOn c).1 = .ok j →
      ∃ g, Cache.IdOk dfa ((dfa.nextState sid b).runOn c).2 g ∧ 3 ≤ g.asUsizeUntagged / dfa.stride ∧
        g.isStart = false ∧ dfa.getCachedState ((dfa.nextState sid b).runOn c).2 g = dfa.getCachedState c sid := by
  intro j hj
  rw [nextState_run] at hj ⊢
  by_cases hk : (!(c.trans[sid.asUsizeUntagged + (dfa.classes.get b).toNat]!).isUnknown) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hk)]
    exact ghostId_ok dfa c sid hsid.1 hsid.2
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hk)] at hj ⊢
    obtain ⟨cur', h1, h2, h3⟩ := cns_cur_ok dfa sid (.u8 b) c hdfa hwf hsz hc hsid j hj
    obtain ⟨g, hg1, hg2, hg3, hg4⟩ := ghostId_ok dfa _ cur' h1 h2
    exact ⟨g, hg1, hg2, hg3, hg4.trans h3⟩

/-- `FwdInv` after `Cache.searchUpdate`: only the search's progress changes. -/
theorem FwdInv.update {dfa : DFA} {input : Input} {anch : Bool} {c : Cache} {sid : LazyStateID} {k : Nat}
    {mat : Option HalfMatch} (h : FwdInv dfa input anch c sid k mat) (pos : Nat) :
    FwdInv dfa input anch ((Cache.searchUpdate pos).run c).2 sid k mat := by
  obtain ⟨p, hp⟩ : ∃ p, c.progress = some p := by
    cases hh : c.progress with
    | none => have := h.prog; rw [hh] at this; cases this
    | some p => exact ⟨p, rfl⟩
  obtain ⟨⟨hok, hprog, hK⟩, -⟩ := (Cache.search_ok dfa c pos h.cache).2 h.prog
  have e := searchUpdate_some c p pos hp
  rw [e] at hok hprog hK ⊢
  exact { cache := hok, tags := hK _ h.tags, held := h.held, prog := hprog, id := h.id, rep := h.rep,
          nostart := h.nostart, noprefix := h.noprefix, dead := h.dead }

/-- `FwdInv` for the copy `nextState_ghost` finds, in the cache after the transition. -/
theorem FwdInv.ghost {dfa : DFA} (hdfa : dfa.Wf) {input : Input} {anch : Bool} {c c' : Cache} {sid g : LazyStateID}
    {k : Nat} {mat : Option HalfMatch} (h : FwdInv dfa input anch c sid k mat) (hop : FwdOp dfa c c')
    (hI : Cache.IdOk dfa c' g) (h3 : 3 ≤ g.asUsizeUntagged / dfa.stride) (hs : g.isStart = false)
    (hg : dfa.getCachedState c' g = dfa.getCachedState c sid) : FwdInv dfa input anch c' g k mat := by
  refine ⟨hop.1.1, hop.2 h.tags, (fun h' => by rw [hs] at h'; cases h'), ?_, ⟨hI, Or.inl h3⟩, ?_, ?_, ?_, ?_⟩
  · have := hop.1.2; rw [this]; exact h.prog
  · rw [hg]; exact h.rep
  · rw [hg]; exact h.nostart
  · rw [hg]; exact h.noprefix
  · intro _ hd
    have := deadId_untagged dfa hdfa
    rw [hd, this, Nat.div_self (stride_pos' dfa)] at h3
    omega

/-- `FwdMid` for the ID `j` a transition gave, from `FwdInv` and `NextRes` on the cache after it (for the copy of the
state `sid` was in, `nextState_ghost`): the six step lemmas. -/
theorem mid_nd {dfa : DFA} (hN : FwdNfa dfa) {input : Input} {anch : Bool}
    (hanch : anch = dfa.nfa.isAlwaysStartAnchored) {c' : Cache} {g j : LazyStateID} {k : Nat}
    {mat : Option HalfMatch} (hk : k < input.end) (hinvg : FwdInv dfa input anch c' g k mat)
    (hnext : NextRes dfa c' (dfa.getCachedState c' g) input.haystack[k]! j) (hwk : FwdWk dfa c' j) :
    FwdMid dfa input anch c' j k mat := by
  have hqb : j.isQuit = false → dfa.quitset.contains input.haystack[k]! = false := fun hq => by
    cases h : dfa.quitset.contains input.haystack[k]!
    · rfl
    · have := hnext.2.1 h
      rw [hq] at this; cases this
  refine ⟨hwk.cache, hwk.tags, hwk.held, hwk.prog, ⟨hwk.id, hwk.nu, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rcases hwk.cases with h | h | h
    · exact Or.inl h.2
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · intro hvn hjq hjd hq1
    exact step_rep dfa input anch c' g j k mat hN hvn.1 hvn.2 hanch hk hinvg hnext (hqb hjq) hq1
  · intro hvn hjq ha hm
    exact (step_nostart_nq dfa input anch c' g j k mat hN hvn.1 hvn.2 hanch hk hinvg hnext (hqb hjq)).1 ha hm
  · intro hvn hjq ha hm
    exact (step_nostart_nq dfa input anch c' g j k mat hN hvn.1 hvn.2 hanch hk hinvg hnext (hqb hjq)).2 ha hm
  · intro hvn hjq
    refine ⟨fun hd => step_dead_post dfa input anch c' g j k mat hN hvn.1 hvn.2 hanch hk hinvg hnext (hqb hjq) hd,
      fun hm => step_match_some dfa input anch c' g j k mat hN hvn.1 hvn.2 hanch hk hinvg hnext (hqb hjq) hm,
      fun ha hs hmat p hsk hf => ?_, fun ha hs hmat p span S2 hsk hf hjmp hle hS2 hq' => ?_⟩
    · exact step_start_none dfa input anch c' g j k mat hN hvn.1 hvn.2 hanch hk hinvg hnext (hqb hjq) hs
        (held_ustart hwk.cache hwk.tags hs (hwk.held hs)) hmat ha p hsk hf
    · exact step_start_jump dfa input anch c' g j k mat hN hvn.1 hvn.2 hanch hk hinvg hnext (hqb hjq) hs
        (held_ustart hwk.cache hwk.tags hs (hwk.held hs)) hmat ha p span S2 hsk hf hjmp hle hS2 hq'

/-- `Search.step` is `nextState` with its error changed. -/
theorem step_run (dfa : DFA) (sid : LazyStateID) (b : UInt8) (n : Nat) (c : Cache) (j : LazyStateID)
    (hj : ((Search.step dfa sid b n).runOn c).1 = .ok j) :
    ((Search.step dfa sid b n).runOn c).2 = ((dfa.nextState sid b).runOn c).2 ∧
      ((dfa.nextState sid b).runOn c).1 = .ok j := by
  unfold Search.step at hj ⊢
  rw [runOn_adapt] at hj ⊢
  dsimp only at hj ⊢
  refine ⟨rfl, ?_⟩
  revert hj
  generalize ((dfa.nextState sid b).runOn c).1 = r
  cases r with
  | error e => intro hj; cases hj
  | ok a => intro hj; exact congrArg Except.ok (Except.ok.inj hj)

/-- **`FwdMid` after a transition** (the transition at `k`, on the cache `searchUpdate k` left): for every `j` the step
gives. The cache moves from `c` to `c'` (a clear moves the state of `sid` to a new ID), so the step lemmas are applied to
`c'` and a copy of `sid` (`nextState_ghost`). -/
theorem step_mid (dfa : DFA) (hN : FwdNfa dfa) (input : Input) (anch : Bool)
    (hanch : anch = dfa.nfa.isAlwaysStartAnchored) (c : Cache) (sid : LazyStateID) (k : Nat)
    (mat : Option HalfMatch) (hk : k < input.end) (hinv : FwdInv dfa input anch c sid k mat) (j : LazyStateID)
    (hj : ((Search.step dfa sid input.haystack[k]! k).runOn c).1 = .ok j) :
    FwdMid dfa input anch ((Search.step dfa sid input.haystack[k]! k).runOn c).2 j k mat := by
  obtain ⟨hop, hjw⟩ := wk_step dfa hN c sid input.haystack[k]! k (hinv.wk hN.hdfa)
  have hwk := hjw j hj
  obtain ⟨e2, e1⟩ := step_run dfa sid input.haystack[k]! k c j hj
  rw [e2] at hwk ⊢
  by_cases hd : sid = dfa.deadId
  · subst hd
    rw [nextState_dead dfa c _ hN.hdfa hinv.cache] at e1 hwk ⊢
    have hjd : j = dfa.deadId := (Except.ok.inj e1).symm
    subst hjd
    obtain ⟨-, -, -, -, h5, hdm, hdq, -⟩ := sentinel_tags dfa hN.hdfa
    refine ⟨hwk.cache, hwk.tags, hwk.held, hwk.prog, ⟨hwk.id, hwk.nu, hwk.cases.elim (fun h => Or.inl h.2) Or.inr⟩,
      ?_, ?_, ?_, ?_⟩
    · intro _ _ hne; exact absurd rfl hne
    · intro hvn _ ha hm
      refine hinv.nostart hvn ha ?_
      rcases hm with hm | hm
      · rw [hdm] at hm; cases hm
      · exact hm
    · intro hvn _ ha hm
      refine hinv.noprefix hvn ha ?_
      rcases hm with hm | hm
      · rw [hdm] at hm; cases hm
      · exact hm
    · intro hvn _
      exact ⟨fun _ => hinv.dead hvn rfl, (fun hm => by rw [hdm] at hm; cases hm),
        (fun _ hs => by rw [h5] at hs; cases hs), (fun _ hs => by rw [h5] at hs; cases hs)⟩
  · have h3 : 3 ≤ sid.asUsizeUntagged / dfa.stride := hinv.id.2.resolve_right hd
    have hsid : Cache.IdOk dfa c sid ∧ 3 ≤ sid.asUsizeUntagged / dfa.stride := ⟨hinv.id.1, h3⟩
    obtain ⟨hP, hK, hR⟩ := DFA.nextState_spec dfa sid input.haystack[k]! c hN.hdfa hN.hwf hN.hsz hinv.cache hsid
      hinv.held
    obtain ⟨g, hgI, hg3, hgs, hgg⟩ := nextState_ghost dfa sid input.haystack[k]! c hN.hdfa hN.hwf hN.hsz hinv.cache
      hsid j e1
    have hinvg := hinv.ghost hN.hdfa (FwdOp.of_keeps ⟨hP, hK⟩) hgI hg3 hgs hgg
    obtain ⟨hI, -, hq1, hq2⟩ := hR j e1
    exact mid_nd hN hanch hk hinvg ⟨hI, hq1, fun hq => by rw [hgg]; exact hq2 hq⟩ hwk

/-- The end of the span: `fwdFinish` from a `FwdInv` at `input.end` answers `FwdPost` (the dead ID by `eoiFwd_dead` and
`FwdInv.dead`, every other ID by `eoiFwd_spec_tagged`, which does not ask for an untagged ID). -/
theorem fwdFinish_post (dfa : DFA) (hN : FwdNfa dfa) (input : Input) (anch : Bool)
    (hanch : anch = dfa.nfa.isAlwaysStartAnchored) (c : Cache) (sid : LazyStateID) (mat : Option HalfMatch)
    (hinv : FwdInv dfa input anch c sid input.end mat) (hv : input.Valid) (hno : input.anchored = .no) :
    ∀ m, ((Search.fwdFinish dfa input sid mat).runOn c).1 = .ok m → FwdPost dfa.nfa input m := by
  intro m hm
  unfold Search.fwdFinish at hm
  simp only [runOn_bind] at hm
  by_cases hd : sid = dfa.deadId
  · subst hd
    rw [eoiFwd_dead dfa input c mat hN.hdfa hinv.cache] at hm
    simp only [runOn_lift, runOn_pure] at hm
    exact (Except.ok.inj hm) ▸ hinv.dead ⟨hv, hno⟩ rfl
  · have hsp := (eoiFwd_spec_tagged dfa input anch c sid mat hN hanch hinv hd).2.2 hv hno
    generalize hr : (Search.eoiFwd dfa input sid mat).runOn c = r at hsp hm
    obtain ⟨r1, c1⟩ := r
    cases r1 with
    | error e => cases hm
    | ok x =>
      obtain ⟨s, last⟩ := x
      simp only [runOn_lift, runOn_pure] at hm
      exact (Except.ok.inj hm) ▸ hsp (s, last) rfl

theorem fwdLoop_spec (dfa : DFA) (input : Input) (anch : Bool) (pre : Option Util.Prefilter)
    (earliest univ : Bool) (k : Nat) (hN : FwdNfa dfa) (hanch : anch = dfa.nfa.isAlwaysStartAnchored)
    (hno : input.anchored = .no) (hearly : earliest = input.earliest) (huni : univ = dfa.nfa.lookSetPrefixAny.isEmpty)
    (IH : ∀ k', k < k' → FwdLoopOk dfa input anch pre earliest univ k') :
    FwdLoopOk dfa input anch pre earliest univ k := by
  intro hk c sid mat hinv
  refine ⟨fwdLoop_out dfa hN input hno pre earliest univ k c sid mat (hinv.wk hN.hdfa), ?_⟩
  intro hFI m hm
  have hv := hFI.hv
  rw [Search.fwdLoop.eq_def] at hm
  by_cases hat : k < input.end
  · simp only [hat, ↓reduceDIte] at hm
    by_cases ht : sid.isTagged = true
    · simp only [ht, ↓reduceIte, runOn_bind, runOn_lift] at hm
      have hmidf := step_mid dfa hN input anch hanch _ sid k mat hat (hinv.update k)
      generalize hr : (Search.step dfa sid input.haystack[k]! k).runOn ((Cache.searchUpdate k).run c).2 = r at hmidf hm
      obtain ⟨r1, c1⟩ := r
      cases r1 with
      | error e => cases hm
      | ok j =>
        exact (fwdAfter_spec dfa input anch pre earliest univ k j mat c1 hat hN hanch hno hearly huni IH
          (hmidf j rfl)).2 hFI m hm
    · simp only [ht, Bool.false_eq_true, ↓reduceIte, runOn_bind, runOn_get] at hm
      have hu : sid.isTagged = false := by simpa using ht
      obtain ⟨hp1, hp2, hs0, hs1⟩ := scanFwd_spec dfa input anch c k sid mat hN hv hno hanch hat hinv hu
      obtain ⟨-, -, -, -, hwst⟩ := wk_scan dfa hN c input.haystack input.end k sid (hinv.wk hN.hdfa) hu
      rw [← scanFwdFast_eq dfa c input.haystack input.end k sid] at hp1 hp2 hs0 hs1 hwst
      by_cases hst : (Search.scanFwdFast dfa.classes.classes c.trans input.haystack input.end k sid).stopped = true
      · obtain ⟨hpos, hinvp, -, -, hnx⟩ := hs1 hst
        obtain ⟨-, hwn⟩ := hwst hst
        simp only [hst, Bool.not_true, Bool.false_eq_true, ↓reduceDIte] at hm
        by_cases hunk : (Search.scanFwdFast dfa.classes.classes c.trans input.haystack input.end k sid).next.isUnknown = true
        · simp only [hunk, ↓reduceIte, runOn_bind, runOn_lift] at hm
          have hmidf := step_mid dfa hN input anch hanch _
            (Search.scanFwdFast dfa.classes.classes c.trans input.haystack input.end k sid).prev
            (Search.scanFwdFast dfa.classes.classes c.trans input.haystack input.end k sid).pos mat hpos
            (hinvp.update (Search.scanFwdFast dfa.classes.classes c.trans input.haystack input.end k sid).pos)
          generalize hr : (Search.step dfa (Search.scanFwdFast dfa.classes.classes c.trans input.haystack input.end k sid).prev
            input.haystack[(Search.scanFwdFast dfa.classes.classes c.trans input.haystack input.end k sid).pos]!
            (Search.scanFwdFast dfa.classes.classes c.trans input.haystack input.end k sid).pos).runOn
              ((Cache.searchUpdate (Search.scanFwdFast dfa.classes.classes c.trans input.haystack input.end k sid).pos).run c).2 = r
            at hmidf hm
          obtain ⟨r1, c1⟩ := r
          cases r1 with
          | error e => cases hm
          | ok j =>
            exact (fwdAfter_spec dfa input anch pre earliest univ (Search.scanFwdFast dfa.classes.classes c.trans input.haystack input.end k sid).pos j mat c1 hpos hN hanch hno hearly huni
              (fun k' h => IH k' (by omega)) (hmidf j rfl)).2 hFI m hm
        · simp only [hunk, Bool.false_eq_true, ↓reduceIte] at hm
          have hmid := mid_nd hN hanch hpos hinvp (hnx.resolve_left hunk) (hwn.resolve_left hunk)
          exact (fwdAfter_spec dfa input anch pre earliest univ (Search.scanFwdFast dfa.classes.classes c.trans input.haystack input.end k sid).pos (Search.scanFwdFast dfa.classes.classes c.trans input.haystack input.end k sid).next mat c hpos hN hanch hno hearly huni
            (fun k' h => IH k' (by omega)) hmid).2 hFI m hm
      · have hst' : (Search.scanFwdFast dfa.classes.classes c.trans input.haystack input.end k sid).stopped = false := by
          simpa using hst
        simp only [hst', Bool.not_false, ↓reduceDIte] at hm
        obtain ⟨-, -, hinvn⟩ := hs0 hst'
        exact fwdFinish_post dfa hN input anch hanch c _ mat hinvn hv hno m hm
  · simp only [hat, ↓reduceDIte] at hm
    have hke : k = input.end := by omega
    subst hke
    exact fwdFinish_post dfa hN input anch hanch c sid mat hinv hv hno m hm


/-- info: 'Leangrep.RegexAutomata.Hybrid.fwdLoop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fwdLoop_spec

theorem fwd_spec (dfa : DFA) (input : Input) (anch : Bool) (pre : Option Util.Prefilter)
    (earliest univ : Bool) (hN : FwdNfa dfa) (hanch : anch = dfa.nfa.isAlwaysStartAnchored)
    (hno : input.anchored = .no) (hearly : earliest = input.earliest) (huni : univ = dfa.nfa.lookSetPrefixAny.isEmpty) :
    ∀ k, FwdLoopOk dfa input anch pre earliest univ k := by
  suffices h : ∀ n k, input.end + 1 - k = n → FwdLoopOk dfa input anch pre earliest univ k from fun k => h _ k rfl
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro k hn
    by_cases hk : k ≤ input.end
    · exact fwdLoop_spec dfa input anch pre earliest univ k hN hanch hno hearly huni
        (fun k' hk' => ih (input.end + 1 - k') (by omega) k' rfl)
    · exact fun h => absurd h hk


/-- info: 'Leangrep.RegexAutomata.Hybrid.fwd_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fwd_spec

/-! ## P20.17o2 (session 435): `findFwdImp_spec` and `trySearchFwd_inv`

The loop's entry (`initFwd`, the prefilter's first candidate, `searchStart`) and `trySearchFwd`. -/
theorem init_gen (dfa : DFA) (hN : FwdNfa dfa) (inp : Input) (hA : inp.anchored = .no) (c : Cache)
    (hc : FwdOut dfa c) :
    FwdOp dfa c ((Search.initFwd dfa inp).runOn c).2 ∧
      ∀ j, ((Search.initFwd dfa inp).runOn c).1 = .ok j →
        Cache.IdOk dfa ((Search.initFwd dfa inp).runOn c).2 j ∧
        Cache.Held dfa ((Search.initFwd dfa inp).runOn c).2 j ∧ j.isUnknown = false ∧
        dfa.getCachedState ((Search.initFwd dfa inp).runOn c).2 j =
          startState0 dfa.nfa dfa.nfa.startUnanchored
            (startOfLB dfa.nfa (Util.Start.Config.fromInputForward inp).lookBehind) ∧
        (∀ b, (Util.Start.Config.fromInputForward inp).lookBehind = some b → dfa.quitset.contains b = false) := by
  have hA' : (Util.Start.Config.fromInputForward inp).anchored = .no := hA
  obtain ⟨hP, hK, hR⟩ := DFA.startState_spec dfa (Util.Start.Config.fromInputForward inp) c hN.hdfa
    hN.hwf hN.hsz hc.1 (Or.inl hA')
  have hU := ss_notUnknown dfa (Util.Start.Config.fromInputForward inp) c hN.hdfa hN.hwf hN.hsz
    hc.1 (Or.inl hA')
  have hop : FwdOp dfa c ((dfa.startState (Util.Start.Config.fromInputForward inp)).runOn c).2 :=
    ⟨hP, hK dfa.UStart (Or.inr fun st => ⟨st, by rw [hA']; rfl⟩)⟩
  unfold Search.initFwd DFA.startStateForward
  rw [runOn_adapt]
  dsimp only
  refine ⟨hop, fun j hj => ?_⟩
  generalize hr : ((dfa.startState (Util.Start.Config.fromInputForward inp)).runOn c).1 = r at hj
  cases r with
  | error e => cases hj
  | ok a =>
    have := Except.ok.inj hj
    subst this
    obtain ⟨hI, hH, hS⟩ := hR a hr
    refine ⟨hI, hH, hU a hr, ?_, ss_lb_quit dfa _ c a (Or.inl hA') hr⟩
    rw [hS]
    simp only [DFA.startIdOf, hA']


theorem searchStart_eq (c : Cache) (pos : Nat) :
    ∃ b, ((Cache.searchStart pos).run c).2 = { c with bytesSearched := b, progress := some ⟨pos, pos⟩ } := by
  unfold Cache.searchStart
  cases h : c.progress <;> exact ⟨_, rfl⟩

theorem gcs_start (dfa : DFA) (c : Cache) (pos : Nat) (j : LazyStateID) :
    dfa.getCachedState ((Cache.searchStart pos).run c).2 j = dfa.getCachedState c j := by
  obtain ⟨b, e⟩ := searchStart_eq c pos
  rw [e]; rfl

/-- `Cache.searchStart` keeps the weak invariant's cache facts and puts a search in progress. -/
theorem FwdWk.start (dfa : DFA) (c : Cache) (pos : Nat) (hok : Cache.Ok dfa c)
    (htags : Cache.StartTagged dfa c dfa.UStart) (j : LazyStateID) (hI : Cache.IdOk dfa c j)
    (hH : j.isStart = true → Cache.Held dfa c j) (hn : j.isUnknown = false) :
    FwdWk dfa ((Cache.searchStart pos).run c).2 j := by
  obtain ⟨⟨hok2, hprog, hK⟩, -⟩ := Cache.search_ok dfa c pos hok
  obtain ⟨b, e⟩ := searchStart_eq c pos
  rw [e] at hok2 hprog hK ⊢
  exact ⟨hok2, hK _ htags, hH, hprog, hI, hn⟩

/-- `FwdInv` after `Cache.searchStart` for an ID the cache already had (what `findFwdImp` starts the loop with). -/
theorem FwdInv.start {dfa : DFA} {input : Input} {anch : Bool} {c : Cache} {j : LazyStateID} {k : Nat} (pos : Nat)
    (hok : Cache.Ok dfa c) (htags : Cache.StartTagged dfa c dfa.UStart) (hH : j.isStart = true → Cache.Held dfa c j)
    (hid : Cache.IdOk dfa c j ∧ (3 ≤ j.asUsizeUntagged / dfa.stride ∨ j = dfa.deadId))
    (hrep : input.Valid ∧ input.anchored = .no →
      (k < input.haystack.size → dfa.quitset.contains input.haystack[k]! = false) →
        ∃ th rs, Rep dfa.nfa input anch k (dfa.getCachedState c j) none th rs)
    (hdead : input.Valid ∧ input.anchored = .no → j = dfa.deadId → FwdPost dfa.nfa input none) :
    FwdInv dfa input anch ((Cache.searchStart pos).run c).2 j k none := by
  obtain ⟨⟨hok2, hprog, hK⟩, -⟩ := Cache.search_ok dfa c pos hok
  obtain ⟨b, e⟩ := searchStart_eq c pos
  rw [e] at hok2 hprog hK ⊢
  exact ⟨hok2, hK _ htags, hH, hprog, hid, hrep, fun _ _ h => by simp at h, fun _ _ h => by simp at h, hdead⟩

/-- A prefilter that finds no candidate from `input.start` leaves no match. -/
theorem find_none_post (dfa : DFA) (input : Input) (p : Util.Prefilter)
    (hskip : PrefilterSkips p input (dfa.nfa.Starts input)) (hse : input.start ≤ input.end)
    (hf : p.find input.haystack ⟨input.start, input.end⟩ = none) : FwdPost dfa.nfa input none := by
  have h0 := hskip input.start (Nat.le_refl _) hse
  rw [hf] at h0
  dsimp only at h0
  have hnone : ∀ pid s e, ¬ dfa.nfa.InputMatch input pid s e := fun pid s e hm => h0 s hm.1 ⟨pid, e, hm⟩
  refine ⟨fun _ => by simpa [NFA.HalfSpec] using hnone, ?_⟩
  simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
  rintro ⟨pid, s, e, h⟩
  exact hnone pid s e h

/-- An input whose span ends before it starts has no match (`NFA.Path.pos_le`). -/
theorem done_post (nfa : NFA) (input : Input) (h : input.end < input.start) : FwdPost nfa input none := by
  have hnone : ∀ pid s e, ¬ nfa.InputMatch input pid s e := by
    intro pid s e hm
    obtain ⟨h1, h2, h3⟩ := hm
    have hle : s ≤ e := by
      revert h3
      generalize input.anchored = a
      cases a with
      | no => rintro ⟨m, hp, -⟩; exact NFA.Path.pos_le hp
      | yes => rintro ⟨-, m, hp, -⟩; exact NFA.Path.pos_le hp
      | pattern p => rintro ⟨-, -, sid, -, m, hp, -⟩; exact NFA.Path.pos_le hp
    omega
  refine ⟨fun _ => by simpa [NFA.HalfSpec] using hnone, ?_⟩
  simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
  rintro ⟨pid, s, e, h⟩
  exact hnone pid s e h

theorem lb_eq0 (input : Input) (hv : input.Valid) (hlt : input.haystackStart < input.start)
    (hse : input.start ≤ input.end) :
    (Util.Start.Config.fromInputForward input).lookBehind = some input.haystack[input.start - 1]! := by
  unfold Util.Start.Config.fromInputForward
  dsimp only
  have hne : ¬ (input.start == input.haystackStart) = true := by
    simp only [beq_iff_eq]; omega
  rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]
  have h1 : input.end ≤ input.haystack.size := hv.end_le
  have : input.start - 1 < input.haystack.size := by
    have : input.end = input.span.end := rfl
    have : input.start = input.span.start := rfl
    omega
  simp [this]

theorem getCachedState_quitId (dfa : DFA) (c : Cache) (hdfa : dfa.Wf) (hc : Cache.Ok dfa c) :
    dfa.getCachedState c dfa.quitId = State.dead := by
  rw [getCachedState_eq, quitId_untagged dfa hdfa, Nat.mul_div_cancel _ (stride_pos' dfa)]
  exact hc.sentinels.2.2.1


theorem quitId_tagged (dfa : DFA) : dfa.quitId.isTagged = true := by
  cases h : dfa.quitId.isTagged
  · have := (LazyStateID.untagged_flags _ h).2.2.2.1
    have hQ : dfa.quitId.isQuit = true := LazyStateID.isQuit_toQuit _
    rw [hQ] at this; cases this
  · rfl

/-- From the quit ID the loop answers an error, or the match it was given. -/
theorem fwdLoop_quit (dfa : DFA) (hN : FwdNfa dfa) (input : Input) (pre : Option Util.Prefilter) (earliest univ : Bool)
    (k : Nat) (mat : Option HalfMatch) (c : Cache) (hc : Cache.Ok dfa c) (hp : c.progress.isSome = true) :
    ∀ m, ((Search.fwdLoop dfa input pre earliest univ k dfa.quitId mat).runOn c).1 = .ok m → m = mat := by
  intro m hm
  obtain ⟨-, -, -, -, -, -, -, hqs, hqm, hqd, -⟩ := sentinel_tags dfa hN.hdfa
  have hqt := quitId_tagged dfa
  have hQ : dfa.quitId.isQuit = true := LazyStateID.isQuit_toQuit _
  rw [Search.fwdLoop.eq_def] at hm
  by_cases hat : k < input.end
  · simp only [hat, ↓reduceDIte, hqt, ↓reduceIte, runOn_bind, runOn_lift] at hm
    have hc2 := ((Cache.search_ok dfa c k hc).2 hp).1.1
    unfold Search.step at hm
    rw [runOn_adapt, nextState_quit dfa _ _ hN.hdfa hc2] at hm
    dsimp only at hm
    rw [Search.fwdAfter.eq_def] at hm
    dsimp only at hm
    simp only [hqt, ↓reduceIte, hqs, Bool.false_eq_true, hqm, hqd, hQ, runOn_bind, runOn_lift, runOn_throw] at hm
    cases hm
  · simp only [hat, ↓reduceDIte] at hm
    unfold Search.fwdFinish at hm
    simp only [runOn_bind] at hm
    generalize hr : (Search.eoiFwd dfa input dfa.quitId mat).runOn c = r at hm
    obtain ⟨r1, c1⟩ := r
    cases r1 with
    | error e => cases hm
    | ok x =>
      obtain ⟨s, last⟩ := x
      simp only [runOn_lift, runOn_pure] at hm
      have hm' := Except.ok.inj hm
      subst hm'
      by_cases hlt : input.end < input.haystack.size
      · obtain ⟨j, hj1, hj2, hj3, hj4⟩ := (eoiFwd_run_lt dfa input dfa.quitId mat c hlt).2 (s, last) (by rw [hr])
        rw [nextState_quit dfa _ _ hN.hdfa hc] at hj1
        have := Except.ok.inj hj1
        subst this
        rcases hj3 with h | h
        · rw [hqm] at h; cases h
        · rw [hQ] at h; cases h
      · obtain ⟨j, hj1, hj2, hj4⟩ := (eoiFwd_run_ge dfa input dfa.quitId mat c hlt).2 (s, last) (by rw [hr])
        rw [(nextEoiState_sentinel dfa c hN.hdfa hc).2] at hj1
        have := Except.ok.inj hj1
        subst this
        simp only [hqm] at hj4; exact hj4


/-- The loop's entry at `input.start` in the start state of the search (not the quit ID): `FwdInv`. -/
theorem entry_inv (dfa : DFA) (input : Input) (hN : FwdNfa dfa) (hse : input.start ≤ input.end) (c : Cache)
    (hok : Cache.Ok dfa c) (htags : Cache.StartTagged dfa c dfa.UStart) (sid : LazyStateID)
    (hI : Cache.IdOk dfa c sid) (hH : sid.isStart = true → Cache.Held dfa c sid) (hnu : sid.isUnknown = false)
    (hnq : sid ≠ dfa.quitId)
    (hS : dfa.getCachedState c sid = startState0 dfa.nfa dfa.nfa.startUnanchored
      (startOfLB dfa.nfa (Util.Start.Config.fromInputForward input).lookBehind))
    (hlbq : ∀ b, (Util.Start.Config.fromInputForward input).lookBehind = some b → dfa.quitset.contains b = false) :
    FwdInv dfa input dfa.nfa.isAlwaysStartAnchored ((Cache.searchStart input.start).run c).2 sid input.start none := by
  have hid : 3 ≤ sid.asUsizeUntagged / dfa.stride ∨ sid = dfa.deadId := by
    by_cases hr : 3 ≤ sid.asUsizeUntagged / dfa.stride
    · exact Or.inl hr
    · rcases hI.2.2.2.2.2.2 (by omega) with h | h | h
      · rw [hnu] at h; cases h
      · exact Or.inr (hI.2.2.2.2.1 h)
      · exact absurd (hI.2.2.2.2.2.1 h) hnq
  refine FwdInv.start _ hok htags hH ⟨hI, hid⟩ ?_ ?_
  · intro hvn hg
    have hq : dfa.nfa.lookSetAny.containsWordUnicode = true →
        (input.start < input.haystack.size → input.haystack[input.start]! < 0x80) ∧
        (input.haystackStart < input.start → input.haystack[input.start - 1]! < 0x80) := fun hww =>
      ⟨fun hlt => lt128 hN hww _ (hg hlt),
       fun hlt => lt128 hN hww _ (hlbq _ (lb_eq0 input hvn.1 hlt hse))⟩
    obtain ⟨th, h⟩ := startBuilder_rep dfa.nfa input dfa.nfa.isAlwaysStartAnchored {}
      (Leangrep.RegexAutomata.Util.SparseSet.new dfa.nfa.states.size) hN.hwf hN.hsz hN.hpre hN.hsum hN.hrev hvn.1 hse
      hvn.2 hN.hsa rfl hq (sparseSet_new_wf _ hN.hsz).1 rfl
    rw [hS]
    exact ⟨th, none, h⟩
  · intro hvn hd
    have hd' : startState0 dfa.nfa dfa.nfa.startUnanchored
        (startOfLB dfa.nfa (Util.Start.Config.fromInputForward input).lookBehind) = State.dead := by
      rw [← hS, hd]; exact getCachedState_deadId dfa c hN.hdfa hok
    exact start_dead_post dfa input _ hN hvn.1 hvn.2 rfl hse hd'


theorem findFwdImp_spec (dfa : DFA) (input : Input) (pre : Option Util.Prefilter) (earliest : Bool) (c : Cache)
    (hN : FwdNfa dfa) (hno : input.anchored = .no) (hearly : earliest = input.earliest) (hc : FwdOut dfa c) :
    FwdOut dfa ((Search.findFwdImp dfa input pre earliest).runOn c).2 ∧
      (FwdIn dfa input pre → input.start ≤ input.end → ∀ m,
        ((Search.findFwdImp dfa input pre earliest).runOn c).1 = .ok m → FwdPost dfa.nfa input m) := by
  obtain ⟨hop1, hr1⟩ := init_gen dfa hN input hno c hc
  unfold Search.findFwdImp
  simp only [runOn_bind]
  generalize hr : (Search.initFwd dfa input).runOn c = r at hop1 hr1 ⊢
  obtain ⟨r1, c1⟩ := r
  dsimp only at hop1 hr1
  have hc1 : FwdOut dfa c1 := ⟨hop1.1.1, hop1.2 hc.2⟩
  cases r1 with
  | error e => exact ⟨hc1, fun _ _ m hm => by cases hm⟩
  | ok sid =>
    obtain ⟨hI, hH, hnu, hS, hlbq⟩ := hr1 sid rfl
    dsimp only
    cases pre with
    | none =>
      simp only [runOn_bind, runOn_lift]
      have hw := FwdWk.start dfa c1 input.start hc1.1 hc1.2 sid hI (fun _ => hH) hnu
      refine ⟨fwdLoop_out dfa hN input hno none earliest _ input.start _ sid none hw, ?_⟩
      intro hFI hse m hm
      by_cases hq : sid = dfa.quitId
      · subst hq
        have hm0 := fwdLoop_quit dfa hN input none earliest _ input.start none _ hw.cache hw.prog m hm
        subst hm0
        have hd : startState0 dfa.nfa dfa.nfa.startUnanchored
            (startOfLB dfa.nfa (Util.Start.Config.fromInputForward input).lookBehind) = State.dead := by
          rw [← hS]; exact getCachedState_quitId dfa c1 hN.hdfa hc1.1
        exact start_dead_post dfa input _ hN hFI.hv hno rfl hse hd
      · exact (fwd_spec dfa input _ none earliest _ hN rfl hno hearly rfl input.start hse _ sid none
          (entry_inv dfa input hN hse c1 hc1.1 hc1.2 sid hI (fun _ => hH) hnu hq hS hlbq)).2 hFI m hm
    | some p =>
      dsimp only
      cases hf : p.find input.haystack ⟨input.start, input.end⟩ with
      | none =>
        simp only [runOn_pure]
        exact ⟨hc1, fun hFI hse m hm => by
          have := Except.ok.inj hm
          subst this
          exact find_none_post dfa input p (hFI.hskip p rfl) hse hf⟩
      | some span =>
        dsimp only
        have hAx : FwdIn dfa input (some p) → dfa.nfa.isAlwaysStartAnchored = false := fun hFI => by
          cases ha : dfa.nfa.isAlwaysStartAnchored
          · rfl
          · have := hFI.hapre ha; cases this
        have hnex : FwdIn dfa input (some p) → dfa.nfa.startAnchored ≠ dfa.nfa.startUnanchored := fun hFI h => by
          have : dfa.nfa.isAlwaysStartAnchored = true := (stateID_beq_iff _ _).mpr h
          rw [hAx hFI] at this; cases this
        have hjump : FwdIn dfa input (some p) → input.start ≤ input.end → input.start ≤ span.start := fun hFI hse => by
          have h0 := hFI.hskip p rfl input.start (Nat.le_refl _) hse
          rw [hf] at h0; exact h0.1
        have hle : FwdIn dfa input (some p) → input.start ≤ input.end → span.start ≤ input.end := fun hFI hse =>
          hFI.hle p rfl input.start span (Nat.le_refl _) hse hf
        by_cases hu : (!dfa.nfa.lookSetPrefixAny.isEmpty) = true
        · simp only [Search.prefilterRestart, hu, ↓reduceIte, runOn_bind]
          have hr2 := init_gen dfa hN (input.setStart span.start) (setStart_anchored input span.start hno) c1 hc1
          generalize hr' : (Search.initFwd dfa (input.setStart span.start)).runOn c1 = r' at hr2 ⊢
          obtain ⟨r2, c1'⟩ := r'
          dsimp only at hr2 ⊢
          have hc1' : FwdOut dfa c1' := ⟨hr2.1.1.1, hr2.1.2 hc1.2⟩
          cases r2 with
          | error e => exact ⟨hc1', fun _ _ m hm => by cases hm⟩
          | ok sid2 =>
            obtain ⟨hI2, hH2, hnu2, hS2, hlbq2⟩ := hr2.2 sid2 rfl
            simp only [runOn_lift]
            have hw := FwdWk.start dfa c1' span.start hc1'.1 hc1'.2 sid2 hI2 (fun _ => hH2) hnu2
            refine ⟨fwdLoop_out dfa hN input hno (some p) earliest _ span.start _ sid2 none hw, ?_⟩
            intro hFI hse m hm
            have hv := hFI.hv
            have hmem := ustart_prefix dfa.nfa (dfa.getCachedState c1' sid2) hN.hwf hN.hsz hN.hpre (hnex hFI) ⟨_, hS2⟩
            have hnd : dfa.getCachedState c1' sid2 ≠ State.dead := fun h => by
              rw [h, dead_ids] at hmem; cases hmem
            have hrow : 3 ≤ sid2.asUsizeUntagged / dfa.stride :=
              row_of_ne_dead hw.cache (by rw [gcs_start]; exact hnd)
            have hinv := jump_inv hN (input := input) (anch := dfa.nfa.isAlwaysStartAnchored) span.start
              (dfa.getCachedState ((Cache.searchStart span.start).run c1').2 sid2) hw rfl hrow
              (fun hq => entry_jump_rep dfa input _ p span _ _ hN hv hno rfl hse (hAx hFI) (hFI.hskip p rfl) rfl hf
                (hjump hFI hse) (hle hFI hse) (Or.inr (by rw [gcs_start]; exact hS2)) hq)
              (fun hww _ hlt => lt128 hN hww _ (hlbq2 _ (lb_eq input hv span.start (hle hFI hse) hlt)))
            exact (fwd_spec dfa input _ (some p) earliest _ hN rfl hno hearly rfl span.start (hle hFI hse) _ sid2 none
              hinv).2 hFI m hm
        · simp only [hu, Bool.false_eq_true, ↓reduceIte, runOn_bind, runOn_lift]
          have hpe : dfa.nfa.lookSetPrefixAny.isEmpty = true := by simpa using hu
          have hw := FwdWk.start dfa c1 span.start hc1.1 hc1.2 sid hI (fun _ => hH) hnu
          refine ⟨fwdLoop_out dfa hN input hno (some p) earliest _ span.start _ sid none hw, ?_⟩
          intro hFI hse m hm
          have hv := hFI.hv
          have hmem := ustart_prefix dfa.nfa (dfa.getCachedState c1 sid) hN.hwf hN.hsz hN.hpre (hnex hFI) ⟨_, hS⟩
          have hnd : dfa.getCachedState c1 sid ≠ State.dead := fun h => by
            rw [h, dead_ids] at hmem; cases hmem
          have hrow : 3 ≤ sid.asUsizeUntagged / dfa.stride :=
            row_of_ne_dead hw.cache (by rw [gcs_start]; exact hnd)
          have hinv := jump_inv hN (input := input) (anch := dfa.nfa.isAlwaysStartAnchored) span.start
            (dfa.getCachedState ((Cache.searchStart span.start).run c1).2 sid) hw rfl hrow
            (fun hq => entry_jump_rep dfa input _ p span _ _ hN hv hno rfl hse (hAx hFI) (hFI.hskip p rfl) rfl hf
              (hjump hFI hse) (hle hFI hse) (Or.inl ⟨hpe, by rw [gcs_start]; exact hS⟩) hq)
            (fun _ h => by rw [hpe] at h; cases h)
          exact (fwd_spec dfa input _ (some p) earliest _ hN rfl hno hearly rfl span.start (hle hFI hse) _ sid none
            hinv).2 hFI m hm

/-- info: 'Leangrep.RegexAutomata.Hybrid.findFwdImp_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms findFwdImp_spec

theorem trySearchFwd_inv (dfa : DFA) (input : Input) (c : Cache) (hN : FwdNfa dfa) (hutf8 : dfa.nfa.utf8 = false)
    (hno : input.anchored = .no) (hc : FwdOut dfa c) :
    FwdOut dfa ((dfa.trySearchFwd input).runOn c).2 ∧
      (FwdIn dfa input dfa.config.getPrefilter → ∀ m, ((dfa.trySearchFwd input).runOn c).1 = .ok m →
        FwdPost dfa.nfa input m) := by
  have hu : (dfa.nfa.hasEmpty && dfa.nfa.isUtf8) = false := by
    simp [NFA.isUtf8, hutf8]
  have key : (dfa.trySearchFwd input).runOn c = (Search.findFwd dfa input).runOn c := by
    unfold DFA.trySearchFwd
    simp only [hu, runOn_bind]
    generalize (Search.findFwd dfa input).runOn c = r
    obtain ⟨r1, c1⟩ := r
    cases r1 with
    | error e => rfl
    | ok x => cases x <;> rfl
  rw [key]
  unfold Search.findFwd
  by_cases hd : input.isDone = true
  · simp only [hd, ↓reduceIte, runOn_pure]
    refine ⟨hc, fun _ m hm => ?_⟩
    have := Except.ok.inj hm
    subst this
    exact done_post _ _ (by simpa [Input.isDone, Input.start, Input.end] using hd)
  · have hse : input.start ≤ input.end := by simpa [Input.isDone, Input.start, Input.end] using hd
    have hpre : (if input.getAnchored.isAnchored then none else dfa.config.getPrefilter) = dfa.config.getPrefilter := by
      simp [Input.getAnchored, hno, Anchored.isAnchored]
    simp only [hd, Bool.false_eq_true, ↓reduceIte, hpre]
    have := findFwdImp_spec dfa input dfa.config.getPrefilter input.getEarliest c hN hno rfl hc
    exact ⟨this.1, fun hFI m hm => this.2 hFI hse m hm⟩

/-- info: 'Leangrep.RegexAutomata.Hybrid.trySearchFwd_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms trySearchFwd_inv

/-- primary-spec (A6): when the forward lazy DFA answers, its answer meets the NFA's specification. -/
theorem DFA.trySearchFwd_spec (comp : Compiler) (hirs : Array RegexSyntax.Hir) (cfg : Config) (nfa : NFA) (dfa : DFA)
    (hcomp : comp.compile hirs = .ok nfa) (hwfh : ∀ h ∈ hirs.toList, h.WF)
    (hrevc : comp.config.getReverse = false) (hok : (Builder.new.configure cfg).buildFromNfa nfa = .ok dfa)
    (hwf : nfa.WF) (hsa : nfa.StartsAnchored)
    (hapre : nfa.startAnchored = nfa.startUnanchored → cfg.getPrefilter = none)
    (hutf8 : nfa.utf8 = false) (hrev : nfa.reverse = false) (hkind : cfg.getMatchKind = .leftmostFirst)
    (hun : ∀ (hay : ByteArray) (hs s0 e : Nat) (pid : PatternID), hs ≤ s0 →
      (NFA.AcceptsFrom nfa hay hs nfa.startUnanchored pid s0 e ↔
        ∃ s, s0 ≤ s ∧ (s = s0 ∨ s ≤ hay.size) ∧ NFA.AcceptsFrom nfa hay hs nfa.startAnchored pid s e)) :
    ∃ Inv : Cache → Prop, Inv (Cache.new dfa) ∧
      ∀ input c, Inv c → input.anchored = .no →
        Inv ((dfa.trySearchFwd input).run c).2 ∧
        (input.Valid →
          (∀ pre, cfg.getPrefilter = some pre → PrefilterSkips pre input (nfa.Starts input)) →
          ∀ m, ((dfa.trySearchFwd input).run c).1 = .ok m →
            (input.earliest = false → nfa.HalfSpec input m) ∧
            (m.isSome ↔ ∃ pid s e, nfa.InputMatch input pid s e)) := by
  obtain ⟨hnfa, hcfg, hdfaW⟩ := buildFromNfa_wf cfg nfa dfa hok
  have hq := buildFromNfa_quit cfg nfa dfa hok
  have hsz := compile_size comp hirs hwfh hrevc nfa hcomp
  have hpre := compile_prefixShape comp hirs hwfh hrevc nfa hcomp
  have hsum := compile_lookSummary comp hirs nfa hcomp
  have hpl := compile_prefixLooks comp hirs hwfh hrevc nfa hcomp
  have hbyte := compile_byteSummary comp hirs nfa hcomp
  have hpid := compile_matchPids comp hirs hwfh hrevc nfa hcomp
  subst hnfa
  subst hcfg
  have hN : FwdNfa dfa := ⟨hdfaW, hwf, hsz, hpre, hsum, hpl, hbyte, hrev, hkind, hsa, hpid, hq⟩
  refine ⟨FwdOut dfa, fwdOut_new dfa hdfaW hsz, ?_⟩
  intro input c hc hno
  obtain ⟨h1, h2⟩ := trySearchFwd_inv dfa input c hN hutf8 hno hc
  refine ⟨h1, fun hv hskip m hm => ?_⟩
  have hFI : FwdIn dfa input dfa.config.getPrefilter :=
    ⟨hv, hno, hskip,
      fun p hp pos sp _ hpos hf =>
        prefilter_find_le p input.haystack ⟨pos, input.end⟩ sp hv.end_le hv.size_lt hf,
      fun ha => hapre ((stateID_beq_iff _ _).mp ha)⟩
  exact h2 hFI m hm

/-- info: 'Leangrep.RegexAutomata.Hybrid.DFA.trySearchFwd_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DFA.trySearchFwd_spec

end Leangrep.RegexAutomata.Hybrid
