import PROOF.LeangrepProofs.RegexAutomata.Hybrid.SearchEnd

/-!
# The forward search on a cache it only reads (PLAN.md Phase 21, step 2)

`fwdLoopRO`, `fwdAfterRO` and `fwdFinishRO` (in `Leangrep/RegexAutomata/Hybrid/Search.lean`) run
`fwdLoop`, `fwdAfter` and `fwdFinish` on a cache they only read, and stop where those would write.
`resumeFwd` goes on from a stop.

Main theorems: `fwdLoop_resume` and `fwdAfter_resume` (`fwdLoop` is the read-only loops then
`resumeFwd`, on a cache whose search progress is at the `upd` they are given), `findFwdImpFast_eq`,
`findFwdImp_done`, `findFwdImp_nothing`; the counters: `addSearched_add`, `searchStart_searchFinish`,
`fwdLoopRO_counters`, `fwdStartRO_counters`, `matOf_counters`; and `fwdLoopRO_input`. At the end, moved
from `Hybrid/Search.lean` when `Search.findFwd` came to run `findFwdImpFast` (PLAN.md P21.18): `trySearchFwd_inv` and
`DFA.trySearchFwd_spec` (A6's primary theorem), which read `findFwdImpFast_eq`.
The induction is that of session 457's probe of the shape without a resume (PLAN.md P21.4): strong induction on `input.end - at`
(`LoopR`/`AfterR`, `loop_all`). Its claim holds for every `upd` (`fwdAfter_resumeU`): `resumeFwd`
overwrites the search's position before it reads the cache (`resume_pos`). `fwdLoopRO_counters` and
`fwdLoopRO_input` are one congruence induction (`RoSame`, `LoopS`/`AfterS`, `loop_s_all`).
-/

namespace Leangrep.RegexAutomata.Hybrid
open Search

/-! ## The cache in the middle of a search -/

/-- A cache in the middle of a search from `s`, at `p`, with `bytesSearched` `b`. -/
def inProgB (c₀ : Cache) (b s p : Nat) : Cache := { c₀ with bytesSearched := b, progress := some ⟨s, p⟩ }

/-- The cache after a search from `s` that finished at `fin`, with `bytesSearched` `b` before. -/
def finishedB (c₀ : Cache) (b s fin : Nat) : Cache :=
  { c₀ with bytesSearched := b + ({ start := s, pos := fin } : SearchProgress).len, progress := none }

/-- What `Cache.searchStart` folds into `bytesSearched`. -/
def bytesOf (c : Cache) : Nat :=
  match c.progress with
  | some p => c.bytesSearched + p.len
  | none => c.bytesSearched

theorem searchUpdate_inProgB (c₀ : Cache) (b s p q : Nat) :
    ((Cache.searchUpdate q).run (inProgB c₀ b s p)).2 = inProgB c₀ b s q := rfl

theorem searchFinish_inProgB (c₀ : Cache) (b s p fin : Nat) :
    ((Cache.searchFinish fin).run (inProgB c₀ b s p)).2 = finishedB c₀ b s fin := rfl

theorem searchStart_inProgB (c : Cache) (pos : Nat) :
    ((Cache.searchStart pos).run c).2 = inProgB c (bytesOf c) pos pos := rfl

theorem matchPattern_inProgB (dfa : DFA) (c₀ : Cache) (b s p : Nat) (sid : LazyStateID) (i : Nat) :
    dfa.matchPattern (inProgB c₀ b s p) sid i = dfa.matchPattern c₀ sid i := rfl

theorem trans_inProgB (c₀ : Cache) (b s p : Nat) : (inProgB c₀ b s p).trans = c₀.trans := rfl

theorem nextStateRO_inProgB (dfa : DFA) (c₀ : Cache) (b s p : Nat) (sid : LazyStateID) (u : UInt8) :
    nextStateRO dfa (inProgB c₀ b s p) sid u = nextStateRO dfa c₀ sid u := rfl

theorem startStateRO_inProgB (dfa : DFA) (c₀ : Cache) (b s p : Nat) (config : Util.Start.Config) :
    startStateRO dfa (inProgB c₀ b s p) config = startStateRO dfa c₀ config := rfl

theorem unknownRO_isUnknown : unknownRO.isUnknown = true := by decide

theorem matOf_none (dfa : DFA) (c : Cache) : matOf dfa c unknownRO 0 = none := rfl

theorem lazyM_ext {α : Type} (x y : LazyM MatchError α) (h : ∀ c, x.runOn c = y.runOn c) : x = y :=
  funext h

/-- `step` on a transition the table has: the entry, and no write. -/
theorem step_known (dfa : DFA) (sid : LazyStateID) (b : UInt8) (n : Nat) (c : Cache)
    (h : (nextStateRO dfa c sid b).isUnknown = false) :
    (step dfa sid b n).runOn c = (.ok (nextStateRO dfa c sid b), c) := by
  unfold step DFA.nextState
  rw [runOn_adapt]
  unfold nextStateRO at h
  simp only [runOn_bind, runOn_get, h, Bool.not_false, ↓reduceIte, runOn_pure]
  rfl

/-- `nextEoiState` on a transition the table has: the entry, and no write. -/
theorem nextEoi_known (dfa : DFA) (sid : LazyStateID) (c : Cache)
    (h : (c.trans[sid.asUsizeUntagged + dfa.classes.eoi.asUsize]!).isUnknown = false) :
    (dfa.nextEoiState sid).runOn c = (.ok c.trans[sid.asUsizeUntagged + dfa.classes.eoi.asUsize]!, c) := by
  unfold DFA.nextEoiState
  simp only [runOn_bind, runOn_get, h, Bool.not_false, ↓reduceIte, runOn_pure]

/-- `startState` on a configuration whose start state the cache has: that state, and no write. -/
theorem startState_known (dfa : DFA) (c : Cache) (config : Util.Start.Config)
    (h : (startStateRO dfa c config).isUnknown = false) :
    (dfa.startState config).runOn c = (.ok (startStateRO dfa c config), c) := by
  unfold DFA.startState
  unfold startStateRO at h ⊢
  dsimp only at h ⊢
  cases hlb : config.getLookBehind with
  | none =>
    simp only [hlb] at h ⊢
    simp only [runOn_bind, runOn_pure, runOn_get, runOn_liftExcept]
    cases hg : dfa.getCachedStartId c config.getAnchored Util.Start.Start.text with
    | error e => simp only [hg] at h; rw [unknownRO_isUnknown] at h; cases h
    | ok j =>
      simp only [hg] at h ⊢
      simp only [h, Bool.not_false, ↓reduceIte, runOn_pure]
  | some byte =>
    simp only [hlb] at h ⊢
    by_cases hq : (!dfa.quitset.isEmpty && dfa.quitset.contains byte) = true
    · simp only [hq, ↓reduceIte] at h; rw [unknownRO_isUnknown] at h; cases h
    · simp only [hq, Bool.false_eq_true, ↓reduceIte] at h ⊢
      simp only [runOn_bind, runOn_pure, runOn_get, runOn_liftExcept]
      cases hg : dfa.getCachedStartId c config.getAnchored (dfa.startMap.get byte) with
      | error e => simp only [hg] at h; rw [unknownRO_isUnknown] at h; cases h
      | ok j =>
        simp only [hg] at h ⊢
        simp only [h, Bool.not_false, ↓reduceIte, runOn_pure]

/-- `startStateForward` on an input whose start state the cache has. -/
theorem startStateForward_known (dfa : DFA) (c : Cache) (inp : Input)
    (h : (startStateRO dfa c (Util.Start.Config.fromInputForward inp)).isUnknown = false) :
    (dfa.startStateForward inp).runOn c = (.ok (startStateRO dfa c (Util.Start.Config.fromInputForward inp)), c) := by
  unfold DFA.startStateForward
  rw [runOn_adapt, startState_known dfa c _ h]

/-! ## The forward scan -/


/-- A stopped scan, run again from where it stopped, stops there again. -/
theorem scanFwdFast_rescan (classes : ByteArray) (trans : Array LazyStateID)
    (hay : ByteArray) (stop pos : Nat) (sid : LazyStateID)
    (h : (scanFwdFast classes trans hay stop pos sid).stopped = true) :
    scanFwdFast classes trans hay stop (scanFwdFast classes trans hay stop pos sid).pos
      (scanFwdFast classes trans hay stop pos sid).prev = scanFwdFast classes trans hay stop pos sid := by
  by_cases hlt : pos < stop
  · by_cases htag : (trans[sid.val.toNat + (classes[hay[pos]!.toNat]!).toNat]!).val.toNat > LazyStateID.MAX
    · have e : scanFwdFast classes trans hay stop pos sid =
          { pos, prev := sid, next := trans[sid.val.toNat + (classes[hay[pos]!.toNat]!).toNat]!,
            stopped := true } := by
        rw [scanFwdFast]; simp [hlt, htag]
      rw [e]
      exact e
    · have e : scanFwdFast classes trans hay stop pos sid =
          scanFwdFast classes trans hay stop (pos + 1) trans[sid.val.toNat + (classes[hay[pos]!.toNat]!).toNat]! := by
        rw [scanFwdFast]; simp [hlt, htag]
      rw [e] at h ⊢
      exact scanFwdFast_rescan classes trans hay stop (pos + 1) _ h
  · rw [scanFwdFast] at h
    simp [hlt] at h
termination_by stop - pos

/-- A scan from an untagged state stops in an untagged state. -/
theorem scanFwdFast_prev (classes : ByteArray) (trans : Array LazyStateID)
    (hay : ByteArray) (stop pos : Nat) (sid : LazyStateID) (h : sid.isTagged = false) :
    (scanFwdFast classes trans hay stop pos sid).prev.isTagged = false := by
  rw [scanFwdFast]
  split
  · rename_i hlt
    dsimp only
    split
    · exact h
    · rename_i htag
      apply scanFwdFast_prev
      simp only [LazyStateID.isTagged, LazyStateID.asUsizeUnchecked]
      simpa using htag
  · exact h
termination_by stop - pos

/-- A scan that stops on an unknown transition: `fwdLoop` from where it stopped does what
`fwdLoop` from where it began does. -/
theorem fwdLoop_scanUnknown (dfa : DFA) (input : Input) (pre : Option Util.Prefilter) (earliest univ : Bool)
    («at» : Nat) (sid : LazyStateID) (mat : Option HalfMatch) (c : Cache)
    (hat : «at» < input.end) (ht : sid.isTagged = false)
    (hst : (scanFwdFast dfa.classes.classes c.trans input.haystack input.end «at» sid).stopped = true)
    (hu : (scanFwdFast dfa.classes.classes c.trans input.haystack input.end «at» sid).next.isUnknown = true) :
    (fwdLoop dfa input pre earliest univ «at» sid mat).runOn c =
      (fwdLoop dfa input pre earliest univ (scanFwdFast dfa.classes.classes c.trans input.haystack input.end «at» sid).pos
        (scanFwdFast dfa.classes.classes c.trans input.haystack input.end «at» sid).prev mat).runOn c := by
  have hpos := scanFwdFast_stopped' _ _ _ _ _ _ hst
  have hres := scanFwdFast_rescan _ _ _ _ _ _ hst
  have hprev := scanFwdFast_prev dfa.classes.classes c.trans input.haystack input.end «at» sid ht
  conv => rhs; rw [fwdLoop.eq_def]
  conv => lhs; rw [fwdLoop.eq_def]
  simp only [hat, hpos.2, ↓reduceDIte, ht, hprev, Bool.false_eq_true, ↓reduceIte, runOn_bind, runOn_get,
    hres, hst, Bool.not_true, hu]
  congr
  funext a c'
  have key : ∀ (x y : Nat) (_ : x = y) (h1 : x < input.end) (h2 : y < input.end),
      (fwdAfter dfa input pre earliest univ x a mat h1).runOn c' =
        (fwdAfter dfa input pre earliest univ y a mat h2).runOn c' := by
    intro x y hxy; subst hxy; intros; rfl
  exact key _ _ (congrArg Scan.pos hres).symm _ _

/-- `fwdLoop` at the end of input is `fwdFinish`. -/
theorem fwdLoop_end (dfa : DFA) (input : Input) (pre : Option Util.Prefilter) (earliest univ : Bool)
    (sid : LazyStateID) (mat : Option HalfMatch) :
    fwdLoop dfa input pre earliest univ input.end sid mat = fwdFinish dfa input sid mat := by
  rw [fwdLoop.eq_def]
  simp

/-! ## `resumeFwd` on each stop -/

theorem resume_done (dfa : DFA) (c₀ : Cache) (input : Input) (pre : Option Util.Prefilter) (earliest univ : Bool)
    (b s p fin : Nat) (ms : LazyStateID) (ma : Nat) :
    (resumeFwd dfa input pre earliest univ (.done fin ms ma)).runOn (inProgB c₀ b s p) =
      (.ok (matOf dfa c₀ ms ma), finishedB c₀ b s fin) := by
  simp only [resumeFwd, runOn_bind, runOn_lift, runOn_get, runOn_pure, searchFinish_inProgB]
  rfl

theorem resume_loop (dfa : DFA) (c₀ : Cache) (input : Input) (pre : Option Util.Prefilter) (earliest univ : Bool)
    (b s p «at» : Nat) (sid : LazyStateID) (mat : Option HalfMatch) (upd : Nat) :
    (resumeFwd dfa input pre earliest univ (.loop «at» sid mat upd)).runOn (inProgB c₀ b s p) =
      (fwdLoop dfa input pre earliest univ «at» sid mat).runOn (inProgB c₀ b s upd) := by
  simp only [resumeFwd, runOn_bind, runOn_lift, searchUpdate_inProgB]

theorem resume_after (dfa : DFA) (c₀ : Cache) (input : Input) (pre : Option Util.Prefilter) (earliest univ : Bool)
    (b s p «at» : Nat) (sid : LazyStateID) (mat : Option HalfMatch) (upd : Nat) (hat : «at» < input.end) :
    (resumeFwd dfa input pre earliest univ (.after «at» sid mat upd)).runOn (inProgB c₀ b s p) =
      (fwdAfter dfa input pre earliest univ «at» sid mat hat).runOn (inProgB c₀ b s upd) := by
  simp only [resumeFwd, runOn_bind, runOn_lift, searchUpdate_inProgB, hat, ↓reduceDIte]

theorem resume_restart (dfa : DFA) (c₀ : Cache) (input : Input) (pre : Option Util.Prefilter) (earliest univ : Bool)
    (b s p «at» : Nat) (mat : Option HalfMatch) (upd : Nat) :
    (resumeFwd dfa input pre earliest univ (.restart «at» mat upd)).runOn (inProgB c₀ b s p) =
      (prefilterRestart dfa input «at» >>= fun sid => fwdLoop dfa input pre earliest univ «at» sid mat).runOn
        (inProgB c₀ b s upd) := by
  simp only [resumeFwd, runOn_bind, runOn_lift, searchUpdate_inProgB]

/-- `resumeFwd` overwrites the search's position first: it does not read it. -/
theorem resume_pos (dfa : DFA) (c₀ : Cache) (input : Input) (pre : Option Util.Prefilter) (earliest univ : Bool)
    (b s p q : Nat) (r : FwdRO) :
    (resumeFwd dfa input pre earliest univ r).runOn (inProgB c₀ b s p) =
      (resumeFwd dfa input pre earliest univ r).runOn (inProgB c₀ b s q) := by
  cases r with
  | done fin ms ma => rw [resume_done, resume_done]
  | loop «at» sid mat upd => rw [resume_loop, resume_loop]
  | after «at» sid mat upd =>
    simp only [resumeFwd, runOn_bind, runOn_lift, searchUpdate_inProgB]
  | restart «at» mat upd => rw [resume_restart, resume_restart]

/-! ## The finish step -/

theorem fwdFinish_resume (dfa : DFA) (c₀ : Cache) (input : Input) (pre : Option Util.Prefilter) (earliest univ : Bool)
    (sid matSid : LazyStateID) (matAt b s upd : Nat) :
    (fwdFinish dfa input sid (matOf dfa c₀ matSid matAt)).runOn (inProgB c₀ b s upd) =
      (resumeFwd dfa input pre earliest univ (fwdFinishRO dfa c₀ input sid matSid matAt upd)).runOn
        (inProgB c₀ b s upd) := by
  have e : input.getSpan.end = input.end := rfl
  unfold fwdFinishRO
  dsimp only
  by_cases hlt : input.getSpan.end < min input.haystackEnd input.haystack.size
  · simp only [hlt, ↓reduceIte]
    by_cases hu : (nextStateRO dfa c₀ sid input.haystack[input.getSpan.end]!).isUnknown = true
    · simp only [hu, Bool.true_or, ↓reduceIte]
      rw [resume_loop, fwdLoop_end]
    by_cases hq : (nextStateRO dfa c₀ sid input.haystack[input.getSpan.end]!).isQuit = true
    · simp only [hq, Bool.or_true, ↓reduceIte]
      rw [resume_loop, fwdLoop_end]
    simp only [hu, hq, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    unfold fwdFinish eoiFwd
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true hlt)]
    have hb : input.haystack[input.getSpan.end] = input.haystack[input.getSpan.end]! :=
      getElem_eq_bang _ _ (Nat.lt_of_lt_of_le hlt (Nat.min_le_right _ _))
    rw [hb]
    have hu' : (nextStateRO dfa (inProgB c₀ b s upd) sid input.haystack[input.getSpan.end]!).isUnknown = false := by
      simpa [nextStateRO_inProgB] using hu
    simp only [runOn_bind, step_known dfa sid _ _ _ hu', nextStateRO_inProgB]
    by_cases hm : (nextStateRO dfa c₀ sid input.haystack[input.getSpan.end]!).isMatch = true
    · simp only [hm, ↓reduceIte, runOn_bind, runOn_get, runOn_pure, runOn_lift, searchFinish_inProgB]
      rw [resume_done]
      simp [matOf, matchPattern_inProgB, e]
    · simp only [hm, hq, Bool.false_eq_true, ↓reduceIte, runOn_pure, runOn_lift, searchFinish_inProgB]
      rw [resume_done]
  · simp only [hlt, ↓reduceIte]
    by_cases hu : (c₀.trans[sid.asUsizeUntagged + dfa.classes.eoi.asUsize]!).isUnknown = true
    · simp only [hu, ↓reduceIte]
      rw [resume_loop, fwdLoop_end]
    simp only [hu, Bool.false_eq_true, ↓reduceIte]
    unfold fwdFinish eoiFwd
    dsimp only
    rw [dite_eq_right_of_eq_false (eq_false hlt)]
    have hu' : ((inProgB c₀ b s upd).trans[sid.asUsizeUntagged + dfa.classes.eoi.asUsize]!).isUnknown = false := by
      simpa [trans_inProgB] using hu
    simp only [runOn_bind, runOn_adapt, nextEoi_known dfa sid _ hu', trans_inProgB]
    by_cases hm : (c₀.trans[sid.asUsizeUntagged + dfa.classes.eoi.asUsize]!).isMatch = true
    · simp only [hm, ↓reduceIte, runOn_bind, runOn_get, runOn_pure, runOn_lift, searchFinish_inProgB]
      rw [resume_done]
      simp [matOf, matchPattern_inProgB]
    · simp only [hm, Bool.false_eq_true, ↓reduceIte, runOn_pure, runOn_lift, searchFinish_inProgB]
      rw [resume_done]

/-! ## The loop: `fwdLoop` is the read-only loops, then `resumeFwd` -/

/-- The loop's claim at `«at»`: on a cache whose search progress is at `upd`. -/
def LoopR (dfa : DFA) (c₀ : Cache) (input : Input) (pre : Option Util.Prefilter) (earliest univ : Bool)
    (b s : Nat) («at» : Nat) : Prop :=
  ∀ (sid matSid : LazyStateID) (matAt upd : Nat),
    (fwdLoop dfa input pre earliest univ «at» sid (matOf dfa c₀ matSid matAt)).runOn (inProgB c₀ b s upd) =
      (resumeFwd dfa input pre earliest univ
        (fwdLoopRO dfa c₀ input pre earliest univ «at» sid matSid matAt upd)).runOn (inProgB c₀ b s upd)

/-- The second half's claim at `«at»`. -/
def AfterR (dfa : DFA) (c₀ : Cache) (input : Input) (pre : Option Util.Prefilter) (earliest univ : Bool)
    (b s : Nat) («at» : Nat) : Prop :=
  ∀ (hat : «at» < input.end) (sid matSid : LazyStateID) (matAt upd : Nat),
    (fwdAfter dfa input pre earliest univ «at» sid (matOf dfa c₀ matSid matAt) hat).runOn (inProgB c₀ b s upd) =
      (resumeFwd dfa input pre earliest univ
        (fwdAfterRO dfa c₀ input pre earliest univ «at» sid matSid matAt upd hat)).runOn (inProgB c₀ b s upd)

theorem after_r (dfa : DFA) (c₀ : Cache) (input : Input) (pre : Option Util.Prefilter) (earliest univ : Bool)
    (b s : Nat) («at» : Nat) (H : ∀ at', «at» < at' → LoopR dfa c₀ input pre earliest univ b s at') :
    AfterR dfa c₀ input pre earliest univ b s «at» := by
  intro hat sid matSid matAt upd
  rw [fwdAfterRO.eq_def]
  dsimp only
  by_cases ht : sid.isTagged = true
  · simp only [ht, ↓reduceIte]
    by_cases hs : sid.isStart = true
    · simp only [hs, ↓reduceIte]
      cases pre with
      | none =>
        rw [fwdAfter.eq_def]
        simp only [ht, hs, ↓reduceIte]
        exact H («at» + 1) (by omega) sid matSid matAt upd
      | some pf =>
        dsimp only
        cases hf : pf.find input.haystack ⟨«at», input.end⟩ with
        | none =>
          rw [resume_done, fwdAfter.eq_def]
          simp only [ht, hs, ↓reduceIte, hf, runOn_bind, runOn_lift, runOn_pure, searchFinish_inProgB]
        | some span =>
          dsimp only
          by_cases hgt : span.start > «at»
          · simp only [hgt, ↓reduceIte]
            by_cases hu : (!univ) = true
            · simp only [hu, ↓reduceIte]
              by_cases hk : (startStateRO dfa c₀
                  (Util.Start.Config.fromInputForward (input.setStart span.start))).isUnknown = true
              · simp only [hk, ↓reduceIte]
                rw [resume_restart, fwdAfter.eq_def]
                simp only [ht, hs, ↓reduceIte, hf, hgt, hu]
              · simp only [hk, Bool.false_eq_true, ↓reduceIte]
                have hk' : (startStateRO dfa (inProgB c₀ b s upd)
                    (Util.Start.Config.fromInputForward (input.setStart span.start))).isUnknown = false := by
                  simpa [startStateRO_inProgB] using hk
                rw [fwdAfter.eq_def]
                simp only [ht, hs, ↓reduceIte, hf, hgt, hu, runOn_bind, prefilterRestart, initFwd,
                  startStateForward_known dfa _ _ hk', startStateRO_inProgB]
                exact H span.start hgt _ matSid matAt upd
            · simp only [hu, Bool.false_eq_true, ↓reduceIte]
              rw [fwdAfter.eq_def]
              simp only [ht, hs, ↓reduceIte, hf, hgt, hu, Bool.false_eq_true, runOn_bind, runOn_pure]
              exact H span.start hgt sid matSid matAt upd
          · simp only [hgt, ↓reduceIte]
            rw [fwdAfter.eq_def]
            simp only [ht, hs, ↓reduceIte, hf, hgt]
            exact H («at» + 1) (by omega) sid matSid matAt upd
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]
      by_cases hm : sid.isMatch = true
      · simp only [hm, ↓reduceIte]
        by_cases he : earliest = true
        · simp only [he, ↓reduceIte]
          rw [resume_done, fwdAfter.eq_def]
          simp only [ht, hs, hm, Bool.false_eq_true, ↓reduceIte, runOn_bind, runOn_get, runOn_lift,
            runOn_pure, searchFinish_inProgB]
          simp [matOf, matchPattern_inProgB]
        · obtain rfl : earliest = false := by simpa using he
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [fwdAfter.eq_def]
          simp only [ht, hs, hm, Bool.false_eq_true, ↓reduceIte, runOn_bind, runOn_get]
          have hmo : some (HalfMatch.new (dfa.matchPattern (inProgB c₀ b s upd) sid 0) «at») =
              matOf dfa c₀ sid («at» + 1) := by simp [matOf, matchPattern_inProgB]
          rw [hmo]
          exact H («at» + 1) (by omega) sid sid («at» + 1) upd
      · simp only [hm, Bool.false_eq_true, ↓reduceIte]
        by_cases hd : sid.isDead = true
        · simp only [hd, ↓reduceIte]
          rw [resume_done, fwdAfter.eq_def]
          simp only [ht, hs, hm, hd, Bool.false_eq_true, ↓reduceIte, runOn_bind, runOn_lift, runOn_pure,
            searchFinish_inProgB]
        · simp only [hd, Bool.false_eq_true, ↓reduceIte]
          rw [resume_after (hat := hat)]
  · simp only [ht, Bool.false_eq_true, ↓reduceIte]
    rw [fwdAfter.eq_def]
    simp only [ht, Bool.false_eq_true, ↓reduceIte]
    exact H («at» + 1) (by omega) sid matSid matAt upd

theorem loop_r (dfa : DFA) (c₀ : Cache) (input : Input) (pre : Option Util.Prefilter) (earliest univ : Bool)
    (b s : Nat) («at» : Nat)
    (H : «at» < input.end → ∀ at', «at» < at' → LoopR dfa c₀ input pre earliest univ b s at') :
    LoopR dfa c₀ input pre earliest univ b s «at» := by
  intro sid matSid matAt upd
  rw [fwdLoopRO.eq_def]
  by_cases hat : «at» < input.end
  · have hA : ∀ at', «at» ≤ at' → AfterR dfa c₀ input pre earliest univ b s at' :=
      fun at' _ => after_r dfa c₀ input pre earliest univ b s at' (fun a ha => H hat a (by omega))
    rw [dite_eq_left_of_eq_true (eq_true hat)]
    dsimp only
    by_cases ht : sid.isTagged = true
    · simp only [ht, ↓reduceIte]
      by_cases hu : (nextStateRO dfa c₀ sid input.haystack[«at»]!).isUnknown = true
      · simp only [hu, ↓reduceIte]
        rw [resume_loop]
      · simp only [hu, Bool.false_eq_true, ↓reduceIte]
        rw [fwdLoop.eq_def]
        simp only [hat, ↓reduceDIte, ht, ↓reduceIte, runOn_bind, runOn_lift, searchUpdate_inProgB]
        rw [step_known dfa sid _ _ (inProgB c₀ b s «at») (by rw [nextStateRO_inProgB]; simpa using hu)]
        dsimp only
        rw [nextStateRO_inProgB, hA «at» (Nat.le_refl _) hat _ matSid matAt «at»]
        exact resume_pos _ _ _ _ _ _ _ _ _ _ _
    · simp only [ht, Bool.false_eq_true, ↓reduceIte]
      have ht' : sid.isTagged = false := by simpa using ht
      by_cases hst : (scanFwdFast dfa.classes.classes c₀.trans input.haystack input.end «at» sid).stopped = true
      · have hpos := scanFwdFast_stopped' dfa.classes.classes c₀.trans input.haystack input.end «at» sid hst
        simp only [hst, Bool.not_true, Bool.false_eq_true, ↓reduceDIte]
        by_cases hu : (scanFwdFast dfa.classes.classes c₀.trans input.haystack input.end «at» sid).next.isUnknown = true
        · simp only [hu, ↓reduceIte]
          rw [resume_loop]
          exact fwdLoop_scanUnknown dfa input pre earliest univ «at» sid _ (inProgB c₀ b s upd) hat ht' hst hu
        · simp only [hu, Bool.false_eq_true, ↓reduceIte]
          rw [fwdLoop.eq_def]
          simp only [hat, ↓reduceDIte, ht, Bool.false_eq_true, ↓reduceIte, runOn_bind, runOn_get, trans_inProgB,
            hst, Bool.not_true, hu]
          exact hA _ hpos.1 hpos.2 _ matSid matAt upd
      · have hst' : (scanFwdFast dfa.classes.classes c₀.trans input.haystack input.end «at» sid).stopped = false := by
          simpa using hst
        simp only [hst', Bool.not_false, ↓reduceDIte]
        rw [fwdLoop.eq_def]
        simp only [hat, ↓reduceDIte, ht, Bool.false_eq_true, ↓reduceIte, runOn_bind, runOn_get, trans_inProgB,
          hst', Bool.not_false]
        exact fwdFinish_resume dfa c₀ input pre earliest univ _ matSid matAt b s upd
  · rw [dite_eq_right_of_eq_false (eq_false hat), fwdLoop.eq_def]
    simp only [hat, ↓reduceDIte]
    exact fwdFinish_resume dfa c₀ input pre earliest univ sid matSid matAt b s upd

theorem loop_all (dfa : DFA) (c₀ : Cache) (input : Input) (pre : Option Util.Prefilter) (earliest univ : Bool)
    (b s : Nat) : ∀ «at», LoopR dfa c₀ input pre earliest univ b s «at» := by
  suffices h : ∀ n «at», input.end - «at» = n → LoopR dfa c₀ input pre earliest univ b s «at» from
    fun «at» => h _ «at» rfl
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro «at» hn
    exact loop_r dfa c₀ input pre earliest univ b s «at»
      (fun hat at' hlt => ih (input.end - at') (by omega) at' rfl)

theorem fwdLoop_resume (dfa : DFA) (c₀ : Cache) (input : Input) (pre : Option Util.Prefilter)
    (earliest univ : Bool) (b s : Nat) («at» : Nat) (sid matSid : LazyStateID) (matAt upd : Nat) :
    (fwdLoop dfa input pre earliest univ «at» sid (matOf dfa c₀ matSid matAt)).runOn
        { c₀ with bytesSearched := b, progress := some ⟨s, upd⟩ } =
      (resumeFwd dfa input pre earliest univ
          (fwdLoopRO dfa c₀ input pre earliest univ «at» sid matSid matAt upd)).runOn
        { c₀ with bytesSearched := b, progress := some ⟨s, upd⟩ } :=
  loop_all dfa c₀ input pre earliest univ b s «at» sid matSid matAt upd

/-- info: 'Leangrep.RegexAutomata.Hybrid.fwdLoop_resume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fwdLoop_resume

/-- `fwdAfter_resume` with the search's progress at any `upd`. -/
theorem fwdAfter_resumeU (dfa : DFA) (c₀ : Cache) (input : Input) (pre : Option Util.Prefilter)
    (earliest univ : Bool) (b s : Nat) («at» : Nat) (sid matSid : LazyStateID) (matAt upd : Nat)
    (hat : «at» < input.end) :
    (fwdAfter dfa input pre earliest univ «at» sid (matOf dfa c₀ matSid matAt) hat).runOn
        { c₀ with bytesSearched := b, progress := some ⟨s, upd⟩ } =
      (resumeFwd dfa input pre earliest univ
          (fwdAfterRO dfa c₀ input pre earliest univ «at» sid matSid matAt upd hat)).runOn
        { c₀ with bytesSearched := b, progress := some ⟨s, upd⟩ } :=
  after_r dfa c₀ input pre earliest univ b s «at» (fun a _ => loop_all dfa c₀ input pre earliest univ b s a)
    hat sid matSid matAt upd

/-- info: 'Leangrep.RegexAutomata.Hybrid.fwdAfter_resumeU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fwdAfter_resumeU

set_option linter.unusedVariables false in
theorem fwdAfter_resume (dfa : DFA) (c₀ : Cache) (input : Input) (pre : Option Util.Prefilter)
    (earliest univ : Bool) (b s : Nat) («at» : Nat) (sid matSid : LazyStateID) (matAt upd : Nat)
    (hat : «at» < input.end) :
    (fwdAfter dfa input pre earliest univ «at» sid (matOf dfa c₀ matSid matAt) hat).runOn
        { c₀ with bytesSearched := b, progress := some ⟨s, «at»⟩ } =
      (resumeFwd dfa input pre earliest univ
          (fwdAfterRO dfa c₀ input pre earliest univ «at» sid matSid matAt «at» hat)).runOn
        { c₀ with bytesSearched := b, progress := some ⟨s, «at»⟩ } :=
  fwdAfter_resumeU dfa c₀ input pre earliest univ b s «at» sid matSid matAt «at» hat

/-- info: 'Leangrep.RegexAutomata.Hybrid.fwdAfter_resume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fwdAfter_resume

/-! ## Counters -/

theorem addSearched_add (c : Cache) (a b : Nat) : addSearched (addSearched c a) b = addSearched c (a + b) := by
  unfold addSearched
  cases h : c.progress <;> simp [Nat.add_assoc]

/-- info: 'Leangrep.RegexAutomata.Hybrid.addSearched_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms addSearched_add

theorem searchStart_searchFinish (c : Cache) (s f : Nat) :
    ((do Cache.searchStart s; Cache.searchFinish f : StateM Cache Unit).run c).2 =
      addSearched c ({ start := s, pos := f } : SearchProgress).len := rfl

/-- info: 'Leangrep.RegexAutomata.Hybrid.searchStart_searchFinish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms searchStart_searchFinish

theorem matOf_counters (dfa : DFA) (c : Cache) (bs : Nat) (pr : Option SearchProgress) (ms : LazyStateID) (ma : Nat) :
    matOf dfa { c with bytesSearched := bs, progress := pr } ms ma = matOf dfa c ms ma := rfl

/-- info: 'Leangrep.RegexAutomata.Hybrid.matOf_counters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms matOf_counters

theorem fwdStartRO_counters (dfa : DFA) (c : Cache) (bs : Nat) (pr : Option SearchProgress) (input : Input)
    (pre : Option Util.Prefilter) :
    fwdStartRO dfa { c with bytesSearched := bs, progress := pr } input pre = fwdStartRO dfa c input pre := rfl

/-- info: 'Leangrep.RegexAutomata.Hybrid.fwdStartRO_counters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fwdStartRO_counters

/-! ## `findFwdImp` from where the read-only start says it begins -/

theorem findFwdImp_loop (dfa : DFA) (c : Cache) (input : Input) (pre : Option Util.Prefilter) (earliest : Bool)
    (at0 : Nat) (sid : LazyStateID) (hs : fwdStartRO dfa c input pre = .loop at0 sid) :
    (findFwdImp dfa input pre earliest).runOn c =
      (fwdLoop dfa input pre earliest dfa.nfa.lookSetPrefixAny.isEmpty at0 sid none).runOn
        (inProgB c (bytesOf c) at0 at0) := by
  unfold fwdStartRO at hs
  dsimp only at hs
  by_cases hk : (startStateRO dfa c (Util.Start.Config.fromInputForward input)).isUnknown = true
  · simp [hk] at hs
  have hk' : (startStateRO dfa c (Util.Start.Config.fromInputForward input)).isUnknown = false := by
    simpa using hk
  simp only [hk', Bool.false_eq_true, ↓reduceIte] at hs
  unfold findFwdImp
  simp only [runOn_bind, initFwd, startStateForward_known dfa c input hk']
  cases pre with
  | none =>
    simp only [FwdStart.loop.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    simp only [runOn_bind, runOn_lift, searchStart_inProgB]
  | some pf =>
    dsimp only at hs ⊢
    cases hf : pf.find input.haystack ⟨input.start, input.end⟩ with
    | none => simp [hf] at hs
    | some span =>
      simp only [hf] at hs ⊢
      by_cases hu : (!dfa.nfa.lookSetPrefixAny.isEmpty) = true
      · simp only [hu, ↓reduceIte] at hs ⊢
        by_cases hk2 : (startStateRO dfa c
            (Util.Start.Config.fromInputForward (input.setStart span.start))).isUnknown = true
        · simp [hk2] at hs
        have hk2' : (startStateRO dfa c
            (Util.Start.Config.fromInputForward (input.setStart span.start))).isUnknown = false := by
          simpa using hk2
        simp only [hk2', Bool.false_eq_true, ↓reduceIte, FwdStart.loop.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        simp only [runOn_bind, prefilterRestart, initFwd, startStateForward_known dfa c _ hk2', runOn_lift,
          searchStart_inProgB]
      · simp only [hu, Bool.false_eq_true, ↓reduceIte, FwdStart.loop.injEq] at hs ⊢
        obtain ⟨rfl, rfl⟩ := hs
        simp only [runOn_bind, runOn_lift, searchStart_inProgB]

theorem findFwdImp_restart (dfa : DFA) (c : Cache) (input : Input) (pre : Option Util.Prefilter) (earliest : Bool)
    (at0 : Nat) (hs : fwdStartRO dfa c input pre = .restart at0) :
    (findFwdImp dfa input pre earliest).runOn c =
      match (prefilterRestart dfa input at0).runOn c with
      | (.ok sid, c') =>
        (fwdLoop dfa input pre earliest dfa.nfa.lookSetPrefixAny.isEmpty at0 sid none).runOn
          (inProgB c' (bytesOf c') at0 at0)
      | (.error e, c') => (.error e, c') := by
  unfold fwdStartRO at hs
  dsimp only at hs
  by_cases hk : (startStateRO dfa c (Util.Start.Config.fromInputForward input)).isUnknown = true
  · simp [hk] at hs
  have hk' : (startStateRO dfa c (Util.Start.Config.fromInputForward input)).isUnknown = false := by
    simpa using hk
  simp only [hk', Bool.false_eq_true, ↓reduceIte] at hs
  unfold findFwdImp
  simp only [runOn_bind, initFwd, startStateForward_known dfa c input hk']
  cases pre with
  | none => simp at hs
  | some pf =>
    dsimp only at hs ⊢
    cases hf : pf.find input.haystack ⟨input.start, input.end⟩ with
    | none => simp [hf] at hs
    | some span =>
      simp only [hf] at hs ⊢
      by_cases hu : (!dfa.nfa.lookSetPrefixAny.isEmpty) = true
      · simp only [hu, ↓reduceIte] at hs ⊢
        by_cases hk2 : (startStateRO dfa c
            (Util.Start.Config.fromInputForward (input.setStart span.start))).isUnknown = true
        · simp only [hk2, ↓reduceIte, FwdStart.restart.injEq] at hs
          subst hs
          simp only [runOn_bind, runOn_lift, searchStart_inProgB]
          rcases (prefilterRestart dfa input span.start).runOn c with ⟨r, c'⟩
          cases r <;> rfl
        · simp [hk2] at hs
      · simp [hu] at hs

/-- A search whose prefilter finds nothing writes nothing. -/
theorem findFwdImp_nothing (dfa : DFA) (c : Cache) (input : Input) (pre : Option Util.Prefilter) (earliest : Bool)
    (hs : fwdStartRO dfa c input pre = .nothing) :
    (findFwdImp dfa input pre earliest).runOn c = (.ok none, c) := by
  unfold fwdStartRO at hs
  dsimp only at hs
  by_cases hk : (startStateRO dfa c (Util.Start.Config.fromInputForward input)).isUnknown = true
  · simp [hk] at hs
  have hk' : (startStateRO dfa c (Util.Start.Config.fromInputForward input)).isUnknown = false := by
    simpa using hk
  simp only [hk', Bool.false_eq_true, ↓reduceIte] at hs
  unfold findFwdImp
  simp only [runOn_bind, initFwd, startStateForward_known dfa c input hk']
  cases pre with
  | none => simp at hs
  | some pf =>
    dsimp only at hs ⊢
    cases hf : pf.find input.haystack ⟨input.start, input.end⟩ with
    | none => simp only [runOn_pure]
    | some span =>
      simp only [hf] at hs
      by_cases hu : (!dfa.nfa.lookSetPrefixAny.isEmpty) = true
      · simp only [hu, ↓reduceIte] at hs
        split at hs <;> simp at hs
      · simp [hu] at hs

/-- info: 'Leangrep.RegexAutomata.Hybrid.findFwdImp_nothing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms findFwdImp_nothing

theorem findFwdImpFast_eq (dfa : DFA) (input : Input) (pre : Option Util.Prefilter) (earliest : Bool) :
    findFwdImpFast dfa input pre earliest = findFwdImp dfa input pre earliest := by
  apply lazyM_ext
  intro c
  unfold findFwdImpFast
  simp only [runOn_bind, runOn_get]
  cases hs : fwdStartRO dfa c input pre with
  | fresh => rfl
  | nothing => rw [findFwdImp_nothing dfa c input pre earliest hs]; rfl
  | restart at0 =>
    rw [findFwdImp_restart dfa c input pre earliest at0 hs]
    simp only [runOn_bind, runOn_lift, searchStart_inProgB]
    rcases (prefilterRestart dfa input at0).runOn c with ⟨r, c'⟩
    cases r <;> rfl
  | loop at0 sid =>
    rw [findFwdImp_loop dfa c input pre earliest at0 sid hs]
    simp only [runOn_bind, runOn_lift, searchStart_inProgB]
    exact (loop_all dfa c input pre earliest _ (bytesOf c) at0 at0 sid unknownRO 0 at0).symm

/-- info: 'Leangrep.RegexAutomata.Hybrid.findFwdImpFast_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms findFwdImpFast_eq

/-- A search the read-only loops finish is `findFwdImp`'s, and its counters are one `addSearched`. -/
theorem findFwdImp_done (dfa : DFA) (c : Cache) (input : Input) (pre : Option Util.Prefilter) (earliest : Bool)
    (at0 : Nat) (sid : LazyStateID) (fin : Nat) (matSid : LazyStateID) (matAt : Nat)
    (hs : fwdStartRO dfa c input pre = .loop at0 sid)
    (hl : fwdLoopRO dfa c input pre earliest dfa.nfa.lookSetPrefixAny.isEmpty at0 sid unknownRO 0 at0 = .done fin matSid matAt) :
    (findFwdImp dfa input pre earliest).runOn c =
      (.ok (matOf dfa c matSid matAt), addSearched c ({ start := at0, pos := fin } : SearchProgress).len) := by
  rw [findFwdImp_loop dfa c input pre earliest at0 sid hs]
  have h := loop_all dfa c input pre earliest dfa.nfa.lookSetPrefixAny.isEmpty (bytesOf c) at0 at0 sid unknownRO 0 at0
  rw [hl, resume_done] at h
  exact h

/-- info: 'Leangrep.RegexAutomata.Hybrid.findFwdImp_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms findFwdImp_done

/-! ## What the read-only loops read: two caches and two inputs that agree on it -/

/-- Two caches and two inputs agree on what the read-only loops read, at positions after `lo`. -/
structure RoSame (dfa : DFA) (c c' : Cache) (i i' : Input) (lo : Nat) : Prop where
  trans : c.trans = c'.trans
  start : ∀ cfg, startStateRO dfa c cfg = startStateRO dfa c' cfg
  mat : ∀ ms ma, matOf dfa c ms ma = matOf dfa c' ms ma
  hay : i.haystack = i'.haystack
  «end» : i.end = i'.end
  hend : i.haystackEnd = i'.haystackEnd
  restart : ∀ p, lo < p →
    Util.Start.Config.fromInputForward (i.setStart p) = Util.Start.Config.fromInputForward (i'.setStart p)

theorem RoSame.next {dfa : DFA} {c c' : Cache} {i i' : Input} {lo : Nat} (h : RoSame dfa c c' i i' lo)
    (sid : LazyStateID) (u : UInt8) : nextStateRO dfa c sid u = nextStateRO dfa c' sid u := by
  unfold nextStateRO; rw [h.trans]

theorem RoSame.finish {dfa : DFA} {c c' : Cache} {i i' : Input} {lo : Nat} (h : RoSame dfa c c' i i' lo)
    (sid ms : LazyStateID) (ma upd : Nat) :
    fwdFinishRO dfa c i sid ms ma upd = fwdFinishRO dfa c' i' sid ms ma upd := by
  have he : i.getSpan.end = i'.getSpan.end := h.end
  unfold fwdFinishRO
  simp only [he, h.hay, h.next, h.mat, h.trans, h.end, h.hend]

/-- The loop's claim at `«at»`. -/
def LoopS (dfa : DFA) (c c' : Cache) (i i' : Input) (pre : Option Util.Prefilter) (earliest univ : Bool)
    («at» : Nat) : Prop :=
  ∀ (sid ms : LazyStateID) (ma upd : Nat),
    fwdLoopRO dfa c i pre earliest univ «at» sid ms ma upd = fwdLoopRO dfa c' i' pre earliest univ «at» sid ms ma upd

/-- The second half's claim at `«at»`. -/
def AfterS (dfa : DFA) (c c' : Cache) (i i' : Input) (pre : Option Util.Prefilter) (earliest univ : Bool)
    («at» : Nat) : Prop :=
  ∀ (h : «at» < i.end) (h' : «at» < i'.end) (sid ms : LazyStateID) (ma upd : Nat),
    fwdAfterRO dfa c i pre earliest univ «at» sid ms ma upd h =
      fwdAfterRO dfa c' i' pre earliest univ «at» sid ms ma upd h'

theorem after_s {dfa : DFA} {c c' : Cache} {i i' : Input} {lo : Nat} (hS : RoSame dfa c c' i i' lo)
    (pre : Option Util.Prefilter) (earliest univ : Bool) («at» : Nat) (hlo : lo ≤ «at»)
    (H : ∀ at', «at» < at' → LoopS dfa c c' i i' pre earliest univ at') :
    AfterS dfa c c' i i' pre earliest univ «at» := by
  intro h h' sid ms ma upd
  rw [fwdAfterRO.eq_def, fwdAfterRO.eq_def]
  dsimp only
  by_cases ht : sid.isTagged = true
  · simp only [ht, ↓reduceIte]
    by_cases hs : sid.isStart = true
    · simp only [hs, ↓reduceIte]
      cases pre with
      | none => exact H _ (by omega) _ _ _ _
      | some pf =>
        dsimp only
        rw [hS.hay, hS.end]
        cases pf.find i'.haystack ⟨«at», i'.end⟩ with
        | none => rfl
        | some span =>
          dsimp only
          by_cases hgt : span.start > «at»
          · simp only [hgt, ↓reduceIte]
            cases univ
            · simp only [Bool.not_false, ↓reduceIte]
              rw [hS.start, hS.restart span.start (by omega)]
              by_cases hk : (startStateRO dfa c'
                  (Util.Start.Config.fromInputForward (i'.setStart span.start))).isUnknown = true
              · simp only [hk, ↓reduceIte, hS.mat]
              · simp only [hk, Bool.false_eq_true, ↓reduceIte]
                exact H _ hgt _ _ _ _
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              exact H _ hgt _ _ _ _
          · simp only [hgt, ↓reduceIte]
            exact H _ (by omega) _ _ _ _
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]
      by_cases hm : sid.isMatch = true
      · simp only [hm, ↓reduceIte]
        cases earliest
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact H _ (by omega) _ _ _ _
        · simp only [↓reduceIte]
      · simp only [hm, Bool.false_eq_true, ↓reduceIte]
        by_cases hd : sid.isDead = true
        · simp only [hd, ↓reduceIte]
        · simp only [hd, Bool.false_eq_true, ↓reduceIte, hS.mat]
  · simp only [ht, Bool.false_eq_true, ↓reduceIte]
    exact H _ (by omega) _ _ _ _

theorem loop_s {dfa : DFA} {c c' : Cache} {i i' : Input} {lo : Nat} (hS : RoSame dfa c c' i i' lo)
    (pre : Option Util.Prefilter) (earliest univ : Bool) («at» : Nat) (hlo : lo ≤ «at»)
    (H : «at» < i.end → ∀ at', «at» < at' → LoopS dfa c c' i i' pre earliest univ at') :
    LoopS dfa c c' i i' pre earliest univ «at» := by
  intro sid ms ma upd
  rw [fwdLoopRO.eq_def, fwdLoopRO.eq_def]
  by_cases hat : «at» < i.end
  · have hat' : «at» < i'.end := hS.end ▸ hat
    have hA : ∀ at', «at» ≤ at' → AfterS dfa c c' i i' pre earliest univ at' :=
      fun at' hle => after_s hS pre earliest univ at' (by omega) (fun a ha => H hat a (by omega))
    rw [dite_eq_left_of_eq_true (eq_true hat), dite_eq_left_of_eq_true (eq_true hat')]
    dsimp only
    by_cases ht : sid.isTagged = true
    · simp only [ht, ↓reduceIte]
      rw [hS.next, hS.hay]
      by_cases hu : (nextStateRO dfa c' sid i'.haystack[«at»]!).isUnknown = true
      · simp only [hu, ↓reduceIte, hS.mat]
      · simp only [hu, Bool.false_eq_true, ↓reduceIte]
        exact hA «at» (Nat.le_refl _) hat hat' _ _ _ _
    · simp only [ht, Bool.false_eq_true, ↓reduceIte]
      have hr : scanFwdFast dfa.classes.classes c.trans i.haystack i.end «at» sid =
          scanFwdFast dfa.classes.classes c'.trans i'.haystack i'.end «at» sid := by
        rw [hS.trans, hS.hay, hS.end]
      by_cases hst : (scanFwdFast dfa.classes.classes c.trans i.haystack i.end «at» sid).stopped = true
      · have hst' : (scanFwdFast dfa.classes.classes c'.trans i'.haystack i'.end «at» sid).stopped = true :=
          hr ▸ hst
        have hpos := scanFwdFast_stopped' _ _ _ _ _ _ hst
        simp only [hst, hst', Bool.not_true, Bool.false_eq_true, ↓reduceDIte]
        by_cases hu : (scanFwdFast dfa.classes.classes c.trans i.haystack i.end «at» sid).next.isUnknown = true
        · have hu' : (scanFwdFast dfa.classes.classes c'.trans i'.haystack i'.end «at» sid).next.isUnknown = true :=
            hr ▸ hu
          simp only [hu', ↓reduceIte, hS.mat, hr]
        · have hu' : (scanFwdFast dfa.classes.classes c'.trans i'.haystack i'.end «at» sid).next.isUnknown = false := by
            rw [← hr]; simpa using hu
          simp only [hu, hu', Bool.false_eq_true, ↓reduceIte]
          have key : ∀ (x y : Scan), x = y → «at» ≤ x.pos → ∀ (h1 : x.pos < i.end) (h2 : y.pos < i'.end),
              fwdAfterRO dfa c i pre earliest univ x.pos x.next ms ma upd h1 =
                fwdAfterRO dfa c' i' pre earliest univ y.pos y.next ms ma upd h2 := by
            rintro x _ rfl hx h1 h2
            exact hA x.pos hx h1 h2 _ _ _ _
          exact key _ _ hr hpos.1 _ _
      · have hst' : (scanFwdFast dfa.classes.classes c'.trans i'.haystack i'.end «at» sid).stopped = false := by
          rw [← hr]; simpa using hst
        have hst1 : (scanFwdFast dfa.classes.classes c.trans i.haystack i.end «at» sid).stopped = false := by
          simpa using hst
        simp only [hst1, hst', Bool.not_false, ↓reduceDIte]
        rw [hr]
        exact hS.finish _ _ _ _
  · rw [dite_eq_right_of_eq_false (eq_false hat), dite_eq_right_of_eq_false (eq_false (hS.end ▸ hat))]
    exact hS.finish _ _ _ _

theorem loop_s_all {dfa : DFA} {c c' : Cache} {i i' : Input} {lo : Nat} (hS : RoSame dfa c c' i i' lo)
    (pre : Option Util.Prefilter) (earliest univ : Bool) :
    ∀ «at», lo ≤ «at» → LoopS dfa c c' i i' pre earliest univ «at» := by
  suffices h : ∀ n «at», i.end - «at» = n → lo ≤ «at» → LoopS dfa c c' i i' pre earliest univ «at» from
    fun «at» => h _ «at» rfl
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro «at» hn hlo
    exact loop_s hS pre earliest univ «at» hlo
      (fun hat at' hlt => ih (i.end - at') (by omega) at' rfl (by omega))

/-- The read-only loops read nothing of the two counters. -/
theorem fwdLoopRO_counters (dfa : DFA) (c : Cache) (bs : Nat) (pr : Option SearchProgress) (input : Input)
    (pre : Option Util.Prefilter) (earliest univ : Bool) («at» : Nat) (sid matSid : LazyStateID) (matAt upd : Nat) :
    fwdLoopRO dfa { c with bytesSearched := bs, progress := pr } input pre earliest univ «at» sid matSid matAt upd =
      fwdLoopRO dfa c input pre earliest univ «at» sid matSid matAt upd :=
  have hS : RoSame dfa { c with bytesSearched := bs, progress := pr } c input input 0 :=
    ⟨rfl, fun _ => rfl, fun _ _ => rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  loop_s_all hS pre earliest univ «at» (Nat.zero_le _) sid matSid matAt upd

/-- info: 'Leangrep.RegexAutomata.Hybrid.fwdLoopRO_counters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fwdLoopRO_counters

/-- After both inputs' `haystackStart`, a restart's start configuration reads of the input only its
haystack, end and anchored mode. -/
theorem fromInputForward_setStart (i₁ i₂ : Input) (p : Nat) (hh : i₁.haystack = i₂.haystack)
    (he : i₁.end = i₂.end) (ha : i₁.anchored = i₂.anchored) (h₁ : i₁.haystackStart < p)
    (h₂ : i₂.haystackStart < p) :
    Util.Start.Config.fromInputForward (i₁.setStart p) = Util.Start.Config.fromInputForward (i₂.setStart p) := by
  obtain ⟨hay₁, ⟨s₁, e₁⟩, a₁, ea₁, hs₁⟩ := i₁
  obtain ⟨hay₂, ⟨s₂, e₂⟩, a₂, ea₂, hs₂⟩ := i₂
  simp only [Input.end] at he
  dsimp only at hh ha h₁ h₂ he
  subst hh he ha
  unfold Input.setStart Input.setSpan
  dsimp only
  by_cases hc : (decide (e₁ ≤ hay₁.size) && decide (p ≤ e₁ + 1)) = true
  · simp only [hc, ↓reduceIte, Util.Start.Config.fromInputForward, Input.start, Input.getAnchored]
    have n1 : (p == hs₁) = false := by simp; omega
    have n2 : (p == hs₂) = false := by simp; omega
    simp only [n1, n2]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]

/-- Input independence, for a caller that searches many windows of one haystack with one `Input`:
the read-only loops read of `input` only its haystack, end and anchored mode, once `at` is at or
after both inputs' `haystackStart`. -/
theorem fwdLoopRO_input (dfa : DFA) (c : Cache) (i₁ i₂ : Input) (pre : Option Util.Prefilter) (earliest univ : Bool)
    («at» : Nat) (sid matSid : LazyStateID) (matAt upd : Nat)
    (hh : i₁.haystack = i₂.haystack) (he : i₁.end = i₂.end) (hE : i₁.haystackEnd = i₂.haystackEnd)
    (ha : i₁.anchored = i₂.anchored) (h₁ : i₁.haystackStart ≤ «at») (h₂ : i₂.haystackStart ≤ «at») :
    fwdLoopRO dfa c i₁ pre earliest univ «at» sid matSid matAt upd =
      fwdLoopRO dfa c i₂ pre earliest univ «at» sid matSid matAt upd :=
  have hS : RoSame dfa c c i₁ i₂ «at» :=
    ⟨rfl, fun _ => rfl, fun _ _ => rfl, hh, he, hE,
      fun p hp => fromInputForward_setStart i₁ i₂ p hh he ha (by omega) (by omega)⟩
  loop_s_all hS pre earliest univ «at» (Nat.le_refl _) sid matSid matAt upd

/-- info: 'Leangrep.RegexAutomata.Hybrid.fwdLoopRO_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fwdLoopRO_input

/-- The forward lazy DFA's search of an input with a local prefilter is its search of the input's cut. -/
theorem findFwd_cut (dfa : DFA) (i : Input) (hv : i.EndOk)
    (hl : Util.Prefilter.isLocalOpt dfa.config.getPrefilter i.haystack = true) : findFwd dfa i.cut = findFwd dfa i := by
  unfold findFwd
  have hd : i.cut.isDone = i.isDone := rfl
  rw [hd]
  by_cases h : i.isDone = true
  · simp only [h, ↓reduceIte]
  · simp only [h, Bool.false_eq_true, ↓reduceIte, findFwdImpFast_eq]
    have hse : i.start ≤ i.end := by simpa [Input.isDone, Input.start, Input.end] using h
    have hl' : Util.Prefilter.isLocalOpt (if i.getAnchored.isAnchored then none else dfa.config.getPrefilter)
        i.haystack = true := by
      split
      · rfl
      · exact hl
    exact findFwdImp_cut dfa i _ i.getEarliest hv hse hl'

/-- The forward lazy DFA's search of an input whose end is at most its haystack's size, and whose start is at or
after the haystack's, is its search of the input's cut. -/
theorem DFA.trySearchFwd_cut (dfa : DFA) (i : Input) (hE : i.haystackEnd ≤ i.haystack.size)
    (hs : i.haystackStart ≤ i.start) : dfa.trySearchFwd i.cut = dfa.trySearchFwd i := by
  unfold DFA.trySearchFwd
  rw [DFA.endInput_cut]
  by_cases hc : (dfa.nfa.hasEmpty && dfa.nfa.isUtf8 || decide (i.haystackEnd < i.end) ||
      !Util.Prefilter.isLocalOpt dfa.config.getPrefilter i.haystack) = true
  · have : dfa.endInput i = i.cut := by
      unfold DFA.endInput; simp only [hc, ↓reduceIte]; exact Input.toEnd_eq_cut i hE
    rw [this]
  · have hu : (dfa.nfa.hasEmpty && dfa.nfa.isUtf8) = false := by
      cases hx : (dfa.nfa.hasEmpty && dfa.nfa.isUtf8)
      · rfl
      · exfalso; apply hc; simp [hx]
    have he : i.end ≤ i.haystackEnd := by
      by_cases h : i.haystackEnd < i.end
      · exfalso; apply hc; simp [h]
      · omega
    have hl : Util.Prefilter.isLocalOpt dfa.config.getPrefilter i.haystack = true := by
      cases hx : Util.Prefilter.isLocalOpt dfa.config.getPrefilter i.haystack
      · exfalso; apply hc; simp [hx]
      · rfl
    have : dfa.endInput i = i := by unfold DFA.endInput; simp only [hc, Bool.false_eq_true, ↓reduceIte]
    rw [this]
    simp only [hu, Bool.not_false, ↓reduceIte]
    rw [findFwd_cut dfa i ⟨he, hE, hs⟩ hl]

/-- info: 'Leangrep.RegexAutomata.Hybrid.DFA.trySearchFwd_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DFA.trySearchFwd_cut

/-! ## `trySearchFwd` and A6's primary theorem (moved from `Hybrid/Search.lean`, PLAN.md P21.18)

`Search.findFwd` runs `findFwdImpFast`, so the two theorems that unfold it read `findFwdImpFast_eq`. -/

section
open Leangrep.RegexAutomata (StateID PatternID MatchKind)
open Leangrep.RegexAutomata.Nfa.Thompson (NFA PrefilterSkipsH PrefilterSkips prefilterSkips_cut Compiler)
open Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexAutomata.Util.Start (Start StartByteMap)

theorem trySearchFwd_inv (dfa : DFA) (input : Input) (c : Cache) (hN : FwdNfa dfa) (hutf8 : dfa.nfa.utf8 = false)
    (hno : input.anchored = .no) (hc : FwdOut dfa c) :
    FwdOut dfa ((dfa.trySearchFwd input).runOn c).2 ∧
      (FwdIn dfa (dfa.endInput input) dfa.config.getPrefilter → ∀ m, ((dfa.trySearchFwd input).runOn c).1 = .ok m →
        FwdPost dfa.nfa (dfa.endInput input) m) := by
  have hu : (dfa.nfa.hasEmpty && dfa.nfa.isUtf8) = false := by
    simp [NFA.isUtf8, hutf8]
  have key : (dfa.trySearchFwd input).runOn c = (Search.findFwd dfa (dfa.endInput input)).runOn c := by
    unfold DFA.trySearchFwd
    simp only [hu, runOn_bind]
    generalize (Search.findFwd dfa (dfa.endInput input)).runOn c = r
    obtain ⟨r1, c1⟩ := r
    cases r1 with
    | error e => rfl
    | ok x => cases x <;> rfl
  rw [key]
  have hno' : (dfa.endInput input).anchored = .no := by rw [DFA.endInput_anchored]; exact hno
  generalize dfa.endInput input = input at hno' ⊢
  clear hno
  have hno := hno'
  unfold Search.findFwd
  simp only [findFwdImpFast_eq]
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

/-- `DFA.trySearchFwd_spec`'s proof on the haystack itself, for an input with no end but its size (`Input.ValidH`). -/
theorem DFA.trySearchFwd_specImp (comp : Compiler) (hirs : Array RegexSyntax.Hir) (cfg : Config) (nfa : NFA) (dfa : DFA)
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
        (input.ValidH →
          (∀ pre, cfg.getPrefilter = some pre → PrefilterSkipsH pre input (nfa.StartsH input)) →
          ∀ m, ((dfa.trySearchFwd input).run c).1 = .ok m →
            (input.earliest = false → nfa.HalfSpecH input m) ∧
            (m.isSome ↔ ∃ pid s e, nfa.InputMatchH input pid s e)) := by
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
  rw [DFA.endInput_self dfa input (Nat.le_of_eq hv.noEnd.symm)] at h2
  have hFI : FwdIn dfa input dfa.config.getPrefilter :=
    ⟨hv, hno, hskip,
      fun p hp pos sp _ hpos hf =>
        prefilter_find_le p input.haystack ⟨pos, input.end⟩ sp hv.end_le hv.size_lt hf,
      fun ha => hapre ((stateID_beq_iff _ _).mp ha)⟩
  exact h2 hFI m hm

/-- primary-spec (A6): when the forward lazy DFA answers, its answer meets the NFA's specification. The search
runs on the input's cut (`Input.toEnd_eq_cut`), where the specification is `DFA.trySearchFwd_specImp`'s. -/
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
  obtain ⟨Inv, h0, hI⟩ := DFA.trySearchFwd_specImp comp hirs cfg nfa dfa hcomp hwfh hrevc hok hwf hsa hapre hutf8 hrev
    hkind hun
  refine ⟨Inv, h0, fun input c hc hno => ⟨(hI input c hc hno).1, fun hv hskip m hm => ?_⟩⟩
  have key : (dfa.trySearchFwd input).run c = (dfa.trySearchFwd input.cut).run c := by
    rw [DFA.trySearchFwd_cut dfa input hv.hend_le hv.hs_le]
  rw [key] at hm
  have := (hI input.cut c hc hno).2 hv.cut (fun p hp => prefilterSkips_cut.mp (hskip p hp)) m hm
  exact ⟨fun he => NFA.halfSpec_cut.mpr (this.1 he), this.2⟩

/-- info: 'Leangrep.RegexAutomata.Hybrid.DFA.trySearchFwd_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DFA.trySearchFwd_spec

/-- `DFA.trySearchFwd_spec` for an input with no end but its haystack's size (`Input.ValidH`), on the haystack: the
form the `meta` proofs read. -/
theorem DFA.trySearchFwd_specH (comp : Compiler) (hirs : Array RegexSyntax.Hir) (cfg : Config) (nfa : NFA) (dfa : DFA)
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
        (input.ValidH →
          (∀ pre, cfg.getPrefilter = some pre → PrefilterSkipsH pre input (nfa.StartsH input)) →
          ∀ m, ((dfa.trySearchFwd input).run c).1 = .ok m →
            (input.earliest = false → nfa.HalfSpecH input m) ∧
            (m.isSome ↔ ∃ pid s e, nfa.InputMatchH input pid s e)) := by
  obtain ⟨Inv, h0, hI⟩ := DFA.trySearchFwd_spec comp hirs cfg nfa dfa hcomp hwfh hrevc hok hwf hsa hapre hutf8 hrev
    hkind hun
  refine ⟨Inv, h0, fun input c hc hno => ⟨(hI input c hc hno).1, fun hv hskip m hm => ?_⟩⟩
  have hcut : input.cut = input := Input.cut_eq input hv.noEnd
  have hsk : ∀ pre, cfg.getPrefilter = some pre → PrefilterSkips pre input (nfa.Starts input) := by
    intro p hp
    rw [prefilterSkips_cut, NFA.starts_cut, hcut]
    exact hskip p hp
  have := (hI input c hc hno).2 hv.valid hsk m hm
  have h1 : input.earliest = false → nfa.HalfSpecH input.cut m := fun he => NFA.halfSpec_cut.mp (this.1 he)
  rw [hcut] at h1
  have h2 : ∀ pid s e, nfa.InputMatch input pid s e ↔ nfa.InputMatchH input pid s e := fun _ _ _ => by
    rw [NFA.inputMatch_cut, hcut]
  exact ⟨h1, this.2.trans (exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => h2 _ _ _)⟩

/-- info: 'Leangrep.RegexAutomata.Hybrid.DFA.trySearchFwd_specH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DFA.trySearchFwd_specH

end

end Leangrep.RegexAutomata.Hybrid
