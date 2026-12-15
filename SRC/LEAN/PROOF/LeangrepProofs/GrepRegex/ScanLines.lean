import CODE.Leangrep.GrepRegex.Matcher
import PROOF.LeangrepProofs.GrepRegex.Matcher
import PROOF.LeangrepProofs.RegexAutomata.Hybrid.SearchRO
import PROOF.LeangrepProofs.RegexAutomata.Meta.Regex
import PROOF.LeangrepProofs.GrepRegex.FoldMatches

/-!
# Proofs about `scanCandidateLines` of `Leangrep/GrepRegex/Matcher.lean` (PLAN.md P21.5)

`RegexMatcher`'s override of `Matcher.scanCandidateLines` (`scanCandidateLinesImpl`: `preLines` for the `Pre`
strategy, `coreLines` for the lazy DFA, both without a fast-line regex) answers what the default body answers,
the whole `RegexCache` included: `RegexMatcher.scanCandidateLines_eq`, for every matcher, cache and `step`.

The default body is `Matcher.scanLines` over `candidateLine` of each line's window. `find_impossible`, `find_pre`
and `find_core` say what one such search is; `preLines_eq` and `coreLines_eq_aux` are inductions on the fuel. In
`coreLines_eq_aux` the forward cache the default body holds is the one `coreLines` holds with the counters of the
finished read-only searches written (`if searched then addSearched forward acc else forward`, under
`searched = false → acc = 0`). A line the read-only loops finish moves into the counters by `findFwdImp_done`
(`fwdLoopRO_virt`: the loops on that cache and the line's window are the loops on `coreLines`'s cache and the whole
haystack, by `fwdLoopRO_counters` and `fwdLoopRO_input`; `fwdLoopRO_done_ge`: the search's length is `fin - at0`,
an induction of its own over the loops). Every other line is `findFwdImp` on that cache (`fast_restart`,
`fast_loop`, from `findFwdImpFast_eq`), then `coreLines`'s `slow` arm by arm (the tactic `slow_tac`).
-/

namespace Leangrep.GrepRegex
open Leangrep.RegexAutomata Leangrep.RegexAutomata.Hybrid Leangrep.RegexAutomata.Hybrid.Search

/-! ## One line's search in the default body -/

theorem window_eq (hay : ByteArray) (pos : Nat) (hpos : pos ≤ hay.size) :
    RegexMatcher.window hay pos =
      { haystack := hay, span := ⟨pos, hay.size⟩, anchored := .no, earliest := false, haystackStart := pos } := by
  unfold RegexMatcher.window
  rw [setRange_eq hay pos hpos]

/-- The line's window has no end before its haystack's (P21.19): the search entries' `toEnd` is the window. -/
theorem window_toEnd (hay : ByteArray) (pos : Nat) (hpos : pos ≤ hay.size) :
    (RegexMatcher.window hay pos).toEnd = RegexMatcher.window hay pos := by
  rw [window_eq hay pos hpos]; exact Input.toEnd_self _ (Nat.le_refl _)

theorem window_endInput (dfa : Hybrid.DFA) (hay : ByteArray) (pos : Nat) (hpos : pos ≤ hay.size) :
    dfa.endInput (RegexMatcher.window hay pos) = RegexMatcher.window hay pos := by
  rw [window_eq hay pos hpos]; exact Hybrid.DFA.endInput_self dfa _ (Nat.le_refl _)

/-- `impossibleAt` is `isImpossible` of the line's window. -/
theorem impossibleAt_eq (info : Meta.RegexInfo) (hay : ByteArray) (pos : Nat) (hpos : pos ≤ hay.size) :
    info.isImpossible (RegexMatcher.window hay pos) = RegexMatcher.impossibleAt info hay.size pos := by
  rw [window_eq hay pos hpos]
  unfold Meta.RegexInfo.isImpossible RegexMatcher.impossibleAt
  simp only [Id.run, pure, Input.start, Input.end, Input.getSpan, Span.len, Meta.RegexInfo.isAnchoredStart,
    Input.getAnchored, Anchored.isAnchored, Nat.lt_irrefl, gt_iff_lt, decide_false, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, Bool.false_or, Nat.min_self]
  cases info.propsUnion.minimumLen with
  | none => rfl
  | some minlen =>
    dsimp only
    by_cases h1 : hay.size - pos < minlen
    · simp only [h1, ↓reduceIte]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : (info.isAlwaysAnchoredStart && info.isAlwaysAnchoredEnd) = true
      · simp only [h2, ↓reduceIte]
        cases info.propsUnion.maximumLen with
        | none => rfl
        | some maxlen =>
          dsimp only
          by_cases h3 : maxlen < hay.size - pos
          · simp [h3]
          · simp [h3]
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]

/-- The default body's search of one line. -/
theorem fclw_eq (m : RegexMatcher) (hay : ByteArray) (pos : Nat) (cache : RegexCache) :
    Matcher.findCandidateLineWindow m hay pos cache =
      ((m.candidateLine (RegexMatcher.window hay pos) cache).2,
        .ok (m.candidateLine (RegexMatcher.window hay pos) cache).1) := rfl

/-- Without a fast-line regex, the candidate-line search is the main regex's half search. -/
theorem candidateLine_none (m : RegexMatcher) (hfl : m.fastLineRegex = none) (input : Input)
    (regex : Meta.Cache) (fastLine : Option Meta.Cache) :
    m.candidateLine input ⟨regex, fastLine⟩ =
      (((m.regex.searchHalfWith input).run regex).1.map (fun x => Matcher.LineMatchKind.confirmed x.offset),
        ⟨((m.regex.searchHalfWith input).run regex).2, fastLine⟩) := by
  obtain ⟨config, rg, fl, nm⟩ := m
  dsimp only at hfl
  subst hfl
  rfl

/-- A line that cannot match: no search, the cache untouched. -/
theorem find_impossible (m : RegexMatcher) (hfl : m.fastLineRegex = none) (hay : ByteArray) (pos : Nat)
    (hpos : pos ≤ hay.size) (himp : RegexMatcher.impossibleAt m.regex.info hay.size pos = true)
    (cache : RegexCache) :
    Matcher.findCandidateLineWindow m hay pos cache = (cache, .ok none) := by
  obtain ⟨regex, fastLine⟩ := cache
  rw [fclw_eq, candidateLine_none m hfl, Meta.Regex.searchHalfWith_run, window_toEnd hay pos hpos, impossibleAt_eq _ _ _ hpos, himp]
  rfl

/-- The `Pre` strategy's search of one line: the prefilter's, the cache untouched. -/
theorem find_pre (m : RegexMatcher) (hfl : m.fastLineRegex = none) (p : Meta.Pre) (hst : m.regex.strat = .pre p)
    (hay : ByteArray) (pos : Nat) (hpos : pos ≤ hay.size)
    (himp : RegexMatcher.impossibleAt m.regex.info hay.size pos = false) (cache : RegexCache) :
    Matcher.findCandidateLineWindow m hay pos cache =
      (cache, .ok ((p.pre.find hay ⟨pos, hay.size⟩).map fun sp =>
        Matcher.LineMatchKind.confirmed (if sp.start ≤ sp.end then sp.end else (Match.new PatternID.ZERO sp).end))) := by
  obtain ⟨regex, fastLine⟩ := cache
  rw [fclw_eq, candidateLine_none m hfl, Meta.Regex.searchHalfWith_run, window_toEnd hay pos hpos, impossibleAt_eq _ _ _ hpos, himp, hst,
    window_eq hay pos hpos]
  simp only [Bool.false_eq_true, ↓reduceIte, Meta.Strategy.searchHalf, Meta.Pre.search, Input.isDone,
    Input.getAnchored, Anchored.isAnchored, Input.getSpan]
  have hd : ¬ pos > hay.size := by omega
  simp only [gt_iff_lt, hd, decide_false, Bool.false_eq_true, ↓reduceIte]
  have hrun : ∀ (a : Option HalfMatch), ((pure a : StateM Meta.Cache (Option HalfMatch)).run regex) = (a, regex) :=
    fun _ => rfl
  rw [hrun]
  dsimp only
  cases p.pre.find hay ⟨pos, hay.size⟩ with
  | none => rfl
  | some sp =>
    simp only [Option.map_some, HalfMatch.new]
    by_cases h : sp.start ≤ sp.end
    · simp [h, Match.new, Match.end]
    · simp [h]

/-- The `Pre` strategy's lines. -/
theorem preLines_eq (m : RegexMatcher) (hfl : m.fastLineRegex = none) (p : Meta.Pre) (hst : m.regex.strat = .pre p)
    (hay : ByteArray) {σ : Type} (step : σ → Nat → σ × Option Nat) :
    ∀ (fuel pos : Nat) (cache : RegexCache) (s : σ),
      Matcher.scanLines (Matcher.findCandidateLineWindow m hay) hay.size step fuel pos cache s =
        (cache, .ok (RegexMatcher.preLines p.pre m.regex.info hay step fuel pos s)) := by
  intro fuel
  induction fuel with
  | zero => intro pos cache s; rfl
  | succ fuel ih =>
    intro pos cache s
    rw [Matcher.scanLines, RegexMatcher.preLines]
    by_cases hpos : pos ≥ hay.size
    · simp only [hpos, ↓reduceIte, decide_true, Bool.true_or]
    · have hle : pos ≤ hay.size := by omega
      simp only [hpos, ↓reduceIte, decide_false, Bool.false_or]
      cases himp : RegexMatcher.impossibleAt m.regex.info hay.size pos with
      | true =>
        rw [find_impossible m hfl hay pos hle himp]
        rfl
      | false =>
        rw [find_pre m hfl p hst hay pos hle himp]
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases p.pre.find hay ⟨pos, hay.size⟩ with
        | none => rfl
        | some sp =>
          simp only [Option.map_some]
          rcases hstep : step s (if sp.start ≤ sp.end then sp.end else (Match.new PatternID.ZERO sp).end) with ⟨s', n⟩
          cases n with
          | none => rfl
          | some next => exact ih next cache s'

/-! ## The lazy DFA's search of one line -/

/-- Without the skip of empty matches in UTF-8 mode, the lazy DFA's search of a window is `findFwdImp`. -/
theorem trySearchFwd_window (dfa : Hybrid.DFA) (hu : (dfa.nfa.hasEmpty && dfa.nfa.isUtf8) = false) (hay : ByteArray)
    (pos : Nat) (hpos : pos ≤ hay.size) (c : Hybrid.Cache) :
    (dfa.trySearchFwd (RegexMatcher.window hay pos)).runOn c =
      (findFwdImp dfa (RegexMatcher.window hay pos) dfa.config.getPrefilter false).runOn c := by
  have key : (dfa.trySearchFwd (RegexMatcher.window hay pos)).runOn c =
      (findFwd dfa (RegexMatcher.window hay pos)).runOn c := by
    unfold DFA.trySearchFwd
    simp only [hu, runOn_bind, window_endInput dfa hay pos hpos]
    generalize (Search.findFwd dfa _).runOn c = r
    obtain ⟨r1, c1⟩ := r
    cases r1 with
    | error e => rfl
    | ok x => cases x <;> rfl
  rw [key, window_eq hay pos hpos]
  unfold findFwd
  have hd : ¬ pos > hay.size := by omega
  simp [findFwdImpFast_eq, Input.isDone, Input.getAnchored, Anchored.isAnchored, Input.getEarliest, hd]

/-- The lazy DFA's search of one line: `findFwdImp` on the forward cache, and the PikeVM on an error. -/
theorem find_core (m : RegexMatcher) (hfl : m.fastLineRegex = none) (c : Meta.Core) (hst : m.regex.strat = .core c)
    (h : Hybrid.Regex) (hh : c.hybrid = some h) (hu : (h.forward.nfa.hasEmpty && h.forward.nfa.isUtf8) = false)
    (hay : ByteArray) (pos : Nat) (hpos : pos ≤ hay.size)
    (himp : RegexMatcher.impossibleAt m.regex.info hay.size pos = false)
    (capmatches : Util.Captures) (pikevm : Nfa.Thompson.PikeVM.Cache) (forward reverse : Hybrid.Cache) (nofail : Nat)
    (fastLine : Option Meta.Cache) :
    Matcher.findCandidateLineWindow m hay pos
        ⟨{ capmatches, pikevm, hybrid := some { forward, reverse }, nofail }, fastLine⟩ =
      match (findFwdImp h.forward (RegexMatcher.window hay pos) h.forward.config.getPrefilter false).runOn forward with
      | (.ok r, f) =>
        (⟨{ capmatches, pikevm, hybrid := some { forward := f, reverse }, nofail }, fastLine⟩,
          .ok (r.map fun x => Matcher.LineMatchKind.confirmed x.offset))
      | (.error _, f) =>
        (⟨((c.searchHalfNofail (RegexMatcher.window hay pos)).run
              { capmatches, pikevm, hybrid := some { forward := f, reverse }, nofail }).2, fastLine⟩,
          .ok (((c.searchHalfNofail (RegexMatcher.window hay pos)).run
              { capmatches, pikevm, hybrid := some { forward := f, reverse }, nofail }).1.map
            fun x => Matcher.LineMatchKind.confirmed x.offset)) := by
  rw [fclw_eq, candidateLine_none m hfl, Meta.Regex.searchHalfWith_run, window_toEnd hay pos hpos, impossibleAt_eq _ _ _ hpos, himp, hst]
  simp only [Bool.false_eq_true, ↓reduceIte, Meta.Strategy.searchHalf]
  rw [Meta.Core.searchHalf_run_some c h hh _ _ ⟨forward, reverse⟩ rfl, trySearchFwd_window _ hu _ _ hpos]
  generalize (findFwdImp h.forward (RegexMatcher.window hay pos) h.forward.config.getPrefilter false).runOn forward = p
  obtain ⟨r, f⟩ := p
  cases r <;> rfl

/-! ## A search the read-only loops finish ends at or after its start -/

theorem finish_g (dfa : Hybrid.DFA) (c : Hybrid.Cache) (i : Input) (sid ms : LazyStateID) (ma upd fin : Nat)
    (ms' : LazyStateID) (ma' : Nat) (h : fwdFinishRO dfa c i sid ms ma upd = .done fin ms' ma') : fin = i.end := by
  unfold fwdFinishRO at h
  dsimp only at h
  split at h
  · split at h
    · cases h
    · split at h <;> (simp only [FwdRO.done.injEq] at h; exact h.1.symm)
  · split at h
    · cases h
    · split at h <;> (simp only [FwdRO.done.injEq] at h; exact h.1.symm)

/-- The loop's claim at `«at»`: a finished search ends at or after `lo`. -/
def LoopG (dfa : Hybrid.DFA) (c : Hybrid.Cache) (i : Input) (pre : Option Util.Prefilter) (earliest univ : Bool)
    (lo «at» : Nat) : Prop :=
  ∀ (sid ms : LazyStateID) (ma upd fin : Nat) (ms' : LazyStateID) (ma' : Nat),
    fwdLoopRO dfa c i pre earliest univ «at» sid ms ma upd = .done fin ms' ma' → lo ≤ fin

/-- The second half's claim at `«at»`. -/
def AfterG (dfa : Hybrid.DFA) (c : Hybrid.Cache) (i : Input) (pre : Option Util.Prefilter) (earliest univ : Bool)
    (lo «at» : Nat) : Prop :=
  ∀ (h : «at» < i.end) (sid ms : LazyStateID) (ma upd fin : Nat) (ms' : LazyStateID) (ma' : Nat),
    fwdAfterRO dfa c i pre earliest univ «at» sid ms ma upd h = .done fin ms' ma' → lo ≤ fin

theorem after_g {dfa : Hybrid.DFA} {c : Hybrid.Cache} {i : Input} (pre : Option Util.Prefilter) (earliest univ : Bool)
    (lo : Nat) (hlo : lo ≤ i.end) («at» : Nat) (hat0 : lo ≤ «at»)
    (H : ∀ at', «at» < at' → LoopG dfa c i pre earliest univ lo at') :
    AfterG dfa c i pre earliest univ lo «at» := by
  intro h sid ms ma upd fin ms' ma' hd
  rw [fwdAfterRO.eq_def] at hd
  dsimp only at hd
  by_cases ht : sid.isTagged = true
  · simp only [ht, ↓reduceIte] at hd
    by_cases hs : sid.isStart = true
    · simp only [hs, ↓reduceIte] at hd
      cases pre with
      | none => exact H _ (by omega) _ _ _ _ _ _ _ hd
      | some pf =>
        dsimp only at hd
        cases hf : pf.find i.haystack ⟨«at», i.end⟩ with
        | none =>
          rw [hf] at hd
          simp only [FwdRO.done.injEq] at hd
          omega
        | some span =>
          rw [hf] at hd
          dsimp only at hd
          by_cases hgt : span.start > «at»
          · simp only [hgt, ↓reduceIte] at hd
            cases univ
            · simp only [Bool.not_false, ↓reduceIte] at hd
              by_cases hk : (startStateRO dfa c
                  (Util.Start.Config.fromInputForward (i.setStart span.start))).isUnknown = true
              · simp only [hk, ↓reduceIte] at hd
                cases hd
              · simp only [hk, Bool.false_eq_true, ↓reduceIte] at hd
                exact H _ hgt _ _ _ _ _ _ _ hd
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hd
              exact H _ hgt _ _ _ _ _ _ _ hd
          · simp only [hgt, ↓reduceIte] at hd
            exact H _ (by omega) _ _ _ _ _ _ _ hd
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hd
      by_cases hm : sid.isMatch = true
      · simp only [hm, ↓reduceIte] at hd
        cases earliest
        · simp only [Bool.false_eq_true, ↓reduceIte] at hd
          exact H _ (by omega) _ _ _ _ _ _ _ hd
        · simp only [↓reduceIte, FwdRO.done.injEq] at hd
          omega
      · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hd
        by_cases hdd : sid.isDead = true
        · simp only [hdd, ↓reduceIte, FwdRO.done.injEq] at hd
          omega
        · simp only [hdd, Bool.false_eq_true, ↓reduceIte] at hd
          cases hd
  · simp only [ht, Bool.false_eq_true, ↓reduceIte] at hd
    exact H _ (by omega) _ _ _ _ _ _ _ hd

theorem loop_g {dfa : Hybrid.DFA} {c : Hybrid.Cache} {i : Input} (pre : Option Util.Prefilter) (earliest univ : Bool)
    (lo : Nat) (hlo : lo ≤ i.end) («at» : Nat) (hat0 : lo ≤ «at»)
    (H : «at» < i.end → ∀ at', «at» < at' → LoopG dfa c i pre earliest univ lo at') :
    LoopG dfa c i pre earliest univ lo «at» := by
  intro sid ms ma upd fin ms' ma' hd
  rw [fwdLoopRO.eq_def] at hd
  by_cases hat : «at» < i.end
  · have hA : ∀ at', «at» ≤ at' → AfterG dfa c i pre earliest univ lo at' :=
      fun at' hle => after_g pre earliest univ lo hlo at' (by omega) (fun a ha => H hat a (by omega))
    rw [dite_eq_left_of_eq_true (eq_true hat)] at hd
    dsimp only at hd
    by_cases ht : sid.isTagged = true
    · simp only [ht, ↓reduceIte] at hd
      by_cases hu : (nextStateRO dfa c sid i.haystack[«at»]!).isUnknown = true
      · simp only [hu, ↓reduceIte] at hd
        cases hd
      · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hd
        exact hA «at» (Nat.le_refl _) hat _ _ _ _ _ _ _ hd
    · simp only [ht, Bool.false_eq_true, ↓reduceIte] at hd
      by_cases hst : (scanFwdFast dfa.classes.classes c.trans i.haystack i.end «at» sid).stopped = true
      · have hpos := scanFwdFast_stopped' dfa.classes.classes c.trans i.haystack i.end «at» sid hst
        simp only [hst, Bool.not_true, Bool.false_eq_true, ↓reduceDIte] at hd
        by_cases hu : (scanFwdFast dfa.classes.classes c.trans i.haystack i.end «at» sid).next.isUnknown = true
        · simp only [hu, ↓reduceIte] at hd
          cases hd
        · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hd
          exact hA _ hpos.1 hpos.2 _ _ _ _ _ _ _ hd
      · have hst1 : (scanFwdFast dfa.classes.classes c.trans i.haystack i.end «at» sid).stopped = false := by
          simpa using hst
        simp only [hst1, Bool.not_false, ↓reduceDIte] at hd
        have := finish_g _ _ _ _ _ _ _ _ _ _ hd
        omega
  · rw [dite_eq_right_of_eq_false (eq_false hat)] at hd
    have := finish_g _ _ _ _ _ _ _ _ _ _ hd
    omega

theorem loop_g_all {dfa : Hybrid.DFA} {c : Hybrid.Cache} {i : Input} (pre : Option Util.Prefilter)
    (earliest univ : Bool) (lo : Nat) (hlo : lo ≤ i.end) :
    ∀ «at», lo ≤ «at» → LoopG dfa c i pre earliest univ lo «at» := by
  suffices h : ∀ n «at», i.end - «at» = n → lo ≤ «at» → LoopG dfa c i pre earliest univ lo «at» from
    fun «at» => h _ «at» rfl
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro «at» hn hat0
    exact loop_g pre earliest univ lo hlo «at» hat0
      (fun hat at' hlt => ih (i.end - at') (by omega) at' rfl (by omega))

/-- A search the read-only loops finish, begun at or before the input's end, ends at or after its start: its
length is `fin - at`. -/
theorem fwdLoopRO_done_ge (dfa : Hybrid.DFA) (c : Hybrid.Cache) (i : Input) (pre : Option Util.Prefilter)
    (earliest univ : Bool) («at» : Nat) (sid ms : LazyStateID) (ma upd fin : Nat) (ms' : LazyStateID) (ma' : Nat)
    (hle : «at» ≤ i.end) (h : fwdLoopRO dfa c i pre earliest univ «at» sid ms ma upd = .done fin ms' ma') :
    «at» ≤ fin :=
  loop_g_all pre earliest univ «at» hle «at» (Nat.le_refl _) sid ms ma upd fin ms' ma' h

/-! ## The slow path's searches are `findFwdImp` -/

theorem fast_restart (dfa : Hybrid.DFA) (V : Hybrid.Cache) (w : Input) (pre : Option Util.Prefilter) (at0 : Nat)
    (hs : fwdStartRO dfa V w pre = .restart at0) :
    (do
      let sid ← prefilterRestart dfa w at0
      Cache.searchStart at0
      fwdLoop dfa w pre false dfa.nfa.lookSetPrefixAny.isEmpty at0 sid none :
        LazyM MatchError (Option HalfMatch)).runOn V =
      (findFwdImp dfa w pre false).runOn V := by
  rw [← findFwdImpFast_eq]
  unfold findFwdImpFast
  simp only [runOn_bind, runOn_get, hs]

theorem fast_loop (dfa : Hybrid.DFA) (V : Hybrid.Cache) (w : Input) (pre : Option Util.Prefilter) (at0 : Nat)
    (sid : LazyStateID) (r : FwdRO) (hs : fwdStartRO dfa V w pre = .loop at0 sid)
    (hl : fwdLoopRO dfa V w pre false dfa.nfa.lookSetPrefixAny.isEmpty at0 sid unknownRO 0 at0 = r) :
    (do
      Cache.searchStart at0
      resumeFwd dfa w pre false dfa.nfa.lookSetPrefixAny.isEmpty r :
        LazyM MatchError (Option HalfMatch)).runOn V =
      (findFwdImp dfa w pre false).runOn V := by
  rw [← findFwdImpFast_eq]
  unfold findFwdImpFast
  simp only [runOn_bind, runOn_get, hs, hl]

/-! ## The lazy DFA's lines -/

/-- `coreLines`'s answer as the default body's. -/
def lift {σ : Type} (x : RegexCache × (σ × Option Nat)) : RegexCache × Except Matcher.NoError (σ × Option Nat) :=
  (x.1, .ok x.2)

/-- Without a prefilter, the search of a line's window begins in the start state of a text's start. -/
theorem fwdStartRO_none (dfa : Hybrid.DFA) (forward : Hybrid.Cache) (hay : ByteArray) (pos : Nat)
    (hpos : pos ≤ hay.size) :
    fwdStartRO dfa forward (RegexMatcher.window hay pos) none =
      if (startStateRO dfa forward { lookBehind := none, anchored := .no }).isUnknown then FwdStart.fresh
      else FwdStart.loop pos (startStateRO dfa forward { lookBehind := none, anchored := .no }) := by
  rw [window_eq hay pos hpos]
  unfold fwdStartRO
  simp [Util.Start.Config.fromInputForward, Input.start, Input.getAnchored]

/-- The counters `coreLines` has not written yet change nothing the read-only start reads. -/
theorem fwdStartRO_virt (dfa : Hybrid.DFA) (forward : Hybrid.Cache) (acc : Nat) (searched : Bool) (input : Input)
    (pre : Option Util.Prefilter) :
    fwdStartRO dfa (if searched = true then addSearched forward acc else forward) input pre =
      fwdStartRO dfa forward input pre := by
  cases searched <;> rfl

/-- The read-only loops on the cache the default body holds and the line's window are `coreLines`'s, on the cache
it holds and the whole haystack. -/
theorem fwdLoopRO_virt (dfa : Hybrid.DFA) (forward : Hybrid.Cache) (acc : Nat) (searched : Bool) (hay : ByteArray)
    (pos : Nat) (pre : Option Util.Prefilter) (univ : Bool) (at0 : Nat) (sid : LazyStateID) (hpos : pos ≤ hay.size)
    (h1 : pos ≤ at0) :
    fwdLoopRO dfa (if searched = true then addSearched forward acc else forward) (RegexMatcher.window hay pos) pre
        false univ at0 sid unknownRO 0 at0 =
      fwdLoopRO dfa forward (Input.new hay) pre false univ at0 sid unknownRO 0 at0 := by
  have hc : fwdLoopRO dfa (if searched = true then addSearched forward acc else forward)
      (RegexMatcher.window hay pos) pre false univ at0 sid unknownRO 0 at0 =
      fwdLoopRO dfa forward (RegexMatcher.window hay pos) pre false univ at0 sid unknownRO 0 at0 := by
    cases searched with
    | false => rfl
    | true => exact fwdLoopRO_counters dfa forward _ none _ pre false univ at0 sid unknownRO 0 at0
  rw [hc, window_eq hay pos hpos]
  exact fwdLoopRO_input dfa forward _ _ pre false univ at0 sid unknownRO 0 at0 rfl rfl rfl rfl h1 (Nat.zero_le _)

set_option hygiene false in
/-- A goal of the slow path's shape, both sides a match on one `findFwdImp` run. -/
local macro "slow_tac" : tactic => `(tactic| (
  generalize (findFwdImp h.forward (RegexMatcher.window hay pos) _ false).runOn _ = p
  obtain ⟨r, f⟩ := p
  cases r with
  | error e =>
    dsimp only
    rw [Meta.Core.searchHalfNofail_run]
    dsimp only
    generalize (c.pikevm.searchHalf (RegexMatcher.window hay pos)).run pikevm = q
    obtain ⟨r', pc⟩ := q
    cases r' with
    | none => rfl
    | some hm =>
      simp only [Option.map_some]
      rcases hstep : step s hm.offset with ⟨s', n⟩
      cases n with
      | none => rfl
      | some next =>
        have := ih next capmatches pc reverse (nofail + 1) f 0 false s' (fun _ => rfl)
        simp only [Bool.false_eq_true, ↓reduceIte] at this
        exact this
  | ok x =>
    cases x with
    | none => rfl
    | some hm =>
      simp only [Option.map_some]
      rcases hstep : step s hm.offset with ⟨s', n⟩
      cases n with
      | none => rfl
      | some next =>
        have := ih next capmatches pikevm reverse nofail f 0 false s' (fun _ => rfl)
        simp only [Bool.false_eq_true, ↓reduceIte] at this
        exact this))

theorem coreLines_eq_aux (m : RegexMatcher) (hfl : m.fastLineRegex = none) (c : Meta.Core)
    (hst : m.regex.strat = .core c) (h : Hybrid.Regex) (hh : c.hybrid = some h)
    (hu : (h.forward.nfa.hasEmpty && h.forward.nfa.isUtf8) = false) (hay : ByteArray) {σ : Type}
    (step : σ → Nat → σ × Option Nat) (fastLine : Option Meta.Cache) (pre : Option Util.Prefilter)
    (hpre : h.forward.config.getPrefilter = pre) :
    ∀ (fuel pos : Nat) (capmatches : Util.Captures) (pikevm : Nfa.Thompson.PikeVM.Cache) (reverse : Hybrid.Cache)
      (nofail : Nat) (forward : Hybrid.Cache) (acc : Nat) (searched : Bool) (s : σ), (searched = false → acc = 0) →
      Matcher.scanLines (Matcher.findCandidateLineWindow m hay) hay.size step fuel pos
          ⟨{ capmatches, pikevm,
             hybrid := some { forward := if searched then addSearched forward acc else forward, reverse }, nofail },
            fastLine⟩ s =
        lift (RegexMatcher.coreLines c m.regex.info h.forward pre h.forward.nfa.lookSetPrefixAny.isEmpty
          (Input.new hay) hay step capmatches pikevm reverse nofail fastLine fuel pos forward acc searched s) := by
  intro fuel
  induction fuel with
  | zero => intro pos capmatches pikevm reverse nofail forward acc searched s _; rfl
  | succ fuel ih =>
    intro pos capmatches pikevm reverse nofail forward acc searched s hacc
    rw [Matcher.scanLines]
    by_cases hpos : pos ≥ hay.size
    · cases pre <;>
        (rw [RegexMatcher.coreLines]; simp only [hpos, ↓reduceIte, decide_true, Bool.true_or]; rfl)
    · have hle : pos ≤ hay.size := by omega
      simp only [hpos, ↓reduceIte]
      cases himp : RegexMatcher.impossibleAt m.regex.info hay.size pos with
      | true =>
        rw [find_impossible m hfl hay pos hle himp]
        cases pre <;>
          (rw [RegexMatcher.coreLines]; simp only [himp, ↓reduceIte, Bool.or_true]; rfl)
      | false =>
        rw [find_core m hfl c hst h hh hu hay pos hle himp, hpre]
        cases pre
        all_goals rw [RegexMatcher.coreLines]
        all_goals simp only [hpos, himp, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        all_goals try rw [← fwdStartRO_none h.forward forward hay pos hle]
        all_goals (
          generalize hs : fwdStartRO h.forward forward (RegexMatcher.window hay pos) _ = e
          have hsV := (fwdStartRO_virt h.forward forward acc searched (RegexMatcher.window hay pos) _).trans hs
          cases e with
          | nothing =>
            rw [findFwdImp_nothing h.forward _ _ _ false hsV]
            rfl
          | fresh => slow_tac
          | restart at0 =>
            dsimp only
            rw [fast_restart h.forward _ _ _ at0 hsV]
            slow_tac
          | loop at0 sid =>
            by_cases hg : (decide (at0 < pos) || decide (at0 > hay.size)) = true
            · simp only [hg, ↓reduceIte]
              slow_tac
            · simp only [hg, Bool.false_eq_true, ↓reduceIte]
              have h1 : pos ≤ at0 := by
                simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hg
                omega
              have h2 : at0 ≤ hay.size := by
                simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hg
                omega
              generalize hl : fwdLoopRO h.forward forward (Input.new hay) _ false _ at0 sid unknownRO 0 at0 = r
              have hin := (fwdLoopRO_virt h.forward forward acc searched hay pos _ _ at0 sid hle h1).trans hl
              cases r with
              | done fin ms matAt =>
                dsimp only
                have hge : at0 ≤ fin :=
                  fwdLoopRO_done_ge h.forward forward (Input.new hay) _ false _ at0 sid unknownRO 0 at0 fin ms matAt
                    h2 hl
                have hlen : ({ start := at0, pos := fin } : SearchProgress).len = fin - at0 := by
                  simp [SearchProgress.len, hge]
                have hadd : addSearched (if searched = true then addSearched forward acc else forward) (fin - at0) =
                    addSearched forward (acc + (fin - at0)) := by
                  cases searched with
                  | true => exact addSearched_add _ _ _
                  | false => simp only [Bool.false_eq_true, ↓reduceIte, hacc rfl, Nat.zero_add]
                rw [findFwdImp_done h.forward _ _ _ false at0 sid fin ms matAt hsV hin, hlen, hadd]
                dsimp only
                by_cases hm0 : matAt = 0
                · simp only [hm0, ↓reduceIte, matOf, Option.map_none]
                  rfl
                · simp only [hm0, ↓reduceIte, matOf, Option.map_some, HalfMatch.new]
                  rcases hstep : step s (matAt - 1) with ⟨s', n⟩
                  cases n with
                  | none => rfl
                  | some next =>
                    have := ih next capmatches pikevm reverse nofail forward (acc + (fin - at0)) true s'
                      (fun hf => by cases hf)
                    simp only [↓reduceIte] at this
                    exact this
              | loop a sd mt upd =>
                dsimp only
                rw [fast_loop h.forward _ _ _ at0 sid _ hsV hin]
                slow_tac
              | after a sd mt upd =>
                dsimp only
                rw [fast_loop h.forward _ _ _ at0 sid _ hsV hin]
                slow_tac
              | restart a mt upd =>
                dsimp only
                rw [fast_loop h.forward _ _ _ at0 sid _ hsV hin]
                slow_tac)

/-! ## The override is the default body -/

/-- `RegexMatcher`'s `scanCandidateLines` answers what the default body answers, the whole `RegexCache` included. -/
theorem RegexMatcher.scanCandidateLines_eq (m : RegexMatcher) (hay : ByteArray) (start : Nat) (cache : RegexCache)
    {σ : Type} (s : σ) (step : σ → Nat → σ × Option Nat) :
    Matcher.scanCandidateLines m hay start cache s step =
      Matcher.scanLines (Matcher.findCandidateLineWindow m hay) hay.size step (hay.size + 1) start cache s := by
  show RegexMatcher.scanCandidateLinesImpl m hay start cache s step = _
  unfold RegexMatcher.scanCandidateLinesImpl
  cases hfl : m.fastLineRegex with
  | some re => cases m.regex.strat <;> rfl
  | none =>
    cases hst : m.regex.strat with
    | pre p =>
      dsimp only
      exact (preLines_eq m hfl p hst hay step (hay.size + 1) start cache s).symm
    | core c =>
      dsimp only
      cases hh : c.hybrid with
      | none => rfl
      | some h =>
        obtain ⟨⟨capmatches, pikevm, hyb, nofail⟩, fastLine⟩ := cache
        cases hyb with
        | none => rfl
        | some hc =>
          obtain ⟨forward, reverse⟩ := hc
          dsimp only
          by_cases hu : (h.forward.nfa.hasEmpty && h.forward.nfa.isUtf8) = true
          · simp only [hu, ↓reduceIte]
            rfl
          · have hu' : (h.forward.nfa.hasEmpty && h.forward.nfa.isUtf8) = false := by simpa using hu
            simp only [hu', Bool.false_eq_true, ↓reduceIte]
            have key := coreLines_eq_aux m hfl c hst h hh hu' hay step fastLine _ rfl (hay.size + 1) start capmatches
              pikevm reverse nofail forward 0 false s (fun _ => rfl)
            simp only [Bool.false_eq_true, ↓reduceIte] at key
            rw [key]
            rfl

/-- info: 'Leangrep.GrepRegex.RegexMatcher.scanCandidateLines_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RegexMatcher.scanCandidateLines_eq

open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir Leangrep.RegexAutomata.Util.Look in
/-- primary-spec (closing): of the matcher's methods, `shortestMatchAt` meets the HIR's specification, the
candidate-line search finds the first line with a match or a candidate no matching line precedes,
`scanCandidateLines` is the default body over that search, and `foldMatchesTo` is the default body over `findAt`: the
union of `shortestMatchAt_spec`, `findCandidateLineWindow_spec`, `scanCandidateLines_eq` and `foldMatchesTo_eq`;
`findAt`, `findWindow`, `capturesAt` and `findCandidateLine` are not covered. -/
theorem RegexMatcher.matcher_spec (m : RegexMatcher) (hir : Hir) (hb : m.Built hir) (htw : Meta.TwoWayAgrees) :
    (∀ (hay : ByteArray) (pos : Nat), pos ≤ hay.size → hay.size < USize.size →
        ∀ (c : RegexCache), m.CacheOf c →
      match (Matcher.shortestMatchAt m hay pos c).2 with
      | .ok none => ∀ s e, pos ≤ s → e ≤ hay.size → ¬ Matches ({} : LookMatcher) hay 0 hir s e
      | .ok (some i) => ∃ s, pos ≤ s ∧ i ≤ hay.size ∧ Matches ({} : LookMatcher) hay 0 hir s i ∧
          ∀ s' e', pos ≤ s' → e' ≤ hay.size → Matches ({} : LookMatcher) hay 0 hir s' e' → s ≤ s'
      | .error _ => False) ∧
    (∀ (hay : ByteArray) (pos : Nat), pos ≤ hay.size → hay.size < USize.size →
        ∀ (c : RegexCache), m.CacheOf c →
      match (Matcher.findCandidateLineWindow m hay pos c).2 with
      | .ok none => ∀ s e, ¬ WindowMatch hir hay pos s e
      | .ok (some (.confirmed i)) => ∃ s, WindowMatch hir hay pos s i ∧ ∀ s' e', WindowMatch hir hay pos s' e' → s ≤ s'
      | .ok (some (.candidate i)) => pos ≤ i ∧ i ≤ hay.size ∧
          ∀ b : UInt8, ((∃ lt, m.config.lineTerminator = some lt ∧ lt.asByte = b) ∨ m.nonMatchingBytes.contains b = true) →
          ∀ s e, WindowMatch hir hay pos s e → s < i → ∀ j, s ≤ j → j < i → hay[j]! ≠ b
      | .error _ => False) ∧
    (∀ (hay : ByteArray) (start : Nat) (cache : RegexCache) {σ : Type} (s : σ) (step : σ → Nat → σ × Option Nat),
      Matcher.scanCandidateLines m hay start cache s step =
        Matcher.scanLines (Matcher.findCandidateLineWindow m hay) hay.size step (hay.size + 1) start cache s) ∧
    (∀ (hay : ByteArray) (pos stop : Nat) (cache : RegexCache) {σ : Type} (s : σ) (step : σ → Matcher.Match → σ × Bool),
      Matcher.foldMatchesTo m hay pos stop cache s step =
        Matcher.foldLoop (Matcher.findAt m (Matcher.cutAt hay stop)) (Matcher.cutAt hay stop).size step
          ((Matcher.cutAt hay stop).size + 2) pos none cache s) :=
  ⟨RegexMatcher.shortestMatchAt_spec m hir hb htw, RegexMatcher.findCandidateLineWindow_spec m hir hb htw,
    fun hay start cache _ s step => RegexMatcher.scanCandidateLines_eq m hay start cache s step,
    fun hay pos stop cache _ s step => RegexMatcher.foldMatchesTo_eq m hay pos stop cache s step⟩

/-- info: 'Leangrep.GrepRegex.RegexMatcher.matcher_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RegexMatcher.matcher_spec

end Leangrep.GrepRegex
