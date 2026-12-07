import CODE.Leangrep.GrepRegex.Matcher
import PROOF.LeangrepProofs.GrepRegex.Matcher
import PROOF.LeangrepProofs.RegexAutomata.Meta.Regex
import PROOF.LeangrepProofs.Printer.Util
import PROOF.LeangrepProofs.GrepRegex.PrefilterCut

/-!
# Proofs about `foldMatchesTo` of `Leangrep/GrepRegex/Matcher.lean` (PLAN.md P21.12)

`RegexMatcher`'s override of `Matcher.foldMatchesTo` (`foldMatchesToImpl`: `preMatches` on the buffer for a
`Pre` strategy, unless `preLocal` is false) answers what the default body answers (`Matcher.foldLoop` of
`findAt` on the copy `Matcher.cutAt haystack stop`), the cache and the state included:
`RegexMatcher.foldMatchesTo_eq`, for every matcher, buffer, end, cache and `step`.

The default body's search of the copy is the prefilter's (`findAt_pre`); every prefilter reads only the span it is
given, so the copy and the buffer give the same answer (`find_cut`, from `GrepRegex/PrefilterCut.lean` since P21.20): `findByte_cut` (memchr, memchr2, memchr3),
`byteSetFind_cut`, `memmemFind_cut` (the one-byte search, the rare-byte prefilter `prefilterFind_cut` and the loops of
Two-Way, private in `Leangrep/Memchr.lean`, reached through the `memTW.*` aliases), `rabinKarpFindAt_cut`,
`findAtSkip_cut` (the Lean body of Teddy) and `ahoCorasickFind_cut` (for every automaton). Two malformed choices
would read past the end: a memmem finder whose Two-Way critical position is not inside its needle, and a Rabin-Karp
skip table whose offset is not below the hash length (or a haystack of `USize.size` bytes or more); `preLocal` is
false for them, `find_cut` assumes it true, and the override keeps the copy for them. `Skip.new` builds no such table
(`Skip.new_wf`); that `Finder.new` builds no such finder is checked by suite `printer-util`, not proved. `preMatches_eq` is an induction on the fuel. `RegexMatcher.foldMatchesInContext_eq` puts it together with
`Printer.foldMatchesInContext_eq`: the sinks' iteration on a `RegexMatcher` is P21.11's fold.

For the `Core` strategy with a lazy DFA the override is `coreMatches` (PLAN.md P21.18): the default body's search on a
cache split in two (the lazy DFA's cache apart) is `coreFind`'s (`findAt_core`: `searchWith` is `isImpossible`, then
`Core.search`, from `Core.search_run_some`, and the PikeVM leaves `hybrid` alone, the private `searchNofail_hybrid`),
and `coreMatches_eq` is the same induction on the fuel as `preMatches_eq`.
-/

namespace Leangrep.GrepRegex
open Leangrep.RegexAutomata

/-- A prefilter's search of the copy `a[..e]` is its search of `a`, for a span ending at `e`, when it is
`RegexMatcher.preLocal` on `a`. -/
theorem find_cut (c : Util.Prefilter.Choice) (a : ByteArray) (hc : RegexMatcher.preLocal c a = true) (start e : Nat)
    (he : e ≤ a.size) : c.find (Matcher.cutAt a e) ⟨start, e⟩ = c.find a ⟨start, e⟩ := by
  unfold Matcher.cutAt
  by_cases hlt : e < a.size
  · simp only [hlt, ite_true]
    exact Choice.find_extract c a hc start e hlt
  · simp only [hlt, ite_false]

/-- info: 'Leangrep.GrepRegex.find_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms find_cut

/-! ## The default body's search on the copy -/

theorem size_cutAt (a : ByteArray) (e : Nat) : (Matcher.cutAt a e).size = min e a.size := by
  unfold Matcher.cutAt
  split
  · rw [ByteArray.size_extract]; omega
  · omega

theorem cutAt_min (a : ByteArray) (e : Nat) : Matcher.cutAt a e = Matcher.cutAt a (min e a.size) := by
  unfold Matcher.cutAt
  by_cases h : e < a.size
  · simp [h, Nat.min_eq_left (Nat.le_of_lt h)]
  · simp [h, Nat.min_eq_right (Nat.le_of_not_lt h)]

/-- `isImpossible` of the search of `hay` from `pos` is `impossibleTo` up to `hay`'s end. -/
theorem impossibleTo_eq (info : Meta.RegexInfo) (hay : ByteArray) (pos : Nat) (hpos : pos ≤ hay.size) :
    info.isImpossible (RegexMatcher.input hay pos) = RegexMatcher.impossibleTo info pos hay.size := by
  unfold RegexMatcher.input
  rw [setRange_eq hay pos hpos]
  unfold Meta.RegexInfo.isImpossible RegexMatcher.impossibleTo
  simp only [Id.run, pure, Input.start, Input.end, Input.getSpan, Span.len, Meta.RegexInfo.isAnchoredStart,
    Input.getAnchored, Anchored.isAnchored, Nat.lt_irrefl, gt_iff_lt, decide_false, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, Bool.false_or, Nat.min_self]
  by_cases h0 : (0 < pos && info.isAlwaysAnchoredStart) = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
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

/-- The matcher's input has no end before its haystack's (P21.19): the search entries' `toEnd` is the input. -/
theorem input_toEnd (hay : ByteArray) (pos : Nat) (hpos : pos ≤ hay.size) :
    (RegexMatcher.input hay pos).toEnd = RegexMatcher.input hay pos := by
  unfold RegexMatcher.input; rw [setRange_eq hay pos hpos]; exact Input.toEnd_self _ (Nat.le_refl _)

/-- `findAt` on the cache's main half. -/
theorem findAt_eq (m : RegexMatcher) (hay : ByteArray) (pos : Nat) (regex : Meta.Cache) (fastLine : Option Meta.Cache) :
    Matcher.findAt m hay pos ⟨regex, fastLine⟩ =
      (⟨((m.regex.searchWith (RegexMatcher.input hay pos)).run regex).2, fastLine⟩,
        .ok (((m.regex.searchWith (RegexMatcher.input hay pos)).run regex).1.map fun x =>
          Matcher.Match.new x.start x.end)) := rfl

/-- The default body's search of `hay` from `pos`, for the `Pre` strategy: the prefilter's, the cache untouched. -/
theorem findAt_pre (m : RegexMatcher) (p : Meta.Pre) (hst : m.regex.strat = .pre p) (hay : ByteArray) (pos : Nat)
    (hpos : pos ≤ hay.size) (cache : RegexCache) :
    Matcher.findAt m hay pos cache =
      (cache, .ok (if RegexMatcher.impossibleTo m.regex.info pos hay.size then none else
        (p.pre.find hay ⟨pos, hay.size⟩).map fun sp =>
          let x := Match.new PatternID.ZERO sp
          Matcher.Match.new x.start x.end)) := by
  obtain ⟨regex, fastLine⟩ := cache
  rw [findAt_eq, Meta.Regex.searchWith_run, input_toEnd hay pos hpos, impossibleTo_eq _ _ _ hpos]
  by_cases hi : RegexMatcher.impossibleTo m.regex.info pos hay.size = true
  · simp only [hi, ↓reduceIte]
    rfl
  · simp only [hi, Bool.false_eq_true, ↓reduceIte, hst]
    unfold RegexMatcher.input
    rw [setRange_eq hay pos hpos]
    simp only [Meta.Strategy.search, Meta.Pre.search, Input.isDone, Input.getAnchored, Anchored.isAnchored,
      Input.getSpan]
    have hd : ¬ pos > hay.size := by omega
    simp only [gt_iff_lt, hd, decide_false, Bool.false_eq_true, ↓reduceIte]
    cases p.pre.find hay ⟨pos, hay.size⟩ <;> rfl

/-! ## The override is the default body -/

/-- `preMatches` on `hay2` is the default body's loop on the copy, the cache untouched, when the prefilter's
search of `hay2` is its search of the copy for every span ending at `stop`. -/
theorem preMatches_eq (m : RegexMatcher) (p : Meta.Pre) (hst : m.regex.strat = .pre p)
    (haystack hay2 : ByteArray) (stop : Nat) (hs : stop ≤ haystack.size)
    (hfind : ∀ start, p.pre.find (Matcher.cutAt haystack stop) ⟨start, stop⟩ = p.pre.find hay2 ⟨start, stop⟩)
    {σ : Type} (step : σ → Matcher.Match → σ × Bool) :
    ∀ (fuel lastEnd : Nat) (lastMatch : Option Nat) (cache : RegexCache) (s : σ),
      Matcher.foldLoop (Matcher.findAt m (Matcher.cutAt haystack stop)) stop step fuel lastEnd lastMatch cache s =
        ((cache, .ok ()), RegexMatcher.preMatches p.pre m.regex.info hay2 stop step fuel lastEnd lastMatch s) := by
  have hsz : (Matcher.cutAt haystack stop).size = stop := by rw [size_cutAt]; omega
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ n ih =>
    intro lastEnd lastMatch cache s
    unfold Matcher.foldLoop RegexMatcher.preMatches
    by_cases hgt : lastEnd > stop
    · simp only [hgt, ↓reduceIte, decide_true, Bool.true_or]
    · simp only [hgt, ↓reduceIte, decide_false, Bool.false_or]
      rw [findAt_pre m p hst _ lastEnd (by omega) cache, hsz]
      by_cases hi : RegexMatcher.impossibleTo m.regex.info lastEnd stop = true
      · simp only [hi, ↓reduceIte]
      · simp only [hi, Bool.false_eq_true, ↓reduceIte]
        rw [hfind lastEnd]
        cases p.pre.find hay2 ⟨lastEnd, stop⟩ with
        | none => rfl
        | some sp =>
          dsimp only [Option.map_some]
          by_cases he : ((Matcher.Match.new (Match.new PatternID.ZERO sp).start (Match.new PatternID.ZERO sp).end).start ==
              (Matcher.Match.new (Match.new PatternID.ZERO sp).start (Match.new PatternID.ZERO sp).end).end) = true
          · simp only [he, ↓reduceIte]
            split
            · exact ih _ _ _ _
            · rcases step s _ with ⟨s', _ | _⟩
              · rfl
              · exact ih _ _ _ _
          · simp only [he, Bool.false_eq_true, ↓reduceIte]
            rcases step s _ with ⟨s', _ | _⟩
            · rfl
            · exact ih _ _ _ _

/-! ## The `Core` strategy with a lazy DFA -/

/-- The PikeVM's search leaves the cache's `hybrid` as it is: run on a cache with another `hybrid`, it answers
the same and leaves the same cache with that `hybrid`. -/
private theorem searchNofail_hybrid (core : Meta.Core) (input : Input) (c : Meta.Cache)
    (x : Option Hybrid.Regex.Cache) :
    (core.searchNofail input).run { c with hybrid := x } =
      (((core.searchNofail input).run c).1, { ((core.searchNofail input).run c).2 with hybrid := x }) := by
  simp only [Meta.Core.searchNofail, StateT.run, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, modify, bind,
    StateT.bind, pure]
  generalize core.pikevm.searchSlots input c.capmatches.slots c.pikevm = p
  obtain ⟨⟨pid, sl⟩, pc⟩ := p
  rfl

/-! The override searches the buffer with its end at `stop` (PLAN.md P21.21), the default body the copy cut there:
the input of the one is the cut of the other's (`input_cutAt`), and each step of `Meta.Regex.searchWith` answers
alike on an input and its cut: `isImpossible_cut`, `trySearch_cut` (the lazy DFA's, `DFA.trySearchFwd_cut` and
`DFA.trySearchRev_cut`) and `searchNofail_cut` (the PikeVM searches `Input.toEnd`, the cut). -/

/-- `isImpossible` reads the end of input as `min input.haystackEnd input.haystack.size`, the cut's size. -/
theorem isImpossible_cut (info : Meta.RegexInfo) (i : Input) : info.isImpossible i.cut = info.isImpossible i := by
  have hc : min i.cut.haystackEnd i.cut.haystack.size = min i.haystackEnd i.haystack.size := by
    show min i.cut.haystack.size i.cut.haystack.size = _
    rw [Nat.min_self, Input.cut_size]
  unfold Meta.RegexInfo.isImpossible
  rw [hc]; rfl

/-- The lazy DFA's search (forward, then reverse from the match's end) of an input is its search of the input's cut. -/
theorem trySearch_cut (h : Hybrid.Regex) (i : Input) (hE : i.haystackEnd ≤ i.haystack.size)
    (hs : i.haystackStart ≤ i.start) : h.trySearch i.cut = h.trySearch i := by
  unfold Hybrid.Regex.trySearch
  rw [Hybrid.DFA.trySearchFwd_cut h.forward i hE hs]
  have hr : ∀ o : Nat, h.reverse.trySearchRev { i.cut with span := ⟨i.cut.start, o⟩, anchored := .yes, earliest := false } =
      h.reverse.trySearchRev { i with span := ⟨i.start, o⟩, anchored := .yes, earliest := false } :=
    fun o => Hybrid.DFA.trySearchRev_cut h.reverse { i with span := ⟨i.start, o⟩, anchored := .yes, earliest := false } hE
  simp only [hr]
  rfl

theorem searchNofail_cut (core : Meta.Core) (i : Input) (hE : i.haystackEnd ≤ i.haystack.size) :
    core.searchNofail i.cut = core.searchNofail i := by
  have hp : ∀ slots, core.pikevm.searchSlots i.cut slots = core.pikevm.searchSlots i slots := by
    intro slots
    unfold Nfa.Thompson.PikeVM.searchSlots
    rw [Input.toEnd_cut, Input.toEnd_eq_cut i hE]
  unfold Meta.Core.searchNofail
  simp only [hp]

/-- The default body's input, on the copy cut at `stop`, is the cut of the override's, on the buffer with its end at
`stop`. -/
theorem input_cutAt (hay : ByteArray) (stop pos : Nat) (hstop : stop ≤ hay.size) (hpos : pos ≤ stop) :
    RegexMatcher.input (Matcher.cutAt hay stop) pos =
      ({ haystack := hay, span := ⟨pos, stop⟩, anchored := .no, earliest := false, haystackEnd := stop } : Input).cut := by
  have hsz : (Matcher.cutAt hay stop).size = stop := by rw [size_cutAt]; omega
  unfold RegexMatcher.input
  rw [setRange_eq _ pos (by omega), hsz]
  unfold Input.cut Input.logical
  have hc : Matcher.cutAt hay stop = hay.extract 0 stop := by
    unfold Matcher.cutAt
    split
    · rfl
    · have : stop = hay.size := by omega
      subst this; exact ByteArray.extract_zero_size.symm
  rw [hc]
  have hs : (hay.extract 0 stop).size = stop := by rw [ByteArray.size_extract]; omega
  simp only [hs]

/-- The default body's search of the copy cut at `stop` from `pos`, for the `Core` strategy with a lazy DFA, on a cache
whose main half has the lazy DFA's cache `hc`: `coreFind`'s on the buffer up to `stop`, on the cache split in two. -/
theorem findAt_core (m : RegexMatcher) (c : Meta.Core) (hst : m.regex.strat = .core c) (h : Hybrid.Regex)
    (hh : c.hybrid = some h) (hay : ByteArray) (stop pos : Nat) (hstop : stop ≤ hay.size) (hpos : pos ≤ stop)
    (rest : Meta.Cache) (hc : Hybrid.Regex.Cache) (fastLine : Option Meta.Cache) :
    Matcher.findAt m (Matcher.cutAt hay stop) pos ⟨{ rest with hybrid := some hc }, fastLine⟩ =
      match RegexMatcher.coreFind c h m.regex.info hay stop pos rest hc with
      | (r, rest, hc) =>
        (⟨{ rest with hybrid := some hc }, fastLine⟩, .ok (r.map fun x => Matcher.Match.new x.start x.end)) := by
  have hsz : (Matcher.cutAt hay stop).size = stop := by rw [size_cutAt]; omega
  rw [findAt_eq, Meta.Regex.searchWith_run, input_toEnd _ pos (by omega), input_cutAt hay stop pos hstop hpos]
  unfold RegexMatcher.coreFind
  rw [isImpossible_cut]
  by_cases hi : m.regex.info.isImpossible
      { haystack := hay, span := ⟨pos, stop⟩, anchored := .no, earliest := false, haystackEnd := stop } = true
  · simp only [hi, ↓reduceIte]
  · simp only [hi, Bool.false_eq_true, ↓reduceIte, hst, Meta.Strategy.search]
    rw [Meta.Core.search_run_some c h hh _ _ hc rfl, trySearch_cut h _ hstop (Nat.zero_le _)]
    generalize Hybrid.Regex.M.runOn (h.trySearch _) hc = p
    obtain ⟨r, hc'⟩ := p
    cases r with
    | ok r => rfl
    | error e =>
      dsimp only
      rw [searchNofail_hybrid, searchNofail_cut c _ hstop]
      rfl

/-- info: 'Leangrep.GrepRegex.findAt_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms findAt_core

/-- `coreMatches` on the buffer up to `stop` is the default body's loop on the copy cut there, on the cache split in
two, for the `Core` strategy with a lazy DFA. -/
theorem coreMatches_eq (m : RegexMatcher) (c : Meta.Core) (hst : m.regex.strat = .core c) (h : Hybrid.Regex)
    (hh : c.hybrid = some h) (hay : ByteArray) (stop : Nat) (hstop : stop ≤ hay.size) (fastLine : Option Meta.Cache)
    {σ : Type} (step : σ → Matcher.Match → σ × Bool) :
    ∀ (fuel lastEnd : Nat) (lastMatch : Option Nat) (rest : Meta.Cache) (hc : Hybrid.Regex.Cache) (s : σ),
      Matcher.foldLoop (Matcher.findAt m (Matcher.cutAt hay stop)) stop step fuel lastEnd lastMatch
          ⟨{ rest with hybrid := some hc }, fastLine⟩ s =
        match RegexMatcher.coreMatches c h m.regex.info hay stop step fuel lastEnd lastMatch rest hc s with
        | (rest, hc, s) => ((⟨{ rest with hybrid := some hc }, fastLine⟩, .ok ()), s) := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ n ih =>
    intro lastEnd lastMatch rest hc s
    unfold Matcher.foldLoop RegexMatcher.coreMatches
    by_cases hgt : lastEnd > stop
    · simp only [hgt, ↓reduceIte]
    · simp only [hgt, ↓reduceIte]
      rw [findAt_core m c hst h hh hay stop lastEnd hstop (by omega) rest hc fastLine]
      generalize RegexMatcher.coreFind c h m.regex.info hay stop lastEnd rest hc = p
      obtain ⟨r, rest', hc'⟩ := p
      cases r with
      | none => rfl
      | some x =>
        dsimp only [Option.map_some]
        by_cases he : ((Matcher.Match.new x.start x.end).start == (Matcher.Match.new x.start x.end).end) = true
        · simp only [he, ↓reduceIte]
          split
          · exact ih _ _ _ _ _
          · rcases step s _ with ⟨s', _ | _⟩
            · rfl
            · exact ih _ _ _ _ _
        · simp only [he, Bool.false_eq_true, ↓reduceIte]
          rcases step s _ with ⟨s', _ | _⟩
          · rfl
          · exact ih _ _ _ _ _

/-- info: 'Leangrep.GrepRegex.coreMatches_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms coreMatches_eq

/-- `RegexMatcher`'s `foldMatchesTo` answers what the default body answers, the cache and the state included. -/
theorem RegexMatcher.foldMatchesTo_eq (m : RegexMatcher) (haystack : ByteArray) (pos stop : Nat) (cache : RegexCache)
    {σ : Type} (s : σ) (step : σ → Matcher.Match → σ × Bool) :
    Matcher.foldMatchesTo m haystack pos stop cache s step =
      Matcher.foldLoop (Matcher.findAt m (Matcher.cutAt haystack stop)) (Matcher.cutAt haystack stop).size step
        ((Matcher.cutAt haystack stop).size + 2) pos none cache s := by
  show RegexMatcher.foldMatchesToImpl m haystack pos stop cache s step = _
  unfold RegexMatcher.foldMatchesToImpl
  cases hst : m.regex.strat with
  | core c =>
    dsimp only
    split
    · rename_i h capmatches pikevm hc nofail fastLine hh
      have hle := Nat.min_le_right stop haystack.size
      rw [cutAt_min haystack stop, size_cutAt, Nat.min_eq_left hle]
      exact (coreMatches_eq m c hst h hh haystack _ hle fastLine step _ pos none { capmatches, pikevm, nofail } hc
        s).symm
    · rfl
  | pre p =>
    dsimp only
    have hle := Nat.min_le_right stop haystack.size
    rw [cutAt_min haystack stop, size_cutAt, Nat.min_eq_left hle]
    refine (preMatches_eq m p hst haystack _ (min stop haystack.size) hle ?_ step _ pos none cache s).symm
    intro start
    by_cases hl : RegexMatcher.preLocal p.pre haystack = true
    · simp only [hl, ↓reduceIte]
      exact find_cut p.pre haystack hl start _ hle
    · simp only [hl, Bool.false_eq_true, ↓reduceIte]

/-- info: 'Leangrep.GrepRegex.RegexMatcher.foldMatchesTo_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RegexMatcher.foldMatchesTo_eq

/-- The sinks' iteration on a `RegexMatcher` (`foldMatchesInContext`, through the override) is P21.11's fold
(`foldIterAtInContext`, on the copy): `Printer.foldMatchesInContext_eq` with `RegexMatcher.foldMatchesTo_eq`. -/
theorem RegexMatcher.foldMatchesInContext_eq (searcher : Searcher) (m : RegexMatcher) (cache : RegexCache)
    (bytes : ByteArray) (range : Matcher.Match) {σ : Type} (s : σ) (step : σ → Matcher.Match → σ × Bool) :
    Printer.foldMatchesInContext searcher m cache bytes range s step =
      Printer.foldIterAtInContext searcher m cache bytes range s step :=
  Printer.foldMatchesInContext_eq searcher m cache bytes range s step
    (fun pos stop cache s step => RegexMatcher.foldMatchesTo_eq m bytes pos stop cache s step)

/-- info: 'Leangrep.GrepRegex.RegexMatcher.foldMatchesInContext_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RegexMatcher.foldMatchesInContext_eq

end Leangrep.GrepRegex
