import CODE.Leangrep.GrepRegex.Matcher
import PROOF.LeangrepProofs.GrepRegex.Matcher
import PROOF.LeangrepProofs.RegexAutomata.Meta.Regex
import PROOF.LeangrepProofs.Printer.Util

/-!
# Proofs about `foldMatchesTo` of `Leangrep/GrepRegex/Matcher.lean` (PLAN.md P21.12)

`RegexMatcher`'s override of `Matcher.foldMatchesTo` (`foldMatchesToImpl`: `preMatches` on the buffer for a
`Pre` strategy whose prefilter is `preLocal`) answers what the default body answers (`Matcher.foldLoop` of
`findAt` on the copy `Matcher.cutAt haystack stop`), the cache and the state included:
`RegexMatcher.foldMatchesTo_eq`, for every matcher, buffer, end, cache and `step`.

The default body's search of the copy is the prefilter's (`find_pre_cut`); the prefilters `preLocal` names read
only the span they are given, so the copy and the buffer give the same answer (`find_cut`, from `findByte_cut`
and `byteSetFind_cut`); `preMatches_eq` is an induction on the fuel. `RegexMatcher.foldMatchesInContext_eq` puts it
together with `Printer.foldMatchesInContext_eq`: the sinks' iteration on a `RegexMatcher` is P21.11's fold.
-/

namespace Leangrep.GrepRegex
open Leangrep.RegexAutomata

/-! ## The prefilters that read only their span -/

private theorem getElem!_extract (a : ByteArray) (e i : Nat) (hi : i < e) (he : e ≤ a.size) :
    (a.extract 0 e)[i]! = a[i]! := by
  have h1 : i < (a.extract 0 e).size := by rw [ByteArray.size_extract]; omega
  rw [getElem!_pos (a.extract 0 e) i h1, getElem!_pos a i (by omega), ByteArray.getElem_extract h1]
  simp

private theorem uget_cut (a : ByteArray) (e : Nat) (i : USize) (h1 : i.toNat < (a.extract 0 e).size)
    (h2 : i.toNat < a.size) : (a.extract 0 e).uget i h1 = a.uget i h2 := by
  show (a.extract 0 e)[i.toNat] = a[i.toNat]
  rw [ByteArray.getElem_extract]
  simp

private theorem findByteFrom_cut (p : UInt8 → Bool) (a : ByteArray) (e : Nat)
    (stop : USize) (h1 : stop.toNat ≤ (a.extract 0 e).size) (h2 : stop.toNat ≤ a.size) :
    ∀ i : USize, Memchr.findByteFrom p (a.extract 0 e) i stop h1 = Memchr.findByteFrom p a i stop h2 := by
  intro i
  induction i using Memchr.findByteFrom.induct p (a.extract 0 e) stop h1 with
  | case1 i hi hp =>
    conv => lhs; rw [Memchr.findByteFrom]
    conv => rhs; rw [Memchr.findByteFrom]
    have hi' := (USize.lt_iff_toNat_lt).mp hi
    rw [uget_cut a e i _ (by omega)] at hp
    simp only [hi, dite_true, uget_cut a e i _ (by omega : i.toNat < a.size), hp, ite_true]
  | case2 i hi hp ih =>
    conv => lhs; rw [Memchr.findByteFrom]
    conv => rhs; rw [Memchr.findByteFrom]
    have hi' := (USize.lt_iff_toNat_lt).mp hi
    rw [uget_cut a e i _ (by omega)] at hp
    simp only [hi, dite_true, uget_cut a e i _ (by omega : i.toNat < a.size), hp, Bool.false_eq_true, ite_false]
    exact ih
  | case3 i hi =>
    conv => lhs; rw [Memchr.findByteFrom]
    conv => rhs; rw [Memchr.findByteFrom]
    simp [hi]

/-- `findByte` of `a[..e]` over `[start, e)` is `findByte` of `a` over the same range. -/
theorem findByte_cut (p : UInt8 → Bool) (a : ByteArray) (start e : Nat) (he : e ≤ a.size) :
    Memchr.findByte p (a.extract 0 e) start e = Memchr.findByte p a start e := by
  have hs : (a.extract 0 e).size = e := by rw [ByteArray.size_extract]; omega
  have hle : e.toUSize.toNat ≤ e := by simp only [Nat.toUSize_eq, USize.toNat_ofNat']; exact Nat.mod_le _ _
  unfold Memchr.findByte Memchr.clamp
  simp only [hs, Nat.min_self, Nat.min_eq_left he]
  rw [dite_eq_left (hs ▸ hle), dite_eq_left (Nat.le_trans hle he)]
  rw [findByteFrom_cut p a e]

/-- `byteSetFind` of `a[..e]` over `[start, stop)`, `stop ≤ e`, is `byteSetFind` of `a`. -/
theorem byteSetFind_cut (set a : ByteArray) (e : Nat) (he : e ≤ a.size) :
    ∀ (n start stop : Nat), stop - start = n → stop ≤ e →
      Util.Prefilter.Choice.byteSetFind set (a.extract 0 e) start stop =
        Util.Prefilter.Choice.byteSetFind set a start stop := by
  intro n
  induction n with
  | zero =>
    intro start stop hn hs
    conv => lhs; rw [Util.Prefilter.Choice.byteSetFind]
    conv => rhs; rw [Util.Prefilter.Choice.byteSetFind]
    simp [show ¬ start < stop by omega]
  | succ n ih =>
    intro start stop hn hs
    conv => lhs; rw [Util.Prefilter.Choice.byteSetFind]
    conv => rhs; rw [Util.Prefilter.Choice.byteSetFind]
    have hlt : start < stop := by omega
    simp only [hlt, ite_true, getElem!_extract a e start (by omega) he]
    rw [ih (start + 1) stop (by omega) hs]

/-- A `preLocal` prefilter's search of the copy `a[..e]` is its search of `a`, for a span ending at `e`. -/
theorem find_cut (c : Util.Prefilter.Choice) (hc : RegexMatcher.preLocal c = true) (a : ByteArray) (start e : Nat)
    (he : e ≤ a.size) : c.find (Matcher.cutAt a e) ⟨start, e⟩ = c.find a ⟨start, e⟩ := by
  unfold Matcher.cutAt
  by_cases hlt : e < a.size
  · simp only [hlt, ite_true]
    have hs : (a.extract 0 e).size = e := by rw [ByteArray.size_extract]; omega
    cases c with
    | memchr b => simp only [Util.Prefilter.Choice.find, Memchr.memchr, findByte_cut _ a start e he]
    | memchr2 b1 b2 => simp only [Util.Prefilter.Choice.find, Memchr.memchr2, findByte_cut _ a start e he]
    | memchr3 b1 b2 b3 => simp only [Util.Prefilter.Choice.find, Memchr.memchr3, findByte_cut _ a start e he]
    | byteSet set =>
      simp only [Util.Prefilter.Choice.find, hs, Nat.min_self, Nat.min_eq_left he]
      rw [byteSetFind_cut set a e he (e - start) start e rfl (Nat.le_refl _)]
    | _ => simp [RegexMatcher.preLocal] at hc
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
    Bool.false_eq_true, ↓reduceIte, Bool.false_or]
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
  rw [findAt_eq, Meta.Regex.searchWith_run, impossibleTo_eq _ _ _ hpos]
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

/-- `RegexMatcher`'s `foldMatchesTo` answers what the default body answers, the cache and the state included. -/
theorem RegexMatcher.foldMatchesTo_eq (m : RegexMatcher) (haystack : ByteArray) (pos stop : Nat) (cache : RegexCache)
    {σ : Type} (s : σ) (step : σ → Matcher.Match → σ × Bool) :
    Matcher.foldMatchesTo m haystack pos stop cache s step =
      Matcher.foldLoop (Matcher.findAt m (Matcher.cutAt haystack stop)) (Matcher.cutAt haystack stop).size step
        ((Matcher.cutAt haystack stop).size + 2) pos none cache s := by
  show RegexMatcher.foldMatchesToImpl m haystack pos stop cache s step = _
  unfold RegexMatcher.foldMatchesToImpl
  cases hst : m.regex.strat with
  | core c => rfl
  | pre p =>
    dsimp only
    have hle := Nat.min_le_right stop haystack.size
    rw [cutAt_min haystack stop, size_cutAt, Nat.min_eq_left hle]
    refine (preMatches_eq m p hst haystack _ (min stop haystack.size) hle ?_ step _ pos none cache s).symm
    intro start
    by_cases hl : RegexMatcher.preLocal p.pre = true
    · simp only [hl, ↓reduceIte]
      exact find_cut p.pre hl haystack start _ hle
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
