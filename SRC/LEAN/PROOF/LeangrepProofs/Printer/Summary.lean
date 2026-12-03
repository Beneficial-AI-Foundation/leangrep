import CODE.Leangrep.Printer.Summary
import PROOF.LeangrepProofs.Searcher.Sink
import PROOF.LeangrepProofs.Searcher.Lines
import PROOF.LeangrepProofs.Memchr
import PROOF.LeangrepProofs.Printer.Util

/-!
# Proofs about `Leangrep/Printer/Summary.lean` (PLAN.md Phase 21, step 2, P21.6)

The summary sink keeps the laws of a sink that takes runs (`Sink.TakesRuns`,
`LeangrepProofs/Searcher/Sink.lean`), for a matcher that cannot fail, while `Sink.mayQuit` answers
`false`: `matched` then only goes on, and `matchedRun`, which adds a run's lines at once when the
sink only counts lines, is the `matched` calls, one a line.

Main theorem: `SummarySink.takesRuns`. `Sink.matchedRunLines_succ`, one round of the default
`matchedRun` when `matched` goes on, is also used by `LeangrepProofs/Core/Search.lean`.
-/
namespace Leangrep.Searcher

/-- One round of `Sink.matchedRunLines`, when `matched` only goes on. -/
theorem Sink.matchedRunLines_succ {S : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (matched : S → Searcher → SinkMatch → m (Except SinkError (Bool × S))) (se : Searcher)
    (mat : SinkMatch) (fuel pos lineEnd : Nat) (ln : Option Nat) (s s' : S)
    (hpos : pos < mat.bytesRangeInBuffer.end)
    (hle : (match Memchr.memchr mat.lineTerm.asByte mat.buffer pos mat.bytesRangeInBuffer.end with
      | some i => i + 1
      | none => mat.bytesRangeInBuffer.end) = lineEnd)
    (hm : matched s se { mat with
      absoluteByteOffset := mat.absoluteByteOffset + (pos - mat.bytesRangeInBuffer.start),
      lineNumber := ln, bytesRangeInBuffer := ⟨pos, lineEnd⟩ } = pure (.ok (true, s'))) :
    Sink.matchedRunLines matched se mat (fuel + 1) pos ln s =
      Sink.matchedRunLines matched se mat fuel lineEnd (ln.map (· + 1)) s' := by
  rw [Sink.matchedRunLines, ite_eq_right (by omega)]
  cases hmem : Memchr.memchr mat.lineTerm.asByte mat.buffer pos mat.bytesRangeInBuffer.end <;>
    (simp only [hmem] at hle; subst hle; simp only [hm, pure_bind])

/-- info: 'Leangrep.Searcher.Sink.matchedRunLines_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sink.matchedRunLines_succ

end Leangrep.Searcher

namespace Leangrep.Printer

open Leangrep.Searcher

/-- A result whose error type has no value is `.ok ()`. -/
private theorem except_eq_ok {E : Type} (hne : E → False) (x : Except E Unit) : x = .ok () := by
  cases x with
  | error e => exact (hne e).elim
  | ok u => rfl

/-- `findIterAtInContext` of a matcher that cannot fail reports no error. -/
private theorem findIterAtInContext_snd {M Caps MErr Cache : Type} [Matcher M Caps MErr Cache]
    [ToString MErr] (hne : MErr → False) (se : Searcher) (matcher : M) (cache : Cache)
    (bytes : ByteArray) (range : Matcher.Match) (f : Matcher.Match → StateM Nat Bool) (n : Nat) :
    (((findIterAtInContext (m := StateM Nat) se matcher cache bytes range f).run n).run).1.2 =
      .ok () := by
  unfold findIterAtInContext
  simp only [bind, StateT.bind, StateT.run, Id.run, pure, StateT.pure]
  split
  rename_i a k _
  rw [except_eq_ok hne a.snd]
  rfl

/-- `foldIterAtInContext` of a matcher that cannot fail reports no error (PLAN.md Phase 21, step 3):
`findIterAtInContext_snd` through `foldIterAtInContext_eq`. -/
private theorem foldIterAtInContext_snd {M Caps MErr Cache : Type} [Matcher M Caps MErr Cache]
    [ToString MErr] (hne : MErr → False) (se : Searcher) (matcher : M) (cache : Cache)
    (bytes : ByteArray) (range : Matcher.Match) (n : Nat) (step : Nat → Matcher.Match → Nat × Bool) :
    (foldIterAtInContext se matcher cache bytes range n step).1.2 = .ok () := by
  rw [foldIterAtInContext_eq]
  exact findIterAtInContext_snd hne se matcher cache bytes range _ n

/-- `foldMatchesInContext` of a matcher that cannot fail reports no error (PLAN.md Phase 21, step 3,
P21.12), whatever its `foldMatchesTo`. -/
private theorem foldMatchesInContext_snd {M Caps MErr Cache : Type} [Matcher M Caps MErr Cache]
    [ToString MErr] (hne : MErr → False) (se : Searcher) (matcher : M) (cache : Cache)
    (bytes : ByteArray) (range : Matcher.Match) (n : Nat) (step : Nat → Matcher.Match → Nat × Bool) :
    (foldMatchesInContext se matcher cache bytes range n step).1.2 = .ok () := by
  unfold foldMatchesInContext
  split
  rename_i x c r s' _
  rw [except_eq_ok hne r]
  rfl

section
variable {M Caps MErr Cache : Type} [Matcher M Caps MErr Cache] [ToString MErr]

/-- `matched` of a sink that only counts lines and does not quit: one more line. -/
private theorem SummarySink.matched_count (s : SummarySink M Cache) (se : Searcher) (mat : SinkMatch)
    (hc : (s.stats.isNone && !s.multiLine se && !s.summary.config.kind.quitEarly) = true) :
    s.matched se mat = .ok (true, { s with matchCount := s.matchCount + 1 }) := by
  obtain ⟨matcher, cache, summary, path, matchCount, bbo, startTime, stats⟩ := s
  cases stats with
  | some st => simp at hc
  | none =>
    simp only [Option.isNone_none, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hc
    unfold SummarySink.matched
    simp only [hc.1]
    show Except.ok (!summary.config.kind.quitEarly, _) = _
    rw [hc.2]
    rfl

/-- `matched` of a matcher that cannot fail, on a sink that may not quit: it goes on, and keeps
the printer and whether there are statistics. -/
private theorem SummarySink.matched_ok (hne : MErr → False) (s : SummarySink M Cache) (se : Searcher)
    (mat : SinkMatch) (hP : (s.stats.isNone && s.summary.config.kind.quitEarly) = false) :
    ∃ s', s.matched se mat = .ok (true, s') ∧ s'.stats.isNone = s.stats.isNone ∧
      s'.summary = s.summary := by
  obtain ⟨matcher, cache, summary, path, matchCount, bbo, startTime, stats⟩ := s
  cases stats with
  | none =>
    have hq : summary.config.kind.quitEarly = false := by simpa using hP
    cases hm : (SummarySink.multiLine
      (⟨matcher, cache, summary, path, matchCount, bbo, startTime, none⟩ : SummarySink M Cache) se) with
    | false => exact ⟨_, SummarySink.matched_count _ se mat (by simp [hm, hq]), rfl, rfl⟩
    | true =>
      unfold SummarySink.matched
      simp only [hm]
      rw [foldMatchesInContext_snd hne]
      refine Exists.intro ?w ⟨?h, ?_, ?_⟩
      case h =>
        refine Eq.trans (b := Except.ok (!summary.config.kind.quitEarly, _)) rfl ?_
        rw [hq]
        rfl
      · rfl
      · rfl
  | some st =>
    unfold SummarySink.matched
    simp only [Option.isNone_some, Bool.false_and]
    rw [foldMatchesInContext_snd hne]
    exact ⟨_, rfl, rfl, rfl⟩

/-- A list count over `range (m + 1)` peels its first index. -/
private theorem length_filter_range_succ (p : Nat → Bool) (m : Nat) :
    ((List.range (m + 1)).filter p).length =
      (if p 0 then 1 else 0) + ((List.range m).filter fun d => p (d + 1)).length := by
  rw [List.range_succ_eq_map, List.filter_cons]
  by_cases h : p 0 = true
  · simp [h, List.filter_map, Function.comp_def]; omega
  · simp [h, List.filter_map, Function.comp_def]

/-- `countRange` peels its first index. -/
private theorem countRange_succ (bytes : ByteArray) (t : UInt8) (pos stop : Nat)
    (hsz : bytes.size < USize.size) (h1 : pos < stop) (h2 : stop ≤ bytes.size) :
    Lines.countRange bytes t pos stop =
      (if bytes[pos]! == t then 1 else 0) + Lines.countRange bytes t (pos + 1) stop := by
  rw [countRange_eq bytes t pos stop hsz, countRange_eq bytes t (pos + 1) stop hsz]
  have e : min stop bytes.size - pos = (min stop bytes.size - (pos + 1)) + 1 := by omega
  rw [e, length_filter_range_succ]
  have e2 : (fun d => bytes[pos + (d + 1)]! == t) = fun d => bytes[pos + 1 + d]! == t := by
    funext d
    rw [show pos + (d + 1) = pos + 1 + d by omega]
  rw [e2]
  rfl

/-- `countRange` of a range without the byte is 0. -/
private theorem countRange_eq_zero (bytes : ByteArray) (t : UInt8) (pos stop : Nat)
    (hsz : bytes.size < USize.size) (h : ∀ j, pos ≤ j → j < stop → bytes[j]! ≠ t) :
    Lines.countRange bytes t pos stop = 0 := by
  rw [countRange_eq bytes t pos stop hsz, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro d hd
  rw [List.mem_range] at hd
  simpa using h (pos + d) (by omega) (by omega)

/-- `countRange` of a range whose first occurrence of the byte is at `i`: one more than after it. -/
private theorem countRange_first (bytes : ByteArray) (t : UInt8) (i stop : Nat)
    (hsz : bytes.size < USize.size) (h2 : i < stop) (h3 : stop ≤ bytes.size) (hi : bytes[i]! = t) :
    ∀ (n pos : Nat), i - pos = n → pos ≤ i → (∀ j, pos ≤ j → j < i → bytes[j]! ≠ t) →
      Lines.countRange bytes t pos stop = 1 + Lines.countRange bytes t (i + 1) stop := by
  intro n
  induction n with
  | zero =>
    intro pos hn h1 _
    have : pos = i := by omega
    subst this
    rw [countRange_succ bytes t pos stop hsz h2 h3]
    simp [hi]
  | succ n ih =>
    intro pos hn h1 hb
    rw [countRange_succ bytes t pos stop hsz (by omega) h3,
      ih (pos + 1) (by omega) (by omega) (fun j hj1 hj2 => hb j (by omega) hj2)]
    have := hb pos (Nat.le_refl _) (by omega)
    simp [this]

/-- `Sink.matchedRunLines` on a sink that only counts lines and does not quit: the lines of the
range are added, its terminators counted and a last line without one. -/
private theorem SummarySink.matchedRunLines_count {m : Type → Type} [inst : Monad m] [LawfulMonad m]
    [MonadClock m] (se : Searcher) (mat : SinkMatch)
    (hend : mat.bytesRangeInBuffer.end ≤ mat.buffer.size) (hsz : mat.buffer.size < USize.size) :
    ∀ (fuel pos : Nat) (ln : Option Nat) (s : SummarySink M Cache),
      pos ≤ mat.bytesRangeInBuffer.end → mat.bytesRangeInBuffer.end - pos + 1 ≤ fuel →
      (s.stats.isNone && !s.multiLine se && !s.summary.config.kind.quitEarly) = true →
      Sink.matchedRunLines (@Sink.matched (SummarySink M Cache) m inst _) se mat fuel pos ln s =
        pure (.ok (true, mat.bytesRangeInBuffer.end, { s with matchCount := s.matchCount +
          (Lines.countRange mat.buffer mat.lineTerm.asByte pos mat.bytesRangeInBuffer.end +
            (if mat.bytesRangeInBuffer.end > pos &&
                mat.buffer[mat.bytesRangeInBuffer.end - 1]! != mat.lineTerm.asByte then 1 else 0)) })) := by
  intro fuel
  induction fuel with
  | zero => intro pos ln s h1 h2; omega
  | succ fuel ih =>
    intro pos ln s h1 h2 hc
    by_cases hpe : pos < mat.bytesRangeInBuffer.end
    · have hm : ∀ line : SinkMatch, @Sink.matched (SummarySink M Cache) m inst _ s se line =
          pure (.ok (true, { s with matchCount := s.matchCount + 1 })) := by
        intro line
        show pure (s.matched se line) = _
        rw [SummarySink.matched_count s se line hc]
      cases hmem : Memchr.memchr mat.lineTerm.asByte mat.buffer pos mat.bytesRangeInBuffer.end with
      | none =>
        rw [Sink.matchedRunLines_succ Sink.matched se mat fuel pos mat.bytesRangeInBuffer.end ln s _ hpe
          (by rw [hmem]) (hm _), ih _ _ { s with matchCount := s.matchCount + 1 } (Nat.le_refl _) (by omega) hc]
        rw [Memchr.memchr_eq_none_iff _ _ _ _ hsz, Nat.min_eq_left hend] at hmem
        refine congrArg (fun n => (pure (.ok (true, mat.bytesRangeInBuffer.end,
          { s with matchCount := n })) : m (Except SinkError (Bool × Nat × SummarySink M Cache)))) ?_
        have hlast := hmem (mat.bytesRangeInBuffer.end - 1) (by omega) (by omega)
        have e1 := countRange_eq_zero mat.buffer mat.lineTerm.asByte mat.bytesRangeInBuffer.end
          mat.bytesRangeInBuffer.end hsz (fun j h1 h2 => by omega)
        have e2 := countRange_eq_zero mat.buffer mat.lineTerm.asByte pos mat.bytesRangeInBuffer.end
          hsz hmem
        simp [e1, e2, hpe, hlast]
      | some i =>
        rw [Sink.matchedRunLines_succ Sink.matched se mat fuel pos (i + 1) ln s _ hpe
          (by rw [hmem]) (hm _)]
        rw [Memchr.memchr_eq_some_iff _ _ _ _ _ hsz, Nat.min_eq_left hend] at hmem
        obtain ⟨hi1, hi2, hi3, hi4⟩ := hmem
        rw [ih _ _ { s with matchCount := s.matchCount + 1 } (by omega) (by omega) hc]
        refine congrArg (fun n => (pure (.ok (true, mat.bytesRangeInBuffer.end,
          { s with matchCount := n })) : m (Except SinkError (Bool × Nat × SummarySink M Cache)))) ?_
        have hi3' : mat.buffer[i]! = mat.lineTerm.asByte := by simpa using hi3
        have e1 := countRange_first mat.buffer mat.lineTerm.asByte i mat.bytesRangeInBuffer.end hsz
          hi2 hend hi3' (i - pos) pos rfl hi1 (fun j a b => by simpa using hi4 j a b)
        have e2 : (decide (mat.bytesRangeInBuffer.end > i + 1) &&
              mat.buffer[mat.bytesRangeInBuffer.end - 1]! != mat.lineTerm.asByte) =
            (decide (mat.bytesRangeInBuffer.end > pos) &&
              mat.buffer[mat.bytesRangeInBuffer.end - 1]! != mat.lineTerm.asByte) := by
          by_cases h : mat.bytesRangeInBuffer.end = i + 1
          · simp [h, hi3']
          · have a : mat.bytesRangeInBuffer.end > i + 1 := by omega
            simp [a, hpe]
        show s.matchCount + 1 + _ = _
        rw [e1, e2]
        omega
    · have hp : pos = mat.bytesRangeInBuffer.end := by omega
      subst hp
      rw [Sink.matchedRunLines, ite_eq_left (Nat.le_refl _),
        countRange_eq_zero _ _ _ _ hsz (fun j h1 h2 => by omega)]
      simp only [gt_iff_lt, Nat.lt_irrefl, decide_false, Bool.false_and]
      rfl

end

/-- The summary sink of a matcher that cannot fail takes runs while it may not quit (`Sink.mayQuit`
answers `false`): `matched` goes on and keeps the printer `sm`, and `matchedRun`, one addition for
a sink that only counts lines, is the `matched` calls, one a line. -/
theorem SummarySink.takesRuns {M Caps MErr Cache : Type} [Matcher M Caps MErr Cache] [ToString MErr]
    {m : Type → Type} [Monad m] [LawfulMonad m] [MonadClock m] (hne : MErr → False) (se : Searcher) (sm : Summary) :
    Sink.TakesRuns (SummarySink M Cache) m se
      (fun s => (s.stats.isNone && s.summary.config.kind.quitEarly) = false ∧ s.summary = sm) := by
  refine ⟨?_, ?_⟩
  · intro s mat hP
    obtain ⟨s', e1, e2, e3⟩ := SummarySink.matched_ok hne s se mat hP.1
    refine ⟨s', ?_, ?_⟩
    · show pure (s.matched se mat) = _
      rw [e1]
    · rw [e2, e3]
      exact hP
  · intro s mat _ hstart hend hsz
    by_cases hc : (s.stats.isNone && !s.multiLine se && !s.summary.config.kind.quitEarly) = true
    · rw [SummarySink.matchedRunLines_count se mat hend hsz _ _ _ s hstart
        (by show _ ≤ mat.bytesRangeInBuffer.end - mat.bytesRangeInBuffer.start + 1; omega) hc]
      show (if _ then _ else _) = _
      rw [ite_eq_left hc]
    · show (if _ then _ else _) = _
      rw [ite_eq_right hc]
      rfl

/-- info: 'Leangrep.Printer.SummarySink.takesRuns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SummarySink.takesRuns

end Leangrep.Printer
