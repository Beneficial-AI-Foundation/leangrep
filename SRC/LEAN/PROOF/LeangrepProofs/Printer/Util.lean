import CODE.Leangrep.Printer.Util
import PROOF.LeangrepProofs.Basic

/-!
# Proofs about `Leangrep/Printer/Util.lean` (PLAN.md P18.2d)

`trimLineTerminator` asks whether `buf[line]` ends with the searcher's line terminator. It used
to ask `LineTerminator.isSuffix` of a copy of those bytes; it now asks `isSuffixRange`, which reads
the one byte in place. `isSuffixRange_eq` says the two tests are the same, and
`trimLineTerminator_eq` that the function is the one it was, written out with the old test.

Main theorems: `isSuffixRange_eq`, `trimLineTerminator_eq`.
-/
namespace Leangrep.Printer

open Leangrep.Matcher (Match LineTerminator)

/-- Reading the last byte of `buf[start..stop]` in place is `isSuffix` of the copy: `extract`
clamps the end to the buffer, and its last byte is the buffer's byte before that end. -/
theorem isSuffixRange_eq (lineTerm : LineTerminator) (buf : ByteArray) (start stop : Nat) :
    isSuffixRange lineTerm buf start stop = lineTerm.isSuffix (buf.extract start stop) := by
  unfold isSuffixRange LineTerminator.isSuffix
  have hsz : (buf.extract start stop).size = min stop buf.size - start := ByteArray.size_extract
  by_cases h : start < min stop buf.size
  · have hpos : (buf.extract start stop).size > 0 := by omega
    have hidx : (buf.extract start stop).size - 1 < (buf.extract start stop).size := by omega
    have hb : min stop buf.size - 1 < buf.size := by omega
    have hlast : (buf.extract start stop)[(buf.extract start stop).size - 1]! =
        buf[min stop buf.size - 1]! := by
      rw [getElem!_pos (buf.extract start stop) _ hidx, getElem!_pos buf _ hb,
        ByteArray.getElem_extract hidx]
      congr 1
      omega
    simp only [h, hpos, hlast]
  · have h0 : ¬ (buf.extract start stop).size > 0 := by omega
    simp only [h, h0, decide_false, Bool.false_and]

/-- info: 'Leangrep.Printer.isSuffixRange_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isSuffixRange_eq

/-- `trimLineTerminator` is the function it was before P18.2d: its body with the test written as
`isSuffix` of the copied bytes. -/
theorem trimLineTerminator_eq (searcher : Searcher) (buf : ByteArray) (line : Match) :
    trimLineTerminator searcher buf line =
      (if searcher.lineTerminator.isSuffix (buf.extract line.start line.end) then
        let e := line.end - 1
        let e := if searcher.lineTerminator.isCrlf && e > 0 && buf[e - 1]? == some '\r'.toUInt8
          then e - 1 else e
        (buf.extract e line.end, line.withEnd e)
      else (.empty, line)) := by
  unfold trimLineTerminator
  simp only [isSuffixRange_eq]

/-- info: 'Leangrep.Printer.trimLineTerminator_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms trimLineTerminator_eq

/-! ### `foldIterAtInContext` (PLAN.md Phase 21, step 3) -/

section
variable {M Caps Err Cache σ : Type} [Matcher M Caps Err Cache]

/-- `foldIterGo` is `Matcher.findIterAt` run in `StateM σ`, its callback the `modifyGet` of `step`: the
same searches in the same order, the same cache, state and result on every exit. -/
theorem foldIterGo_eq (matcher : M) (hay : ByteArray) (pos : Nat) (cache : Cache)
    (step : σ → Match → σ × Bool) (s : σ) :
    (Matcher.findIterAt (m := StateM σ) matcher hay pos cache
        (fun mat => modifyGet fun s => ((step s mat).2, (step s mat).1))).run s =
      foldIterGo matcher hay step (hay.size + 2) pos none cache s := by
  unfold Matcher.findIterAt Matcher.tryFindIterAt
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one]
  generalize hay.size + 2 = n
  generalize (none : Option Nat) = lm
  generalize hk : (0 : Nat) = k
  clear hk
  induction n generalizing k pos lm cache s with
  | zero => simp [List.range', foldIterGo, StateT.run, bind, StateT.bind, pure, StateT.pure]; rfl
  | succ n ih =>
    simp only [List.range'_succ, List.forIn_cons]
    unfold foldIterGo
    by_cases hle : pos > hay.size
    · simp [hle, StateT.run, bind, StateT.bind, pure, StateT.pure]; rfl
    · simp only [hle, ite_false]
      rcases hf : Matcher.findAt matcher hay pos cache with ⟨c', r⟩
      rcases r with e | _ | m
      · simp [StateT.run, bind, StateT.bind, pure, StateT.pure]; rfl
      · simp [StateT.run, bind, StateT.bind, pure, StateT.pure]; rfl
      · simp only [hf] at *
        simp only [StateT.run, bind, StateT.bind, pure, StateT.pure, Functor.map, StateT.map, modifyGet,
          MonadStateOf.modifyGet, beq_iff_eq] at ih ⊢
        by_cases he : m.start = m.end
        · by_cases hl : lm = some m.end
          · simp only [he, hl, ite_true]
            exact ih _ _ _ _ _
          · simp only [he, hl, ite_true, ite_false]
            rcases hs : step s m with ⟨s', b⟩
            cases b
            · simp [hs, StateT.map, StateT.bind, StateT.modifyGet, StateT.pure]; try rfl
            · simp [hs, StateT.map, StateT.bind, StateT.modifyGet, StateT.pure]; exact ih _ _ _ _ _
        · simp only [he, ite_false]
          rcases hs : step s m with ⟨s', b⟩
          cases b
          · simp [hs, StateT.map, StateT.bind, StateT.modifyGet, StateT.pure]; try rfl
          · simp [hs, StateT.map, StateT.bind, StateT.modifyGet, StateT.pure]; exact ih _ _ _ _ _

/-- info: 'Leangrep.Printer.foldIterGo_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms foldIterGo_eq

/-- `foldIterAtInContext` is `findIterAtInContext` run in `StateM σ`, its callback the `modifyGet` of
`step`. -/
theorem foldIterAtInContext_eq [ToString Err] (searcher : Searcher) (matcher : M) (cache : Cache)
    (bytes : ByteArray) (range : Match) (s : σ) (step : σ → Match → σ × Bool) :
    foldIterAtInContext searcher matcher cache bytes range s step =
      (findIterAtInContext (m := StateM σ) searcher matcher cache bytes range
        (fun mat => modifyGet fun s => ((step s mat).2, (step s mat).1))).run s := by
  unfold foldIterAtInContext findIterAtInContext
  generalize (if searcher.multiLineWithMatcher matcher then
      if bytes.size - range.end >= MAX_LOOK_AHEAD then bytes.extract 0 (range.end + MAX_LOOK_AHEAD)
      else bytes
    else bytes.extract 0 (trimLineTerminator searcher bytes (Match.new 0 range.end)).2.end) = hay
  have hcb : (fun m : Match => if m.start ≥ range.end then (pure false : StateM σ Bool)
      else modifyGet fun s => ((step s m).2, (step s m).1)) =
      (fun mat => modifyGet fun s =>
        (((fun s m => if m.start ≥ range.end then (s, false) else step s m) s mat).2,
         ((fun s m => if m.start ≥ range.end then (s, false) else step s m) s mat).1)) := by
    funext m
    by_cases h : m.start ≥ range.end <;> simp [h] <;> rfl
  rw [hcb]
  simp only [bind, StateT.bind, StateT.run, pure, StateT.pure] at *
  rw [← foldIterGo_eq]
  rfl

/-- info: 'Leangrep.Printer.foldIterAtInContext_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms foldIterAtInContext_eq

/-! ### `foldMatchesInContext` (PLAN.md Phase 21, step 3, P21.12) -/

/-- A cut at or past the end is the array itself. -/
theorem extract_zero_of_size_le (a : ByteArray) (e : Nat) (h : a.size ≤ e) : a.extract 0 e = a := by
  apply ByteArray.ext
  rw [ByteArray.data_extract]
  exact Array.extract_eq_self_of_le h

/-- `foldIterGo` is `Matcher.foldLoop` of `findAt` on the same haystack. -/
theorem foldIterGo_eq_foldLoop (matcher : M) (hay : ByteArray) (step : σ → Match → σ × Bool) :
    ∀ (fuel lastEnd : Nat) (lastMatch : Option Nat) (cache : Cache) (s : σ),
      foldIterGo matcher hay step fuel lastEnd lastMatch cache s =
        Matcher.foldLoop (Matcher.findAt matcher hay) hay.size step fuel lastEnd lastMatch cache s := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ n ih =>
    intro lastEnd lastMatch cache s
    unfold foldIterGo Matcher.foldLoop
    by_cases h : lastEnd > hay.size
    · simp only [h, ite_true]
    · simp only [h, ite_false]
      rcases Matcher.findAt matcher hay lastEnd cache with ⟨c, e | _ | m⟩
      · rfl
      · rfl
      · dsimp only
        by_cases he : (m.start == m.end) = true
        · by_cases hl : (lastMatch == some m.end) = true
          · simp only [he, hl, ite_true, ih]
          · simp only [he, hl, ite_true]
            rcases step s m with ⟨s', _ | _⟩
            · rfl
            · exact ih _ _ _ _
        · simp only [he]
          rcases step s m with ⟨s', _ | _⟩
          · rfl
          · exact ih _ _ _ _

/-- info: 'Leangrep.Printer.foldIterGo_eq_foldLoop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms foldIterGo_eq_foldLoop

/-- `foldMatchesInContext` is `foldIterAtInContext` for a matcher whose `foldMatchesTo` is the default
body on `bytes` (`RegexMatcher`'s is: `LeangrepProofs/GrepRegex/FoldMatches.lean`). -/
theorem foldMatchesInContext_eq [ToString Err] (searcher : Searcher) (matcher : M) (cache : Cache)
    (bytes : ByteArray) (range : Match) (s : σ) (step : σ → Match → σ × Bool)
    (hdef : ∀ (pos stop : Nat) (cache : Cache) (s : σ) (step : σ → Match → σ × Bool),
      Matcher.foldMatchesTo matcher bytes pos stop cache s step =
        Matcher.foldLoop (Matcher.findAt matcher (Matcher.cutAt bytes stop)) (Matcher.cutAt bytes stop).size
          step ((Matcher.cutAt bytes stop).size + 2) pos none cache s) :
    foldMatchesInContext searcher matcher cache bytes range s step =
      foldIterAtInContext searcher matcher cache bytes range s step := by
  unfold foldMatchesInContext foldIterAtInContext
  rw [hdef]
  have hcut : Matcher.cutAt bytes (contextEnd searcher matcher bytes range) =
      (if searcher.multiLineWithMatcher matcher then
        if bytes.size - range.end >= MAX_LOOK_AHEAD then bytes.extract 0 (range.end + MAX_LOOK_AHEAD)
        else bytes
      else bytes.extract 0 (trimLineTerminator searcher bytes (Match.new 0 range.end)).2.end) := by
    unfold contextEnd Matcher.cutAt
    split
    · split
      · split
        · rfl
        · exact (extract_zero_of_size_le _ _ (by omega)).symm
      · simp
    · split
      · rfl
      · exact (extract_zero_of_size_le _ _ (by omega)).symm
  rw [hcut]
  dsimp only
  rw [foldIterGo_eq_foldLoop]

/-- info: 'Leangrep.Printer.foldMatchesInContext_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms foldMatchesInContext_eq

end

end Leangrep.Printer
