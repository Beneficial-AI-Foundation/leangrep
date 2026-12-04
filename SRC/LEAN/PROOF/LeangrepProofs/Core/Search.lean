import CODE.Leangrep.Core.Search
import PROOF.LeangrepProofs.GrepRegex.ScanLines
import PROOF.LeangrepProofs.Searcher.Core
import PROOF.LeangrepProofs.Searcher.Sink
import PROOF.LeangrepProofs.Printer.Summary
import PROOF.LeangrepProofs.Printer.Standard
import SPEC.LeangrepSpec.Defs.Core.Search

/-!
# Proofs about `Leangrep/Core/Search.lean` (PLAN.md P18.2b, P21.6, P21.7, P21.13)

`SearchWorker.search` hands `searchWith` the search to run. It used to hand it a `fun`; it now
hands it `searchPathOn` or `searchStdinOn`, two definitions that exist so that the compiler makes
a copy of the search for each printer's sink. The two theorems say that each is the `fun` it
replaced: an equation between `IO` actions, true by unfolding the definition.

`DrainSink` keeps the laws of a sink that takes runs (PLAN.md Phase 21, step 2, P21.6;
`Sink.TakesRuns`, `LeangrepProofs/Searcher/Sink.lean`) over a sink that keeps them, while the sink's
`take` returns nothing: `DrainSink.takesRuns`. `summaryTake_empty` says the summary sink's `take`
returns nothing while the printer's output is empty.

The batched round is the loop for the instances the binary runs (PLAN.md Phase 21, step 2, P21.7):
`matchByLineFast_summary` for `RegexMatcher` and the summary sink in any lawful monad with a clock, and
`matchByLineFast_drain` for the search worker's sink, `DrainSink` over the summary sink in `IO`, while
the printer holds no output. Both are `Searcher.Core.matchByLineFast_eq`
(`LeangrepProofs/Searcher/Core.lean`) with `RegexMatcher.scanCandidateLines_eq` and the sinks' laws.
`matchByLineFast_standard` is the same for the standard sink (PLAN.md Phase 21, step 4, P21.13). It has no
`_drain` twin: in `IO`, `DrainSink` takes and writes once a run where the loop writes once a line, the same
bytes in other pieces (DECISIONS.md A-75).

Main theorems: `searchPathOn_eq`, `searchStdinOn_eq`, `DrainSink.takesRuns`, `summaryTake_empty`,
`matchByLineFast_summary`, `matchByLineFast_drain`, `matchByLineFast_standard`.
-/
namespace Leangrep.Core.SearchWorker

/-- `searchPathOn` is the search of a file that `search` used to write as a `fun`. -/
theorem searchPathOn_eq (searcher : Searcher) (matcher : PatternMatcher) (path : String)
    {S : Type} [Searcher.Sink S IO] (sink : S) (cache : PatternCache)
    (lineBuffer : Searcher.LineBuffer) :
    searchPathOn searcher matcher path sink cache lineBuffer =
      searcher.searchPath matcher cache path sink lineBuffer := rfl

/-- info: 'Leangrep.Core.SearchWorker.searchPathOn_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms searchPathOn_eq

/-- `searchStdinOn` is the search of stdin that `search` used to write as a `fun`. -/
theorem searchStdinOn_eq (searcher : Searcher) (matcher : PatternMatcher)
    {S : Type} [Searcher.Sink S IO] (sink : S) (cache : PatternCache)
    (lineBuffer : Searcher.LineBuffer) :
    searchStdinOn searcher matcher sink cache lineBuffer =
      searcher.searchReaderWith matcher cache Searcher.Stdin.mk sink lineBuffer := rfl

/-- info: 'Leangrep.Core.SearchWorker.searchStdinOn_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms searchStdinOn_eq

/-- `DrainSink`'s `matched`, over a sink whose `matched` goes on and whose `take` then returns
nothing: it goes on, with that sink inside, and writes nothing. -/
private theorem DrainSink.matched_eq {S : Type} [Searcher.Sink S IO] (se : Searcher)
    (mat : Searcher.SinkMatch) (take : S → ByteArray × S) (write : ByteArray → IO Unit) (s s' : S)
    (hm : Searcher.Sink.matched (m := IO) s se mat = pure (.ok (true, s')))
    (ht : take s' = (ByteArray.empty, s')) :
    Searcher.Sink.matched (m := IO) (⟨s, take, write⟩ : DrainSink S) se mat =
      pure (.ok (true, ⟨s', take, write⟩)) := by
  show (Searcher.Sink.matched (m := IO) s se mat >>= _) = _
  rw [hm, pure_bind]
  simp only [ht]
  rfl

/-- The default `matchedRun` of a sink that takes runs, and of the `DrainSink` over it whose `take`
returns nothing: both go on to the same end, the second with the first's sink inside. -/
private theorem DrainSink.matchedRunLines_eq {S : Type} [Searcher.Sink S IO] (se : Searcher)
    (P : S → Prop) (h : Searcher.Sink.TakesRuns S IO se P) (take : S → ByteArray × S)
    (write : ByteArray → IO Unit) (htake : ∀ s, P s → take s = (ByteArray.empty, s))
    (mat : Searcher.SinkMatch) :
    ∀ (fuel pos : Nat) (ln : Option Nat) (s : S), P s →
      ∃ (e : Nat) (s'' : S), P s'' ∧
        Searcher.Sink.matchedRunLines (Searcher.Sink.matched (S := S) (m := IO)) se mat fuel pos ln s =
          pure (.ok (true, e, s'')) ∧
        Searcher.Sink.matchedRunLines (Searcher.Sink.matched (S := DrainSink S) (m := IO)) se mat fuel
          pos ln ⟨s, take, write⟩ = pure (.ok (true, e, ⟨s'', take, write⟩)) := by
  intro fuel
  induction fuel with
  | zero => intro pos ln s hP; exact ⟨pos, s, hP, rfl, rfl⟩
  | succ fuel ih =>
    intro pos ln s hP
    by_cases hpe : pos < mat.bytesRangeInBuffer.end
    · obtain ⟨lineEnd, hle⟩ : ∃ l,
          (match Memchr.memchr mat.lineTerm.asByte mat.buffer pos mat.bytesRangeInBuffer.end with
            | some i => i + 1
            | none => mat.bytesRangeInBuffer.end) = l := ⟨_, rfl⟩
      obtain ⟨s', hm, hP'⟩ := h.matched s { mat with
        absoluteByteOffset := mat.absoluteByteOffset + (pos - mat.bytesRangeInBuffer.start),
        lineNumber := ln, bytesRangeInBuffer := ⟨pos, lineEnd⟩ } hP
      rw [Searcher.Sink.matchedRunLines_succ _ se mat fuel pos lineEnd ln s s' hpe hle hm,
        Searcher.Sink.matchedRunLines_succ (Searcher.Sink.matched (S := DrainSink S) (m := IO)) se mat
          fuel pos lineEnd ln ⟨s, take, write⟩ ⟨s', take, write⟩ hpe hle
          (DrainSink.matched_eq se _ take write s s' hm (htake s' hP'))]
      exact ih lineEnd _ s' hP'
    · refine ⟨pos, s, hP, ?_, ?_⟩ <;>
        rw [Searcher.Sink.matchedRunLines, ite_eq_left (by omega)] <;> rfl

/-- `DrainSink` over a sink that takes runs, while the sink's `take` returns nothing (the printer
has written nothing), takes runs: no event writes, and a run, one `take` and one `write`, is the
`matched` calls, one a line. -/
theorem DrainSink.takesRuns {S : Type} [Searcher.Sink S IO] (se : Searcher) (P : S → Prop)
    (h : Searcher.Sink.TakesRuns S IO se P) (take : S → ByteArray × S) (write : ByteArray → IO Unit)
    (htake : ∀ s, P s → take s = (ByteArray.empty, s)) :
    Searcher.Sink.TakesRuns (DrainSink S) IO se (fun d => P d.inner ∧ d.take = take ∧ d.write = write) := by
  refine ⟨?_, ?_⟩
  · intro d mat hd
    obtain ⟨inner, take', write'⟩ := d
    change P inner ∧ take' = take ∧ write' = write at hd
    obtain ⟨hP, rfl, rfl⟩ := hd
    obtain ⟨s', hm, hP'⟩ := h.matched inner mat hP
    exact ⟨⟨s', _, _⟩, DrainSink.matched_eq se mat _ _ inner s' hm (htake s' hP'), hP', rfl, rfl⟩
  · intro d mat hd h1 h2 hsz
    obtain ⟨inner, take', write'⟩ := d
    change P inner ∧ take' = take ∧ write' = write at hd
    obtain ⟨hP, rfl, rfl⟩ := hd
    obtain ⟨e, s'', hP'', r1, r2⟩ := DrainSink.matchedRunLines_eq se P h _ _ htake mat
      (mat.bytesRangeInBuffer.len + 1) mat.bytesRangeInBuffer.start mat.lineNumber inner hP
    rw [r2]
    show (Searcher.Sink.matchedRun (m := IO) inner se mat >>= _) = _
    rw [h.matchedRun inner mat hP h1 h2 hsz, r1, pure_bind]
    simp only [htake s'' hP'']
    rfl

/-- info: 'Leangrep.Core.SearchWorker.DrainSink.takesRuns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DrainSink.takesRuns

/-- The summary sink's `take` of `SearchWorker.searchWith` returns nothing, and the sink as it was, while the printer's output is empty. -/
theorem summaryTake_empty {M Cache : Type} (s : Printer.SummarySink M Cache)
    (h : s.summary.wtr.wtr.bytes = ByteArray.empty) :
    (let (bytes, summary) := s.summary.takeOutput
     (bytes, { s with summary })) = (ByteArray.empty, s) := by
  obtain ⟨matcher, cache, ⟨config, ⟨⟨bytes, ansi⟩, count, prior⟩⟩, path, mc, bbo, st, stats⟩ := s
  subst h
  rfl

/-- info: 'Leangrep.Core.SearchWorker.summaryTake_empty' does not depend on any axioms -/
#guard_msgs in
#print axioms summaryTake_empty

/-- The batched round is the loop for the regex matcher and the summary sink: every core, every
buffer below `USize.size`, in any lawful monad with a clock. -/
theorem matchByLineFast_summary {m : Type → Type} [Monad m] [LawfulMonad m] [Printer.MonadClock m] (buf : ByteArray)
    (c : Searcher.Core GrepRegex.RegexMatcher GrepRegex.RegexCache
      (Printer.SummarySink GrepRegex.RegexMatcher GrepRegex.RegexCache))
    (hsz : buf.size < USize.size) :
    Searcher.Core.matchByLineFast (m := m) buf c = Searcher.Core.matchByLineFastLoop buf c :=
  Searcher.Core.matchByLineFast_eq buf c hsz (fun _ _ _ => GrepRegex.RegexMatcher.scanCandidateLines_eq _ _ _ _ _ _)
    _ (Printer.SummarySink.takesRuns (fun e => nomatch e) c.searcher c.sink.summary) (fun h => ⟨h, rfl⟩)

/-- info: 'Leangrep.Core.SearchWorker.matchByLineFast_summary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms matchByLineFast_summary

-- (a definition the specs are stated with: moved to `SPEC/LeangrepSpec/Defs/Core/Search.lean`)

/-- And for the sink the search worker runs, the summary sink drained, while the printer holds no
output (`hempty`: true of the worker when a round begins, since every event ends with a take; a
hypothesis here). -/
theorem matchByLineFast_drain (buf : ByteArray)
    (c : Searcher.Core PatternMatcher PatternCache (DrainSink (Printer.SummarySink PatternMatcher PatternCache)))
    (hsz : buf.size < USize.size) (htake : c.sink.take = summaryTake)
    (hempty : c.sink.inner.summary.wtr.wtr.bytes = ByteArray.empty) :
    Searcher.Core.matchByLineFast (m := IO) buf c = Searcher.Core.matchByLineFastLoop buf c :=
  Searcher.Core.matchByLineFast_eq buf c hsz (fun _ _ _ => GrepRegex.RegexMatcher.scanCandidateLines_eq _ _ _ _ _ _)
    _ (DrainSink.takesRuns c.searcher _
        (Printer.SummarySink.takesRuns (fun e => nomatch e) c.searcher c.sink.inner.summary) summaryTake c.sink.write
        (fun s hs => summaryTake_empty s (hs.2 ▸ hempty)))
    (fun h => ⟨⟨h, rfl⟩, htake, rfl⟩)

/-- info: 'Leangrep.Core.SearchWorker.matchByLineFast_drain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms matchByLineFast_drain

/-- The batched round is the loop for the regex matcher and the standard sink: every core, every
buffer below `USize.size`, in any lawful monad with a clock (PLAN.md Phase 21, step 4, P21.13). -/
theorem matchByLineFast_standard {m : Type → Type} [Monad m] [LawfulMonad m] [Printer.MonadClock m]
    (buf : ByteArray)
    (c : Searcher.Core GrepRegex.RegexMatcher GrepRegex.RegexCache
      (Printer.StandardSink GrepRegex.RegexMatcher GrepRegex.RegexCache))
    (hsz : buf.size < USize.size) :
    Searcher.Core.matchByLineFast (m := m) buf c = Searcher.Core.matchByLineFastLoop buf c :=
  Searcher.Core.matchByLineFast_eq buf c hsz (fun _ _ _ => GrepRegex.RegexMatcher.scanCandidateLines_eq _ _ _ _ _ _)
    _ (Printer.StandardSink.takesRuns c.searcher) (fun h => by
      change (!c.sink.plainRun c.searcher) = false at h
      simpa using h)

/-- info: 'Leangrep.Core.SearchWorker.matchByLineFast_standard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms matchByLineFast_standard

end Leangrep.Core.SearchWorker
