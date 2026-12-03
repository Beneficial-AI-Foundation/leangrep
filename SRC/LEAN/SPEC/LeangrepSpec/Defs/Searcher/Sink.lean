import CODE.Leangrep.Searcher.Sink

/-!
Definitions the specs are stated with, moved here from `PROOF/LeangrepProofs/Searcher/Sink.lean` (the proofs about them
stay there). Their names and namespaces are unchanged.
-/

namespace Leangrep.Searcher
/-- A sink that takes runs, for the searcher `se`, as an invariant `P` of the sink's value: while `P`
holds, `matched` only goes on (it answers `true`, raises nothing and does nothing in the monad) and
leaves `P`; and `matchedRun` on a range inside the buffer is its default body, the `matched` calls,
one a line. -/
structure Sink.TakesRuns (S : Type) (m : Type → Type) [Monad m] [Sink S m] (se : Searcher) (P : S → Prop) :
    Prop where
  matched : ∀ (s : S) (mat : SinkMatch), P s →
    ∃ s', (Sink.matched s se mat : m (Except SinkError (Bool × S))) = pure (.ok (true, s')) ∧ P s'
  matchedRun : ∀ (s : S) (mat : SinkMatch), P s →
    mat.bytesRangeInBuffer.start ≤ mat.bytesRangeInBuffer.end → mat.bytesRangeInBuffer.end ≤ mat.buffer.size →
    mat.buffer.size < USize.size →
    (Sink.matchedRun s se mat : m (Except SinkError (Bool × Nat × S))) =
      Sink.matchedRunLines Sink.matched se mat (mat.bytesRangeInBuffer.len + 1) mat.bytesRangeInBuffer.start
        mat.lineNumber s

end Leangrep.Searcher
