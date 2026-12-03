import CODE.Leangrep.Searcher.Sink

/-!
The laws of a sink that takes runs (PLAN.md Phase 21, step 2, P21.6; A-65, A-67): what the searcher's
batched round (`Leangrep/Searcher/Core.lean`, P21.7) needs of a sink whose `Sink.mayQuit` answers
`false`. `LeangrepProofs/Printer/Summary.lean` and `LeangrepProofs/Core/Search.lean` prove them for
the summary sink and for `DrainSink` over a sink that keeps them.

`IO`, the monad the search runs in, has no `LawfulMonad` instance in this toolchain's core, so this
module proves one (`instLawfulMonadEST`, `instLawfulMonadEIO`: `EST` is a function of the state, and
its three laws hold by cases on the result); the laws of `DrainSink`, whose monad is `IO`, and the
round's theorem for `IO` use it.
-/

/-- `EST ε σ`, which `EIO` and `IO` are made of, is a lawful monad: `bind` runs the first action
and looks at its result, so each law holds by cases on that result. -/
instance Leangrep.Proofs.instLawfulMonadEST {ε σ : Type} : LawfulMonad (EST ε σ) :=
  LawfulMonad.mk' (EST ε σ)
    (id_map := by
      intro α x
      funext s
      show EST.bind x (EST.pure ∘ id) s = x s
      unfold EST.bind
      cases x s <;> rfl)
    (pure_bind := by intros; rfl)
    (bind_assoc := by
      intro α β γ x f g
      funext s
      show EST.bind (EST.bind x f) g s = EST.bind x (fun a => EST.bind (f a) g) s
      unfold EST.bind
      cases x s <;> rfl)

/-- `EIO ε` is `EST ε IO.RealWorld`, so `IO`, which is `EIO IO.Error`, is a lawful monad. -/
instance Leangrep.Proofs.instLawfulMonadEIO {ε : Type} : LawfulMonad (EIO ε) :=
  inferInstanceAs (LawfulMonad (EST ε IO.RealWorld))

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
