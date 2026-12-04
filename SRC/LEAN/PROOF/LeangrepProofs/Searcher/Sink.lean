import CODE.Leangrep.Searcher.Sink
import SPEC.LeangrepSpec.Defs.Searcher.Sink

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

-- (a definition the specs are stated with: moved to `SPEC/LeangrepSpec/Defs/Searcher/Sink.lean`)

end Leangrep.Searcher
