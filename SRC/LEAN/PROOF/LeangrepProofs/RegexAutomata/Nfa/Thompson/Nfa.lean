import CODE.Leangrep.RegexAutomata.Nfa.Thompson.Nfa
import CODE.Leangrep.RegexAutomata.Util.Prefilter
import CODE.Leangrep.RegexAutomata.Util.Search
import PROOF.LeangrepProofs.RegexSyntax.Hir
import SPEC.LeangrepSpec.Defs.RegexAutomata.Nfa.Thompson.Nfa

/-!
# The NFA's semantics (PLAN.md P20.13)

P20.4 created this module early with `Input.Valid` alone, because `Meta.RegexInfo.isImpossible_spec`
takes it; P20.13 added its other definitions here, in the printed order: `State.succs`, `NFA.WF`
(what the search engines need of a compiled NFA), the semantics of a thread's moves (`NFA.Step`,
`NFA.Path`, `NFA.AcceptsFrom`), what a search matches (`NFA.InputMatch`, `NFA.StartsAnchored`,
`NFA.HalfSpec`), and `PrefilterSkips` and `NFA.Starts`, which the search tasks use. The builder's
semantics is in `Builder.lean` and the compiler's fragment lemmas are in `Compiler.lean`.

Structure after lean-regex (`reference/lean-regex`, commit `b268c97`, Apache-2.0):
`correctness/RegexCorrectness/NFA/Semantics/Path.lean` (`NFA.Step`, `NFA.Path`: one relation for a
move and its reflexive-transitive closure). Nothing is copied: that NFA has no byte ranges, sparse
states, look-around matchers or several patterns, and its library needs Mathlib (D-020).
-/
namespace Leangrep.RegexAutomata.Nfa.Thompson
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir
open Leangrep.RegexAutomata.Util.Look (LookMatcher)

-- (a definition the specs are stated with: moved to `SPEC/LeangrepSpec/Defs/RegexAutomata/Nfa/Thompson/Nfa.lean`)
-- (a definition the specs are stated with: moved to `SPEC/LeangrepSpec/Defs/RegexAutomata/Nfa/Thompson/Nfa.lean`)
-- (a definition the specs are stated with: moved to `SPEC/LeangrepSpec/Defs/RegexAutomata/Nfa/Thompson/Nfa.lean`)
-- (a definition the specs are stated with: moved to `SPEC/LeangrepSpec/Defs/RegexAutomata/Nfa/Thompson/Nfa.lean`)
-- (a definition the specs are stated with: moved to `SPEC/LeangrepSpec/Defs/RegexAutomata/Nfa/Thompson/Nfa.lean`)
-- (a definition the specs are stated with: moved to `SPEC/LeangrepSpec/Defs/RegexAutomata/Nfa/Thompson/Nfa.lean`)
-- (a definition the specs are stated with: moved to `SPEC/LeangrepSpec/Defs/RegexAutomata/Nfa/Thompson/Nfa.lean`)
-- (a definition the specs are stated with: moved to `SPEC/LeangrepSpec/Defs/RegexAutomata/Nfa/Thompson/Nfa.lean`)
-- (a definition the specs are stated with: moved to `SPEC/LeangrepSpec/Defs/RegexAutomata/Nfa/Thompson/Nfa.lean`)
-- (a definition the specs are stated with: moved to `SPEC/LeangrepSpec/Defs/RegexAutomata/Nfa/Thompson/Nfa.lean`)
-- (a definition the specs are stated with: moved to `SPEC/LeangrepSpec/Defs/RegexAutomata/Nfa/Thompson/Nfa.lean`)

end Leangrep.RegexAutomata.Nfa.Thompson
