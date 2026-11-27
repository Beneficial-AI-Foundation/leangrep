import Leangrep.RegexAutomata.Util.Search
import LeangrepProofs.RegexSyntax.Hir

/-!
# The NFA's semantics (PLAN.md P20.13)

P20.4 created this module early with `Input.Valid` alone, because `Meta.RegexInfo.isImpossible_spec`
takes it; P20.13 adds its other definitions here, in the printed order.
-/
namespace Leangrep.RegexAutomata.Nfa.Thompson
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir
open Leangrep.RegexAutomata.Util.Look (LookMatcher)

/-- What a search needs of its input. -/
structure _root_.Leangrep.RegexAutomata.Input.Valid (input : Input) : Prop where
  end_le : input.end ≤ input.haystack.size
  hs_le : input.haystackStart ≤ input.start
  size_lt : input.haystack.size < USize.size

end Leangrep.RegexAutomata.Nfa.Thompson
