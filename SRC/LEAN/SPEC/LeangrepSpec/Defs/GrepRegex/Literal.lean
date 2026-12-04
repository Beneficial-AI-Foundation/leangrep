import CODE.Leangrep.GrepRegex.Literal
import SPEC.LeangrepSpec.Defs.RegexSyntax.Hir
import SPEC.LeangrepSpec.Defs.RegexSyntax.Hir.Interval
import SPEC.LeangrepSpec.Defs.RegexSyntax.Utf8

/-!
Definitions the specs are stated with, moved here from `PROOF/LeangrepProofs/GrepRegex/Literal.lean` (the proofs about them
stay there). Their names and namespaces are unchanged.
-/

namespace Leangrep.GrepRegex
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir
open Leangrep.RegexAutomata.Util.Look (LookMatcher)
/-- Every match of `h` contains one of the literals. -/
def InnerSound (h : Hir) (lits : Array ByteArray) : Prop :=
  ∀ (lm : LookMatcher) (hay : ByteArray) (hs s e : Nat), Matches lm hay hs h s e →
    ∃ lit ∈ lits.toList, ∃ k, s ≤ k ∧ k + lit.size ≤ e ∧ BytesAt hay k lit.data.toList

end Leangrep.GrepRegex
