import CODE.Leangrep.RegexAutomata.Util.Prefilter
import SPEC.LeangrepSpec.Defs.AhoCorasick.Packed.RabinKarp
import SPEC.LeangrepSpec.Defs.Memchr
import SPEC.LeangrepSpec.Defs.RegexSyntax.Hir
import SPEC.LeangrepSpec.Defs.RegexSyntax.Hir.Interval
import SPEC.LeangrepSpec.Defs.RegexSyntax.Utf8

/-!
Definitions the specs are stated with, moved here from `PROOF/LeangrepProofs/RegexAutomata/Util/Prefilter.lean` (the proofs about them
stay there). Their names and namespaces are unchanged.
-/

namespace Leangrep.RegexAutomata.Util
/-- A needle occurs in `hay` at `p`, inside `span`. -/
def OccursIn (needle hay : ByteArray) (span : Span) (p : Nat) : Prop :=
  span.start ≤ p ∧ p + needle.size ≤ min span.end hay.size ∧ ∀ j, j < needle.size → hay[p + j]! = needle[j]!

end Leangrep.RegexAutomata.Util
