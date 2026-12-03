import CODE.Leangrep.Globset
import SPEC.LeangrepSpec.Defs.AhoCorasick.Packed.RabinKarp
import SPEC.LeangrepSpec.Defs.Globset.Glob

/-!
Definitions the specs are stated with, moved here from `PROOF/LeangrepProofs/Globset.lean` (the proofs about them
stay there). Their names and namespaces are unchanged.
-/

namespace Leangrep.Globset
open RegexAutomata AhoCorasick.Packed
/-- The link that stays tested, not proved: the glob's regex, run by the regex engine, decides
`GlobMatches`. (Run: 0 of 25,271,140; and `Matches` against Rust's answers: 0 of 118,456.) -/
def RegexAgrees (g : Glob) : Prop :=
  ∀ re, newRegex g.re = .ok re → ∀ p : ByteArray, re.isMatch (.new p) = true ↔ GlobMatches g p

end Leangrep.Globset

namespace Leangrep.Globset
open RegexAutomata AhoCorasick.Packed
/-- The strategies that run a glob's regex: for these the guarantee rests on `RegexAgrees`. -/
def UsesRegex : MatchStrategy → Prop
  | .regex | .requiredExtension _ | .component _ => True
  | _ => False

end Leangrep.Globset
