import CODE.Leangrep.RegexAutomata.Meta.Strategy
import SPEC.LeangrepSpec.Defs.AhoCorasick.Packed.RabinKarp
import SPEC.LeangrepSpec.Defs.Memchr
import SPEC.LeangrepSpec.Defs.RegexAutomata.Util.Prefilter
import SPEC.LeangrepSpec.Defs.RegexSyntax.Hir
import SPEC.LeangrepSpec.Defs.RegexSyntax.Hir.Interval
import SPEC.LeangrepSpec.Defs.RegexSyntax.Utf8

/-!
Definitions the specs are stated with, moved here from `PROOF/LeangrepProofs/RegexAutomata/Meta/Literal.lean` (the proofs about them
stay there). Their names and namespaces are unchanged.
-/

namespace Leangrep.RegexAutomata.Meta
open Leangrep.RegexSyntax Leangrep.RegexAutomata Leangrep.AhoCorasick.Packed
/-- The children of a concatenation are all literals, and their stored bytes, in order, are `bs`. -/
inductive LitChildren : List Hir → List UInt8 → Prop
  | nil : LitChildren [] []
  | cons (e : Hir) (lit : Hir.Literal) (rest : List Hir) (bs : List UInt8) :
      e.kind = .literal lit → LitChildren rest bs → LitChildren (e :: rest) (lit.bytes.toList ++ bs)

end Leangrep.RegexAutomata.Meta

namespace Leangrep.RegexAutomata.Meta
open Leangrep.RegexSyntax Leangrep.RegexAutomata Leangrep.AhoCorasick.Packed
/-- The alternate `alt` is a plain literal string `bs`: one literal, or a concatenation of literals.
No other shape has a derivation. It is defined by the kind of the `Hir` alone: it calls neither
`alternationLiterals` nor any function one calls. -/
inductive AltDenotes : Hir → List UInt8 → Prop
  | literal (alt : Hir) (lit : Hir.Literal) :
      alt.kind = .literal lit → AltDenotes alt lit.bytes.toList
  | concat (alt : Hir) (subs : Array Hir) (bs : List UInt8) :
      alt.kind = .concat subs → LitChildren subs.toList bs → AltDenotes alt bs

end Leangrep.RegexAutomata.Meta
