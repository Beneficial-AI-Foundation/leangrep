import CODE.Leangrep.RegexSyntax.Utf8
import SPEC.LeangrepSpec.Defs.RegexSyntax.Hir.Interval

/-!
Definitions the specs are stated with, moved here from `PROOF/LeangrepProofs/RegexSyntax/Utf8.lean` (the proofs about them
stay there). Their names and namespaces are unchanged.
-/

namespace Leangrep.RegexSyntax.Utf8
open Leangrep.RegexSyntax.Hir
/-- The UTF-8 encoding of a scalar value. -/
def enc (c : Char) : ByteArray := ⟨(String.utf8EncodeChar c).toArray⟩

end Leangrep.RegexSyntax.Utf8

namespace Leangrep.RegexSyntax.Utf8
open Leangrep.RegexSyntax.Hir
/-- The sequence accepts exactly these bytes (`Utf8Sequence.matches` alone tests a prefix). -/
def Accepts (s : Utf8Sequence) (b : ByteArray) : Prop := s.len = b.size ∧ s.matches b = true

end Leangrep.RegexSyntax.Utf8

namespace Leangrep.RegexSyntax.Utf8
open Leangrep.RegexSyntax.Hir
/-- What `Utf8Compiler.add` needs of `t` added after `p`: they share `k` equal leading ranges, `k`
is inside both, and `t`'s range at `k` lies wholly after `p`'s. Rust asserts `k < t.len`; the port
dropped the assert and reads `ranges[0]!` of an empty slice when it fails. -/
def Step (p t : Utf8Sequence) : Prop :=
  ∃ k, k < p.len ∧ k < t.len ∧ (∀ j, j < k → p.asSlice[j]! = t.asSlice[j]!) ∧
    p.asSlice[k]!.end < t.asSlice[k]!.start

end Leangrep.RegexSyntax.Utf8

namespace Leangrep.RegexSyntax.Utf8
open Leangrep.RegexSyntax.Hir
def Ordered (ss : Array Utf8Sequence) : Prop := ∀ i, i + 1 < ss.size → Step ss[i]! ss[i + 1]!

end Leangrep.RegexSyntax.Utf8

namespace Leangrep.RegexSyntax.Utf8
open Leangrep.RegexSyntax.Hir
/-- The shape of what `next` yields. -/
def Shape (s : Utf8Sequence) : Prop :=
  ∃ k, k < s.len ∧ (∀ j, j < k → s.asSlice[j]!.start = s.asSlice[j]!.end) ∧
    (∀ j, k < j → j < s.len → s.asSlice[j]!.start = 0x80 ∧ s.asSlice[j]!.end = 0xBF) ∧
    s.asSlice[k]!.start ≤ s.asSlice[k]!.end

end Leangrep.RegexSyntax.Utf8
