import Leangrep.RegexSyntax.Hir
import Leangrep.RegexSyntax.Utf8
import Leangrep.Matcher

/-!
Port of `ripgrep/crates/regex/src/non_matching.rs`: the bytes no match of an HIR can contain.

Deliberate difference from Rust: the set is threaded through the walk instead of `&mut`. A
class's sequences come from `Utf8Sequences.toArrayFast` (P18.5a), which is `toArray`
(`toArrayFast_eq`, `LeangrepProofs/RegexSyntax/Utf8.lean`).
-/
namespace Leangrep.GrepRegex

open Leangrep.RegexSyntax
open Leangrep.Matcher (ByteSet)

/-- `remove_matching_bytes` -/
partial def removeMatchingBytes (expr : Hir) (set : ByteSet) : ByteSet :=
  match expr.kind with
  | .empty => set
  | .look look =>
    match look with
    -- FIXME (Rust): wrong for `\A` and `\z`, but grep-searcher's anchored search needs it.
    | .start | .end | .startLF | .endLF => set.remove '\n'.toUInt8
    | .startCRLF | .endCRLF => (set.remove '\r'.toUInt8).remove '\n'.toUInt8
    | _ => set
  | .literal lit => lit.bytes.foldl (·.remove ·) set
  | .class (.unicode cls) =>
    cls.ranges.foldl (init := set) fun set range =>
      (Utf8.Utf8Sequences.new range.start range.end).toArrayFast.foldl (init := set) fun set seq =>
        seq.asSlice.foldl (fun set br => set.removeAll br.start br.end) set
  | .class (.bytes cls) => cls.ranges.foldl (fun set r => set.removeAll r.start r.end) set
  | .repetition x => removeMatchingBytes x.sub set
  | .capture x => removeMatchingBytes x.sub set
  | .concat xs | .alternation xs => xs.foldl (fun set x => removeMatchingBytes x set) set

/-- `non_matching_bytes`: a confirmed set of bytes that no match of `expr` contains. -/
def nonMatchingBytes (expr : Hir) : ByteSet := removeMatchingBytes expr ByteSet.full

end Leangrep.GrepRegex
