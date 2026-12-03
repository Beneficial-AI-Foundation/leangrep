import CODE.Leangrep.RegexSyntax.Hir
import CODE.Leangrep.Matcher
import CODE.Leangrep.GrepRegex.Error

/-!
Port of `ripgrep/crates/regex/src/strip.rs`: remove the line terminator from an HIR, or fail.
-/
namespace Leangrep.GrepRegex

open Leangrep.RegexSyntax
open Leangrep.RegexSyntax.Hir (ClassUnicode ClassUnicodeRange ClassBytes ClassBytesRange)

/-- `strip_from_match_ascii`. The byte must be ASCII. -/
def stripFromMatchAscii (expr : Hir) (byte : UInt8) : Except Error Hir := do
  if byte ≥ 0x80 then throw (.new (.invalidLineTerminator byte))
  let ch := Char.ofNat byte.toNat
  let invalid : Except Error Hir := throw (.new (.notAllowed ch.toString))
  match expr with
  | ⟨.empty, _⟩ => return Hir.empty
  | ⟨.literal lit, _⟩ =>
    if lit.bytes.toList.contains byte then invalid else return Hir.literal lit.bytes
  | ⟨.class (.unicode cls), _⟩ =>
    if cls.ranges.isEmpty then return Hir.class (.unicode cls)
    let cls := cls.difference (ClassUnicode.new #[ClassUnicodeRange.new ch ch])
    if cls.ranges.isEmpty then invalid else return Hir.class (.unicode cls)
  | ⟨.class (.bytes cls), _⟩ =>
    if cls.ranges.isEmpty then return Hir.class (.bytes cls)
    let cls := cls.difference (ClassBytes.new #[ClassBytesRange.new byte byte])
    if cls.ranges.isEmpty then invalid else return Hir.class (.bytes cls)
  | ⟨.look x, _⟩ => return Hir.look x
  | ⟨.repetition x@⟨_, _, _, sub⟩, _⟩ =>
    return Hir.repetition { x with sub := ← stripFromMatchAscii sub byte }
  | ⟨.capture x@⟨_, _, sub⟩, _⟩ => return Hir.capture { x with sub := ← stripFromMatchAscii sub byte }
  | ⟨.concat xs, _⟩ => return Hir.concat (← xs.mapM (stripFromMatchAscii · byte))
  | ⟨.alternation xs, _⟩ => return Hir.alternation (← xs.mapM (stripFromMatchAscii · byte))

/-- `strip_from_match`: an HIR that never matches the line terminator, or an error if a
literal line terminator (or a class of nothing else) occurs in it. -/
def stripFromMatch (expr : Hir) (lineTerm : Matcher.LineTerminator) : Except Error Hir :=
  if lineTerm.isCrlf then do
    let expr1 ← stripFromMatchAscii expr '\r'.toUInt8
    stripFromMatchAscii expr1 '\n'.toUInt8
  else
    stripFromMatchAscii expr lineTerm.asByte

end Leangrep.GrepRegex
