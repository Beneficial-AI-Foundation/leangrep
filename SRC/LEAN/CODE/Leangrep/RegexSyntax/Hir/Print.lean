import CODE.Leangrep.RegexSyntax.Hir
import CODE.Leangrep.RegexSyntax.Ast.Parse
import CODE.Leangrep.RegexSyntax.Ast.Print

/-!
Port of `regex-syntax-0.8.11/src/hir/print.rs`: an `Hir` back to a pattern string. This is
Rust's `Display for Hir` (the `ToString Hir` instance below), and the form the golden data
records (TESTING.md section 3).

Deliberate differences from Rust:
- Rust walks the HIR with the heap-based visitor of `hir/visitor.rs` and writes to a
  `fmt::Write`. Here the walk is direct recursion in the visitor's order (`visit_pre`, the
  children with `|` between alternatives, `visit_post`) and the result is a `String`.
- `Printer` and `PrinterBuilder` have no options, so they are not ported; `print` is the
  function.
-/
namespace Leangrep.RegexSyntax.Hir.Print
open Hir

/-- Rust `write_literal_char`: backslash a meta character. -/
def literalChar (c : Char) : String :=
  if isMetaCharacter c then "\\" ++ c.toString else c.toString

/-- Is `b` printed as itself: ASCII, neither a control character nor whitespace? -/
private def printable (b : UInt8) : Bool := 0x21 ≤ b && b ≤ 0x7E

/-- Rust `write_literal_byte`. -/
def literalByte (b : UInt8) : String :=
  if printable b then literalChar (Char.ofUInt8 b)
  else "(?-u:\\x" ++ Ast.Print.hex b.toNat 2 ++ ")"

/-- Rust `write_literal_class_byte`. -/
def literalClassByte (b : UInt8) : String :=
  if printable b then literalChar (Char.ofUInt8 b) else "\\x" ++ Ast.Print.hex b.toNat 2

def look : Look → String
  | .start => "\\A"
  | .end => "\\z"
  | .startLF => "(?m:^)"
  | .endLF => "(?m:$)"
  | .startCRLF => "(?mR:^)"
  | .endCRLF => "(?mR:$)"
  | .wordAscii => "(?-u:\\b)"
  | .wordAsciiNegate => "(?-u:\\B)"
  | .wordUnicode => "\\b"
  | .wordUnicodeNegate => "\\B"
  | .wordStartAscii => "(?-u:\\b{start})"
  | .wordEndAscii => "(?-u:\\b{end})"
  | .wordStartUnicode => "\\b{start}"
  | .wordEndUnicode => "\\b{end}"
  | .wordStartHalfAscii => "(?-u:\\b{start-half})"
  | .wordEndHalfAscii => "(?-u:\\b{end-half})"
  | .wordStartHalfUnicode => "\\b{start-half}"
  | .wordEndHalfUnicode => "\\b{end-half}"

/-- A literal, grouped when it has more than one character (Rust `visit_pre`). -/
def literal (bytes : ByteArray) : String :=
  match String.fromUTF8? bytes with
  | some s => group (s.length > 1) (String.join (s.toList.map literalChar))
  | none => group (bytes.size > 1) (String.join (bytes.toList.map literalByte))
where group (wrap : Bool) (body : String) : String :=
  if wrap then "(?:" ++ body ++ ")" else body

def classUnicode (cls : ClassUnicode) : String :=
  if cls.ranges.isEmpty then "[a&&b]" else
  "[" ++ String.join (cls.ranges.toList.map fun r =>
    if r.start == r.end then literalChar r.start
    else if r.start.toNat + 1 == r.end.toNat then literalChar r.start ++ literalChar r.end
    else literalChar r.start ++ "-" ++ literalChar r.end) ++ "]"

def classBytes (cls : ClassBytes) : String :=
  if cls.ranges.isEmpty then "[a&&b]" else
  "(?-u:[" ++ String.join (cls.ranges.toList.map fun r =>
    if r.start == r.end then literalClassByte r.start
    else if r.start.toNat + 1 == r.end.toNat then
      literalClassByte r.start ++ literalClassByte r.end
    else literalClassByte r.start ++ "-" ++ literalClassByte r.end) ++ "])"

/-- The repetition operator written after the sub-expression (Rust `visit_post`). -/
def repetitionOp (rep : Repetition) : String :=
  let lazy := if rep.greedy then "" else "?"
  match rep.min, rep.max with
  | 0, some 1 => "?" ++ lazy
  | 0, none => "*" ++ lazy
  | 1, none => "+" ++ lazy
  | 1, some 1 => ""
  | m, none => s!"\{{m},}" ++ lazy
  | m, some n => if m == n then s!"\{{m}}" else s!"\{{m},{n}}" ++ lazy

/-- Print an HIR as a pattern string that parses back to an equivalent HIR. -/
def print (hir : Hir) : String :=
  match hir with
  | ⟨.empty, _⟩ => "(?:)"
  | ⟨.literal lit, _⟩ => literal lit.bytes
  | ⟨.class (.unicode cls), _⟩ => classUnicode cls
  | ⟨.class (.bytes cls), _⟩ => classBytes cls
  | ⟨.look l, _⟩ => look l
  | ⟨.repetition rep@⟨_, _, _, sub⟩, _⟩ => print sub ++ repetitionOp rep
  | ⟨.capture ⟨_, name, sub⟩, _⟩ =>
    "(" ++ (name.map (s!"?P<{·}>")).getD "" ++ print sub ++ ")"
  | ⟨.concat subs, _⟩ => "(?:" ++ String.join (subs.map print).toList ++ ")"
  | ⟨.alternation subs, _⟩ => "(?:" ++ "|".intercalate (subs.map print).toList ++ ")"

end Leangrep.RegexSyntax.Hir.Print

namespace Leangrep.RegexSyntax

/-- Rust's `Display for Hir`. -/
instance : ToString Hir := ⟨Hir.Print.print⟩

end Leangrep.RegexSyntax
