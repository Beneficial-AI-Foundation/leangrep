import CODE.Leangrep.RegexSyntax.Ast

/-!
Port of `regex-syntax-0.8.11/src/ast/print.rs`: an `Ast` back to a pattern string. This is
Rust's `Display for Ast`, and the form the golden data records (TESTING.md section 3).

Deliberate differences from Rust:
- Rust walks the AST with the heap-based visitor of `ast/visitor.rs` and writes to a
  `fmt::Write`. Here the walk is direct recursion in the visitor's order (the parser's nest
  limit bounds the depth) and the result is a `String`.
- `Printer` and `PrinterBuilder` have no options, so they are not ported; `print` is the
  function.
-/
namespace Leangrep.RegexSyntax.Ast.Print
open Ast

/-- `n` in upper-case hex, zero-padded to `width` digits (`{:0NX}`). -/
def hex (n : Nat) (width : Nat := 0) : String :=
  let s := String.ofList ((Nat.toDigits 16 n).map Char.toUpper)
  "".pushn '0' (width - s.length) ++ s

def fmtRepetitionRange : RepetitionRange → String
  | .exactly x => s!"\{{x}}"
  | .atLeast x => s!"\{{x},}"
  | .bounded x y => s!"\{{x},{y}}"

def fmtRepetition (x : Repetition) : String :=
  let lazy := if x.greedy then "" else "?"
  match x.op.kind with
  | .zeroOrOne => "?" ++ lazy
  | .zeroOrMore => "*" ++ lazy
  | .oneOrMore => "+" ++ lazy
  | .range r => fmtRepetitionRange r ++ lazy

def fmtLiteral (x : Literal) : String :=
  let n := x.c.toNat
  match x.kind with
  | .verbatim => x.c.toString
  | .meta | .superfluous => "\\" ++ x.c.toString
  | .octal => "\\" ++ String.ofList (Nat.toDigits 8 n)
  | .hexFixed .x => "\\x" ++ hex n 2
  | .hexFixed .unicodeShort => "\\u" ++ hex n 4
  | .hexFixed .unicodeLong => "\\U" ++ hex n 8
  | .hexBrace .x => "\\x{" ++ hex n ++ "}"
  | .hexBrace .unicodeShort => "\\u{" ++ hex n ++ "}"
  | .hexBrace .unicodeLong => "\\U{" ++ hex n ++ "}"
  | .special .bell => "\\a"
  | .special .formFeed => "\\f"
  | .special .tab => "\\t"
  | .special .lineFeed => "\\n"
  | .special .carriageReturn => "\\r"
  | .special .verticalTab => "\\v"
  | .special .space => "\\ "

def fmtAssertion (x : Assertion) : String :=
  match x.kind with
  | .startLine => "^"
  | .endLine => "$"
  | .startText => "\\A"
  | .endText => "\\z"
  | .wordBoundary => "\\b"
  | .notWordBoundary => "\\B"
  | .wordBoundaryStart => "\\b{start}"
  | .wordBoundaryEnd => "\\b{end}"
  | .wordBoundaryStartAngle => "\\<"
  | .wordBoundaryEndAngle => "\\>"
  | .wordBoundaryStartHalf => "\\b{start-half}"
  | .wordBoundaryEndHalf => "\\b{end-half}"

def fmtFlags (x : Flags) : String :=
  x.items.foldl (init := "") fun s item => s ++ match item.kind with
    | .negation => "-"
    | .flag .caseInsensitive => "i"
    | .flag .multiLine => "m"
    | .flag .dotMatchesNewLine => "s"
    | .flag .swapGreed => "U"
    | .flag .unicode => "u"
    | .flag .crlf => "R"
    | .flag .ignoreWhitespace => "x"

def fmtSetFlags (x : SetFlags) : String := "(?" ++ fmtFlags x.flags ++ ")"

def fmtGroupPre (x : Group) : String :=
  match x.kind with
  | .captureIndex _ => "("
  | .captureName startsWithP name => (if startsWithP then "(?P<" else "(?<") ++ name.name ++ ">"
  | .nonCapturing fl => "(?" ++ fmtFlags fl ++ ":"

def fmtClassBracketedPre (x : ClassBracketed) : String := if x.negated then "[^" else "["

def fmtClassSetBinaryOpKind : ClassSetBinaryOpKind → String
  | .intersection => "&&"
  | .difference => "--"
  | .symmetricDifference => "~~"

def fmtClassPerl (x : ClassPerl) : String :=
  match x.kind, x.negated with
  | .digit, true => "\\D"
  | .digit, false => "\\d"
  | .space, true => "\\S"
  | .space, false => "\\s"
  | .word, true => "\\W"
  | .word, false => "\\w"

def fmtClassAscii (x : ClassAscii) : String :=
  let name := match x.kind with
    | .alnum => "alnum" | .alpha => "alpha" | .ascii => "ascii" | .blank => "blank"
    | .cntrl => "cntrl" | .digit => "digit" | .graph => "graph" | .lower => "lower"
    | .print => "print" | .punct => "punct" | .space => "space" | .upper => "upper"
    | .word => "word" | .xdigit => "xdigit"
  "[:" ++ (if x.negated then "^" else "") ++ name ++ ":]"

def fmtClassUnicode (x : ClassUnicode) : String :=
  (if x.negated then "\\P" else "\\p") ++ match x.kind with
    | .oneLetter c => c.toString
    | .named name => "{" ++ name ++ "}"
    | .namedValue .equal name value => "{" ++ name ++ "=" ++ value ++ "}"
    | .namedValue .colon name value => "{" ++ name ++ ":" ++ value ++ "}"
    | .namedValue .notEqual name value => "{" ++ name ++ "!=" ++ value ++ "}"

mutual
def printClassSet : ClassSet → String
  | .item item => printClassItem item
  | .binaryOp ⟨_, kind, lhs, rhs⟩ =>
    printClassSet lhs ++ fmtClassSetBinaryOpKind kind ++ printClassSet rhs

def printClassItem : ClassSetItem → String
  | .empty _ => ""
  | .literal x => fmtLiteral x
  | .range x => fmtLiteral x.start ++ "-" ++ fmtLiteral x.end
  | .ascii x => fmtClassAscii x
  | .unicode x => fmtClassUnicode x
  | .perl x => fmtClassPerl x
  | .bracketed x@⟨_, _, kind⟩ => fmtClassBracketedPre x ++ printClassSet kind ++ "]"
  | .union ⟨_, items⟩ => items.foldl (init := "") fun s i => s ++ printClassItem i
end

/-- `Printer::print`: the pattern string of `ast`. -/
def print : Ast → String
  | .empty _ => ""
  | .flags x => fmtSetFlags x
  | .literal x => fmtLiteral x
  | .dot _ => "."
  | .assertion x => fmtAssertion x
  | .classPerl x => fmtClassPerl x
  | .classUnicode x => fmtClassUnicode x
  | .classBracketed x@⟨_, _, kind⟩ => fmtClassBracketedPre x ++ printClassSet kind ++ "]"
  | .repetition x@⟨_, _, _, ast⟩ => print ast ++ fmtRepetition x
  | .group x@⟨_, _, ast⟩ => fmtGroupPre x ++ print ast ++ ")"
  | .alternation ⟨_, asts⟩ => "|".intercalate (asts.map print).toList
  | .concat ⟨_, asts⟩ => asts.foldl (init := "") fun s a => s ++ print a

end Ast.Print

instance : ToString Ast := ⟨Ast.Print.print⟩

end Leangrep.RegexSyntax
