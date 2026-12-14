import CODE.Leangrep.RegexSyntax.Ast
import CODE.Leangrep.RegexSyntax.Hir

/-!
Port of `regex-syntax-0.8.11/src/error.rs`: the error of the combined parser (`Parser` in
`parser.rs`), which is either an AST error or an HIR error, and `Formatter`, which prints it as
the pattern with `^` under the error's spans and the error's message (A-94: rg's text, where the
port first printed only the message).

Deliberate differences from Rust: `Formatter` is the function `format`, called with the pieces
`Formatter::from` takes from each error; `Spans` keeps its name and fields.
-/
namespace Leangrep.RegexSyntax

/-- An error from parsing a pattern into an HIR. -/
inductive Error where
  /-- From concrete syntax to AST. -/
  | parse (err : Ast.Error)
  /-- From AST to HIR. -/
  | translate (err : Hir.Error)
  deriving BEq, Repr, Inhabited

namespace Error

/-- `str::lines`: the pattern split at `\n`, without a `\r` before it, and with no empty last line
after a final `\n`. -/
def lines (s : String) : List String :=
  if s.isEmpty then [] else
  let ls := s.splitOn "\n"
  let ls := if s.endsWith "\n" then ls.dropLast else ls
  ls.map fun l => if l.endsWith "\r" then String.ofList l.toList.dropLast else l

/-- `Ord for ast::Span`: by start, then end (each `Position` by its offset). -/
def spanLt (a b : Ast.Span) : Bool :=
  a.start.offset < b.start.offset || (a.start.offset == b.start.offset && a.end.offset < b.end.offset)

/-- `Spans`: the error's one-line spans, by line, and the ones over several lines. -/
structure Spans where
  pattern : String
  lineNumberWidth : Nat
  byLine : Array (Array Ast.Span)
  multiLine : Array Ast.Span

namespace Spans

/-- `Spans::add`. -/
def add (self : Spans) (span : Ast.Span) : Spans :=
  if span.isOneLine then
    { self with byLine := self.byLine.modify (span.start.line - 1) fun l => (l.push span).insertionSort spanLt }
  else
    { self with multiLine := (self.multiLine.push span).insertionSort spanLt }

/-- `Spans::from_formatter`. -/
def new (pattern : String) (span : Ast.Span) (aux : Option Ast.Span) : Spans :=
  let lineCount := (lines pattern).length + (if pattern.endsWith "\n" then 1 else 0)
  let lineNumberWidth := if lineCount ≤ 1 then 0 else (toString lineCount).length
  let spans : Spans := { pattern, lineNumberWidth, byLine := Array.replicate lineCount #[], multiLine := #[] }
  let spans := spans.add span
  match aux with
  | some a => spans.add a
  | none => spans

/-- `Spans::line_number_padding`. -/
def lineNumberPadding (self : Spans) : Nat :=
  if self.lineNumberWidth == 0 then 4 else 2 + self.lineNumberWidth

/-- `Spans::left_pad_line_number`. -/
def leftPadLineNumber (self : Spans) (n : Nat) : String :=
  let n := toString n
  String.ofList (List.replicate (self.lineNumberWidth - n.length) ' ') ++ n

/-- `Spans::notate_line`: the `^` line under line `i`, if a span is on it. -/
def notateLine (self : Spans) (i : Nat) : Option String := Id.run do
  let spans := self.byLine[i]?.getD #[]
  if spans.isEmpty then return none
  let mut notes := String.ofList (List.replicate self.lineNumberPadding ' ')
  let mut pos := 0
  for span in spans do
    let gap := span.start.column - 1 - pos
    notes := notes ++ String.ofList (List.replicate gap ' ')
    pos := pos + gap
    let noteLen := max 1 (span.end.column - span.start.column)
    notes := notes ++ String.ofList (List.replicate noteLen '^')
    pos := pos + noteLen
  return some notes

/-- `Spans::notate`: each line of the pattern, numbered when there are several, each followed by
its `^` line. -/
def notate (self : Spans) : String := Id.run do
  let mut notated := ""
  for (line, i) in (lines self.pattern).zipIdx do
    notated := notated ++ (if self.lineNumberWidth > 0 then self.leftPadLineNumber (i + 1) ++ ": " else "    ")
    notated := notated ++ line ++ "\n"
    if let some notes := self.notateLine i then notated := notated ++ notes ++ "\n"
  return notated

end Spans

/-- `Display for Formatter`: `regex parse error:`, the notated pattern (between two lines of `~`
when it has several lines, then the spans over several lines), and `error: <message>`. -/
def format (pattern err : String) (span : Ast.Span) (aux : Option Ast.Span) : String :=
  let spans := Spans.new pattern span aux
  if pattern.contains '\n' then
    let divider := String.ofList (List.replicate 79 '~')
    let notes := spans.multiLine.toList.map fun s =>
      s!"on line {s.start.line} (column {s.start.column}) through line {s.end.line} (column {s.end.column - 1})"
    s!"regex parse error:\n{divider}\n{spans.notate}{divider}\n"
      ++ (if notes.isEmpty then "" else "\n".intercalate notes ++ "\n") ++ s!"error: {err}"
  else
    s!"regex parse error:\n{spans.notate}error: {err}"

/-- `Display for Error`: each kind through `Formatter`, as `Formatter::from` builds it. -/
def toString : Error → String
  | .parse err => format err.pattern (ToString.toString err.kind) err.span err.auxiliarySpan
  | .translate err => format err.pattern (ToString.toString err.kind) err.span none

instance : ToString Error := ⟨Error.toString⟩

end Error

end Leangrep.RegexSyntax
