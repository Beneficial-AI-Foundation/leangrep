/-!
Port of the types of `regex-syntax-0.8.11/src/ast/mod.rs`: the abstract syntax of a regex,
with spans, and the AST error type with its messages.

Names: the AST type is `Leangrep.RegexSyntax.Ast`, and the other types of Rust's `ast` module
live in its namespace (`Ast.Span`, `Ast.Literal`, `Ast.Error`, ...). Rust's constructor
functions `Ast::literal(e)` etc. are the inductive's constructors `Ast.literal e`.

Deliberate differences from Rust:
- No `Box`: Lean values are already shared references. The recursive types form one mutual
  block.
- `u32` fields are `UInt32`, `usize` fields are `Nat`.
- `Flags.addItem` returns the updated flags with the result instead of mutating.
- Not ported: the `Drop` impls and `arbitrary` support (Rust memory and fuzzing plumbing).
-/
namespace Leangrep.RegexSyntax

/-- A single position in a regex: byte offset, line (from 1) and column (from 1). Positions
are ordered by offset only, as in Rust; equality compares all three fields. -/
structure Ast.Position where
  offset : Nat
  line : Nat
  column : Nat
  deriving BEq, Repr, Inhabited

namespace Ast.Position

def new (offset line column : Nat) : Position := { offset, line, column }

instance : Ord Position := ⟨fun a b => compare a.offset b.offset⟩
instance : LT Position := ltOfOrd
instance : LE Position := leOfOrd

end Ast.Position

/-- The position information of an AST item: absolute byte offsets into the pattern.
Ordered by start, then end. -/
structure Ast.Span where
  start : Position
  «end» : Position
  deriving BEq, Repr, Inhabited

namespace Ast.Span

def new (start «end» : Position) : Span := { start, «end» }

/-- A span that starts and ends at `pos`. -/
def splat (pos : Position) : Span := new pos pos

def withStart (self : Span) (pos : Position) : Span := { self with start := pos }
def withEnd (self : Span) (pos : Position) : Span := { self with «end» := pos }

/-- Does this span occur on a single line? -/
def isOneLine (self : Span) : Bool := self.start.line == self.end.line

/-- Does this span point to a single position? -/
def isEmpty (self : Span) : Bool := self.start.offset == self.end.offset

instance : Ord Span := ⟨fun a b => (compare a.start b.start).then (compare a.end b.end)⟩
instance : LT Span := ltOfOrd
instance : LE Span := leOfOrd

end Ast.Span

/-- The type of an error that occurred while building an AST. -/
inductive Ast.ErrorKind where
  | captureLimitExceeded
  | classEscapeInvalid
  | classRangeInvalid
  | classRangeLiteral
  | classUnclosed
  | decimalEmpty
  | decimalInvalid
  | escapeHexEmpty
  | escapeHexInvalid
  | escapeHexInvalidDigit
  | escapeUnexpectedEof
  | escapeUnrecognized
  | flagDanglingNegation
  | flagDuplicate (original : Span)
  | flagRepeatedNegation (original : Span)
  | flagUnexpectedEof
  | flagUnrecognized
  | groupNameDuplicate (original : Span)
  | groupNameEmpty
  | groupNameInvalid
  | groupNameUnexpectedEof
  | groupUnclosed
  | groupUnopened
  | nestLimitExceeded (limit : UInt32)
  | repetitionCountInvalid
  | repetitionCountDecimalEmpty
  | repetitionCountUnclosed
  | repetitionMissing
  | specialWordBoundaryUnclosed
  | specialWordBoundaryUnrecognized
  | specialWordOrRepetitionUnexpectedEof
  | unicodeClassInvalid
  | unsupportedBackreference
  | unsupportedLookAround
  deriving BEq, Repr, Inhabited

/-- Rust's `Display for ErrorKind`. -/
def Ast.ErrorKind.toString : ErrorKind → String
  | .captureLimitExceeded =>
    s!"exceeded the maximum number of capturing groups ({UInt32.size - 1})"
  | .classEscapeInvalid => "invalid escape sequence found in character class"
  | .classRangeInvalid => "invalid character class range, the start must be <= the end"
  | .classRangeLiteral => "invalid range boundary, must be a literal"
  | .classUnclosed => "unclosed character class"
  | .decimalEmpty => "decimal literal empty"
  | .decimalInvalid => "decimal literal invalid"
  | .escapeHexEmpty => "hexadecimal literal empty"
  | .escapeHexInvalid => "hexadecimal literal is not a Unicode scalar value"
  | .escapeHexInvalidDigit => "invalid hexadecimal digit"
  | .escapeUnexpectedEof => "incomplete escape sequence, reached end of pattern prematurely"
  | .escapeUnrecognized => "unrecognized escape sequence"
  | .flagDanglingNegation => "dangling flag negation operator"
  | .flagDuplicate _ => "duplicate flag"
  | .flagRepeatedNegation _ => "flag negation operator repeated"
  | .flagUnexpectedEof => "expected flag but got end of regex"
  | .flagUnrecognized => "unrecognized flag"
  | .groupNameDuplicate _ => "duplicate capture group name"
  | .groupNameEmpty => "empty capture group name"
  | .groupNameInvalid => "invalid capture group character"
  | .groupNameUnexpectedEof => "unclosed capture group name"
  | .groupUnclosed => "unclosed group"
  | .groupUnopened => "unopened group"
  | .nestLimitExceeded limit =>
    s!"exceed the maximum number of nested parentheses/brackets ({limit})"
  | .repetitionCountInvalid => "invalid repetition count range, the start must be <= the end"
  | .repetitionCountDecimalEmpty => "repetition quantifier expects a valid decimal"
  | .repetitionCountUnclosed => "unclosed counted repetition"
  | .repetitionMissing => "repetition operator missing expression"
  | .specialWordBoundaryUnclosed =>
    "special word boundary assertion is either unclosed or contains an invalid character"
  | .specialWordBoundaryUnrecognized =>
    "unrecognized special word boundary assertion, valid choices are: start, end, \
    start-half or end-half"
  | .specialWordOrRepetitionUnexpectedEof =>
    "found either the beginning of a special word boundary or a bounded repetition on a \\b \
    with an opening brace, but no closing brace"
  | .unicodeClassInvalid => "invalid Unicode character class"
  | .unsupportedBackreference => "backreferences are not supported"
  | .unsupportedLookAround =>
    "look-around, including look-ahead and look-behind, is not supported"

instance : ToString Ast.ErrorKind := ⟨Ast.ErrorKind.toString⟩

/-- An error from parsing a pattern into an AST. -/
structure Ast.Error where
  kind : ErrorKind
  /-- The pattern the error came from; every span indexes into it. -/
  pattern : String
  span : Span
  deriving BEq, Repr, Inhabited

/-- The second location some errors point to: the original of a duplicate. -/
def Ast.Error.auxiliarySpan (self : Error) : Option Span :=
  match self.kind with
  | .flagDuplicate original | .flagRepeatedNegation original
  | .groupNameDuplicate original => some original
  | _ => none

/-- A comment, found only under the `x` flag. `comment` excludes the `#` and the `\n`. -/
structure Ast.Comment where
  span : Span
  comment : String
  deriving BEq, Repr, Inhabited

/-! ### Leaf types -/

/-- A special escape: `\a \f \t \n \r \v`, and `\ ` (only in verbose mode). -/
inductive Ast.SpecialLiteralKind where
  | bell | formFeed | tab | lineFeed | carriageReturn | verticalTab | space
  deriving BEq, Repr, Inhabited

/-- `\x`, `\u` or `\U`. They differ only in the digit count without braces. -/
inductive Ast.HexLiteralKind where
  | x | unicodeShort | unicodeLong
  deriving BEq, Repr, Inhabited

/-- The number of digits the form needs when written without braces. -/
def Ast.HexLiteralKind.digits : HexLiteralKind → UInt32
  | .x => 2
  | .unicodeShort => 4
  | .unicodeLong => 8

/-- How a literal was written. -/
inductive Ast.LiteralKind where
  /-- `a` or `☃` -/
  | verbatim
  /-- An escaped meta character, `\*` -/
  | «meta»
  /-- An unnecessary escape, `\%` -/
  | superfluous
  /-- `\141` -/
  | octal
  /-- `\x61`, `a`, `\U00000061` -/
  | hexFixed (kind : HexLiteralKind)
  /-- `\x{61}` and the like -/
  | hexBrace (kind : HexLiteralKind)
  /-- `\n` and the like -/
  | special (kind : SpecialLiteralKind)
  deriving BEq, Repr, Inhabited

/-- A single literal character. -/
structure Ast.Literal where
  span : Span
  kind : LiteralKind
  c : Char
  deriving BEq, Repr, Inhabited

/-- The byte value of a literal written as a `\x` hex escape below 256. -/
def Ast.Literal.byte (self : Literal) : Option UInt8 :=
  match self.kind with
  | .hexFixed .x => if self.c.toNat < 256 then some self.c.toUInt8 else none
  | _ => none

inductive Ast.ClassPerlKind where
  | digit | space | word
  deriving BEq, Repr, Inhabited

/-- `\d \s \w`, or negated `\D \S \W`. -/
structure Ast.ClassPerl where
  span : Span
  kind : ClassPerlKind
  negated : Bool
  deriving BEq, Repr, Inhabited

inductive Ast.ClassAsciiKind where
  | alnum | alpha | ascii | blank | cntrl | digit | graph | lower | print | punct | space
  | upper | word | xdigit
  deriving BEq, Repr, Inhabited

/-- The kind with this lowercase name, as in `[:alnum:]`. -/
def Ast.ClassAsciiKind.fromName : String → Option ClassAsciiKind
  | "alnum" => some .alnum
  | "alpha" => some .alpha
  | "ascii" => some .ascii
  | "blank" => some .blank
  | "cntrl" => some .cntrl
  | "digit" => some .digit
  | "graph" => some .graph
  | "lower" => some .lower
  | "print" => some .print
  | "punct" => some .punct
  | "space" => some .space
  | "upper" => some .upper
  | "word" => some .word
  | "xdigit" => some .xdigit
  | _ => none

/-- `[:alpha:]`, or negated `[:^alpha:]`. -/
structure Ast.ClassAscii where
  span : Span
  kind : ClassAsciiKind
  negated : Bool
  deriving BEq, Repr, Inhabited

/-- `=`, `:` or `!=` in `\p{name=value}`. -/
inductive Ast.ClassUnicodeOpKind where
  | equal | colon | notEqual
  deriving BEq, Repr, Inhabited

def Ast.ClassUnicodeOpKind.isEqual : ClassUnicodeOpKind → Bool
  | .equal | .colon => true
  | .notEqual => false

inductive Ast.ClassUnicodeKind where
  /-- `\pN` -/
  | oneLetter (c : Char)
  /-- `\p{Greek}`; the name may be empty -/
  | named (name : String)
  /-- `\p{sc=Greek}`; name and value may be empty -/
  | namedValue (op : ClassUnicodeOpKind) (name : String) (value : String)
  deriving BEq, Repr, Inhabited

/-- `\pL`, `\p{Greek}`; `negated` means it was written `\P`. -/
structure Ast.ClassUnicode where
  span : Span
  negated : Bool
  kind : ClassUnicodeKind
  deriving BEq, Repr, Inhabited

/-- Is the class negated, counting a `!=` op? (`\P{scx!=Katakana}` is not.) -/
def Ast.ClassUnicode.isNegated (self : ClassUnicode) : Bool :=
  match self.kind with
  | .namedValue .notEqual .. => !self.negated
  | _ => self.negated

/-- `a-z` inside a bracketed class. -/
structure Ast.ClassSetRange where
  span : Span
  start : Literal
  «end» : Literal
  deriving BEq, Repr, Inhabited

/-- A range is invalid only when its start is greater than its end. -/
def Ast.ClassSetRange.isValid (self : ClassSetRange) : Bool := self.start.c ≤ self.end.c

/-- `&&`, `--` or `~~`. -/
inductive Ast.ClassSetBinaryOpKind where
  | intersection | difference | symmetricDifference
  deriving BEq, Repr, Inhabited

inductive Ast.AssertionKind where
  /-- `^` -/ | startLine
  /-- `$` -/ | endLine
  /-- `\A` -/ | startText
  /-- `\z` -/ | endText
  /-- `\b` -/ | wordBoundary
  /-- `\B` -/ | notWordBoundary
  /-- `\b{start}` -/ | wordBoundaryStart
  /-- `\b{end}` -/ | wordBoundaryEnd
  /-- `\<` -/ | wordBoundaryStartAngle
  /-- `\>` -/ | wordBoundaryEndAngle
  /-- `\b{start-half}` -/ | wordBoundaryStartHalf
  /-- `\b{end-half}` -/ | wordBoundaryEndHalf
  deriving BEq, Repr, Inhabited

structure Ast.Assertion where
  span : Span
  kind : AssertionKind
  deriving BEq, Repr, Inhabited

inductive Ast.RepetitionRange where
  /-- `{m}` -/ | exactly (m : UInt32)
  /-- `{m,}` -/ | atLeast (m : UInt32)
  /-- `{m,n}` -/ | bounded (m n : UInt32)
  deriving BEq, Repr, Inhabited

/-- A range is invalid only when it is bounded and its start is greater than its end. -/
def Ast.RepetitionRange.isValid : RepetitionRange → Bool
  | .bounded s e => s ≤ e
  | _ => true

inductive Ast.RepetitionKind where
  /-- `?` -/ | zeroOrOne
  /-- `*` -/ | zeroOrMore
  /-- `+` -/ | oneOrMore
  /-- `{m,n}` -/ | range (r : RepetitionRange)
  deriving BEq, Repr, Inhabited

/-- The operator itself, with its span (`+`, `*?`, `{m,n}`). -/
structure Ast.RepetitionOp where
  span : Span
  kind : RepetitionKind
  deriving BEq, Repr, Inhabited

/-- A capture name: the `foo` of `(?P<foo>expr)`, with its capture index. -/
structure Ast.CaptureName where
  span : Span
  name : String
  index : UInt32
  deriving BEq, Repr, Inhabited

inductive Ast.Flag where
  /-- `i` -/ | caseInsensitive
  /-- `m` -/ | multiLine
  /-- `s` -/ | dotMatchesNewLine
  /-- `U` -/ | swapGreed
  /-- `u` -/ | unicode
  /-- `R` -/ | crlf
  /-- `x` -/ | ignoreWhitespace
  deriving BEq, Repr, Inhabited

inductive Ast.FlagsItemKind where
  /-- `-`: negates every later flag in the group -/
  | negation
  | flag (f : Flag)
  deriving BEq, Repr, Inhabited

def Ast.FlagsItemKind.isNegation : FlagsItemKind → Bool
  | .negation => true
  | .flag _ => false

structure Ast.FlagsItem where
  span : Span
  kind : FlagsItemKind
  deriving BEq, Repr, Inhabited

/-- A sequence of flags such as `is-u`. -/
structure Ast.Flags where
  span : Span
  items : Array FlagsItem
  deriving BEq, Repr, Inhabited

/-- Add `item` unless an item of the same kind is present; then return that item's index
(Rust returns `Some(i)` and leaves the flags unchanged). -/
def Ast.Flags.addItem (self : Flags) (item : FlagsItem) : Flags × Option Nat :=
  match self.items.findIdx? (·.kind == item.kind) with
  | some i => (self, some i)
  | none => ({ self with items := self.items.push item }, none)

/-- `some true` if `flag` is set, `some false` if it is set after a negation, else `none`. -/
def Ast.Flags.flagState (self : Flags) (flag : Flag) : Option Bool := Id.run do
  let mut negated := false
  for x in self.items do
    match x.kind with
    | .negation => negated := true
    | .flag f => if f == flag then return some !negated
  return none

/-- A flags-only group such as `(?is)`; the span includes the parentheses. -/
structure Ast.SetFlags where
  span : Span
  flags : Flags
  deriving BEq, Repr, Inhabited

inductive Ast.GroupKind where
  /-- `(a)` -/
  | captureIndex (index : UInt32)
  /-- `(?<name>a)`, or `(?P<name>a)` when `startsWithP` -/
  | captureName (startsWithP : Bool) (name : CaptureName)
  /-- `(?:a)` and `(?i:a)` -/
  | nonCapturing (flags : Flags)
  deriving BEq, Repr, Inhabited

/-! ### The recursive types -/

open Ast in
mutual

/-- An abstract syntax tree for a single regular expression. -/
inductive Ast where
  /-- The empty regex, which matches everything. -/
  | empty (span : Span)
  /-- A set of flags, `(?is)`. -/
  | flags (x : SetFlags)
  | literal (x : Literal)
  /-- The "any character" class. -/
  | dot (span : Span)
  | assertion (x : Assertion)
  /-- `\pL`, `\p{Greek}` -/
  | classUnicode (x : ClassUnicode)
  /-- `\d`, `\W` -/
  | classPerl (x : ClassPerl)
  /-- `[a-zA-Z\pL]` -/
  | classBracketed (x : Ast.ClassBracketed)
  | repetition (x : Ast.Repetition)
  | group (x : Ast.Group)
  | alternation (x : Ast.Alternation)
  | concat (x : Ast.Concat)
  deriving BEq, Repr

structure Ast.Alternation where
  span : Span
  asts : Array Ast
  deriving BEq, Repr

structure Ast.Concat where
  span : Span
  asts : Array Ast
  deriving BEq, Repr

/-- A repetition operator applied to an expression. -/
structure Ast.Repetition where
  span : Span
  op : RepetitionOp
  greedy : Bool
  ast : Ast
  deriving BEq, Repr

/-- A group with a sub-expression: `(a)`, `(?P<name>a)`, `(?:a)`, `(?is:a)`. Flags-only
groups are `Ast.flags`. -/
structure Ast.Group where
  span : Span
  kind : GroupKind
  ast : Ast
  deriving BEq, Repr

/-- `[a-z0-9]`, or negated `[^a-z0-9]`. -/
structure Ast.ClassBracketed where
  span : Span
  negated : Bool
  kind : Ast.ClassSet
  deriving BEq, Repr

/-- The inside of a bracketed class: a union of items, or a tree of set operations. -/
inductive Ast.ClassSet where
  | item (x : Ast.ClassSetItem)
  | binaryOp (x : Ast.ClassSetBinaryOp)
  deriving BEq, Repr

inductive Ast.ClassSetItem where
  /-- Only appears as an operand of a binary operator, as in `[&&]`. -/
  | empty (span : Span)
  | literal (x : Literal)
  | range (x : ClassSetRange)
  /-- `[:alnum:]` -/
  | ascii (x : ClassAscii)
  | unicode (x : ClassUnicode)
  | perl (x : ClassPerl)
  | bracketed (x : Ast.ClassBracketed)
  | union (x : Ast.ClassSetUnion)
  deriving BEq, Repr

structure Ast.ClassSetUnion where
  /-- The span of the items, the `a-z0-9` of `[^a-z0-9]`. -/
  span : Span
  items : Array Ast.ClassSetItem
  deriving BEq, Repr

structure Ast.ClassSetBinaryOp where
  span : Span
  kind : ClassSetBinaryOpKind
  lhs : Ast.ClassSet
  rhs : Ast.ClassSet
  deriving BEq, Repr

end

instance : Inhabited Ast := ⟨.empty default⟩
instance : Inhabited Ast.ClassSetItem := ⟨.empty default⟩
instance : Inhabited Ast.ClassSet := ⟨.item default⟩
instance : Inhabited Ast.ClassSetUnion := ⟨{ span := default, items := #[] }⟩
instance : Inhabited Ast.ClassBracketed := ⟨{ span := default, negated := false, kind := default }⟩

namespace Ast

/-- The span of this AST. -/
def span : Ast → Span
  | .empty span | .dot span => span
  | .flags x => x.span
  | .literal x => x.span
  | .assertion x => x.span
  | .classUnicode x => x.span
  | .classPerl x => x.span
  | .classBracketed x => x.span
  | .repetition x => x.span
  | .group x => x.span
  | .alternation x => x.span
  | .concat x => x.span

def isEmpty : Ast → Bool
  | .empty _ => true
  | _ => false

/-- Does this AST have sub-expressions (possibly empty)? -/
def hasSubexprs : Ast → Bool
  | .empty _ | .flags _ | .literal _ | .dot _ | .assertion _ | .classUnicode _
  | .classPerl _ => false
  | .classBracketed _ | .repetition _ | .group _ | .alternation _ | .concat _ => true

/-- No alternates is the empty AST, one is that AST, more is an alternation. -/
def Alternation.intoAst (self : Alternation) : Ast :=
  match self.asts with
  | #[] => .empty self.span
  | #[a] => a
  | _ => .alternation self

/-- No items is the empty AST, one is that AST, more is a concatenation. -/
def Concat.intoAst (self : Concat) : Ast :=
  match self.asts with
  | #[] => .empty self.span
  | #[a] => a
  | _ => .concat self

def ClassSetItem.span : ClassSetItem → Span
  | .empty span => span
  | .literal x => x.span
  | .range x => x.span
  | .ascii x => x.span
  | .perl x => x.span
  | .unicode x => x.span
  | .bracketed x => x.span
  | .union x => x.span

def ClassSet.union (ast : ClassSetUnion) : ClassSet := .item (.union ast)

def ClassSet.span : ClassSet → Span
  | .item x => x.span
  | .binaryOp x => x.span

def ClassSet.isEmpty : ClassSet → Bool
  | .item (.empty _) => true
  | _ => false

/-- Append an item, extending the union's span to cover it. -/
def ClassSetUnion.push (self : ClassSetUnion) (item : ClassSetItem) : ClassSetUnion :=
  let span := if self.items.isEmpty then self.span.withStart item.span.start else self.span
  { span := span.withEnd item.span.end, items := self.items.push item }

/-- No items is an empty item, one is that item, more is a union. -/
def ClassSetUnion.intoItem (self : ClassSetUnion) : ClassSetItem :=
  match self.items with
  | #[] => .empty self.span
  | #[x] => x
  | _ => .union self

/-- The flags of a non-capturing group. -/
def Group.flags (self : Group) : Option Flags :=
  match self.kind with
  | .nonCapturing flags => some flags
  | _ => none

def Group.isCapturing (self : Group) : Bool :=
  match self.kind with
  | .captureIndex _ | .captureName .. => true
  | .nonCapturing _ => false

def Group.captureIndex (self : Group) : Option UInt32 :=
  match self.kind with
  | .captureIndex i => some i
  | .captureName _ name => some name.index
  | .nonCapturing _ => none

end Ast

/-- An AST together with the comments found while parsing it. -/
structure Ast.WithComments where
  ast : Ast
  comments : Array Comment
  deriving BEq, Repr

end Leangrep.RegexSyntax
