import CODE.Leangrep.RegexSyntax.Api
import CODE.Leangrep.RegexSyntax.UnicodeTables
import CODE.Leangrep.Bstr.Utf8

/-!
Port of `regex-syntax-0.8.11/src/ast/parse.rs`: the parser from a pattern string to an `Ast`.

The whole parser (P2.2 to P2.4): the parser state, every primitive (literals, every escape
form, `.`, `^`, `$`, `\A`, `\z`, the word boundaries), concatenation, alternation, groups,
flags, repetition, Perl, Unicode, ASCII and bracketed classes with nesting and set operators,
whitespace and comments under the `x` flag, and the nest limit.

Deliberate differences from Rust:
- Rust's `Parser` keeps its state in `Cell`s and `ParserI` borrows it with the pattern. Here
  `ParserI` is a monad: the configuration and the pattern are read-only (`Env`), the fields
  that change are the state (`Parser`), and errors are `Except Ast.Error`.
- `ParserBuilder` is `ParserConfig` (`Api.lean`), passed to `parse` with the pattern. A fresh
  state per call replaces `reset`.
- No scratch buffer: names and digits are collected in local strings.
- Functions come after the functions they call (Lean needs a definition before its use), so
  the order is not Rust's within a group of related functions.
- `is_meta_character` and `is_escapeable_character` of `lib.rs` are here, not in the crate
  root, because the crate root (P2.12) will import this module.
- Rust's `char::is_alphabetic`, `is_alphanumeric` and `is_whitespace` (the Rust standard
  library's Unicode tables) are computed from regex-syntax's Unicode 16.0 tables; they can
  differ only on characters added in a later Unicode version (D-023: rg accepts U+A7CE in a
  capture name, this parser does not).
  P12.9: `isAlphabetic` and `isAlphanumeric` answer ASCII directly, as the standard library
  does, and reach the tables only above 0x7F (same answers; suite `syntax-unicode`).
- Capture names are kept in order of appearance and searched linearly, not by binary search.
- `NestLimiter` is a direct recursion instead of the heap-based visitor; the limit bounds the
  depth, and the pre-order is the visitor's, so the same node is reported.
- `push_class_open` comes after `parse_set_class_open`, which it calls, so it is in the
  bracketed-class section, not with the other class-stack functions.
- `parse_decimal` returns its `Result` as a value (`ParserI (Except ..)`) instead of throwing,
  because `parse_counted_repetition` holds the error back while the parser moves on; a
  `tryCatch` would roll the position back.
-/
namespace Leangrep.RegexSyntax

/-- `lib.rs` `is_meta_character`: the characters that must be escaped to match literally. -/
def isMetaCharacter (c : Char) : Bool :=
  match c with
  | '\\' | '.' | '+' | '*' | '?' | '(' | ')' | '|' | '[' | ']' | '{' | '}' | '^' | '$'
  | '#' | '&' | '-' | '~' => true
  | _ => false

/-- `lib.rs` `is_escapeable_character`: meta characters, and ASCII characters other than
letters, digits, `<` and `>`. -/
def isEscapeableCharacter (c : Char) : Bool :=
  if isMetaCharacter c then true
  else if c.toNat ≥ 128 then false
  else !(c.isAlphanum || c == '<' || c == '>')

namespace Ast.Parse
open Ast

/-- Rust's `char::is_alphabetic`: ASCII letters, or above 0x7F the `Alphabetic` property (the
standard library's own ASCII path, so ASCII never decodes a table). -/
def isAlphabetic (c : Char) : Bool :=
  if c.val < 0x80 then c.isAlpha else UnicodeTables.contains UnicodeTables.alphabetic.get c

/-- Rust's `char::is_alphanumeric`: alphabetic, or numeric (ASCII digits, or above 0x7F the
general category `N`). -/
def isAlphanumeric (c : Char) : Bool :=
  if c.val < 0x80 then c.isAlphanum
  else isAlphabetic c || UnicodeTables.contains UnicodeTables.number.get c

/-- Rust's `char::is_whitespace`: the `White_Space` property. -/
def isWhitespace (c : Char) : Bool := UnicodeTables.contains UnicodeTables.whiteSpace.get c

/-- An expression with no sub-expressions, as the parser produces it before deciding where it
goes. ASCII classes are not primitives: they only occur inside a bracketed class. -/
inductive Primitive where
  | literal (x : Literal)
  | assertion (x : Assertion)
  | dot (span : Span)
  | perl (x : ClassPerl)
  | unicode (x : ClassUnicode)

def Primitive.span : Primitive → Span
  | .literal x => x.span
  | .assertion x => x.span
  | .dot span => span
  | .perl x => x.span
  | .unicode x => x.span

def Primitive.intoAst : Primitive → Ast
  | .literal x => .literal x
  | .assertion x => .assertion x
  | .dot span => .dot span
  | .perl x => .classPerl x
  | .unicode x => .classUnicode x

def isHex (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

/-- Whether `c` may occur in a capture group name; the first character must be alphabetic or
`_`. -/
def isCaptureChar (c : Char) (first : Bool) : Bool :=
  if first then c == '_' || isAlphabetic c
  else c == '_' || c == '.' || c == '[' || c == ']' || isAlphanumeric c

/-- A frame of the stack of open groups and alternations. -/
inductive GroupState where
  /-- An open group, the concatenation before it, and the `x` flag outside it. -/
  | group (concat : Concat) (group : Group) (ignoreWhitespace : Bool)
  /-- The branches of an alternation seen so far. -/
  | alternation (alt : Alternation)

/-- A frame of the stack of open bracketed classes and set operators. -/
inductive ClassState where
  /-- An open class (its `kind` is filled in when it closes), and the union of the
  enclosing class built before it. -/
  | «open» (union : ClassSetUnion) (set : ClassBracketed)
  /-- A set operator and its left operand. -/
  | op (kind : ClassSetBinaryOpKind) (lhs : ClassSet)

/-- The state that changes while parsing (the `Cell` fields of Rust's `Parser`). -/
structure Parser where
  pos : Position := ⟨0, 1, 1⟩
  captureIndex : UInt32 := 0
  /-- Whether the `x` flag is in effect. -/
  ignoreWhitespace : Bool
  comments : Array Comment := #[]
  stackGroup : Array GroupState := #[]
  stackClass : Array ClassState := #[]
  /-- Every capture name so far, to detect duplicates. -/
  captureNames : Array CaptureName := #[]

/-- What the parser reads and never changes. -/
structure Env where
  config : ParserConfig
  pattern : String
  /-- The pattern's UTF-8 bytes; offsets index into them. -/
  bytes : ByteArray

abbrev ParserI := ReaderT Env (StateT Parser (Except Ast.Error))

/-- An error at `span`, for the pattern being parsed. -/
def error (span : Span) (kind : ErrorKind) : ParserI Ast.Error :=
  return { kind, pattern := (← read).pattern, span }

/-- Stop parsing with an error (Rust's `return Err(self.error(span, kind))`). -/
def fail (span : Span) (kind : ErrorKind) : ParserI α := do
  throw (← error span kind)

def pos : ParserI Position := return (← get).pos

def offset : ParserI Nat := return (← get).pos.offset

/-- The next capture index. The span is the opening parenthesis, for the error. -/
def nextCaptureIndex (span : Span) : ParserI UInt32 := do
  let current := (← get).captureIndex
  if current == 0xFFFFFFFF then fail span .captureLimitExceeded
  let i := current + 1
  modify fun p => { p with captureIndex := i }
  return i

/-- Record a capture name, or fail if it is already used. -/
def addCaptureName (cap : CaptureName) : ParserI Unit := do
  -- ponytail: linear search, quadratic in the number of names; a sorted array if it matters.
  match (← get).captureNames.find? (·.name == cap.name) with
  | some original => fail cap.span (.groupNameDuplicate original.span)
  | none => modify fun p => { p with captureNames := p.captureNames.push cap }

def ignoreWhitespace : ParserI Bool := return (← get).ignoreWhitespace

/-- The character at byte offset `i`, which is a character boundary before the end. -/
def charAt (i : Nat) : ParserI Char := do
  match Bstr.Utf8.decode (← read).bytes i with
  | (some c, _) => return c
  | _ => return panic! s!"expected char at offset {i}" -- unreachable: callers check for EOF

/-- The character at the current position; not at the end of the pattern. -/
def char : ParserI Char := do charAt (← offset)

def isEof : ParserI Bool := return (← offset) == (← read).bytes.size

/-- The position after the character at `p`. -/
def advance (p : Position) (c : Char) : Position :=
  if c == '\n' then ⟨p.offset + c.utf8Size, p.line + 1, 1⟩
  else ⟨p.offset + c.utf8Size, p.line, p.column + 1⟩

/-- Move to the next character. False if that reaches the end of the pattern (or the parser
was already there). -/
def bump : ParserI Bool := do
  if (← isEof) then return false
  let next := advance (← pos) (← char)
  modify fun p => { p with pos := next }
  return !(← isEof)

/-- If the rest of the pattern starts with `pre`, move past it and return true. -/
def bumpIf (pre : String) : ParserI Bool := do
  let bytes := (← read).bytes
  let off ← offset
  let pre' := pre.toUTF8
  if bytes.extract off (off + pre'.size) == pre' then
    for _ in [0:pre.length] do discard bump
    return true
  return false

/-- At `?=`, `?!`, `?<=` or `?<!` just after an opening parenthesis: a look-around, which is
an error. Moves past the prefix if so. -/
def isLookaroundPrefix : ParserI Bool := do
  if (← bumpIf "?=") then return true
  if (← bumpIf "?!") then return true
  if (← bumpIf "?<=") then return true
  bumpIf "?<!"

/-- Under the `x` flag, skip whitespace and comments, recording the comments. Otherwise do
nothing. -/
def bumpSpace : ParserI Unit := do
  if !(← ignoreWhitespace) then return
  repeat
    if (← isEof) then break
    let c ← char
    if isWhitespace c then
      discard bump
    else if c == '#' then
      let start ← pos
      let mut commentText := ""
      discard bump
      repeat
        if (← isEof) then break
        let c ← char
        discard bump
        if c == '\n' then break
        commentText := commentText.push c
      let comment : Comment := { span := Span.new start (← pos), comment := commentText }
      modify fun p => { p with comments := p.comments.push comment }
    else
      break

/-- `bump`, then `bumpSpace`. True if not at the end of the pattern. -/
def bumpAndBumpSpace : ParserI Bool := do
  if !(← bump) then return false
  bumpSpace
  return !(← isEof)

/-- The character at byte offset `i`, or `none` at the end of the pattern. -/
def charAt? (i : Nat) : ParserI (Option Char) := do
  if i ≥ (← read).bytes.size then return none
  return some (← charAt i)

/-- The character after the current one, without moving. -/
def peek : ParserI (Option Char) := do
  if (← isEof) then return none
  charAt? ((← offset) + (← char).utf8Size)

/-- `peek`, skipping whitespace under the `x` flag. Ported as Rust has it: `\n` counts as
whitespace before it can end a comment, so after a `#` the next non-space character is
returned; and if only whitespace follows, the character after the current one is. -/
def peekSpace : ParserI (Option Char) := do
  if !(← ignoreWhitespace) then return ← peek
  if (← isEof) then return none
  let size := (← read).bytes.size
  let start := (← offset) + (← char).utf8Size
  let mut i := start
  let mut found := start
  let mut inComment := false
  while i < size do
    let c ← charAt i
    if isWhitespace c then
      pure ()
    else if !inComment && c == '#' then
      inComment := true
    else if inComment && c == '\n' then
      inComment := false
    else
      found := i
      break
    i := i + c.utf8Size
  charAt? found

/-- An empty span at the current position. -/
def span : ParserI Span := return Span.splat (← pos)

/-- The span of the current character. -/
def spanChar : ParserI Span := do
  let p ← pos
  return Span.new p (advance p (← char))

/-! ### Building the AST with the group stack -/

/-- Add a finished branch to the alternation on top of the stack, or push a new one. -/
def pushOrAddAlternation (concat : Concat) : ParserI Unit := do
  let p ← pos
  -- ponytail: the stack still references the alternation while a branch is pushed onto it,
  -- so the branch array is copied, quadratic in the branches of one alternation; take the
  -- top frame out of the state before updating it.
  modify fun st => match st.stackGroup.back? with
    | some (.alternation alts) =>
      let alts := { alts with asts := alts.asts.push concat.intoAst }
      { st with stackGroup := st.stackGroup.pop.push (.alternation alts) }
    | _ =>
      let alt := { span := Span.new concat.span.start p, asts := #[concat.intoAst] }
      { st with stackGroup := st.stackGroup.push (.alternation alt) }

/-- At `|`: end the branch `concat` and return the empty concatenation of the next one. -/
def pushAlternate (concat : Concat) : ParserI Concat := do
  pushOrAddAlternation { concat with span := concat.span.withEnd (← pos) }
  discard bump
  return { span := (← span), asts := #[] }

/-- At `)`: close the innermost group with `groupConcat` as its last branch, and return the
concatenation the group belongs to. -/
def popGroup (groupConcat : Concat) : ParserI Concat := do
  let stack := (← get).stackGroup
  let mut top := stack.back?
  let mut rest := stack.pop
  let mut alt : Option Alternation := none
  if let some (.alternation a) := top then
    alt := some a
    top := rest.back?
    rest := rest.pop
  let some (.group priorConcat g ignoreWs) := top
    | do let s ← spanChar; fail s .groupUnopened
  modify fun p => { p with stackGroup := rest, ignoreWhitespace := ignoreWs }
  let groupConcat := { groupConcat with span := groupConcat.span.withEnd (← pos) }
  discard bump
  let g := { g with span := g.span.withEnd (← pos) }
  let g := match alt with
    | some alt =>
      let alt := { alt with
        span := alt.span.withEnd groupConcat.span.end
        asts := alt.asts.push groupConcat.intoAst }
      { g with ast := alt.intoAst }
    | none => { g with ast := groupConcat.intoAst }
  return { priorConcat with asts := priorConcat.asts.push (.group g) }

/-- At the end of the pattern: finish the top-level expression. Fails if a group is open. -/
def popGroupEnd (concat : Concat) : ParserI Ast := do
  let p ← pos
  let concat := { concat with span := concat.span.withEnd p }
  let stack := (← get).stackGroup
  let ast ← match stack.back? with
    | none => pure concat.intoAst
    | some (.alternation alt) =>
      pure (.alternation { alt with span := alt.span.withEnd p, asts := alt.asts.push concat.intoAst })
    | some (.group _ g _) => fail g.span .groupUnclosed
  match stack.pop.back? with
  | none => return ast
  | some (.alternation _) =>
    return panic! "two alternations on the group stack" -- unreachable: never pushed twice
  | some (.group _ g _) => fail g.span .groupUnclosed

/-! ### Building a bracketed class with the class stack -/

/-- If an operator is on top of the class stack, pop it and return it applied to its left
operand and `rhs`; otherwise return `rhs`. -/
def popClassOp (rhs : ClassSet) : ParserI ClassSet := do
  let stack := (← get).stackClass
  match stack.back? with
  | some (.op kind lhs) =>
    modify fun p => { p with stackClass := stack.pop }
    return .binaryOp { span := Span.new lhs.span.start rhs.span.end, kind, lhs, rhs }
  | _ => return rhs

/-- At `]`: close the innermost class with `nestedUnion` as its last items. Returns the
enclosing class's union with the closed class added, or the closed class if it is the
outermost one. -/
def popClass (nestedUnion : ClassSetUnion) : ParserI (Sum ClassSetUnion ClassBracketed) := do
  let prevset ← popClassOp (.item nestedUnion.intoItem)
  let stack := (← get).stackClass
  match stack.back? with
  | some (.open union set) =>
    modify fun p => { p with stackClass := stack.pop }
    discard bump
    let set := { set with span := set.span.withEnd (← pos), kind := prevset }
    if stack.pop.isEmpty then return .inr set
    return .inl (union.push (.bracketed set))
  | _ =>
    -- A `[` started the class parser, and `popClassOp` removed any operator on top.
    return .inr (panic! "no open class on the class stack") -- unreachable: see above

/-- `ClassUnclosed` at the innermost open class. -/
def unclosedClassError : ParserI Ast.Error := do
  match (← get).stackClass.reverse.findSome? fun | .open _ set => some set | _ => none with
  | some set => error set.span .classUnclosed
  | none => return panic! "no open class" -- unreachable: called only inside a class

/-- At a set operator (already passed): `nextUnion` becomes its left operand, combined with
an operator still open to its left. Returns the empty union of the right operand. -/
def pushClassOp (nextKind : ClassSetBinaryOpKind) (nextUnion : ClassSetUnion) :
    ParserI ClassSetUnion := do
  let newLhs ← popClassOp (.item nextUnion.intoItem)
  modify fun p => { p with stackClass := p.stackClass.push (.op nextKind newLhs) }
  return { span := (← span), items := #[] }

/-! ### Repetition -/

/-- At the first place a digit may be: skip whitespace (always, not only under `x`), read
decimal digits, skip whitespace again. Rust returns a `Result` its caller may hold back; so
does this, with the parser left where it stopped either way. -/
def parseDecimal : ParserI (Except Ast.Error UInt32) := do
  let skipWs (step : ParserI Bool) : ParserI Unit := do
    repeat
      if (← isEof) then break
      if !isWhitespace (← char) then break
      discard step
  skipWs bump
  let start ← pos
  let mut digits := ""
  repeat
    if (← isEof) then break
    let c ← char
    if !('0' ≤ c && c ≤ '9') then break
    digits := digits.push c
    discard bumpAndBumpSpace
  let span := Span.new start (← pos)
  skipWs bumpAndBumpSpace
  if digits.isEmpty then return .error (← error span .decimalEmpty)
  -- `digits` holds ASCII digits only, so this is `u32::from_str_radix(digits, 10)`.
  match digits.toNat?.filter (· < 2 ^ 32) with
  | some n => return .ok n.toUInt32
  | none => return .error (← error span .decimalInvalid)

/-- `specialize_err`: change the kind of an error of kind `from` to `to`. -/
def specializeErr (r : Except Ast.Error α) (from_ to : ErrorKind) : Except Ast.Error α :=
  match r with
  | .error e => if e.kind == from_ then .error { e with kind := to } else r
  | .ok _ => r

/-- Remove the operand of a repetition operator from `concat`. An empty or flags-only operand
(or none) is `RepetitionMissing`. -/
def popRepetitionOperand (concat : Concat) : ParserI (Concat × Ast) := do
  match concat.asts.back? with
  | none | some (.empty _) | some (.flags _) => fail (← span) .repetitionMissing
  | some ast => return ({ concat with asts := concat.asts.pop }, ast)

/-- At `?`, `*` or `+`: apply it (and a following `?`, which makes it lazy) to the last
expression of `concat`. -/
def parseUncountedRepetition (concat : Concat) (kind : RepetitionKind) : ParserI Concat := do
  let opStart ← pos
  let (concat, ast) ← popRepetitionOperand concat
  let mut greedy := true
  if (← bump) then
    if (← char) == '?' then
      greedy := false
      discard bump
  let p ← pos
  let rep : Repetition :=
    { span := ast.span.withEnd p, op := { span := Span.new opStart p, kind }, greedy, ast }
  return { concat with asts := concat.asts.push (.repetition rep) }

/-- At `{`: apply `{m}`, `{m,}` or `{m,n}` (and a following `?`) to the last expression of
`concat`. -/
def parseCountedRepetition (concat : Concat) : ParserI Concat := do
  let start ← pos
  let (concat, ast) ← popRepetitionOperand concat
  let unclosed {β} : ParserI β := do fail (Span.new start (← pos)) .repetitionCountUnclosed
  if !(← bumpAndBumpSpace) then unclosed
  let countStart :=
    specializeErr (← parseDecimal) .decimalEmpty .repetitionCountDecimalEmpty
  if (← isEof) then unclosed
  let range ← if (← char) == ',' then do
      if !(← bumpAndBumpSpace) then unclosed
      if (← char) != '}' then
        let countStart ← match countStart with
          | .ok c => pure c
          | .error e =>
            if e.kind == .repetitionCountDecimalEmpty && (← read).config.emptyMinRange then
              pure 0
            else throw e
        let countEnd ← liftExcept <|
          specializeErr (← parseDecimal) .decimalEmpty .repetitionCountDecimalEmpty
        pure (RepetitionRange.bounded countStart countEnd)
      else
        pure (.atLeast (← liftExcept countStart))
    else
      pure (.exactly (← liftExcept countStart))
  if (← isEof) then unclosed
  if (← char) != '}' then unclosed
  let mut greedy := true
  if (← bumpAndBumpSpace) then
    if (← char) == '?' then
      greedy := false
      discard bump
  let opSpan := Span.new start (← pos)
  if !range.isValid then fail opSpan .repetitionCountInvalid
  let rep : Repetition :=
    { span := ast.span.withEnd (← pos), op := { span := opSpan, kind := .range range }, greedy, ast }
  return { concat with asts := concat.asts.push (.repetition rep) }
where
  liftExcept {β} : Except Ast.Error β → ParserI β
    | .ok x => pure x
    | .error e => throw e

/-! ### Groups and flags -/

/-- At a flag character: which flag it is. Does not move. -/
def parseFlag : ParserI Flag := do
  match (← char) with
  | 'i' => return .caseInsensitive
  | 'm' => return .multiLine
  | 's' => return .dotMatchesNewLine
  | 'U' => return .swapGreed
  | 'u' => return .unicode
  | 'R' => return .crlf
  | 'x' => return .ignoreWhitespace
  | _ => fail (← spanChar) .flagUnrecognized

/-- Flags up to the next `:` or `)`, where the parser stops. -/
def parseFlags : ParserI Flags := do
  let mut flags : Flags := { span := (← span), items := #[] }
  let mut lastWasNegation : Option Span := none
  repeat
    let c ← char
    if c == ':' || c == ')' then break
    if c == '-' then
      lastWasNegation := some (← spanChar)
      let (f, dup) := flags.addItem { span := (← spanChar), kind := .negation }
      flags := f
      if let some i := dup then
        fail (← spanChar) (.flagRepeatedNegation flags.items[i]!.span)
    else
      lastWasNegation := none
      let (f, dup) := flags.addItem { span := (← spanChar), kind := .flag (← parseFlag) }
      flags := f
      if let some i := dup then
        fail (← spanChar) (.flagDuplicate flags.items[i]!.span)
    if !(← bump) then fail (← span) .flagUnexpectedEof
  if let some s := lastWasNegation then fail s .flagDanglingNegation
  return { flags with span := flags.span.withEnd (← pos) }

/-- After `(?P<` or `(?<`: the name up to `>`, which the parser moves past. -/
def parseCaptureName (captureIndex : UInt32) : ParserI CaptureName := do
  if (← isEof) then fail (← span) .groupNameUnexpectedEof
  let start ← pos
  let mut name := ""
  repeat
    let c ← char
    if c == '>' then break
    if !isCaptureChar c ((← pos) == start) then fail (← spanChar) .groupNameInvalid
    name := name.push c
    if !(← bump) then break
  let «end» ← pos
  if (← isEof) then fail (← span) .groupNameUnexpectedEof
  discard bump  -- the `>`
  if name.isEmpty then fail (Span.new start start) .groupNameEmpty
  let capname : CaptureName := { span := Span.new start «end», name, index := captureIndex }
  addCaptureName capname
  return capname

/-- At `(`: a group, returned with an empty sub-expression and the parser at its start; or a
flags-only group `(?flags)`, with the parser after its `)`. -/
def parseGroup : ParserI (Sum SetFlags Group) := do
  let openSpan ← spanChar
  discard bump
  bumpSpace
  if (← isLookaroundPrefix) then
    fail (Span.new openSpan.start (← span).end) .unsupportedLookAround
  let innerSpan ← span
  let mut startsWithP := true
  let mut named ← bumpIf "?P<"
  if !named then
    startsWithP := false
    named ← bumpIf "?<"
  if named then
    let captureIndex ← nextCaptureIndex openSpan
    let name ← parseCaptureName captureIndex
    return .inr { span := openSpan, kind := .captureName startsWithP name, ast := .empty (← span) }
  if !(← bumpIf "?") then
    let captureIndex ← nextCaptureIndex openSpan
    return .inr { span := openSpan, kind := .captureIndex captureIndex, ast := .empty (← span) }
  if (← isEof) then fail openSpan .groupUnclosed
  let flags ← parseFlags
  let charEnd ← char
  discard bump
  if charEnd == ')' then
    -- `(?)` is not an empty set of flags but a repetition operator without an operand.
    if flags.items.isEmpty then fail innerSpan .repetitionMissing
    return .inl { span := openSpan.withEnd (← pos), flags }
  return .inr { span := openSpan, kind := .nonCapturing flags, ast := .empty (← span) }

/-- At `(`: open a group (pushing `concat` and the group on the stack; returns the group's
empty concatenation), or add a flags-only group to `concat`. -/
def pushGroup (concat : Concat) : ParserI Concat := do
  match ← parseGroup with
  | .inl set =>
    if let some v := set.flags.flagState .ignoreWhitespace then
      modify fun p => { p with ignoreWhitespace := v }
    return { concat with asts := concat.asts.push (.flags set) }
  | .inr g =>
    let old ← ignoreWhitespace
    let new := (g.flags.bind (·.flagState .ignoreWhitespace)).getD old
    modify fun p =>
      { p with stackGroup := p.stackGroup.push (.group concat g old), ignoreWhitespace := new }
    return { span := (← span), asts := #[] }

/-! ### Escapes -/

/-- At the `{` after `\b`: `\b{start}`, `\b{end}`, `\b{start-half}` or `\b{end-half}`.
`none`, with the parser back at the `{`, if the braces cannot hold one of those (as in
`\b{5}`, a repetition). `wbStart` is the position of the `\`. -/
def maybeParseSpecialWordBoundary (wbStart : Position) : ParserI (Option AssertionKind) := do
  let isValidChar (c : Char) := ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z') || c == '-'
  let start ← pos
  if !(← bumpAndBumpSpace) then
    fail (Span.new wbStart (← pos)) .specialWordOrRepetitionUnexpectedEof
  let startContents ← pos
  if !isValidChar (← char) then
    modify fun p => { p with pos := start }
    return none
  let mut scratch := ""
  repeat
    if (← isEof) then break
    let c ← char
    if !isValidChar c then break
    scratch := scratch.push c
    discard bumpAndBumpSpace
  let atBrace ← if (← isEof) then pure false else (· == '}') <$> char
  if !atBrace then fail (Span.new start (← pos)) .specialWordBoundaryUnclosed
  let «end» ← pos
  discard bump
  match scratch with
  | "start" => return some .wordBoundaryStart
  | "end" => return some .wordBoundaryEnd
  | "start-half" => return some .wordBoundaryStartHalf
  | "end-half" => return some .wordBoundaryEndHalf
  | _ => fail (Span.new startContents «end») .specialWordBoundaryUnrecognized

/-- At the first octal digit (octal enabled): up to three digits. -/
def parseOctal : ParserI Literal := do
  let start ← pos
  repeat
    if !(← bump) then break
    let c ← char
    if !('0' ≤ c && c ≤ '7') || (← offset) - start.offset > 2 then break
  let «end» ← pos
  let bytes := (← read).bytes
  -- At most 0o777 = 511, always a scalar value.
  let codepoint := (List.range («end».offset - start.offset)).foldl
    (fun n i => n * 8 + (bytes[start.offset + i]!.toNat - '0'.toNat)) 0
  return { span := Span.new start «end», kind := .octal, c := Char.ofNat codepoint }

/-- The scalar value with these hex digits, if any (`u32::from_str_radix` then
`char::from_u32`). -/
def hexChar? (hex : String) : Option Char :=
  let n := UnicodeTables.hex hex
  if n.isValidChar then some (Char.ofNat n) else none

/-- At the first digit of `\xNN`, `\uNNNN` or `\UNNNNNNNN`. -/
def parseHexDigits (kind : HexLiteralKind) : ParserI Literal := do
  let start ← pos
  let mut scratch := ""
  for i in [0:kind.digits.toNat] do
    if i > 0 then
      if !(← bumpAndBumpSpace) then fail (← span) .escapeUnexpectedEof
    let c ← char
    if !isHex c then fail (← spanChar) .escapeHexInvalidDigit
    scratch := scratch.push c
  -- Past the last digit, possibly to the end of the pattern.
  discard bumpAndBumpSpace
  let «end» ← pos
  match hexChar? scratch with
  | none => fail (Span.new start «end») .escapeHexInvalid
  | some c => return { span := Span.new start «end», kind := .hexFixed kind, c }

/-- At the `{` of `\x{...}`, `\u{...}` or `\U{...}`. -/
def parseHexBrace (kind : HexLiteralKind) : ParserI Literal := do
  let bracePos ← pos
  let start := (← spanChar).end
  let mut scratch := ""
  repeat
    if !(← bumpAndBumpSpace) then break
    let c ← char
    if c == '}' then break
    if !isHex c then fail (← spanChar) .escapeHexInvalidDigit
    scratch := scratch.push c
  if (← isEof) then fail (Span.new bracePos (← pos)) .escapeUnexpectedEof
  let «end» ← pos
  discard bumpAndBumpSpace  -- the `}`
  if scratch.isEmpty then fail (Span.new bracePos (← pos)) .escapeHexEmpty
  match hexChar? scratch with
  | none => fail (Span.new start «end») .escapeHexInvalid
  | some c => return { span := Span.new start (← pos), kind := .hexBrace kind, c }

/-- At the `x`, `u` or `U` of a hex escape. -/
def parseHex : ParserI Literal := do
  let c ← char
  let kind : HexLiteralKind := match c with
    | 'x' => .x
    | 'u' => .unicodeShort
    | _ => .unicodeLong
  if !(← bumpAndBumpSpace) then fail (← span) .escapeUnexpectedEof
  if (← char) == '{' then parseHexBrace kind else parseHexDigits kind

/-- `s` split at the first `sep`, if it occurs (`str::find` then slicing). -/
def splitFirst (s sep : String) : Option (String × String) :=
  match s.splitOn sep with
  | [] | [_] => none
  | a :: rest => some (a, sep.intercalate rest)

/-- At the `p` or `P` of `\pN` or `\p{...}`. The name is not checked here. -/
def parseUnicodeClass : ParserI ClassUnicode := do
  let negated := (← char) == 'P'
  if !(← bumpAndBumpSpace) then fail (← span) .escapeUnexpectedEof
  if (← char) == '{' then
    let start := (← spanChar).end
    let mut name := ""
    repeat
      if !(← bumpAndBumpSpace) then break
      let c ← char
      if c == '}' then break
      name := name.push c
    if (← isEof) then fail (← span) .escapeUnexpectedEof
    discard bump  -- the `}`
    let kind : ClassUnicodeKind :=
      match splitFirst name "!=" with
      | some (n, v) => .namedValue .notEqual n v
      | none => match splitFirst name ":" with
        | some (n, v) => .namedValue .colon n v
        | none => match splitFirst name "=" with
          | some (n, v) => .namedValue .equal n v
          | none => .named name
    return { span := Span.new start (← pos), negated, kind }
  let start ← pos
  let c ← char
  if c == '\\' then fail (← spanChar) .unicodeClassInvalid
  discard bumpAndBumpSpace
  return { span := Span.new start (← pos), negated, kind := .oneLetter c }

/-- At the letter of `\d`, `\s`, `\w`, `\D`, `\S` or `\W`. -/
def parsePerlClass : ParserI ClassPerl := do
  let c ← char
  let span ← spanChar
  discard bump
  let kind : ClassPerlKind := match c.toLower with
    | 'd' => .digit
    | 's' => .space
    | _ => .word
  return { span, kind, negated := c.isUpper }

/-- At `\`: an escape sequence. -/
def parseEscape : ParserI Primitive := do
  let start ← pos
  if !(← bump) then fail (Span.new start (← pos)) .escapeUnexpectedEof
  let c ← char
  let octal := (← read).config.octal
  if '0' ≤ c && c ≤ '7' then
    if !octal then fail (Span.new start (← spanChar).end) .unsupportedBackreference
    let lit ← parseOctal
    return .literal { lit with span := lit.span.withStart start }
  if (c == '8' || c == '9') && !octal then
    fail (Span.new start (← spanChar).end) .unsupportedBackreference
  if c == 'x' || c == 'u' || c == 'U' then
    let lit ← parseHex
    return .literal { lit with span := lit.span.withStart start }
  if c == 'p' || c == 'P' then
    let cls ← parseUnicodeClass
    return .unicode { cls with span := cls.span.withStart start }
  if c == 'd' || c == 's' || c == 'w' || c == 'D' || c == 'S' || c == 'W' then
    let cls ← parsePerlClass
    return .perl { cls with span := cls.span.withStart start }
  -- The one-character escapes.
  discard bump
  let span := Span.new start (← pos)
  if isMetaCharacter c then return .literal { span, kind := .meta, c }
  if isEscapeableCharacter c then return .literal { span, kind := .superfluous, c }
  let special (kind : SpecialLiteralKind) (c : Char) : ParserI Primitive :=
    return .literal { span, kind := .special kind, c }
  match c with
  | 'a' => special .bell '\x07'
  | 'f' => special .formFeed '\x0C'
  | 't' => special .tab '\t'
  | 'n' => special .lineFeed '\n'
  | 'r' => special .carriageReturn '\r'
  | 'v' => special .verticalTab '\x0B'
  | 'A' => return .assertion { span, kind := .startText }
  | 'z' => return .assertion { span, kind := .endText }
  | 'b' =>
    let mut wb : Assertion := { span, kind := .wordBoundary }
    -- `\b{start}` and the like; `\b{5}` is left to the repetition parser.
    let atBrace ← if (← isEof) then pure false else (· == '{') <$> char
    if atBrace then
      if let some kind ← maybeParseSpecialWordBoundary start then
        wb := { kind, span := wb.span.withEnd (← pos) }
    return .assertion wb
  | 'B' => return .assertion { span, kind := .notWordBoundary }
  | '<' => return .assertion { span, kind := .wordBoundaryStartAngle }
  | '>' => return .assertion { span, kind := .wordBoundaryEndAngle }
  | _ => fail span .escapeUnrecognized

/-- A literal, `.`, `^`, `$` or escape at the current position. -/
def parsePrimitive : ParserI Primitive := do
  match (← char) with
  | '\\' => parseEscape
  | '.' =>
    let ast := Primitive.dot (← spanChar)
    discard bump
    return ast
  | '^' =>
    let ast := Primitive.assertion { span := (← spanChar), kind := .startLine }
    discard bump
    return ast
  | '$' =>
    let ast := Primitive.assertion { span := (← spanChar), kind := .endLine }
    discard bump
    return ast
  | c =>
    let ast := Primitive.literal { span := (← spanChar), kind := .verbatim, c }
    discard bump
    return ast

/-! ### Bracketed classes -/

/-- The primitive as an item of a bracketed class; `.` and assertions are not items. -/
def Primitive.intoClassSetItem : Primitive → ParserI ClassSetItem
  | .literal x => return .literal x
  | .perl x => return .perl x
  | .unicode x => return .unicode x
  | x => fail x.span .classEscapeInvalid

/-- The primitive as an end of a range, which only a literal can be. -/
def Primitive.intoClassLiteral : Primitive → ParserI Literal
  | .literal x => return x
  | x => fail x.span .classRangeLiteral

/-- One item of a bracketed class: a verbatim character or an escape. -/
def parseSetClassItem : ParserI Primitive := do
  if (← char) == '\\' then return ← parseEscape
  let x := Primitive.literal { span := (← spanChar), kind := .verbatim, c := (← char) }
  discard bump
  return x

/-- An item of a bracketed class, or a range `a-z` of two literals. A `-` followed by `]` or
`-` does not make a range. -/
def parseSetClassRange : ParserI ClassSetItem := do
  let prim1 ← parseSetClassItem
  bumpSpace
  if (← isEof) then throw (← unclosedClassError)
  if (← char) != '-' || (← peekSpace) == some ']' || (← peekSpace) == some '-' then
    return ← prim1.intoClassSetItem
  if !(← bumpAndBumpSpace) then throw (← unclosedClassError)
  let prim2 ← parseSetClassItem
  let range : ClassSetRange := {
    span := Span.new prim1.span.start prim2.span.end
    start := ← prim1.intoClassLiteral
    «end» := ← prim2.intoClassLiteral }
  if !range.isValid then fail range.span .classRangeInvalid
  return .range range

/-- At `[`: the opening of a class, `^` if negated, and the leading `-` and `]` that are
literals there. Returns the class (its `kind` an empty placeholder) and its first items. -/
def parseSetClassOpen : ParserI (ClassBracketed × ClassSetUnion) := do
  let start ← pos
  if !(← bumpAndBumpSpace) then fail (Span.new start (← pos)) .classUnclosed
  let negated ← if (← char) != '^' then pure false else do
    if !(← bumpAndBumpSpace) then fail (Span.new start (← pos)) .classUnclosed
    pure true
  let mut union : ClassSetUnion := { span := (← span), items := #[] }
  while (← char) == '-' do
    union := union.push (.literal { span := (← spanChar), kind := .verbatim, c := '-' })
    if !(← bumpAndBumpSpace) then fail (Span.new start start) .classUnclosed
  -- A `]` first is a literal: an empty class cannot be written.
  if union.items.isEmpty && (← char) == ']' then
    union := union.push (.literal { span := (← spanChar), kind := .verbatim, c := ']' })
    if !(← bumpAndBumpSpace) then fail (Span.new start (← pos)) .classUnclosed
  let set : ClassBracketed := {
    span := Span.new start (← pos), negated
    kind := .union { span := Span.splat union.span.start, items := #[] } }
  return (set, union)

/-- At `[` inside a class: `[:name:]` or `[:^name:]` with a known name. Otherwise `none`,
with the parser back at the `[` (so `[[:loower:]]` is a nested class). -/
def maybeParseAsciiClass : ParserI (Option ClassAscii) := do
  let start ← pos
  let attempt : ParserI (Option ClassAscii) := do
    if !(← bump) then return none
    if (← char) != ':' then return none
    if !(← bump) then return none
    let mut negated := false
    if (← char) == '^' then
      negated := true
      if !(← bump) then return none
    let mut name := ""
    repeat
      let c ← char
      if c == ':' then break
      name := name.push c
      if !(← bump) then break
    if (← isEof) then return none
    if !(← bumpIf ":]") then return none
    let some kind := ClassAsciiKind.fromName name | return none
    return some { span := Span.new start (← pos), kind, negated }
  let r ← attempt
  if r.isNone then modify fun p => { p with pos := start }
  return r

/-- At `[`: open a class, pushing `parentUnion` on the class stack. Returns the new class's
first items. -/
def pushClassOpen (parentUnion : ClassSetUnion) : ParserI ClassSetUnion := do
  let (nestedSet, nestedUnion) ← parseSetClassOpen
  modify fun p => { p with stackClass := p.stackClass.push (.open parentUnion nestedSet) }
  return nestedUnion

/-- At `[`: a whole bracketed class, nested classes and set operators included. The parser
ends after the closing `]`. -/
def parseSetClass : ParserI ClassBracketed := do
  let mut union : ClassSetUnion := { span := (← span), items := #[] }
  repeat
    bumpSpace
    if (← isEof) then throw (← unclosedClassError)
    match (← char) with
    | '[' =>
      -- Inside a class, try `[:name:]` first; on failure the parser is back at `[`.
      if !(← get).stackClass.isEmpty then
        if let some cls ← maybeParseAsciiClass then
          union := union.push (.ascii cls)
          continue
      union ← pushClassOpen union
    | ']' =>
      match ← popClass union with
      | .inl nestedUnion => union := nestedUnion
      | .inr cls => return cls
    | '&' =>
      if (← peek) == some '&' then
        discard (bumpIf "&&")
        union ← pushClassOp .intersection union
      else union := union.push (← parseSetClassRange)
    | '-' =>
      if (← peek) == some '-' then
        discard (bumpIf "--")
        union ← pushClassOp .difference union
      else union := union.push (← parseSetClassRange)
    | '~' =>
      if (← peek) == some '~' then
        discard (bumpIf "~~")
        union ← pushClassOp .symmetricDifference union
      else union := union.push (← parseSetClassRange)
    | _ => union := union.push (← parseSetClassRange)
  return panic! "class parser loop ended" -- unreachable: it only returns or fails

/-! ### The nest limit -/

mutual
/-- `NestLimiter`: the span of the first node, in pre-order, nested deeper than `limit`.
Leaves do not count; every other node, class unions and set operations included, adds one. -/
def nestAst (limit depth : Nat) (ast : Ast) : Option Span :=
  match ast with
  | .empty _ | .flags _ | .literal _ | .dot _ | .assertion _ | .classUnicode _
  | .classPerl _ => none
  | .classBracketed ⟨span, _, kind⟩ =>
    if depth + 1 > limit then some span else nestClassSet limit (depth + 1) kind
  | .repetition ⟨span, _, _, a⟩ =>
    if depth + 1 > limit then some span else nestAst limit (depth + 1) a
  | .group ⟨span, _, a⟩ =>
    if depth + 1 > limit then some span else nestAst limit (depth + 1) a
  | .alternation ⟨span, asts⟩ =>
    if depth + 1 > limit then some span
    else asts.attach.findSome? fun ⟨a, _⟩ => nestAst limit (depth + 1) a
  | .concat ⟨span, asts⟩ =>
    if depth + 1 > limit then some span
    else asts.attach.findSome? fun ⟨a, _⟩ => nestAst limit (depth + 1) a

def nestClassSet (limit depth : Nat) (set : ClassSet) : Option Span :=
  match set with
  | .item item => nestClassItem limit depth item
  | .binaryOp ⟨span, _, lhs, rhs⟩ =>
    let depth := depth + 1
    if depth > limit then some span
    else (nestClassSet limit depth lhs).orElse fun _ => nestClassSet limit depth rhs

def nestClassItem (limit depth : Nat) (item : ClassSetItem) : Option Span :=
  match item with
  | .bracketed ⟨span, _, kind⟩ =>
    if depth + 1 > limit then some span else nestClassSet limit (depth + 1) kind
  | .union ⟨span, items⟩ =>
    if depth + 1 > limit then some span
    else items.attach.findSome? fun ⟨i, _⟩ => nestClassItem limit (depth + 1) i
  | _ => none
end

/-- Fail with `NestLimitExceeded` if `ast` nests deeper than the configured limit. -/
def checkNestLimit (ast : Ast) : ParserI Unit := do
  let limit := (← read).config.nestLimit
  if let some s := nestAst limit.toNat 0 ast then fail s (.nestLimitExceeded limit)

/-! ### The main loop -/

/-- Parse the whole pattern, keeping the comments. -/
def parseWithComments : ParserI WithComments := do
  let mut concat : Concat := { span := (← span), asts := #[] }
  repeat
    bumpSpace
    if (← isEof) then break
    match (← char) with
    | '(' => concat ← pushGroup concat
    | ')' => concat ← popGroup concat
    | '|' => concat ← pushAlternate concat
    | '[' => concat := { concat with asts := concat.asts.push (.classBracketed (← parseSetClass)) }
    | '?' => concat ← parseUncountedRepetition concat .zeroOrOne
    | '*' => concat ← parseUncountedRepetition concat .zeroOrMore
    | '+' => concat ← parseUncountedRepetition concat .oneOrMore
    | '{' => concat ← parseCountedRepetition concat
    | _ => concat := { concat with asts := concat.asts.push (← parsePrimitive).intoAst }
  let ast ← popGroupEnd concat
  checkNestLimit ast
  return { ast, comments := (← get).comments }

/-- Run the parser on `pattern`. -/
def run (config : ParserConfig) (pattern : String) (m : ParserI α) : Except Ast.Error α :=
  (m.run { config, pattern, bytes := pattern.toUTF8 }).run' { ignoreWhitespace := config.ignoreWhitespace }

end Ast.Parse

/-- `Parser::parse`: the AST of `pattern`. -/
def Ast.parse (config : ParserConfig) (pattern : String) : Except Ast.Error Ast :=
  (·.ast) <$> Ast.Parse.run config pattern Ast.Parse.parseWithComments

/-- `Parser::parse_with_comments`: the AST of `pattern` and its comments. -/
def Ast.parseWithComments (config : ParserConfig) (pattern : String) :
    Except Ast.Error Ast.WithComments :=
  Ast.Parse.run config pattern Ast.Parse.parseWithComments

end Leangrep.RegexSyntax
