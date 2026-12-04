import CODE.Leangrep.RegexSyntax.Api
import CODE.Leangrep.RegexSyntax.Unicode

/-!
Port of `regex-syntax-0.8.11/src/hir/translate.rs`: AST to HIR.

Deliberate differences from Rust:
- No visitor and no explicit `HirFrame` stack. Rust walks the AST with the heap-based
  `ast::visit` (to avoid stack overflow) and keeps its partial results on a stack of frames.
  Here the walk is plain recursion (the parser's nest limit bounds its depth; PLAN.md
  survey), and each frame's job is done by the recursive call that would have pushed it:
  - `Literal` frames (adjacent literal characters merged into one literal) are the
    `pending` buffer of `translateConcat`;
  - `Group` frames (the flags to restore) are the local `oldFlags` of a group;
  - `Repetition`, `Concat`, `Alternation`, `AlternationBranch` frames (which only stop
    literal merging across them) need nothing;
  - `ClassUnicode` and `ClassBytes` frames (classes built while visiting a bracketed class)
    are the values returned by `classSetUnicode` and `classSetBytes`, unioned into the
    enclosing class exactly where Rust's `visit_class_set_item_post` and
    `visit_class_set_binary_op_post` union them.
  The visiting order is Rust's, so the first error reported is the same.
- The active flags are the state of a `StateT`, starting from the configuration's flags at
  every `translate`. Rust's `Translator` keeps the flags a pattern left active (`(?i)` at the
  top level) for its next `translate`; every caller (regex-automata's `meta`, grep-regex)
  builds a fresh translator per pattern, so this is not observable.
- `Flags`' getters (`case_insensitive()`, `unicode()`, ...) have the names of its fields, so
  they take D-021's `?` suffix: `flags.unicode?` is the `Bool`, `flags.unicode` the field.
- `TranslatorBuilder` is `TranslatorConfig` (`Api.lean`); `build` is `TranslatorConfig.build`.
- `Either<char, u8>` is `Sum Char UInt8`.
- `try_case_fold_simple` cannot fail here (`Unicode.lean`), so the `UnicodeCaseUnavailable`
  error paths are not ported.
-/
namespace Leangrep.RegexSyntax.Hir

/-- The translator's flags: each is unset, or set on or off by the configuration or the
pattern. `ignore_whitespace` is handled entirely by the parser. -/
structure Translate.Flags where
  caseInsensitive : Option Bool := none
  multiLine : Option Bool := none
  dotMatchesNewLine : Option Bool := none
  swapGreed : Option Bool := none
  unicode : Option Bool := none
  crlf : Option Bool := none
  deriving BEq, Repr, Inhabited

/-- A translator: the configuration fixed for every translation. -/
structure Translator where
  /-- The flags at the start of each translation. -/
  flags : Translate.Flags
  utf8 : Bool
  lineTerminator : UInt8
  deriving Repr, Inhabited

namespace Translate

namespace Flags

def fromAst (ast : Ast.Flags) : Flags := Id.run do
  let mut flags : Flags := {}
  let mut enable := true
  for item in ast.items do
    match item.kind with
    | .negation => enable := false
    | .flag .caseInsensitive => flags := { flags with caseInsensitive := some enable }
    | .flag .multiLine => flags := { flags with multiLine := some enable }
    | .flag .dotMatchesNewLine => flags := { flags with dotMatchesNewLine := some enable }
    | .flag .swapGreed => flags := { flags with swapGreed := some enable }
    | .flag .unicode => flags := { flags with unicode := some enable }
    | .flag .crlf => flags := { flags with crlf := some enable }
    | .flag .ignoreWhitespace => pure ()
  return flags

/-- Fill every unset flag of `self` from `previous`. -/
def merge (self previous : Flags) : Flags := {
  caseInsensitive := self.caseInsensitive <|> previous.caseInsensitive
  multiLine := self.multiLine <|> previous.multiLine
  dotMatchesNewLine := self.dotMatchesNewLine <|> previous.dotMatchesNewLine
  swapGreed := self.swapGreed <|> previous.swapGreed
  unicode := self.unicode <|> previous.unicode
  crlf := self.crlf <|> previous.crlf }

def caseInsensitive? (self : Flags) : Bool := self.caseInsensitive.getD false
def multiLine? (self : Flags) : Bool := self.multiLine.getD false
def dotMatchesNewLine? (self : Flags) : Bool := self.dotMatchesNewLine.getD false
def swapGreed? (self : Flags) : Bool := self.swapGreed.getD false
def unicode? (self : Flags) : Bool := self.unicode.getD true
def crlf? (self : Flags) : Bool := self.crlf.getD false

end Flags

/-- The fixed part of one translation (Rust's `TranslatorI`). -/
structure Ctx where
  trans : Translator
  pattern : String

/-- A translation step: the active flags as state. -/
abbrev M := StateT Flags (ReaderT Ctx (Except Error))

def error (span : Ast.Span) (kind : ErrorKind) : M α := do
  throw { kind, pattern := (← read).pattern, span }

def flags : M Flags := get

/-- Merge the AST's flags into the active ones; return the old ones. -/
def setFlags (astFlags : Ast.Flags) : M Flags := do
  let old ← get
  set ((Flags.fromAst astFlags).merge old)
  return old

/-- A literal as a scalar value, or as a byte when Unicode mode is off, UTF-8 mode is off,
and the literal is a non-ASCII byte escape. -/
def astLiteralToScalar (lit : Ast.Literal) : M (Sum Char UInt8) := do
  if (← flags).unicode? then return .inl lit.c
  let some byte := lit.byte | return .inl lit.c
  if byte ≤ 0x7F then return .inl (Char.ofNat byte.toNat)
  if (← read).trans.utf8 then error lit.span .invalidUtf8
  return .inr byte

/-- The class of a case-insensitive literal character, or `none` if case folding does not
apply to it. -/
def caseFoldChar (_span : Ast.Span) (c : Char) : M (Option Hir) := do
  let f ← flags
  if !f.caseInsensitive? then return none
  if f.unicode? then
    -- If case folding won't do anything, then don't bother trying.
    if !(Unicode.SimpleCaseFolder.new ()).overlaps c c then return none
    let cls := (ClassUnicode.new #[.new c c]).caseFoldSimple
    return some (Hir.class (.unicode cls))
  else
    if c.val > 0x7F then return none
    if !(('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z')) then return none
    let cls := (ClassBytes.new #[.new c.toUInt8 c.toUInt8]).caseFoldSimple
    return some (Hir.class (.bytes cls))

def hirDot (span : Ast.Span) : M Hir := do
  let utf8 := (← read).trans.utf8
  let lineterm := (← read).trans.lineTerminator
  let f ← flags
  if utf8 && (!f.unicode? || lineterm > 0x7F) then error span .invalidUtf8
  let dot ← if f.dotMatchesNewLine? then
      pure (if f.unicode? then Dot.anyChar else Dot.anyByte)
    else if f.unicode? then
      if f.crlf? then pure Dot.anyCharExceptCRLF
      else if lineterm > 0x7F then error span .invalidLineTerminator
      else pure (Dot.anyCharExcept (Char.ofNat lineterm.toNat))
    else if f.crlf? then pure Dot.anyByteExceptCRLF
    else pure (Dot.anyByteExcept lineterm)
  return Hir.dot dot

def hirAssertion (asst : Ast.Assertion) : M Hir := do
  let f ← flags
  let unicode := f.unicode?
  let multiLine := f.multiLine?
  let crlf := f.crlf?
  return Hir.look <| match asst.kind with
    | .startLine => if multiLine then (if crlf then .startCRLF else .startLF) else .start
    | .endLine => if multiLine then (if crlf then .endCRLF else .endLF) else .end
    | .startText => .start
    | .endText => .end
    | .wordBoundary => if unicode then .wordUnicode else .wordAscii
    | .notWordBoundary => if unicode then .wordUnicodeNegate else .wordAsciiNegate
    | .wordBoundaryStart | .wordBoundaryStartAngle =>
      if unicode then .wordStartUnicode else .wordStartAscii
    | .wordBoundaryEnd | .wordBoundaryEndAngle =>
      if unicode then .wordEndUnicode else .wordEndAscii
    | .wordBoundaryStartHalf => if unicode then .wordStartHalfUnicode else .wordStartHalfAscii
    | .wordBoundaryEndHalf => if unicode then .wordEndHalfUnicode else .wordEndHalfAscii

def hirCapture (group : Ast.Group) (expr : Hir) : Hir :=
  match group.kind with
  | .captureIndex index => Hir.capture { index, name := none, sub := expr }
  | .captureName _ name => Hir.capture { index := name.index, name := some name.name, sub := expr }
  -- The HIR has no non-capturing groups.
  | .nonCapturing _ => expr

def hirRepetition (rep : Ast.Repetition) (expr : Hir) : M Hir := do
  let (min, max) : UInt32 × Option UInt32 := match rep.op.kind with
    | .zeroOrOne => (0, some 1)
    | .zeroOrMore => (0, none)
    | .oneOrMore => (1, none)
    | .range (.exactly m) => (m, some m)
    | .range (.atLeast m) => (m, none)
    | .range (.bounded m n) => (m, some n)
  let greedy := if (← flags).swapGreed? then !rep.greedy else rep.greedy
  return Hir.repetition { min, max, greedy, sub := expr }

/-- `convert_unicode_class_error` -/
def convertUnicodeClassError (span : Ast.Span) (result : Except Unicode.Error ClassUnicode) :
    M ClassUnicode :=
  match result with
  | .ok cls => pure cls
  | .error .propertyNotFound => error span .unicodePropertyNotFound
  | .error .propertyValueNotFound => error span .unicodePropertyValueNotFound
  | .error .perlClassNotFound => error span .unicodePerlClassNotFound

/-- Case folding, which must come before negation (`(?i)[^x]`). -/
def unicodeFoldAndNegate (_span : Ast.Span) (negated : Bool) (cls : ClassUnicode) :
    M ClassUnicode := do
  let cls := if (← flags).caseInsensitive? then cls.caseFoldSimple else cls
  return if negated then cls.negate else cls

def bytesFoldAndNegate (span : Ast.Span) (negated : Bool) (cls : ClassBytes) :
    M ClassBytes := do
  let cls := if (← flags).caseInsensitive? then cls.caseFoldSimple else cls
  let cls := if negated then cls.negate else cls
  if (← read).trans.utf8 && !cls.isAscii then error span .invalidUtf8
  return cls

def hirUnicodeClass (astClass : Ast.ClassUnicode) : M ClassUnicode := do
  if !(← flags).unicode? then error astClass.span .unicodeNotAllowed
  let query : Unicode.ClassQuery := match astClass.kind with
    | .oneLetter name => .oneLetter name
    | .named name => .binary name
    | .namedValue _ name value => .byValue name value
  let cls ← convertUnicodeClassError astClass.span (Unicode.class query)
  unicodeFoldAndNegate astClass.span astClass.isNegated cls

/-- The ranges of a POSIX class, `ascii_class`. -/
def asciiClass : Ast.ClassAsciiKind → Array (UInt8 × UInt8)
  | .alnum => #[('0'.toUInt8, '9'.toUInt8), ('A'.toUInt8, 'Z'.toUInt8), ('a'.toUInt8, 'z'.toUInt8)]
  | .alpha => #[('A'.toUInt8, 'Z'.toUInt8), ('a'.toUInt8, 'z'.toUInt8)]
  | .ascii => #[(0x00, 0x7F)]
  | .blank => #[('\t'.toUInt8, '\t'.toUInt8), (' '.toUInt8, ' '.toUInt8)]
  | .cntrl => #[(0x00, 0x1F), (0x7F, 0x7F)]
  | .digit => #[('0'.toUInt8, '9'.toUInt8)]
  | .graph => #[('!'.toUInt8, '~'.toUInt8)]
  | .lower => #[('a'.toUInt8, 'z'.toUInt8)]
  | .print => #[(' '.toUInt8, '~'.toUInt8)]
  | .punct => #[('!'.toUInt8, '/'.toUInt8), (':'.toUInt8, '@'.toUInt8),
      ('['.toUInt8, '`'.toUInt8), ('{'.toUInt8, '~'.toUInt8)]
  | .space => #[(0x09, 0x09), (0x0A, 0x0A), (0x0B, 0x0B), (0x0C, 0x0C), (0x0D, 0x0D),
      (' '.toUInt8, ' '.toUInt8)]
  | .upper => #[('A'.toUInt8, 'Z'.toUInt8)]
  | .word => #[('0'.toUInt8, '9'.toUInt8), ('A'.toUInt8, 'Z'.toUInt8), ('_'.toUInt8, '_'.toUInt8),
      ('a'.toUInt8, 'z'.toUInt8)]
  | .xdigit => #[('0'.toUInt8, '9'.toUInt8), ('A'.toUInt8, 'F'.toUInt8), ('a'.toUInt8, 'f'.toUInt8)]

def asciiClassAsChars (kind : Ast.ClassAsciiKind) : Array (Char × Char) :=
  (asciiClass kind).map fun (s, e) => (Char.ofNat s.toNat, Char.ofNat e.toNat)

def hirAsciiClassBytes (kind : Ast.ClassAsciiKind) : ClassBytes :=
  ClassBytes.new ((asciiClass kind).map fun (s, e) => .new s e)

def hirAsciiUnicodeClass (ast : Ast.ClassAscii) : M ClassUnicode :=
  unicodeFoldAndNegate ast.span ast.negated
    (ClassUnicode.new ((asciiClassAsChars ast.kind).map fun (s, e) => .new s e))

def hirAsciiByteClass (ast : Ast.ClassAscii) : M ClassBytes :=
  bytesFoldAndNegate ast.span ast.negated (hirAsciiClassBytes ast.kind)

def hirPerlUnicodeClass (astClass : Ast.ClassPerl) : M ClassUnicode := do
  let result := match astClass.kind with
    | .digit => Unicode.perlDigit ()
    | .space => Unicode.perlSpace ()
    | .word => Unicode.perlWord ()
  let cls ← convertUnicodeClassError astClass.span result
  -- No case folding: the Perl Unicode classes are closed under simple case folding.
  return if astClass.negated then cls.negate else cls

def hirPerlByteClass (astClass : Ast.ClassPerl) : M ClassBytes := do
  let cls := hirAsciiClassBytes <| match astClass.kind with
    | .digit => .digit
    | .space => .space
    | .word => .word
  let cls := if astClass.negated then cls.negate else cls
  -- A negated Perl byte class matches invalid UTF-8, allowed only with `utf8` off.
  if (← read).trans.utf8 && !cls.isAscii then error astClass.span .invalidUtf8
  return cls

/-- A byte for a literal in a byte class; a non-ASCII character is an error. -/
def classLiteralByte (ast : Ast.Literal) : M UInt8 := do
  match ← astLiteralToScalar ast with
  | .inr byte => return byte
  | .inl ch =>
    if ch.val ≤ 0x7F then return ch.toUInt8
    else error ast.span .unicodeNotAllowed

mutual

/-- The class of a bracketed class's set, in Unicode mode. -/
def classSetUnicode : Ast.ClassSet → M ClassUnicode
  | .item item => classSetItemUnicode ClassUnicode.empty item
  | .binaryOp ⟨_, kind, l, r⟩ => do
    let lhs ← classSetUnicode l
    let rhs ← classSetUnicode r
    let (lhs, rhs) := if (← flags).caseInsensitive? then (lhs.caseFoldSimple, rhs.caseFoldSimple)
      else (lhs, rhs)
    return match kind with
      | .intersection => lhs.intersect rhs
      | .difference => lhs.difference rhs
      | .symmetricDifference => lhs.symmetricDifference rhs

/-- `cls` with one item of a bracketed class added, in Unicode mode. -/
def classSetItemUnicode (cls : ClassUnicode) : Ast.ClassSetItem → M ClassUnicode
  | .empty _ => pure cls
  | .literal x => pure (cls.push (.new x.c x.c))
  | .range x => pure (cls.push (.new x.start.c x.end.c))
  | .ascii x => return cls.union (← hirAsciiUnicodeClass x)
  | .unicode x => return cls.union (← hirUnicodeClass x)
  | .perl x => return cls.union (← hirPerlUnicodeClass x)
  | .bracketed ⟨span, negated, kind⟩ => do
    let cls1 ← unicodeFoldAndNegate span negated (← classSetUnicode kind)
    return cls.union cls1
  | .union ⟨_, items⟩ => items.foldlM classSetItemUnicode cls

end

mutual

/-- The class of a bracketed class's set, with Unicode mode off. -/
def classSetBytes : Ast.ClassSet → M ClassBytes
  | .item item => classSetItemBytes ClassBytes.empty item
  | .binaryOp ⟨_, kind, l, r⟩ => do
    let lhs ← classSetBytes l
    let rhs ← classSetBytes r
    let (lhs, rhs) := if (← flags).caseInsensitive? then (lhs.caseFoldSimple, rhs.caseFoldSimple)
      else (lhs, rhs)
    return match kind with
      | .intersection => lhs.intersect rhs
      | .difference => lhs.difference rhs
      | .symmetricDifference => lhs.symmetricDifference rhs

/-- `cls` with one item of a bracketed class added, with Unicode mode off. -/
def classSetItemBytes (cls : ClassBytes) : Ast.ClassSetItem → M ClassBytes
  | .empty _ => pure cls
  | .literal x => do
    let byte ← classLiteralByte x
    return cls.push (.new byte byte)
  | .range x => do
    let start ← classLiteralByte x.start
    let «end» ← classLiteralByte x.end
    return cls.push (.new start «end»)
  | .ascii x => return cls.union (← hirAsciiByteClass x)
  -- Errors: Unicode classes need Unicode mode.
  | .unicode x => do let _ ← hirUnicodeClass x; return cls
  | .perl x => return cls.union (← hirPerlByteClass x)
  | .bracketed ⟨span, negated, kind⟩ => do
    let cls1 ← bytesFoldAndNegate span negated (← classSetBytes kind)
    return cls.union cls1
  | .union ⟨_, items⟩ => items.foldlM classSetItemBytes cls

end

/-- One member of a concatenation: an expression, or a literal character or byte to append to
the literal being built (Rust's `push_char` and `push_byte` onto a `Literal` frame). -/
inductive Piece where
  | expr (h : Hir)
  | char (c : Char)
  | byte (b : UInt8)

mutual

/-- Translate one AST node into a piece (Rust's `visit_pre`, children, `visit_post`). -/
def translatePiece (ast : Ast) : M Piece := do
  match ast with
  | .empty _ => return .expr Hir.empty
  | .flags x =>
    let _ ← setFlags x.flags
    -- `((?i))` needs an expression; flags are otherwise directives.
    return .expr Hir.empty
  | .literal x =>
    match ← astLiteralToScalar x with
    | .inr byte => return .byte byte
    | .inl ch =>
      match ← caseFoldChar x.span ch with
      | none => return .char ch
      | some expr => return .expr expr
  | .dot span => return .expr (← hirDot span)
  | .assertion x => return .expr (← hirAssertion x)
  | .classPerl x =>
    if (← flags).unicode? then return .expr (Hir.class (.unicode (← hirPerlUnicodeClass x)))
    else return .expr (Hir.class (.bytes (← hirPerlByteClass x)))
  | .classUnicode x => return .expr (Hir.class (.unicode (← hirUnicodeClass x)))
  | .classBracketed ⟨span, negated, kind⟩ =>
    if (← flags).unicode? then
      let cls ← unicodeFoldAndNegate span negated (← classSetUnicode kind)
      return .expr (Hir.class (.unicode cls))
    else
      let cls ← bytesFoldAndNegate span negated (← classSetBytes kind)
      return .expr (Hir.class (.bytes cls))
  | .repetition x@⟨_, _, _, sub⟩ => return .expr (← hirRepetition x (← translate sub))
  | .group x@⟨_, _, sub⟩ =>
    let oldFlags ← match x.flags with
      | some f => setFlags f
      | none => flags
    let expr ← translate sub
    set oldFlags
    return .expr (hirCapture x expr)
  | .concat ⟨_, asts⟩ => return .expr (← translateConcat asts)
  | .alternation ⟨_, asts⟩ => do
    let exprs ← asts.mapM translate
    return .expr (Hir.alternation exprs)
termination_by (sizeOf ast, 0)

/-- Translate one AST node into an expression. -/
def translate (ast : Ast) : M Hir := do
  return match ← translatePiece ast with
    | .expr h => h
    | .char c => Hir.literal (String.singleton c).toUTF8
    | .byte b => Hir.literal ⟨#[b]⟩
termination_by (sizeOf ast, 1)

/-- A concatenation: adjacent literal pieces become one literal; empty expressions are
dropped. -/
def translateConcat (asts : Array Ast) : M Hir := do
  let mut exprs : Array Hir := #[]
  let mut pending : Option ByteArray := none
  for ast in asts do
    match ← translatePiece ast with
    | .char c => pending := some (pending.getD .empty ++ (String.singleton c).toUTF8)
    | .byte b => pending := some ((pending.getD .empty).push b)
    | .expr h =>
      if let some lit := pending then
        exprs := exprs.push (Hir.literal lit)
        pending := none
      if !(h.kind matches .empty) then exprs := exprs.push h
  if let some lit := pending then exprs := exprs.push (Hir.literal lit)
  return Hir.concat exprs
termination_by (sizeOf asts, 0)

end

end Translate

/-- `Translator::translate`: the HIR of an AST. `pattern` is the string the AST was parsed
from, used in errors. -/
def Translator.translate (self : Translator) (pattern : String) (ast : Ast) : Except Error Hir :=
  (Translate.translate ast).run' self.flags |>.run { trans := self, pattern }

end Leangrep.RegexSyntax.Hir

namespace Leangrep.RegexSyntax

/-- `TranslatorBuilder::build`. A flag set to its default is left unset, as Rust's setters
do. -/
def TranslatorConfig.build (c : TranslatorConfig) : Hir.Translator :=
  let on (b : Bool) : Option Bool := if b then some true else none
  { utf8 := c.utf8, lineTerminator := c.lineTerminator,
    flags := { caseInsensitive := on c.caseInsensitive, multiLine := on c.multiLine,
               dotMatchesNewLine := on c.dotMatchesNewLine, crlf := on c.crlf,
               swapGreed := on c.swapGreed,
               unicode := if c.unicode then none else some false } }

end Leangrep.RegexSyntax
