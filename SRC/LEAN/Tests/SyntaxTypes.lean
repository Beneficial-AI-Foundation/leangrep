import CODE.Leangrep.RegexSyntax
import CODE.Leangrep.RegexSyntax.Hir.Print
import Tests.Harness

/-!
Suite `syntax-types` (PLAN.md P1.3): the regex-syntax configuration defaults, `Look`'s bits,
`Span` and `Position` ordering, the `look_set_iter` and `look_set_debug` tests of
`regex-syntax-0.8.11/src/hir/mod.rs`, the small methods on the AST and HIR types, and the
tests and crate doc example of `lib.rs`, run through `api` (PLAN.md P2.12).
-/
namespace Tests.SyntaxTypes
open Leangrep.RegexSyntax

def configDefaults : TestM Unit := do
  -- ast::parse::ParserBuilder::new
  let p : ParserConfig := {}
  checkEq "parser ignore_whitespace" p.ignoreWhitespace false
  checkEq "parser nest_limit" p.nestLimit 250
  checkEq "parser octal" p.octal false
  checkEq "parser empty_min_range" p.emptyMinRange false
  -- hir::translate::TranslatorBuilder::new, and Flags::default read through the getters
  let t : TranslatorConfig := {}
  checkEq "translator utf8" t.utf8 true
  checkEq "translator line_terminator" t.lineTerminator 0x0A
  checkEq "translator case_insensitive" t.caseInsensitive false
  checkEq "translator multi_line" t.multiLine false
  checkEq "translator dot_matches_new_line" t.dotMatchesNewLine false
  checkEq "translator crlf" t.crlf false
  checkEq "translator swap_greed" t.swapGreed false
  checkEq "translator unicode" t.unicode true

/-- `Look::as_repr` for each variant, from `Look::from_repr`'s table in `hir/mod.rs`. -/
def lookRepr : TestM Unit := do
  let expected : List (Hir.Look × UInt32) := [
    (.start, 0b00_0000_0000_0000_0001),
    (.end, 0b00_0000_0000_0000_0010),
    (.startLF, 0b00_0000_0000_0000_0100),
    (.endLF, 0b00_0000_0000_0000_1000),
    (.startCRLF, 0b00_0000_0000_0001_0000),
    (.endCRLF, 0b00_0000_0000_0010_0000),
    (.wordAscii, 0b00_0000_0000_0100_0000),
    (.wordAsciiNegate, 0b00_0000_0000_1000_0000),
    (.wordUnicode, 0b00_0000_0001_0000_0000),
    (.wordUnicodeNegate, 0b00_0000_0010_0000_0000),
    (.wordStartAscii, 0b00_0000_0100_0000_0000),
    (.wordEndAscii, 0b00_0000_1000_0000_0000),
    (.wordStartUnicode, 0b00_0001_0000_0000_0000),
    (.wordEndUnicode, 0b00_0010_0000_0000_0000),
    (.wordStartHalfAscii, 0b00_0100_0000_0000_0000),
    (.wordEndHalfAscii, 0b00_1000_0000_0000_0000),
    (.wordStartHalfUnicode, 0b01_0000_0000_0000_0000),
    (.wordEndHalfUnicode, 0b10_0000_0000_0000_0000)]
  checkEq "Look::all has 18 variants" Hir.Look.all.size 18
  for (look, bits) in expected do
    checkEq s!"as_repr {repr look}" look.asRepr bits
    checkEq s!"from_repr {bits}" (Hir.Look.fromRepr bits) (some look)
    checkEq s!"reversed twice {repr look}" look.reversed.reversed look
  for bad in [0, 3, 0b100_0000_0000_0000_0000, 0xFFFFFFFF] do
    checkEq s!"from_repr {bad} is none" (Hir.Look.fromRepr bad) none
  checkEq "reversed start" Hir.Look.start.reversed .end
  checkEq "reversed wordStartHalfAscii" Hir.Look.wordStartHalfAscii.reversed .wordEndHalfAscii
  checkEq "reversed wordUnicode" Hir.Look.wordUnicode.reversed .wordUnicode

def spanOrdering : TestM Unit := do
  let pos := Ast.Position.new
  -- Positions order by offset only; equality compares every field.
  checkEq "position lt" (compare (pos 1 1 2) (pos 5 1 6)) .lt
  checkEq "position gt" (compare (pos 7 2 1) (pos 5 1 6)) .gt
  checkEq "position ignores line and column" (compare (pos 3 1 4) (pos 3 2 1)) .eq
  checkEq "position equality is structural" (pos 3 1 4 == pos 3 2 1) false
  check "position < operator" (decide (pos 1 1 2 < pos 2 1 3))
  -- Spans order by start, then end.
  let span (a b : Nat) := Ast.Span.new (pos a 1 (a + 1)) (pos b 1 (b + 1))
  checkEq "span by start" (compare (span 1 9) (span 2 3)) .lt
  checkEq "span by end" (compare (span 1 3) (span 1 2)) .gt
  checkEq "span equal" (compare (span 1 3) (span 1 3)) .eq
  check "span ≤ operator" (decide (span 1 3 ≤ span 1 3))
  -- is_one_line and is_empty
  checkEq "is_one_line same line" (Ast.Span.new (pos 0 1 1) (pos 5 1 6)).isOneLine true
  checkEq "is_one_line two lines" (Ast.Span.new (pos 0 1 1) (pos 5 2 2)).isOneLine false
  checkEq "is_empty" (Ast.Span.splat (pos 4 1 5)).isEmpty true
  checkEq "is_empty nonempty" (span 1 2).isEmpty false
  checkEq "with_start" ((span 1 5).withStart (pos 3 1 4)) (span 3 5)
  checkEq "with_end" ((span 1 5).withEnd (pos 2 1 3)) (span 1 2)

def lookSetIter : TestM Unit := do
  let count (s : Hir.LookSet) := s.iter.length
  checkEq "look_set_iter empty" (count .empty) 0
  checkEq "look_set_iter full" (count .full) 18
  checkEq "look_set_iter two" (count (Hir.LookSet.empty.insert .startLF |>.insert .wordUnicode)) 2
  checkEq "look_set_iter startLF" (count (Hir.LookSet.empty.insert .startLF)) 1
  checkEq "look_set_iter wordAsciiNegate" (count (Hir.LookSet.empty.insert .wordAsciiNegate)) 1

def lookSetDebug : TestM Unit := do
  checkEq "look_set_debug empty" (toString Hir.LookSet.empty) "∅"
  checkEq "look_set_debug full" (toString Hir.LookSet.full) "Az^$rRbB𝛃𝚩<>〈〉◁▷◀▶"

def lookSetMethods : TestM Unit := do
  let s := Hir.LookSet.singleton .startLF |>.insert .wordAscii
  checkEq "len" s.len 2
  checkEq "full len" Hir.LookSet.full.len 32
  checkEq "contains" (s.contains .wordAscii) true
  checkEq "not contains" (s.contains .end) false
  checkEq "remove" (s.remove .wordAscii) (Hir.LookSet.singleton .startLF)
  checkEq "subtract" (s.subtract (.singleton .startLF)) (Hir.LookSet.singleton .wordAscii)
  checkEq "intersect" (s.intersect (.singleton .startLF)) (Hir.LookSet.singleton .startLF)
  checkEq "contains_anchor_line" s.containsAnchorLine true
  checkEq "contains_anchor_haystack" s.containsAnchorHaystack false
  checkEq "contains_word_ascii" s.containsWordAscii true
  checkEq "contains_word_unicode" s.containsWordUnicode false

def astMethods : TestM Unit := do
  let sp : Ast.Span := default
  let item (k : Ast.FlagsItemKind) : Ast.FlagsItem := { span := sp, kind := k }
  -- `is-u`
  let flags : Ast.Flags := { span := sp, items := #[item (.flag .caseInsensitive),
    item (.flag .dotMatchesNewLine), item .negation, item (.flag .unicode)] }
  checkEq "flag_state set" (flags.flagState .caseInsensitive) (some true)
  checkEq "flag_state negated" (flags.flagState .unicode) (some false)
  checkEq "flag_state absent" (flags.flagState .multiLine) none
  checkEq "add_item duplicate" (flags.addItem (item (.flag .dotMatchesNewLine))).2 (some 1)
  checkEq "add_item new" ((flags.addItem (item (.flag .crlf))).1.items.size) 5
  let uni (negated : Bool) (op : Ast.ClassUnicodeOpKind) : Ast.ClassUnicode :=
    { span := sp, negated, kind := .namedValue op "scx" "Katakana" }
  checkEq "is_negated \\P{scx!=Katakana}" (uni true .notEqual).isNegated false
  checkEq "is_negated \\P{scx=Katakana}" (uni true .equal).isNegated true
  checkEq "is_negated \\p{scx!=Katakana}" (uni false .notEqual).isNegated true
  checkEq "repetition range valid" (Ast.RepetitionRange.bounded 2 3).isValid true
  checkEq "repetition range invalid" (Ast.RepetitionRange.bounded 3 2).isValid false
  checkEq "class ascii from_name" (Ast.ClassAsciiKind.fromName "xdigit") (some .xdigit)
  checkEq "class ascii from_name bad" (Ast.ClassAsciiKind.fromName "Alpha") none
  checkEq "hex digits" (Ast.HexLiteralKind.unicodeLong.digits) 8
  let lit (kind : Ast.LiteralKind) (c : Char) : Ast.Literal := { span := sp, kind, c }
  checkEq "literal byte" (lit (.hexFixed .x) 'ÿ').byte (some 0xFF)
  checkEq "literal byte not \\x" (lit .verbatim 'a').byte none
  checkEq "into_ast empty" ({ span := sp, asts := #[] } : Ast.Concat).intoAst (.empty sp)
  checkEq "into_ast one" ({ span := sp, asts := #[.dot sp] } : Ast.Concat).intoAst (.dot sp)
  checkEq "error auxiliary span" ({ kind := .flagDuplicate sp, pattern := "", span := sp } :
    Ast.Error).auxiliarySpan (some sp)
  checkEq "error message" (toString Ast.ErrorKind.groupUnclosed) "unclosed group"
  checkEq "nest limit message" (toString (Ast.ErrorKind.nestLimitExceeded 250))
    "exceed the maximum number of nested parentheses/brackets (250)"

def hirMethods : TestM Unit := do
  checkEq "unicode range canonical" (Hir.ClassUnicodeRange.new 'z' 'a') ⟨'a', 'z'⟩
  checkEq "unicode range len" (Hir.ClassUnicodeRange.new 'a' 'z').len 26
  checkEq "bytes range canonical" (Hir.ClassBytesRange.new 9 3) ⟨3, 9⟩
  checkEq "bytes range len" (Hir.ClassBytesRange.new 0 255).len 256
  let set (rs : Array Hir.ClassBytesRange) (folded : Bool) : Hir.IntervalSet _ := { ranges := rs, folded }
  checkEq "interval set equality ignores folded" (set #[⟨1, 2⟩] true == set #[⟨1, 2⟩] false) true
  let e : Hir := default
  let rep : Hir.Repetition := { min := 0, max := none, greedy := true, sub := e }
  checkEq "subs of repetition" (Hir.HirKind.repetition rep).subs.size 1
  checkEq "subs of class" (Hir.HirKind.class (.bytes default)).subs.size 0
  checkEq "repetition with" (rep.with e).min 0
  checkEq "hir error message" (toString Hir.ErrorKind.invalidUtf8) "pattern can match invalid UTF-8"

/-- The tests of `lib.rs` (`escape_meta`, `word_byte`, `word_char`) and its crate doc example,
through `api`; and that an escaped string parses to the literal string. -/
def libTests : TestM Unit := do
  checkEq "escape_meta" (api.escape "\\.+*?()|[]{}^$#&-~")
    "\\\\\\.\\+\\*\\?\\(\\)\\|\\[\\]\\{\\}\\^\\$\\#\\&\\-\\~"
  checkEq "escape_into appends" (escapeInto "a.b" "x") "xa\\.b"
  check "word_byte a" (api.isWordByte 'a'.toUInt8)
  check "word_byte -" (!api.isWordByte '-'.toUInt8)
  for (c, what) in [('a', "ASCII"), ('à', "Latin-1"), ('β', "Greek"),
      (Char.ofNat 0x11011, "Brahmi (Unicode 6.0)"), (Char.ofNat 0x11611, "Modi (Unicode 7.0)"),
      (Char.ofNat 0x11711, "Ahom (Unicode 8.0)"), (Char.ofNat 0x17828, "Tangut (Unicode 9.0)"),
      (Char.ofNat 0x1B1B1, "Nushu (Unicode 10.0)"),
      (Char.ofNat 0x16E40, "Medefaidrin (Unicode 11.0)")] do
    check s!"word_char {what}" (Unicode.isWordCharacter c)
  check "word_char -" (!Unicode.isWordCharacter '-')
  check "word_char ☃" (!Unicode.isWordCharacter '☃')
  -- The doc example of `is_meta_character`, then five more with their values written out.
  for (c, want) in [('?', true), ('-', true), ('&', true), ('#', true), ('%', false),
      ('/', false), ('!', false), ('"', false), ('e', false),
      ('\\', true), ('.', true), ('~', true), ('<', false), ('é', false)] do
    checkEq s!"is_meta_character {c}" (api.isMetaCharacter c) want
  -- Crate doc example: `parse("a|b")` is the alternation of the two literals.
  let printed (r : Except Error Hir) : String := match r with
    | .ok hir => toString hir
    | .error e => toString e
  let aOrB := toString (Hir.alternation #[Hir.literal "a".toUTF8, Hir.literal "b".toUTF8])
  checkEq "parse a|b" (printed (parse "a|b")) aOrB
  checkEq "api.parse a|b" (printed (api.parse {} {} "a|b")) aOrB
  -- `escape` makes any text match literally, under the `x` flag too.
  for text in ["\\.+*?()|[]{}^$#&-~", "a b#c", "(?i)x", "\\d", "[^a]", "é.ö"] do
    let want := toString (Hir.literal text.toUTF8)
    checkEq s!"parse escape {text}" (printed (parse (escape text))) want
    let x : Parser := { ast := { ignoreWhitespace := true } }
    let spaced := (escape text).replace " " "\\ "
    checkEq s!"parse escape (x) {text}" (printed (x.parse spaced)) want
  -- The two error kinds come from the two steps.
  check "parse error from the parser" (match parse "(" with | .error (.parse _) => true | _ => false)
  check "parse error from the translator"
    (match parse "\\p{Foo}" with | .error (.translate _) => true | _ => false)

def run : TestM Unit := do
  configDefaults
  lookRepr
  spanOrdering
  lookSetIter
  lookSetDebug
  lookSetMethods
  astMethods
  hirMethods
  libTests

end Tests.SyntaxTypes
