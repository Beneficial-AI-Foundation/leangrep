import CODE.Leangrep.RegexSyntax.Api
import CODE.Leangrep.RegexSyntax.Ast.Parse
import CODE.Leangrep.RegexSyntax.Ast.Print
import CODE.Leangrep.RegexSyntax.Hir.Print
import CODE.Leangrep.RegexSyntax.Hir.Translate
import CODE.Leangrep.RegexSyntax.Parser
import Tests.Harness
import Tests.Golden

/-!
Suites `syntax-ast` and `syntax-hir`: the regex-syntax port against
`testdata/golden/syntax.jsonl` (PLAN.md P2.1; record format in TESTING.md section 3).

`syntax-ast` compares the AST parser with every record whose `features` it supports
(`astSupported`) and skips the rest; it also runs the round-trip tests of `ast/print.rs`.
`syntax-hir` runs `Parser.parse` (`parser.rs`: parse, then translate) on every record whose
pattern parses and compares the printed HIR and its properties, or the error kind and span.
-/
namespace Tests.SyntaxGolden
open Lean (Json)
open Leangrep.RegexSyntax
open Tests.Golden (Text)

/-- An error as the oracle records it: the Rust `ErrorKind` variant name (`GroupUnclosed`)
and the error's span. -/
structure GoldenError where
  kind : String
  span : Ast.Span
  deriving BEq, Repr

/-- One record: a pattern under one configuration, and what regex-syntax does with it. -/
structure Record where
  pattern : String
  /-- The configuration as stored (overrides of the defaults), for failure messages. -/
  config : Json
  parser : ParserConfig
  translator : TranslatorConfig
  /-- AST features the pattern uses: `empty`, `literal`, `dot`, `assertion`, `concat`,
  `alternation`, `group`, `flags`, `repetition`, `class-perl`, `class-unicode`,
  `class-bracketed`, `ignore-whitespace`. When parsing fails, only a conservative guess at
  the ones outside the first eight. -/
  features : Array String
  /-- The AST's `Display` string, or the parse error. -/
  ast : Except GoldenError String
  /-- The HIR's `Display` string and properties, or the translation error. `none` when
  parsing failed. -/
  hir : Option (Except GoldenError (Text × Hir.Properties))

/-- Set one configuration option, named as the oracle names it. -/
def setOption (cfg : ParserConfig × TranslatorConfig) (key : String) (v : Json) :
    Except String (ParserConfig × TranslatorConfig) := do
  let (p, t) := cfg
  match key with
  | "ignore_whitespace" => return ({ p with ignoreWhitespace := ← v.getBool? }, t)
  | "nest_limit" => return ({ p with nestLimit := (← v.getNat?).toUInt32 }, t)
  | "octal" => return ({ p with octal := ← v.getBool? }, t)
  | "empty_min_range" => return ({ p with emptyMinRange := ← v.getBool? }, t)
  | "utf8" => return (p, { t with utf8 := ← v.getBool? })
  | "line_terminator" => return (p, { t with lineTerminator := (← v.getNat?).toUInt8 })
  | "case_insensitive" => return (p, { t with caseInsensitive := ← v.getBool? })
  | "multi_line" => return (p, { t with multiLine := ← v.getBool? })
  | "dot_matches_new_line" => return (p, { t with dotMatchesNewLine := ← v.getBool? })
  | "crlf" => return (p, { t with crlf := ← v.getBool? })
  | "swap_greed" => return (p, { t with swapGreed := ← v.getBool? })
  | "unicode" => return (p, { t with unicode := ← v.getBool? })
  | _ => throw s!"unknown configuration option {key}"

def GoldenError.fromJson? (j : Json) : Except String GoldenError := do
  match ← j.getObjValAs? (Array Nat) "span" with
  | #[o1, l1, c1, o2, l2, c2] =>
    return { kind := ← j.getObjValAs? String "kind", span := ⟨⟨o1, l1, c1⟩, ⟨o2, l2, c2⟩⟩ }
  | s => throw s!"span must have 6 numbers: {s}"

def propertiesFromJson? (j : Json) : Except String Hir.Properties := do
  let look (k : String) : Except String Hir.LookSet := do
    return ⟨(← j.getObjValAs? Nat k).toUInt32⟩
  return {
    minimumLen := ← j.getObjValAs? (Option Nat) "minimum_len"
    maximumLen := ← j.getObjValAs? (Option Nat) "maximum_len"
    lookSet := ← look "look_set"
    lookSetPrefix := ← look "look_set_prefix"
    lookSetSuffix := ← look "look_set_suffix"
    lookSetPrefixAny := ← look "look_set_prefix_any"
    lookSetSuffixAny := ← look "look_set_suffix_any"
    utf8 := ← j.getObjValAs? Bool "is_utf8"
    explicitCapturesLen := ← j.getObjValAs? Nat "explicit_captures_len"
    staticExplicitCapturesLen := ← j.getObjValAs? (Option Nat) "static_explicit_captures_len"
    literal := ← j.getObjValAs? Bool "is_literal"
    alternationLiteral := ← j.getObjValAs? Bool "is_alternation_literal" }

def Record.fromJson? (j : Json) : Except String Record := do
  let config ← j.getObjVal? "config"
  let (parser, translator) ← (← config.getObj?).foldlM (init := ({}, {}))
    fun cfg k v => setOption cfg k v
  let ast ← match j.getObjVal? "ast_error" with
    | .ok e => .error <$> GoldenError.fromJson? e
    | .error _ => .ok <$> j.getObjValAs? String "ast"
  let hir ← match ast, j.getObjVal? "hir_error" with
    | .error _, _ => pure none
    | .ok _, .ok e => (some ∘ .error) <$> GoldenError.fromJson? e
    | .ok _, .error _ => do
      let props ← propertiesFromJson? (← j.getObjVal? "props")
      pure (some (.ok (← Text.fromJson? j "hir", props)))
  return {
    pattern := ← j.getObjValAs? String "pattern", config, parser, translator,
    features := ← j.getObjValAs? (Array String) "features", ast, hir }

/-- Every record of `syntax.jsonl`. A record that does not decode is a failure. -/
def load : TestM (Array Record) := do
  let mut out := #[]
  for j in ← Golden.load "syntax" do
    match Record.fromJson? j with
    | .ok r => out := out.push r
    | .error e => fail "syntax/decode" s!"{e} in {j.compress}"
  return out

/-- The Rust name of an AST error kind, as the oracle records it. -/
def astKindName : Ast.ErrorKind → String
  | .captureLimitExceeded => "CaptureLimitExceeded"
  | .classEscapeInvalid => "ClassEscapeInvalid"
  | .classRangeInvalid => "ClassRangeInvalid"
  | .classRangeLiteral => "ClassRangeLiteral"
  | .classUnclosed => "ClassUnclosed"
  | .decimalEmpty => "DecimalEmpty"
  | .decimalInvalid => "DecimalInvalid"
  | .escapeHexEmpty => "EscapeHexEmpty"
  | .escapeHexInvalid => "EscapeHexInvalid"
  | .escapeHexInvalidDigit => "EscapeHexInvalidDigit"
  | .escapeUnexpectedEof => "EscapeUnexpectedEof"
  | .escapeUnrecognized => "EscapeUnrecognized"
  | .flagDanglingNegation => "FlagDanglingNegation"
  | .flagDuplicate _ => "FlagDuplicate"
  | .flagRepeatedNegation _ => "FlagRepeatedNegation"
  | .flagUnexpectedEof => "FlagUnexpectedEof"
  | .flagUnrecognized => "FlagUnrecognized"
  | .groupNameDuplicate _ => "GroupNameDuplicate"
  | .groupNameEmpty => "GroupNameEmpty"
  | .groupNameInvalid => "GroupNameInvalid"
  | .groupNameUnexpectedEof => "GroupNameUnexpectedEof"
  | .groupUnclosed => "GroupUnclosed"
  | .groupUnopened => "GroupUnopened"
  | .nestLimitExceeded _ => "NestLimitExceeded"
  | .repetitionCountInvalid => "RepetitionCountInvalid"
  | .repetitionCountDecimalEmpty => "RepetitionCountDecimalEmpty"
  | .repetitionCountUnclosed => "RepetitionCountUnclosed"
  | .repetitionMissing => "RepetitionMissing"
  | .specialWordBoundaryUnclosed => "SpecialWordBoundaryUnclosed"
  | .specialWordBoundaryUnrecognized => "SpecialWordBoundaryUnrecognized"
  | .specialWordOrRepetitionUnexpectedEof => "SpecialWordOrRepetitionUnexpectedEof"
  | .unicodeClassInvalid => "UnicodeClassInvalid"
  | .unsupportedBackreference => "UnsupportedBackreference"
  | .unsupportedLookAround => "UnsupportedLookAround"

/-- The AST features the parser handles: all of them since P2.5, so nothing is skipped. -/
def astSupported : List String :=
  ["empty", "literal", "dot", "assertion", "concat", "alternation", "group", "flags",
    "repetition", "class-perl", "class-unicode", "class-bracketed", "ignore-whitespace"]

/-- Compare the parser with one record: the printed AST, or the error's kind and span. -/
def compareAst (r : Record) : Option String :=
  match Ast.parse r.parser r.pattern, r.ast with
  | .ok ast, .ok want => if toString ast == want then none else s!"printed {ast}, want {want}"
  | .error e, .error want =>
    if astKindName e.kind == want.kind && e.span == want.span then none
    else s!"error {astKindName e.kind} at {repr e.span}, want {want.kind} at {repr want.span}"
  | .ok ast, .error want => s!"parsed as {ast}, want error {want.kind}"
  | .error e, .ok want => s!"error {astKindName e.kind} at {repr e.span}, want {want}"

/-- The tests of `ast/print.rs`: each pattern parses and prints as itself. The parser options
(octal) and the features each test needs, so it is skipped until the parser has them. -/
def printTests : List (String × Bool × List String × List String) := [
  ("print_literal", false, [], ["a", "\\[", "\\x61", "\\x7F", "\\u0061", "\\U00000061",
    "\\x{61}", "\\x{7F}", "\\u{61}", "\\U{61}", "\\a", "\\f", "\\t", "\\n", "\\r", "\\v",
    "(?x)\\ "]),
  ("print_literal", true, [], ["\\141"]),
  ("print_dot", false, [], ["."]),
  ("print_concat", false, [], ["ab", "abcde", "a(bcd)ef"]),
  ("print_alternation", false, [],
    ["a|b", "a|b|c|d|e", "|a|b|c|d|e", "|a|b|c|d|e|", "a(b|c|d)|e|f"]),
  ("print_assertion", false, [], ["^", "$", "\\A", "\\z", "\\b", "\\B"]),
  ("print_repetition", false, ["repetition"], ["a?", "a??", "a*", "a*?", "a+", "a+?", "a{5}",
    "a{5}?", "a{5,}", "a{5,}?", "a{5,10}", "a{5,10}?"]),
  ("print_flags", false, [], ["(?i)", "(?-i)", "(?s-i)", "(?-si)", "(?siUmux)"]),
  ("print_group", false, [], ["(?i:a)", "(?P<foo>a)", "(?<foo>a)", "(a)"]),
  ("print_class", false, ["class-bracketed", "class-perl", "class-unicode"],
    ["[abc]", "[a-z]", "[^a-z]", "[a-z0-9]", "[-a-z0-9]", "[-a-z0-9]", "[a-z0-9---]",
    "[a-z&&m-n]", "[[a-z&&m-n]]", "[a-z--m-n]", "[a-z~~m-n]", "[a-z[0-9]]", "[a-z[^0-9]]",
    "\\d", "\\D", "\\s", "\\S", "\\w", "\\W",
    "[[:alnum:]]", "[[:^alnum:]]", "[[:alpha:]]", "[[:^alpha:]]", "[[:ascii:]]",
    "[[:^ascii:]]", "[[:blank:]]", "[[:^blank:]]", "[[:cntrl:]]", "[[:^cntrl:]]",
    "[[:digit:]]", "[[:^digit:]]", "[[:graph:]]", "[[:^graph:]]", "[[:lower:]]",
    "[[:^lower:]]", "[[:print:]]", "[[:^print:]]", "[[:punct:]]", "[[:^punct:]]",
    "[[:space:]]", "[[:^space:]]", "[[:upper:]]", "[[:^upper:]]", "[[:word:]]",
    "[[:^word:]]", "[[:xdigit:]]", "[[:^xdigit:]]",
    "\\pL", "\\PL", "\\p{L}", "\\P{L}", "\\p{X=Y}", "\\P{X=Y}", "\\p{X:Y}", "\\P{X:Y}",
    "\\p{X!=Y}", "\\P{X!=Y}"])
]

/-- The tests of `error.rs`, ported literally (A-94: `Formatter` is ported). `assert_panic_message`
parses with `ast::parse::Parser::new()` and compares the error's `to_string`. -/
def assertPanicMessage (name pattern expected : String) : TestM Unit :=
  match Ast.parse {} pattern with
  | .ok _ => check name false "regex should not have parsed"
  | .error e => checkEq name (toString (Error.parse e)) expected.trimAscii.toString

def errorTests : TestM Unit := do
  -- regression_464: the formatter does not panic on a pattern that ends in `\n`.
  let ok := match Ast.parse {} "a{\n" with
    | .ok _ => false
    | .error e => !(toString (Error.parse e)).isEmpty
  check "error/regression_464" ok "parsed, or an empty message"
  assertPanicMessage "error/repetition_quantifier_expects_a_valid_decimal" "\\\\u{[^}]*}" "
regex parse error:
    \\\\u{[^}]*}
        ^
error: repetition quantifier expects a valid decimal
"
  -- Not in Rust: the two other shapes, as rg 15.2.0 prints them (session 493): a pattern over
  -- two lines (numbered lines between `~` lines), and an error with an auxiliary span.
  let divider := String.ofList (List.replicate 79 '~')
  assertPanicMessage "error/multi-line" "(?:a\n(b)" s!"
regex parse error:
{divider}
1: (?:a
   ^
2: (b)
{divider}
error: unclosed group
"
  assertPanicMessage "error/auxiliary span" "(?:(?i)(?i-i)" "
regex parse error:
    (?:(?i)(?i-i)
             ^ ^
error: duplicate flag
"

def runAst : TestM Unit := do
  errorTests
  let records ← load
  IO.println s!"syntax-ast: {records.size} golden records loaded"
  let errors := records.filter (·.ast matches .error _)
  check "syntax-ast/records" (records.size ≥ 2000 && errors.size ≥ 100)
    s!"{records.size} records, {errors.size} parse errors; want at least 2000 and 100"
  let mut compared := 0
  let mut agreed := 0
  for r in records do
    if !r.features.all astSupported.contains then
      skip
      continue
    compared := compared + 1
    match compareAst r with
    | none => agreed := agreed + 1; pass
    | some msg => fail s!"syntax-ast/{r.pattern.quote} {r.config.compress}" msg
  IO.println s!"syntax-ast: {agreed} of {compared} supported records agree"
  check "syntax-ast/floor" (agreed ≥ 1200) s!"only {agreed} records agree; want at least 1200"
  for (test, octal, needs, patterns) in printTests do
    if !needs.all astSupported.contains then
      skip patterns.length
      continue
    for p in patterns do
      match Ast.parse { octal } p with
      | .ok ast => checkEq s!"syntax-ast/{test} {p.quote}" (toString ast) p
      | .error e => fail s!"syntax-ast/{test} {p.quote}" s!"error {astKindName e.kind}"
  -- `parse_decimal` of `ast/parse.rs`, run on the sub-parser as the Rust test does, plus the
  -- two values around `u32::MAX` (the golden data only has a far larger one).
  let decimal (p : String) : String :=
    match Ast.Parse.run {} p Ast.Parse.parseDecimal with
    | .ok (.ok n) => toString n
    | .ok (.error e) | .error e =>
      s!"{astKindName e.kind} {e.span.start.offset}..{e.span.end.offset}"
  for (p, want) in [("123", "123"), ("0", "0"), ("01", "1"), ("-1", "DecimalEmpty 0..0"),
      ("", "DecimalEmpty 0..0"), ("9999999999", "DecimalInvalid 0..10"),
      ("4294967295", "4294967295"), ("4294967296", "DecimalInvalid 0..10")] do
    checkEq s!"syntax-ast/parse_decimal {p.quote}" (decimal p) want
  -- The successful cases of `parse_unicode_class` in `ast/parse.rs`, on the escape sub-parser.
  -- The printed AST cannot tell `\p{X!=Y}` from name `X!` with `=`, so these check the kind.
  -- The last two check the order `!=`, `:`, `=` in which `parse_unicode_class` splits.
  let named (op : Ast.ClassUnicodeOpKind) (n v : String) := Ast.ClassUnicodeKind.namedValue op n v
  for (p, negated, kind) in [("\\pN", false, .oneLetter 'N'), ("\\PN", true, .oneLetter 'N'),
      ("\\p{N}", false, .named "N"), ("\\P{N}", true, .named "N"),
      ("\\p{Greek}", false, .named "Greek"),
      ("\\p{scx:Katakana}", false, named .colon "scx" "Katakana"),
      ("\\p{scx=Katakana}", false, named .equal "scx" "Katakana"),
      ("\\p{scx!=Katakana}", false, named .notEqual "scx" "Katakana"),
      ("\\p{:}", false, named .colon "" ""), ("\\p{=}", false, named .equal "" ""),
      ("\\p{!=}", false, named .notEqual "" ""),
      ("\\p{a:b!=c}", false, named .notEqual "a:b" "c"),
      ("\\p{a=b:c}", false, named .colon "a=b" "c")] do
    let name := s!"syntax-ast/parse_unicode_class {p.quote}"
    match Ast.Parse.run {} p Ast.Parse.parseEscape with
    | .ok (.unicode cls) =>
      check name (cls.negated == negated && cls.kind == kind &&
        cls.span.start.offset == 0 && cls.span.end.offset == p.utf8ByteSize)
        s!"got {repr cls}"
    | .ok _ => fail name "not a Unicode class"
    | .error e => fail name s!"error {astKindName e.kind}"
  -- `CaptureLimitExceeded` needs 2^32 groups, so the parser starts with its capture index at
  -- the limit (expected values read from `next_capture_index`; Rust has no test for it).
  let atIndex (i : UInt32) (p : String) : String :=
    let m := do
      modify fun (st : Ast.Parse.Parser) => { st with captureIndex := i }
      Ast.Parse.parseWithComments
    match Ast.Parse.run {} p m with
    | .ok r => toString r.ast
    | .error e => s!"{astKindName e.kind} {e.span.start.offset}..{e.span.end.offset}"
  for (i, p, want) in [(0xFFFFFFFE, "(a)", "(a)"), (0xFFFFFFFF, "(a)", "CaptureLimitExceeded 0..1"),
      (0xFFFFFFFF, "x(?P<n>a)", "CaptureLimitExceeded 1..2"), (0xFFFFFFFF, "(?:a)", "(?:a)")] do
    checkEq s!"syntax-ast/capture_limit {i} {p.quote}" (atIndex i p) want

/-- The Rust name of an HIR error kind, as the oracle records it. -/
def hirKindName : Hir.ErrorKind → String
  | .unicodeNotAllowed => "UnicodeNotAllowed"
  | .invalidUtf8 => "InvalidUtf8"
  | .invalidLineTerminator => "InvalidLineTerminator"
  | .unicodePropertyNotFound => "UnicodePropertyNotFound"
  | .unicodePropertyValueNotFound => "UnicodePropertyValueNotFound"
  | .unicodePerlClassNotFound => "UnicodePerlClassNotFound"
  | .unicodeCaseUnavailable => "UnicodeCaseUnavailable"

/-- Compare the parser of `parser.rs` (both steps) with one record whose pattern parses: the
printed HIR and its properties, or the translation error's kind and span. -/
def compareHir (r : Record) (want : Except GoldenError (Text × Hir.Properties)) :
    Option String :=
  match ({ ast := r.parser, hir := r.translator } : Parser).parse r.pattern, want with
  | .error (.parse e), _ => some s!"parse error {astKindName e.kind}"
  | .ok hir, .ok (text, props) =>
    let printed := toString hir
    if !text.matches printed then some s!"printed {printed}"
    else if hir.props != props then some s!"properties {repr hir.props}, want {repr props}"
    else none
  | .error (.translate e), .error want =>
    if hirKindName e.kind == want.kind && e.span == want.span then none
    else s!"error {hirKindName e.kind} at {repr e.span}, want {want.kind} at {repr want.span}"
  | .ok hir, .error want => s!"translated to {hir}, want error {want.kind}"
  | .error (.translate e), .ok _ => s!"error {hirKindName e.kind} at {repr e.span}"

def runHir : TestM Unit := do
  let records ← load
  IO.println s!"syntax-hir: {records.size} golden records loaded"
  -- The FNV-1a test vectors, and `Text.matches` on both forms.
  checkEq "syntax-hir/fnv-empty" (Golden.fnv1a64 "".toUTF8) 0xcbf29ce484222325
  checkEq "syntax-hir/fnv-a" (Golden.fnv1a64 "a".toUTF8) 0xaf63dc4c8601ec8c
  checkEq "syntax-hir/fnv-foobar" (Golden.fnv1a64 "foobar".toUTF8) 0x85944171f73967e8
  check "syntax-hir/text-hashed" ((Text.hashed 6 0x85944171f73967e8).matches "foobar")
  check "syntax-hir/text-hashed-wrong" (!(Text.hashed 6 0x85944171f73967e8).matches "foobaz")
  check "syntax-hir/text-full" ((Text.full "a").matches "a" && !(Text.full "a").matches "b")
  let mut compared := 0
  let mut agreed := 0
  for r in records do
    -- A pattern that does not parse has no HIR; `syntax-ast` checks it.
    let some want := r.hir | continue
    compared := compared + 1
    match compareHir r want with
    | none => agreed := agreed + 1; pass
    | some msg => fail s!"syntax-hir/{r.pattern.quote} {r.config.compress}" msg
  IO.println s!"syntax-hir: {agreed} of {compared} records with an HIR agree"
  check "syntax-hir/floor" (agreed ≥ 400) s!"only {agreed} records agree; want at least 400"

end Tests.SyntaxGolden
