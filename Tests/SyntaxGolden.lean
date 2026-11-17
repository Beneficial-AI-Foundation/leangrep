import Leangrep.RegexSyntax.Api
import Tests.Harness
import Tests.Golden

/-!
Suites `syntax-ast` and `syntax-hir`: the regex-syntax port against
`testdata/golden/syntax.jsonl` (PLAN.md P2.1; record format in TESTING.md section 3).

There is no parser or translator yet, so both suites decode every record and skip it.
P2.2 starts comparing in `runAst`, P2.11 in `runHir`; each compares only the records whose
`features` it supports and skips the rest.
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

def runAst : TestM Unit := do
  let records ← load
  IO.println s!"syntax-ast: {records.size} golden records loaded"
  let errors := records.filter (·.ast matches .error _)
  check "syntax-ast/records" (records.size ≥ 2000 && errors.size ≥ 100)
    s!"{records.size} records, {errors.size} parse errors; want at least 2000 and 100"
  -- Nothing to compare yet: P2.2 adds the parser.
  skip records.size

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
  -- Nothing to compare yet: P2.11 adds the translator.
  skip records.size

end Tests.SyntaxGolden
