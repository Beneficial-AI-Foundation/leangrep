import Leangrep.GrepRegex.Config
import Leangrep.RegexSyntax.Hir.Print
import Tests.Harness

/-!
Suite `grep-regex` (PLAN.md P4.2): the `various` tests of `ast.rs`, `strip.rs` and `ban.rs`,
the `dot`, `literal` and `anchor` tests of `non_matching.rs`, and checks on `ConfiguredHIR`.
-/
namespace Tests.GrepRegex
open Tests
open Leangrep
open Leangrep.GrepRegex
open Leangrep.Matcher (LineTerminator ByteSet)

/-! ## `ast.rs` -/

def analysis (pattern : String) : AstAnalysis := (AstAnalysis.fromPattern pattern).get!

def checkAnalysis (pattern : String) (upper literal : Bool) : TestM Unit := do
  let x := analysis pattern
  checkEq s!"ast {pattern} any_uppercase" x.anyUppercase upper
  checkEq s!"ast {pattern} any_literal" x.anyLiteral literal

def astVarious : TestM Unit := do
  checkAnalysis "" false false
  checkAnalysis "foo" false true
  checkAnalysis "Foo" true true
  checkAnalysis "foO" true true
  checkAnalysis r"foo\\" false true
  checkAnalysis r"foo\w" false true
  checkAnalysis r"foo\S" false true
  checkAnalysis r"foo\p{Ll}" false true
  checkAnalysis r"foo[a-z]" false true
  checkAnalysis r"foo[A-Z]" true true
  checkAnalysis r"foo[\S\t]" false true
  checkAnalysis r"foo\\S" true true
  checkAnalysis r"\p{Ll}" false false
  checkAnalysis r"aBc\w" true true
  checkAnalysis r"a\u0061" false true
  -- Beyond Rust's test: a non-ASCII uppercase letter, and a non-letter.
  checkAnalysis "é" false true
  checkAnalysis "É" true true
  checkAnalysis "1" false true

/-! ## `strip.rs` -/

def roundtripLineTerm (pattern : String) (lineTerm : LineTerminator) : Except Error String := do
  let expr1 := match RegexSyntax.parse pattern with
    | .ok h => h
    | .error e => panic! s!"bad test pattern: {e}" -- unreachable: the test patterns are valid
  return toString (← stripFromMatch expr1 lineTerm)

def roundtrip (pattern : String) (byte : UInt8) : Except Error String :=
  roundtripLineTerm pattern (.byte byte)

def isErr : Except ε α → Bool
  | .error _ => true
  | .ok _ => false

instance : Repr Error := ⟨fun e _ => e.toString⟩

instance [BEq ε] [BEq α] : BEq (Except ε α) where
  beq
    | .ok a, .ok b => a == b
    | .error a, .error b => a == b
    | _, _ => false

def stripVarious : TestM Unit := do
  let nl := '\n'.toUInt8
  checkEq "strip [a\\n] \\n" (roundtrip r"[a\n]" nl) (.ok "a")
  checkEq "strip [a\\n] a" (roundtrip r"[a\n]" 'a'.toUInt8) (.ok "\n")
  checkEq "strip crlf [a\\n]" (roundtripLineTerm r"[a\n]" .crlf) (.ok "a")
  checkEq "strip crlf [a\\r]" (roundtripLineTerm r"[a\r]" .crlf) (.ok "a")
  checkEq "strip crlf [a\\r\\n]" (roundtripLineTerm r"[a\r\n]" .crlf) (.ok "a")
  checkEq "strip (?-u)\\s a" (roundtrip r"(?-u)\s" 'a'.toUInt8) (.ok r"(?-u:[\x09-\x0D\x20])")
  checkEq "strip (?-u)\\s \\n" (roundtrip r"(?-u)\s" nl) (.ok r"(?-u:[\x09\x0B-\x0D\x20])")
  for p in [r"\n", r"abc\n", r"\nabc", r"abc\nxyz", r"\x0A", r"\u000A", r"\U0000000A", r"\u{A}",
            "\n"] do
    check s!"strip err {p}" (isErr (roundtrip p nl))
  -- Beyond Rust's test: a class left empty by stripping, the error's kind, and a non-ASCII
  -- terminator.
  -- (`Hir.class` turns a one-element class into a literal, so these are built by hand.)
  let uni := RegexSyntax.Hir.ClassUnicode.new #[.new '\n' '\n']
  let byt := RegexSyntax.Hir.ClassBytes.new #[.new nl nl]
  check "strip err class {LF}"
    (isErr (stripFromMatchAscii ⟨.class (.unicode uni), .class (.unicode uni)⟩ nl))
  check "strip err byte class {LF}"
    (isErr (stripFromMatchAscii ⟨.class (.bytes byt), .class (.bytes byt)⟩ nl))
  check "strip err notAllowed"
    (match roundtrip r"a\nb" nl with | .error e => e.kind == .notAllowed "\n" | _ => false)
  check "strip non-ASCII terminator"
    (match roundtrip "a" 0xFF with | .error e => e.kind == .invalidLineTerminator 0xFF | _ => false)

/-! ## `ban.rs` -/

def banCheck (pattern : String) (byte : UInt8) : Bool :=
  match RegexSyntax.parse pattern with
  | .ok hir => isErr (Ban.check hir byte)
  | .error e => panic! s!"bad test pattern: {e}" -- unreachable: the test patterns are valid

def banVarious : TestM Unit := do
  for p in [r"\x00", r"a\x00", r"\x00b", r"a\x00b", r"\x00|ab", r"ab|\x00", r"\x00?", r"(\x00)",
            r"[\x00]", r"[^[^\x00]]"] do
    check s!"ban {p}" (banCheck p 0)
  check r"ban [^\x00]" !(banCheck r"[^\x00]" 0)
  check r"ban [\x00a]" !(banCheck r"[\x00a]" 0)

/-! ## `non_matching.rs` -/

def extract (pattern : String) : ByteSet :=
  match ({ hir := { utf8 := false } } : RegexSyntax.Parser).parse pattern with
  | .ok hir => nonMatchingBytes hir
  | .error e => panic! s!"bad test pattern: {e}" -- unreachable: the test patterns are valid

def sparse (set : ByteSet) : List Nat :=
  (List.range 256).filter fun b => set.contains b.toUInt8

def sparseExcept (except : List Nat) : List Nat :=
  (List.range 256).filter fun b => !except.contains b

def nonMatchingDot : TestM Unit := do
  checkEq "dot ." (sparse (extract "."))
    [10, 192, 193, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255]
  checkEq "dot (?s)." (sparse (extract "(?s)."))
    [192, 193, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255]
  checkEq "dot (?-u)." (sparse (extract "(?-u).")) [10]
  checkEq "dot (?s-u)." (sparse (extract "(?s-u).")) []

def nonMatchingLiteral : TestM Unit := do
  checkEq "literal a" (sparse (extract "a")) (sparseExcept ['a'.toNat])
  checkEq "literal ☃" (sparse (extract "☃")) (sparseExcept [0xE2, 0x98, 0x83])
  checkEq r"literal \xFF" (sparse (extract r"\xFF")) (sparseExcept [0xC3, 0xBF])
  checkEq r"literal (?-u)\xFF" (sparse (extract r"(?-u)\xFF")) (sparseExcept [0xFF])

def nonMatchingAnchor : TestM Unit := do
  for p in [r"^", r"$", r"\A", r"\z", r"(?m)^", r"(?m)$"] do
    checkEq s!"anchor {p}" (sparse (extract p)) (sparseExcept [10])

/-! ## `ConfiguredHIR` -/

def errKind : Except Error α → Option ErrorKind
  | .error e => some e.kind
  | .ok _ => none

/-- Does the regex built from `patterns` under `config` match `haystack`? -/
def isMatchOf (config : Config) (patterns : Array String) (haystack : String) : Except Error Bool := do
  let re ← (← config.buildMany patterns).toRegex
  return re.isMatch (RegexAutomata.Input.new haystack.toUTF8)

def matchesWith (f : ConfiguredHIR → ConfiguredHIR) (config : Config) (pattern : String)
    (haystack : String) : Except Error Bool := do
  let re ← (f (← config.buildMany #[pattern])).toRegex
  return re.isMatch (RegexAutomata.Input.new haystack.toUTF8)

def configured : TestM Unit := do
  let nl : LineTerminator := .byte '\n'.toUInt8
  -- Smart case.
  let smart : Config := { caseSmart := true }
  checkEq "smart foo FOO" (isMatchOf smart #["foo"] "FOO") (.ok true)
  checkEq "smart Foo FOO" (isMatchOf smart #["Foo"] "FOO") (.ok false)
  checkEq "smart [a-z] A" (isMatchOf smart #["[a-z]"] "A") (.ok true)
  checkEq r"smart \p{Ll} A" (isMatchOf smart #[r"\p{Ll}"] "A") (.ok false)
  checkEq "no smart foo FOO" (isMatchOf {} #["foo"] "FOO") (.ok false)
  checkEq "case_insensitive Foo fOO" (isMatchOf { caseInsensitive := true } #["Foo"] "fOO") (.ok true)
  checkEq "isCaseInsensitive smart off" (({} : Config).isCaseInsensitive (analysis "foo")) false
  checkEq "isCaseInsensitive smart" (smart.isCaseInsensitive (analysis "foo")) true
  -- Fixed strings.
  let fixed : Config := { fixedStrings := true }
  checkEq "fixed a.b a.b" (isMatchOf fixed #["a.b"] "a.b") (.ok true)
  checkEq "fixed a.b axb" (isMatchOf fixed #["a.b"] "axb") (.ok false)
  checkEq "fixed (a) (a)" (isMatchOf fixed #["(a"] "x(a") (.ok true)
  checkEq "fixed smart a.b A.B" (isMatchOf { fixed with caseSmart := true } #["a.b"] "A.B") (.ok true)
  checkEq "fixed smart a.b AxB" (isMatchOf { fixed with caseSmart := true } #["a.b"] "AxB") (.ok false)
  checkEq "isFixedStrings foo" (({} : Config).isFixedStrings #["foo", "bar"]) true
  checkEq "isFixedStrings fo+" (({} : Config).isFixedStrings #["foo", "fo+"]) false
  checkEq "isFixedStrings smart" (smart.isFixedStrings #["foo"]) false
  checkEq "isFixedStrings fixed meta" (fixed.isFixedStrings #["a.b"]) true
  checkEq "isFixedStrings fixed lineterm"
    ({ fixed with lineTerminator := some nl }.isFixedStrings #["a\nb"]) false
  checkEq "isFixedStrings lineterm"
    ({ lineTerminator := some nl : Config }.isFixedStrings #["a\nb"]) false
  checkEq "isFixedStrings crlf" ({ lineTerminator := some .crlf : Config }.isFixedStrings #["a\rb"])
    false
  checkEq "fixed literal hir" (toString ((({} : Config).buildMany #["foo", "bar"]).toOption.get!.hir))
    "(?:(?:foo)|(?:bar))"
  -- A line terminator in the pattern is an error.
  checkEq "lineterm fixed a\\nb"
    (errKind ({ fixed with lineTerminator := some nl }.buildMany #["a\nb"])) (some (.notAllowed "\n"))
  checkEq "lineterm regex a\\nb"
    (errKind ({ lineTerminator := some nl : Config }.buildMany #["a\nb"])) (some (.notAllowed "\n"))
  checkEq "lineterm regex escaped"
    (errKind ({ lineTerminator := some nl : Config }.buildMany #[r"a\nb"])) (some (.notAllowed "\n"))
  checkEq "lineterm crlf a\\rb"
    (errKind ({ lineTerminator := some .crlf : Config }.buildMany #["a\rb"])) (some (.notAllowed "\r"))
  checkEq r"lineterm \s stripped"
    (isMatchOf { lineTerminator := some nl } #[r"a\sb"] "a\nb") (.ok false)
  checkEq r"lineterm \s keeps space" (isMatchOf { lineTerminator := some nl } #[r"a\sb"] "a b") (.ok true)
  checkEq "error message" (Error.new (.notAllowed "\n")).toString
    "the literal \"\\n\" is not allowed in a regex"
  -- Several patterns.
  checkEq "many bar" (isMatchOf {} #["foo", "ba+r"] "xbaar") (.ok true)
  checkEq "many none" (isMatchOf {} #["foo", "ba+r"] "xbr") (.ok false)
  checkEq "many fixed" (isMatchOf fixed #["a+", "b"] "a+") (.ok true)
  -- Word and whole line.
  checkEq "word foobar" (matchesWith (·.intoWord) {} "foo" "foobar") (.ok false)
  checkEq "word ' foo '" (matchesWith (·.intoWord) {} "foo" " foo ") (.ok true)
  checkEq "word é" (matchesWith (·.intoWord) {} "foo" "éfoo") (.ok false)
  checkEq "word é ascii" (matchesWith (·.intoWord) { unicode := false } "foo" "éfoo") (.ok true)
  checkEq "whole line foo" (matchesWith (·.intoWholeLine) {} "foo" "foo") (.ok true)
  checkEq "whole line xfoo" (matchesWith (·.intoWholeLine) {} "foo" "xfoo") (.ok false)
  checkEq "whole line second line" (matchesWith (·.intoWholeLine) {} "foo" "x\nfoo\n") (.ok true)
  checkEq "whole line crlf" (matchesWith (·.intoWholeLine) { crlf := true } "foo" "foo\r\n") (.ok true)
  checkEq "whole line lf foo\\r" (matchesWith (·.intoWholeLine) {} "foo" "foo\r\n") (.ok false)
  -- `line_terminator`.
  let lt : Config := { lineTerminator := some nl }
  checkEq "line_terminator foo" ((lt.buildMany #["foo"]).toOption.get!.lineTerminator) (some nl)
  checkEq r"line_terminator \Afoo" ((lt.buildMany #[r"\Afoo"]).toOption.get!.lineTerminator) none
  checkEq "line_terminator (?m)^foo" ((lt.buildMany #["(?m)^foo"]).toOption.get!.lineTerminator)
    (some nl)
  -- Ban, octal, nest limit, size limit, syntax errors.
  checkEq "ban NUL" (errKind ({ ban := some 0 : Config }.buildMany #[r"a\x00"])) (some (.banned 0))
  checkEq "ban NUL in class" (errKind ({ ban := some 0 : Config }.buildMany #[r"[^a]"])) none
  checkEq "octal on" (isMatchOf { octal := true } #[r"\141"] "a") (.ok true)
  check "octal off" ((errKind (({} : Config).buildMany #[r"\141"])).isSome)
  check "nest limit" ((errKind ({ nestLimit := 1 : Config }.buildMany #["((a))"])).isSome)
  check "size limit"
    (match ({ sizeLimit := 10 : Config }.buildMany #["foo"]) >>= (·.toRegex) with
     | .error e => e.toString.startsWith "compiled regex exceeds size limit of 10"
     | .ok _ => false)
  check "syntax error" (match errKind (({} : Config).buildMany #["("]) with
    | some (.regex _) => true | _ => false)
  -- As in Rust, a pattern without meta characters skips the parser, so `x` does not apply.
  checkEq "ignore whitespace literal" (isMatchOf { ignoreWhitespace := true } #["a b"] "ab") (.ok false)
  checkEq "ignore whitespace" (isMatchOf { ignoreWhitespace := true } #["a b+"] "abb") (.ok true)
  checkEq "multi line" (isMatchOf { multiLine := true } #["^b"] "a\nb") (.ok true)
  checkEq "dot all" (isMatchOf { dotMatchesNewLine := true } #["a.b"] "a\nb") (.ok true)
  checkEq "non_matching_bytes" (((({} : Config).buildMany #["a"]).toOption.get!.nonMatchingBytes).contains
    'a'.toUInt8) false

def run : TestM Unit := do
  astVarious
  stripVarious
  banVarious
  nonMatchingDot
  nonMatchingLiteral
  nonMatchingAnchor
  configured

end Tests.GrepRegex
