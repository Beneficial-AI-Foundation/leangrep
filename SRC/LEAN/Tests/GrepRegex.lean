import CODE.Leangrep.GrepRegex
import CODE.Leangrep.RegexSyntax.Hir.Print
import CODE.Leangrep.RegexSyntax.Parser
import CODE.Leangrep.Searcher
import Tests.Harness
import Tests.SearcherFresh
import Tests.SearcherUtil

/-!
Suite `grep-regex` (PLAN.md P4.2, P4.3): the `various` tests of `ast.rs`, `strip.rs` and `ban.rs`,
the `dot`, `literal` and `anchor` tests of `non_matching.rs`, checks on `ConfiguredHIR`, the
tests of `matcher.rs` and checks on the builder's options, and (P12.6) the 14 tests of
`literal.rs`, the two assertions of `matcher.rs`'s `candidate_lines` (`#[ignore]` in Rust,
"once inner literal extraction works"; it passes here), and searches through
`Searcher.searchSliceFresh` with the inner-literal regex on and forced off (`inner ...`, not Rust
tests: each asserts whether the regex exists, so the candidate path is known to run).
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
    (match ({ sizeLimit := 10 : Config }.buildMany #["fo+"]) >>= (·.toRegex) with
     | .error e => e.toString.startsWith "compiled regex exceeds size limit of 10"
     | .ok _ => false)
  -- D-026 (P12.5): a plain literal is searched by `meta`'s `Pre` strategy, which builds no
  -- NFA, so the limit does not apply (rg 15.2.0 searches `foo` with `--regex-size-limit 0`).
  check "size limit: literal"
    (({ sizeLimit := 10 : Config }.buildMany #["foo"]) >>= (·.toRegex)).toOption.isSome
  check "syntax error" (match errKind (({} : Config).buildMany #["("]) with
    | some (.regex _) => true | _ => false)
  -- As in Rust, a pattern without meta characters skips the parser, so `x` does not apply.
  checkEq "ignore whitespace literal" (isMatchOf { ignoreWhitespace := true } #["a b"] "ab") (.ok false)
  checkEq "ignore whitespace" (isMatchOf { ignoreWhitespace := true } #["a b+"] "abb") (.ok true)
  checkEq "multi line" (isMatchOf { multiLine := true } #["^b"] "a\nb") (.ok true)
  checkEq "dot all" (isMatchOf { dotMatchesNewLine := true } #["a.b"] "a\nb") (.ok true)
  checkEq "non_matching_bytes" (((({} : Config).buildMany #["a"]).toOption.get!.nonMatchingBytes).contains
    'a'.toUInt8) false

/-! ## `matcher.rs` -/

open Leangrep.Matcher (Match LineMatchKind NoError)

def B : RegexMatcherBuilder := .new

def okNE : Except NoError α → α
  | .ok a => a
  | .error e => nomatch e

/-- A search of `m` on a new cache, as the plain searches were before the cache (P17.6a): the
result, with the cache dropped. -/
def fresh {Mt Ct Cc α : Type} [Leangrep.Matcher Mt Ct NoError Cc] (m : Mt)
    (f : Mt → Cc → Cc × Except NoError α) : α :=
  okNE (f m (Leangrep.Matcher.newCache m)).2

/-- Build, then `is_match`; `none` if the build failed. -/
def isMatchB (b : RegexMatcherBuilder) (pattern haystack : String) : Option Bool :=
  (b.build pattern).toOption.map fun m => fresh m (Leangrep.Matcher.isMatch · haystack.toUTF8 ·)

def built (b : RegexMatcherBuilder) (pattern : String) : RegexMatcher :=
  match b.build pattern with
  | .ok m => m
  | .error e => panic! s!"bad test pattern: {e}" -- unreachable: the test patterns are valid

def matcherWord : TestM Unit := do
  checkEq "matcher/word 1" (isMatchB { config.word := true } "-2" "abc -2 foo") (some true)
  checkEq "matcher/word 2" (isMatchB { config.word := false } r"\b-2\b" "abc -2 foo") (some false)

def matcherLineTerminator : TestM Unit := do
  checkEq "matcher/line_terminator 1" (isMatchB B r"abc\sxyz" "abc\nxyz") (some true)
  checkEq "matcher/line_terminator 2"
    (isMatchB (B.lineTerminator (some '\n'.toUInt8)) r"abc\sxyz" "abc\nxyz") (some false)

def matcherLineTerminatorError : TestM Unit :=
  check "matcher/line_terminator_error" (isErr ((B.lineTerminator (some '\n'.toUInt8)).build r"a\nz"))

def matcherLineTerminatorCrlf : TestM Unit := do
  checkEq "matcher/line_terminator_crlf 1" (isMatchB { config.multiLine := true } r"abc$" "abc\n") (some true)
  checkEq "matcher/line_terminator_crlf 2" (isMatchB { config.multiLine := true } r"abc$" "abc\r\n") (some false)
  checkEq "matcher/line_terminator_crlf 3"
    (isMatchB (({ config.multiLine := true } : RegexMatcherBuilder).crlf true) r"abc$" "abc\r\n") (some true)

def matcherCaseSmart : TestM Unit := do
  checkEq "matcher/case_smart 1" (isMatchB { config.caseSmart := true } "abc" "ABC") (some true)
  checkEq "matcher/case_smart 2" (isMatchB { config.caseSmart := true } "aBc" "ABC") (some false)

def lt (m : RegexMatcher) : Option LineTerminator := Leangrep.Matcher.lineTerminator m

def builderOptions : TestM Unit := do
  checkEq "builder case_insensitive" (isMatchB { config.caseInsensitive := true } "abc" "xAbC") (some true)
  checkEq "builder case sensitive" (isMatchB B "abc" "ABC") (some false)
  checkEq "builder multi_line" (isMatchB { config.multiLine := true } "^b" "a\nb") (some true)
  checkEq "builder not multi_line" (isMatchB B "^b" "a\nb") (some false)
  checkEq "builder dot_matches_new_line" (isMatchB { config.dotMatchesNewLine := true } "a.b" "a\nb") (some true)
  checkEq "builder swap_greed" (fresh (built { config.swapGreed := true } "a+") (Leangrep.Matcher.find · "aaa".toUTF8 ·))
    (some (Match.new 0 1))
  checkEq "builder ignore_whitespace" (isMatchB { config.ignoreWhitespace := true } "a b+" "abb") (some true)
  checkEq "builder unicode off" (isMatchB { config.unicode := false } r"\w" "é") (some false)
  checkEq "builder unicode on" (isMatchB B r"\w" "é") (some true)
  checkEq "builder octal" (isMatchB { config.octal := true } r"\141" "a") (some true)
  check "builder no octal" (isErr (B.build r"\141"))
  check "builder size_limit" (isErr (({ config.sizeLimit := 100 } : RegexMatcherBuilder).build r"\pL"))
  check "builder nest_limit" (isErr (({ config.nestLimit := 1 } : RegexMatcherBuilder).build "(a(b))"))
  checkEq "builder dfa_size_limit ignored" (isMatchB { config.dfaSizeLimit := 1 } "a" "a") (some true)
  checkEq "builder word no match" (isMatchB { config.word := true } "foo" "foobar") (some false)
  checkEq "builder word match" (isMatchB { config.word := true } "foo" "a foo.") (some true)
  checkEq "builder whole_line" (isMatchB { config.wholeLine := true } "abc" "xabc") (some false)
  checkEq "builder whole_line match" (isMatchB { config.wholeLine := true } "abc" "x\nabc\ny") (some true)
  checkEq "builder whole_line over word" (isMatchB { config.wholeLine := true, config.word := true } "-2" "-2")
    (some true)
  checkEq "builder whole_line over word, no match"
    (isMatchB { config.wholeLine := true, config.word := true } "abc" "x abc") (some false)
  checkEq "builder fixed_strings" (isMatchB { config.fixedStrings := true } "a.c" "abc") (some false)
  checkEq "builder fixed_strings match" (isMatchB { config.fixedStrings := true } "a.c" "xa.c") (some true)
  checkEq "builder build_many" ((B.buildMany #["foo", "bar"]).toOption.map
    fun m => fresh m (Leangrep.Matcher.find · "xbar".toUTF8 ·)) (some (some (Match.new 1 4)))
  checkEq "builder build_literals" ((B.buildLiterals #["a.", "b"]).toOption.map
    fun m => fresh m (Leangrep.Matcher.isMatch · "ax".toUTF8 ·)) (some true)
  checkEq "builder invalid line terminator" (errKind ((B.lineTerminator (some 0x80)).build "a+"))
    (some (.invalidLineTerminator 0x80))
  -- As in Rust, a pattern without meta characters skips stripping, so nothing checks the byte.
  check "builder invalid line terminator, fixed string" (!isErr ((B.lineTerminator (some 0x80)).build "a"))
  checkEq "builder line terminator kept" (lt (built (B.lineTerminator (some '\n'.toUInt8)) "a"))
    (some (.byte '\n'.toUInt8))
  checkEq "builder new_line_matcher" ((RegexMatcher.newLineMatcher "a").toOption.map lt) (some (some (.byte '\n'.toUInt8)))
  checkEq "builder line terminator none" (lt (built B "a")) none
  checkEq "builder haystack anchor drops line terminator"
    (lt (built (B.lineTerminator (some '\n'.toUInt8)) r"\Aa")) none
  checkEq "builder crlf line terminator" (lt (built (B.crlf true) "a")) (some .crlf)
  checkEq "builder crlf then no line terminator" (lt (built ((B.crlf true).lineTerminator none) "a")) none
  checkEq "builder crlf without line terminator still CRLF anchors"
    (isMatchB ((({ config.multiLine := true } : RegexMatcherBuilder).crlf true).lineTerminator none) r"abc$" "abc\r\n")
    (some true)
  checkEq "builder crlf off" (lt (built ((B.crlf true).crlf false) "a")) none
  check "builder crlf bans \\r" (isErr ((B.crlf true).build r"a\rb"))
  checkEq "builder ban_byte" (errKind (({ config.ban := some 0 } : RegexMatcherBuilder).build r"a\x00"))
    (some (.banned 0))
  -- The `Matcher` methods.
  let m := built B r"(a)(?P<x>b)"
  checkEq "matcher capture_count" (Leangrep.Matcher.captureCount m) 3
  checkEq "matcher capture_index" (Leangrep.Matcher.captureIndex m "x") (some 2)
  checkEq "matcher capture_index missing" (Leangrep.Matcher.captureIndex m "y") none
  let caps := okNE (Leangrep.Matcher.newCaptures m)
  let (caps, found) := fresh m (Leangrep.Matcher.captures · "zab".toUTF8 caps ·)
  check "matcher captures found" found
  checkEq "matcher captures len" (Leangrep.Matcher.Captures.len caps) 3
  checkEq "matcher captures group 2" (Leangrep.Matcher.Captures.get caps 2) (some (Match.new 2 3))
  let (_, found) := fresh m (Leangrep.Matcher.capturesAt · "zab".toUTF8 2 caps ·)
  check "matcher captures_at past match" (!found)
  checkEq "matcher find_at" (fresh (built B "a") (Leangrep.Matcher.findAt · "aba".toUTF8 1 ·)) (some (Match.new 2 3))
  -- Rust's `search_half` without `earliest` reports the leftmost-first end.
  checkEq "matcher shortest_match" (fresh (built B "a+") (Leangrep.Matcher.shortestMatch · "baaa".toUTF8 ·)) (some 4)
  checkEq "matcher shortest_match_at none" (fresh (built B "a") (Leangrep.Matcher.shortestMatchAt · "ab".toUTF8 1 ·)) none
  let nmb := Leangrep.Matcher.nonMatchingBytes (built B "a")
  checkEq "matcher non_matching_bytes" (nmb.map fun s => (s.contains 'a'.toUInt8, s.contains 'b'.toUInt8))
    (some (false, true))
  checkEq "matcher find_candidate_line" (fresh (built B "b") (Leangrep.Matcher.findCandidateLine · "ab\n".toUTF8 ·))
    (some (LineMatchKind.confirmed 2))
  checkEq "matcher find_candidate_line none" (fresh (built B "c") (Leangrep.Matcher.findCandidateLine · "ab".toUTF8 ·))
    none
  -- `api`
  checkEq "api build" ((api.build { caseInsensitive := true } "A").toOption.map
    fun m => fresh m (Leangrep.Matcher.isMatch · "a".toUTF8 ·)) (some true)
  checkEq "api build_many" ((api.buildMany {} #["x", "y"]).toOption.map
    fun m => fresh m (Leangrep.Matcher.isMatch · "y".toUTF8 ·)) (some true)
  check "api error" (isErr (api.build {} "("))

/-! ## `literal.rs` -/

section LiteralTests
open Leangrep.RegexSyntax.Hir.Literal (Literal Seq)

/-- `e`: the inner literals of `pattern`, parsed with `utf8(false)`. -/
def e (pattern : String) : Seq :=
  match ({ hir := { utf8 := false } } : RegexSyntax.Parser).parse pattern with
  | .ok hir => Extractor.new.extractUntagged hir
  | .error err => panic! s!"bad test pattern: {err}" -- unreachable: the test patterns are valid

def E (x : String) : Literal := Literal.exact? x.toUTF8
def I (x : String) : Literal := Literal.inexact x.toUTF8
def seq (lits : List Literal) : Seq := Seq.fromIter lits.toArray
def inexact (lits : List Literal) : Seq := Seq.fromIter lits.toArray
def exact (xs : List String) : Seq := Seq.new (xs.map String.toUTF8).toArray
def inf : Seq := Seq.infinite

/-- Rust's `assert_eq!(expected, e(pattern))`, named after the test and the pattern. -/
def lit (test pattern : String) (expected : Seq) : TestM Unit :=
  checkEq s!"literal/{test} {pattern}" (e pattern) expected

def literalVarious : TestM Unit := do
  lit "various" r"foo" (seq [E "foo"])
  lit "various" r"[a-z]foo[a-z]" (seq [I "foo"])
  lit "various" r"[a-z](foo)(bar)[a-z]" (seq [I "foobar"])
  lit "various" r"[a-z]([a-z]foo)(bar[a-z])[a-z]" (seq [I "foo"])
  lit "various" r"[a-z]([a-z]foo)([a-z]foo)[a-z]" (seq [I "foo"])
  lit "various" r"(\d{1,3}\.){3}\d{1,3}" (seq [I "."])
  lit "various" r"[a-z]([a-z]foo){3}[a-z]" (seq [I "foo"])
  lit "various" r"[a-z](foo[a-z]){3}[a-z]" (seq [I "foo"])
  lit "various" r"[a-z]([a-z]foo[a-z]){3}[a-z]" (seq [I "foo"])
  lit "various" r"[a-z]([a-z]foo){3}(bar[a-z]){3}[a-z]" (seq [I "foo"])

def literalHeuristics : TestM Unit := do
  lit "heuristics" r"[a-z]+(ab|cd|ef)[a-z]+hiya[a-z]+" (seq [I "hiya"])
  lit "heuristics" r"[a-z]+(abc|def|ghi)[a-z]+hiya[a-z]+" (seq [I "abc", I "def", I "ghi"])

def literalLiteral : TestM Unit := do
  lit "literal" "a" (exact ["a"])
  lit "literal" "aaaaa" (exact ["aaaaa"])
  lit "literal" "(?i-u)a" (exact ["A", "a"])
  lit "literal" "(?i-u)ab" (exact ["AB", "Ab", "aB", "ab"])
  lit "literal" "ab(?i-u)c" (exact ["abC", "abc"])
  lit "literal" r"(?-u:\xFF)" inf
  lit "literal" r"Z" (exact ["Z"])
  lit "literal" "☃" (exact ["☃"])
  lit "literal" "(?i)☃" (exact ["☃"])
  lit "literal" "☃☃☃☃☃" (exact ["☃☃☃☃☃"])
  lit "literal" "Δ" (exact ["Δ"])
  lit "literal" "δ" (exact ["δ"])
  lit "literal" "(?i)Δ" (exact ["Δ", "δ"])
  lit "literal" "(?i)δ" (exact ["Δ", "δ"])
  lit "literal" "(?i)S" (exact ["S", "s", "ſ"])
  lit "literal" "(?i)s" (exact ["S", "s", "ſ"])
  lit "literal" "(?i)ſ" (exact ["S", "s", "ſ"])
  let letters := "ͱͳͷΐάέήίΰαβγδεζηθικλμνξοπρςστυφχψωϊϋ"
  lit "literal" letters (exact [letters])

def literalClass : TestM Unit := do
  lit "class" "[abc]" (exact ["a", "b", "c"])
  lit "class" "a[123]b" (exact ["a1b", "a2b", "a3b"])
  lit "class" "[εδ]" (exact ["δ", "ε"])
  lit "class" r"(?i)[εδ]" (exact ["Δ", "Ε", "δ", "ε", "ϵ"])

def literalLook : TestM Unit := do
  for p in [r"a\Ab", r"a\zb", r"a(?m:^)b", r"a(?m:$)b", r"a\bb", r"a\Bb", r"a(?-u:\b)b",
            r"a(?-u:\B)b", r"^ab", r"$ab", r"(?m:^)ab", r"(?m:$)ab", r"\bab", r"\Bab",
            r"(?-u:\b)ab", r"(?-u:\B)ab", r"ab^", r"ab$", r"ab(?m:^)", r"ab(?m:$)", r"ab\b",
            r"ab\B", r"ab(?-u:\b)", r"ab(?-u:\B)"] do
    lit "look" p (exact ["ab"])
  lit "look" r"^aZ*b" (seq [I "aZ", E "ab"])

def literalRepetition : TestM Unit := do
  lit "repetition" r"a?" inf
  lit "repetition" r"a??" inf
  lit "repetition" r"a*" inf
  lit "repetition" r"a*?" inf
  lit "repetition" r"a+" (inexact [I "a"])
  lit "repetition" r"(a+)+" (inexact [I "a"])
  lit "repetition" r"aZ{0}b" (exact ["ab"])
  lit "repetition" r"aZ?b" (exact ["aZb", "ab"])
  lit "repetition" r"aZ??b" (exact ["ab", "aZb"])
  lit "repetition" r"aZ*b" (inexact [I "aZ", E "ab"])
  lit "repetition" r"aZ*?b" (inexact [E "ab", I "aZ"])
  lit "repetition" r"aZ+b" (inexact [I "aZ"])
  lit "repetition" r"aZ+?b" (inexact [I "aZ"])
  lit "repetition" r"aZ{2}b" (exact ["aZZb"])
  lit "repetition" r"aZ{2,3}b" (inexact [I "aZZ"])
  lit "repetition" r"(abc)?" inf
  lit "repetition" r"(abc)??" inf
  lit "repetition" r"a*b" (inexact [I "a", E "b"])
  lit "repetition" r"a*?b" (inexact [E "b", I "a"])
  lit "repetition" r"ab+" (inexact [I "ab"])
  lit "repetition" r"a*b+" (inexact [I "a", I "b"])
  lit "repetition" r"a*b*c" (inexact [I "a", I "b", E "c"])
  lit "repetition" r"(a+)?(b+)?c" (inexact [I "a", I "b", E "c"])
  lit "repetition" r"(a+|)(b+|)c" (inexact [I "a", I "b", E "c"])
  lit "repetition" r"a*b*c*" inf
  lit "repetition" r"a*b*c+" (inexact [I "a", I "b", I "c"])
  lit "repetition" r"a*b+c" (inexact [I "a", I "b"])
  lit "repetition" r"a*b+c*" (inexact [I "a", I "b"])
  lit "repetition" r"ab*" (inexact [I "ab", E "a"])
  lit "repetition" r"ab*c" (inexact [I "ab", E "ac"])
  lit "repetition" r"ab+" (inexact [I "ab"])
  lit "repetition" r"ab+c" (inexact [I "ab"])
  lit "repetition" r"z*azb" (inexact [I "z", E "azb"])
  lit "repetition" r"[ab]{3}" (exact ["aaa", "aab", "aba", "abb", "baa", "bab", "bba", "bbb"])
  lit "repetition" r"[ab]{3,4}"
    (inexact [I "aaa", I "aab", I "aba", I "abb", I "baa", I "bab", I "bba", I "bbb"])

def literalConcat : TestM Unit := do
  lit "concat" r"abc()xyz" (exact ["abcxyz"])
  lit "concat" r"(abc)(xyz)" (exact ["abcxyz"])
  lit "concat" r"abc()mno()xyz" (exact ["abcmnoxyz"])
  lit "concat" r"abc[a&&b]xyz" inf
  lit "concat" r"abc[a&&b]*xyz" (exact ["abcxyz"])

def literalAlternation : TestM Unit := do
  lit "alternation" r"abc|mno|xyz" (exact ["abc", "mno", "xyz"])
  lit "alternation" r"abc|mZ*o|xyz" (inexact [E "abc", I "mZ", E "mo", E "xyz"])
  lit "alternation" r"abc|M[a&&b]N|xyz" (exact ["abc", "xyz"])
  lit "alternation" r"abc|M[a&&b]*N|xyz" (exact ["abc", "MN", "xyz"])
  lit "alternation" r"(?:|aa)aaa" (exact ["aaa"])
  lit "alternation" r"(?:|aa)(?:aaa)*" inf
  lit "alternation" r"(?:|aa)(?:aaa)*?" inf
  lit "alternation" r"a|b*" inf
  lit "alternation" r"a|b+" (inexact [E "a", I "b"])
  lit "alternation" r"a*b|c" (inexact [I "a", E "b", E "c"])
  lit "alternation" r"a|(?:b|c*)" inf
  lit "alternation" r"(a|b)*c|(a|ab)*c" (inexact [I "a", I "b", E "c"])
  lit "alternation" r"(ab|cd)(ef|gh)" (exact ["abef", "abgh", "cdef", "cdgh"])
  lit "alternation" r"(ab|cd)(ef|gh)(ij|kl)"
    (exact ["abefij", "abefkl", "abghij", "abghkl", "cdefij", "cdefkl", "cdghij", "cdghkl"])

def literalImpossible : TestM Unit := do
  lit "impossible" r"[a&&b]" inf
  lit "impossible" r"a[a&&b]" inf
  lit "impossible" r"[a&&b]b" inf
  lit "impossible" r"a[a&&b]b" inf
  lit "impossible" r"a|[a&&b]|b" (exact ["a", "b"])
  lit "impossible" r"a|c[a&&b]|b" (exact ["a", "b"])
  lit "impossible" r"a|[a&&b]d|b" (exact ["a", "b"])
  lit "impossible" r"a|c[a&&b]d|b" (exact ["a", "b"])
  lit "impossible" r"[a&&b]*" inf
  lit "impossible" r"M[a&&b]*N" (exact ["MN"])

def literalAnything : TestM Unit := do
  for p in [r".", r"(?s).", r"[A-Za-z]", r"[A-Z]", r"[A-Z]{0}", r"[A-Z]?", r"[A-Z]*",
            r"[A-Z]+"] do
    lit "anything" p inf
  lit "anything" r"1[A-Z]" (seq [I "1"])
  lit "anything" r"1[A-Z]2" (seq [I "1"])
  lit "anything" r"[A-Z]+123" (seq [I "123"])
  lit "anything" r"[A-Z]+123[A-Z]+" (seq [I "123"])
  lit "anything" r"1|[A-Z]|3" inf
  lit "anything" r"1|2[A-Z]|3" (seq [E "1", I "2", E "3"])
  lit "anything" r"1|[A-Z]2[A-Z]|3" (seq [E "1", I "2", E "3"])
  lit "anything" r"1|[A-Z]2|3" (seq [E "1", I "2", E "3"])
  lit "anything" r"1|2[A-Z]3|4" (seq [E "1", I "2", E "4"])
  lit "anything" r"(?:|1)[A-Z]2" (seq [I "2"])
  lit "anything" r"a.z" (inexact [I "a"])

def literalEmpty : TestM Unit := do
  for p in [r"", r"^", r"$", r"(?m:^)", r"(?m:$)", r"\b", r"\B", r"(?-u:\b)", r"(?-u:\B)"] do
    lit "empty" p inf

def literalCrazyRepeats : TestM Unit := do
  lit "crazy_repeats" r"(?:){4294967295}" inf
  lit "crazy_repeats" r"(?:){64}{64}{64}{64}{64}{64}" inf
  lit "crazy_repeats" r"x{0}{4294967295}" inf
  lit "crazy_repeats" r"(?:|){4294967295}" inf
  lit "crazy_repeats" r"(?:){8}{8}{8}{8}{8}{8}{8}{8}{8}{8}{8}{8}{8}{8}" inf
  lit "crazy_repeats" r"a{8}{8}{8}{8}{8}{8}{8}{8}{8}{8}{8}{8}{8}{8}"
    (inexact [I (String.ofList (List.replicate 100 'a'))])

def literalOptimize : TestM Unit := do
  lit "optimize" r"foobarfoobar|foobar|foobarzfoobar|foobarfoobar" (seq [I "foobar"])
  lit "optimize" r"abba|akka|abccba" (exact ["abba", "akka", "abccba"])
  lit "optimize" r"sam|samwise" (seq [E "sam"])
  lit "optimize" r"foobarfoo|foo||foozfoo|foofoo" inf
  lit "optimize" r"foobarfoo|foo| |foofoo" inf

def literalCaseInsensitiveAlternation : TestM Unit :=
  lit "case_insensitive_alternation" r"(?i:e.x|ex)" (seq [I "X", I "x"])

end LiteralTests

/-! ## `matcher.rs`'s `candidate_lines` and the inner-literal regex in a search -/

def isConfirmed : Option LineMatchKind → Bool
  | some (.confirmed _) => true
  | _ => false

def isCandidate : Option LineMatchKind → Bool
  | some (.candidate _) => true
  | _ => false

def matcherCandidateLines : TestM Unit := do
  let m := built B r"\wfoo\s"
  check "matcher/candidate_lines 1"
    (isConfirmed (fresh m (Leangrep.Matcher.findCandidateLine · "afoo ".toUTF8 ·)))
  let m := built (B.lineTerminator (some '\n'.toUInt8)) r"\wfoo\s"
  check "matcher/candidate_lines 2"
    (isCandidate (fresh m (Leangrep.Matcher.findCandidateLine · "afoo ".toUTF8 ·)))

/-- The searcher's output through `KitchenSink`, or the error. -/
def searchOut {Mt Ct Et Cc : Type} [Leangrep.Matcher Mt Ct Et Cc] [ToString Et]
    (cfg : Searcher.Config) (m : Mt) (haystack : ByteArray) : String :=
  match cfg.build.searchSliceFresh m haystack Tests.SearcherUtil.KitchenSink.new (m := Id) with
  | .ok sink => String.fromUTF8? sink.out |>.getD s!"{sink.out.data}"
  | .error err => s!"error: {err}"

/-- Search `haystack` with the inner-literal regex on and forced off, under several searcher
configurations, and require the same output. `fast` says whether the regex must exist. -/
def innerCompare (name : String) (b : RegexMatcherBuilder) (pattern : String) (fast : Bool)
    (haystack : ByteArray) : TestM Unit := do
  let on := built b pattern
  checkEq s!"inner {name}: fast line regex exists" on.fastLineRegex.isSome fast
  let off := { on with fastLineRegex := none }
  let lineTerm := (Leangrep.Matcher.lineTerminator on).getD default
  let cfgs : List (String × Searcher.Config) := [
    ("plain", { lineTerm }),
    ("invert", { lineTerm, invertMatch := true }),
    ("context", { lineTerm, beforeContext := 1, afterContext := 1 }),
    ("max 1", { lineTerm, maxMatches := some 1 }),
    ("passthru", { lineTerm, passthru := true }),
    ("multi-line", { lineTerm, multiLine := true })]
  for (cname, cfg) in cfgs do
    checkEq s!"inner {name} ({cname})" (searchOut cfg on haystack) (searchOut cfg off haystack)

def innerLiterals : TestM Unit := do
  let nl := B.lineTerminator (some '\n'.toUInt8)
  let bs (s : String) := s.toUTF8
  -- The bench patterns (PLAN.md P12.1) and their shapes.
  let text := bs "x Error y\nfoo Error\n  Error  \nError bar baz\nnone here\nError\nErrors are\n\
    a\tError\tb Error c\nUtf8Sequences and LookMatcher\nfooError\n"
  innerCompare "surrounding words" nl r"\w+\s+Error\s+\w+" true text
  innerCompare "suffix" nl r"[A-Z]+Error" true text
  innerCompare "only matching" nl r"(\w+)Error" true text
  innerCompare "word" { nl with config.word := true } "Error" true text
  innerCompare "word, accelerated literal" { nl with config.word := true } "Utf8Sequences" true text
  innerCompare "no literal" nl r"\w{5}\s+\w{5}" false text
  innerCompare "literal (Pre)" nl "Error" false text
  innerCompare "alternation of literals" nl "Utf8Sequences|LookMatcher" false text
  innerCompare "case insensitive" { nl with config.caseInsensitive := true } "error" true text
  -- False candidates: the literal without the rest, on most lines.
  let falseCands := bs "afoo\nfoo \n foo\nxfoo \nfoofoo\nafoo b\n"
  innerCompare "false candidates" nl r"\wfoo\s" true falseCands
  -- Several candidates on one line, the match after the first.
  innerCompare "several on a line" nl r"\wfoo\s" true (bs "foo foo afoo afoo x\nfoo\n")
  -- An unterminated last line, and one with only a candidate.
  innerCompare "unterminated" nl r"\wfoo\s" true (bs "zzz\nafoo b")
  innerCompare "unterminated candidate" nl r"\wfoo\s" true (bs "afoo b\nafoo")
  -- A lone CR is not a line terminator: the candidate's line spans it.
  innerCompare "lone CR" nl r"\wfoo\s" true (bs "a\rbfoo \rc\nfoo\r\n")
  -- CRLF: `\s` cannot match `\r` or `\n` there.
  innerCompare "crlf" (B.crlf true) r"\wfoo\s" true (bs "afoo\r\nbfoo x\r\nafoo\rx\r\n")
  -- Invalid UTF-8 around and inside candidate lines.
  innerCompare "invalid UTF-8" nl r"\wfoo\s" true
    (ByteArray.mk #[0xFF, 0x61, 0x66, 0x6F, 0x6F, 0x20, 0x0A, 0xC3, 0x66, 0x6F, 0x6F, 0x20, 0x0A,
      0x62, 0x66, 0x6F, 0x6F, 0xFE, 0x0A])
  -- An empty haystack and a haystack of terminators.
  innerCompare "empty" nl r"\wfoo\s" true ByteArray.empty
  innerCompare "terminators" nl r"\wfoo\s" true (bs "\n\n\n")
  -- Without a line terminator (as rg's `-U`), there is no inner-literal regex.
  innerCompare "no line terminator" B r"\wfoo\s" false (bs "afoo \nb")
  -- The inner-literal regex reports offsets relative to the haystack it is given.
  let m := built nl r"\wfoo\s"
  checkEq "inner candidate offset"
    (fresh m (Leangrep.Matcher.findCandidateLine · (bs "zz\nafoo\n") ·))
    (some (LineMatchKind.candidate 7))

/-! ## Haystack windows (P12.8b)

`findWindow` and `findCandidateLineWindow` search `haystack[start..]` as a haystack of its own
without copying it. Each is compared with the `Matcher` class's copying default, through
`CopyMatcher`, at the matcher boundary and through whole searches. -/

/-- `RegexMatcher` with the class's copying defaults for the two window methods. -/
structure CopyMatcher where
  inner : RegexMatcher

instance : Leangrep.Matcher CopyMatcher RegexCaptures NoError RegexCache where
  newCache m := Leangrep.Matcher.newCache m.inner
  findAt m := Leangrep.Matcher.findAt m.inner
  newCaptures m := Leangrep.Matcher.newCaptures m.inner
  captureCount m := Leangrep.Matcher.captureCount m.inner
  captureIndex m := Leangrep.Matcher.captureIndex m.inner
  capturesAt m := Leangrep.Matcher.capturesAt m.inner
  shortestMatchAt m := Leangrep.Matcher.shortestMatchAt m.inner
  nonMatchingBytes m := Leangrep.Matcher.nonMatchingBytes m.inner
  lineTerminator m := Leangrep.Matcher.lineTerminator m.inner
  findCandidateLine m := Leangrep.Matcher.findCandidateLine m.inner

def windowFind (m : RegexMatcher) (h : String) (start : Nat) : Option (Nat × Nat) :=
  (fresh m (Leangrep.Matcher.findWindow · h.toUTF8 start ·)).map fun x => (x.start, x.end)

def windowFindAt (m : RegexMatcher) (h : String) (pos : Nat) : Option (Nat × Nat) :=
  (fresh m (Leangrep.Matcher.findAt · h.toUTF8 pos ·)).map fun x => (x.start, x.end)

/-- Anchors and word boundaries see the window's start as the haystack's (D-025), where
`findAt` from the same position sees the bytes before it. -/
def windowFresh : TestM Unit := do
  let nl := B.lineTerminator (some '\n'.toUInt8)
  checkEq "window \\A" (windowFind (built B r"\Aa") "ba" 1) (some (1, 2))
  checkEq "window \\A findAt" (windowFindAt (built B r"\Aa") "ba" 1) none
  checkEq "window ^" (windowFind (built B "^a") "ba" 1) (some (1, 2))
  checkEq "window \\b" (windowFind (built B r"\ba") "ba" 1) (some (1, 2))
  checkEq "window \\b findAt" (windowFindAt (built B r"\ba") "ba" 1) none
  checkEq "window ascii \\b" (windowFind (built B r"(?-u:\b)a") "ba" 1) (some (1, 2))
  checkEq "window \\B" (windowFind (built B r"\Ba") "ba" 1) none
  checkEq "window \\B findAt" (windowFindAt (built B r"\Ba") "ba" 1) (some (1, 2))
  checkEq "window word" (windowFind (built { config.word := true } "a") "ba" 1) (some (1, 2))
  checkEq "window $" (windowFind (built B "a$") "aa" 1) (some (1, 2))
  checkEq "window offsets" (windowFind (built B "b") "abab" 2) (some (3, 4))
  checkEq "window at the end" (windowFind (built B "") "ab" 2) (some (2, 2))
  checkEq "window none" (windowFind (built B "a") "ab" 1) none
  -- The Unicode `\b` decodes nothing before the window: `é` split at its second byte.
  checkEq "window split scalar"
    ((fresh (built B r"\b") (Leangrep.Matcher.findWindow · (ByteArray.mk #[0xC3, 0xA9, 0x61]) 1 ·)).map
      fun x => (x.start, x.end))
    (some (2, 2))
  checkEq "window candidate line"
    (fresh (built nl r"\wfoo\s") (Leangrep.Matcher.findCandidateLineWindow · "afoo \nafoo\n".toUTF8 6 ·))
    (some (LineMatchKind.candidate 10))
  checkEq "window confirmed line"
    (fresh (built nl "foo") (Leangrep.Matcher.findCandidateLineWindow · "foo\nfoo".toUTF8 4 ·))
    (some (LineMatchKind.confirmed 7))

/-- The pieces fixed-seed haystacks are made of: ASCII, line terminators, `é`, its bytes
alone, an invalid byte, and NUL (the binary byte). -/
def windowPieces : Array ByteArray :=
  #["f".toUTF8, "o".toUTF8, "foo".toUTF8, " ".toUTF8, "\n".toUTF8, "\r\n".toUTF8, "\r".toUTF8,
    "é".toUTF8, ByteArray.mk #[0xC3], ByteArray.mk #[0xA9], ByteArray.mk #[0xFF], "x".toUTF8,
    "afoo ".toUTF8, ByteArray.mk #[0]]

def windowHaystack (g : Rng) : ByteArray × Rng := Id.run do
  let (n, g) := g.below 16
  let mut g := g
  let mut h := ByteArray.empty
  for _ in [0:n] do
    let (i, g') := g.below windowPieces.size
    g := g'
    h := h ++ windowPieces[i]!
  return (h, g)

/-- Matchers with a line terminator (the candidate-line path), without one (the multi-line
path), with CRLF, and `-w`. -/
def windowMatchers : Array (String × RegexMatcher) := Id.run do
  let nl := B.lineTerminator (some '\n'.toUInt8)
  let mut ms := #[]
  for p in [r"\wfoo\s", "foo", "^foo", r"\Afoo", r"\bfo", r"\Bo", "o$", r"(?-u:\b)f",
      r"é\b", r"\w+", "", "(?m)^$", r"\b\w{2}\b"] do
    ms := ms.push (s!"nl {p}", built nl p)
  for p in ["foo\n", "\n^f", r"\A.", r"\b\w", "o\nf", "(?s).", "^", r"\B", "x?", r"\s+$",
      r"(?-u:\B)"] do
    ms := ms.push (s!"no terminator {p}", built B p)
  for p in ["^f", "o$", r"\wfoo\s"] do
    ms := ms.push (s!"crlf {p}", built (B.crlf true) p)
  for p in ["foo", "é"] do
    ms := ms.push (s!"word {p}", built { nl with config.word := true } p)
  return ms

/-- At every start of fixed-seed haystacks, both window methods against the copying ones. -/
def windowBoundary : TestM Unit := do
  let mut g : Rng := ⟨8128⟩
  for _ in [0:12] do
    let (h, g') := windowHaystack g
    g := g'
    for (name, m) in windowMatchers do
      let c : CopyMatcher := ⟨m⟩
      for start in [0:h.size + 1] do
        checkEq s!"window find {name} {h.data} {start}"
          (fresh m (Leangrep.Matcher.findWindow · h start ·))
          (fresh c (Leangrep.Matcher.findWindow · h start ·))
        checkEq s!"window candidate {name} {h.data} {start}"
          (fresh m (Leangrep.Matcher.findCandidateLineWindow · h start ·))
          (fresh c (Leangrep.Matcher.findCandidateLineWindow · h start ·))

/-- Whole searches with the windows and with copies: P12.6's six configurations, binary
detection (quit and convert, NUL is a piece), and line numbers off. The sink prints every
line with its absolute offset, so offsets are compared through the sink too. -/
def windowSearches : TestM Unit := do
  let mut g : Rng := ⟨4096⟩
  for _ in [0:40] do
    let (h, g') := windowHaystack g
    g := g'
    for (name, m) in windowMatchers do
      let lineTerm := (Leangrep.Matcher.lineTerminator m).getD default
      let cfgs : List (String × Searcher.Config) := [
        ("plain", { lineTerm }),
        ("invert", { lineTerm, invertMatch := true }),
        ("context", { lineTerm, beforeContext := 1, afterContext := 1 }),
        ("max 1", { lineTerm, maxMatches := some 1 }),
        ("passthru", { lineTerm, passthru := true }),
        ("multi-line", { lineTerm, multiLine := true }),
        ("multi-line invert context",
          { lineTerm, multiLine := true, invertMatch := true, afterContext := 1 }),
        ("binary quit", { lineTerm, binary := .quit 0 }),
        ("binary convert multi-line",
          { lineTerm, multiLine := true, binary := .convert 0, lineNumber := false })]
      for (cname, cfg) in cfgs do
        checkEq s!"window search {name} ({cname}) {h.data}"
          (searchOut cfg m h) (searchOut cfg (CopyMatcher.mk m) h)

/-! ## The matcher's cache (P17.6a)

`RegexMatcher`'s cache holds a `Meta.Cache` for the main regex and one for the inner-literal
regex. A search on a cache that earlier searches returned must answer as one on a new cache. -/

open Leangrep.Matcher (newCache) in
/-- `findAt`, twice on one cache (the second on the cache the first returned, at another
position), against new-cache calls, for 50 fixed-seed (pattern, haystack) pairs. -/
def matcherCacheReuse : TestM Unit := do
  let nl := B.lineTerminator (some '\n'.toUInt8)
  let pool : Array (String × RegexMatcher) := #[
    ("nl \\wfoo\\s", built nl r"\wfoo\s"), ("nl \\w+", built nl r"\w+"), ("nl foo", built nl "foo"),
    ("nl ^foo", built nl "^foo"), ("nl o$", built nl "o$"), ("nl (?m)^$", built nl "(?m)^$"),
    ("nl \\b\\w{2}\\b", built nl r"\b\w{2}\b"), ("nl é\\b", built nl r"é\b"),
    ("B \\Afoo", built B r"\Afoo"), ("B \\Bo", built B r"\Bo"), ("B x?", built B "x?"),
    ("B empty", built B ""), ("B foo|f", built B "foo|f"), ("B (?s).", built B "(?s)."),
    ("crlf ^f", built (B.crlf true) "^f"), ("crlf o$", built (B.crlf true) "o$"),
    ("word foo", built { nl with config.word := true } "foo")]
  let mut g : Rng := ⟨5150⟩
  for i in [0:50] do
    let (name, m) := pool[i % pool.size]!
    let (h, g1) := windowHaystack g
    let (p1, g2) := g1.below (h.size + 1)
    let (p2, g3) := g2.below (h.size + 1)
    g := g3
    let (c1, r1) := Leangrep.Matcher.findAt m h p1 (newCache m)
    let (_, r2) := Leangrep.Matcher.findAt m h p2 c1
    checkEq s!"cache reuse {i} {name}: first" (okNE r1) (fresh m (Leangrep.Matcher.findAt · h p1 ·))
    checkEq s!"cache reuse {i} {name}: second at {p2} of {h.data}" (okNE r2)
      (fresh m (Leangrep.Matcher.findAt · h p2 ·))

open Leangrep.Matcher (newCache) in
/-- One cache for `findCandidateLineWindow`, `findAt` and `capturesAt` in turn: the first goes
through the inner-literal regex's cache, the other two through the main regex's. Each answer
is compared with the same call on a new cache. -/
def matcherCacheMixed : TestM Unit := do
  let nl := B.lineTerminator (some '\n'.toUInt8)
  let bs (s : String) := s.toUTF8
  let m := built nl r"\wfoo\s"
  -- The fixture has the inner-literal regex, and so a cache for it.
  check "cache mixed: fast line regex" m.fastLineRegex.isSome
  check "cache mixed: its cache" (newCache m).fastLine.isSome
  let plain := built nl "foo"
  check "cache mixed: no fast line regex (a literal)" plain.fastLineRegex.isNone
  check "cache mixed: no cache for it" (newCache plain).fastLine.isNone
  -- Line 2, `afoo`, has the literal and not `\wfoo\s` (a line terminator is not `\s`): a candidate
  -- the main regex rejects. Line 3, `bfoo x`, is a match.
  let h := bs "zz\nafoo\nbfoo x\nq"
  let cand := fresh m (Leangrep.Matcher.findCandidateLineWindow · h 3 ·)
  checkEq "cache mixed: candidate" cand (some (LineMatchKind.candidate 7))
  checkEq "cache mixed: the main regex rejects it" (fresh m (Leangrep.Matcher.findAt · h 3 ·)) (some (Match.new 8 13))
  checkEq "cache mixed: rejected on its own" (fresh m (Leangrep.Matcher.findWindow · (bs "afoo\n") 0 ·)) none
  let hays := #[h, bs "afoo \nafoo\nfoo \nbfoo x\n", bs "foo", ByteArray.empty] ++
    (Id.run do
      let mut g : Rng := ⟨9091⟩
      let mut hs := #[]
      for _ in [0:12] do
        let (h, g') := windowHaystack g
        g := g'
        hs := hs.push h
      return hs)
  for mt in [("fast", m), ("literal", plain)] do
    for h in hays do
      let mut cache := newCache mt.2
      for start in [0:h.size + 1] do
        let tag := s!"{mt.1} {h.data} {start}"
        let (c, r) := Leangrep.Matcher.findCandidateLineWindow mt.2 h start cache
        cache := c
        checkEq s!"cache mixed candidate {tag}" (okNE r)
          (fresh mt.2 (Leangrep.Matcher.findCandidateLineWindow · h start ·))
        let (c, r) := Leangrep.Matcher.findAt mt.2 h start cache
        cache := c
        checkEq s!"cache mixed find_at {tag}" (okNE r) (fresh mt.2 (Leangrep.Matcher.findAt · h start ·))
        let caps := okNE (Leangrep.Matcher.newCaptures mt.2)
        let (c, r) := Leangrep.Matcher.capturesAt mt.2 h start caps cache
        cache := c
        let (caps, found) := okNE r
        let (caps', found') := fresh mt.2 (Leangrep.Matcher.capturesAt · h start caps ·)
        checkEq s!"cache mixed captures_at {tag}"
          (found, Leangrep.Matcher.Captures.get caps 0) (found', Leangrep.Matcher.Captures.get caps' 0)
        let (c, r) := Leangrep.Matcher.shortestMatchAt mt.2 h start cache
        cache := c
        checkEq s!"cache mixed shortest_match_at {tag}" (okNE r)
          (fresh mt.2 (Leangrep.Matcher.shortestMatchAt · h start ·))
        let (c, r) := Leangrep.Matcher.findWindow mt.2 h start cache
        cache := c
        checkEq s!"cache mixed find_window {tag}" (okNE r)
          (fresh mt.2 (Leangrep.Matcher.findWindow · h start ·))

def run : TestM Unit := do
  astVarious
  stripVarious
  banVarious
  nonMatchingDot
  nonMatchingLiteral
  nonMatchingAnchor
  configured
  matcherWord
  matcherLineTerminator
  matcherLineTerminatorError
  matcherLineTerminatorCrlf
  matcherCaseSmart
  builderOptions
  literalVarious
  literalHeuristics
  literalLiteral
  literalClass
  literalLook
  literalRepetition
  literalConcat
  literalAlternation
  literalImpossible
  literalAnything
  literalEmpty
  literalCrazyRepeats
  literalOptimize
  literalCaseInsensitiveAlternation
  matcherCandidateLines
  innerLiterals
  windowFresh
  windowBoundary
  windowSearches
  matcherCacheReuse
  matcherCacheMixed

end Tests.GrepRegex
