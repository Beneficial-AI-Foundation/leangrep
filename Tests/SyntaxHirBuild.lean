import Leangrep.RegexSyntax.Hir.Print
import Tests.Harness

/-!
Suite `syntax-hir-build` (PLAN.md P2.9): HIR values built with the smart constructors.

- The 10 tests of `regex-syntax-0.8.11/src/hir/print.rs`. Most of them parse a pattern
  (`roundtrip`); the translator does not exist yet (P2.11), so each pattern's HIR is built by
  hand as the translator builds it, and printed. The last three build their HIR by hand in Rust
  too. Rust's check that the printed pattern parses again is left to the golden data (P2.11).
- The doc examples of `Hir::literal`, `Hir::concat`, `Hir::alternation` and `Hir::dot`.
- One or more checks per simplification of the smart constructors.
-/
namespace Tests.SyntaxHirBuild
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir

def lit (s : String) : Hir := Hir.literal s.toUTF8
def litB (bs : List UInt8) : Hir := Hir.literal ⟨bs.toArray⟩
def ucls (rs : List (Char × Char)) : Class := .unicode (.new (rs.toArray.map fun (a, b) => .new a b))
def bcls (rs : List (UInt8 × UInt8)) : Class := .bytes (.new (rs.toArray.map fun (a, b) => .new a b))
def uc (rs : List (Char × Char)) : Hir := Hir.class (ucls rs)
def bc (rs : List (UInt8 × UInt8)) : Hir := Hir.class (bcls rs)
def rep (min : UInt32) (max : Option UInt32) (greedy : Bool) (sub : Hir) : Hir :=
  Hir.repetition { min, max, greedy, sub }
def cap (index : UInt32) (name : Option String) (sub : Hir) : Hir :=
  Hir.capture { index, name, sub }
def top : Char := Char.ofNat 0x10FFFF

/-- `roundtrip(given, expected)`, with `given`'s HIR built by hand. -/
def rt (pat : String) (hir : Hir) (expected : String) : TestM Unit :=
  checkEq s!"roundtrip {pat}" (toString hir) expected

def printLiteral : TestM Unit := do
  rt "a" (lit "a") "a"
  rt "\\xff" (lit "\u00FF") "\u00FF"
  rt "\\xff (bytes)" (lit "\u00FF") "\u00FF"
  rt "(?-u)\\xff (bytes)" (litB [0xFF]) "(?-u:\\xFF)"
  rt "☃" (lit "☃") "☃"

def printClass : TestM Unit := do
  rt "[a]" (uc [('a', 'a')]) "a"
  rt "[ab]" (uc [('a', 'b')]) "[ab]"
  rt "[a-z]" (uc [('a', 'z')]) "[a-z]"
  rt "[a-z--b-c--x-y]" (uc [('a', 'a'), ('d', 'w'), ('z', 'z')]) "[ad-wz]"
  rt "[^\\x01-\\u{10FFFF}]" (uc [('\x00', '\x00')]) "\x00"
  rt "[-]" (uc [('-', '-')]) "\\-"
  rt "[☃-⛄]" (uc [('☃', '⛄')]) "[☃-⛄]"
  rt "(?-u)[a]" (bc [(0x61, 0x61)]) "a"
  rt "(?-u)[ab]" (bc [(0x61, 0x62)]) "(?-u:[ab])"
  rt "(?-u)[a-z]" (bc [(0x61, 0x7A)]) "(?-u:[a-z])"
  rt "(?-u)[a-\\xFF] (bytes)" (bc [(0x61, 0xFF)]) "(?-u:[a-\\xFF])"
  rt "[\\[]" (uc [('[', '[')]) "\\["
  rt "[Z-_]" (uc [('Z', '_')]) "[Z-_]"
  rt "[Z-_--Z]" (uc [('[', '_')]) "[\\[-_]"
  rt "(?-u)[\\[] (bytes)" (bc [(0x5B, 0x5B)]) "\\["
  rt "(?-u)[Z-_] (bytes)" (bc [(0x5A, 0x5F)]) "(?-u:[Z-_])"
  rt "(?-u)[Z-_--Z] (bytes)" (bc [(0x5B, 0x5F)]) "(?-u:[\\[-_])"
  rt "\\P{any}" (uc []) "[a&&b]"
  rt "(?-u)[^\\x00-\\xFF] (bytes)" (bc []) "[a&&b]"

def printAnchor : TestM Unit := do
  rt "^" (Hir.look .start) "\\A"
  rt "$" (Hir.look .end) "\\z"
  rt "(?m)^" (Hir.look .startLF) "(?m:^)"
  rt "(?m)$" (Hir.look .endLF) "(?m:$)"

def printWordBoundary : TestM Unit := do
  rt "\\b" (Hir.look .wordUnicode) "\\b"
  rt "\\B" (Hir.look .wordUnicodeNegate) "\\B"
  rt "(?-u)\\b" (Hir.look .wordAscii) "(?-u:\\b)"
  rt "(?-u)\\B (bytes)" (Hir.look .wordAsciiNegate) "(?-u:\\B)"

def printRepetition : TestM Unit := do
  let a := lit "a"
  rt "a?" (rep 0 (some 1) true a) "a?"
  rt "a??" (rep 0 (some 1) false a) "a??"
  rt "(?U)a?" (rep 0 (some 1) false a) "a??"
  rt "a*" (rep 0 none true a) "a*"
  rt "a*?" (rep 0 none false a) "a*?"
  rt "(?U)a*" (rep 0 none false a) "a*?"
  rt "a+" (rep 1 none true a) "a+"
  rt "a+?" (rep 1 none false a) "a+?"
  rt "(?U)a+" (rep 1 none false a) "a+?"
  rt "a{1}" (rep 1 (some 1) true a) "a"
  rt "a{2}" (rep 2 (some 2) true a) "a{2}"
  rt "a{1,}" (rep 1 none true a) "a+"
  rt "a{1,5}" (rep 1 (some 5) true a) "a{1,5}"
  rt "a{1}?" (rep 1 (some 1) false a) "a"
  rt "a{2}?" (rep 2 (some 2) false a) "a{2}"
  rt "a{1,}?" (rep 1 none false a) "a+?"
  rt "a{1,5}?" (rep 1 (some 5) false a) "a{1,5}?"
  rt "(?U)a{1}" (rep 1 (some 1) false a) "a"
  rt "(?U)a{2}" (rep 2 (some 2) false a) "a{2}"
  rt "(?U)a{1,}" (rep 1 none false a) "a+?"
  rt "(?U)a{1,5}" (rep 1 (some 5) false a) "a{1,5}?"
  rt "a{0}" (rep 0 (some 0) true a) "(?:)"
  rt "(?:ab){0}" (rep 0 (some 0) true (lit "ab")) "(?:)"
  rt "\\p{any}{0}" (rep 0 (some 0) true (uc [('\x00', top)])) "(?:)"
  rt "\\P{any}{0}" (rep 0 (some 0) true (uc [])) "(?:)"

def printGroup : TestM Unit := do
  rt "()" (cap 1 none Hir.empty) "((?:))"
  rt "(?P<foo>)" (cap 1 (some "foo") Hir.empty) "(?P<foo>(?:))"
  rt "(?:)" Hir.empty "(?:)"
  rt "(a)" (cap 1 none (lit "a")) "(a)"
  rt "(?P<foo>a)" (cap 1 (some "foo") (lit "a")) "(?P<foo>a)"
  rt "(?:a)" (lit "a") "a"
  rt "((((a))))" (cap 1 none (cap 2 none (cap 3 none (cap 4 none (lit "a")))))
    "((((a))))"

def printAlternation : TestM Unit := do
  rt "|" (Hir.alternation #[Hir.empty, Hir.empty]) "(?:(?:)|(?:))"
  rt "||" (Hir.alternation #[Hir.empty, Hir.empty, Hir.empty]) "(?:(?:)|(?:)|(?:))"
  rt "a|b" (Hir.alternation #[lit "a", lit "b"]) "[ab]"
  rt "ab|cd" (Hir.alternation #[lit "ab", lit "cd"]) "(?:(?:ab)|(?:cd))"
  rt "a|b|c" (Hir.alternation #[lit "a", lit "b", lit "c"]) "[a-c]"
  rt "ab|cd|ef" (Hir.alternation #[lit "ab", lit "cd", lit "ef"]) "(?:(?:ab)|(?:cd)|(?:ef))"
  rt "foo|bar|quux" (Hir.alternation #[lit "foo", lit "bar", lit "quux"])
    "(?:(?:foo)|(?:bar)|(?:quux))"

def regressionRepetitionConcat : TestM Unit := do
  let e := Hir.concat #[lit "x", rep 1 none true (lit "ab"), lit "y"]
  checkEq "regression_repetition_concat 1" (toString e) "(?:x(?:ab)+y)"
  let e := Hir.concat #[Hir.look .start,
    rep 1 none true (Hir.concat #[Hir.look .start, Hir.look .end]), Hir.look .end]
  checkEq "regression_repetition_concat 2" (toString e) "(?:\\A\\A\\z\\z)"

def regressionRepetitionAlternation : TestM Unit := do
  let e := Hir.concat #[lit "ab", rep 1 none true (Hir.alternation #[lit "cd", lit "ef"]),
    lit "gh"]
  checkEq "regression_repetition_alternation 1" (toString e)
    "(?:(?:ab)(?:(?:cd)|(?:ef))+(?:gh))"
  let e := Hir.concat #[Hir.look .start,
    rep 1 none true (Hir.alternation #[Hir.look .start, Hir.look .end]), Hir.look .end]
  checkEq "regression_repetition_alternation 2" (toString e) "(?:\\A(?:\\A|\\z)\\z)"

def regressionAlternationConcat : TestM Unit := do
  let e := Hir.concat #[lit "ab", Hir.alternation #[lit "mn", lit "xy"]]
  checkEq "regression_alternation_concat 1" (toString e) "(?:(?:ab)(?:(?:mn)|(?:xy)))"
  let e := Hir.concat #[Hir.look .start, Hir.alternation #[Hir.look .start, Hir.look .end]]
  checkEq "regression_alternation_concat 2" (toString e) "(?:\\A(?:\\A|\\z))"

/-- The doc examples on the smart constructors in `hir/mod.rs`. -/
def docExamples : TestM Unit := do
  -- `Hir::literal`: literals that are not UTF-8 on their own concatenate to one that is.
  let lits := #[litB [0xE2], litB [0x98], litB [0x83]]
  check "doc literal: parts not utf8" (lits.all (!·.props.utf8))
  let c := Hir.concat lits
  check "doc literal: concat utf8" c.props.utf8
  checkEq "doc literal: one literal" c.kind (.literal ⟨"☃".toUTF8⟩)
  checkEq "doc literal from char" (lit (String.singleton '☃')).kind (.literal ⟨"☃".toUTF8⟩)
  -- `Hir::concat`
  checkEq "doc concat" (Hir.concat #[Hir.concat #[lit "a", lit "b", lit "c"],
    Hir.concat #[lit "x", lit "y", lit "z"]]) (lit "abcxyz")
  -- `Hir::alternation`
  checkEq "doc alternation class"
    (Hir.alternation #[lit "a", lit "b", lit "c", lit "d", lit "e", lit "f"])
    (uc [('a', 'f')])
  let az := uc [('A', 'Z')]
  let lower := uc [('a', 'z')]
  checkEq "doc alternation prefix"
    (Hir.alternation #[Hir.concat #[lit "abc", az], Hir.concat #[lit "abc", lower]])
    (Hir.concat #[lit "abc", Hir.alternation #[az, lower]])
  -- `Hir::dot`
  checkEq "doc dot" (Hir.dot .anyByte) (bc [(0, 0xFF)])

/-- One or more checks per simplification of the smart constructors. -/
def simplifications : TestM Unit := do
  let a := lit "a"
  -- literal
  checkEq "literal: empty bytes is empty" (litB []).kind .empty
  -- class
  checkEq "class: empty is fail" (uc []) Hir.fail
  checkEq "class: empty bytes is fail" (bc []) Hir.fail
  checkEq "fail is the empty byte class" Hir.fail.kind (.class (bcls []))
  checkEq "class: one scalar is a literal" (uc [('☃', '☃')]) (lit "☃")
  checkEq "class: one byte is a literal" (bc [(0xFF, 0xFF)]) (litB [0xFF])
  -- repetition
  checkEq "repetition: {0} is empty" (rep 0 (some 0) false a) Hir.empty
  checkEq "repetition: {1} is the sub-expression" (rep 1 (some 1) true (lit "ab")) (lit "ab")
  checkEq "repetition: empty-only sub, {2,5} becomes {1}" (rep 2 (some 5) true (Hir.look .start))
    (Hir.look .start)
  match (rep 0 none true (Hir.look .start)).kind with
  | .repetition r => checkEq "repetition: empty-only sub, * becomes ?" (r.min, r.max) (0, some 1)
  | k => fail "repetition: empty-only sub, * becomes ?" s!"got {repr k}"
  match (rep 3 none true (Hir.look .start)).kind with
  | .look _ => pass
  | k => fail "repetition: empty-only sub, {3,} becomes the sub" s!"got {repr k}"
  -- concat
  checkEq "concat: none is empty" (Hir.concat #[]) Hir.empty
  checkEq "concat: one is itself" (Hir.concat #[Hir.look .end]) (Hir.look .end)
  checkEq "concat: empties dropped" (Hir.concat #[Hir.empty, a, Hir.empty]) a
  let s := Hir.look .start
  let e := Hir.concat #[s, Hir.concat #[a, s], lit "b"]
  checkEq "concat: flattened" e.kind.subs.size 4
  checkEq "concat: literals merged across a flattened concat"
    (Hir.concat #[a, Hir.concat #[lit "b", s]]).kind (.concat #[lit "ab", s])
  -- alternation
  checkEq "alternation: none is fail" (Hir.alternation #[]) Hir.fail
  checkEq "alternation: one is itself" (Hir.alternation #[lit "ab"]) (lit "ab")
  let alt := Hir.alternation #[Hir.alternation #[lit "ab", lit "cd"], lit "ef"]
  checkEq "alternation: flattened" alt.kind.subs.size 3
  checkEq "alternation: singleton bytes" (Hir.alternation #[litB [0xFF], litB [0x80]])
    (bc [(0x80, 0x80), (0xFF, 0xFF)])
  checkEq "alternation: singleton chars, not bytes" (Hir.alternation #[lit "☃", lit "a"])
    (uc [('a', 'a'), ('☃', '☃')])
  checkEq "alternation: classes to a Unicode class"
    (Hir.alternation #[uc [('a', 'c'), ('☃', '☃')], bc [(0x30, 0x39)]])
    (uc [('0', '9'), ('a', 'c'), ('☃', '☃')])
  checkEq "alternation: classes to a byte class"
    (Hir.alternation #[bc [(0x80, 0xFF)], uc [('a', 'c'), ('x', 'z')]])
    (bc [(0x61, 0x63), (0x78, 0x7A), (0x80, 0xFF)])
  checkEq "alternation: non-ASCII bytes and non-ASCII chars stay apart"
    (Hir.alternation #[bc [(0x80, 0xFF)], uc [('☃', '⛄')]]).kind.subs.size 2
  checkEq "alternation: no common prefix"
    (toString (Hir.alternation #[Hir.concat #[a, s], Hir.concat #[lit "b", s]]))
    "(?:(?:a\\A)|(?:b\\A))"
  checkEq "alternation: common prefix lifted"
    (toString (Hir.alternation #[Hir.concat #[s, a], Hir.concat #[s, a, lit "b"]]))
    "(?:\\A(?:a|(?:ab)))"
  checkEq "alternation: whole branch is the prefix"
    (toString (Hir.alternation #[Hir.concat #[s, a], Hir.concat #[s, a, Hir.look .end]]))
    "(?:\\Aa(?:(?:)|\\z))"
  -- bytes printed as escapes: space, controls, DEL and non-ASCII
  checkEq "print: escaped bytes in a literal" (toString (litB [0x20, 0x41, 0xFF]))
    "(?:(?-u:\\x20)A(?-u:\\xFF))"
  checkEq "print: escaped bytes in a class" (toString (bc [(0x09, 0x09), (0x20, 0x21), (0x7E, 0x80)]))
    "(?-u:[\\x09\\x20!\\~-\\x80])"
  -- dot
  checkEq "dot anyChar" (Hir.dot .anyChar) (uc [('\x00', top)])
  checkEq "dot anyCharExcept" (Hir.dot (.anyCharExcept 'x')) (uc [('\x00', 'w'), ('y', top)])
  checkEq "dot anyCharExceptLF" (Hir.dot .anyCharExceptLF) (uc [('\x00', '\t'), ('\x0B', top)])
  checkEq "dot anyCharExceptCRLF" (toString (Hir.dot .anyCharExceptCRLF))
    s!"[\x00-\t\x0B\x0C\x0E-{top}]"
  checkEq "dot anyByteExcept" (Hir.dot (.anyByteExcept 0)) (bc [(1, 0xFF)])
  checkEq "dot anyByteExceptLF" (toString (Hir.dot .anyByteExceptLF))
    "(?-u:[\\x00-\\x09\\x0B-\\xFF])"
  checkEq "dot anyByteExceptCRLF" (toString (Hir.dot .anyByteExceptCRLF))
    "(?-u:[\\x00-\\x09\\x0B\\x0C\\x0E-\\xFF])"

def run : TestM Unit := do
  printLiteral
  printClass
  printAnchor
  printWordBoundary
  printRepetition
  printGroup
  printAlternation
  regressionRepetitionConcat
  regressionRepetitionAlternation
  regressionAlternationConcat
  docExamples
  simplifications

end Tests.SyntaxHirBuild
