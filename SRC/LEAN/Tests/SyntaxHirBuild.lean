import CODE.Leangrep.RegexSyntax.Parser
import CODE.Leangrep.RegexSyntax.Hir.Print
import CODE.Leangrep.RegexSyntax.Unicode
import Tests.Harness
import Tests.SyntaxGolden

/-!
Suite `syntax-hir-build` (PLAN.md P2.9, P2.10): HIR values built with the smart constructors.

- The 10 tests of `regex-syntax-0.8.11/src/hir/print.rs`. Seven of them call `roundtrip`
  (71 calls, 70 patterns): parse a pattern, print its HIR, check that the printed pattern
  parses again, and compare it with the expected text; `rt` does that (since P10R.8; P2.9
  had no translator). Each pattern's HIR is also built by hand as the translator builds it,
  and must print the same. The last three tests build their HIR by hand in Rust too.
- The doc examples of `Hir::literal`, `Hir::concat`, `Hir::alternation` and `Hir::dot`.
- One or more checks per simplification of the smart constructors.
- Properties (P2.10): the doc examples on `Properties` in `hir/mod.rs` (`is_utf8`,
  `explicit_captures_len`, `static_explicit_captures_len`, `union`), and HIRs built by hand
  for patterns of `testdata/golden/syntax.jsonl`: each must print as the record's HIR, and
  each of its 12 properties must equal the record's, one check per property.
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

/-- `roundtrip_with(given, expected)`: parse `pat` (Rust's `given`), print its HIR, check that
the printed pattern parses again, and compare it with `expected`. `roundtrip_bytes` is
`utf8 := false`. `hir` is the pattern's HIR built by hand (P2.9 had no translator); it must
print the same. -/
def rt (pat : String) (hir : Hir) (expected : String) (utf8 := true) : TestM Unit := do
  let name := s!"roundtrip {pat}" ++ (if utf8 then "" else " (bytes)")
  checkEq s!"{name} by hand" (toString hir) expected
  let parser : Parser := { hir := { utf8 } }
  match parser.parse pat with
  | .error e => fail name s!"{pat.quote} does not parse: {e}"
  | .ok parsed =>
    let dst := toString parsed
    check s!"{name} parses again" (parser.parse dst matches .ok _) s!"{dst.quote} does not parse"
    checkEq name dst expected

def printLiteral : TestM Unit := do
  rt "a" (lit "a") "a"
  rt "\\xff" (lit "\u00FF") "\u00FF"
  rt "\\xff" (lit "\u00FF") "\u00FF" (utf8 := false)
  rt "(?-u)\\xff" (litB [0xFF]) "(?-u:\\xFF)" (utf8 := false)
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
  rt "(?-u)[a-\\xFF]" (bc [(0x61, 0xFF)]) "(?-u:[a-\\xFF])" (utf8 := false)
  rt "[\\[]" (uc [('[', '[')]) "\\["
  rt "[Z-_]" (uc [('Z', '_')]) "[Z-_]"
  rt "[Z-_--Z]" (uc [('[', '_')]) "[\\[-_]"
  rt "(?-u)[\\[]" (bc [(0x5B, 0x5B)]) "\\[" (utf8 := false)
  rt "(?-u)[Z-_]" (bc [(0x5A, 0x5F)]) "(?-u:[Z-_])" (utf8 := false)
  rt "(?-u)[Z-_--Z]" (bc [(0x5B, 0x5F)]) "(?-u:[\\[-_])" (utf8 := false)
  rt "\\P{any}" (uc []) "[a&&b]"
  rt "(?-u)[^\\x00-\\xFF]" (bc []) "[a&&b]" (utf8 := false)

def printAnchor : TestM Unit := do
  rt "^" (Hir.look .start) "\\A"
  rt "$" (Hir.look .end) "\\z"
  rt "(?m)^" (Hir.look .startLF) "(?m:^)"
  rt "(?m)$" (Hir.look .endLF) "(?m:$)"

def printWordBoundary : TestM Unit := do
  rt "\\b" (Hir.look .wordUnicode) "\\b"
  rt "\\B" (Hir.look .wordUnicodeNegate) "\\B"
  rt "(?-u)\\b" (Hir.look .wordAscii) "(?-u:\\b)"
  rt "(?-u)\\B" (Hir.look .wordAsciiNegate) "(?-u:\\B)" (utf8 := false)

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

/-! ### Properties (P2.10) -/

def look (l : Look) : Hir := Hir.look l
def cat (hs : List Hir) : Hir := Hir.concat hs.toArray
def alt (hs : List Hir) : Hir := Hir.alternation hs.toArray
def star (h : Hir) : Hir := rep 0 none true h
def plus (h : Hir) : Hir := rep 1 none true h
def opt (h : Hir) : Hir := rep 0 (some 1) true h
/-- `(?-u)\w` -/
def wordBytes : ClassBytes :=
  .new #[.new 0x30 0x39, .new 0x41 0x5A, .new 0x5F 0x5F, .new 0x61 0x7A]

/-- The doc examples on the `Properties` accessors and `Properties::union`. -/
def docProperties : TestM Unit := do
  -- `is_utf8`, default parser
  let notA := uc [('\x00', '`'), ('b', top)]
  for (p, h) in [("a", lit "a"), ("[^a]", notA), (".", Hir.dot .anyCharExceptLF),
      ("\\b", look .wordUnicode), ("\\B", look .wordUnicodeNegate),
      ("(?-u)\\b", look .wordAscii), ("(?-u)\\B", look .wordAsciiNegate),
      ("\\xFF", lit "\u00FF")] do
    check s!"doc is_utf8 {p}" h.props.isUtf8
  match Unicode.perlWord () with
  | .ok w => check "doc is_utf8 \\W" (Hir.class (.unicode w.negate)).props.isUtf8
  | .error e => fail "doc is_utf8 \\W" s!"perlWord: {repr e}"
  -- `is_utf8`, parser with `utf8(false)`
  for (p, h) in [("(?-u)[^a]", bc [(0, 0x60), (0x62, 0xFF)]), ("(?-u).", Hir.dot .anyByteExceptLF),
      ("(?-u)\\W", Hir.class (.bytes wordBytes.negate)), ("(?-u)\\xFF", litB [0xFF])] do
    check s!"doc is_utf8 utf8(false) {p}" (!h.props.isUtf8)
  check "doc is_utf8 utf8(false) \\xFF" (lit "\u00FF").props.isUtf8
  check "doc is_utf8 utf8(false) (?-u)\\xE2\\x98\\x83"
    (cat [litB [0xE2], litB [0x98], litB [0x83]]).props.isUtf8
  -- `explicit_captures_len`
  checkEq "doc explicit_captures_len a" (lit "a").props.explicitCapturesLen 0
  checkEq "doc explicit_captures_len (a)" (cap 1 none (lit "a")).props.explicitCapturesLen 1
  -- `static_explicit_captures_len`
  let c (i : UInt32) (s : String) := cap i none (lit s)
  for (p, h, want) in [("a", lit "a", some 0), ("(a)", c 1 "a", some 1),
      ("(a)|(b)", alt [c 1 "a", c 2 "b"], some 1),
      ("(a)(b)|(c)(d)", alt [cat [c 1 "a", c 2 "b"], cat [c 3 "c", c 4 "d"]], some 2),
      ("(a)|b", alt [c 1 "a", lit "b"], none), ("a|(b)", alt [lit "a", c 1 "b"], none),
      ("(b)*", star (c 1 "b"), none), ("(b)+", plus (c 1 "b"), some 1)] do
    checkEq s!"doc static_explicit_captures_len {p}" h.props.staticExplicitCapturesLen want
  -- `union`: a member that never matches poisons both lengths ...
  let hir1 := cat [lit "a", opt (lit "b"), opt (lit "c")]
  let hir2 := uc []
  let hir3 := cat [lit "w", lit "x", opt (lit "y"), opt (lit "z")]
  let lens (h : Hir) := (h.props.minimumLen, h.props.maximumLen)
  checkEq "doc union ab?c?" (lens hir1) (some 1, some 3)
  checkEq "doc union [a&&b]" (lens hir2) (none, none)
  checkEq "doc union wxy?z?" (lens hir3) (some 2, some 4)
  let u := Properties.union #[hir1.props, hir2.props, hir3.props]
  checkEq "doc union poisoned" (u.minimumLen, u.maximumLen) (none, none)
  -- ... and one without an upper bound poisons only the maximum.
  let hir2 := plus (lit "a")
  checkEq "doc union a+" (lens hir2) (some 1, none)
  let u := Properties.union #[hir1.props, hir2.props, hir3.props]
  checkEq "doc union unbounded" (u.minimumLen, u.maximumLen) (some 1, none)

/-- Each property, one check apiece. -/
def checkProps (name : String) (got want : Properties) : TestM Unit := do
  checkEq s!"{name} minimum_len" got.minimumLen want.minimumLen
  checkEq s!"{name} maximum_len" got.maximumLen want.maximumLen
  checkEq s!"{name} look_set" got.lookSet want.lookSet
  checkEq s!"{name} look_set_prefix" got.lookSetPrefix want.lookSetPrefix
  checkEq s!"{name} look_set_suffix" got.lookSetSuffix want.lookSetSuffix
  checkEq s!"{name} look_set_prefix_any" got.lookSetPrefixAny want.lookSetPrefixAny
  checkEq s!"{name} look_set_suffix_any" got.lookSetSuffixAny want.lookSetSuffixAny
  checkEq s!"{name} is_utf8" got.utf8 want.utf8
  checkEq s!"{name} explicit_captures_len" got.explicitCapturesLen want.explicitCapturesLen
  checkEq s!"{name} static_explicit_captures_len" got.staticExplicitCapturesLen
    want.staticExplicitCapturesLen
  checkEq s!"{name} is_literal" got.literal want.literal
  checkEq s!"{name} is_alternation_literal" got.alternationLiteral want.alternationLiteral

def noCfg := "{}"
def noUtf8 := "{\"utf8\":false}"
def bytesCfg := "{\"unicode\":false,\"utf8\":false}"

/-- `(pattern, configuration as the golden record stores it, the HIR built by hand)`, grouped
by the constructor at the top. Each group has, for every property, a case where its value is
not the one `Properties.empty` gives. -/
def goldenCases : List (String × String × Hir) :=
  let a := lit "a"
  let dot := Hir.dot .anyCharExceptLF
  let notBang := uc [('\x00', ' '), ('"', top)]
  let n : UInt32 := 4294967295
  let an := rep n (some n) true a
  [ -- empty
    ("", noCfg, Hir.empty),
    -- literal: lengths, `is_utf8`, `is_literal`, `is_alternation_literal`
    ("a", noCfg, a), ("☃", noCfg, lit "☃"), ("\\xFF", bytesCfg, litB [0xFF]),
    ("(?-u)\\xE2\\x98\\x83", noUtf8, cat [litB [0xE2], litB [0x98], litB [0x83]]),
    -- class: lengths 1, 1 to 4, 2 to 4, none; `is_utf8` of byte classes
    ("[a-z]", noCfg, uc [('a', 'z')]), (".", noCfg, dot),
    ("[^\\x00-\\xFF]", noCfg, uc [('\u0100', top)]), ("\\P{any}", noCfg, uc []),
    ("(?-u).", noUtf8, Hir.dot .anyByteExceptLF), ("[a-z]", bytesCfg, bc [(0x61, 0x7A)]),
    -- look: every look set
    ("^", noCfg, look .start), ("$", noCfg, look .end), ("(?m)$", noCfg, look .endLF),
    ("\\b", noCfg, look .wordUnicode), ("(?-u)\\B", noCfg, look .wordAsciiNegate),
    ("\\b{start}", noCfg, look .wordStartUnicode),
    -- repetition: lengths times the bounds, with saturation and overflow; looks kept only
    -- when the minimum is not 0; captures; `is_utf8`
    ("a*", noCfg, star a), ("a?", noCfg, opt a), ("a{5}", noCfg, rep 5 (some 5) true a),
    ("a{5,}", noCfg, rep 5 none true a),
    ("((..)|(.)){2}", noCfg,
      rep 2 (some 2) true (cap 1 none (alt [cap 2 none (cat [dot, dot]), cap 3 none dot]))),
    ("(abc)+", noCfg, plus (cap 1 none (lit "abc"))),
    ("(a*)*", noCfg, star (cap 1 none (star a))),
    ("(?:^$)*", noCfg, star (cat [look .start, look .end])),
    ("(?:^[a-z])+", noCfg, plus (cat [look .start, uc [('a', 'z')]])),
    ("(?:(?u:\\b)|(?s-u:.))+", noUtf8, plus (alt [look .wordUnicode, Hir.dot .anyByte])),
    ("\\W+", bytesCfg, plus (Hir.class (.bytes wordBytes.negate))),
    ("\\P{any}+", noCfg, plus (uc [])),
    ("(?:(?:a{4294967295}){4294967295}){4294967295}", noCfg, rep n (some n) true (rep n (some n) true an)),
    -- capture: everything of the sub-expression except the counts and the literal flags
    ("(a)", noCfg, cap 1 none a), ("(?P<foo>a)", noCfg, cap 1 (some "foo") a),
    ("([a&&b])", noCfg, cap 1 none (uc [])),
    ("(^$)", noCfg, cap 1 none (cat [look .start, look .end])),
    ("(^|$)", noCfg, cap 1 none (alt [look .start, look .end])),
    ("((a|a)|a)", noCfg, cap 1 none (alt [cap 2 none (alt [a, a]), a])),
    ("((?m:$)(?-u:\\B)(?s-u:.)(?-u:\\B)$)", noUtf8, cap 1 none (cat [look .endLF,
      look .wordAsciiNegate, Hir.dot .anyByte, look .wordAsciiNegate, look .end])),
    -- concat: sums with saturation and overflow; prefix and suffix looks up to the first
    -- sub-expression that can match something; captures; the literal flags
    ("^a", noCfg, cat [look .start, a]), ("a$", noCfg, cat [a, look .end]),
    ("ab?c?", noCfg, cat [a, opt (lit "b"), opt (lit "c")]),
    ("wxy?z?", noCfg, cat [lit "w", lit "x", opt (lit "y"), opt (lit "z")]),
    ("\\B.*", noCfg, cat [look .wordUnicodeNegate, star dot]),
    ("^\\b$", noCfg, cat [look .start, look .wordUnicode, look .end]),
    ("((\\b)+())*^", noCfg,
      cat [star (cap 1 none (cat [plus (cap 2 none (look .wordUnicode)), cap 3 none Hir.empty])),
        look .start]),
    ("a*(^a)", noCfg, cat [star a, cap 1 none (cat [look .start, a])]),
    ("^.+!([^!]+!)([^!]+)$", noCfg, cat [look .start, plus dot, lit "!",
      cap 1 none (cat [plus notBang, lit "!"]), cap 2 none (plus notBang), look .end]),
    ("(a)b(c)", noCfg, cat [cap 1 none a, lit "b", cap 2 none (lit "c")]),
    ("([abc])*d", noCfg, cat [star (cap 1 none (uc [('a', 'c')])), lit "d"]),
    ("a\\P{any}", noCfg, cat [a, uc []]),
    ("x(?:ab|cd)", noCfg, cat [lit "x", alt [lit "ab", lit "cd"]]),
    ("(?:.+)(?-u)(?:.+)", noUtf8, cat [plus dot, plus (Hir.dot .anyByteExceptLF)]),
    ("(?:a{4294967295}){4294967295}(?:a{4294967295}){4294967295}", noCfg,
      cat [rep n (some n) true an, rep n (some n) true an]),
    -- alternation: least minimum and greatest maximum, poisoned by a member without one;
    -- looks intersected (prefix, suffix) or joined (the rest); captures; the literal flags
    ("ab|cd", noCfg, alt [lit "ab", lit "cd"]), ("abc|a", noCfg, alt [lit "abc", a]),
    ("x(?:ab|cd)|ef", noCfg, alt [cat [lit "x", alt [lit "ab", lit "cd"]], lit "ef"]),
    ("(a)|(b)", noCfg, alt [cap 1 none a, cap 2 none (lit "b")]),
    ("(a)|b", noCfg, alt [cap 1 none a, lit "b"]), ("a|(b)", noCfg, alt [a, cap 1 none (lit "b")]),
    ("(a)(b)|(c)(d)", noCfg, alt [cat [cap 1 none a, cap 2 none (lit "b")],
      cat [cap 3 none (lit "c"), cap 4 none (lit "d")]]),
    ("(?:^|a+)", noCfg, alt [look .start, plus a]),
    ("^a|\\b^b", noCfg, alt [cat [look .start, a], cat [look .wordUnicode, look .start, lit "b"]]),
    ("a$|b\\b$", noCfg, alt [cat [a, look .end], cat [lit "b", look .wordUnicode, look .end]]),
    (".*[^\\s\\S]A|B", noCfg, alt [cat [star dot, uc [], lit "A"], lit "B"]),
    ("[Δδ]|(?-u:[\\x90-\\xFF])|[Λλ]", noUtf8,
      alt [uc [('Δ', 'Δ'), ('δ', 'δ')], bc [(0x90, 0xFF)], uc [('Λ', 'Λ'), ('λ', 'λ')]]),
    ("^|ddp\\xff\\xffdddddlQd@\\x80", bytesCfg,
      alt [look .start, litB ("ddp".toUTF8.toList ++ [0xFF, 0xFF] ++ "dddddlQd@".toUTF8.toList ++ [0x80])]),
    ("(aa|aaa)*|(a|aaaaa)", noCfg,
      alt [star (cap 1 none (alt [lit "aa", lit "aaa"])), cap 2 none (alt [a, lit "aaaaa"])])
  ]

def goldenProperties : TestM Unit := do
  let records ← SyntaxGolden.load
  for (pat, cfg, hir) in goldenCases do
    let name := s!"props {pat.quote} {cfg}"
    match records.find? (fun r => r.pattern == pat && r.config.compress == cfg) with
    | some { hir := some (.ok (text, props)), .. } =>
      check s!"{name} printed" (text.matches (toString hir)) s!"printed {hir}"
      checkProps name hir.props props
    | some _ => fail name "the golden record has no HIR"
    | none => fail name "no golden record"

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
  docProperties
  goldenProperties

end Tests.SyntaxHirBuild
