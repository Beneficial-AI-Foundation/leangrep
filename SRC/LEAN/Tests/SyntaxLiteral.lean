import CODE.Leangrep.RegexSyntax.Hir.Literal
import CODE.Leangrep.RegexSyntax.Parser
import CODE.Leangrep.Bstr.Unicode.Fsm.GraphemeBreakFwd
import Tests.Harness
import Tests.Golden
import Tests.SyntaxGolden

/-!
Suite `syntax-literal` (PLAN.md P12.4a and P12.4b): `Seq`, `Literal` and `rank` of
`regex-syntax-0.8.11/src/hir/literal.rs`.

- `docExamples`: the executable doc examples of `Seq` (lines 669 to 2012), in file order.
  Their checks that `other` is drained after a cross or union are not ported (the Lean
  operations do not drain: see the module header).
- `optimize`: the `optimize` test of the module's tests, which builds sequences by hand.
- `extra`: cross-product order, preference minimization with shared prefixes and suffixes,
  truncation, sort order with exactness, the infinite / empty / exact-empty states and more
  optimization paths. The reference crate printed the expected values (session 123, a
  scratch program linking `reference/regex-syntax-0.8.11`), except for `max_literal_len`,
  `empty is_empty`, `empty != exact-empty` and `ofByte`, which follow from the definitions.
- `rankTable`: every entry of `rank` against `testdata/golden/rank.jsonl`.
- `extractorTests` (P12.4b): the module's other 15 tests, `literal` to `huge`, under their
  Rust names (`literalTest` and `classTest` are Rust's `literal` and `class`, names Lean
  takes; their check labels keep the Rust names), with the Rust helpers `e`, `exact`, `inexact`, `infinite` and `seq` (patterns
  parsed with `utf8(false)`). `huge`'s pattern is copied byte for byte from the reference.
  `extractorExtra` adds three edges the reference printed.
- `literalGolden` (P12.4b): every record of `testdata/golden/literal.jsonl`: the default
  `Extractor`'s prefix and suffix sequences of each translated syntax-corpus HIR, before and
  after optimization (format in TESTING.md section 3).
-/
namespace Tests.SyntaxLiteral
open Leangrep.RegexSyntax.Hir.Literal

private def bs (s : String) : ByteArray := s.toUTF8
private def E (s : String) : Literal := Literal.exact? (bs s)
private def I (s : String) : Literal := Literal.inexact (bs s)
private def seq (lits : List Literal) : Seq := Seq.fromIter lits.toArray
private def sn (xs : List String) : Seq := Seq.new (xs.toArray.map bs)

private instance : BEq ByteArray := ⟨fun a b => a.data == b.data⟩
private instance : Repr ByteArray := ⟨fun b _ => repr b.data⟩

def docExamples : TestM Unit := do
  -- struct Seq
  let s := (sn ["farm", "appliance", "faraway", "apple", "fare", "gap", "applicant",
    "applaud"]).keepFirstBytes 3 |>.minimizeByPreference
  checkEq "Seq doc" s (seq [I "far", I "app", E "gap"])
  -- cross_forward
  checkEq "cross_forward basic" ((seq [E "foo", I "bar"]).crossForward (seq [I "quux", E "baz"]))
    (seq [I "fooquux", E "foobaz", I "bar"])
  checkEq "cross_forward infinite other"
    ((seq [E "foo", I "bar"]).crossForward Seq.infinite) (seq [I "foo", I "bar"])
  check "cross_forward infinite other with empty"
    !((seq [E "foo", E "", I "bar"]).crossForward Seq.infinite).isFinite
  check "cross_forward infinite self"
    !(Seq.infinite.crossForward (seq [E "foo", I "bar"])).isFinite
  -- cross_reverse
  checkEq "cross_reverse basic" ((seq [E "foo", I "bar"]).crossReverse (seq [I "quux", E "baz"]))
    (seq [I "quuxfoo", I "bar", E "bazfoo"])
  checkEq "cross_reverse infinite other"
    ((seq [E "foo", I "bar"]).crossReverse Seq.infinite) (seq [I "foo", I "bar"])
  check "cross_reverse infinite other with empty"
    !((seq [E "foo", E "", I "bar"]).crossReverse Seq.infinite).isFinite
  check "cross_reverse infinite self"
    !(Seq.infinite.crossReverse (seq [E "foo", I "bar"])).isFinite
  -- union
  checkEq "union basic" ((sn ["foo", "bar"]).union (sn ["bar", "quux", "foo"]))
    (sn ["foo", "bar", "quux", "foo"])
  checkEq "union infinite len" Seq.infinite.len none
  checkEq "union into infinite" (Seq.infinite.union (sn ["bar", "quux", "foo"])).len none
  -- union_into_empty
  checkEq "union_into_empty basic" ((sn ["a", "", "f", ""]).unionIntoEmpty (sn ["foo"]))
    (sn ["a", "foo", "f"])
  checkEq "union_into_empty no empty" ((sn ["foo", "bar"]).unionIntoEmpty (sn ["bar", "quux", "foo"]))
    (sn ["foo", "bar"])
  -- dedup
  checkEq "dedup" (seq [E "foo", I "foo"]).dedup (seq [I "foo"])
  -- sort
  checkEq "sort" (sn ["foo", "quux", "bar"]).sort (sn ["bar", "foo", "quux"])
  -- reverse_literals
  checkEq "reverse_literals" (sn ["oof", "rab"]).reverseLiterals (sn ["foo", "bar"])
  -- minimize_by_preference
  checkEq "minimize sam samwise" (sn ["sam", "samwise"]).minimizeByPreference (seq [I "sam"])
  checkEq "minimize samwise sam" (sn ["samwise", "sam"]).minimizeByPreference
    (sn ["samwise", "sam"])
  checkEq "minimize empty in middle" (sn ["foo", "bar", "", "quux", "fox"]).minimizeByPreference
    (seq [E "foo", E "bar", I ""])
  checkEq "minimize empty first" (sn ["", "foo", "quux", "fox"]).minimizeByPreference (seq [I ""])
  -- keep_first_bytes, keep_last_bytes
  checkEq "keep_first_bytes" ((sn ["a", "foo", "quux"]).keepFirstBytes 2)
    (seq [E "a", I "fo", I "qu"])
  checkEq "keep_last_bytes" ((sn ["a", "foo", "quux"]).keepLastBytes 2)
    (seq [E "a", I "oo", I "ux"])
  -- longest_common_prefix
  checkEq "lcp foo foobar fo" (sn ["foo", "foobar", "fo"]).longestCommonPrefix (some (bs "fo"))
  checkEq "lcp foo foo" (sn ["foo", "foo"]).longestCommonPrefix (some (bs "foo"))
  checkEq "lcp foo bar" (sn ["foo", "bar"]).longestCommonPrefix (some (bs ""))
  checkEq "lcp empty string" (sn [""]).longestCommonPrefix (some (bs ""))
  checkEq "lcp infinite" Seq.infinite.longestCommonPrefix none
  checkEq "lcp empty" Seq.empty.longestCommonPrefix none
  -- longest_common_suffix
  checkEq "lcs oof raboof of" (sn ["oof", "raboof", "of"]).longestCommonSuffix (some (bs "of"))
  checkEq "lcs foo foo" (sn ["foo", "foo"]).longestCommonSuffix (some (bs "foo"))
  checkEq "lcs foo bar" (sn ["foo", "bar"]).longestCommonSuffix (some (bs ""))
  checkEq "lcs empty string" (sn [""]).longestCommonSuffix (some (bs ""))
  checkEq "lcs infinite" Seq.infinite.longestCommonSuffix none
  checkEq "lcs empty" Seq.empty.longestCommonSuffix none
  -- optimize_for_prefix_by_preference
  checkEq "optimize prefix doc" (sn ["samantha", "sam", "samwise", "frodo"]).optimizeForPrefixByPreference
    (seq [E "samantha", E "sam", E "frodo"])
  check "optimize prefix doc empty"
    !(sn ["samantha", "", "sam", "samwise", "frodo"]).optimizeForPrefixByPreference.isFinite
  check "optimize prefix doc space"
    (sn ["samantha", " ", "sam", "frodo"]).optimizeForPrefixByPreference.isFinite

/-- The `optimize` test (`opt` optimizes an exact `Seq::new` both ways). -/
def optimize : TestM Unit := do
  let opt (xs : List String) := ((sn xs).optimizeForPrefixByPreference,
    (sn xs).optimizeForSuffixByPreference)
  let (p, s) := opt ["foobarfoobar", "foobar", "foobarzfoobar", "foobarfoobar"]
  checkEq "optimize common prefix p" p (seq [I "foobar"])
  checkEq "optimize common prefix s" s (seq [I "foobar"])
  let (p, s) := opt ["abba", "akka", "abccba"]
  checkEq "optimize one-byte prefix p" p (sn ["abba", "akka", "abccba"])
  checkEq "optimize one-byte prefix s" s (sn ["abba", "akka", "abccba"])
  let (p, s) := opt ["sam", "samwise"]
  checkEq "optimize sam p" p (seq [E "sam"])
  checkEq "optimize sam s" s (seq [E "sam", E "samwise"])
  let (p, s) := opt ["foobarfoo", "foo", "", "foozfoo", "foofoo"]
  check "optimize empty p infinite" !p.isFinite
  check "optimize empty s infinite" !s.isFinite
  check "optimize space inexact"
    !(seq [E "foobarfoo", I "foo", E " ", E "foofoo"]).optimizeForPrefixByPreference.isFinite

def extra : TestM Unit := do
  -- Cross-product order: self's literals outer for forward, other's for reverse.
  checkEq "cross_forward order" ((seq [E "a", E "b"]).crossForward (seq [E "x", I "y", E "z"]))
    (seq [E "ax", I "ay", E "az", E "bx", I "by", E "bz"])
  checkEq "cross_reverse order" ((seq [E "a", I "q", E "b"]).crossReverse (seq [E "x", I "y"]))
    (seq [E "xa", I "q", E "xb", I "ya", I "yb"])
  checkEq "cross_reverse empty other drops inexact" ((seq [I "q"]).crossReverse Seq.empty) Seq.empty
  checkEq "cross_forward empty other" ((seq [E "a", E ""]).crossForward Seq.empty) Seq.empty
  checkEq "cross_forward empty self infinite other" (Seq.empty.crossForward Seq.infinite) Seq.empty
  checkEq "cross_forward dedups" ((seq [E "ab", E "a"]).crossForward (seq [E "b", E ""]))
    (seq [E "abb", E "ab", E "a"])
  -- Preference minimization with shared prefixes and suffixes.
  checkEq "minimize shared prefixes"
    (sn ["foobar", "foo", "foobaz", "fo", "bar", "barfoo"]).minimizeByPreference
    (seq [E "foobar", I "foo", E "fo", I "bar"])
  checkEq "minimize shared suffixes" (sn ["abc", "xbc", "bc", "c"]).minimizeByPreference
    (sn ["abc", "xbc", "bc", "c"])
  checkEq "minimize inexact first" (seq [I "ab", E "abc", E "ab"]).minimizeByPreference
    (seq [I "ab"])
  checkEq "minimize duplicate" (sn ["a", "ab", "a"]).minimizeByPreference (seq [I "a"])
  -- Truncation makes a literal inexact only when it removes bytes.
  checkEq "keep_first_bytes exactness" ((seq [E "abc", I "ab", E "abcd"]).keepFirstBytes 3)
    (seq [E "abc", I "ab", I "abc"])
  checkEq "keep_last_bytes then dedup" ((seq [E "abcd", E "xbcd"]).keepLastBytes 3).dedup
    (seq [I "bcd"])
  checkEq "keep_first_bytes 0" ((seq [E "abcd", E "abce"]).keepFirstBytes 0)
    ⟨some #[I "", I ""]⟩
  -- Sort: bytes, then inexact before exact.
  checkEq "sort with exactness" (seq [E "b", I "a", E "a", E "", I "ab"]).sort
    (seq [E "", I "a", E "a", I "ab", E "b"])
  -- push skips only an identical last literal.
  checkEq "push exactness" (seq [E "a", I "a", E "a", E "b"]).literals
    (some #[E "a", I "a", E "a", E "b"])
  checkEq "union dedup exactness" ((seq [E "a"]).union (seq [I "a", E "b"])) (seq [I "a", E "b"])
  checkEq "union empty infinite" (Seq.empty.union Seq.infinite) Seq.infinite
  checkEq "union_into_empty no empty infinite" ((seq [E "a"]).unionIntoEmpty Seq.infinite)
    (seq [E "a"])
  checkEq "union_into_empty infinite" ((seq [E "a", E ""]).unionIntoEmpty Seq.infinite) Seq.infinite
  checkEq "union_into_empty keeps new empties"
    ((seq [E "", E "x", E ""]).unionIntoEmpty (seq [E "x", E ""])) (seq [E "x", E "", E "x"])
  -- The three states.
  checkEq "empty is_exact" Seq.empty.isExact true
  checkEq "empty is_inexact" Seq.empty.isInexact true
  checkEq "infinite is_exact" Seq.infinite.isExact false
  checkEq "infinite is_inexact" Seq.infinite.isInexact true
  checkEq "empty min_literal_len" Seq.empty.minLiteralLen none
  checkEq "exact-empty min_literal_len" (seq [E ""]).minLiteralLen (some 0)
  checkEq "exact-empty is_empty" (seq [E ""]).isEmpty false
  checkEq "empty is_empty" Seq.empty.isEmpty true
  checkEq "max_cross_len infinite" (Seq.empty.maxCrossLen Seq.infinite) none
  checkEq "max_cross_len" ((seq [E "a", E "b"]).maxCrossLen (seq [E "c", E "d", E "e"])) (some 6)
  checkEq "max_literal_len" (seq [E "a", E "abc", I "ab"]).maxLiteralLen (some 3)
  check "empty != exact-empty" (Seq.empty != seq [E ""])
  -- More optimization paths.
  checkEq "optimize empty seq" Seq.empty.optimizeForPrefixByPreference Seq.empty
  checkEq "optimize 4-byte prefix kept" (sn ["zabcdef", "zabcxyz"]).optimizeForPrefixByPreference
    (sn ["zabcdef", "zabcxyz"])
  checkEq "optimize 3-byte suffix kept" (sn ["xyzabc", "uvwabc"]).optimizeForSuffixByPreference
    (sn ["xyzabc", "uvwabc"])
  checkEq "optimize the they then a" (sn ["the", "they", "then", "a"]).optimizeForPrefixByPreference
    (sn ["the", "a"])
  let lits20 := (List.range 20).map fun i => s!"lit{if i < 10 then "0" else ""}{i}xyz"
  checkEq "optimize 20 literals" (sn lits20).optimizeForPrefixByPreference (seq [I "lit"])
  let lits80 := (List.range 80).map fun i =>
    String.ofList [Char.ofNat (65 + i / 10), Char.ofNat (97 + i % 10), 'q', 'q']
  checkEq "optimize 80 literals prefix" (sn lits80).optimizeForPrefixByPreference.len (some 80)
  checkEq "optimize 80 literals suffix" (sn lits80).optimizeForSuffixByPreference.len (some 1)
  checkEq "optimize inexact suffix" (seq [I "abcdef", I "xyz"]).optimizeForSuffixByPreference
    (seq [I "abcdef", I "xyz"])
  checkEq "optimize poisonous e" (seq [I "e", I "xyz"]).optimizeForPrefixByPreference Seq.infinite
  checkEq "ofChar" (Literal.ofChar 'é') (Literal.exact? ⟨#[0xC3, 0xA9]⟩)
  checkEq "ofByte" (Literal.ofByte 0xFF) (Literal.exact? ⟨#[0xFF]⟩)

def rankTable : TestM Unit := do
  let records ← Tests.Golden.load "rank"
  checkEq "rank records" records.size 256
  for r in records do
    match r.getObjValAs? Nat "byte", r.getObjValAs? Nat "rank" with
    | .ok b, .ok k => checkEq s!"rank {b}" (rank b.toUInt8).toNat k
    | _, _ => fail "rank record" (toString r)

/-! ### The `Extractor` tests -/

private def parseHir (pattern : String) : Except String Leangrep.RegexSyntax.Hir :=
  (({ hir := { utf8 := false } } : Leangrep.RegexSyntax.Parser).parse pattern).mapError
    fun e => s!"{pattern}: {repr e}"

private def extractWith (x : Extractor) (pattern : String) : Seq :=
  match parseHir pattern with
  | .ok hir => x.extract hir
  | .error _ => ⟨some #[I "<parse error>"]⟩

private def prefixes (pattern : String) : Seq := extractWith { kind := .prefix } pattern
private def suffixes (pattern : String) : Seq := extractWith { kind := .suffix } pattern
private def e (pattern : String) : Seq × Seq := (prefixes pattern, suffixes pattern)
private def exact (xs : List String) : Seq × Seq := (sn xs, sn xs)
private def inexact (a b : List Literal) : Seq × Seq := (seq a, seq b)
private def infinite : Seq × Seq := (Seq.infinite, Seq.infinite)

/-- `checkEq` named after the Rust test and the pattern. -/
private def ce (test pattern : String) (want : Seq × Seq) (got : Seq × Seq := e pattern) :
    TestM Unit :=
  checkEq s!"{test} {pattern}" got want

def literalTest : TestM Unit := do
  let t := "literal"
  ce t "a" (exact ["a"])
  ce t "aaaaa" (exact ["aaaaa"])
  ce t "(?i-u)a" (exact ["A", "a"])
  ce t "(?i-u)ab" (exact ["AB", "Ab", "aB", "ab"])
  ce t "ab(?i-u)c" (exact ["abC", "abc"])
  let ff := Seq.new #[⟨#[0xFF]⟩]
  ce t r"(?-u:\xFF)" (ff, ff)
  ce t "☃" (exact ["☃"])
  ce t "(?i)☃" (exact ["☃"])
  ce t "☃☃☃☃☃" (exact ["☃☃☃☃☃"])
  ce t "Δ" (exact ["Δ"])
  ce t "δ" (exact ["δ"])
  ce t "(?i)Δ" (exact ["Δ", "δ"])
  ce t "(?i)δ" (exact ["Δ", "δ"])
  ce t "(?i)S" (exact ["S", "s", "ſ"])
  ce t "(?i)s" (exact ["S", "s", "ſ"])
  ce t "(?i)ſ" (exact ["S", "s", "ſ"])
  let letters := "ͱͳͷΐάέήίΰαβγδεζηθικλμνξοπρςστυφχψωϊϋ"
  ce t letters (exact [letters])

def classTest : TestM Unit := do
  let t := "class"
  ce t "[abc]" (exact ["a", "b", "c"])
  ce t "a[123]b" (exact ["a1b", "a2b", "a3b"])
  ce t "[εδ]" (exact ["δ", "ε"])
  ce t r"(?i)[εδ]" (exact ["Δ", "Ε", "δ", "ε", "ϵ"])

def look : TestM Unit := do
  let t := "look"
  for p in [r"a\Ab", r"a\zb", r"a(?m:^)b", r"a(?m:$)b", r"a\bb", r"a\Bb", r"a(?-u:\b)b",
      r"a(?-u:\B)b", r"^ab", r"$ab", r"(?m:^)ab", r"(?m:$)ab", r"\bab", r"\Bab",
      r"(?-u:\b)ab", r"(?-u:\B)ab", r"ab^", r"ab$", r"ab(?m:^)", r"ab(?m:$)", r"ab\b",
      r"ab\B", r"ab(?-u:\b)", r"ab(?-u:\B)"] do
    ce t p (exact ["ab"])
  ce t r"^aZ*b" (seq [I "aZ", E "ab"], seq [I "Zb", E "ab"])

def repetition : TestM Unit := do
  let t := "repetition"
  ce t r"a?" (exact ["a", ""])
  ce t r"a??" (exact ["", "a"])
  ce t r"a*" (inexact [I "a", E ""] [I "a", E ""])
  ce t r"a*?" (inexact [E "", I "a"] [E "", I "a"])
  ce t r"a+" (inexact [I "a"] [I "a"])
  ce t r"(a+)+" (inexact [I "a"] [I "a"])
  ce t r"aZ{0}b" (exact ["ab"])
  ce t r"aZ?b" (exact ["aZb", "ab"])
  ce t r"aZ??b" (exact ["ab", "aZb"])
  ce t r"aZ*b" (inexact [I "aZ", E "ab"] [I "Zb", E "ab"])
  ce t r"aZ*?b" (inexact [E "ab", I "aZ"] [E "ab", I "Zb"])
  ce t r"aZ+b" (inexact [I "aZ"] [I "Zb"])
  ce t r"aZ+?b" (inexact [I "aZ"] [I "Zb"])
  ce t r"aZ{2}b" (exact ["aZZb"])
  ce t r"aZ{2,3}b" (inexact [I "aZZ"] [I "ZZb"])
  ce t r"(abc)?" (exact ["abc", ""])
  ce t r"(abc)??" (exact ["", "abc"])
  ce t r"a*b" (inexact [I "a", E "b"] [I "ab", E "b"])
  ce t r"a*?b" (inexact [E "b", I "a"] [E "b", I "ab"])
  ce t r"ab+" (inexact [I "ab"] [I "b"])
  ce t r"a*b+" (inexact [I "a", I "b"] [I "b"])
  -- Rust's FIXME: these suffixes keep the reverse concatenation's order.
  ce t r"a*b*c" (inexact [I "a", I "b", E "c"] [I "bc", I "ac", E "c"])
  ce t r"(a+)?(b+)?c" (inexact [I "a", I "b", E "c"] [I "bc", I "ac", E "c"])
  ce t r"(a+|)(b+|)c" (inexact [I "a", I "b", E "c"] [I "bc", I "ac", E "c"])
  ce t r"a*b*c*" (inexact [I "a", I "b", I "c", E ""] [I "c", I "b", I "a", E ""])
  ce t r"a*b*c+" (inexact [I "a", I "b", I "c"] [I "c"])
  ce t r"a*b+c" (inexact [I "a", I "b"] [I "bc"])
  ce t r"a*b+c*" (inexact [I "a", I "b"] [I "c", I "b"])
  ce t r"ab*" (inexact [I "ab", E "a"] [I "b", E "a"])
  ce t r"ab*c" (inexact [I "ab", E "ac"] [I "bc", E "ac"])
  ce t r"ab+" (inexact [I "ab"] [I "b"])
  ce t r"ab+c" (inexact [I "ab"] [I "bc"])
  ce t r"z*azb" (inexact [I "z", E "azb"] [I "zazb", E "azb"])
  let abc := ["aaa", "aab", "aba", "abb", "baa", "bab", "bba", "bbb"]
  ce t r"[ab]{3}" (exact abc)
  ce t r"[ab]{3,4}" (inexact (abc.map I) (abc.map I))

def concat : TestM Unit := do
  let t := "concat"
  ce t r"abc()xyz" (exact ["abcxyz"])
  ce t r"(abc)(xyz)" (exact ["abcxyz"])
  ce t r"abc()mno()xyz" (exact ["abcmnoxyz"])
  ce t r"abc[a&&b]xyz" (exact [])
  ce t r"abc[a&&b]*xyz" (exact ["abcxyz"])

def alternation : TestM Unit := do
  let t := "alternation"
  ce t r"abc|mno|xyz" (exact ["abc", "mno", "xyz"])
  ce t r"abc|mZ*o|xyz"
    (inexact [E "abc", I "mZ", E "mo", E "xyz"] [E "abc", I "Zo", E "mo", E "xyz"])
  ce t r"abc|M[a&&b]N|xyz" (exact ["abc", "xyz"])
  ce t r"abc|M[a&&b]*N|xyz" (exact ["abc", "MN", "xyz"])
  ce t r"(?:|aa)aaa" (exact ["aaa", "aaaaa"])
  ce t r"(?:|aa)(?:aaa)*"
    (inexact [I "aaa", E "", I "aaaaa", E "aa"] [I "aaa", E "", E "aa"])
  ce t r"(?:|aa)(?:aaa)*?"
    (inexact [E "", I "aaa", E "aa", I "aaaaa"] [E "", I "aaa", E "aa"])
  ce t r"a|b*" (inexact [E "a", I "b", E ""] [E "a", I "b", E ""])
  ce t r"a|b+" (inexact [E "a", I "b"] [E "a", I "b"])
  ce t r"a*b|c" (inexact [I "a", E "b", E "c"] [I "ab", E "b", E "c"])
  ce t r"a|(?:b|c*)" (inexact [E "a", E "b", I "c", E ""] [E "a", E "b", I "c", E ""])
  ce t r"(a|b)*c|(a|ab)*c"
    (inexact [I "a", I "b", E "c", I "a", I "ab", E "c"]
      [I "ac", I "bc", E "c", I "ac", I "abc", E "c"])
  ce t r"(ab|cd)(ef|gh)" (exact ["abef", "abgh", "cdef", "cdgh"])
  ce t r"(ab|cd)(ef|gh)(ij|kl)" (exact ["abefij", "abefkl", "abghij", "abghkl", "cdefij",
    "cdefkl", "cdghij", "cdghkl"])
  ce t r"(ab){2}" (inexact [E "abab"] [E "abab"])
  ce t r"(ab){2,3}" (inexact [I "abab"] [I "abab"])
  ce t r"(ab){2,}" (inexact [I "abab"] [I "abab"])

def impossible : TestM Unit := do
  let t := "impossible"
  ce t r"[a&&b]" (exact [])
  ce t r"a[a&&b]" (exact [])
  ce t r"[a&&b]b" (exact [])
  ce t r"a[a&&b]b" (exact [])
  ce t r"a|[a&&b]|b" (exact ["a", "b"])
  ce t r"a|c[a&&b]|b" (exact ["a", "b"])
  ce t r"a|[a&&b]d|b" (exact ["a", "b"])
  ce t r"a|c[a&&b]d|b" (exact ["a", "b"])
  ce t r"[a&&b]*" (exact [""])
  ce t r"M[a&&b]*N" (exact ["MN"])

def anything : TestM Unit := do
  let t := "anything"
  ce t r"." infinite
  ce t r"(?s)." infinite
  ce t r"[A-Za-z]" infinite
  ce t r"[A-Z]" infinite
  ce t r"[A-Z]{0}" (exact [""])
  ce t r"[A-Z]?" infinite
  ce t r"[A-Z]*" infinite
  ce t r"[A-Z]+" infinite
  ce t r"1[A-Z]" (seq [I "1"], Seq.infinite)
  ce t r"1[A-Z]2" (seq [I "1"], seq [I "2"])
  ce t r"[A-Z]+123" (Seq.infinite, seq [I "123"])
  ce t r"[A-Z]+123[A-Z]+" infinite
  ce t r"1|[A-Z]|3" infinite
  ce t r"1|2[A-Z]|3" (seq [E "1", I "2", E "3"], Seq.infinite)
  ce t r"1|[A-Z]2|3" (Seq.infinite, seq [E "1", I "2", E "3"])
  ce t r"1|2[A-Z]3|4" (seq [E "1", I "2", E "4"], seq [E "1", I "3", E "4"])
  ce t r"(?:|1)[A-Z]2" (Seq.infinite, seq [I "2"])
  ce t r"a.z" (inexact [I "a"] [I "z"])

def anythingSmallLimits : TestM Unit := do
  let t := "anything_small_limits"
  let e (p : String) :=
    (extractWith { kind := .prefix, limitTotal := 10 } p,
      extractWith { kind := .suffix, limitTotal := 10 } p)
  let abc := ["aaa", "aab", "aba", "abb", "baa", "bab", "bba", "bbb"].map I
  ce t r"[ab]{3}{3}" (seq abc, seq abc) (e r"[ab]{3}{3}")
  let p := r"ab|cd|ef|gh|ij|kl|mn|op|qr|st|uv|wx|yz"
  ce t p infinite (e p)

def empty : TestM Unit := do
  for p in [r"", r"^", r"$", r"(?m:^)", r"(?m:$)", r"\b", r"\B", r"(?-u:\b)", r"(?-u:\B)"] do
    ce "empty" p (exact [""])

def oddsAndEnds : TestM Unit := do
  let t := "odds_and_ends"
  ce t r".a" (Seq.infinite, seq [I "a"])
  ce t r"a." (seq [I "a"], Seq.infinite)
  ce t r"a|." infinite
  ce t r".|a" infinite
  ce t r"M[ou]'?am+[ae]r .*([AEae]l[- ])?[GKQ]h?[aeu]+([dtz][dhz]?)+af[iy]"
    (inexact (["Mo'am", "Moam", "Mu'am", "Muam"].map I)
      (["ddafi", "ddafy", "dhafi", "dhafy", "dzafi", "dzafy", "dafi", "dafy", "tdafi", "tdafy",
        "thafi", "thafy", "tzafi", "tzafy", "tafi", "tafy", "zdafi", "zdafy", "zhafi", "zhafy",
        "zzafi", "zzafy", "zafi", "zafy"].map I))
  ce t r"fn is_([A-Z]+)|fn as_([A-Z]+)" (seq (["fn is_", "fn as_"].map I), Seq.infinite)
  ce t r"foo[A-Z]+bar[A-Z]+quux" (inexact [I "foo"] [I "quux"])
  ce t r"[A-Z]+bar[A-Z]+" infinite
  ce t r"(?m)^Sherlock Holmes|Sherlock Holmes$" (exact ["Sherlock Holmes"])
  ce t r"\bs(?:[ab])" (exact ["sa", "sb"])

def holmes : TestM Unit := do
  let (p, s) := e r"(?i)Holmes"
  let got := ((p.keepFirstBytes 3).minimizeByPreference, (s.keepLastBytes 3).minimizeByPreference)
  ce "holmes" r"(?i)Holmes"
    (inexact (["HOL", "HOl", "HoL", "Hol", "hOL", "hOl", "hoL", "hol"].map I)
      (["MES", "MEs", "Eſ", "MeS", "Mes", "eſ", "mES", "mEs", "meS", "mes"].map I)) got

def holmesAlt : TestM Unit := do
  let pre := prefixes r"(?i)Sherlock|Holmes|Watson|Irene|Adler|John|Baker"
  check "holmes_alt len > 0" (pre.len.any (· > 0)) s!"{repr pre}"
  check "holmes_alt optimized len > 0"
    (pre.optimizeForPrefixByPreference.len.any (· > 0))

def crazyRepeats : TestM Unit := do
  let t := "crazy_repeats"
  ce t r"(?:){4294967295}" (inexact [E ""] [E ""])
  ce t r"(?:){64}{64}{64}{64}{64}{64}" (inexact [E ""] [E ""])
  ce t r"x{0}{4294967295}" (inexact [E ""] [E ""])
  ce t r"(?:|){4294967295}" (inexact [E ""] [E ""])
  ce t r"(?:){8}{8}{8}{8}{8}{8}{8}{8}{8}{8}{8}{8}{8}{8}" (inexact [E ""] [E ""])
  let repa := String.ofList (List.replicate 100 'a')
  ce t r"a{8}{8}{8}{8}{8}{8}{8}{8}{8}{8}{8}{8}{8}{8}" (inexact [I repa] [I repa])

/-- `huge`'s pattern, copied byte for byte from the reference (no `x` flag: its newlines and
indentation are part of it). -/
private def hugePattern : String := r#"(?-u)
        2(?:
          [45]\d{3}|
          7(?:
            1[0-267]|
            2[0-289]|
            3[0-29]|
            4[01]|
            5[1-3]|
            6[013]|
            7[0178]|
            91
          )|
          8(?:
            0[125]|
            [139][1-6]|
            2[0157-9]|
            41|
            6[1-35]|
            7[1-5]|
            8[1-8]|
            90
          )|
          9(?:
            0[0-2]|
            1[0-4]|
            2[568]|
            3[3-6]|
            5[5-7]|
            6[0167]|
            7[15]|
            8[0146-9]
          )
        )\d{4}|
        3(?:
          12?[5-7]\d{2}|
          0(?:
            2(?:
              [025-79]\d|
              [348]\d{1,2}
            )|
            3(?:
              [2-4]\d|
              [56]\d?
            )
          )|
          2(?:
            1\d{2}|
            2(?:
              [12]\d|
              [35]\d{1,2}|
              4\d?
            )
          )|
          3(?:
            1\d{2}|
            2(?:
              [2356]\d|
              4\d{1,2}
            )
          )|
          4(?:
            1\d{2}|
            2(?:
              2\d{1,2}|
              [47]|
              5\d{2}
            )
          )|
          5(?:
            1\d{2}|
            29
          )|
          [67]1\d{2}|
          8(?:
            1\d{2}|
            2(?:
              2\d{2}|
              3|
              4\d
            )
          )
        )\d{3}|
        4(?:
          0(?:
            2(?:
              [09]\d|
              7
            )|
            33\d{2}
          )|
          1\d{3}|
          2(?:
            1\d{2}|
            2(?:
              [25]\d?|
              [348]\d|
              [67]\d{1,2}
            )
          )|
          3(?:
            1\d{2}(?:
              \d{2}
            )?|
            2(?:
              [045]\d|
              [236-9]\d{1,2}
            )|
            32\d{2}
          )|
          4(?:
            [18]\d{2}|
            2(?:
              [2-46]\d{2}|
              3
            )|
            5[25]\d{2}
          )|
          5(?:
            1\d{2}|
            2(?:
              3\d|
              5
            )
          )|
          6(?:
            [18]\d{2}|
            2(?:
              3(?:
                \d{2}
              )?|
              [46]\d{1,2}|
              5\d{2}|
              7\d
            )|
            5(?:
              3\d?|
              4\d|
              [57]\d{1,2}|
              6\d{2}|
              8
            )
          )|
          71\d{2}|
          8(?:
            [18]\d{2}|
            23\d{2}|
            54\d{2}
          )|
          9(?:
            [18]\d{2}|
            2[2-5]\d{2}|
            53\d{1,2}
          )
        )\d{3}|
        5(?:
          02[03489]\d{2}|
          1\d{2}|
          2(?:
            1\d{2}|
            2(?:
              2(?:
                \d{2}
              )?|
              [457]\d{2}
            )
          )|
          3(?:
            1\d{2}|
            2(?:
              [37](?:
                \d{2}
              )?|
              [569]\d{2}
            )
          )|
          4(?:
            1\d{2}|
            2[46]\d{2}
          )|
          5(?:
            1\d{2}|
            26\d{1,2}
          )|
          6(?:
            [18]\d{2}|
            2|
            53\d{2}
          )|
          7(?:
            1|
            24
          )\d{2}|
          8(?:
            1|
            26
          )\d{2}|
          91\d{2}
        )\d{3}|
        6(?:
          0(?:
            1\d{2}|
            2(?:
              3\d{2}|
              4\d{1,2}
            )
          )|
          2(?:
            2[2-5]\d{2}|
            5(?:
              [3-5]\d{2}|
              7
            )|
            8\d{2}
          )|
          3(?:
            1|
            2[3478]
          )\d{2}|
          4(?:
            1|
            2[34]
          )\d{2}|
          5(?:
            1|
            2[47]
          )\d{2}|
          6(?:
            [18]\d{2}|
            6(?:
              2(?:
                2\d|
                [34]\d{2}
              )|
              5(?:
                [24]\d{2}|
                3\d|
                5\d{1,2}
              )
            )
          )|
          72[2-5]\d{2}|
          8(?:
            1\d{2}|
            2[2-5]\d{2}
          )|
          9(?:
            1\d{2}|
            2[2-6]\d{2}
          )
        )\d{3}|
        7(?:
          (?:
            02|
            [3-589]1|
            6[12]|
            72[24]
          )\d{2}|
          21\d{3}|
          32
        )\d{3}|
        8(?:
          (?:
            4[12]|
            [5-7]2|
            1\d?
          )|
          (?:
            0|
            3[12]|
            [5-7]1|
            217
          )\d
        )\d{4}|
        9(?:
          [35]1|
          (?:
            [024]2|
            81
          )\d|
          (?:
            1|
            [24]1
          )\d{2}
        )\d{3}
        "#

def huge : TestM Unit := do
  let (p, s) := e hugePattern
  check "huge suffixes infinite" !s.isFinite
  checkEq "huge prefixes len" p.len (some 243)

/-- Edges the Rust tests and the corpus miss: a repetition count equal to and one above
`limit_repeat`, and a byte class that ends at 0xFF. `oracle literal` printed the values
(session 124). -/
def extractorExtra : TestM Unit := do
  let t := "extractor extra"
  let a10 := String.ofList (List.replicate 10 'a')
  ce t "a{10}" (exact [a10])
  ce t "a{11}" (inexact [I a10] [I a10])
  let fe := Seq.new #[⟨#[0xFE]⟩, ⟨#[0xFF]⟩]
  ce t r"(?-u)[\xFE-\xFF]" (fe, fe)

def extractorTests : TestM Unit := do
  literalTest; classTest; look; repetition; concat; alternation; impossible; anything
  anythingSmallLimits; empty; oddsAndEnds; holmes; holmesAlt; crazyRepeats; huge
  extractorExtra

/-! ### `testdata/golden/literal.jsonl` -/

open Lean (Json) in
private def seqFromJson? (j : Json) : Except String Seq := do
  if j.isNull then return Seq.infinite
  let lits ← (← j.getArr?).mapM fun l => do
    let hex ← (← l.getArrVal? 0).getStr?
    return { bytes := Leangrep.Bstr.Unicode.Fsm.GraphemeBreakFwd.unhex hex,
             exact := ← (← l.getArrVal? 1).getBool? : Literal }
  return ⟨some lits⟩

open Lean (Json) in
def literalGolden : TestM Unit := do
  let records ← Golden.load "literal"
  check "literal.jsonl has records" (records.size > 10000) s!"{records.size}"
  for j in records do
    let r : Except String Unit := do
      let pattern ← j.getObjValAs? String "pattern"
      let (pc, tc) ← (← (← j.getObjVal? "config").getObj?).foldlM (init := ({}, {}))
        fun cfg k v => SyntaxGolden.setOption cfg k v
      let hir ← (({ ast := pc, hir := tc } : Leangrep.RegexSyntax.Parser).parse pattern).mapError
        fun e => s!"does not parse: {repr e}"
      let pre := ({ kind := .prefix } : Extractor).extract hir
      let suf := ({ kind := .suffix } : Extractor).extract hir
      for (key, got) in [("prefix", pre), ("prefix_opt", pre.optimizeForPrefixByPreference),
          ("suffix", suf), ("suffix_opt", suf.optimizeForSuffixByPreference)] do
        let want ← seqFromJson? (← j.getObjVal? key)
        unless got == want do throw s!"{key}: got {repr got}, want {repr want}"
    match r with
    | .ok () => check "literal golden" true
    | .error msg => fail "literal golden" s!"{msg} in {j.compress}"

def run : TestM Unit := do
  docExamples
  optimize
  extra
  rankTable
  extractorTests
  literalGolden

end Tests.SyntaxLiteral
