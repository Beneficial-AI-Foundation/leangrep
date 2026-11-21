import Leangrep.RegexSyntax.Hir.Literal
import Tests.Harness
import Tests.Golden

/-!
Suite `syntax-literal` (PLAN.md P12.4a): `Seq`, `Literal` and `rank` of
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

P12.4b adds the `Extractor` tests (`holmes`, ...) and the golden extraction records here.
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

def run : TestM Unit := do
  docExamples
  optimize
  extra
  rankTable

end Tests.SyntaxLiteral
