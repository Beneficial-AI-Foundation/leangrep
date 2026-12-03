import CODE.Leangrep.Memchr
import Tests.Harness

/-!
Suite `memchr` (PLAN.md P1.1, P12.7): the doc examples of `memchr-2.8.3/src/memchr.rs` and
`src/memmem/mod.rs`, edge cases, the five tests of `src/arch/all/twoway.rs` (`forward` and
`reverse` over `src/tests/substring/mod.rs`'s seeds) with its maximal-suffix property, and
agreement of every primitive with naive references on 10,000 generated inputs each.
-/
namespace Tests.Memchr
open Leangrep.Memchr

/-- The clamped positions `[start, stop)`, the contract of every function under test. -/
def positions (hay : ByteArray) (start stop : Nat) : List Nat :=
  let stop := min stop hay.size
  List.range' start (stop - start)

def refFirst (p : UInt8 → Bool) (hay : ByteArray) (start stop : Nat) : Option Nat :=
  (positions hay start stop).find? (p hay[·]!)

def refLast (p : UInt8 → Bool) (hay : ByteArray) (start stop : Nat) : Option Nat :=
  (positions hay start stop).reverse.find? (p hay[·]!)

/-- Every offset where `needle` fits inside the clamped range and matches. -/
def refMatches (hay needle : ByteArray) (start stop : Nat) : List Nat :=
  let stop := min stop hay.size
  let start := min start stop
  (List.range' start (stop - start + 1)).filter fun i =>
    i + needle.size ≤ stop && hay.extract i (i + needle.size) == needle

def bytes (s : String) : ByteArray := s.toUTF8

def docExamples : TestM Unit := do
  let h := bytes "the quick brown fox"
  checkEq "memchr doc" (memchr 'k'.toUInt8 h) (some 8)
  checkEq "memrchr doc" (memrchr 'o'.toUInt8 h) (some 17)
  checkEq "memchr2 doc" (memchr2 'k'.toUInt8 'q'.toUInt8 h) (some 4)
  checkEq "memrchr2 doc" (memrchr2 'k'.toUInt8 'o'.toUInt8 h) (some 17)
  checkEq "memchr3 doc" (memchr3 'k'.toUInt8 'q'.toUInt8 'u'.toUInt8 h) (some 4)
  checkEq "memrchr3 doc" (memrchr3 'k'.toUInt8 'o'.toUInt8 'n'.toUInt8 h) (some 17)
  let h := bytes "foo bar baz"
  checkEq "memmem::find doc foo" (memmem.find h (bytes "foo")) (some 0)
  checkEq "memmem::find doc bar" (memmem.find h (bytes "bar")) (some 4)
  checkEq "memmem::find doc quux" (memmem.find h (bytes "quux")) none
  checkEq "memmem::rfind doc foo" (memmem.rfind h (bytes "foo")) (some 0)
  checkEq "memmem::rfind doc bar" (memmem.rfind h (bytes "bar")) (some 4)
  checkEq "memmem::rfind doc ba" (memmem.rfind h (bytes "ba")) (some 8)
  checkEq "memmem::rfind doc quux" (memmem.rfind h (bytes "quux")) none

def edgeCases : TestM Unit := do
  let e := ByteArray.empty
  let a := 'a'.toUInt8
  -- Empty haystack: nothing found, except the empty needle at 0.
  checkEq "empty hay memchr" (memchr a e) none
  checkEq "empty hay memrchr" (memrchr a e) none
  checkEq "empty hay memchr2" (memchr2 a a e) none
  checkEq "empty hay memrchr2" (memrchr2 a a e) none
  checkEq "empty hay memchr3" (memchr3 a a a e) none
  checkEq "empty hay memrchr3" (memrchr3 a a a e) none
  checkEq "empty hay find" (memmem.find e (bytes "a")) none
  checkEq "empty hay rfind" (memmem.rfind e (bytes "a")) none
  checkEq "empty hay find empty" (memmem.find e e) (some 0)
  checkEq "empty hay rfind empty" (memmem.rfind e e) (some 0)
  -- Empty needle: matches at the start (find) and the end (rfind) of the range.
  let h := bytes "abc"
  checkEq "empty needle find" (memmem.find h e) (some 0)
  checkEq "empty needle rfind" (memmem.rfind h e) (some 3)
  checkEq "empty needle find range" (memmem.find h e 1 2) (some 1)
  checkEq "empty needle rfind range" (memmem.rfind h e 1 2) (some 2)
  -- Needle at the first and the last position.
  let h := bytes "xaaxa"
  let x := 'x'.toUInt8
  checkEq "first memchr" (memchr x h) (some 0)
  checkEq "last memrchr" (memrchr a h) (some 4)
  checkEq "first memchr2" (memchr2 'z'.toUInt8 x h) (some 0)
  checkEq "last memrchr2" (memrchr2 'z'.toUInt8 a h) (some 4)
  checkEq "first memchr3" (memchr3 'z'.toUInt8 'y'.toUInt8 x h) (some 0)
  checkEq "last memrchr3" (memrchr3 'z'.toUInt8 'y'.toUInt8 a h) (some 4)
  checkEq "first find" (memmem.find h (bytes "xa")) (some 0)
  checkEq "last rfind" (memmem.rfind h (bytes "xa")) (some 3)
  checkEq "whole find" (memmem.find h h) (some 0)
  checkEq "whole rfind" (memmem.rfind h h) (some 0)
  checkEq "too long find" (memmem.find h (bytes "xaaxax")) none
  -- The range bounds are respected, and out-of-range bounds are clamped.
  checkEq "range excludes stop" (memchr x h 1 3) none
  checkEq "range includes start" (memchr x h 3 4) (some 3)
  checkEq "rfind needle crossing stop" (memmem.rfind h (bytes "xa") 0 4) (some 0)
  checkEq "clamp stop" (memrchr a h 0 99) (some 4)
  checkEq "clamp start past stop" (memchr x h 4 2) none
  checkEq "clamp empty needle" (memmem.find h e 4 2) (some 2)

/-! ### `arch/all/twoway.rs`'s tests -/

/-- `tests/substring/mod.rs`'s `SEEDS`: needle, haystack, forward and reverse answers. -/
def SEEDS : List (String × String × Option Nat × Option Nat) := [
  ("", "", some 0, some 0),
  ("", "a", some 0, some 1),
  ("", "ab", some 0, some 2),
  ("", "abc", some 0, some 3),
  ("a", "", none, none),
  ("a", "a", some 0, some 0),
  ("a", "aa", some 0, some 1),
  ("a", "ba", some 1, some 1),
  ("a", "bba", some 2, some 2),
  ("a", "bbba", some 3, some 3),
  ("a", "bbbab", some 3, some 3),
  ("a", "bbbabb", some 3, some 3),
  ("a", "bbbabbb", some 3, some 3),
  ("a", "bbbbbb", none, none),
  ("ab", "", none, none),
  ("ab", "a", none, none),
  ("ab", "b", none, none),
  ("ab", "ab", some 0, some 0),
  ("ab", "aab", some 1, some 1),
  ("ab", "aaab", some 2, some 2),
  ("ab", "abaab", some 0, some 3),
  ("ab", "baaab", some 3, some 3),
  ("ab", "acb", none, none),
  ("ab", "abba", some 0, some 0),
  ("abc", "ab", none, none),
  ("abc", "abc", some 0, some 0),
  ("abc", "abcz", some 0, some 0),
  ("abc", "abczz", some 0, some 0),
  ("abc", "zabc", some 1, some 1),
  ("abc", "zzabc", some 2, some 2),
  ("abc", "azbc", none, none),
  ("abc", "abzc", none, none),
  ("abczdef", "abczdefzzzzzzzzzzzzzzzzzzzz", some 0, some 0),
  ("abczdef", "zzzzzzzzzzzzzzzzzzzzabczdef", some 20, some 20),
  ("xyz", "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaxyz", some 32, some 32),
  ("\u0000\u0015", "\u0000\u0015\u0015\u0000", some 0, some 0),
  ("\u0000\u001e", "\u001e\u0000", none, none)]

/-- `Seed::generate`: each seed with 0 to 34 `#` before it, then 1 to 34 after it. -/
def seedTests : List (String × String × Option Nat × Option Nat) :=
  SEEDS.flatMap fun (needle, hay, fwd, rev) =>
    let pre := (List.range 35).map fun pad =>
      let h := "".pushn '#' pad ++ hay
      (needle, h, (if needle.isEmpty then some 0 else fwd.map (pad + ·)),
        (if needle.isEmpty then some h.utf8ByteSize else rev.map (pad + ·)))
    let post := (List.range' 1 34).map fun pad =>
      let h := hay.pushn '#' pad
      (needle, h, (if needle.isEmpty then some 0 else fwd),
        (if needle.isEmpty then some h.utf8ByteSize else rev))
    pre ++ post

def twowayForward : TestM Unit := do
  for (needle, hay, fwd, _) in seedTests do
    let (h, n) := (bytes hay, bytes needle)
    checkEq s!"forward {repr needle} in {repr hay}"
      ((memmem.TwoWay.forward n).find none h n 0 h.size) fwd

def twowayReverse : TestM Unit := do
  for (needle, hay, _, rev) in seedTests do
    let (h, n) := (bytes hay, bytes needle)
    checkEq s!"reverse {repr needle} in {repr hay}"
      ((memmem.TwoWay.reverse n).rfind h n 0 h.size) rev

/-- `get_suffix_forward`: the suffix and its period. -/
def suffixForward (needle : String) (kind : memmem.SuffixKind) : String × Nat :=
  let s := memmem.Suffix.forward (bytes needle) kind
  (String.fromUTF8! ((bytes needle).extract s.pos needle.utf8ByteSize), s.period)

def suffixReverse (needle : String) (kind : memmem.SuffixKind) : String × Nat :=
  let s := memmem.Suffix.reverse (bytes needle) kind
  (String.fromUTF8! ((bytes needle).extract 0 s.pos), s.period)

def suffixForwardTest : TestM Unit := do
  let mn (g e : String) (p : Nat) := checkEq s!"suffix_forward min {g}" (suffixForward g .minimal) (e, p)
  let mx (g e : String) (p : Nat) := checkEq s!"suffix_forward max {g}" (suffixForward g .maximal) (e, p)
  mn "a" "a" 1; mx "a" "a" 1
  mn "ab" "ab" 2; mx "ab" "b" 1
  mn "ba" "a" 1; mx "ba" "ba" 2
  mn "abc" "abc" 3; mx "abc" "c" 1
  mn "acb" "acb" 3; mx "acb" "cb" 2
  mn "cba" "a" 1; mx "cba" "cba" 3
  mn "abcabc" "abcabc" 3; mx "abcabc" "cabc" 3
  mn "abcabcabc" "abcabcabc" 3; mx "abcabcabc" "cabcabc" 3
  mn "abczz" "abczz" 5; mx "abczz" "zz" 1
  mn "zzabc" "abc" 3; mx "zzabc" "zzabc" 5
  mn "aaa" "aaa" 1; mx "aaa" "aaa" 1
  mn "foobar" "ar" 2; mx "foobar" "r" 1

def suffixReverseTest : TestM Unit := do
  let mn (g e : String) (p : Nat) := checkEq s!"suffix_reverse min {g}" (suffixReverse g .minimal) (e, p)
  let mx (g e : String) (p : Nat) := checkEq s!"suffix_reverse max {g}" (suffixReverse g .maximal) (e, p)
  mn "a" "a" 1; mx "a" "a" 1
  mn "ab" "a" 1; mx "ab" "ab" 2
  mn "ba" "ba" 2; mx "ba" "b" 1
  mn "abc" "a" 1; mx "abc" "abc" 3
  mn "acb" "a" 1; mx "acb" "ac" 2
  mn "cba" "cba" 3; mx "cba" "c" 1
  mn "abcabc" "abca" 3; mx "abcabc" "abcabc" 3
  mn "abcabcabc" "abcabca" 3; mx "abcabcabc" "abcabcabc" 3
  mn "abczz" "a" 1; mx "abczz" "abczz" 5
  mn "zzabc" "zza" 3; mx "zzabc" "zz" 1
  mn "aaa" "aaa" 1; mx "aaa" "aaa" 1

def regressionRevSmallPeriod : TestM Unit := do
  let (h, n) := (bytes "ababaz", bytes "abab")
  checkEq "regression_rev_small_period" ((memmem.TwoWay.reverse n).rfind h n 0 h.size) (some 0)

/-- Lexicographic order on bytes. -/
def bytesLt (a b : ByteArray) : Bool := a.toList < b.toList

/-- `naive_maximal_suffix_forward`: the greatest suffix. -/
def naiveMaxSuffixForward (b : ByteArray) : ByteArray :=
  (List.range b.size).foldl (fun best i =>
    let s := b.extract i b.size; if bytesLt best s then s else best) ByteArray.empty

def reverseBytes (b : ByteArray) : ByteArray := ⟨b.data.reverse⟩

/-- `qc_suffix_forward_maximal` and `qc_suffix_reverse_maximal` on 2,000 fixed-seed inputs. -/
def suffixMaximalProps : TestM Unit := do
  let mut g : Rng := { state := 0x5EED5 }
  for iter in [0:2000] do
    let (len, g1) := g.below 20; g := g1
    let (k, g1) := g.below 4; g := g1
    let mut b := ByteArray.empty
    for _ in [0:len + 1] do
      let (x, g1) := g.below (k + 2); g := g1
      b := b.push x.toUInt8
    let s := memmem.Suffix.forward b .maximal
    checkEq s!"qc_suffix_forward_maximal #{iter} {b.toList}" (b.extract s.pos b.size).toList
      (naiveMaxSuffixForward b).toList
    let s := memmem.Suffix.reverse b .maximal
    checkEq s!"qc_suffix_reverse_maximal #{iter} {b.toList}" (b.extract 0 s.pos).toList
      (reverseBytes (naiveMaxSuffixForward (reverseBytes b))).toList

/-! ### Units of the prefilter -/

def prefilterUnits : TestM Unit := do
  -- `Pair`: the two rarest bytes by rank, the rarer first (`q` then `U`, computed from
  -- `default_rank.rs` by `Pair::with_ranker`'s loop).
  checkEq "pair Utf8Sequences" ((memmem.Pair.new (bytes "Utf8Sequences")).map fun p => (p.index1, p.index2))
    (some (6, 0))
  checkEq "pair one byte" (memmem.Pair.new (bytes "a")) none
  -- `fallback`: none when the rarest byte ranks above 250 (space 255, `e` 253).
  checkEq "fallback common" ((memmem.Pair.new (bytes " e e")).bind (memmem.Prefilter.fallback · (bytes " e e"))).isSome false
  checkEq "fallback rare" ((memmem.Pair.new (bytes "zq")).bind (memmem.Prefilter.fallback · (bytes "zq"))).isSome true
  -- `PrefilterState`: `skips` starts at 1 and `skips()` is one less, so the prefilter is
  -- effective while it has run fewer than 50 times, then only while it skips 8 bytes a time.
  let st := (List.range 49).foldl (fun (st : memmem.PrefilterState) _ => st.update 0) {}
  checkEq "state 49 skips effective" st.isEffective.1 true
  let st := st.update 0
  checkEq "state 50 short skips ineffective" st.isEffective.1 false
  checkEq "state switched off" st.isEffective.2.isEffective.1 false
  let st := (List.range 51).foldl (fun (st : memmem.PrefilterState) _ => st.update 8) {}
  checkEq "state long skips effective" st.isEffective.1 true
  -- A candidate whose rare byte is in range but whose start is before `pos` is skipped.
  let p : memmem.Prefilter := ⟨'b'.toUInt8, 'c'.toUInt8, 1, 2⟩
  checkEq "prefilter before pos" (p.find (bytes "abcabc") 1 6) (some 3)
  checkEq "prefilter second byte past stop" (p.find (bytes "abcabc") 0 5) (some 0)
  checkEq "prefilter second byte at stop" (p.find (bytes "abcab") 1 5) none
  -- A search long enough for the prefilter to switch itself off: both rare bytes (`z`, `q`) are
  -- in place every 4 bytes, so each call skips 3 bytes and the 50th call finds it ineffective.
  let hay := (List.range 400).foldl (fun h _ => h ++ bytes "zqax") ByteArray.empty ++ bytes "zqab"
  let n := bytes "zqab"
  let f := memmem.Finder.new n
  checkEq "prefilter switches off, has one" (match f.kind with | .twoWay _ (some _) => true | _ => false) true
  checkEq "prefilter switches off, found" (f.find hay) (some 1600)

/-! ### Generated inputs -/

/-- Inputs per run: P12.7 asks for at least 10,000 per changed primitive. -/
def iterations : Nat := 10000

/-- The reference of `Prefilter.find`: the first `a ≥ pos` with both rare bytes in place. -/
def refPrefilter (p : memmem.Prefilter) (hay : ByteArray) (pos stop : Nat) : Option Nat :=
  (List.range' pos (stop - min pos stop)).find? fun a =>
    a + p.index1 < stop && hay[a + p.index1]! == p.byte1 &&
    a + p.index2 < stop && hay[a + p.index2]! == p.byte2

/-- One generated input. Most are short and random; one in four is periodic (a random unit
repeated, with a few bytes changed) with a needle cut from it and changed near its end, so
Two-Way meets repeated near misses; one in twenty is long (up to 3,000 bytes) so the
prefilter's state runs past `MIN_SKIPS`. The alphabet is `abcd` (with a prefilter) or
`" e"` (every byte ranked above 250: Two-Way alone), with `0x00` and `0xFF` sometimes. -/
def genInput (g : Rng) : (ByteArray × ByteArray × Nat × Nat) × Rng := Id.run do
  let mut g := g
  let (mode, g1) := g.below 20; g := g1
  let (alpha, g1) := g.below 3; g := g1
  let letters : Array UInt8 := match alpha with
    | 0 => #[32, 101] | 1 => #[97, 98, 99, 100] | _ => #[97, 98, 0, 255]
  let pick (g : Rng) : UInt8 × Rng := let (i, g) := g.below letters.size; (letters[i]!, g)
  let maxLen := if mode == 0 then 3000 else if mode < 6 then 400 else 64
  let (len, g1) := g.below (maxLen + 1); g := g1
  let mut hay := ByteArray.empty
  if mode < 6 then
    let (ulen, g1) := g.below 6; g := g1
    let mut unit := ByteArray.empty
    for _ in [0:ulen + 1] do
      let (b, g1) := pick g; g := g1
      unit := unit.push b
    for i in [0:len] do hay := hay.push unit[i % unit.size]!
    let (muts, g1) := g.below 4; g := g1
    for _ in [0:muts] do
      if len > 0 then
        let (i, g1) := g.below len; g := g1
        let (b, g1) := pick g; g := g1
        hay := hay.set! i b
  else
    for _ in [0:len] do
      let (b, g1) := pick g; g := g1
      hay := hay.push b
  -- Range: ordered, up to 2 past the end so clamping is exercised too.
  let (x, g1) := g.below (len + 3); g := g1
  let (y, g1) := g.below (len + 3); g := g1
  -- Needle: up to 40 bytes from a periodic haystack, else up to 6; cut from the haystack
  -- half the time, then sometimes changed in its last two bytes (a near miss).
  let (nlen, g1) := g.below (if mode < 6 then 41 else 7); g := g1
  let (cut, g1) := g.below 2; g := g1
  let mut needle := ByteArray.empty
  if cut == 0 && nlen ≤ len then
    let (at_, g1) := g.below (len - nlen + 1); g := g1
    needle := hay.extract at_ (at_ + nlen)
    let (miss, g1) := g.below 3; g := g1
    if miss == 0 && nlen > 0 then
      let (k, g1) := g.below (min 2 nlen); g := g1
      let (b, g1) := pick g; g := g1
      needle := needle.set! (nlen - 1 - k) b
  else
    for _ in [0:nlen] do
      let (b, g1) := pick g; g := g1
      needle := needle.push b
  return ((hay, needle, min x y, max x y), g)

def generated : TestM Unit := do
  let mut g : Rng := {}
  let mut prefiltered := 0
  for iter in [0:iterations] do
    let ((hay, needle, start, stop), g1) := genInput g; g := g1
    let (b1, g1) := g.below 256; g := g1
    let (b2, g1) := g.below 256; g := g1
    let (b3, g1) := g.below 256; g := g1
    -- The byte needles: from the haystack when it has bytes, so they occur.
    let byteAt (k : Nat) : UInt8 := if hay.size == 0 then k.toUInt8 else hay[k % hay.size]!
    let (n1, n2, n3) := (byteAt b1, byteAt b2, if b3 % 7 == 0 then b3.toUInt8 else byteAt b3)
    let ctx := s!"#{iter} hay={hay.toList} [{start},{stop}) n={n1},{n2},{n3} needle={needle.toList}"
    let p1 := (· == n1)
    let p2 := fun b => b == n1 || b == n2
    let p3 := fun b => b == n1 || b == n2 || b == n3
    checkEq s!"memchr {ctx}" (memchr n1 hay start stop) (refFirst p1 hay start stop)
    checkEq s!"memrchr {ctx}" (memrchr n1 hay start stop) (refLast p1 hay start stop)
    checkEq s!"memchr2 {ctx}" (memchr2 n1 n2 hay start stop) (refFirst p2 hay start stop)
    checkEq s!"memrchr2 {ctx}" (memrchr2 n1 n2 hay start stop) (refLast p2 hay start stop)
    checkEq s!"memchr3 {ctx}" (memchr3 n1 n2 n3 hay start stop) (refFirst p3 hay start stop)
    checkEq s!"memrchr3 {ctx}" (memrchr3 n1 n2 n3 hay start stop) (refLast p3 hay start stop)
    let fwd := memmem.findNaive hay needle start stop
    let rev := memmem.rfindNaive hay needle start stop
    checkEq s!"find {ctx}" (memmem.find hay needle start stop) fwd
    checkEq s!"rfind {ctx}" (memmem.rfind hay needle start stop) rev
    -- Two-Way alone, without the prefilter, on the clamped range.
    let (cs, ce) := (min start (min stop hay.size), min stop hay.size)
    if needle.size ≤ ce - cs then
      checkEq s!"two-way {ctx}" ((memmem.TwoWay.forward needle).find none hay needle cs ce) fwd
      checkEq s!"two-way rev {ctx}" ((memmem.TwoWay.reverse needle).rfind hay needle cs ce) rev
    -- One finder, several searches.
    let f := memmem.Finder.new needle
    let fr := memmem.FinderRev.new needle
    if let .twoWay _ (some _) := f.kind then prefiltered := prefiltered + 1
    for s in [start, start / 2, start + 1] do
      checkEq s!"finder from {s} {ctx}" (f.find hay s stop) (memmem.findNaive hay needle s stop)
      checkEq s!"finder rev from {s} {ctx}" (fr.rfind hay s stop) (memmem.rfindNaive hay needle s stop)
    -- The prefilter alone.
    if let some pair := memmem.Pair.new needle then
      let p := memmem.Prefilter.mk needle[pair.index1]! needle[pair.index2]! pair.index1 pair.index2
      let (ps, pe) := (min start ce, ce)
      checkEq s!"prefilter {ctx}" (p.find hay ps pe) (refPrefilter p hay ps pe)
    -- The naive search itself, against the list reference.
    let ms := refMatches hay needle start stop
    checkEq s!"naive {ctx}" fwd ms.head?
    checkEq s!"naive rev {ctx}" rev ms.getLast?
  check "prefiltered finders" (prefiltered ≥ 2000) s!"only {prefiltered}"

/-- Every haystack over `a`, `b`, `c` of 0 to 6 bytes (1,093 of them). -/
def abcHaystacks : List ByteArray :=
  (List.range 7).flatMap fun n =>
    (List.range (3 ^ n)).map fun k =>
      ⟨((List.range n).map fun i => (97 + (k / 3 ^ i) % 3).toUInt8).toArray⟩

/-- P13.9, run before the proofs: the six byte searches against the first (last) index of
`[start, min stop size)` whose byte matches, for every haystack over `a`, `b`, `c` of 0 to 6
bytes and every `start` and `stop` in 0..8. One check per haystack and function. -/
def exhaustive : TestM Unit := do
  let a := 'a'.toUInt8
  let b := 'b'.toUInt8
  let d := 'd'.toUInt8
  let p1 : UInt8 → Bool := (· == a)
  let p2 : UInt8 → Bool := fun x => x == a || x == b
  let p3 : UInt8 → Bool := fun x => x == a || x == b || x == d
  let mut n := 0
  for hay in abcHaystacks do
    n := n + 1
    let mut bad : List String := []
    for start in List.range 9 do
      for stop in List.range 9 do
        let cx := s!"start={start} stop={stop}"
        if memchr a hay start stop != refFirst p1 hay start stop then bad := s!"memchr {cx}" :: bad
        if memchr2 a b hay start stop != refFirst p2 hay start stop then bad := s!"memchr2 {cx}" :: bad
        if memchr3 a b d hay start stop != refFirst p3 hay start stop then bad := s!"memchr3 {cx}" :: bad
        if memrchr a hay start stop != refLast p1 hay start stop then bad := s!"memrchr {cx}" :: bad
        if memrchr2 a b hay start stop != refLast p2 hay start stop then bad := s!"memrchr2 {cx}" :: bad
        if memrchr3 a b d hay start stop != refLast p3 hay start stop then bad := s!"memrchr3 {cx}" :: bad
    check s!"exhaustive abc {hay.toList}" bad.isEmpty s!"{bad.reverse}"
  check "exhaustive abc: 1,093 haystacks" (n == 1093) s!"{n}"

/-- The haystack of `size` bytes for variant `v`, searched for `n`: `filler` (never `n`) throughout,
with `n` planted at none, the first, the last or one random position (variants 0 to 3), or random
bytes drawn from `{0, 127, 128, 255, n}` (variant 4, many matches) or mostly `filler` (variant 5). -/
def libcHay (g : Rng) (size : Nat) (v : Nat) (n : UInt8) : Rng × ByteArray := Id.run do
  let filler := n + 1
  let mut g := g
  let mut a := ByteArray.mk (Array.replicate size filler)
  if v == 1 && size > 0 then a := a.set! 0 n
  else if v == 2 && size > 0 then a := a.set! (size - 1) n
  else if v == 3 && size > 0 then
    let (p, g1) := g.below size
    g := g1
    a := a.set! p n
  else if v == 4 || v == 5 then
    let pool : Array UInt8 := #[0, 127, 128, 255, n]
    for i in [0:size] do
      let (r, g1) := g.below (if v == 4 then 5 else 40)
      g := g1
      if r < 5 then a := a.set! i pool[r]!
  return (g, a)

/-- P13.12: `Memchr.memchr` and `Memchr.memrchr` are extern over libc (`c/leangrep_memchr.c`), so
a call from compiled code runs the C, while `Memchr.findByte` and `Memchr.rfindByte` (not extern) run the
Lean loops that are the definitions. They are compared on haystacks of 0 to 300 bytes (six variants), the
needles 0, 127, 128 and 255, every `start` in 0..63, and `stop` before, at and after `start`, inside the
array, at its size, beyond it and not a scalar (`2^70`); then `start` not a scalar. Reports the comparisons. -/
def libcDifferential : TestM Unit := do
  let mut g : Rng := { state := 0x11BC5EED }
  let mut n := 0
  let mut bad : List String := []
  for size in List.range 301 do
    for v in List.range 6 do
      for needle in [(0 : UInt8), 127, 128, 255] do
        let (g1, hay) := libcHay g size v needle
        g := g1
        let p : UInt8 → Bool := (· == needle)
        for start in List.range 64 do
          let stops := [0, start - 1, start, start + 1, size / 2, size - 1, size, size + 1, size + 100, 2 ^ 70]
          for stop in stops do
            n := n + 2
            if memchr needle hay start stop != Leangrep.Memchr.findByte p hay start stop then
              bad := s!"memchr size={size} v={v} n={needle} start={start} stop={stop}" :: bad
            if memrchr needle hay start stop != Leangrep.Memchr.rfindByte p hay start stop then
              bad := s!"memrchr size={size} v={v} n={needle} start={start} stop={stop}" :: bad
        -- the defaults, and a `start` that is not a scalar
        n := n + 4
        if memchr needle hay != Leangrep.Memchr.findByte p hay 0 hay.size then bad := s!"memchr default size={size}" :: bad
        if memrchr needle hay != Leangrep.Memchr.rfindByte p hay 0 hay.size then bad := s!"memrchr default size={size}" :: bad
        if memchr needle hay (2 ^ 70) != Leangrep.Memchr.findByte p hay (2 ^ 70) hay.size then
          bad := s!"memchr start=2^70 size={size}" :: bad
        if memrchr needle hay (2 ^ 70) != Leangrep.Memchr.rfindByte p hay (2 ^ 70) hay.size then
          bad := s!"memrchr start=2^70 size={size}" :: bad
  check "libc memchr/memrchr = Lean loops" (bad.isEmpty && n ≥ 1000000) s!"{n} comparisons, mismatches: {bad.take 5}"
  IO.println s!"memchr libc differential: {n} comparisons, {bad.length} mismatches"

section
open Leangrep.Memchr.memmem

/-- `hpf` of `Prefilter.find_le_of_occurs` (P13.28), as printed. -/
def PairWF (pf : Prefilter) (needle : ByteArray) : Prop :=
  pf.index1 < needle.size ∧ pf.index2 < needle.size ∧ pf.byte1 = needle[pf.index1]! ∧ pf.byte2 = needle[pf.index2]!
instance (pf : Prefilter) (needle : ByteArray) : Decidable (PairWF pf needle) := by unfold PairWF; infer_instance

/-- `hocc` of `Prefilter.find_le_of_occurs` (P13.28), as printed. -/
def OccAt (needle hay : ByteArray) (pos stop p : Nat) : Prop :=
  pos ≤ p ∧ p + needle.size ≤ stop ∧ ∀ j, j < needle.size → hay[p + j]! = needle[j]!
instance (needle hay : ByteArray) (pos stop p : Nat) : Decidable (OccAt needle hay pos stop p) := by
  unfold OccAt; infer_instance

/-- P13.28: `Prefilter.find_le_of_occurs`, run as printed on `pf` and `needle`: over 4 random haystacks of
0 to 19 bytes over `a` to `c`, every `pos ≤ stop ≤ hay.size` and every `p ≤ stop + 1`. Returns the
comparisons made (`hocc` true), the vacuous ones and the mismatches. (`hsz` holds of every array.) -/
def pairFindRun (g : Rng) (needle : ByteArray) (pf : Prefilter) : Rng × Nat × Nat × Nat := Id.run do
  let mut g := g
  let mut n := 0
  let mut vac := 0
  let mut bad := 0
  for _ in [0:4] do
    let (hl, g1) := g.below 20
    g := g1
    let mut hay := ByteArray.empty
    for _ in [0:hl] do
      let (x, g1) := g.below 3
      g := g1
      hay := hay.push (0x61 + x.toUInt8)
    for stop in [0:hay.size + 1] do
      for pos in [0:stop + 1] do
        for p in [0:stop + 2] do
          if decide (OccAt needle hay pos stop p) then
            n := n + 1
            match pf.find hay pos stop with
            | some k => if !(pos ≤ k && k ≤ p) then bad := bad + 1
            | none => bad := bad + 1
          else vac := vac + 1
  return (g, n, vac, bad)

/-- P13.28 and P13.29: `find_le_of_occurs` on the prefilters `Finder.new` builds (`Finder.new_find_le_of_occurs`)
and on arbitrary pairs of positions of the needle (`Prefilter.find_le_of_occurs`), with `PairWF` checked
on each; `Pair.new_lt` on random needles of 0 to 300 bytes. -/
def packedPairContracts : TestM Unit := do
  let mut g : Rng := { state := 0x9AC4ED }
  let mut finderPfs := 0
  let mut finderN := 0
  let mut finderVac := 0
  let mut finderBad := 0
  let mut wfBad := 0
  let mut genPfs := 0
  let mut genN := 0
  let mut genVac := 0
  let mut genBad := 0
  for _ in [0:600] do
    let (len, g1) := g.below 7
    g := g1
    let mut needle := ByteArray.empty
    for _ in [0:len + 2] do
      let (x, g1) := g.below 3
      g := g1
      needle := needle.push (0x61 + x.toUInt8)
    -- the prefilter `Finder.new` builds
    if let { kind := .twoWay _ (some pf), .. } := Finder.new needle then
      finderPfs := finderPfs + 1
      if !decide (PairWF pf needle) then wfBad := wfBad + 1
      let (g1, n, vac, bad) := pairFindRun g needle pf
      g := g1
      finderN := finderN + n; finderVac := finderVac + vac; finderBad := finderBad + bad
    -- any two positions of the needle
    let (i1, g1) := g.below needle.size
    let (i2, g1) := g1.below needle.size
    g := g1
    let pf : Prefilter := { byte1 := needle[i1]!, byte2 := needle[i2]!, index1 := i1, index2 := i2 }
    genPfs := genPfs + 1
    let (g1, n, vac, bad) := pairFindRun g needle pf
    g := g1
    genN := genN + n; genVac := genVac + vac; genBad := genBad + bad
  let mut pn := 0
  let mut pnSome := 0
  let mut pnLong := 0
  let mut pnBad := 0
  for _ in [0:3000] do
    let (len, g1) := g.below 301
    g := g1
    let mut needle := ByteArray.empty
    for _ in [0:len] do
      let (x, g1) := g.below 256
      g := g1
      needle := needle.push x.toUInt8
    pn := pn + 1
    match Pair.new needle with
    | none => if needle.size ≥ 2 then pnBad := pnBad + 1
    | some pair =>
      pnSome := pnSome + 1
      if needle.size > 255 then pnLong := pnLong + 1
      if !(pair.index1 < needle.size && pair.index2 < needle.size) then pnBad := pnBad + 1
  IO.println s!"  packed-pair: finder-built {finderPfs} prefilters, find_le_of_occurs {finderN} comparisons ({finderVac} vacuous), {finderBad} mismatches, {wfBad} violations of the byte and index facts; arbitrary pairs {genPfs} prefilters, {genN} comparisons ({genVac} vacuous), {genBad} mismatches; Pair.new_lt {pn} needles ({pnSome} with a pair, {pnLong} longer than 255), {pnBad} violations"
  check "memchr/packed-pair/finder" (finderBad == 0 && wfBad == 0 && finderN ≥ 10000) s!"{finderBad} mismatches, {wfBad} violations, {finderN} comparisons"
  check "memchr/packed-pair/general" (genBad == 0 && genN ≥ 10000) s!"{genBad} mismatches, {genN} comparisons"
  check "memchr/packed-pair/pair_new_lt" (pnBad == 0 && pnLong ≥ 100) s!"{pnBad} violations, {pnLong} long needles"

end

def run : TestM Unit := do
  packedPairContracts
  exhaustive
  libcDifferential
  docExamples
  edgeCases
  twowayForward
  twowayReverse
  suffixForwardTest
  suffixReverseTest
  regressionRevSmallPeriod
  suffixMaximalProps
  prefilterUnits
  generated

end Tests.Memchr
