import Leangrep.Memchr
import Tests.Harness

/-!
Suite `memchr` (PLAN.md P1.1): the doc examples of `memchr-2.8.3/src/memchr.rs` and
`src/memmem/mod.rs`, edge cases, and agreement of all eight functions with naive list-based
references on generated inputs.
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

/-- Inputs per run; PLAN.md asks for at least 2,000. -/
def iterations : Nat := 3000

def generated : TestM Unit := do
  let mut g : Rng := {}
  for iter in [0:iterations] do
    -- Haystack: length 0 to 64 over the alphabet `abcd`; needles also use `e`, never in it.
    let (len, g1) := g.below 65; g := g1
    let mut hay := ByteArray.empty
    for _ in [0:len] do
      let (b, g1) := g.below 4; g := g1
      hay := hay.push (97 + b.toUInt8)
    -- Range: ordered, up to 2 past the end so clamping is exercised too.
    let (x, g1) := g.below (len + 3); g := g1
    let (y, g1) := g.below (len + 3); g := g1
    let (start, stop) := (min x y, max x y)
    let (b1, g1) := g.below 5; g := g1
    let (b2, g1) := g.below 5; g := g1
    let (b3, g1) := g.below 5; g := g1
    let (n1, n2, n3) := (97 + b1.toUInt8, 97 + b2.toUInt8, 97 + b3.toUInt8)
    -- Needle: length 0 to 4, half the time cut from the haystack so it occurs.
    let (nlen, g1) := g.below 5; g := g1
    let (cut, g1) := g.below 2; g := g1
    let mut needle := ByteArray.empty
    if cut == 0 && nlen ≤ len then
      let (at_, g1) := g.below (len - nlen + 1); g := g1
      needle := hay.extract at_ (at_ + nlen)
    else
      for _ in [0:nlen] do
        let (b, g1) := g.below 5; g := g1
        needle := needle.push (97 + b.toUInt8)
    let ctx := s!"#{iter} hay={String.fromUTF8! hay} [{start},{stop}) \
      n={Char.ofUInt8 n1}{Char.ofUInt8 n2}{Char.ofUInt8 n3} needle={String.fromUTF8! needle}"
    let p1 := (· == n1)
    let p2 := fun b => b == n1 || b == n2
    let p3 := fun b => b == n1 || b == n2 || b == n3
    checkEq s!"memchr {ctx}" (memchr n1 hay start stop) (refFirst p1 hay start stop)
    checkEq s!"memrchr {ctx}" (memrchr n1 hay start stop) (refLast p1 hay start stop)
    checkEq s!"memchr2 {ctx}" (memchr2 n1 n2 hay start stop) (refFirst p2 hay start stop)
    checkEq s!"memrchr2 {ctx}" (memrchr2 n1 n2 hay start stop) (refLast p2 hay start stop)
    checkEq s!"memchr3 {ctx}" (memchr3 n1 n2 n3 hay start stop) (refFirst p3 hay start stop)
    checkEq s!"memrchr3 {ctx}" (memrchr3 n1 n2 n3 hay start stop) (refLast p3 hay start stop)
    let ms := refMatches hay needle start stop
    checkEq s!"find {ctx}" (memmem.find hay needle start stop) ms.head?
    checkEq s!"rfind {ctx}" (memmem.rfind hay needle start stop) ms.getLast?

def run : TestM Unit := do
  docExamples
  edgeCases
  generated

end Tests.Memchr
