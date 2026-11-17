import Leangrep.RegexSyntax.Hir
import Tests.Harness

/-!
Suite `syntax-interval` (PLAN.md P2.6): the `class_*` tests of
`regex-syntax-0.8.11/src/hir/mod.rs` that need no Unicode case folding (`class_case_fold_bytes`
is included: byte folding is ASCII only), checks of the small class methods, and the five set
operations, `new` and `push` checked against a bitmap model on generated interval sets over the
universe 0 to 63.

Rust's `uclass` and `bclass` are `u` and `b`; both take `(Char × Char)` pairs, and `b` turns
each `Char` below 256 into the byte of the same value, so `'\xFF'` stands for `b'\xFF'`.
-/
namespace Tests.SyntaxInterval
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir

abbrev Rs := List (Char × Char)

def u (rs : Rs) : ClassUnicode := .new (rs.toArray.map fun (s, e) => .new s e)
def b (rs : Rs) : ClassBytes := .new (rs.toArray.map fun (s, e) => .new s.toUInt8 e.toUInt8)
def ur (c : ClassUnicode) : Rs := c.ranges.toList.map fun r => (r.start, r.end)
def br (c : ClassBytes) : Rs :=
  c.ranges.toList.map fun r => (Char.ofNat r.start.toNat, Char.ofNat r.end.toNat)

/-- `assert_eq!(expected, actual)` where Rust builds `expected` with `uclass` or `bclass`. -/
def eqU (name : String) (actual : ClassUnicode) (expected : Rs) : TestM Unit :=
  checkEq name (ur actual) (ur (u expected))
def eqB (name : String) (actual : ClassBytes) (expected : Rs) : TestM Unit :=
  checkEq name (br actual) (br (b expected))

def c (n : Nat) : Char := Char.ofNat n
def top : Char := c 0x10FFFF

def classRangeCanonical : TestM Unit := do
  let r := ClassUnicodeRange.new (c 0xFF) '\x00'
  checkEq "class_range_canonical_unicode start" r.start '\x00'
  checkEq "class_range_canonical_unicode end" r.end (c 0xFF)
  let r := ClassBytesRange.new 0xFF 0
  checkEq "class_range_canonical_bytes start" r.start 0
  checkEq "class_range_canonical_bytes end" r.end 0xFF

def classCanonicalize : TestM Unit := do
  let cases : List (Rs × Rs) := [
    ([('a', 'c'), ('x', 'z')], [('a', 'c'), ('x', 'z')]),
    ([('x', 'z'), ('a', 'c')], [('a', 'c'), ('x', 'z')]),
    ([('x', 'z'), ('w', 'y')], [('w', 'z')]),
    ([('c', 'f'), ('a', 'g'), ('d', 'j'), ('a', 'c'), ('m', 'p'), ('l', 's')],
      [('a', 'j'), ('l', 's')]),
    ([('x', 'z'), ('u', 'w')], [('u', 'z')]),
    ([('a', 'a'), ('b', 'b')], [('a', 'b')])]
  for (input, expected) in cases do
    checkEq s!"class_canonicalize_unicode {input}" (ur (u input)) expected
    checkEq s!"class_canonicalize_bytes {input}" (br (b input)) expected
  checkEq "class_canonicalize_unicode full" (ur (u [('\x00', top), ('\x00', top)]))
    [('\x00', top)]
  checkEq "class_canonicalize_bytes full" (br (b [('\x00', '\xFF'), ('\x00', '\xFF')]))
    [('\x00', '\xFF')]

def classCaseFoldBytes : TestM Unit := do
  let n := "class_case_fold_bytes"
  let fold (rs : Rs) := (b rs).caseFoldSimple
  eqB n (fold [('C', 'F'), ('A', 'G'), ('D', 'J'), ('A', 'C'), ('M', 'P'), ('L', 'S'),
    ('c', 'f')]) [('A', 'J'), ('L', 'S'), ('a', 'j'), ('l', 's')]
  eqB n (fold [('A', 'Z')]) [('A', 'Z'), ('a', 'z')]
  eqB n (fold [('a', 'z')]) [('A', 'Z'), ('a', 'z')]
  eqB n (fold [('A', 'A'), ('_', '_')]) [('A', 'A'), ('_', '_'), ('a', 'a')]
  eqB n (fold [('A', 'A'), ('=', '=')]) [('=', '='), ('A', 'A'), ('a', 'a')]
  eqB n (fold [('\x00', '\x10')]) [('\x00', '\x10')]
  eqB n (fold [('k', 'k')]) [('K', 'K'), ('k', 'k')]
  eqB n (fold [('@', '@')]) [('@', '@')]

def classNegate : TestM Unit := do
  let n := "class_negate_unicode"
  let neg (rs : Rs) := (u rs).negate
  eqU n (neg [('a', 'a')]) [('\x00', '\x60'), ('\x62', top)]
  eqU n (neg [('a', 'a'), ('b', 'b')]) [('\x00', '\x60'), ('\x63', top)]
  eqU n (neg [('a', 'c'), ('x', 'z')]) [('\x00', '\x60'), ('\x64', '\x77'), ('\x7B', top)]
  eqU n (neg [('\x00', 'a')]) [('\x62', top)]
  eqU n (neg [('a', top)]) [('\x00', '\x60')]
  eqU n (neg [('\x00', top)]) []
  eqU n (neg []) [('\x00', top)]
  eqU n (neg [('\x00', c 0x10FFFD), (top, top)]) [(c 0x10FFFE, c 0x10FFFE)]
  eqU n (neg [('\x00', c 0xD7FF)]) [(c 0xE000, top)]
  eqU n (neg [('\x00', c 0xD7FE)]) [(c 0xD7FF, top)]
  eqU n (neg [(c 0xE000, top)]) [('\x00', c 0xD7FF)]
  eqU n (neg [(c 0xE001, top)]) [('\x00', c 0xE000)]
  let n := "class_negate_bytes"
  let neg (rs : Rs) := (b rs).negate
  eqB n (neg [('a', 'a')]) [('\x00', '\x60'), ('\x62', '\xFF')]
  eqB n (neg [('a', 'a'), ('b', 'b')]) [('\x00', '\x60'), ('\x63', '\xFF')]
  eqB n (neg [('a', 'c'), ('x', 'z')]) [('\x00', '\x60'), ('\x64', '\x77'), ('\x7B', '\xFF')]
  eqB n (neg [('\x00', 'a')]) [('\x62', '\xFF')]
  eqB n (neg [('a', '\xFF')]) [('\x00', '\x60')]
  eqB n (neg [('\x00', '\xFF')]) []
  eqB n (neg []) [('\x00', '\xFF')]
  eqB n (neg [('\x00', '\xFD'), ('\xFF', '\xFF')]) [('\xFE', '\xFE')]

/-- Run the cases of a binary-operation test on both the `_unicode` and the `_bytes` test:
Rust's two variants have the same cases. -/
def binary (name : String) (opU : ClassUnicode → ClassUnicode → ClassUnicode)
    (opB : ClassBytes → ClassBytes → ClassBytes) (cases : List (Rs × Rs × Rs)) : TestM Unit := do
  for (x, y, expected) in cases do
    eqU s!"class_{name}_unicode {x} {y}" (opU (u x) (u y)) expected
    eqB s!"class_{name}_bytes {x} {y}" (opB (b x) (b y)) expected

def classUnion : TestM Unit :=
  binary "union" .union .union [([('a', 'g'), ('m', 't'), ('A', 'C')], [('a', 'z')],
    [('a', 'z'), ('A', 'C')])]

def classIntersect : TestM Unit :=
  binary "intersect" .intersect .intersect [
    ([], [('a', 'a')], []),
    ([('a', 'a')], [('a', 'a')], [('a', 'a')]),
    ([('a', 'a')], [('b', 'b')], []),
    ([('a', 'a')], [('a', 'c')], [('a', 'a')]),
    ([('a', 'b')], [('a', 'c')], [('a', 'b')]),
    ([('a', 'b')], [('b', 'c')], [('b', 'b')]),
    ([('a', 'b')], [('c', 'd')], []),
    ([('b', 'c')], [('a', 'd')], [('b', 'c')]),
    ([('a', 'b'), ('d', 'e'), ('g', 'h')], [('a', 'h')], [('a', 'b'), ('d', 'e'), ('g', 'h')]),
    ([('a', 'b'), ('d', 'e'), ('g', 'h')], [('a', 'b'), ('d', 'e'), ('g', 'h')],
      [('a', 'b'), ('d', 'e'), ('g', 'h')]),
    ([('a', 'b'), ('g', 'h')], [('d', 'e'), ('k', 'l')], []),
    ([('a', 'b'), ('d', 'e'), ('g', 'h')], [('h', 'h')], [('h', 'h')]),
    ([('a', 'b'), ('e', 'f'), ('i', 'j')], [('c', 'd'), ('g', 'h'), ('k', 'l')], []),
    ([('a', 'b'), ('c', 'd'), ('e', 'f')], [('b', 'c'), ('d', 'e'), ('f', 'g')], [('b', 'f')])]

def classDifference : TestM Unit :=
  binary "difference" .difference .difference [
    ([('a', 'a')], [('a', 'a')], []),
    ([('a', 'a')], [], [('a', 'a')]),
    ([], [('a', 'a')], []),
    ([('a', 'z')], [('a', 'a')], [('b', 'z')]),
    ([('a', 'z')], [('z', 'z')], [('a', 'y')]),
    ([('a', 'z')], [('m', 'm')], [('a', 'l'), ('n', 'z')]),
    ([('a', 'c'), ('g', 'i'), ('r', 't')], [('a', 'z')], []),
    ([('a', 'c'), ('g', 'i'), ('r', 't')], [('d', 'v')], [('a', 'c')]),
    ([('a', 'c'), ('g', 'i'), ('r', 't')], [('b', 'g'), ('s', 'u')],
      [('a', 'a'), ('h', 'i'), ('r', 'r')]),
    ([('a', 'c'), ('g', 'i'), ('r', 't')], [('b', 'd'), ('e', 'g'), ('s', 'u')],
      [('a', 'a'), ('h', 'i'), ('r', 'r')]),
    ([('x', 'z')], [('a', 'c'), ('e', 'g'), ('s', 'u')], [('x', 'z')]),
    ([('a', 'z')], [('a', 'c'), ('e', 'g'), ('s', 'u')], [('d', 'd'), ('h', 'r'), ('v', 'z')])]

def classSymmetricDifference : TestM Unit :=
  binary "symmetric_difference" .symmetricDifference .symmetricDifference
    [([('a', 'm')], [('g', 't')], [('a', 'f'), ('n', 't')])]

/-- Not from Rust: the small class methods, from their definitions in `hir/mod.rs`. -/
def classMethods : TestM Unit := do
  checkEq "unicode is_ascii empty" (u []).isAscii true
  checkEq "unicode is_ascii 0x7F" (u [('a', '\x7F')]).isAscii true
  checkEq "unicode is_ascii 0x80" (u [('a', '\x80')]).isAscii false
  checkEq "bytes is_ascii 0x80" (b [('\x80', '\x80')]).isAscii false
  checkEq "unicode minimum_len" (u [(c 0x3B1, c 0x3C9), (c 0x1F600, c 0x1F600)]).minimumLen
    (some 2)
  checkEq "unicode maximum_len" (u [('a', 'a'), (c 0x1F600, c 0x1F600)]).maximumLen (some 4)
  checkEq "unicode minimum_len empty" (u []).minimumLen none
  checkEq "bytes maximum_len" (b [('\xFF', '\xFF')]).maximumLen (some 1)
  checkEq "unicode literal" ((u [(c 0xE9, c 0xE9)]).literal.map (·.toList)) (some [0xC3, 0xA9])
  checkEq "unicode literal two" ((u [('a', 'b')]).literal.map (·.toList)) none
  checkEq "bytes literal" ((b [('\xFF', '\xFF')]).literal.map (·.toList)) (some [0xFF])
  checkEq "to_byte_class" ((u [('a', 'c'), ('\x7F', '\x7F')]).toByteClass.map br)
    (some [('a', 'c'), ('\x7F', '\x7F')])
  checkEq "to_byte_class non-ASCII" ((u [('a', '\x80')]).toByteClass.map br) none
  checkEq "to_unicode_class" ((b [('a', 'c')]).toUnicodeClass.map ur) (some [('a', 'c')])
  checkEq "to_unicode_class non-ASCII" ((b [('\xFF', '\xFF')]).toUnicodeClass.map ur) none
  checkEq "Class is_utf8 bytes" (Class.bytes (b [('\x80', '\x80')])).isUtf8 false
  checkEq "Class is_utf8 unicode" (Class.unicode (u [('\x80', top)])).isUtf8 true
  checkEq "Class is_empty" (Class.unicode (u [])).isEmpty true
  checkEq "Class negate" ((Class.bytes (b [('\x00', '\xFE')])).negate.literal.map (·.toList))
    (some [0xFF])
  -- `push` with an exact match keeps `folded`; any other push clears it.
  let folded := (b [('a', 'z')]).caseFoldSimple
  checkEq "push exact keeps folded" (folded.push (.new 'a'.toUInt8 'z'.toUInt8)).set.folded true
  checkEq "push clears folded" (folded.push (.new 'a'.toUInt8 'a'.toUInt8)).set.folded false

/-! ### Property checks over the universe 0 to 63

A bound type with values 0 to 63 and an interval type over it, so `negate` and the bound
checks are exercised at both ends of the universe. A set's model is a `UInt64` bitmap. -/

structure B64 where
  v : Nat
  deriving BEq, Repr, Inhabited

instance : Bound B64 where
  minValue := ⟨0⟩
  maxValue := ⟨63⟩
  asU32 x := x.v.toUInt32
  increment x := ⟨x.v + 1⟩
  decrement x := ⟨x.v - 1⟩

structure R where
  lo : B64
  hi : B64
  deriving BEq, Repr, Inhabited

instance : Interval R B64 := ⟨R.lo, R.hi, R.mk⟩

def spanBits (l h : Nat) : UInt64 :=
  (List.range (h + 1 - l)).foldl (fun acc k => acc ||| ((1 : UInt64) <<< (l + k).toUInt64)) 0

def bits (s : IntervalSet R) : UInt64 := s.ranges.foldl (fun acc r => acc ||| spanBits r.lo.v r.hi.v) 0

/-- Every range is ordered and inside the universe, and each ends at least two below the next
one's start (sorted, no overlap, not adjacent). -/
def canonical (s : IntervalSet R) : Bool :=
  s.ranges.all (fun r => r.lo.v ≤ r.hi.v && r.hi.v ≤ 63) &&
    (List.range (s.ranges.size - 1)).all fun k => s.ranges[k]!.hi.v + 1 < s.ranges[k + 1]!.lo.v

/-- A random interval, its bounds given to `create` in either order; mostly short ones. -/
def genInterval (g : Rng) : R × Tests.Rng :=
  let (l, g) := g.below 64
  let (wide, g) := g.below 4
  let (w, g) := g.below (if wide == 0 then 64 else 4)
  let h := min 63 (l + w)
  let (swap, g) := g.below 2
  (if swap == 0 then Interval.create ⟨l⟩ ⟨h⟩ else Interval.create ⟨h⟩ ⟨l⟩, g)

/-- A set of zero to five random intervals, and its model built from the raw intervals. -/
def genSet (g : Rng) : IntervalSet R × UInt64 × Tests.Rng := Id.run do
  let (n, g) := g.below 6
  let mut g := g
  let mut rs := #[]
  let mut model : UInt64 := 0
  for _ in [0:n] do
    let (r, g') := genInterval g
    g := g'
    rs := rs.push r
    model := model ||| spanBits r.lo.v r.hi.v
  return (IntervalSet.new rs, model, g)

def properties : TestM Unit := do
  let mut g : Tests.Rng := {}
  let pairs := 1000
  for i in [0:pairs] do
    let (x, mx, g1) := genSet g
    let (y, my, g2) := genSet g1
    let (r, g3) := genInterval g2
    g := g3
    let input := s!"{repr x.ranges} {repr y.ranges}"
    let prop (name : String) (s : IntervalSet R) (expected : UInt64) : TestM Unit :=
      if canonical s && bits s == expected then pass
      else fail s!"{name} #{i}" s!"{input}: got {repr s.ranges}"
    prop "new" x mx
    prop "union" (x.union y) (mx ||| my)
    prop "intersect" (x.intersect y) (mx &&& my)
    prop "difference" (x.difference y) (mx &&& ~~~my)
    prop "symmetric_difference" (x.symmetricDifference y) (mx ^^^ my)
    prop "negate" x.negate (~~~mx)
    prop s!"push {repr r}" (x.push r) (mx ||| spanBits r.lo.v r.hi.v)

def run : TestM Unit := do
  classRangeCanonical
  classCanonicalize
  classCaseFoldBytes
  classNegate
  classUnion
  classIntersect
  classDifference
  classSymmetricDifference
  classMethods
  properties

end Tests.SyntaxInterval
