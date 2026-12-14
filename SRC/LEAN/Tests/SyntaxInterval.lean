import CODE.Leangrep.RegexSyntax.Hir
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

/-! ### The statements of PLAN.md P13.16, run

`LeangrepProofs/RegexSyntax/Hir/Interval.lean` states what the set operations do on the two
range types (PLAN.md P13.16 and the tasks it writes). Each theorem is run here in the form it is
printed in: the Boolean twins below are the printed `MemB`, `ValidB`, `SortedB`, `CanonB`,
`MemU`, `ValidU`, `SortedU`, `CanonU`, `GapPair`, `swapCase` and `FoldedOk` (a `∃` over a list is
`List.any`, a `∀` over `k + 1 < rs.size` is `List.range (size - 1)`), and each check tests the
printed hypotheses and then the printed conclusion on the very same definitions. For each
theorem the inputs are every pair of sets drawn from the kinds of set the hypotheses allow
(valid but unsorted, canonical, sorted with adjacent ranges, and for scalar values the negation
of a canonical set); a pair the hypotheses reject is not tested for that theorem, and the count
of pairs tested is printed. Bytes: the conclusion is checked at all 256 bytes. Scalar values: at
the probes, which are every bound of `charVals` and its neighbours up to two away, so that every
point where a set's membership can change is covered. -/

abbrev SB := IntervalSet ClassBytesRange
abbrev SU := IntervalSet ClassUnicodeRange

def memB (rs : Array ClassBytesRange) (x : UInt8) : Bool := rs.any fun r => r.start ≤ x && x ≤ r.end
def memU (rs : Array ClassUnicodeRange) (x : Char) : Bool := rs.any fun r => r.start ≤ x && x ≤ r.end
def validB (rs : Array ClassBytesRange) : Bool := rs.all fun r => r.start ≤ r.end
def sortedB (rs : Array ClassBytesRange) : Bool :=
  validB rs && (List.range (rs.size - 1)).all fun k => rs[k]!.end < rs[k + 1]!.start
def canonB (rs : Array ClassBytesRange) : Bool :=
  validB rs && (List.range (rs.size - 1)).all fun k => rs[k]!.end.toNat + 1 < rs[k + 1]!.start.toNat
def validU (rs : Array ClassUnicodeRange) : Bool := rs.all fun r => r.start ≤ r.end
def sortedU (rs : Array ClassUnicodeRange) : Bool :=
  validU rs && (List.range (rs.size - 1)).all fun k => rs[k]!.end < rs[k + 1]!.start
def canonU (rs : Array ClassUnicodeRange) : Bool :=
  validU rs && (List.range (rs.size - 1)).all fun k => rs[k]!.end.toNat + 1 < rs[k + 1]!.start.toNat
def gapPair (rs : Array ClassUnicodeRange) : Bool :=
  (List.range (rs.size - 1)).any fun k => rs[k]!.end.toNat == 0xD7FF && rs[k + 1]!.start.toNat == 0xE000
def swapCase (x : UInt8) : Option UInt8 :=
  if 65 ≤ x ∧ x ≤ 90 then some (x + 32) else if 97 ≤ x ∧ x ≤ 122 then some (x - 32) else none
def allBytes : List UInt8 := (List.range 256).map (·.toUInt8)
def foldedOk (s : SB) : Bool :=
  !s.folded || allBytes.all fun x => !memB s.ranges x || match swapCase x with
    | some y => memB s.ranges y | none => true

def byteVals : Array UInt8 :=
  #[0, 1, 2, 64, 65, 66, 90, 91, 96, 97, 98, 122, 123, 127, 128, 200, 253, 254, 255]
def charVals : Array Nat := #[0, 1, 0x41, 0x5A, 0x61, 0x7A, 0x7F, 0x80, 0x7FF, 0x800, 0xD000, 0xD7FD,
  0xD7FE, 0xD7FF, 0xE000, 0xE001, 0xE002, 0xF000, 0xFFFF, 0x10000, 0x10FFFE, 0x10FFFF]
def probes : List Char := Id.run do
  let mut out := []
  for v in charVals do
    for d in [0, 1, 2] do
      if (v + d).isValidChar then out := Char.ofNat (v + d) :: out
      if v ≥ d && (v - d).isValidChar then out := Char.ofNat (v - d) :: out
  return out

/-- One printed theorem: how often its hypotheses held, how often its conclusion failed. -/
structure Tally where
  name : String
  held : Nat := 0
  bad : Nat := 0
  first : String := ""

def Tally.add (t : Tally) (hyp : Bool) (concl : Unit → Bool) (msg : Unit → String) : Tally :=
  if !hyp then t
  else if concl () then { t with held := t.held + 1 }
  else { t with held := t.held + 1, bad := t.bad + 1, first := if t.first == "" then msg () else t.first }

/-- Add one run of the theorem called `name` to the tallies. -/
def tally (ts : Array Tally) (name : String) (hyp : Bool) (concl : Unit → Bool)
    (msg : Unit → String) : Array Tally :=
  match ts.findIdx? (·.name == name) with
  | some i => ts.modify i (·.add hyp concl msg)
  | none => ts.push ((Tally.mk name 0 0 "").add hyp concl msg)

def showB (rs : Array ClassBytesRange) : String := toString (rs.map fun r => (r.start.toNat, r.end.toNat))
def showU (rs : Array ClassUnicodeRange) : String :=
  toString (rs.map fun r => (String.ofList (Nat.toDigits 16 r.start.toNat),
    String.ofList (Nat.toDigits 16 r.end.toNat)))

def genRangesB (g : Rng) : Array ClassBytesRange × Rng := Id.run do
  let (n, g) := g.below 4
  let mut g := g
  let mut out := #[]
  for _ in [0:n + 1] do
    let (i, g1) := g.below byteVals.size
    let (j, g2) := g1.below byteVals.size
    let (w, g3) := g2.below 3
    g := g3
    let l := byteVals[i]!
    out := out.push (ClassBytesRange.new l (if w == 0 then l else byteVals[j]!))
  return (out, g)

def genRangesU (g : Rng) : Array ClassUnicodeRange × Rng := Id.run do
  let (n, g) := g.below 4
  let (plant, g) := g.below 4
  let mut g := g
  let mut out := #[]
  for _ in [0:n + 1] do
    let (i, g1) := g.below charVals.size
    let (j, g2) := g1.below charVals.size
    let (w, g3) := g2.below 3
    g := g3
    let l := Char.ofNat charVals[i]!
    out := out.push (ClassUnicodeRange.new l (if w == 0 then l else Char.ofNat charVals[j]!))
  -- a quarter of the sets hold a range ending at U+D7FF and one starting at U+E000
  if plant == 0 then
    out := (out.push (.new (Char.ofNat 0xD7FE) (Char.ofNat 0xD7FF))).push
      (.new (Char.ofNat 0xE000) (Char.ofNat 0xE001))
  else if plant == 1 then
    out := (out.push (.new (Char.ofNat 0xD7FF) (Char.ofNat 0xD7FF))).push
      (.new (Char.ofNat 0xE000) (Char.ofNat 0xE000))
  return (out, g)

/-- Split each range in two adjacent ranges where it can be: sorted and disjoint, not canonical. -/
def splitB (rs : Array ClassBytesRange) : Array ClassBytesRange :=
  rs.foldl (init := #[]) fun out r =>
    if r.start < r.end then (out.push ⟨r.start, r.start⟩).push ⟨r.start + 1, r.end⟩ else out.push r
def splitU (rs : Array ClassUnicodeRange) : Array ClassUnicodeRange :=
  rs.foldl (init := #[]) fun out r =>
    if r.start < r.end && r.start.toNat != 0xD7FF then
      (out.push ⟨r.start, r.start⟩).push ⟨Char.ofNat (r.start.toNat + 1), r.end⟩
    else out.push r

/-- A canonical set's membership turned back into ranges, one per run of members. -/
def runsB (rs : Array ClassBytesRange) : Array ClassBytesRange := Id.run do
  let mut out : Array ClassBytesRange := #[]
  let mut start : Option Nat := none
  for x in [0:257] do
    let inSet := x < 256 && memB rs x.toUInt8
    match start, inSet with
    | none, true => start := some x
    | some st, false =>
      out := out.push ⟨st.toUInt8, (x - 1).toUInt8⟩
      start := none
    | _, _ => pure ()
  return out

def intervalStatementsB (rounds : Nat) : Array Tally := Id.run do
  let mut ts : Array Tally := #[]
  let mut g : Rng := {}
  for _ in [0:rounds] do
    let (va, g1) := genRangesB g
    let (vb, g2) := genRangesB g1
    let (pi, g3) := g2.below byteVals.size
    let (pj, g4) := g3.below byteVals.size
    g := g4
    let pr := ClassBytesRange.new byteVals[pi]! byteVals[pj]!
    let ca : SB := IntervalSet.new va
    let cb : SB := IntervalSet.new vb
    let kindsA : Array SB := #[⟨va, false⟩, ca, ⟨splitB ca.ranges, ca.folded⟩]
    let kindsB : Array SB := #[⟨vb, false⟩, cb, ⟨splitB cb.ranges, cb.folded⟩]
    let msg := fun (a b : SB) (_ : Unit) => s!"a={showB a.ranges} b={showB b.ranges} r={showB #[pr]}"
    ts := tally ts "canonB_canonicalize" (validB va) (fun _ => canonB (IntervalSet.canonicalize va))
      fun _ => s!"canonicalize {showB va}"
    ts := tally ts "memB_canonicalize" (validB va) (fun _ => allBytes.all fun x =>
      memB (IntervalSet.canonicalize va) x == memB va x) fun _ => s!"canonicalize {showB va}"
    ts := tally ts "canonB_new" (validB va) (fun _ => canonB (IntervalSet.new va).ranges)
      fun _ => s!"new {showB va}"
    ts := tally ts "memB_new" (validB va) (fun _ => allBytes.all fun x =>
      memB (IntervalSet.new va).ranges x == memB va x) fun _ => s!"new {showB va}"
    -- `canonB_ext`: same members, so the same array; the second set holds the same members
    -- given in another form, or other members
    for other in [cb.ranges, (IntervalSet.new (splitB ca.ranges)).ranges,
        (IntervalSet.new ca.ranges.reverse).ranges, (IntervalSet.new (ca.ranges ++ cb.ranges)).ranges] do
      ts := tally ts "canonB_ext" (canonB ca.ranges && canonB other)
        (fun _ => !(allBytes.all fun x => memB ca.ranges x == memB other x) || ca.ranges == other)
        fun _ => s!"a={showB ca.ranges} b={showB other}"
      -- the sets that do have the same members are the interesting ones
      ts := tally ts "canonB_ext (same members)"
        (canonB ca.ranges && canonB other && allBytes.all fun x => memB ca.ranges x == memB other x)
        (fun _ => ca.ranges == other) fun _ => s!"a={showB ca.ranges} b={showB other}"
    for a in kindsA do
      for b in kindsB do
        let m := msg a b
        ts := tally ts "memB_union" (validB a.ranges && validB b.ranges) (fun _ => allBytes.all fun x =>
          memB (a.union b).ranges x == (memB a.ranges x || memB b.ranges x)) m
        ts := tally ts "canonB_union" (canonB a.ranges && canonB b.ranges)
          (fun _ => canonB (a.union b).ranges) m
        ts := tally ts "memB_intersect" (sortedB a.ranges && sortedB b.ranges)
          (fun _ => allBytes.all fun x =>
            memB (a.intersect b).ranges x == (memB a.ranges x && memB b.ranges x)) m
        ts := tally ts "canonB_intersect" (canonB a.ranges && canonB b.ranges)
          (fun _ => canonB (a.intersect b).ranges) m
        ts := tally ts "memB_difference" (sortedB a.ranges && sortedB b.ranges)
          (fun _ => allBytes.all fun x =>
            memB (a.difference b).ranges x == (memB a.ranges x && !memB b.ranges x)) m
        ts := tally ts "canonB_difference" (canonB a.ranges && canonB b.ranges)
          (fun _ => canonB (a.difference b).ranges) m
    for a in kindsA do
      let m := msg a a
      ts := tally ts "memB_negate" (canonB a.ranges) (fun _ => allBytes.all fun x =>
        memB a.negate.ranges x == !memB a.ranges x) m
      ts := tally ts "canonB_negate" (canonB a.ranges) (fun _ => canonB a.negate.ranges) m
      ts := tally ts "canonB_push" (canonB a.ranges && pr.start ≤ pr.end)
        (fun _ => canonB (a.push pr).ranges) m
      ts := tally ts "memB_push" (canonB a.ranges && pr.start ≤ pr.end) (fun _ => allBytes.all fun x =>
        memB (a.push pr).ranges x == (memB a.ranges x || (pr.start ≤ x && x ≤ pr.end))) m
    -- `memB_caseFoldSimple`: a set the flag lies about is not covered by the hypothesis `FoldedOk`
    let folded : SB := ca.caseFoldSimple ClassBytesRange.caseFoldSimple
    for a in kindsA ++ #[folded, ⟨va, true⟩, ⟨ca.ranges, true⟩] do
      ts := tally ts "memB_caseFoldSimple" (validB a.ranges && foldedOk a) (fun _ => allBytes.all fun x =>
        memB (a.caseFoldSimple ClassBytesRange.caseFoldSimple).ranges x ==
          (memB a.ranges x || match swapCase x with | some y => memB a.ranges y | none => false))
        fun _ => s!"a={showB a.ranges} folded={a.folded}"
      ts := tally ts "(sets whose flag lies, which FoldedOk refuses)"
        (validB a.ranges && !foldedOk a) (fun _ => true) fun _ => ""
    -- `memB_new`'s companion of the run-length form: `canonB_ext`'s witness
    ts := tally ts "runsB ca = ca" (canonB ca.ranges) (fun _ => runsB ca.ranges == ca.ranges)
      fun _ => s!"{showB ca.ranges} rebuilt {showB (runsB ca.ranges)}"
  return ts

def intervalStatementsU (rounds : Nat) : Array Tally := Id.run do
  let mut ts : Array Tally := #[]
  let mut g : Rng := {}
  for _ in [0:rounds] do
    let (va, g1) := genRangesU g
    let (vb, g2) := genRangesU g1
    let (pi, g3) := g2.below charVals.size
    let (pj, g4) := g3.below charVals.size
    g := g4
    let pr := ClassUnicodeRange.new (Char.ofNat charVals[pi]!) (Char.ofNat charVals[pj]!)
    let ca : SU := IntervalSet.new va
    let cb : SU := IntervalSet.new vb
    let kindsA : Array SU := #[⟨va, false⟩, ca, ⟨splitU ca.ranges, ca.folded⟩, ca.negate]
    let kindsB : Array SU := #[⟨vb, false⟩, cb, ⟨splitU cb.ranges, cb.folded⟩, cb.negate]
    let msg := fun (a b : SU) (_ : Unit) => s!"a={showU a.ranges} b={showU b.ranges} r={showU #[pr]}"
    ts := tally ts "canonU_canonicalize" (validU va) (fun _ => canonU (IntervalSet.canonicalize va))
      fun _ => s!"canonicalize {showU va}"
    ts := tally ts "memU_canonicalize" (validU va) (fun _ => probes.all fun x =>
      memU (IntervalSet.canonicalize va) x == memU va x) fun _ => s!"canonicalize {showU va}"
    ts := tally ts "memU_new" (validU va) (fun _ => probes.all fun x =>
      memU (IntervalSet.new va).ranges x == memU va x) fun _ => s!"new {showU va}"
    ts := tally ts "canonU_new" (validU va) (fun _ => canonU (IntervalSet.new va : SU).ranges)
      fun _ => s!"new {showU va}"
    for other in [cb.ranges, (IntervalSet.new (splitU ca.ranges) : SU).ranges,
        (IntervalSet.new ca.ranges.reverse : SU).ranges] do
      let same := probes.all fun x => memU ca.ranges x == memU other x
      -- the twin of `canonB_ext` with `¬ GapPair` on both sides
      ts := tally ts "canonU_ext_of_no_gapPair (same members)"
        (canonU ca.ranges && canonU other && !gapPair ca.ranges && !gapPair other && same)
        (fun _ => ca.ranges == other) fun _ => s!"a={showU ca.ranges} b={showU other}"
      -- without `¬ GapPair` it is false: [0, D7FF] [E000, 10FFFF] and [0, 10FFFF]
      ts := tally ts "canonU_ext without the hypothesis (a counterexample is expected)"
        (canonU ca.ranges && canonU other && same)
        (fun _ => ca.ranges == other) fun _ => s!"a={showU ca.ranges} b={showU other}"
    for a in kindsA do
      for b in kindsB do
        let m := msg a b
        ts := tally ts "memU_union" (validU a.ranges && validU b.ranges) (fun _ => probes.all fun x =>
          memU (a.union b).ranges x == (memU a.ranges x || memU b.ranges x)) m
        ts := tally ts "canonU_union" (canonU a.ranges && canonU b.ranges)
          (fun _ => canonU (a.union b).ranges) m
        ts := tally ts "memU_intersect" (sortedU a.ranges && sortedU b.ranges)
          (fun _ => probes.all fun x =>
            memU (a.intersect b).ranges x == (memU a.ranges x && memU b.ranges x)) m
        ts := tally ts "canonU_intersect" (canonU a.ranges && canonU b.ranges)
          (fun _ => canonU (a.intersect b).ranges) m
        ts := tally ts "memU_difference" (sortedU a.ranges && sortedU b.ranges)
          (fun _ => probes.all fun x =>
            memU (a.difference b).ranges x == (memU a.ranges x && !memU b.ranges x)) m
        ts := tally ts "canonU_difference" (canonU a.ranges && canonU b.ranges)
          (fun _ => canonU (a.difference b).ranges) m
        -- the same, with a set whose negation crossed the gap (sorted, not canonical)
        ts := tally ts "memU_intersect, memU_difference (an argument is a negation)"
          (sortedU a.ranges && sortedU b.ranges && (gapPair ca.ranges || gapPair cb.ranges))
          (fun _ => probes.all fun x =>
            memU (a.intersect b).ranges x == (memU a.ranges x && memU b.ranges x) &&
            memU (a.difference b).ranges x == (memU a.ranges x && !memU b.ranges x)) m
    for a in kindsA do
      let m := msg a a
      -- `memU_negate` in the form it is printed in
      ts := tally ts "memU_negate" (canonU a.ranges) (fun _ => probes.all fun x =>
        memU a.negate.ranges x ==
          (!memU a.ranges x || (gapPair a.ranges && (x.toNat == 0xD7FF || x.toNat == 0xE000)))) m
      -- the sets that do hold the pair: both characters are in the negation and in the set
      ts := tally ts "memU_negate (a holds the pair)" (canonU a.ranges && gapPair a.ranges)
        (fun _ => memU a.negate.ranges (Char.ofNat 0xD7FF) && memU a.negate.ranges (Char.ofNat 0xE000) &&
          memU a.ranges (Char.ofNat 0xD7FF) && memU a.ranges (Char.ofNat 0xE000)) m
      ts := tally ts "memU_negate_of_no_gapPair" (canonU a.ranges && !gapPair a.ranges)
        (fun _ => probes.all fun x => memU a.negate.ranges x == !memU a.ranges x) m
      ts := tally ts "canonU_negate_of_no_gapPair" (canonU a.ranges && !gapPair a.ranges)
        (fun _ => canonU a.negate.ranges) m
      ts := tally ts "sortedU_negate" (canonU a.ranges) (fun _ => sortedU a.negate.ranges) m
      ts := tally ts "memU_push" (canonU a.ranges && pr.start ≤ pr.end) (fun _ => probes.all fun x =>
        memU (a.push pr).ranges x == (memU a.ranges x || (pr.start ≤ x && x ≤ pr.end))) m
      ts := tally ts "canonU_push" (canonU a.ranges && pr.start ≤ pr.end)
        (fun _ => canonU (a.push pr).ranges) m
  return ts

def reportTallies (ts : Array Tally) (what : String) : TestM Unit := do
  for t in ts do
    let counts := s!"{t.held} runs, {t.bad} failures"
    let note :=
      if t.name.startsWith "canonU_ext without" then " (failures expected: this checks that the statement is false)"
      else if t.name.startsWith "(sets whose flag lies" then " (failures counted, not checked)"
      else ""
    IO.println s!"  [{what}] {t.name}: {counts}{note}"
    if t.name.startsWith "canonU_ext without" then
      -- the statement without `¬ GapPair` is false; the run must find that
      check s!"{what} {t.name}" (t.bad > 0) "no counterexample found"
    else if t.name.startsWith "(sets whose flag lies" then
      check s!"{what} {t.name}" (t.held > 0) "the run never built a set the flag lies about"
    else check s!"{what} {t.name}" (t.bad == 0 && t.held > 0) s!"{counts}; first: {t.first}"

/-- `canonU_ext` without `¬ GapPair` is false: `[0, D7FF] [E000, 10FFFF]` and `[0, 10FFFF]` are both
canonical, hold the same scalar values, and are different arrays. -/
def canonUExtCounterexample : TestM Unit := do
  let a : Array ClassUnicodeRange := #[⟨'\x00', Char.ofNat 0xD7FF⟩, ⟨Char.ofNat 0xE000, Char.ofNat 0x10FFFF⟩]
  let b : Array ClassUnicodeRange := #[⟨'\x00', Char.ofNat 0x10FFFF⟩]
  check "canonU_ext counterexample: both canonical" (canonU a && canonU b)
  check "canonU_ext counterexample: same members" (probes.all fun x => memU a x == memU b x)
  check "canonU_ext counterexample: different arrays" (a != b)
  check "canonU_ext counterexample: the pair is what `¬ GapPair` excludes" (gapPair a && !gapPair b)

def intervalStatements : TestM Unit := do
  reportTallies (intervalStatementsB 2000) "bytes"
  reportTallies (intervalStatementsU 1500) "scalar values"
  canonUExtCounterexample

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
  intervalStatements

end Tests.SyntaxInterval
