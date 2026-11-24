/-!
Port of `regex-syntax-0.8.11/src/hir/interval.rs`: interval sets kept in canonical order (sorted,
no two intervals overlapping or adjacent), the `Interval` and `Bound` traits, and the `Bound`
impls for `u8` and `char`. The `Interval` impls for the class range types are in `Hir.lean`, as
in Rust's `hir/mod.rs`.

Deliberate differences from Rust:
- Operations return a new set instead of updating `self` in place; Rust's "append, then drain"
  buffers become a separate output array.
- `Interval` has no `case_fold_simple` method: `IntervalSet.caseFoldSimple` takes the per-range
  folding function as an argument, so the Unicode one can need the case-folding table (P2.7)
  without this module depending on it.
- `CaseFoldError` is not ported. It only occurs when regex-syntax is built without its
  `unicode-case` feature; this port always has the tables, so folding cannot fail.
- `Bound` compares through `asU32`, which preserves the order of both `u8` and `char`, instead
  of requiring `Ord`. `increment` and `decrement` wrap where Rust's `checked_*().unwrap()` would
  panic; the canonical-order invariant keeps callers from reaching either.
- `Interval.raw` builds an interval from its bounds without reordering them (Rust sets the
  fields of a `Default` value); `create` orders them, as in Rust.
- Not ported: `IntervalSetIter` (use `ranges`).
- `IntervalSet.canonicalize` sorts with Lean's `Array.mergeSort` (by `(lo, hi)`), where Rust uses
  `slice::sort`; the result is the same array (ranges with equal `(lo, hi)` are equal values). The
  reason is the proofs: core has lemmas for `mergeSort` and none for `qsort` (PLAN.md P13.33,
  DECISIONS.md A-27).
-/
namespace Leangrep.RegexSyntax.Hir

/-- The bound of an interval (Rust's `Bound` trait): `UInt8` or `Char`. -/
class Bound (B : Type) where
  minValue : B
  maxValue : B
  asU32 : B → UInt32
  increment : B → B
  decrement : B → B

instance : Bound UInt8 where
  minValue := 0
  maxValue := 255
  asU32 b := b.toUInt32
  increment b := b + 1
  decrement b := b - 1

/-- `char` skips the surrogate gap `D800..=DFFF`. -/
instance : Bound Char where
  minValue := '\x00'
  maxValue := Char.ofNat 0x10FFFF
  asU32 c := c.val
  increment c := if c.val == 0xD7FF then Char.ofNat 0xE000 else Char.ofNat (c.val.toNat + 1)
  decrement c := if c.val == 0xE000 then Char.ofNat 0xD7FF else Char.ofNat (c.val.toNat - 1)

/-- A closed interval with bounds of type `B` (Rust's `Interval` trait). -/
class Interval (I : Type) (B : outParam Type) where
  lower : I → B
  upper : I → B
  /-- The interval with these bounds, in this order. -/
  raw : B → B → I

namespace Interval

variable {I B : Type} [Interval I B] [Bound B]

def lo (i : I) : UInt32 := Bound.asU32 (lower i)
def hi (i : I) : UInt32 := Bound.asU32 (upper i)

/-- A new interval; the bounds may be given in either order. -/
def create (l u : B) : I :=
  if Bound.asU32 l ≤ Bound.asU32 u then raw l u else raw u l

/-- True if the two intervals overlap or are adjacent. -/
def isContiguous (a b : I) : Bool :=
  (max (lo a) (lo b)).toNat ≤ (min (hi a) (hi b)).toNat + 1

def isIntersectionEmpty (a b : I) : Bool :=
  max (lo a) (lo b) > min (hi a) (hi b)

/-- True if `a` is a subset of `b`. -/
def isSubset (a b : I) : Bool :=
  (lo b ≤ lo a && lo a ≤ hi b) && (lo b ≤ hi a && hi a ≤ hi b)

/-- The union of two contiguous intervals; `none` if they are not contiguous. -/
def union (a b : I) : Option I :=
  if !isContiguous a b then none
  else
    let l := if lo a ≤ lo b then lower a else lower b
    let u := if hi a ≥ hi b then upper a else upper b
    some (create l u)

/-- The intersection of two intervals; `none` if it is empty. -/
def intersect (a b : I) : Option I :=
  let l := if lo a ≥ lo b then lower a else lower b
  let u := if hi a ≤ hi b then upper a else upper b
  if Bound.asU32 l ≤ Bound.asU32 u then some (create l u) else none

/-- `a` minus `b`: zero, one or two intervals, the first slot filled before the second. -/
def difference (a b : I) : Option I × Option I :=
  if isSubset a b then (none, none)
  else if isIntersectionEmpty a b then (some a, none)
  else
    -- Both are true or one is, since `a` is not a subset of `b` and they intersect.
    let addLower := lo b > lo a
    let addUpper := hi b < hi a
    let r0 : Option I :=
      if addLower then some (create (lower a) (Bound.decrement (lower b))) else none
    if addUpper then
      let range : I := create (Bound.increment (upper b)) (upper a)
      if r0.isNone then (some range, none) else (r0, some range)
    else (r0, none)

/-- Rust's derived `Ord` on the range structs: by lower bound, then by upper bound. -/
def lt (a b : I) : Bool := lo a < lo b || (lo a == lo b && hi a < hi b)

end Interval

/-- A sorted set of non-overlapping, non-adjacent intervals. `folded` records that the set is
known to be case folded; it is only an optimisation, so equality ignores it, as in Rust. -/
structure IntervalSet (I : Type) where
  ranges : Array I
  folded : Bool
  deriving Repr, Inhabited

instance [BEq I] : BEq (IntervalSet I) := ⟨fun a b => a.ranges == b.ranges⟩

namespace IntervalSet

variable {I B : Type} [Interval I B] [Bound B] [BEq I] [Inhabited I]

/-- True if the ranges are sorted and no two are contiguous. -/
def isCanonical (ranges : Array I) : Bool :=
  (List.range (ranges.size - 1)).all fun k =>
    Interval.lt ranges[k]! ranges[k + 1]! && !Interval.isContiguous ranges[k]! ranges[k + 1]!

/-- Sort the ranges and merge contiguous ones. -/
def canonicalize (ranges : Array I) : Array I :=
  if isCanonical ranges then ranges
  else
    (ranges.mergeSort fun a b => !Interval.lt b a).foldl (init := #[]) fun out r =>
      match out.back? >>= (Interval.union · r) with
      | some u => out.pop.push u
      | none => out.push r

/-- A set from intervals in any order, possibly overlapping. -/
def new (intervals : Array I) : IntervalSet I :=
  -- An empty set is case folded.
  { ranges := canonicalize intervals, folded := intervals.isEmpty }

/-- The intervals, in canonical order. -/
def intervals (self : IntervalSet I) : Array I := self.ranges

/-- Add an interval, merging it with every range it touches. -/
def push (self : IntervalSet I) (interval : I) : IntervalSet I := Id.run do
  let rs := self.ranges
  -- Rust's `binary_search`: the insertion point, or an exact match.
  let i := (rs.findIdx? fun r => !Interval.lt r interval).getD rs.size
  if i < rs.size && rs[i]! == interval then return self
  let mut interval := interval
  let mut start := i
  if i > 0 then
    if let some u := Interval.union rs[i - 1]! interval then
      interval := u
      start := i - 1
  let mut stop := i
  for j in [i:rs.size] do
    match Interval.union interval rs[j]! with
    | some u =>
      interval := u
      stop := j + 1
    | none => break
  -- The new interval may not be folded, so the set no longer is known to be.
  return { ranges := (rs.extract 0 start).push interval ++ rs.extract stop rs.size,
           folded := false }

/-- Add every case variant of every member. `foldRange r acc` appends the variants of the
members of `r` to `acc`, in any order (Rust's `Interval::case_fold_simple`). -/
def caseFoldSimple (self : IntervalSet I) (foldRange : I → Array I → Array I) :
    IntervalSet I :=
  if self.folded then self
  else
    let ranges := self.ranges.foldl (init := self.ranges) fun acc r => foldRange r acc
    { ranges := canonicalize ranges, folded := true }

def union (self other : IntervalSet I) : IntervalSet I :=
  if other.ranges.isEmpty || self.ranges == other.ranges then self
  else
    { ranges := canonicalize (self.ranges ++ other.ranges),
      folded := self.folded && other.folded }

def intersect (self other : IntervalSet I) : IntervalSet I := Id.run do
  if self.ranges.isEmpty then return self
  -- An empty set is case folded.
  if other.ranges.isEmpty then return { ranges := #[], folded := true }
  let (xs, ys) := (self.ranges, other.ranges)
  let mut out := #[]
  let mut a := 0
  let mut b := 0
  -- Each round moves `a` or `b` forward.
  for _ in [0:xs.size + ys.size] do
    if let some ab := Interval.intersect xs[a]! ys[b]! then out := out.push ab
    if Interval.hi xs[a]! < Interval.hi ys[b]! then
      a := a + 1
      if a == xs.size then break
    else
      b := b + 1
      if b == ys.size then break
  return { ranges := out, folded := self.folded && other.folded }

def difference (self other : IntervalSet I) : IntervalSet I := Id.run do
  if self.ranges.isEmpty || other.ranges.isEmpty then return self
  let (xs, ys) := (self.ranges, other.ranges)
  let mut out := #[]
  let mut a := 0
  let mut b := 0
  -- Each round moves `a` or `b` forward.
  for _ in [0:xs.size + ys.size] do
    if !(a < xs.size && b < ys.size) then break
    -- `b` lies wholly before `a`: skip it.
    if Interval.hi ys[b]! < Interval.lo xs[a]! then
      b := b + 1
      continue
    -- `a` lies wholly before `b`: keep it.
    if Interval.hi xs[a]! < Interval.lo ys[b]! then
      out := out.push xs[a]!
      a := a + 1
      continue
    -- They overlap. Subtract each `b` range that touches `a`; one that reaches past `a` may
    -- touch the next `a` range too, so `b` stays on it.
    let mut range := xs[a]!
    let mut lost := false
    for _ in [b:ys.size] do
      if !(b < ys.size && !Interval.isIntersectionEmpty range ys[b]!) then break
      let old := range
      match Interval.difference range ys[b]! with
      | (none, none) =>
        lost := true
        break
      | (some r1, none) | (none, some r1) => range := r1
      | (some r1, some r2) =>
        out := out.push r1
        range := r2
      if Interval.hi ys[b]! > Interval.hi old then break
      b := b + 1
    if !lost then out := out.push range
    a := a + 1
  return { ranges := out ++ xs.extract a xs.size, folded := self.folded && other.folded }

/-- The members of exactly one of the two sets. -/
def symmetricDifference (self other : IntervalSet I) : IntervalSet I :=
  (self.union other).difference (self.intersect other)

/-- Every value of the bound type that is not in the set. -/
def negate (self : IntervalSet I) : IntervalSet I := Id.run do
  let (minV, maxV) := ((Bound.minValue : B), (Bound.maxValue : B))
  -- The set containing everything is case folded.
  if self.ranges.isEmpty then return { ranges := #[Interval.create minV maxV], folded := true }
  let rs := self.ranges
  let mut out := #[]
  if Interval.lo rs[0]! > Bound.asU32 minV then
    out := out.push (Interval.create minV (Bound.decrement (Interval.lower rs[0]!)))
  for i in [1:rs.size] do
    out := out.push (Interval.create (Bound.increment (Interval.upper rs[i - 1]!))
      (Bound.decrement (Interval.lower rs[i]!)))
  if Interval.hi rs.back! < Bound.asU32 maxV then
    out := out.push (Interval.create (Bound.increment (Interval.upper rs.back!)) maxV)
  -- Negation keeps a folded set folded, and `folded` may be a false negative.
  return { ranges := out, folded := self.folded }

end IntervalSet

end Leangrep.RegexSyntax.Hir
