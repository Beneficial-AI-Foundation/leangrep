import Leangrep.Matcher
import Leangrep.Memchr

/-!
Port of `ripgrep/crates/searcher/src/lines.rs`: routines on lines (`LineIter`, `LineStep`,
`count`, `without_terminator`, `locate`, `preceding`).

Deliberate differences from Rust:
- `LineIter` and `LineStep` are values: `next` returns the item with the advanced iterator
  (Rust's `&mut self`). `LineIter` yields copies of its lines (`extract`); `LineStep.next`
  returns offsets, as in Rust.
- `LineStep.matches` is Lean only: a `for` loop over `next_match`, where Rust writes
  `while let` and mutates the stepper.
- `count` returns `Nat` (D-021).
- Rust slices `bytes[..end]` and panics if `end` is past the end; here the byte search clamps.
-/
namespace Leangrep.Searcher

open Leangrep.Memchr (memchr memrchr)

/-- An explicit iterator over the lines of `bytes[pos..end]`: the caller passes the same bytes
to every `next`. Lines include their terminator and are never empty. -/
structure LineStep where
  lineTerm : UInt8
  pos : Nat
  «end» : Nat
  deriving BEq, Repr

namespace LineStep

def new (lineTerm : UInt8) (start «end» : Nat) : LineStep := { lineTerm, pos := start, «end» }

/-- The start and end of the next line, terminator included. -/
@[inline]
def next (self : LineStep) (bytes : ByteArray) : Option ((Nat × Nat) × LineStep) :=
  match memchr self.lineTerm bytes self.pos self.end with
  | none =>
    if self.pos < self.end then some ((self.pos, self.end), { self with pos := self.end })
    else none
  | some i => some ((self.pos, i + 1), { self with pos := i + 1 })

/-- Like `next`, as a `Match`. -/
@[inline]
def nextMatch (self : LineStep) (bytes : ByteArray) : Option (Matcher.Match × LineStep) :=
  (self.next bytes).map fun ((s, e), st) => (Matcher.Match.new s e, st)

/-- The lines `stepper` has left on `bytes`, to loop over. -/
structure Matches where
  stepper : LineStep
  bytes : ByteArray

/-- `for line in stepper.matches bytes do` is Rust's
`while let Some(line) = stepper.next_match(bytes)`. -/
def «matches» (self : LineStep) (bytes : ByteArray) : Matches := { stepper := self, bytes }

instance [Monad m] : ForIn m Matches Matcher.Match where
  forIn it init f := do
    let mut stepper := it.stepper
    let mut acc := init
    -- Each line is non-empty, so the fuel never runs out first.
    for _ in [0:it.bytes.size + 1] do
      let some (line, st) := stepper.nextMatch it.bytes | break
      stepper := st
      match ← f line acc with
      | .done a => return a
      | .yield a => acc := a
    return acc

end LineStep

/-- An iterator over the lines of `bytes`. Lines include their terminator and are never
empty. -/
structure LineIter where
  bytes : ByteArray
  stepper : LineStep

namespace LineIter

def new (lineTerm : UInt8) (bytes : ByteArray) : LineIter :=
  { bytes, stepper := LineStep.new lineTerm 0 bytes.size }

def next (self : LineIter) : Option (ByteArray × LineIter) :=
  (self.stepper.next self.bytes).map fun ((s, e), st) =>
    (self.bytes.extract s e, { self with stepper := st })

/-- Every remaining line. -/
def toArray (self : LineIter) : Array ByteArray := Id.run do
  let mut out := #[]
  let mut it := self
  -- each line is non-empty, so at most `size` lines remain
  for _ in [0:self.bytes.size + 1] do
    match it.next with
    | none => break
    | some (line, it') => out := out.push line; it := it'
  return out

/-- `Iterator::count`: the number of remaining lines, without copying them. -/
def count (self : LineIter) : Nat := Id.run do
  let mut n := 0
  let mut st := self.stepper
  -- each line is non-empty, so at most `size` lines remain
  for _ in [0:self.bytes.size + 1] do
    match st.next self.bytes with
    | none => break
    | some (_, st') => n := n + 1; st := st'
  return n

end LineIter

namespace Lines

/-- `i + 1` does not wrap below a bound (for the termination proof below). -/
private theorem toNat_succ_of_lt (i lim : USize) (hi : i < lim) : (i + 1).toNat = i.toNat + 1 := by
  have hlt := USize.lt_iff_toNat_lt.mp hi
  have hsz := lim.toNat_lt_size
  rw [USize.toNat_add]
  have h1 : (1 : USize).toNat = 1 := by simp
  rw [h1]
  exact Nat.mod_eq_of_lt (by have := USize.size_eq_two_pow; omega)

/-- `acc` plus the number of bytes equal to `t` in `bytes[i : stop]`. -/
def countFrom (t : UInt8) (bytes : @& ByteArray) (i stop : USize) (h : stop.toNat ≤ bytes.size)
    (acc : USize) : USize :=
  if hi : i < stop then
    let b := bytes.uget i (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hi) h)
    countFrom t bytes (i + 1) stop h (if b == t then acc + 1 else acc)
  else acc
termination_by stop.toNat - i.toNat
decreasing_by
  have := toNat_succ_of_lt i stop hi
  have := USize.lt_iff_toNat_lt.mp hi
  omega

/-- The number of bytes equal to `t` in `bytes[start : stop]` (bounds clamped), without a copy. -/
def countRange (bytes : ByteArray) (t : UInt8) (start : Nat := 0) (stop : Nat := bytes.size) : Nat :=
  let stop := min stop bytes.size
  let start := min start stop
  if h : stop.toUSize.toNat ≤ bytes.size then
    (countFrom t bytes start.toUSize stop.toUSize h 0).toNat
  else 0 -- unreachable: a `ByteArray`'s size fits in a `USize`

/-- The number of occurrences of `lineTerm` in `bytes`: now the loop `countRange`. -/
def count (bytes : ByteArray) (lineTerm : UInt8) : Nat := countRange bytes lineTerm

/-- `bytes` without its line terminator, if it ends with one. -/
def withoutTerminator (bytes : ByteArray) (lineTerm : Matcher.LineTerminator) : ByteArray :=
  let lt := lineTerm.asBytes
  let start := bytes.size - lt.size
  if bytes.size ≥ lt.size && bytes.extract start bytes.size == lt then bytes.extract 0 start
  else bytes

/-- The start and end of the lines that contain `range`, terminators included. -/
def locate (bytes : ByteArray) (lineTerm : UInt8) (range : Matcher.Match) : Matcher.Match :=
  let lineStart := (memrchr lineTerm bytes 0 range.start).map (· + 1) |>.getD 0
  let lineEnd :=
    if range.end > lineStart && bytes[range.end - 1]! == lineTerm then range.end
    else (memchr lineTerm bytes range.end).map (· + 1) |>.getD bytes.size
  Matcher.Match.new lineStart lineEnd

/-- The smallest start of the line `count` lines before the line containing `pos`. A `pos`
just past a terminator belongs to the line that terminator ends. -/
def precedingByPos (bytes : ByteArray) (pos : Nat) (lineTerm : UInt8) (count : Nat) : Nat :=
  if pos == 0 then 0 else
  let pos := if bytes[pos - 1]! == lineTerm then pos - 1 else pos
  -- each round moves `pos` strictly left, so `pos + 1` rounds suffice
  let rec go : Nat → Nat → Nat → Nat
    | 0, _, _ => 0
    | fuel + 1, pos, count =>
      match memrchr lineTerm bytes 0 pos with
      | none => 0
      | some i =>
        if count == 0 then i + 1
        else if i == 0 then 0
        else go fuel i (count - 1)
  go (pos + 1) pos count

/-- The smallest start of the line `count` lines before the last line of `bytes`. -/
def preceding (bytes : ByteArray) (lineTerm : UInt8) (count : Nat) : Nat :=
  precedingByPos bytes bytes.size lineTerm count

end Lines

end Leangrep.Searcher
