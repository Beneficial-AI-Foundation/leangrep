import CODE.Leangrep.Matcher
import CODE.Leangrep.Memchr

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
- `count` and `countRange` run `countFromWords` (PLAN.md P21.2): eight bytes a step as one machine
  word, where Rust calls `memchr`'s vector count. It is proved equal to the byte loop `countFrom`
  (`LeangrepProofs/Searcher/Lines.lean`, `countFromWords_eq`), which stays as its definition's last
  step and as what the proofs of `countRange` read.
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

/-- `i + k` does not wrap when eight bytes are left below `stop` (for `word8`'s reads and for
`countFromWords`' step). -/
private theorem toNat_add_of_room (i stop k : USize) (hk : k.toNat ≤ 8)
    (h8 : i.toNat + 8 ≤ stop.toNat) : (i + k).toNat = i.toNat + k.toNat := by
  have hsz := stop.toNat_lt_size
  have := USize.size_eq_two_pow
  rw [USize.toNat_add]
  exact Nat.mod_eq_of_lt (by omega)

/-- Eight bytes are left: `8 ≤ stop - i` on machine words, below `stop`, as a fact about `Nat`s. -/
private theorem room_of_le_sub (i stop : USize) (hi : i < stop) (h8 : 8 ≤ stop - i) :
    i.toNat + 8 ≤ stop.toNat := by
  have h2 := USize.lt_iff_toNat_lt.mp hi
  have h1 := USize.le_iff_toNat_le.mp h8
  rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (Nat.le_of_lt h2))] at h1
  have h3 : (8 : USize).toNat = 8 := by simp
  omega

/-- The eight bytes from `i` as one word, the byte at `i` lowest. The compiled code is one
eight-byte load (clang joins the eight reads). -/
@[inline]
def word8 (bytes : @& ByteArray) (i stop : USize) (h8 : i.toNat + 8 ≤ stop.toNat)
    (h : stop.toNat ≤ bytes.size) : UInt64 :=
  (bytes.uget i (by omega)).toUInt64 |||
  ((bytes.uget (i + 1) (by rw [toNat_add_of_room i stop 1 (by simp) h8]; simp; omega)).toUInt64 <<< 8) |||
  ((bytes.uget (i + 2) (by rw [toNat_add_of_room i stop 2 (by simp) h8]; simp; omega)).toUInt64 <<< 16) |||
  ((bytes.uget (i + 3) (by rw [toNat_add_of_room i stop 3 (by simp) h8]; simp; omega)).toUInt64 <<< 24) |||
  ((bytes.uget (i + 4) (by rw [toNat_add_of_room i stop 4 (by simp) h8]; simp; omega)).toUInt64 <<< 32) |||
  ((bytes.uget (i + 5) (by rw [toNat_add_of_room i stop 5 (by simp) h8]; simp; omega)).toUInt64 <<< 40) |||
  ((bytes.uget (i + 6) (by rw [toNat_add_of_room i stop 6 (by simp) h8]; simp; omega)).toUInt64 <<< 48) |||
  ((bytes.uget (i + 7) (by rw [toNat_add_of_room i stop 7 (by simp) h8]; simp; omega)).toUInt64 <<< 56)

/-- How many of the eight bytes of `w` are zero. Per byte: the low seven bits plus `0x7f`
carry into the high bit unless they are all zero, and `||| w` sets the high bit when it was set;
so the high bit of `y` is clear exactly for a zero byte. The multiply adds the eight flags into
the top byte (at most 8, so nothing carries out of a byte on the way). -/
@[inline]
def zeroBytes (w : UInt64) : UInt64 :=
  let y := ((w &&& 0x7f7f7f7f7f7f7f7f) + 0x7f7f7f7f7f7f7f7f) ||| w
  ((((~~~y) &&& 0x8080808080808080) >>> 7) * 0x0101010101010101) >>> 56

/-- `countFrom`, eight bytes a step while eight are left, then `countFrom` for the rest
(PLAN.md P21.2): 4.1 to 1.1 ms on a 15 MB file. Equal to `countFrom`
(`LeangrepProofs/Searcher/Lines.lean`, `countFromWords_eq`). -/
def countFromWords (t : UInt8) (bytes : @& ByteArray) (i stop : USize)
    (h : stop.toNat ≤ bytes.size) (acc : USize) : USize :=
  if hi : i < stop then
    if h8 : 8 ≤ stop - i then
      have hroom : i.toNat + 8 ≤ stop.toNat := room_of_le_sub i stop hi h8
      let w := word8 bytes i stop hroom h ^^^ (t.toUInt64 * 0x0101010101010101)
      countFromWords t bytes (i + 8) stop h (acc + (zeroBytes w).toUSize)
    else countFrom t bytes i stop h acc
  else acc
termination_by stop.toNat - i.toNat
decreasing_by
  have hroom := room_of_le_sub i stop hi h8
  have := toNat_add_of_room i stop 8 (by simp) hroom
  have h3 : (8 : USize).toNat = 8 := by simp
  omega

/-- The number of bytes equal to `t` in `bytes[start : stop]` (bounds clamped), without a copy. -/
def countRange (bytes : ByteArray) (t : UInt8) (start : Nat := 0) (stop : Nat := bytes.size) : Nat :=
  let stop := min stop bytes.size
  let start := min start stop
  if h : stop.toUSize.toNat ≤ bytes.size then
    (countFromWords t bytes start.toUSize stop.toUSize h 0).toNat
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
