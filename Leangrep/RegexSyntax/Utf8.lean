/-!
Port of `regex-syntax-0.8.11/src/utf8.rs`: converts a range of Unicode scalar values into
sequences of UTF-8 byte ranges that match exactly the encodings of the scalar values in the
range (no surrogates, no other invalid UTF-8). The Thompson compiler (P3.8) builds its
Unicode classes from these.

Deliberate differences from Rust:
- `Utf8Sequence`'s variants hold their ranges as separate fields instead of an array, and
  `as_slice` returns an `Array`. `reverse` returns the reversed sequence.
- The iterator is a value: `Utf8Sequences.next` returns the next sequence and the iterator to
  continue with; `toArray` collects. Rust's labelled loops (`continue 'INNER` with a narrowed
  range `r`) push `r` back onto the range stack and pop it again, which visits the same
  ranges in the same order, so `next` is one recursive function.
- `Debug` is `ToString`, with the same text (`[C2-DF][80-BF]`).
-/
namespace Leangrep.RegexSyntax.Utf8

/-- `MAX_UTF8_BYTES`. -/
def MAX_UTF8_BYTES : Nat := 4

/-- `Utf8Range`: a single inclusive range of UTF-8 bytes. -/
structure Utf8Range where
  start : UInt8
  «end» : UInt8
  deriving BEq, Repr, Inhabited, Ord

/-- `Utf8Range::new`. -/
def Utf8Range.new (start «end» : UInt8) : Utf8Range := { start, «end» }

/-- `Utf8Range::matches`: whether `b` is in this range. -/
def Utf8Range.matches (self : Utf8Range) (b : UInt8) : Bool :=
  self.start ≤ b && b ≤ self.end

private def hexByte (b : UInt8) : String :=
  String.ofList (Nat.toDigits 16 b.toNat |>.map Char.toUpper)

/-- `Debug for Utf8Range`: `[X]` or `[X-Y]`, upper-case hex without padding. -/
instance : ToString Utf8Range where
  toString r :=
    if r.start == r.end then s!"[{hexByte r.start}]"
    else s!"[{hexByte r.start}-{hexByte r.end}]"

/-- `Utf8Sequence`: a sequence of one to four byte ranges. A byte sequence matches it when
each successive byte is in the successive range. -/
inductive Utf8Sequence where
  | one (r0 : Utf8Range)
  | two (r0 r1 : Utf8Range)
  | three (r0 r1 r2 : Utf8Range)
  | four (r0 r1 r2 r3 : Utf8Range)
  deriving BEq, Repr, Inhabited, Ord

namespace Utf8Sequence

/-- `Utf8Sequence::from_encoded_range`: pairs the encoded bytes of a range's start and end,
which have the same length. -/
def fromEncodedRange (start «end» : List UInt8) : Utf8Sequence :=
  match start, «end» with
  | [s0, s1], [e0, e1] => .two ⟨s0, e0⟩ ⟨s1, e1⟩
  | [s0, s1, s2], [e0, e1, e2] => .three ⟨s0, e0⟩ ⟨s1, e1⟩ ⟨s2, e2⟩
  | [s0, s1, s2, s3], [e0, e1, e2, e3] => .four ⟨s0, e0⟩ ⟨s1, e1⟩ ⟨s2, e2⟩ ⟨s3, e3⟩
  | _, _ => panic! "invalid encoded length" -- unreachable: callers pass two encodings of 2 to 4 bytes of equal length

/-- `Utf8Sequence::as_slice`. -/
def asSlice : Utf8Sequence → Array Utf8Range
  | .one r0 => #[r0]
  | .two r0 r1 => #[r0, r1]
  | .three r0 r1 r2 => #[r0, r1, r2]
  | .four r0 r1 r2 r3 => #[r0, r1, r2, r3]

/-- `Utf8Sequence::len`: between 1 and 4. -/
def len (self : Utf8Sequence) : Nat := self.asSlice.size

/-- `Utf8Sequence::reverse`. -/
def reverse : Utf8Sequence → Utf8Sequence
  | .one r0 => .one r0
  | .two r0 r1 => .two r1 r0
  | .three r0 r1 r2 => .three r2 r1 r0
  | .four r0 r1 r2 r3 => .four r3 r2 r1 r0

/-- `Utf8Sequence::matches`: whether a prefix of `bytes` matches this sequence. -/
def «matches» (self : Utf8Sequence) (bytes : ByteArray) : Bool :=
  let rs := self.asSlice
  bytes.size ≥ rs.size && (rs.zipIdx.all fun (r, i) => r.matches bytes[i]!)

instance : ToString Utf8Sequence where
  toString s := String.join (s.asSlice.toList.map toString)

end Utf8Sequence

/-- `ScalarRange`: an inclusive range of `u32`, possibly empty or holding surrogates. -/
structure ScalarRange where
  start : UInt32
  «end» : UInt32
  deriving BEq, Repr, Inhabited

namespace ScalarRange

/-- `ScalarRange::split`: the parts below and above the surrogates, if the range overlaps
them. Either part may be invalid. -/
def split (self : ScalarRange) : Option (ScalarRange × ScalarRange) :=
  if self.start < 0xE000 && self.end > 0xD7FF then
    some (⟨self.start, 0xD7FF⟩, ⟨0xE000, self.end⟩)
  else none

/-- `ScalarRange::is_valid`: `start <= end`. -/
def isValid (self : ScalarRange) : Bool := self.start ≤ self.end

/-- `ScalarRange::is_ascii`. -/
def isAscii (self : ScalarRange) : Bool := self.isValid && self.end ≤ 0x7F

/-- `ScalarRange::as_ascii`. -/
def asAscii (self : ScalarRange) : Option Utf8Range :=
  if self.isAscii then some ⟨self.start.toUInt8, self.end.toUInt8⟩ else none

/-- `ScalarRange::encode`: the UTF-8 encodings of the start and the end. Both are scalar
values of the same encoded length when the iterator calls this. -/
def encode (self : ScalarRange) : List UInt8 × List UInt8 :=
  (String.utf8EncodeChar (Char.ofNat self.start.toNat),
   String.utf8EncodeChar (Char.ofNat self.end.toNat))

end ScalarRange

/-- `max_scalar_value`: the largest scalar value encoded in `nbytes` bytes. -/
def maxScalarValue : Nat → UInt32
  | 1 => 0x007F
  | 2 => 0x07FF
  | 3 => 0xFFFF
  | _ => 0x0010_FFFF

/-- `Utf8Sequences`: the iterator. The sequences it yields match exactly the UTF-8 encodings
of the scalar values in the range, and no two match the same bytes. -/
structure Utf8Sequences where
  rangeStack : Array ScalarRange
  deriving Repr, Inhabited

namespace Utf8Sequences

/-- `Utf8Sequences::new`. -/
def new (start «end» : Char) : Utf8Sequences :=
  { rangeStack := #[⟨start.val, «end».val⟩] }

/-- `Utf8Sequences::reset`. -/
def reset (_ : Utf8Sequences) (start «end» : Char) : Utf8Sequences := new start «end»

/-- `Utf8Sequences::push`. -/
def push (self : Utf8Sequences) (start «end» : UInt32) : Utf8Sequences :=
  { rangeStack := self.rangeStack.push ⟨start, «end»⟩ }

/-- The second loop of `next`: the first split of `r` at a boundary of `i` continuation
bytes, as (the range to push, the narrowed `r`). -/
private def splitContinuation (r : ScalarRange) : Option (ScalarRange × ScalarRange) :=
  (List.range' 1 (MAX_UTF8_BYTES - 1)).findSome? fun i =>
    let m : UInt32 := ((1 : UInt32) <<< (6 * i).toUInt32) - 1
    if (r.start &&& ~~~m) != (r.end &&& ~~~m) then
      if (r.start &&& m) != 0 then
        some (⟨(r.start ||| m) + 1, r.end⟩, { r with «end» := r.start ||| m })
      else if (r.end &&& m) != m then
        some (⟨r.end &&& ~~~m, r.end⟩, { r with «end» := (r.end &&& ~~~m) - 1 })
      else none
    else none

/-- `Iterator::next`: the next sequence and the iterator after it, or `none` at the end. -/
partial def next (self : Utf8Sequences) : Option (Utf8Sequence × Utf8Sequences) := do
  let r ← self.rangeStack.back?
  let self : Utf8Sequences := { rangeStack := self.rangeStack.pop }
  -- `continue 'INNER` with a narrowed `r`: push both parts, the narrowed one last.
  let again (pushed narrowed : ScalarRange) :=
    next ((self.push pushed.start pushed.end).push narrowed.start narrowed.end)
  if let some (r1, r2) := r.split then
    return ← again r2 r1
  if !r.isValid then
    return ← next self
  let lengthSplit := (List.range' 1 (MAX_UTF8_BYTES - 1)).find? fun i =>
    let max := maxScalarValue i
    r.start ≤ max && max < r.end
  if let some i := lengthSplit then
    let max := maxScalarValue i
    return ← again ⟨max + 1, r.end⟩ { r with «end» := max }
  if let some asciiRange := r.asAscii then
    return (.one asciiRange, self)
  if let some (pushed, narrowed) := splitContinuation r then
    return ← again pushed narrowed
  let (start, «end») := r.encode
  return (Utf8Sequence.fromEncodedRange start «end», self)

/-- Every remaining sequence, in order (`collect::<Vec<_>>()`). -/
partial def toArray (self : Utf8Sequences) : Array Utf8Sequence :=
  go self #[]
where
  go (it : Utf8Sequences) (acc : Array Utf8Sequence) : Array Utf8Sequence :=
    match it.next with
    | some (s, it) => go it (acc.push s)
    | none => acc

end Utf8Sequences

end Leangrep.RegexSyntax.Utf8
