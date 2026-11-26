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
  ranges in the same order, so `next` is one recursive function. Both `next` and `toArray` are
  total (PLAN.md P13.41, so that they can be proved about): every recursive call of `next` is on a
  range stack that weighs less (`stackWeight`), and `toArray` recurses on the stack `next` returns.
- `Debug` is `ToString`, with the same text (`[C2-DF][80-BF]`).
- `toArrayFast` (P18.5a) is what the compiler and grep-regex call: `toArray` as one loop over the
  range stack, with no iterator value, no `Option` and no list between two steps. Its tests are
  those of `next` written out (`lengthBoundary`, `contSplit`), and a leaf's sequence is built from
  the two ends directly (`ScalarRange.encodeRange`). It returns the array `toArray` returns
  (`toArrayFast_eq`, `LeangrepProofs/RegexSyntax/Utf8.lean`); `next` and `toArray` stay as the
  port of Rust's iterator, and the theorems of P13.42 to P13.44 are about them.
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

/-- The weight of one range of the stack, which `Utf8Sequences.next` makes smaller at every step:
`4 * size - 1` for a range with `start ≤ end` (`size` counted in `u32` values), 3 for an empty range
that `ScalarRange.split` still splits, 1 for any other empty range. -/
def ScalarRange.weight (r : ScalarRange) : Nat :=
  if r.start ≤ r.end then 4 * (r.end.toNat - r.start.toNat + 1) - 1
  else if r.split.isSome then 3 else 1

/-- The weight of a stack of ranges: the sum of the weights of its ranges. -/
def stackWeight (st : Array ScalarRange) : Nat := (st.toList.map ScalarRange.weight).sum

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

/-- The weight of a stack with a range pushed on it. -/
private theorem stackWeight_push (st : Array ScalarRange) (a : ScalarRange) :
    stackWeight (st.push a) = stackWeight st + a.weight := by
  simp [stackWeight, Array.toList_push, List.sum_append]

/-- The weight of a stack is the weight of its top range and the weight of the rest. -/
private theorem stackWeight_pop (st : Array ScalarRange) (r : ScalarRange)
    (h : st.back? = some r) : stackWeight st = stackWeight st.pop + r.weight := by
  obtain ⟨ys, rfl⟩ := Array.back?_eq_some_iff.1 h
  rw [Array.pop_push, stackWeight_push]

private theorem ScalarRange.one_le_weight (r : ScalarRange) : 1 ≤ r.weight := by
  unfold ScalarRange.weight
  split <;> try split
  all_goals omega

private theorem weight_split (r r1 r2 : ScalarRange) (h : r.split = some (r1, r2)) :
    r1.weight + r2.weight < r.weight := by
  have h0 := h
  unfold ScalarRange.split at h
  split at h
  next hc =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt32.lt_iff_toNat_lt] at hc
    obtain ⟨h1, h2⟩ := hc
    have e1 : (⟨r.start, 0xD7FF⟩ : ScalarRange).split = none := by simp [ScalarRange.split]
    have e2 : (⟨0xE000, r.end⟩ : ScalarRange).split = none := by simp [ScalarRange.split]
    unfold ScalarRange.weight
    rw [e1, e2, h0]
    simp only [UInt32.le_iff_toNat_le, Option.isSome_some, Option.isSome_none]
    have : (0xD7FF : UInt32).toNat = 55295 := rfl
    have : (0xE000 : UInt32).toNat = 57344 := rfl
    have := UInt32.lt_iff_toNat_lt.1 h2
    by_cases hA : r.start.toNat ≤ 55295 <;> by_cases hB : 57344 ≤ r.end.toNat <;>
      by_cases hC : r.start.toNat ≤ r.end.toNat <;> simp [hA, hB, hC] <;> omega
  · simp at h

/-- Below the four-byte maximum, so that `max + 1` does not wrap. -/
private theorem maxScalarValue_le (i : Nat) (hi : i ∈ List.range' 1 (MAX_UTF8_BYTES - 1)) :
    (maxScalarValue i).toNat ≤ 0xFFFF := by
  have : i = 1 ∨ i = 2 ∨ i = 3 := by
    simp only [List.mem_range'_1, MAX_UTF8_BYTES] at hi; omega
  rcases this with rfl | rfl | rfl <;> decide

private theorem weight_lengthSplit (r : ScalarRange) (i : Nat) (hv : r.isValid = true) (_hs : r.split = none)
    (h : (List.range' 1 (MAX_UTF8_BYTES - 1)).find? (fun i =>
      let max := maxScalarValue i
      r.start ≤ max && max < r.end) = some i) :
    (⟨maxScalarValue i + 1, r.end⟩ : ScalarRange).weight + (⟨r.start, maxScalarValue i⟩ : ScalarRange).weight <
      r.weight := by
  have hi := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  have hM := maxScalarValue_le i hi
  simp only [Bool.and_eq_true, decide_eq_true_eq, UInt32.le_iff_toNat_le, UInt32.lt_iff_toNat_lt] at hp
  simp only [ScalarRange.isValid, decide_eq_true_eq, UInt32.le_iff_toNat_le] at hv
  have e1 : (maxScalarValue i + 1).toNat = (maxScalarValue i).toNat + 1 := by
    rw [UInt32.toNat_add]; simp; omega
  unfold ScalarRange.weight
  simp only [UInt32.le_iff_toNat_le, e1]
  have hA : (maxScalarValue i).toNat + 1 ≤ r.end.toNat := hp.2
  have hB : r.start.toNat ≤ (maxScalarValue i).toNat := hp.1
  simp [hA, hB, hv]
  omega

/-- The second loop of `next`: the first split of `r` at a boundary of `i` continuation
bytes, as (the range to push, the narrowed `r`). -/
def splitContinuation (r : ScalarRange) : Option (ScalarRange × ScalarRange) :=
  (List.range' 1 (MAX_UTF8_BYTES - 1)).findSome? fun i =>
    let m : UInt32 := ((1 : UInt32) <<< (6 * i).toUInt32) - 1
    if (r.start &&& ~~~m) != (r.end &&& ~~~m) then
      if (r.start &&& m) != 0 then
        some (⟨(r.start ||| m) + 1, r.end⟩, { r with «end» := r.start ||| m })
      else if (r.end &&& m) != m then
        some (⟨r.end &&& ~~~m, r.end⟩, { r with «end» := (r.end &&& ~~~m) - 1 })
      else none
    else none

private theorem testBit_notMask (k i : Nat) (hk : k ≤ 32) :
    (UInt32.size - 1 - (2 ^ k - 1)).testBit i = decide (k ≤ i ∧ i < 32) := by
  have h1 : UInt32.size - 1 - (2 ^ k - 1) = 2 ^ k * (2 ^ (32 - k) - 1) := by
    have h2 : 2 ^ k * 2 ^ (32 - k) = 2 ^ 32 := by rw [← Nat.pow_add]; congr 1; omega
    have h3 : 0 < 2 ^ k := Nat.two_pow_pos k
    have h4 : 0 < 2 ^ (32 - k) := Nat.two_pow_pos _
    have h5 : UInt32.size = 2 ^ 32 := rfl
    rw [Nat.mul_sub, Nat.mul_one, h2, h5]
    omega
  rw [h1, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one]
  by_cases h : k ≤ i <;> by_cases h' : i < 32 <;> simp [h, h'] <;> omega

private theorem and_notMask (x k : Nat) (hx : x < 2 ^ 32) (hk : k ≤ 32) :
    x &&& (UInt32.size - 1 - (2 ^ k - 1)) = 2 ^ k * (x / 2 ^ k) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, testBit_notMask k i hk, Nat.testBit_two_pow_mul, Nat.testBit_div_two_pow]
  by_cases h : k ≤ i
  · by_cases h' : i < 32
    · simp [h, h']
    · have : x.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
      have : x.testBit (i - k + k) = false := by rw [Nat.sub_add_cancel h]; assumption
      simp [*]
  · simp [h]

private theorem or_mask (x k : Nat) :
    x ||| (2 ^ k - 1) = 2 ^ k * (x / 2 ^ k) + (2 ^ k - 1) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hp : 2 ^ k - 1 < 2 ^ k := Nat.sub_lt (Nat.two_pow_pos k) (by decide)
  rw [Nat.testBit_or, Nat.testBit_two_pow_mul_add _ hp, Nat.testBit_div_two_pow,
    Nat.testBit_two_pow_sub_one]
  by_cases h : i < k
  · simp [h]
  · simp [h]; rw [Nat.sub_add_cancel (by omega)]


private theorem arith (a x y : Nat) (ha : 0 < a) (hxy : x ≤ y) (h : x - x % a ≠ y - y % a) :
    x - x % a + (a - 1) < y ∧ x < y - y % a := by
  have hx := Nat.div_add_mod x a
  have hy := Nat.div_add_mod y a
  have hxm := Nat.mod_lt x ha
  have hym := Nat.mod_lt y ha
  have hq : x / a ≤ y / a := Nat.div_le_div_right hxy
  have hne : x / a ≠ y / a := by
    intro e
    apply h
    have := Nat.div_add_mod x a
    have := Nat.div_add_mod y a
    rw [e] at *
    omega
  have hlt : x / a + 1 ≤ y / a := by omega
  have hmul : a * (x / a + 1) ≤ a * (y / a) := Nat.mul_le_mul_left a hlt
  rw [Nat.mul_add, Nat.mul_one] at hmul
  omega


private theorem lt32 (x : UInt32) : x.toNat < 2 ^ 32 := x.toNat_lt_size

private theorem toNat_or_mask (x m : UInt32) (k : Nat) (hm : m.toNat = 2 ^ k - 1) :
    (x ||| m).toNat = x.toNat - x.toNat % 2 ^ k + (2 ^ k - 1) := by
  have := Nat.div_add_mod x.toNat (2 ^ k)
  rw [UInt32.toNat_or, hm, or_mask x.toNat k]
  omega

private theorem toNat_and_notMask (x m : UInt32) (k : Nat) (hk : k ≤ 32)
    (hm : m.toNat = 2 ^ k - 1) : (x &&& ~~~m).toNat = x.toNat - x.toNat % 2 ^ k := by
  have := Nat.div_add_mod x.toNat (2 ^ k)
  rw [UInt32.toNat_and, UInt32.toNat_not, hm, and_notMask x.toNat k (lt32 x) hk]
  omega

private theorem le_or_mask (x m : UInt32) (k : Nat) (hm : m.toNat = 2 ^ k - 1) : x ≤ (x ||| m) := by
  rw [UInt32.le_iff_toNat_le, toNat_or_mask x m k hm]
  have := Nat.mod_lt x.toNat (Nat.two_pow_pos k)
  have := Nat.mod_le x.toNat (2 ^ k)
  omega

private theorem or_mask_lt (x y m : UInt32) (k : Nat) (hk : k ≤ 32) (hm : m.toNat = 2 ^ k - 1)
    (h : (x &&& ~~~m) ≠ (y &&& ~~~m)) (hxy : x ≤ y) : (x ||| m) < y := by
  have h' : x.toNat - x.toNat % 2 ^ k ≠ y.toNat - y.toNat % 2 ^ k := by
    rw [← toNat_and_notMask x m k hk hm, ← toNat_and_notMask y m k hk hm]
    exact fun e => h (UInt32.toNat_inj.1 e)
  rw [UInt32.lt_iff_toNat_lt, toNat_or_mask x m k hm]
  exact (arith _ _ _ (Nat.two_pow_pos k) (UInt32.le_iff_toNat_le.1 hxy) h').1

private theorem and_mask_le (y m : UInt32) (k : Nat) (hk : k ≤ 32) (hm : m.toNat = 2 ^ k - 1) :
    (y &&& ~~~m) ≤ y := by
  rw [UInt32.le_iff_toNat_le, toNat_and_notMask y m k hk hm]
  omega

private theorem lt_and_mask (x y m : UInt32) (k : Nat) (hk : k ≤ 32) (hm : m.toNat = 2 ^ k - 1)
    (h : (x &&& ~~~m) ≠ (y &&& ~~~m)) (hxy : x ≤ y) : x < (y &&& ~~~m) := by
  have h' : x.toNat - x.toNat % 2 ^ k ≠ y.toNat - y.toNat % 2 ^ k := by
    rw [← toNat_and_notMask x m k hk hm, ← toNat_and_notMask y m k hk hm]
    exact fun e => h (UInt32.toNat_inj.1 e)
  rw [UInt32.lt_iff_toNat_lt, toNat_and_notMask y m k hk hm]
  exact (arith _ _ _ (Nat.two_pow_pos k) (UInt32.le_iff_toNat_le.1 hxy) h').2

private theorem toNat_add_one (x y : UInt32) (h : x < y) : (x + 1).toNat = x.toNat + 1 := by
  have := UInt32.lt_iff_toNat_lt.1 h
  rw [UInt32.toNat_add]
  have : y.toNat < 2 ^ 32 := y.toNat_lt_size
  simp; omega

private theorem toNat_sub_one (x : UInt32) (h : 0 < x.toNat) : (x - 1).toNat = x.toNat - 1 := by
  have : x.toNat < 2 ^ 32 := x.toNat_lt_size
  rw [UInt32.toNat_sub]
  simp; omega

private theorem weight_of_le (a b : UInt32) (h : a ≤ b) :
    (⟨a, b⟩ : ScalarRange).weight = 4 * (b.toNat - a.toNat + 1) - 1 := by
  unfold ScalarRange.weight
  simp [h]

private theorem weight_continuation (r p n : ScalarRange) (hv : r.isValid = true) (_hs : r.split = none)
    (_hl : (List.range' 1 (MAX_UTF8_BYTES - 1)).find? (fun i =>
      let max := maxScalarValue i
      r.start ≤ max && max < r.end) = none)
    (h : Utf8Sequences.splitContinuation r = some (p, n)) : p.weight + n.weight < r.weight := by
  unfold splitContinuation at h
  rw [List.findSome?_eq_some_iff] at h
  obtain ⟨l₁, i, l₂, hl, hf, -⟩ := h
  have hi : i ∈ List.range' 1 (MAX_UTF8_BYTES - 1) := by rw [hl]; simp
  have hi' : i = 1 ∨ i = 2 ∨ i = 3 := by
    simp only [List.mem_range'_1, MAX_UTF8_BYTES] at hi; omega
  generalize hmdef : ((1 : UInt32) <<< (6 * i).toUInt32) - 1 = m at hf
  have hk : 6 * i ≤ 32 := by omega
  have hm : m.toNat = 2 ^ (6 * i) - 1 := by
    rw [← hmdef]; rcases hi' with rfl | rfl | rfl <;> decide
  simp only [ScalarRange.isValid, decide_eq_true_eq] at hv
  have hv' := UInt32.le_iff_toNat_le.1 hv
  dsimp only at hf
  by_cases c1 : (r.start &&& ~~~m) = (r.end &&& ~~~m)
  · simp [c1] at hf
  · by_cases c2 : (r.start &&& m) = 0
    · by_cases c3 : (r.end &&& m) = m
      · simp [c1, c2, c3] at hf
      · simp [c1, c2, c3] at hf
        obtain ⟨rfl, rfl⟩ := hf
        have h1 := lt_and_mask r.start r.end m (6 * i) hk hm c1 hv
        have h2 := and_mask_le r.end m (6 * i) hk hm
        have h1' := UInt32.lt_iff_toNat_lt.1 h1
        have h2' := UInt32.le_iff_toNat_le.1 h2
        have e := toNat_sub_one (r.end &&& ~~~m) (by omega)
        have hr : r.weight = 4 * (r.end.toNat - r.start.toNat + 1) - 1 := weight_of_le _ _ hv
        have hp := weight_of_le (r.end &&& ~~~m) r.end h2
        have hn := weight_of_le r.start ((r.end &&& ~~~m) - 1)
          (UInt32.le_iff_toNat_le.2 (by rw [e]; omega))
        rw [hr, hp, hn, e]
        omega
    · simp [c1, c2] at hf
      obtain ⟨rfl, rfl⟩ := hf
      have h1 := or_mask_lt r.start r.end m (6 * i) hk hm c1 hv
      have h2 := le_or_mask r.start m (6 * i) hm
      have e := toNat_add_one (r.start ||| m) r.end h1
      have h1' := UInt32.lt_iff_toNat_lt.1 h1
      have h2' := UInt32.le_iff_toNat_le.1 h2
      have hr : r.weight = 4 * (r.end.toNat - r.start.toNat + 1) - 1 := weight_of_le _ _ hv
      have hp := weight_of_le ((r.start ||| m) + 1) r.end
        (UInt32.le_iff_toNat_le.2 (by rw [e]; omega))
      have hn := weight_of_le r.start (r.start ||| m) h2
      rw [hr, hp, hn, e]
      omega

/-- Popping the top range of a stack lowers its weight. -/
private theorem stackWeight_lt_pop (st : Array ScalarRange) (r : ScalarRange)
    (hb : st.back? = some r) : stackWeight st.pop < stackWeight st := by
  have := stackWeight_pop st r hb
  have := ScalarRange.one_le_weight r
  omega

/-- Replacing the top range `r` of a stack by two ranges of smaller total weight lowers its weight. -/
private theorem stackWeight_lt_two (st : Array ScalarRange) (r a b : ScalarRange)
    (hb : st.back? = some r) (hw : a.weight + b.weight < r.weight) :
    stackWeight ((st.pop.push a).push b) < stackWeight st := by
  have := stackWeight_pop st r hb
  rw [stackWeight_push, stackWeight_push]
  omega

/-- `Iterator::next`: the next sequence and the iterator after it, or `none` at the end. The
recursion of Rust's labelled loops, written out: every recursive call is on a stack that weighs less
(`stackWeight`). -/
def next (self : Utf8Sequences) : Option (Utf8Sequence × Utf8Sequences) :=
  match _hb : self.rangeStack.back? with
  | none => none
  | some r =>
    let rest : Utf8Sequences := { rangeStack := self.rangeStack.pop }
    match _hs : r.split with
    | some (r1, r2) =>
      -- `continue 'INNER` with a narrowed `r`: push both parts, the narrowed one last.
      next ((rest.push r2.start r2.end).push r1.start r1.end)
    | none =>
      if _hv : r.isValid = false then next rest
      else
        match hl : (List.range' 1 (MAX_UTF8_BYTES - 1)).find? (fun i =>
            let max := maxScalarValue i
            r.start ≤ max && max < r.end) with
        | some i =>
          let max := maxScalarValue i
          next ((rest.push (max + 1) r.end).push r.start max)
        | none =>
          match r.asAscii with
          | some asciiRange => some (.one asciiRange, rest)
          | none =>
            match _hc : splitContinuation r with
            | some (pushed, narrowed) =>
              next ((rest.push pushed.start pushed.end).push narrowed.start narrowed.end)
            | none =>
              let (start, «end») := r.encode
              some (Utf8Sequence.fromEncodedRange start «end», rest)
termination_by stackWeight self.rangeStack
decreasing_by
  · exact stackWeight_lt_two _ r r2 r1 _hb (by have := weight_split r r1 r2 _hs; omega)
  · exact stackWeight_lt_pop _ r _hb
  · exact stackWeight_lt_two _ r _ _ _hb (weight_lengthSplit r i (by simpa using _hv) _hs hl)
  · exact stackWeight_lt_two _ r pushed narrowed _hb
      (weight_continuation r pushed narrowed (by simpa using _hv) _hs hl _hc)

private theorem next_weight_lt (it : Utf8Sequences) (s : Utf8Sequence) (it' : Utf8Sequences)
    (h : it.next = some (s, it')) : stackWeight it'.rangeStack < stackWeight it.rangeStack := by
  induction hw : stackWeight it.rangeStack using Nat.strongRecOn generalizing it s it' with
  | _ n ih =>
    rw [next] at h
    split at h
    · simp at h
    · rename_i r hb
      split at h
      · rename_i r1 r2 hs
        refine Nat.lt_trans (ih _ ?_ _ _ _ h rfl) ?_
        all_goals
          rw [← hw]
          exact stackWeight_lt_two _ r r2 r1 hb (by have := weight_split r r1 r2 hs; omega)
      · rename_i hs
        dsimp only at h
        split at h
        · refine Nat.lt_trans (ih _ ?_ _ _ _ h rfl) ?_
          all_goals rw [← hw]; exact stackWeight_lt_pop _ r hb
        · rename_i hv
          split at h
          · rename_i i hl
            refine Nat.lt_trans (ih _ ?_ _ _ _ h rfl) ?_
            all_goals
              rw [← hw]
              exact stackWeight_lt_two _ r _ _ hb (weight_lengthSplit r i (by simpa using hv) hs hl)
          · rename_i hl
            split at h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              rw [← hw]; exact stackWeight_lt_pop _ r hb
            · split at h
              · rename_i pushed narrowed hc
                refine Nat.lt_trans (ih _ ?_ _ _ _ h rfl) ?_
                all_goals
                  rw [← hw]
                  exact stackWeight_lt_two _ r pushed narrowed hb
                    (weight_continuation r pushed narrowed (by simpa using hv) hs hl hc)
              · simp only [Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨-, rfl⟩ := h
                rw [← hw]; exact stackWeight_lt_pop _ r hb

/-- Every remaining sequence, in order (`collect::<Vec<_>>()`). -/
def toArray (self : Utf8Sequences) : Array Utf8Sequence :=
  go self #[]
where
  go (it : Utf8Sequences) (acc : Array Utf8Sequence) : Array Utf8Sequence :=
    match _h : it.next with
    | some (s, it') => go it' (acc.push s)
    | none => acc
  termination_by stackWeight it.rangeStack
  decreasing_by exact next_weight_lt it s it' _h

end Utf8Sequences

/-! ### `toArray` as one loop (P18.5a) -/

/-- The first loop of `next` written out: the largest scalar value of an encoded length that `r`
crosses, if there is one (`maxScalarValue` of 1, 2 or 3 bytes, tried in that order). -/
@[inline] def lengthBoundary (r : ScalarRange) : Option UInt32 :=
  if r.start ≤ 0x7F && 0x7F < r.end then some 0x7F
  else if r.start ≤ 0x7FF && 0x7FF < r.end then some 0x7FF
  else if r.start ≤ 0xFFFF && 0xFFFF < r.end then some 0xFFFF
  else none

/-- One round of `splitContinuation`, for the mask `m` of `i` continuation bytes
(`2 ^ (6 * i) - 1`). -/
@[inline] def contRound (r : ScalarRange) (m : UInt32) : Option (ScalarRange × ScalarRange) :=
  if (r.start &&& ~~~m) != (r.end &&& ~~~m) then
    if (r.start &&& m) != 0 then
      some (⟨(r.start ||| m) + 1, r.end⟩, { r with «end» := r.start ||| m })
    else if (r.end &&& m) != m then
      some (⟨r.end &&& ~~~m, r.end⟩, { r with «end» := (r.end &&& ~~~m) - 1 })
    else none
  else none

/-- `splitContinuation` written out: its three rounds, with their masks as constants. -/
@[inline] def contSplit (r : ScalarRange) : Option (ScalarRange × ScalarRange) :=
  match contRound r 0x3F with
  | some x => some x
  | none =>
    match contRound r 0xFFF with
    | some x => some x
    | none => contRound r 0x3FFFF

/-- The encodings of the two ends of `r`, paired byte by byte: `fromEncodedRange` of `r.encode`
without the two lists. The bytes are those of core's `String.utf8EncodeCharFast`. Ends that are
not two scalar values of one encoded length of 2 to 4 bytes (`next` never yields such a range)
take the expression of `next`, so the function is that expression on every input
(`encodeRange_eq`, `LeangrepProofs`). -/
def ScalarRange.encodeRange (r : ScalarRange) : Utf8Sequence :=
  let s := r.start
  let e := r.end
  if 0x7F < s && s ≤ 0x7FF && 0x7F < e && e ≤ 0x7FF then
    .two ⟨(s >>> 6).toUInt8 &&& 0x1f ||| 0xc0, (e >>> 6).toUInt8 &&& 0x1f ||| 0xc0⟩
      ⟨s.toUInt8 &&& 0x3f ||| 0x80, e.toUInt8 &&& 0x3f ||| 0x80⟩
  else if 0x7FF < s && s ≤ 0xFFFF && 0x7FF < e && e ≤ 0xFFFF
      && (s < 0xD800 || 0xDFFF < s) && (e < 0xD800 || 0xDFFF < e) then
    .three ⟨(s >>> 12).toUInt8 &&& 0x0f ||| 0xe0, (e >>> 12).toUInt8 &&& 0x0f ||| 0xe0⟩
      ⟨(s >>> 6).toUInt8 &&& 0x3f ||| 0x80, (e >>> 6).toUInt8 &&& 0x3f ||| 0x80⟩
      ⟨s.toUInt8 &&& 0x3f ||| 0x80, e.toUInt8 &&& 0x3f ||| 0x80⟩
  else if 0xFFFF < s && s ≤ 0x10FFFF && 0xFFFF < e && e ≤ 0x10FFFF then
    .four ⟨(s >>> 18).toUInt8 &&& 0x07 ||| 0xf0, (e >>> 18).toUInt8 &&& 0x07 ||| 0xf0⟩
      ⟨(s >>> 12).toUInt8 &&& 0x3f ||| 0x80, (e >>> 12).toUInt8 &&& 0x3f ||| 0x80⟩
      ⟨(s >>> 6).toUInt8 &&& 0x3f ||| 0x80, (e >>> 6).toUInt8 &&& 0x3f ||| 0x80⟩
      ⟨s.toUInt8 &&& 0x3f ||| 0x80, e.toUInt8 &&& 0x3f ||| 0x80⟩
  else
    let (start, «end») := r.encode
    Utf8Sequence.fromEncodedRange start «end»

/-- `r.split`, when its test holds (for the termination proof below). -/
private theorem split_of_cross (r : ScalarRange) (h : (r.start < 0xE000 && r.end > 0xD7FF) = true) :
    r.split = some (⟨r.start, 0xD7FF⟩, ⟨0xE000, r.end⟩) := by
  simp [ScalarRange.split, h]

private theorem split_of_not_cross (r : ScalarRange)
    (h : ¬ (r.start < 0xE000 && r.end > 0xD7FF) = true) : r.split = none := by
  simp [ScalarRange.split, h]

/-- `lengthBoundary` is the first loop of `next`. -/
private theorem find_lengthBoundary (r : ScalarRange) :
    ((List.range' 1 (MAX_UTF8_BYTES - 1)).find? (fun i =>
      let max := maxScalarValue i
      r.start ≤ max && max < r.end)).map maxScalarValue = lengthBoundary r := by
  have hl : List.range' 1 (MAX_UTF8_BYTES - 1) = [1, 2, 3] := by decide
  rw [hl]
  unfold lengthBoundary
  simp only [List.find?_cons, List.find?_nil, maxScalarValue]
  split <;> rename_i h1
  · simp [h1, maxScalarValue]
  · split <;> rename_i h2
    · simp [h1, h2, maxScalarValue]
    · split <;> rename_i h3
      · simp [h1, h2, h3, maxScalarValue]
      · simp [h1, h2, h3]

/-- `contSplit` is `splitContinuation`. -/
private theorem contSplit_eq (r : ScalarRange) : contSplit r = Utf8Sequences.splitContinuation r := by
  have hf : Utf8Sequences.splitContinuation r =
      (List.range' 1 (MAX_UTF8_BYTES - 1)).findSome? fun i =>
        contRound r (((1 : UInt32) <<< (6 * i).toUInt32) - 1) := rfl
  have hl : List.range' 1 (MAX_UTF8_BYTES - 1) = [1, 2, 3] := by decide
  have m1 : ((1 : UInt32) <<< (6 * 1).toUInt32) - 1 = 0x3F := by decide
  have m2 : ((1 : UInt32) <<< (6 * 2).toUInt32) - 1 = 0xFFF := by decide
  have m3 : ((1 : UInt32) <<< (6 * 3).toUInt32) - 1 = 0x3FFFF := by decide
  rw [hf, hl]
  simp only [List.findSome?_cons, List.findSome?_nil, m1, m2, m3]
  unfold contSplit
  cases contRound r 0x3F <;> cases contRound r 0xFFF <;> cases contRound r 0x3FFFF <;> rfl

namespace Utf8Sequences

private theorem back_of_pos (st : Array ScalarRange) (h : 0 < st.size) :
    st.back? = some st[st.size - 1] := by
  simp [Array.back?]

/-- `toArray` as one loop over the range stack: the steps of `next`, in the same order, each
followed by the next one directly. Every recursive call is on a stack that weighs less
(`stackWeight`), by the lemmas `next` uses. -/
def toArrayFast (self : Utf8Sequences) : Array Utf8Sequence :=
  go self.rangeStack #[]
where
  go (st : Array ScalarRange) (acc : Array Utf8Sequence) : Array Utf8Sequence :=
    if h : 0 < st.size then
      let r := st[st.size - 1]
      if hs : (r.start < 0xE000 && r.end > 0xD7FF) = true then
        go ((st.pop.push ⟨0xE000, r.end⟩).push ⟨r.start, 0xD7FF⟩) acc
      else if hv : r.isValid = false then go st.pop acc
      else
        match hl : lengthBoundary r with
        | some max => go ((st.pop.push ⟨max + 1, r.end⟩).push ⟨r.start, max⟩) acc
        | none =>
          if r.end ≤ 0x7F then go st.pop (acc.push (.one ⟨r.start.toUInt8, r.end.toUInt8⟩))
          else
            match hc : contSplit r with
            | some (pushed, narrowed) => go ((st.pop.push pushed).push narrowed) acc
            | none => go st.pop (acc.push r.encodeRange)
    else acc
  termination_by stackWeight st
  decreasing_by
    all_goals have hb := back_of_pos st h
    · exact stackWeight_lt_two st st[st.size - 1] _ _ hb (by
        have := weight_split st[st.size - 1] _ _ (split_of_cross _ hs); omega)
    · exact stackWeight_lt_pop _ _ hb
    · have hf := find_lengthBoundary st[st.size - 1]
      rw [hl] at hf
      match hfi : (List.range' 1 (MAX_UTF8_BYTES - 1)).find? (fun i =>
          let max := maxScalarValue i
          st[st.size - 1].start ≤ max && max < st[st.size - 1].end) with
      | none => rw [hfi] at hf; simp at hf
      | some i =>
        rw [hfi] at hf
        simp only [Option.map_some, Option.some.injEq] at hf
        subst hf
        exact stackWeight_lt_two _ _ _ _ hb
          (weight_lengthSplit _ i (by simpa using hv) (split_of_not_cross _ hs) hfi)
    · exact stackWeight_lt_pop _ _ hb
    · have hf := find_lengthBoundary st[st.size - 1]
      rw [hl] at hf
      exact stackWeight_lt_two _ _ pushed narrowed hb
        (weight_continuation _ pushed narrowed (by simpa using hv) (split_of_not_cross _ hs)
          (by simpa using hf) (by rw [← contSplit_eq]; exact hc))
    · exact stackWeight_lt_pop _ _ hb

end Utf8Sequences

end Leangrep.RegexSyntax.Utf8
