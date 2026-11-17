/-!
Port of `bstr-1.13.0/src/utf8.rs`: UTF-8 decoding with bstr's rules for invalid input (the
"maximal subpart" strategy), validation, and lossy character iteration. The decoder is
Hoehrmann's DFA with bstr's tables, copied literally.

Deliberate differences from Rust:
- `decode` and `decodeLast` take the whole `ByteArray` plus `start` and `stop` (defaulting to
  the whole array) instead of a sub-slice, as in `Leangrep.Memchr`; the sizes they return are
  byte counts, as in Rust. Out-of-range bounds are clamped.
- `validate` is Rust's `slow` routine run over the whole input. Rust's `fast` path (an ASCII
  skip, then `slow` over a window around the error) returns the same result.
- The `Chars` and `CharIndices` iterators are `chars` and `charIndices`, which return arrays.
  `Utf8Chunks` is not ported: ripgrep does not use it.
-/
namespace Leangrep.Bstr.Utf8

private def accept : Nat := 12
private def reject : Nat := 0

/-- The byte classes of the DFA (Rust `CLASSES`). -/
private def classes : Array UInt8 := #[
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,  9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,
   7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,  7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,
   8,8,2,2,2,2,2,2,2,2,2,2,2,2,2,2,  2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,
  10,3,3,3,3,3,3,3,3,3,3,3,3,4,3,3, 11,6,6,6,5,8,8,8,8,8,8,8,8,8,8,8
]

/-- The transitions, with state IDs premultiplied by 12 (Rust `STATES_FORWARD`). -/
private def statesForward : Array UInt8 := #[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  12, 0, 24, 36, 60, 96, 84, 0, 0, 0, 48, 72,
  0, 12, 0, 0, 0, 0, 0, 12, 0, 12, 0, 0,
  0, 24, 0, 0, 0, 0, 0, 24, 0, 24, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 24, 0, 0, 0, 0,
  0, 24, 0, 0, 0, 0, 0, 0, 0, 24, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 36, 0, 36, 0, 0,
  0, 36, 0, 0, 0, 0, 0, 36, 0, 36, 0, 0,
  0, 36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0
]

/-- Why validation failed (Rust `Utf8Error`). `validUpTo` is the length of the longest valid
prefix. `errorLen` is the number of invalid bytes after it (1 to 3), or `none` when the input
ended inside a sequence that could still have been completed. -/
structure Utf8Error where
  validUpTo : Nat
  errorLen : Option Nat
  deriving BEq, Repr, Inhabited

/-- Advance the DFA by one byte (the `step` function inside Rust's `validate`). -/
@[inline] private def step (state : Nat) (b : UInt8) : Nat :=
  statesForward[state + classes[b.toNat]!.toNat]!.toNat

/-- Is the input entirely valid UTF-8? -/
def validate (bs : ByteArray) : Except Utf8Error Unit := Id.run do
  let mut state := accept
  let mut validUpTo := 0
  for i in [0:bs.size] do
    state := step state bs[i]!
    if state == accept then
      validUpTo := i + 1
    else if state == reject then
      -- The error length is always at least 1.
      return .error { validUpTo, errorLen := some (max 1 (i - validUpTo)) }
  if state != accept then .error { validUpTo, errorLen := none } else .ok ()

/-- One DFA step that also accumulates the code point (Rust `decode_step`). In the accept
state, `cp` is a valid scalar value. -/
def decodeStep (state : Nat) (cp : UInt32) (b : UInt8) : Nat × UInt32 :=
  let cls := classes[b.toNat]!
  let b : UInt32 := b.toUInt32
  let cp : UInt32 :=
    if state == accept then ((0xFF : UInt32) >>> cls.toUInt32) &&& b
    else (b &&& (0x3F : UInt32)) ||| (cp <<< (6 : UInt32))
  (statesForward[state + cls.toNat]!.toNat, cp)

/-- Decode one scalar value from the start of `bs[start:stop]`. On success, the value and
its encoded length (1 to 4). On failure, `none` and the length of the maximal prefix of a
valid sequence, at least 1. `(none, 0)` only for an empty range. -/
def decode (bs : ByteArray) (start : Nat := 0) (stop : Nat := bs.size) : Option Char × Nat :=
  let stop := min stop bs.size
  if stop ≤ start then (none, 0) else
  let b := bs[start]!
  if b ≤ 0x7F then (some (Char.ofUInt8 b), 1) else
  -- `i` counts the bytes consumed, as in Rust.
  let rec go : Nat → Nat → UInt32 → Nat → Option Char × Nat
    | 0, _, _, i => (none, i)
    | k + 1, state, cp, i =>
      let (state, cp) := decodeStep state cp bs[start + i]!
      let i := i + 1
      if state == accept then (some (Char.ofNat cp.toNat), i)
      -- At this point, we always want to advance at least one byte.
      else if state == reject then (none, max 1 (i - 1))
      else go k state cp i
  go (stop - start) accept 0 0

/-- `decode`, with U+FFFD for invalid input. -/
def decodeLossy (bs : ByteArray) (start : Nat := 0) (stop : Nat := bs.size) : Char × Nat :=
  match decode bs start stop with
  | (some ch, size) => (ch, size)
  | (none, size) => ('�', size)

/-- Is `b` a leading byte, or a byte that never occurs in valid UTF-8? -/
@[inline] private def isLeadingOrInvalidUtf8Byte (b : UInt8) : Bool :=
  (b &&& 0b1100_0000) != 0b1000_0000

/-- Decode one scalar value from the end of `bs[start:stop]`. Results as for `decode`. -/
def decodeLast (bs : ByteArray) (start : Nat := 0) (stop : Nat := bs.size) :
    Option Char × Nat :=
  let stop := min stop bs.size
  if stop ≤ start then (none, 0) else
  let limit := start + (stop - start - 4)
  -- Back up to the last leading byte, at most 3 bytes.
  let rec back : Nat → Nat → Nat
    | 0, s => s
    | k + 1, s => if s > limit && !isLeadingOrInvalidUtf8Byte bs[s]! then back k (s - 1) else s
  let s := back 4 (stop - 1)
  let (ch, size) := decode bs s stop
  -- If we didn't consume all of the bytes, then there is at least one stray byte that never
  -- occurs in a valid prefix, so we advance by one byte.
  if s + size != stop then (none, 1) else (ch, size)

/-- `decodeLast`, with U+FFFD for invalid input. -/
def decodeLastLossy (bs : ByteArray) (start : Nat := 0) (stop : Nat := bs.size) : Char × Nat :=
  match decodeLast bs start stop with
  | (some ch, size) => (ch, size)
  | (none, size) => ('�', size)

/-- Every scalar value with its byte range `(start, end, char)`, decoding lossily (Rust
`CharIndices`). -/
def charIndices (bs : ByteArray) : Array (Nat × Nat × Char) := Id.run do
  let mut out := #[]
  let mut i := 0
  -- Each step consumes at least one byte, so `bs.size` steps suffice.
  for _ in [0:bs.size] do
    if bs.size ≤ i then break
    let (ch, size) := decodeLossy bs i
    out := out.push (i, i + size, ch)
    i := i + size
  return out

/-- Every scalar value, decoding lossily (Rust `Chars`). -/
def chars (bs : ByteArray) : Array Char :=
  (charIndices bs).map (·.2.2)

end Leangrep.Bstr.Utf8
