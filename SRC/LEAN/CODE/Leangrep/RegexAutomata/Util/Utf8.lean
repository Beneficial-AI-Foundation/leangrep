import CODE.Leangrep.Bstr.Utf8

/-!
Port of `regex-automata-0.4.15/src/util/utf8.rs`: `decode`, `decode_last` and `is_boundary`.

Deliberate differences from Rust:
- `is_word_byte` is regex-syntax's `isWordByte` (the same set), so it is not repeated here.
- `decode` and `decodeLast` work on `bytes[start:stop]` (Rust: a sub-slice), with the range
  clamped to the array as in `Bstr.Utf8`. `Option<Result<char, u8>>` is
  `Option (Except UInt8 Char)`.
- Rust's `core::str::from_utf8` check of the first `len` bytes is bstr's `decode` over exactly
  those bytes: it succeeds iff they are one valid encoding.
- These are not bstr's `decode`/`decodeLast` and must not be replaced by them: `decodeLast`
  backs up over at most three continuation bytes and then decodes forwards *without checking
  that the scalar value ends at `stop`*, so `"☃\x80"` decodes last as `Ok('☃')`. Look-around
  depends on that exact answer.
- Not ported: `next`, which is commented out in Rust.
-/
namespace Leangrep.RegexAutomata.Util.Utf8

/-- The encoded length announced by a leading byte; `none` for a continuation byte or a byte
that never occurs in UTF-8. -/
private def len (byte : UInt8) : Option Nat :=
  if byte ≤ 0b0111_1111 then some 1
  else if byte ≤ 0b1011_1111 then none
  else if byte ≤ 0b1101_1111 then some 2
  else if byte ≤ 0b1110_1111 then some 3
  else if byte ≤ 0b1111_0111 then some 4
  else none

/-- Decode the scalar value at the start of `bytes[start:stop]`. If no valid encoding starts
there, the first byte as an error. `none` iff the range is empty. Never panics. -/
def decode (bytes : ByteArray) (start : Nat := 0) (stop : Nat := bytes.size) :
    Option (Except UInt8 Char) :=
  let stop := min stop bytes.size
  if stop ≤ start then none else
  let b := bytes[start]!
  match len b with
  | none => some (.error b)
  | some n =>
    if n > stop - start then some (.error b)
    else if n == 1 then some (.ok (Char.ofUInt8 b))
    else match Bstr.Utf8.decode bytes start (start + n) with
      | (some ch, _) => some (.ok ch)
      | (none, _) => some (.error b)

/-- Is `b` a leading byte, or a byte that never occurs in valid UTF-8? -/
private def isLeadingOrInvalidByte (b : UInt8) : Bool :=
  (b &&& 0b1100_0000) != 0b1000_0000

/-- Decode the scalar value at the end of `bytes[start:stop]`: back up over at most three
continuation bytes, then `decode` from there (see the module header). On failure, the last
byte as an error. `none` iff the range is empty. -/
def decodeLast (bytes : ByteArray) (start : Nat := 0) (stop : Nat := bytes.size) :
    Option (Except UInt8 Char) :=
  let stop := min stop bytes.size
  if stop ≤ start then none else
  let limit := (stop - start) - 4  -- saturating, as Rust's `saturating_sub`
  -- At most three steps back, since `limit` is `stop - start - 4` or 0.
  let rec back : Nat → Nat → Nat
    | 0, s => s
    | k + 1, s =>
      if s > limit && !isLeadingOrInvalidByte bytes[start + s]! then back k (s - 1) else s
  let s := back 3 (stop - start - 1)
  match decode bytes (start + s) stop with
  | none => none
  | some (.ok ch) => some (.ok ch)
  | some (.error _) => some (.error bytes[stop - 1]!)

/-- Does offset `i` start a UTF-8 encoded scalar value, or is it the end of `bytes`? -/
def isBoundary (bytes : ByteArray) (i : Nat) : Bool :=
  if h : i < bytes.size then
    let b := bytes[i]
    -- ASCII, or a byte with the two high bits set (a leading byte).
    b ≤ 0b0111_1111 || b ≥ 0b1100_0000
  else i == bytes.size

end Leangrep.RegexAutomata.Util.Utf8
