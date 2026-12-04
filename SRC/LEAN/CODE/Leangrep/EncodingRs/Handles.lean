/-!
Port of `encoding_rs-0.8.35/src/handles.rs`, the pieces that decoding UTF-16 to UTF-8 uses
(P11.14a): `ByteSource`, `Utf8Destination` with its space checks, the writes and
`copy_utf16_from`, `convert_unaligned_utf16_to_utf8`, `copy_unaligned_basic_latin_to_ascii`
(the portable `_alu` one) and `UnalignedU16Slice`. It also holds `DecoderResult` and
`CoderResult` of `lib.rs`: `Utf16.lean` and `EncodingRs.lean` both need them, and they import
this module.

Deliberate differences from Rust:
- Rust's handles couple a bounds check to a read or write with lifetimes, so that a write is
  only possible after `check_space_*`. In Lean they would be plain wrappers, so the space checks
  are `Bool` functions (`Utf8Destination.checkSpaceBmp`, `checkSpaceAstral`), the reads and
  writes are functions, and the call sites keep Rust's order: check, then read or write.
- Rust writes into the caller's `dst`. A `Utf8Destination` holds `room` (what `dst.len()` is)
  and the bytes written so far (`pos` is their count); the caller gets the bytes back.
- `ByteSource` is a `ByteArray` with a start and a stop offset, so that a caller does not copy
  a slice; `pos` and `consumed` count from the start offset, as Rust's `&[u8]` does.
- `UnalignedU16Slice.at` reads in native byte order, which the Rust build's is little-endian
  (x86-64 and aarch64 Linux); `swapIfOppositeEndian` then does what Rust's does. Not
  portable to a big-endian host.
- The SIMD copy of `copy_unaligned_basic_latin_to_ascii` is not ported (rg's build does not
  enable `simd-accel`, which needs nightly Rust); the golden data (`utf16.jsonl`) comes from
  the build that does not use it.
- Not ported: `Space`'s `Full(usize)` payload (the callers use the written count they already
  have), every handle for another destination (UTF-16, `Utf16Destination`, the Big5, ASCII-copy
  and UTF-8 writes only the other decoders use), `copy_bmp_to` and `simd_at` (the UTF-16
  destination and the SIMD build), `Utf16Source`, `Space` itself, `NonAscii` and `Unicode`.
-/
namespace Leangrep.EncodingRs

/-- `DecoderResult` (`lib.rs`): the outcome of a decode without replacement. `malformed len
after`: `len` is the length of the malformed sequence and `after` the number of bytes consumed
after it (Rust's two `u8`). -/
inductive DecoderResult where
  | inputEmpty
  | outputFull
  | malformed (len after : UInt8)
  deriving BEq, Repr, Inhabited

/-- `CoderResult` (`lib.rs`): the outcome of a decode with replacement. -/
inductive CoderResult where
  | inputEmpty
  | outputFull
  deriving BEq, Repr, Inhabited

/-- What one `decode_to_utf8*` call returns, with the bytes it wrote (Rust writes into the
caller's `dst`) and the decoder's new state (Rust mutates `self`). `written` is `bytes.size`.
`hadErrors` is only set by `decode_to_utf8`, the call with replacement. -/
structure Decoded (D R : Type) where
  decoder : D
  result : R
  read : Nat
  bytes : ByteArray
  hadErrors : Bool := false
  deriving Inhabited

def Decoded.written {D R : Type} (d : Decoded D R) : Nat := d.bytes.size

/-- The trait `Endian`: which byte order a UTF-16 source is in. -/
inductive Endian where
  | littleEndian
  | bigEndian
  deriving BEq, Repr

/-- `Endian::OPPOSITE_ENDIAN` on a little-endian host: whether the order differs from the
host's, so that a unit read in native order must be swapped. -/
def Endian.oppositeEndian : Endian → Bool
  | .littleEndian => false
  | .bigEndian => true

/-- `swap_if_opposite_endian`. -/
def swapIfOppositeEndian (e : Endian) (unit : UInt16) : UInt16 :=
  if e.oppositeEndian then (unit >>> 8) ||| (unit <<< 8) else unit

/-- `CopyAsciiResult`: either the copy stopped for good, or it hit something to handle. -/
inductive CopyAsciiResult (T U : Type) where
  | stop (t : T)
  | goOn (u : U)

/-- `UnalignedU16Slice`: `len` UTF-16 code units at byte offset `off` of `bytes`, unaligned. -/
structure UnalignedU16Slice where
  bytes : ByteArray
  off : Nat
  len : Nat
  deriving Inhabited

/-- `UnalignedU16Slice::trim_last`. -/
def UnalignedU16Slice.trimLast (s : UnalignedU16Slice) : UnalignedU16Slice :=
  if s.len > 0 then { s with len := s.len - 1 }
  else panic! "trim_last of an empty slice" -- unreachable: copy_utf16_from checks len != 0 first

/-- `UnalignedU16Slice::at`: unit `i` in native (little-endian) order. -/
def UnalignedU16Slice.at (s : UnalignedU16Slice) (i : Nat) : UInt16 :=
  if i < s.len then
    s.bytes[s.off + 2 * i]!.toUInt16 ||| (s.bytes[s.off + 2 * i + 1]!.toUInt16 <<< 8)
  else panic! "UnalignedU16Slice.at out of range" -- unreachable: Rust asserts i < len too

/-- `UnalignedU16Slice::tail`: the units from `from` on. -/
def UnalignedU16Slice.tail (s : UnalignedU16Slice) (pos : Nat) : UnalignedU16Slice :=
  if pos ≤ s.len then { s with off := s.off + 2 * pos, len := s.len - pos }
  else panic! "UnalignedU16Slice.tail out of range" -- unreachable: Rust asserts from <= len too

/-- `copy_unaligned_basic_latin_to_ascii_alu`: copy units below 0x80 as bytes while there is
room, appending them to `out`. `stop (n + offset)`: `min src.len dstLen` units were all ASCII
(or the source or the room ran out); `goOn (unit, n + offset)`: unit number `n` is not ASCII
(it is not copied). -/
def copyUnalignedBasicLatinToAsciiAlu (e : Endian) (src : UnalignedU16Slice) (dstLen : Nat)
    (offset : Nat) (out : ByteArray) :
    CopyAsciiResult Nat (UInt16 × Nat) × ByteArray := Id.run do
  let len := min src.len dstLen
  let mut out := out
  for i in [0:len] do
    let unit := swapIfOppositeEndian e (src.at i)
    if unit > 0x7F then return (.goOn (unit, i + offset), out)
    out := out.push unit.toUInt8
  return (.stop (len + offset), out)

/-- `copy_unaligned_basic_latin_to_ascii` without `simd-accel`. -/
def copyUnalignedBasicLatinToAscii (e : Endian) (src : UnalignedU16Slice) (dstLen : Nat)
    (out : ByteArray) : CopyAsciiResult Nat (UInt16 × Nat) × ByteArray :=
  copyUnalignedBasicLatinToAsciiAlu e src dstLen 0 out

/-- `convert_unaligned_utf16_to_utf8`: convert `src` into at most `dstLen` bytes. Returns the
number of units read, the bytes written, and whether it stopped at an unpaired surrogate
(a high one that is not followed by a low one, or a low one; the unit is read, so `read`
includes it). It does nothing with less than 4 bytes of room, copies ASCII while there is room,
and needs 4 bytes of room (`dst_pos < dstLen - 3`) before it commits to a non-ASCII unit. -/
def convertUnalignedUtf16ToUtf8 (e : Endian) (src : UnalignedU16Slice) (dstLen : Nat) :
    Nat × ByteArray × Bool := Id.run do
  if dstLen < 4 then return (0, .empty, false)
  let mut srcPos := 0
  let mut out := ByteArray.empty
  let srcLen := src.len
  let dstLenMinusThree := dstLen - 3
  let mut nonAscii : UInt16 := 0
  let mut inner := false -- Rust's `'inner` loop; false is the top of `'outer`
  repeat
    if !inner then
      let (r, out') := copyUnalignedBasicLatinToAscii e (src.tail srcPos) (dstLen - out.size) out
      out := out'
      match r with
      | .goOn (unit, readWritten) =>
        srcPos := srcPos + readWritten
        nonAscii := unit
      | .stop readWritten => return (srcPos + readWritten, out, false)
      if out.size ≥ dstLenMinusThree then break
      -- We have enough destination space to commit to having read `nonAscii`.
      srcPos := srcPos + 1
    let nonAsciiMinusSurrogateStart := nonAscii - 0xD800
    if nonAsciiMinusSurrogateStart > (0xDFFF - 0xD800) then
      if nonAscii < 0x800 then
        out := out.push ((nonAscii >>> 6) ||| 0xC0).toUInt8
        out := out.push ((nonAscii &&& 0x3F) ||| 0x80).toUInt8
      else
        out := out.push ((nonAscii >>> 12) ||| 0xE0).toUInt8
        out := out.push (((nonAscii &&& 0xFC0) >>> 6) ||| 0x80).toUInt8
        out := out.push ((nonAscii &&& 0x3F) ||| 0x80).toUInt8
    else if nonAsciiMinusSurrogateStart ≤ (0xDBFF - 0xD800) then
      -- high surrogate
      if srcPos < srcLen then
        let second := swapIfOppositeEndian e (src.at srcPos)
        let secondMinusLowSurrogateStart := second - 0xDC00
        if secondMinusLowSurrogateStart ≤ (0xDFFF - 0xDC00) then
          -- The next code unit is a low surrogate. Advance position.
          srcPos := srcPos + 1
          let point : UInt32 := (nonAscii.toUInt32 <<< 10) + second.toUInt32
            - (((0xD800 : UInt32) <<< 10) - 0x10000 + 0xDC00)
          out := out.push ((point >>> 18) ||| 0xF0).toUInt8
          out := out.push (((point &&& 0x3F000) >>> 12) ||| 0x80).toUInt8
          out := out.push (((point &&& 0xFC0) >>> 6) ||| 0x80).toUInt8
          out := out.push ((point &&& 0x3F) ||| 0x80).toUInt8
        else
          -- The next code unit is not a low surrogate. Don't advance position and treat the
          -- high surrogate as unpaired.
          return (srcPos, out, true)
      else
        -- Unpaired surrogate at the end of buffer
        return (srcPos, out, true)
    else
      -- Unpaired low surrogate
      return (srcPos, out, true)
    if out.size ≥ dstLenMinusThree || srcPos == srcLen then break
    let unit := swapIfOppositeEndian e (src.at srcPos)
    srcPos := srcPos + 1
    if unit > 0x7F then
      nonAscii := unit
      inner := true
    else
      out := out.push unit.toUInt8
      inner := false
  return (srcPos, out, false)

/-- `ByteSource`: the bytes `bytes[start:stop]`, read from `pos` (counted from `start`). -/
structure ByteSource where
  bytes : ByteArray
  start : Nat
  stop : Nat
  pos : Nat := 0

/-- `ByteSource::check_available`: whether a byte can be read (`Space::Available`); when not,
`consumed` is what `Space::Full` carries. -/
def ByteSource.available (s : ByteSource) : Bool := s.start + s.pos < s.stop

/-- `ByteSource::consumed`. -/
def ByteSource.consumed (s : ByteSource) : Nat := s.pos

/-- `ByteSource::read`: the next byte and the source after it. Only after `available`. -/
def ByteSource.read (s : ByteSource) : UInt8 × ByteSource :=
  (s.bytes[s.start + s.pos]!, { s with pos := s.pos + 1 })

/-- `Utf8Destination`: a destination of `room` bytes (Rust's `dst.len()`) and what was written
into it so far. -/
structure Utf8Destination where
  room : Nat
  bytes : ByteArray := .empty

/-- `Utf8Destination::written`. -/
def Utf8Destination.written (d : Utf8Destination) : Nat := d.bytes.size

/-- `Utf8Destination::check_space_bmp`: room for 3 bytes. -/
def Utf8Destination.checkSpaceBmp (d : Utf8Destination) : Bool := d.written + 2 < d.room

/-- `Utf8Destination::check_space_astral`: room for 4 bytes. -/
def Utf8Destination.checkSpaceAstral (d : Utf8Destination) : Bool := d.written + 3 < d.room

private def Utf8Destination.writeCodeUnit (d : Utf8Destination) (u : UInt8) : Utf8Destination :=
  { d with bytes := d.bytes.push u }

def Utf8Destination.writeAscii (d : Utf8Destination) (ascii : UInt8) : Utf8Destination :=
  d.writeCodeUnit ascii

def Utf8Destination.writeMidBmp (d : Utf8Destination) (midBmp : UInt16) : Utf8Destination :=
  (d.writeCodeUnit ((midBmp >>> 6) ||| 0xC0).toUInt8).writeCodeUnit ((midBmp &&& 0x3F) ||| 0x80).toUInt8

def Utf8Destination.writeUpperBmp (d : Utf8Destination) (upperBmp : UInt16) : Utf8Destination :=
  ((d.writeCodeUnit ((upperBmp >>> 12) ||| 0xE0).toUInt8).writeCodeUnit
    (((upperBmp &&& 0xFC0) >>> 6) ||| 0x80).toUInt8).writeCodeUnit ((upperBmp &&& 0x3F) ||| 0x80).toUInt8

/-- `Utf8Destination::write_bmp`. -/
def Utf8Destination.writeBmp (d : Utf8Destination) (bmp : UInt16) : Utf8Destination :=
  if bmp < 0x80 then d.writeAscii bmp.toUInt8
  else if bmp < 0x800 then d.writeMidBmp bmp
  else d.writeUpperBmp bmp

def Utf8Destination.writeAstral (d : Utf8Destination) (astral : UInt32) : Utf8Destination :=
  (((d.writeCodeUnit ((astral >>> 18) ||| 0xF0).toUInt8).writeCodeUnit
    (((astral &&& 0x3F000) >>> 12) ||| 0x80).toUInt8).writeCodeUnit
    (((astral &&& 0xFC0) >>> 6) ||| 0x80).toUInt8).writeCodeUnit ((astral &&& 0x3F) ||| 0x80).toUInt8

/-- `Utf8Destination::write_surrogate_pair`. -/
def Utf8Destination.writeSurrogatePair (d : Utf8Destination) (high low : UInt16) : Utf8Destination :=
  d.writeAstral ((high.toUInt32 <<< 10) + low.toUInt32
    - (((0xD800 : UInt32) <<< 10) - 0x10000 + 0xDC00))

/-- `Utf8Destination::copy_utf16_from`: convert as much of the source as
`convert_unaligned_utf16_to_utf8` does. A high surrogate that is the last unit is held back,
because it may pair with a low one later; so is an odd last byte. Returns the moved source
and destination, and whether it stopped at an unpaired surrogate (Rust's `Some`, whose
payload is the new positions). -/
def Utf8Destination.copyUtf16From (e : Endian) (d : Utf8Destination) (source : ByteSource) :
    ByteSource × Utf8Destination × Bool :=
  let remaining := source.stop - (source.start + source.pos)
  let n := remaining / 2
  if n == 0 then (source, d, false)
  else
    let s : UnalignedU16Slice := { bytes := source.bytes, off := source.start + source.pos, len := n }
    let lastUnit := swapIfOppositeEndian e (s.at (n - 1))
    -- Last code unit is a high surrogate: it might legitimately form a pair later.
    let s := if 0xD800 ≤ lastUnit && lastUnit < 0xDC00 then s.trimLast else s
    let (read, bytes, hadError) := convertUnalignedUtf16ToUtf8 e s (d.room - d.written)
    ({ source with pos := source.pos + read * 2 }, { d with bytes := d.bytes ++ bytes }, hadError)

end Leangrep.EncodingRs
