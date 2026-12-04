import CODE.Leangrep.EncodingRs.Handles

/-!
Port of `encoding_rs-0.8.35/src/utf_16.rs`: `Utf16Decoder`, decoding UTF-16LE or UTF-16BE to
UTF-8 (P11.14a).

Rust builds the decoder's functions with `decoder_functions!` (`macros.rs:10`, `:73`) from
four blocks: a preamble (the pending BMP unit), a fast path, the end of input, and the body
that reads one byte. Here `Utf16Decoder.decodeToUtf8Raw` is that macro expanded once, for the
UTF-8 destination, with the four blocks in place and the same order of checks: the preamble
once per call; then per round the fast path (only with no pending byte or high surrogate),
then "is a byte available" (the end-of-input block when not, if `last`), then "is there room
for an astral character" (4 bytes), then the read. The returns that are literally
`(OutputFull, 0, 0)` in Rust (a pending BMP unit that does not fit, a flush at the end that
does not fit) stay so: they report nothing read and nothing written even when bytes were
written earlier in the call, exactly as Rust does.

Deliberate differences from Rust:
- The call takes the source as `src[start:stop]` and the room `dst` has, and returns the bytes it
  wrote (`Decoded`); see `Handles.lean`.
- `new` returns the `Utf16Decoder`; Rust wraps it in `VariantDecoder::Utf16` (`EncodingRs.lean`).
- Not ported: `max_utf16_buffer_length` and `decode_to_utf16_raw` (a UTF-16 destination).
  `max_utf8_buffer_length_without_replacement` has Rust's formula, which is the same as
  `max_utf8_buffer_length`'s. Rust's `Option` (`None` on `usize` overflow) is a plain `Nat`,
  which does not overflow.
-/
namespace Leangrep.EncodingRs

/-- `Utf16Decoder`. `leadSurrogate`: if not zero and `pendingBmp` is false, a pending high
surrogate; `leadByte`: the first byte of a code unit whose second byte has not arrived; `be`:
big-endian; `pendingBmp`: `leadSurrogate` holds a BMP unit that follows a malformed high
surrogate and is still to be written. -/
structure Utf16Decoder where
  leadSurrogate : UInt16 := 0
  leadByte : Option UInt8 := none
  be : Bool
  pendingBmp : Bool := false
  deriving Inhabited

/-- `Utf16Decoder::new`, without the `VariantDecoder` wrapper. -/
def Utf16Decoder.new (bigEndian : Bool) : Utf16Decoder := { be := bigEndian }

/-- `additional_from_state`: the bytes the state adds to a worst-case length. -/
def Utf16Decoder.additionalFromState (d : Utf16Decoder) : Nat :=
  1 + (if d.leadByte.isSome then 1 else 0) + (if d.leadSurrogate == 0 then 0 else 2)

/-- `max_utf8_buffer_length_without_replacement`. -/
def Utf16Decoder.maxUtf8BufferLengthWithoutReplacement (d : Utf16Decoder) (byteLength : Nat) :
    Nat :=
  1 + 3 * ((byteLength + d.additionalFromState) / 2)

/-- `max_utf8_buffer_length`: enough room for `byteLength` more bytes with each malformed
sequence replaced (3 bytes for at least 2 input bytes). -/
def Utf16Decoder.maxUtf8BufferLength (d : Utf16Decoder) (byteLength : Nat) : Nat :=
  1 + 3 * ((byteLength + d.additionalFromState) / 2)

/-- `decode_to_utf8_raw` (the `decoder_functions!` expansion with this decoder's blocks):
decode `src[start:stop]` into a destination of `room` bytes. `read` counts from `start`. -/
def Utf16Decoder.decodeToUtf8Raw (decoder : Utf16Decoder) (src : ByteArray) (start stop room : Nat)
    (last : Bool) : Decoded Utf16Decoder DecoderResult := Id.run do
  let e := if decoder.be then Endian.bigEndian else Endian.littleEndian
  let mut d := decoder
  let mut source : ByteSource := { bytes := src, start, stop }
  let mut dest : Utf8Destination := { room }
  -- the preamble
  if d.pendingBmp then
    if dest.checkSpaceBmp then
      dest := dest.writeBmp d.leadSurrogate
      d := { d with pendingBmp := false, leadSurrogate := 0 }
    else
      return { decoder := d, result := .outputFull, read := 0, bytes := .empty }
  repeat
    -- the fast path: the rest runs only at the start and end, for partial sequences
    if d.leadByte.isNone && d.leadSurrogate == 0 then
      let (source', dest', malformed) := dest.copyUtf16From e source
      source := source'
      dest := dest'
      if malformed then
        return { decoder := d, result := .malformed 2 0, read := source.consumed, bytes := dest.bytes }
    if !source.available then
      if last then
        -- the end of input
        if d.leadSurrogate != 0 || d.leadByte.isSome then
          -- check space without intent to write, so that there is room for U+FFFD
          if !dest.checkSpaceBmp then
            return { decoder := d, result := .outputFull, read := 0, bytes := .empty }
          if d.leadSurrogate != 0 then
            d := { d with leadSurrogate := 0 }
            match d.leadByte with
            | none =>
              return { decoder := d, result := .malformed 2 0, read := source.consumed,
                       bytes := dest.bytes }
            | some _ =>
              d := { d with leadByte := none }
              return { decoder := d, result := .malformed 3 0, read := source.consumed,
                       bytes := dest.bytes }
          d := { d with leadByte := none }
          return { decoder := d, result := .malformed 1 0, read := source.consumed,
                   bytes := dest.bytes }
      return { decoder := d, result := .inputEmpty, read := source.consumed, bytes := dest.bytes }
    if !dest.checkSpaceAstral then
      return { decoder := d, result := .outputFull, read := source.consumed, bytes := dest.bytes }
    let (b, source') := source.read
    source := source'
    -- the body
    match d.leadByte with
    | none =>
      d := { d with leadByte := some b }
    | some lead =>
      d := { d with leadByte := none }
      let codeUnit : UInt16 :=
        if d.be then (lead.toUInt16 <<< 8) ||| b.toUInt16 else (b.toUInt16 <<< 8) ||| lead.toUInt16
      let highBits := codeUnit &&& 0xFC00
      if highBits == 0xD800 then
        -- high surrogate
        if d.leadSurrogate != 0 then
          -- The previous high surrogate was in error and this one becomes the new pending one.
          d := { d with leadSurrogate := codeUnit }
          return { decoder := d, result := .malformed 2 2, read := source.consumed,
                   bytes := dest.bytes }
        d := { d with leadSurrogate := codeUnit }
      else if highBits == 0xDC00 then
        -- low surrogate
        if d.leadSurrogate == 0 then
          return { decoder := d, result := .malformed 2 0, read := source.consumed,
                   bytes := dest.bytes }
        dest := dest.writeSurrogatePair d.leadSurrogate codeUnit
        d := { d with leadSurrogate := 0 }
      else
        -- bmp
        if d.leadSurrogate != 0 then
          -- The previous high surrogate was in error and this code unit becomes a pending BMP
          -- character.
          d := { d with leadSurrogate := codeUnit, pendingBmp := true }
          return { decoder := d, result := .malformed 2 2, read := source.consumed,
                   bytes := dest.bytes }
        dest := dest.writeBmp codeUnit
  -- unreachable: the loop above leaves only through `return`
  panic! "decodeToUtf8Raw: loop ended" -- unreachable: Rust's loop has no `break` either

end Leangrep.EncodingRs
