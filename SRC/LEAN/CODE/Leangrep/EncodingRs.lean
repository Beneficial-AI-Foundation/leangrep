import CODE.Leangrep.EncodingRs.Handles
import CODE.Leangrep.EncodingRs.Utf16

/-!
Port of the part of `encoding_rs-0.8.35` that ripgrep uses to read UTF-16 (P11.14a, D-028,
D-029): `lib.rs`'s `Encoding` (for the three encodings rg can meet without `--encoding`),
`Encoding::for_bom`, `new_decoder_with_bom_removal`, `Decoder`, `DecoderLifeCycle`,
`max_utf8_buffer_length` and `decode_to_utf8`; `macros.rs`'s `public_decode_function!` (the
BOM life cycle around the variant decoder, which writes `decode_to_utf8_without_replacement`
and its four helpers); and `variant.rs`'s `VariantDecoder`, whose only arm is `Utf16`. The
decoder itself is `EncodingRs/Utf16.lean`, the buffers `EncodingRs/Handles.lean`.

Deliberate differences from Rust:
- A call takes the source as `src[start:stop]` (default: all of `src`), the room `dst` has
  (`room`) and `last`, and returns the result, `read`, the written bytes (`written` is their
  count), `hadErrors` and the decoder's new state (`Decoded`); Rust writes into the caller's
  `dst` and mutates `self`. `read` counts from `start`.
- `newDecoderWithBomRemoval` is `none` for `UTF_8`: rg never builds a UTF-8 decoder
  (`utf8_passthru`, D-028), so `VariantDecoder` has no UTF-8 arm.
- `maxUtf8BufferLength` is a `Nat`, not an `Option`: `usize` overflow does not exist.
- Not ported: the encoder; every other encoding; `utf_8.rs`; `new_decoder` (sniffing) and
  `new_decoder_without_bom_handling`, so `BomHandling` is not a type (only `Remove` exists);
  the life-cycle states only sniffing or a UTF-8 decoder reaches (`AtStart`, `AtUtf8Start`,
  `SeenUtf8First`, `SeenUtf8Second`, `ConvertingWithPendingBB`) and with them
  `decode_to_utf8_after_two_potential_bom_bytes`; `decode_to_utf16*`, `decode_to_str`,
  `decode_to_string`, `decode_without_replacement` for UTF-16 destinations; `mem.rs`.
- Two Rust panics are kept, written with the `-- unreachable:` comment the lint asks for; both
  are caller errors in Rust too: calling a decoder that has finished, and
  `decode_to_utf8_after_one_potential_bom_byte` finding no room for the BOM's first byte. The
  second is a precondition for callers: a call that starts after a call that read only the first
  byte of a BOM (`FF` for UTF-16LE, `FE` for UTF-16BE) needs a room of at least 4 bytes, unless it
  has no input and `last` is false. encoding_rs_io (P11.14b) always decodes into a buffer of at
  least 4 bytes (the caller's, or `TinyTranscoder`'s 7). The golden data reaches neither
  (`scripts/utf16-corpus.py`).
-/
namespace Leangrep.EncodingRs

/-- `Encoding`: the three encodings of `UTF_8`, `UTF_16LE` and `UTF_16BE`. -/
inductive Encoding where
  | UTF_8
  | UTF_16LE
  | UTF_16BE
  deriving BEq, Repr, Inhabited

/-- `Encoding::for_bom`: the encoding and the BOM's length in bytes, when the buffer starts with
a BOM. -/
def Encoding.forBom (buffer : ByteArray) : Option (Encoding × Nat) :=
  let startsWith (bom : Array UInt8) := buffer.size ≥ bom.size && (buffer.extract 0 bom.size).data == bom
  if startsWith #[0xEF, 0xBB, 0xBF] then some (.UTF_8, 3)
  else if startsWith #[0xFF, 0xFE] then some (.UTF_16LE, 2)
  else if startsWith #[0xFE, 0xFF] then some (.UTF_16BE, 2)
  else none

/-- `VariantDecoder` (`variant.rs`): the decoder of one encoding. Only the `Utf16` arm. -/
inductive VariantDecoder where
  | utf16 (decoder : Utf16Decoder)
  deriving Inhabited

/-- `Encoding::new_variant_decoder`. `none` for `UTF_8`: not ported. -/
def Encoding.newVariantDecoder : Encoding → Option VariantDecoder
  | .UTF_8 => none
  | .UTF_16LE => some (.utf16 (Utf16Decoder.new false))
  | .UTF_16BE => some (.utf16 (Utf16Decoder.new true))

/-- `VariantDecoder::max_utf8_buffer_length`. -/
def VariantDecoder.maxUtf8BufferLength : VariantDecoder → Nat → Nat
  | .utf16 d, byteLength => d.maxUtf8BufferLength byteLength

/-- `VariantDecoder::max_utf8_buffer_length_without_replacement`. -/
def VariantDecoder.maxUtf8BufferLengthWithoutReplacement : VariantDecoder → Nat → Nat
  | .utf16 d, byteLength => d.maxUtf8BufferLengthWithoutReplacement byteLength

/-- `VariantDecoder::decode_to_utf8_raw`. -/
def VariantDecoder.decodeToUtf8Raw (v : VariantDecoder) (src : ByteArray) (start stop room : Nat)
    (last : Bool) : Decoded VariantDecoder DecoderResult :=
  match v with
  | .utf16 d =>
    let r := d.decodeToUtf8Raw src start stop room last
    { r with decoder := .utf16 r.decoder }

/-- `DecoderLifeCycle`, the states a decoder from `new_decoder_with_bom_removal` for a UTF-16
encoding can be in. `at...Start`: no input yet, a BOM of that byte order expected;
`seen...First`: the BOM's first byte was seen (and consumed); `converting`: no longer looking
for a BOM; `finished`: end of input seen. -/
inductive DecoderLifeCycle where
  | atUtf16BeStart
  | atUtf16LeStart
  | seenUtf16BeFirst
  | seenUtf16LeFirst
  | converting
  | finished
  deriving BEq, Repr, Inhabited

/-- `Decoder`. -/
structure Decoder where
  encoding : Encoding
  variant : VariantDecoder
  lifeCycle : DecoderLifeCycle
  deriving Inhabited

/-- `Encoding::new_decoder_with_bom_removal` (`Decoder::new` with `BomHandling::Remove`): a
decoder that removes a BOM of its own byte order at the start of its input, and treats a BOM of
the other order as input. `none` for `UTF_8` (not ported). -/
def Encoding.newDecoderWithBomRemoval (enc : Encoding) : Option Decoder :=
  match enc, enc.newVariantDecoder with
  | .UTF_16BE, some v => some { encoding := enc, variant := v, lifeCycle := .atUtf16BeStart }
  | .UTF_16LE, some v => some { encoding := enc, variant := v, lifeCycle := .atUtf16LeStart }
  | _, _ => none

/-- `Decoder::max_utf8_buffer_length`: the size of a destination that does not overflow given the
decoder's state and `byteLength` more input bytes, with each malformed sequence replaced. -/
def Decoder.maxUtf8BufferLength (dec : Decoder) (byteLength : Nat) : Nat :=
  match dec.lifeCycle with
  | .converting | .atUtf16LeStart | .atUtf16BeStart => dec.variant.maxUtf8BufferLength byteLength
  | .seenUtf16LeFirst | .seenUtf16BeFirst =>
    -- Add two bytes even when only one byte has been seen, because the one byte can become a
    -- lead byte in multibyte decoders (Rust's comment).
    let sum := byteLength + 2
    let utf16Bom := 1 + 3 * ((sum + 1) / 2)
    if dec.encoding == .UTF_16LE || dec.encoding == .UTF_16BE then utf16Bom
    else max utf16Bom (dec.variant.maxUtf8BufferLength sum)
  | .finished =>
    panic! "Must not use a decoder that has finished." -- unreachable: Rust panics here too; callers stop at `last`

/-- `Decoder::max_utf8_buffer_length_without_replacement`. -/
def Decoder.maxUtf8BufferLengthWithoutReplacement (dec : Decoder) (byteLength : Nat) : Nat :=
  match dec.lifeCycle with
  | .converting | .atUtf16LeStart | .atUtf16BeStart =>
    dec.variant.maxUtf8BufferLengthWithoutReplacement byteLength
  | .seenUtf16LeFirst | .seenUtf16BeFirst =>
    let sum := byteLength + 2
    let utf16Bom := 1 + 3 * ((sum + 1) / 2)
    if dec.encoding == .UTF_16LE || dec.encoding == .UTF_16BE then utf16Bom
    else max utf16Bom (dec.variant.maxUtf8BufferLengthWithoutReplacement sum)
  | .finished =>
    panic! "Must not use a decoder that has finished." -- unreachable: Rust panics here too; callers stop at `last`

/-- `decode_to_utf8_checking_end`: calls through to the variant decoder and moves the life cycle
to `finished` iff `last` is true and the result is `inputEmpty`. -/
private def Decoder.decodeToUtf8CheckingEnd (dec : Decoder) (src : ByteArray) (start stop room : Nat)
    (last : Bool) : Decoded Decoder DecoderResult :=
  let r := dec.variant.decodeToUtf8Raw src start stop room last
  let lifeCycle :=
    if last && r.result == .inputEmpty then DecoderLifeCycle.finished else dec.lifeCycle
  { r with decoder := { dec with variant := r.decoder, lifeCycle } }

/-- `decode_to_utf8_checking_end_with_offset`: the same with `offset` bytes omitted from the
start of the source but counted as read. -/
private def Decoder.decodeToUtf8CheckingEndWithOffset (dec : Decoder) (src : ByteArray)
    (start stop room : Nat) (last : Bool) (offset : Nat) : Decoded Decoder DecoderResult :=
  let r := dec.decodeToUtf8CheckingEnd src (start + offset) stop room last
  { r with read := r.read + offset }

/-- `decode_to_utf8_after_one_potential_bom_byte`: the first byte of what looked like a BOM
turned out not to be one. When `offset` is 0 it was seen in an earlier call and is pushed to the
decoder first (it is not in `src`); when 1 it is the first byte of `src`. -/
private def Decoder.decodeToUtf8AfterOnePotentialBomByte (dec : Decoder) (src : ByteArray)
    (start stop room : Nat) (last : Bool) (offset : Nat) (firstByte : UInt8) :
    Decoded Decoder DecoderResult :=
  let dec := { dec with lifeCycle := .converting }
  if offset == 0 then
    let first := ByteArray.mk #[firstByte]
    let r1 := dec.variant.decodeToUtf8Raw first 0 1 room false
    let dec := { dec with variant := r1.decoder }
    match r1.result with
    | .inputEmpty =>
      let r2 := dec.decodeToUtf8CheckingEnd src start stop (room - r1.bytes.size) last
      -- Overwrite `read`, don't add!
      { r2 with bytes := r1.bytes ++ r2.bytes }
    | .malformed _ _ =>
      -- Wasn't read from `src`, so `read` is 0.
      { decoder := dec, result := r1.result, read := 0, bytes := r1.bytes }
    | .outputFull =>
      panic! "Output buffer must have been too small." -- unreachable: Rust panics here too; the caller gave room under 4
  else
    -- The first byte is in `src`, so no need to push it separately.
    dec.decodeToUtf8CheckingEnd src start stop room last

/-- `decode_to_utf8_without_replacement` (`public_decode_function!`): the BOM life cycle around
the variant decoder. A decoder from `new_decoder_with_bom_removal` for UTF-16 skips a BOM of its
own byte order at the start; a lone first byte of a BOM is held back until the next byte shows
whether it is one, and is pushed to the variant decoder when it is not. -/
def Decoder.decodeToUtf8WithoutReplacement (decoder : Decoder) (src : ByteArray) (room : Nat)
    (last : Bool) (start : Nat := 0) (stop : Nat := src.size) : Decoded Decoder DecoderResult :=
  Id.run do
    let mut dec := decoder
    let len := stop - start
    let mut offset := 0
    repeat
      match dec.lifeCycle with
      -- The common case. (Post-sniffing.)
      | .converting => return dec.decodeToUtf8CheckingEnd src start stop room last
      -- The rest is all BOM sniffing!
      | .atUtf16BeStart | .atUtf16LeStart =>
        let (first, seen) := if dec.lifeCycle == .atUtf16BeStart then ((0xFE : UInt8), DecoderLifeCycle.seenUtf16BeFirst)
          else ((0xFF : UInt8), DecoderLifeCycle.seenUtf16LeFirst)
        if len == 0 then
          return { decoder := dec, result := .inputEmpty, read := 0, bytes := .empty }
        if src[start]! == first then
          dec := { dec with lifeCycle := seen }
          offset := offset + 1
        else
          dec := { dec with lifeCycle := .converting }
      | .seenUtf16BeFirst | .seenUtf16LeFirst =>
        let (first, second, enc) := if dec.lifeCycle == .seenUtf16BeFirst then ((0xFE : UInt8), (0xFF : UInt8), Encoding.UTF_16BE)
          else ((0xFF : UInt8), (0xFE : UInt8), Encoding.UTF_16LE)
        if offset ≥ len then
          if last then
            return dec.decodeToUtf8AfterOnePotentialBomByte src start stop room last offset first
          return { decoder := dec, result := .inputEmpty, read := offset, bytes := .empty }
        if src[start + offset]! == second then
          dec := { dec with lifeCycle := .converting }
          offset := offset + 1
          if dec.encoding != enc then
            match enc.newVariantDecoder with
            | some v => dec := { dec with encoding := enc, variant := v }
            | none => pure () -- unreachable in effect: `enc` is a UTF-16 encoding
          return dec.decodeToUtf8CheckingEndWithOffset src start stop room last offset
        return dec.decodeToUtf8AfterOnePotentialBomByte src start stop room last offset first
      | .finished =>
        return panic! "Must not use a decoder that has finished." -- unreachable: Rust panics here too; callers stop at `last`
    panic! "decodeToUtf8WithoutReplacement: loop ended" -- unreachable: Rust's loop has no `break` either

/-- `decode_to_utf8`: decode with a U+FFFD (`EF BF BD`) for each malformed sequence. Calls
`decodeToUtf8WithoutReplacement` again after each `malformed`, with the rest of the source and
the rest of the room. -/
def Decoder.decodeToUtf8 (decoder : Decoder) (src : ByteArray) (room : Nat) (last : Bool)
    (start : Nat := 0) (stop : Nat := src.size) : Decoded Decoder CoderResult := Id.run do
  let mut dec := decoder
  let mut hadErrors := false
  let mut totalRead := 0
  let mut out := ByteArray.empty
  repeat
    let r := dec.decodeToUtf8WithoutReplacement src (room - out.size) last (start + totalRead) stop
    dec := r.decoder
    totalRead := totalRead + r.read
    out := out ++ r.bytes
    match r.result with
    | .inputEmpty =>
      return { decoder := dec, result := .inputEmpty, read := totalRead, bytes := out, hadErrors }
    | .outputFull =>
      return { decoder := dec, result := .outputFull, read := totalRead, bytes := out, hadErrors }
    | .malformed _ _ =>
      hadErrors := true
      -- There should always be space for the U+FFFD, because otherwise we'd have gotten
      -- `outputFull` already (Rust's comment).
      out := ((out.push 0xEF).push 0xBF).push 0xBD
  panic! "decodeToUtf8: loop ended" -- unreachable: Rust's loop has no `break` either

end Leangrep.EncodingRs
