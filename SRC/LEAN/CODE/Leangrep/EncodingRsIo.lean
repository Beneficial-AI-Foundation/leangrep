import CODE.Leangrep.EncodingRs
import CODE.Leangrep.Searcher.Api

/-!
Port of `encoding_rs_io-0.1.7` as ripgrep uses it (P11.14b, D-028, D-029): `util.rs`'s
`TinyTranscoder`, `BomPeeker`, `PossibleBom` and `read_full`, and `lib.rs`'s
`DecodeReaderBytesBuilder` and `DecodeReaderBytes` with its `read`, `transcode`,
`tiny_transcode`, `detect` and `fill`. This is what turns a file that starts with a UTF-16 BOM
into UTF-8 before the searcher sees it, and what strips a UTF-8 BOM. The decoder it drives is
`Leangrep.EncodingRs` (P11.14a).

The loops are ported literally, because the read sizes show in rg's output (D-028): one `read`
decodes what the internal buffer holds, refills it with one underlying read when that wrote
nothing, and returns as soon as one decode call wrote bytes; `BomPeeker` hands out the first (up
to 3) bytes as a read of their own, whether or not it strips a BOM. So the first read after a
UTF-16 BOM decodes a single byte (nothing), refills with up to 8 KiB, and returns about 4 KiB.

Deliberate differences from Rust:
- A reader is a value threaded through a search (`Searcher.Reader`, the port's `io::Read`), so
  `read` takes the reader and returns the bytes and the reader's new value; the caller's buffer
  is its size `n`. An error is the message of the underlying reader's error, as in `Reader`.
  After an error the reader value is gone, so Rust's care to leave `BomPeeker` with an empty BOM
  after a failed `peek_bom` has nothing to protect and is not ported.
- A read of 0 bytes returns nothing without asking the underlying reader. In Rust the empty
  buffer reaches `io::Read for &[u8]` or `File`, which return 0 too; `Reader`'s contract is
  `n > 0`.
- The internal buffer is `buf`, the bytes of Rust's `buf[..buflen]`, with the fixed length
  `bufCapacity` (Rust's `buf.len()`); `buflen` is `buf.size`. A decode call reads
  `buf[pos..buflen]` through the start and stop offsets of the decoder's API (D-029), so nothing
  is copied for it.
- `DecodeReaderBytesBuilder` has `stripBom` and `bomSniffing` only. `utf8_passthru` is always on
  (a UTF-8 BOM never builds a decoder: rg sets it, and `Encoding.newDecoderWithBomRemoval` has
  no UTF-8 decoder), and `encoding` and `bom_override` are left out: rg passes no encoding, and
  without one `bom_override` changes nothing (D-028). `DecodeReaderBytes::new` is the default
  builder (Rust's too has `strip_bom` off and sniffing on); with pass-through always on it
  differs from Rust's only for a UTF-8 BOM.
- Rust's `assert!`s are panics here too, each with the `unreachable` comment the lint asks for.
  The tests that need a UTF-8 decoder or an explicit encoding are not ported
  (`Tests/EncodingRsIo.lean`).
- Neither of the two panics of the decoder that D-029 lists is reachable from here. A decoder
  is called again only while the reader is not `exhausted`: `fill` sets it when the underlying
  reader returns nothing, `transcode` checks it first, and the one call after that, the flush
  with `last`, is the last. And every call has room for at least 4 bytes (the caller's buffer
  when it has 4 or more, `TinyTranscoder`'s 7 otherwise), so a lone first BOM byte never meets
  less.
- One Rust quirk is kept: `transcode` checks `exhausted` before it reads the tiny transcoder,
  so a caller that asks for under 3 bytes at a time gets only that many bytes of a U+FFFD that
  ends the input, and the rest is dropped.
-/
namespace Leangrep.EncodingRsIo
open Leangrep.EncodingRs
open Leangrep.Searcher (Reader)

variable {R : Type} {m : Type → Type} [Monad m] [Reader R m]

/-- One read of the underlying reader, in the monad the functions below run in. -/
private def rd (rdr : R) (n : Nat) : ExceptT String m (ByteArray × R) :=
  ExceptT.mk (Reader.read rdr n)

/-- `read_full`: like `read_exact`, except that it never fails at the end of the input: it
returns the bytes it got, which are fewer than `n` when the input ended first. -/
def readFull (rdr : R) (n : Nat) : ExceptT String m (ByteArray × R) := do
  let mut rdr := rdr
  let mut buf := ByteArray.empty
  while buf.size < n do
    let (b, r) ← rd rdr (n - buf.size)
    rdr := r
    if b.isEmpty then break
    buf := buf ++ b
  return (buf, rdr)

/-- This is the minimum amount of space that a decoder-to-utf8-with-replacement will use for
any state and any input. -/
def TINY_BUFFER_SIZE : Nat := 7

/-- `TinyTranscoder`: transcoding that works even when the caller's buffer is too small for
one UTF-8 sequence (under 4 bytes). `written` holds the bytes the last `transcode` wrote (Rust's
`partial[..len]`), `pos` where the next byte is read from. -/
structure TinyTranscoder where
  written : ByteArray := .empty
  pos : Nat := 0
  deriving Inhabited

def TinyTranscoder.new : TinyTranscoder := {}

/-- The bytes remaining to be read. -/
def TinyTranscoder.asSlice (self : TinyTranscoder) : ByteArray :=
  self.written.extract self.pos self.written.size

/-- `TinyTranscoder::transcode`: decode `src[start:stop]` into the 7 bytes with `decoder`.
Returns the transcoder, the decoder's new state, the bytes read from `src` and the bytes written.
With `last`, `src` must be empty; the transcoder must have been read to its end first. -/
def TinyTranscoder.transcode (self : TinyTranscoder) (decoder : Decoder) (src : ByteArray)
    (last : Bool) (start : Nat := 0) (stop : Nat := src.size) :
    TinyTranscoder × Decoder × Nat × Nat :=
  if !self.asSlice.isEmpty then
    panic! "transcoder has unconsumed bytes" -- unreachable: Rust asserts it; `read` drains the transcoder before a decode
  else if last && start < stop then
    panic! "src must be empty when last==true" -- unreachable: Rust asserts it; both callers pass an empty source with `last`
  else
    let r := decoder.decodeToUtf8 src TINY_BUFFER_SIZE last start stop
    if last && r.result != .inputEmpty then
      panic! "input should be exhausted" -- unreachable: Rust asserts it; the flush has 7 bytes of room for a U+FFFD
    else ({ written := r.bytes, pos := 0 }, r.decoder, r.read, r.written)

/-- `io::Read for TinyTranscoder`: up to `n` of the remaining bytes. -/
def TinyTranscoder.read (self : TinyTranscoder) (n : Nat) : ByteArray × TinyTranscoder :=
  if self.pos ≥ self.written.size then (.empty, self)
  else
    let count := min n (self.written.size - self.pos)
    (self.written.extract self.pos (self.pos + count), { self with pos := self.pos + count })

/-- `PossibleBom`: the first bytes of a stream, which may be a BOM. To detect one, `len` must
be 3. `bytes` is Rust's `[u8; 3]`, padded with zeros. -/
structure PossibleBom where
  bytes : ByteArray
  len : Nat
  deriving BEq, Inhabited

def PossibleBom.new : PossibleBom := { bytes := ⟨#[0, 0, 0]⟩, len := 0 }

/-- A `PossibleBom` of up to 3 bytes just read. -/
def PossibleBom.ofBytes (buf : ByteArray) : PossibleBom :=
  { bytes := buf ++ ⟨Array.replicate (3 - buf.size) 0⟩, len := buf.size }

/-- `PossibleBom::as_slice`: the bytes read; with `bom` false, without a leading BOM (2 bytes
of either UTF-16 BOM, all 3 of the UTF-8 one). -/
def PossibleBom.asSlice (self : PossibleBom) (bom : Bool) : ByteArray :=
  let slice := self.bytes.extract 0 self.len
  if bom || slice.size ≤ 1 then slice
  else if slice.extract 0 2 == ⟨#[0xFF, 0xFE]⟩ || slice.extract 0 2 == ⟨#[0xFE, 0xFF]⟩ then
    slice.extract 2 slice.size
  else if slice == ⟨#[0xEF, 0xBB, 0xBF]⟩ then .empty
  else slice

/-- `PossibleBom::encoding`: the encoding of a UTF-8 or UTF-16 BOM, once 3 bytes were read (so
a stream of exactly `FF FE` gets none, but its BOM is stripped all the same). -/
def PossibleBom.encoding (self : PossibleBom) : Option Encoding :=
  let bom := self.asSlice true
  if bom.size < 3 then none else (Encoding.forBom bom).map (·.1)

/-- `BomPeeker`: wraps a reader and peeks at its BOM without advancing it. `strip` says whether
`read` drops the BOM; `nread` counts the bytes handed out, not a position in the stream. -/
structure BomPeeker (R : Type) where
  rdr : R
  strip : Bool
  bom : Option PossibleBom := none
  nread : Nat := 0

/-- `BomPeeker::with_bom`: `read` includes the BOM. -/
def BomPeeker.withBom (rdr : R) : BomPeeker R := { rdr, strip := false }

/-- `BomPeeker::without_bom`: `read` never includes the BOM. -/
def BomPeeker.withoutBom (rdr : R) : BomPeeker R := { rdr, strip := true }

/-- `BomPeeker::peek_bom`: the first three bytes (fewer at the end of the input). -/
def BomPeeker.peekBom (self : BomPeeker R) : ExceptT String m (PossibleBom × BomPeeker R) := do
  if let some bom := self.bom then return (bom, self)
  let (buf, rdr) ← readFull self.rdr 3
  let bom := PossibleBom.ofBytes buf
  return (bom, { self with rdr, bom := some bom })

/-- `io::Read for BomPeeker`: the first reads hand out what was peeked (without its BOM when
stripping), at most `n` bytes of it; then the underlying reader's. -/
def BomPeeker.read (self : BomPeeker R) (n : Nat) : ExceptT String m (ByteArray × BomPeeker R) := do
  let mut self := self
  if self.nread < 3 then
    let (bom, peeker) ← self.peekBom
    self := peeker
    -- If we don't have a valid BOM (e.g., no encoding for it), then we always pass through
    -- the first 3 bytes. Otherwise, if we have a valid BOM, we only pass it thru if we don't
    -- want to strip it (Rust's comment).
    let bom := bom.asSlice (!self.strip)
    if self.nread < bom.size then
      let rest := bom.extract self.nread bom.size
      let len := min n rest.size
      return (rest.extract 0 len, { self with nread := self.nread + len })
  if n == 0 then return (.empty, self)
  let (b, rdr) ← rd self.rdr n
  return (b, { self with rdr, nread := self.nread + b.size })

/-- `DecodeReaderBytes`: an `io::Read` that transcodes a UTF-16 stream to UTF-8, found by its
BOM, and passes every other stream through. See the module header for the fields: `buf` is
`buf[..buflen]` of Rust's internal buffer, `bufCapacity` its length. -/
structure DecodeReaderBytes (R : Type) where
  /-- The underlying reader, wrapped in a peeker for reading a BOM if one exists. -/
  rdr : BomPeeker R
  /-- The decoder derived from the BOM, if one exists. -/
  decoder : Option Decoder
  /-- Used when the caller's buffer is under 4 bytes. -/
  tiny : TinyTranscoder
  /-- A UTF-8 BOM builds no decoder. Always true here. -/
  utf8Passthru : Bool
  bufCapacity : Nat
  buf : ByteArray
  /-- The current position in `buf`. Subsequent reads start here. -/
  pos : Nat
  /-- Whether BOM detection has been performed yet or not. -/
  hasDetected : Bool
  /-- Whether the underlying reader has been exhausted or not. -/
  exhausted : Bool

/-- `DecodeReaderBytesBuilder` (without `encoding` and `bom_override`, `utf8_passthru` always
on): see the module header. The defaults are Rust's (`new`). -/
structure DecodeReaderBytesBuilder where
  stripBom : Bool := false
  bomSniffing : Bool := true
  deriving Repr, Inhabited

/-- The internal buffer of `DecodeReaderBytesBuilder::build`: 8 KiB. -/
def DEFAULT_DECODE_BUFFER_SIZE : Nat := 8 * 1024

private def DecodeReaderBytesBuilder.make (self : DecodeReaderBytesBuilder) (rdr : R)
    (bufferSize : Nat) : DecodeReaderBytes R :=
  -- No need to do BOM detection if we opt out of it or have an explicit encoding (never here).
  let hasDetected := !self.bomSniffing
  { rdr := if self.stripBom then .withoutBom rdr else .withBom rdr
    decoder := none, tiny := .new, utf8Passthru := true, bufCapacity := bufferSize, buf := .empty
    pos := 0, hasDetected, exhausted := false }

/-- `DecodeReaderBytesBuilder::build_with_buffer`: an error below 4 bytes of buffer, which is too
small for the longest UTF-8 sequence. -/
def DecodeReaderBytesBuilder.buildWithBuffer (self : DecodeReaderBytesBuilder) (rdr : R)
    (bufferSize : Nat) : Except String (DecodeReaderBytes R) :=
  if bufferSize < 4 then
    .error s!"DecodeReaderBytesBuilder: buffer of size {bufferSize} is too small"
  else .ok (self.make rdr bufferSize)

/-- `DecodeReaderBytesBuilder::build`: with an 8 KiB buffer. -/
def DecodeReaderBytesBuilder.build (self : DecodeReaderBytesBuilder) (rdr : R) :
    DecodeReaderBytes R :=
  self.make rdr DEFAULT_DECODE_BUFFER_SIZE

/-- `DecodeReaderBytes::new`: the default builder. -/
def DecodeReaderBytes.new (rdr : R) : DecodeReaderBytes R := ({} : DecodeReaderBytesBuilder).build rdr

/-- Rust's `self.decoder.as_mut().unwrap()`. -/
private def DecodeReaderBytes.theDecoder (self : DecodeReaderBytes R) : Decoder :=
  match self.decoder with
  | some d => d
  | none => panic! "called `Option::unwrap()` on a `None` value" -- unreachable: transcode runs only when `detect` built a decoder

/-- `DecodeReaderBytes::fill`: fill the internal buffer from the underlying reader. Unread bytes
are moved to the start and the rest is filled. -/
def DecodeReaderBytes.fill (self : DecodeReaderBytes R) : ExceptT String m (DecodeReaderBytes R) := do
  let mut keep := ByteArray.empty
  if self.pos < self.buf.size then
    -- We can assert this because we require that the buffer be at least 4 bytes big.
    if !(self.buf.size < self.bufCapacity) then
      panic! "internal buffer should never be exhausted" -- unreachable: Rust asserts it; a decode with room for 4 bytes makes progress
    keep := self.buf.extract self.pos self.buf.size
  let (b, rdr) ← self.rdr.read (self.bufCapacity - keep.size)
  let buf := keep ++ b
  return { self with rdr, buf, pos := 0, exhausted := self.exhausted || buf.isEmpty }

/-- `DecodeReaderBytes::tiny_transcode`: like `transcode`, for a caller buffer under 4 bytes. -/
def DecodeReaderBytes.tinyTranscode (self : DecodeReaderBytes R) (n : Nat) :
    ExceptT String m (ByteArray × DecodeReaderBytes R) := do
  if !(n < 4) then
    panic! "have a small caller buffer" -- unreachable: Rust asserts it; `transcode` calls this only for n < 4
  let mut self := self
  repeat
    let (tiny, decoder, nin, nout) :=
      self.tiny.transcode self.theDecoder self.buf false self.pos self.buf.size
    self := { self with tiny, decoder := some decoder, pos := self.pos + nin }
    if nout > 0 then
      -- We've satisfied the contract of writing at least one byte, so we're done. The tiny
      -- transcoder is guaranteed to yield a non-zero number of bytes (Rust's comment).
      let (out, tiny) := self.tiny.read n
      return (out, { self with tiny })
    -- Otherwise, we know that our internal buffer has insufficient data to transcode at least
    -- one char, so we attempt to refill it.
    self ← self.fill
    -- ... but quit on EOF.
    if self.buf.isEmpty then
      let (tiny, decoder, _, _) := self.tiny.transcode self.theDecoder .empty true
      self := { self with tiny, decoder := some decoder }
      let (out, tiny) := self.tiny.read n
      return (out, { self with tiny })
  panic! "tinyTranscode: loop ended" -- unreachable: Rust's loop has no `break` either

/-- `DecodeReaderBytes::transcode`: transcode the inner stream to UTF-8 for a caller buffer of
`n` bytes. Assumes there is a decoder. Returns the bytes written. When it returns, either some
bytes were written, or the underlying reader reached its end (or `n` is 0), or the call failed. -/
def DecodeReaderBytes.transcode (self : DecodeReaderBytes R) (n : Nat) :
    ExceptT String m (ByteArray × DecodeReaderBytes R) := do
  if self.exhausted || n == 0 then return (.empty, self)
  let (out, tiny) := self.tiny.read n
  let mut self := { self with tiny }
  if !out.isEmpty then
    -- We could technically mush on if the caller provided buffer is big enough, but to keep
    -- things we simple, we satisfy the contract and quit (Rust's comment).
    return (out, self)
  if self.pos ≥ self.buf.size then
    self ← self.fill
  if n < 4 then
    return ← self.tinyTranscode n
  repeat
    let r := self.theDecoder.decodeToUtf8 self.buf n false self.pos self.buf.size
    self := { self with decoder := some r.decoder, pos := self.pos + r.read }
    -- If we've written at least one byte to the caller-provided buffer, then our mission is
    -- complete.
    if r.written > 0 then return (r.bytes, self)
    -- Otherwise, we know that our internal buffer has insufficient data to transcode at least
    -- one char, so we attempt to refill it.
    self ← self.fill
    -- ... but quit on EOF.
    if self.buf.isEmpty then
      let r := self.theDecoder.decodeToUtf8 .empty n true
      self := { self with decoder := some r.decoder }
      return (r.bytes, self)
  panic! "transcode: loop ended" -- unreachable: Rust's loop has no `break` either

/-- `DecodeReaderBytes::detect`: peek at the underlying reader for a BOM; if one exists, build
the decoder for it. A UTF-8 BOM builds none (pass-through). -/
def DecodeReaderBytes.detect (self : DecodeReaderBytes R) : ExceptT String m (DecodeReaderBytes R) := do
  if self.hasDetected then return self
  let self := { self with hasDetected := true }
  let (bom, rdr) ← self.rdr.peekBom
  let self := { self with rdr }
  match bom.encoding with
  | none => return self
  | some encoding =>
    -- If we got a UTF-8 BOM, and the decoder was configured for passing through UTF-8, then
    -- don't build a decoder at all.
    if encoding == .UTF_8 && self.utf8Passthru then return self
    return { self with decoder := encoding.newDecoderWithBomRemoval }

/-- `io::Read for DecodeReaderBytes`: up to `n` bytes. 0 bytes mean the end (or `n` is 0). -/
def DecodeReaderBytes.read (self : DecodeReaderBytes R) (n : Nat) :
    ExceptT String m (ByteArray × DecodeReaderBytes R) := do
  let self ← self.detect
  match self.decoder with
  | none =>
    let (b, rdr) ← self.rdr.read n
    return (b, { self with rdr })
  | some _ => self.transcode n

instance : Reader (BomPeeker R) m where
  read r n := (r.read n).run

instance : Reader (DecodeReaderBytes R) m where
  read r n := (r.read n).run

end Leangrep.EncodingRsIo
