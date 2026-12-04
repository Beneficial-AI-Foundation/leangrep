import CODE.Leangrep.RegexAutomata.Util.Primitives

/-!
Port of `regex-automata-0.4.15/src/util/wire.rs`, the helpers that read and write the
serialised form of DFAs and their parts. P15.1 and P15.2 ported the
reading half; P16.4 adds the other writers.

Deliberate differences from Rust:
- A reader takes the whole buffer and an offset (`slice` is `slice[off..]` in Rust) and
  returns the value with the count read, as Rust does. A writer takes the destination buffer
  and an offset and returns the updated buffer with the count written.
- Little-endian only (DECISIONS.md D-024): Lean runs on little-endian Linux, so native-endian
  reads are little-endian reads, and the `Endian` trait has one instance, which needs no
  type. A `u128` is a `Nat` below `2^128`.
- Not ported: alignment (`AlignAs`, `check_alignment`, `skip_initial_padding`,
  `alloc_aligned_buffer`, `u32s_to_*`), which a `ByteArray` does not have.
- Readers Rust does not length-check (`read_u16`, `read_u32`, `read_pattern_id`,
  `read_state_id` and the `_unchecked` ones) panic in Rust on a short slice; here `get!`
  panics. Their callers check the length first, as in Rust.
- `usize` is 64 bits: `mul`, `add` and `shl` fail where Rust's `checked_*` do on such a
  target, and `try_read_u16_as_usize` and `try_read_u32_as_usize` never fail.
-/
namespace Leangrep.RegexAutomata.Util.Wire
open Leangrep.RegexAutomata (PatternID PatternIDError StateID StateIDError)

/-- An error from writing an object into a buffer that is too small. -/
structure SerializeError where
  /-- What the buffer is too small for. -/
  what : String
  deriving BEq, Repr, Inhabited

namespace SerializeError
def bufferTooSmall (what : String) : SerializeError := { what }
def toString (e : SerializeError) : String := s!"destination buffer is too small to write {e.what}"
end SerializeError

instance : ToString SerializeError := ⟨SerializeError.toString⟩

/-- `DeserializeErrorKind`: why reading an object from bytes failed. -/
inductive DeserializeError where
  | generic (msg : String)
  | bufferTooSmall (what : String)
  | invalidUsize (what : String)
  | versionMismatch (expected found : UInt32)
  | endianMismatch (expected found : UInt32)
  /-- Never made: alignment is not ported. Kept so every kind has its text. -/
  | alignmentMismatch (alignment address : Nat)
  | labelMismatch (expected : String)
  | arithmeticOverflow (what : String)
  | patternID (err : PatternIDError) (what : String)
  | stateID (err : StateIDError) (what : String)
  deriving BEq, Repr, Inhabited

/-- Rust's `{:X}`: upper-case hexadecimal without a prefix. -/
private def hexUpper (n : Nat) : String := (String.ofList (Nat.toDigits 16 n)).toUpper

namespace DeserializeError
def toString : DeserializeError → String
  | .generic msg => msg
  | .bufferTooSmall what => s!"buffer is too small to read {what}"
  | .invalidUsize what => s!"{what} is too big to fit in a usize"
  | .versionMismatch e f => s!"unsupported version: expected version {e} but found version {f}"
  | .endianMismatch e f =>
    s!"endianness mismatch: expected 0x{hexUpper e.toNat} but got 0x{hexUpper f.toNat}. " ++
    "(Are you trying to load an object serialized with a different endianness?)"
  | .alignmentMismatch a addr =>
    s!"alignment mismatch: slice starts at address 0x{hexUpper addr}, " ++
    s!"which is not aligned to a {a} byte boundary"
  | .labelMismatch e =>
    s!"label mismatch: start of serialized object should contain a NUL terminated {e.quote} " ++
    "label, but a different label was found"
  | .arithmeticOverflow what => s!"arithmetic overflow for {what}"
  | .patternID err what => s!"failed to read pattern ID for {what}: {err.toString}"
  | .stateID err what => s!"failed to read state ID for {what}: {err.toString}"
end DeserializeError

instance : ToString DeserializeError := ⟨DeserializeError.toString⟩

/-- `check_slice_len`: `slice[off..]` holds at least `atLeastLen` bytes. -/
def checkSliceLen (slice : ByteArray) (off atLeastLen : Nat) (what : String) :
    Except DeserializeError PUnit :=
  if slice.size - off < atLeastLen then .error (.bufferTooSmall what) else pure ⟨⟩

/-- `read_u128`: the little-endian `u128` at `off`. The caller checked the length. -/
def readU128 (slice : ByteArray) (off : Nat) : Nat := Id.run do
  let mut n := 0
  for i in [0:16] do
    n := n ||| (slice[off + i]!.toNat <<< (8 * i))
  return n

/-- `try_read_u128`. -/
def tryReadU128 (slice : ByteArray) (off : Nat) (what : String) :
    Except DeserializeError (Nat × Nat) := do
  checkSliceLen slice off 16 what
  return (readU128 slice off, 16)

/-- `LE::write_u128`: write `n` (below `2^128`) at `off`. The caller checked the length. -/
def writeU128 (n : Nat) (dst : ByteArray) (off : Nat) : ByteArray := Id.run do
  let mut dst := dst
  for i in [0:16] do
    dst := dst.set! (off + i) (n >>> (8 * i)).toUInt8
  return dst

/-- `read_u16`: the little-endian `u16` at `off`. The caller checked the length. -/
def readU16 (slice : ByteArray) (off : Nat) : UInt16 :=
  slice[off]!.toUInt16 ||| (slice[off + 1]!.toUInt16 <<< 8)

/-- `read_u32`: the little-endian `u32` at `off`. The caller checked the length. -/
def readU32 (slice : ByteArray) (off : Nat) : UInt32 :=
  slice[off]!.toUInt32 ||| (slice[off + 1]!.toUInt32 <<< 8) |||
    (slice[off + 2]!.toUInt32 <<< 16) ||| (slice[off + 3]!.toUInt32 <<< 24)

/-- `try_read_u16`. -/
def tryReadU16 (slice : ByteArray) (off : Nat) (what : String) :
    Except DeserializeError (UInt16 × Nat) := do
  checkSliceLen slice off 2 what
  return (readU16 slice off, 2)

/-- `try_read_u32`. -/
def tryReadU32 (slice : ByteArray) (off : Nat) (what : String) :
    Except DeserializeError (UInt32 × Nat) := do
  checkSliceLen slice off 4 what
  return (readU32 slice off, 4)

/-- `try_read_u16_as_usize`. -/
def tryReadU16AsUsize (slice : ByteArray) (off : Nat) (what : String) :
    Except DeserializeError (Nat × Nat) :=
  (tryReadU16 slice off what).map fun (n, nr) => (n.toNat, nr)

/-- `try_read_u32_as_usize`. -/
def tryReadU32AsUsize (slice : ByteArray) (off : Nat) (what : String) :
    Except DeserializeError (Nat × Nat) :=
  (tryReadU32 slice off what).map fun (n, nr) => (n.toNat, nr)

/-- `padding_len`: the bytes that bring `nonPaddingLen` to a multiple of 4. -/
def paddingLen (nonPaddingLen : Nat) : Nat := (4 - (nonPaddingLen &&& 3)) &&& 3

/-- `read_label`: the NUL-terminated `expectedLabel` padded to a multiple of 4, at `off`. -/
def readLabel (slice : ByteArray) (off : Nat) (expectedLabel : String) :
    Except DeserializeError Nat := do
  let avail := slice.size - off
  let some firstNul := (List.range (min avail 256)).find? (slice[off + ·]! == 0)
    | throw (.generic "could not find NUL terminated label at start of serialized object")
  let len := firstNul + paddingLen firstNul
  if avail < len then
    throw (.generic "could not find properly sized label at start of serialized object")
  if expectedLabel.toUTF8 != slice.extract off (off + firstNul) then
    throw (.labelMismatch expectedLabel)
  return len

/-- `read_endianness_check`: the `u32` `0xFEFF`. -/
def readEndiannessCheck (slice : ByteArray) (off : Nat) : Except DeserializeError Nat := do
  let (n, nr) ← tryReadU32 slice off "endianness check"
  if n != 0xFEFF then throw (.endianMismatch 0xFEFF n)
  return nr

/-- `read_version`: the `u32` `expectedVersion`. -/
def readVersion (slice : ByteArray) (off : Nat) (expectedVersion : UInt32) :
    Except DeserializeError Nat := do
  let (n, nr) ← tryReadU32 slice off "version"
  if n != expectedVersion then throw (.versionMismatch expectedVersion n)
  return nr

/-- `read_pattern_id`. The caller checked the length. -/
def readPatternId (slice : ByteArray) (off : Nat) (what : String) :
    Except DeserializeError (PatternID × Nat) :=
  match PatternID.new (readU32 slice off).toNat with
  | .ok pid => .ok (pid, 4)
  | .error err => .error (.patternID err what)

/-- `read_pattern_id_unchecked`. -/
def readPatternIdUnchecked (slice : ByteArray) (off : Nat) : PatternID × Nat :=
  (PatternID.newUnchecked (readU32 slice off).toNat, 4)

/-- `read_state_id`. The caller checked the length. -/
def readStateId (slice : ByteArray) (off : Nat) (what : String) :
    Except DeserializeError (StateID × Nat) :=
  match StateID.new (readU32 slice off).toNat with
  | .ok sid => .ok (sid, 4)
  | .error err => .error (.stateID err what)

/-- `try_read_state_id`. -/
def tryReadStateId (slice : ByteArray) (off : Nat) (what : String) :
    Except DeserializeError (StateID × Nat) := do
  if slice.size - off < 4 then throw (.bufferTooSmall what)
  readStateId slice off what

/-- `read_state_id_unchecked`. -/
def readStateIdUnchecked (slice : ByteArray) (off : Nat) : StateID × Nat :=
  (StateID.newUnchecked (readU32 slice off).toNat, 4)

/-! ### Writers (P16.4) -/

/-- `LE::write_u16`: write `n` at `off`. The caller checked the length. -/
def writeU16 (n : UInt16) (dst : ByteArray) (off : Nat) : ByteArray :=
  dst.set! off n.toUInt8 |>.set! (off + 1) (n >>> 8).toUInt8

/-- `LE::write_u32`: write `n` at `off`. The caller checked the length. -/
def writeU32 (n : UInt32) (dst : ByteArray) (off : Nat) : ByteArray :=
  dst.set! off n.toUInt8 |>.set! (off + 1) (n >>> 8).toUInt8
    |>.set! (off + 2) (n >>> 16).toUInt8 |>.set! (off + 3) (n >>> 24).toUInt8

/-- `write_label_len`: the label, its NUL, and padding to a multiple of 4. -/
def writeLabelLen (label : String) : Nat :=
  let labelLen := label.utf8ByteSize + 1
  labelLen + paddingLen labelLen

/-- `write_label`: the label then NULs up to `writeLabelLen`. -/
def writeLabel (label : String) (dst : ByteArray) (off : Nat) :
    Except SerializeError (ByteArray × Nat) := do
  let nwrite := writeLabelLen label
  if dst.size - off < nwrite then throw (.bufferTooSmall "label")
  let bytes := label.toUTF8
  let mut dst := bytes.copySlice 0 dst off bytes.size
  for i in [bytes.size:nwrite] do
    dst := dst.set! (off + i) 0
  return (dst, nwrite)

def writeEndiannessCheckLen : Nat := 4

/-- `write_endianness_check`: the `u32` `0xFEFF`. -/
def writeEndiannessCheck (dst : ByteArray) (off : Nat) :
    Except SerializeError (ByteArray × Nat) :=
  if dst.size - off < writeEndiannessCheckLen then .error (.bufferTooSmall "endianness check")
  else .ok (writeU32 0xFEFF dst off, writeEndiannessCheckLen)

def writeVersionLen : Nat := 4

/-- `write_version`. -/
def writeVersion (version : UInt32) (dst : ByteArray) (off : Nat) :
    Except SerializeError (ByteArray × Nat) :=
  if dst.size - off < writeVersionLen then .error (.bufferTooSmall "version number")
  else .ok (writeU32 version dst off, writeVersionLen)

/-- `write_pattern_id`. The caller checked the length. -/
def writePatternId (pid : PatternID) (dst : ByteArray) (off : Nat) : ByteArray × Nat :=
  (writeU32 pid.asUsize.toUInt32 dst off, 4)

/-- `write_state_id`. The caller checked the length. -/
def writeStateId (sid : StateID) (dst : ByteArray) (off : Nat) : ByteArray × Nat :=
  (writeU32 sid.asUsize.toUInt32 dst off, 4)

/-- One more than the largest 64-bit `usize`. -/
private def usizeLimit : Nat := 2 ^ 64

/-- `mul`: `a * b`, or an error if it overflows a `usize`. -/
def mul (a b : Nat) (what : String) : Except DeserializeError Nat :=
  if a * b < usizeLimit then .ok (a * b) else .error (.arithmeticOverflow what)

/-- `add`: `a + b`, or an error if it overflows a `usize`. -/
def add (a b : Nat) (what : String) : Except DeserializeError Nat :=
  if a + b < usizeLimit then .ok (a + b) else .error (.arithmeticOverflow what)

/-- `shl`: Rust's `checked_shl` fails only when the amount is at least the bit width; the
bits shifted out are dropped. -/
def shl (a b : Nat) (what : String) : Except DeserializeError Nat :=
  if b < 64 then .ok ((a <<< b) % usizeLimit) else .error (.arithmeticOverflow what)

end Leangrep.RegexAutomata.Util.Wire
