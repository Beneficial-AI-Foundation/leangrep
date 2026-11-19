/-!
Port of `regex-automata-0.4.15/src/util/wire.rs`, the helpers that read and write the
serialised form of DFAs and their parts. Started by P15.1 with what `util/alphabet.rs` needs;
P15.2 adds the other readers and error kinds, P16.4 the other writers.

Deliberate differences from Rust:
- A reader takes the whole buffer and an offset (`slice` is `slice[off..]` in Rust) and
  returns the value with the count read, as Rust does. A writer takes the destination buffer
  and an offset and returns the updated buffer with the count written.
- Little-endian only (DECISIONS.md D-024): Lean runs on little-endian Linux, so native-endian
  reads are little-endian reads, and the `Endian` trait has one instance, which needs no
  type. A `u128` is a `Nat` below `2^128`.
- Not ported: alignment (`AlignAs`, `check_alignment`, `skip_initial_padding`,
  `alloc_aligned_buffer`, `u32s_to_*`), which a `ByteArray` does not have.
-/
namespace Leangrep.RegexAutomata.Util.Wire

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

/-- `DeserializeErrorKind`. P15.2 adds the other kinds. -/
inductive DeserializeError where
  | generic (msg : String)
  | bufferTooSmall (what : String)
  deriving BEq, Repr, Inhabited

namespace DeserializeError
def toString : DeserializeError → String
  | .generic msg => msg
  | .bufferTooSmall what => s!"buffer is too small to read {what}"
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

end Leangrep.RegexAutomata.Util.Wire
