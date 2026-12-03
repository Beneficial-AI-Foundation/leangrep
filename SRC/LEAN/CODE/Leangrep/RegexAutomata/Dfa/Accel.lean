import CODE.Leangrep.Memchr
import CODE.Leangrep.RegexAutomata.Util.Wire

/-!
Port of `regex-automata-0.4.15/src/dfa/accel.rs:93-127`: the two searches an accelerated
state runs, for one to three needle bytes, over `Leangrep/Memchr.lean`.

P16.2: the dense DFA's accelerator table, `Accels` (`:127-330`), and the building half of
`Accel` (`:420-500`).

Deliberate differences from Rust:
- An `Accel` is its needles (a `ByteArray` of one to three bytes); Rust's eight-byte array
  (the length, the needles, zero padding) is written out only by `Accels.add`.
- `Accels` is the owned form only, its `u32`s in an `Array` (Rust: `Vec<AccelTy>`), each
  read as four little-endian bytes (D-024). P16.4 added `write_to`; its reader, `validate`
  and `Debug` are not ported (nothing reads a dense DFA, D-024).
-/
namespace Leangrep.RegexAutomata.Dfa.Accel
open Leangrep.Memchr
open Leangrep.RegexAutomata.Util.Wire

/-- `ACCEL_CAP`: the bytes an accelerator takes in the table. -/
def ACCEL_CAP : Nat := 8

/-- `Accels`: the number of accelerators, then two `u32`s per accelerator (its length byte,
up to three needles, zero padding). -/
structure Accels where
  accels : Array UInt32 := #[0]
  deriving Inhabited, BEq

namespace Accels

def empty : Accels := {}

private def le (b0 b1 b2 b3 : UInt8) : UInt32 :=
  b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)

/-- `add`: append an accelerator (`as_accel_tys`) and bump the count. -/
def add (self : Accels) (needles : ByteArray) : Accels :=
  let b (i : Nat) : UInt8 := needles[i]?.getD 0
  let first := le needles.size.toUInt8 (b 0) (b 1) (b 2)
  let accels := self.accels.push first |>.push 0
  { accels := accels.set! 0 (accels[0]! + 1) }

def len (self : Accels) : Nat := self.accels[0]!.toNat

/-- `as_bytes`: the `u32`s as little-endian bytes. -/
def asBytes (self : Accels) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (self.accels.size * 4)
  for w in self.accels do
    out := out.push w.toUInt8 |>.push (w >>> 8).toUInt8 |>.push (w >>> 16).toUInt8
      |>.push (w >>> 24).toUInt8
  return out

def memoryUsage (self : Accels) : Nat := self.accels.size * 4

def writeToLen (self : Accels) : Nat := self.accels.size * 4

/-- `write_to`: the count then the accelerators; both are `asBytes`, little-endian. -/
def writeTo (self : Accels) (dst : ByteArray) (off : Nat) :
    Except SerializeError (ByteArray × Nat) :=
  let nwrite := self.writeToLen
  if dst.size - off < nwrite then .error (.bufferTooSmall "accelerators")
  else .ok (self.asBytes.copySlice 0 dst off nwrite, nwrite)

/-- `needles`: the needles of accelerator `i`. -/
def needles (self : Accels) (i : Nat) : ByteArray :=
  if i ≥ self.len then panic! s!"invalid accelerator index {i}" -- unreachable: callers pass the index of an accelerated state
  else
    let w := self.accels[1 + 2 * i]!
    let bytes := ByteArray.mk #[(w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8]
    bytes.extract 0 w.toUInt8.toNat

end Accels

/-- `find_fwd`: the first offset at or after `at` holding one of the needles. -/
def findFwd (needles haystack : ByteArray) («at» : Nat) : Option Nat :=
  match needles.size with
  | 1 => memchr needles[0]! haystack «at»
  | 2 => memchr2 needles[0]! needles[1]! haystack «at»
  | 3 => memchr3 needles[0]! needles[1]! needles[2]! haystack «at»
  | n => panic! s!"invalid needles length: {n}" -- unreachable: an accelerator holds 1 to 3 bytes (`try_state` checks)

/-- `find_rev`: the last offset in `haystack[lo, at)` holding one of the needles. Rust's
`find_rev` always searches from 0; `lo` (default 0) is the search span's start, so a window
search never reads below it (P12R.3). -/
def findRev (needles haystack : ByteArray) («at» : Nat) (lo : Nat := 0) : Option Nat :=
  match needles.size with
  | 1 => memrchr needles[0]! haystack lo «at»
  | 2 => memrchr2 needles[0]! needles[1]! haystack lo «at»
  | 3 => memrchr3 needles[0]! needles[1]! needles[2]! haystack lo «at»
  | n => panic! s!"invalid needles length: {n}" -- unreachable: an accelerator holds 1 to 3 bytes (`try_state` checks)

end Leangrep.RegexAutomata.Dfa.Accel
