import CODE.Leangrep.RegexSyntax.Unicode
import CODE.Leangrep.RegexAutomata.Util.Search
import CODE.Leangrep.RegexAutomata.Util.Wire

/-!
Port of `regex-automata-0.4.15/src/util/alphabet.rs`: the alphabet of a DFA. `Unit` is a byte
(or byte class) or the end-of-input sentinel; `ByteClasses` maps each byte to its equivalence
class; `ByteClassSet` collects the class boundaries while an NFA is built; `ByteSet` is a set
of bytes. The namespace is the module's (`Util.Alphabet.Unit`), which also keeps `Unit` apart
from Lean's.

Deliberate differences from Rust:
- `Unit` is an inductive whose constructors are Rust's `Unit::u8` and `Unit::eoi` (D-021).
  `eoi` does not assert that its sentinel is at most 256: every caller passes an alphabet
  length less one, which is at most 256.
- Iterators are arrays (`iter`, `representatives`, `elements`, `elementRanges`, `ByteSet.iter`,
  `ByteSet.iterRanges`). `representatives` takes its range as Rust's iterator stores it: the
  first byte and the byte after the last, if any (`..` is `(0, none)`, `a..=b` is
  `(a, some (b + 1))`, `(Excluded(255), Unbounded)` is `(256, none)`).
- `ByteSet` is four `UInt64` words instead of two `u128`s (Lean has no `u128`): bit `b % 64` of
  word `b / 64` is byte `b`, so Rust's low bucket is `w0` and `w1`. Until P18.5b it was one `Nat`
  of 256 bits, a big number at run time. `toNat` is that number, and each operation is proved to
  be the operation it was on it (`LeangrepProofs/RegexAutomata/Util/Alphabet.lean`). `remove`
  clears the bit without testing it first. `fromBytes` keeps Rust's quirk (D-024): it reads both
  buckets from the same offset, so the high half of the set read back equals its low half.
- `fromBytes` and `writeTo` take a buffer and an offset (`Util/Wire.lean`). `ByteSet.writeTo`
  writes little-endian only (D-024), so it has no `Endian` parameter.
- `is_word_byte` is regex-syntax's `isWordByte`; `DebugByte` is `debugByte` (`Util/Search.lean`).
- Not ported: `BitSet`'s `Debug` (no use).
-/
namespace Leangrep.RegexAutomata.Util.Alphabet
open Wire

/-- A unit of haystack for a DFA: a byte (or the byte class standing for it), or the
end-of-input sentinel, whose value is the number of byte classes. -/
inductive Unit where
  | u8 (byte : UInt8)
  | eoi (sentinel : UInt16)
  deriving BEq, Ord, Repr, Inhabited

namespace Unit

def asU8 : Unit → Option UInt8
  | .u8 b => some b
  | .eoi _ => none

def asEoi : Unit → Option UInt16
  | .u8 _ => none
  | .eoi s => some s

def asUsize : Unit → Nat
  | .u8 b => b.toNat
  | .eoi s => s.toNat

def isByte (self : Unit) (byte : UInt8) : Bool := self.asU8 == some byte
def isEoi (self : Unit) : Bool := self.asEoi.isSome
def isWordByte (self : Unit) : Bool := self.asU8.any RegexSyntax.isWordByte

/-- Rust's `Debug`. -/
def toDebug : Unit → String
  | .u8 b => debugByte b
  | .eoi _ => "EOI"

end Unit

/-- `ByteClasses([u8; 256])`: the equivalence class of each byte. -/
structure ByteClasses where
  classes : ByteArray

namespace ByteClasses

def empty : ByteClasses := ⟨ByteArray.mk (Array.replicate 256 0)⟩

instance : Inhabited ByteClasses := ⟨empty⟩
instance : BEq ByteClasses := ⟨fun a b => a.classes.data == b.classes.data⟩

def set (self : ByteClasses) (byte cls : UInt8) : ByteClasses :=
  ⟨self.classes.set! byte.toNat cls⟩

@[inline]
def get (self : ByteClasses) (byte : UInt8) : UInt8 := self.classes[byte.toNat]!

def singletons : ByteClasses := ⟨ByteArray.mk (Array.ofFn fun (i : Fin 256) => i.val.toUInt8)⟩

/-- The number of classes, the end-of-input class included. -/
def alphabetLen (self : ByteClasses) : Nat := (self.get 255).toNat + 1 + 1

/-- `from_bytes`: the map in `slice[off..off+256]`, and the count read. -/
def fromBytes (slice : ByteArray) (off : Nat) : Except DeserializeError (ByteClasses × Nat) := do
  checkSliceLen slice off 256 "byte class map"
  let classes : ByteClasses := ⟨slice.extract off (off + 256)⟩
  -- Rust checks each byte without `iter`, which relies on `alphabet_len`.
  if classes.classes.data.any (·.toNat ≥ classes.alphabetLen) then
    throw (.generic "found equivalence class greater than alphabet len")
  return (classes, 256)

def writeToLen (_ : ByteClasses) : Nat := 256

/-- `write_to`: the 256 classes at `dst[off..]`, and the count written. -/
def writeTo (self : ByteClasses) (dst : ByteArray) (off : Nat) :
    Except SerializeError (ByteArray × Nat) :=
  let nwrite := self.writeToLen
  if dst.size - off < nwrite then .error (.bufferTooSmall "byte class map")
  else .ok (self.classes.copySlice 0 dst off 256, nwrite)

def getByUnit (self : ByteClasses) : Unit → Nat
  | .u8 b => (self.get b).toNat
  | .eoi s => s.toNat

def eoi (self : ByteClasses) : Unit := .eoi (self.alphabetLen - 1).toUInt16

/-- The base-2 exponent of the smallest power of two at least `alphabetLen` (which is at
least 2). -/
def stride2 (self : ByteClasses) : Nat := Nat.log2 (self.alphabetLen - 1) + 1

def isSingleton (self : ByteClasses) : Bool := self.alphabetLen == 257

/-- Every class, the end-of-input class last. -/
def iter (self : ByteClasses) : Array Unit :=
  (Array.range (self.alphabetLen - 1)).map (fun i => Unit.u8 i.toUInt8) |>.push self.eoi

/-- One byte from each class met in `[curByte, endByte)`, the first of each run; and the
end-of-input class when the range has no end. -/
def representatives (self : ByteClasses) (curByte : Nat := 0) (endByte : Option Nat := none) :
    Array Unit := Id.run do
  let mut out := #[]
  let mut lastClass : Option UInt8 := none
  for b in [curByte:endByte.getD 256] do
    let cls := self.get b.toUInt8
    if lastClass != some cls then
      lastClass := some cls
      out := out.push (.u8 b.toUInt8)
  if endByte.isNone then out := out.push self.eoi
  return out

/-- The bytes of `cls`, or `eoi 256` for the end-of-input class. -/
def elements (self : ByteClasses) (cls : Unit) : Array Unit := Id.run do
  let mut out := #[]
  for b in [0:256] do
    if cls.isByte (self.get b.toUInt8) then out := out.push (.u8 b.toUInt8)
  if cls.isEoi then out := out.push (.eoi 256)
  return out

/-- The elements of `cls` as maximal contiguous ranges; the end-of-input element is a range
of its own. -/
def elementRanges (self : ByteClasses) (cls : Unit) : Array (Unit × Unit) := Id.run do
  let mut out := #[]
  let mut range : Option (Unit × Unit) := none
  for element in self.elements cls do
    match range with
    | none => range := some (element, element)
    | some (start, end_) =>
      if end_.asUsize + 1 != element.asUsize || element.isEoi then
        out := out.push (start, end_)
        range := some (element, element)
      else range := some (start, element)
  if let some r := range then out := out.push r
  return out

/-- Rust's `Debug`. -/
def toDebug (self : ByteClasses) : String :=
  if self.isSingleton then "ByteClasses({singletons})"
  else
    let entries := self.iter.map fun cls =>
      let ranges := self.elementRanges cls |>.map fun (start, end_) =>
        if start == end_ then start.toDebug else s!"{start.toDebug}-{end_.toDebug}"
      s!"{cls.asUsize} => [{String.join ranges.toList}]"
    s!"ByteClasses({", ".intercalate entries.toList})"

end ByteClasses

/-- A set of bytes in four machine words: bit `b % 64` of word `b / 64` is byte `b`. -/
structure ByteSet where
  w0 : UInt64 := 0
  w1 : UInt64 := 0
  w2 : UInt64 := 0
  w3 : UInt64 := 0
  deriving BEq, Repr, Inhabited

namespace ByteSet

def empty : ByteSet := {}

/-- The set as one number of 256 bits, bit `b` being byte `b`: the representation until P18.5b,
and the one the theorems about this type are stated in. `writeTo` reads it. -/
def toNat (self : ByteSet) : Nat :=
  self.w0.toNat ||| (self.w1.toNat <<< 64) ||| (self.w2.toNat <<< 128) ||| (self.w3.toNat <<< 192)

/-- The set whose members are the bits of `n` below 256. `fromBytes` builds its result with it. -/
def ofNat (n : Nat) : ByteSet :=
  ⟨n.toUInt64, (n >>> 64).toUInt64, (n >>> 128).toUInt64, (n >>> 192).toUInt64⟩

def add (self : ByteSet) (byte : UInt8) : ByteSet :=
  let m : UInt64 := 1 <<< (byte &&& 63).toUInt64
  if byte < 64 then { self with w0 := self.w0 ||| m }
  else if byte < 128 then { self with w1 := self.w1 ||| m }
  else if byte < 192 then { self with w2 := self.w2 ||| m }
  else { self with w3 := self.w3 ||| m }

def contains (self : ByteSet) (byte : UInt8) : Bool :=
  let w := if byte < 64 then self.w0 else if byte < 128 then self.w1
    else if byte < 192 then self.w2 else self.w3
  (w >>> (byte &&& 63).toUInt64) &&& 1 != 0

def remove (self : ByteSet) (byte : UInt8) : ByteSet :=
  let m : UInt64 := ~~~((1 : UInt64) <<< (byte &&& 63).toUInt64)
  if byte < 64 then { self with w0 := self.w0 &&& m }
  else if byte < 128 then { self with w1 := self.w1 &&& m }
  else if byte < 192 then { self with w2 := self.w2 &&& m }
  else { self with w3 := self.w3 &&& m }

def containsRange (self : ByteSet) (start end_ : UInt8) : Bool :=
  (List.range' start.toNat (end_.toNat + 1 - start.toNat)).all (self.contains ·.toUInt8)

/-- The members, in increasing order. -/
def iter (self : ByteSet) : Array UInt8 :=
  (Array.range 256).filterMap fun b => if self.contains b.toUInt8 then some b.toUInt8 else none

/-- The maximal runs of members, as inclusive ranges, in increasing order. -/
def iterRanges (self : ByteSet) : Array (UInt8 × UInt8) := Id.run do
  let mut out := #[]
  let mut b := 0
  while b ≤ 255 do
    let start := b
    b := b + 1
    if self.contains start.toUInt8 then
      let mut end_ := start
      while b ≤ 255 && self.contains b.toUInt8 do
        end_ := b
        b := b + 1
      out := out.push (start.toUInt8, end_.toUInt8)
  return out

@[inline]
def isEmpty (self : ByteSet) : Bool := (self.w0 ||| self.w1 ||| self.w2 ||| self.w3) == 0

/-- `from_bytes`. Reads both buckets at `off`, as Rust does (D-024). -/
def fromBytes (slice : ByteArray) (off : Nat) : Except DeserializeError (ByteSet × Nat) := do
  checkSliceLen slice off 32 "byte set"
  let (low, nr1) ← tryReadU128 slice off "byte set low bucket"
  let (high, nr2) ← tryReadU128 slice off "byte set high bucket"
  return (ofNat (low ||| (high <<< 128)), nr1 + nr2)

def writeToLen (_ : ByteSet) : Nat := 32

/-- `write_to::<LE>`: the low bucket then the high bucket at `dst[off..]`. -/
def writeTo (self : ByteSet) (dst : ByteArray) (off : Nat) :
    Except SerializeError (ByteArray × Nat) :=
  if dst.size - off < self.writeToLen then .error (.bufferTooSmall "byte set")
  else
    let dst := writeU128 (self.toNat % (1 <<< 128)) dst off
    .ok (writeU128 (self.toNat >>> 128) dst (off + 16), 32)

end ByteSet

/-- An approximation of the byte classes of an NFA: byte `b` is in the set when `b` and
`b + 1` may be in different classes. -/
structure ByteClassSet where
  set : ByteSet := {}
  deriving BEq, Repr, Inhabited

namespace ByteClassSet

def empty : ByteClassSet := {}

/-- The bytes `start..=end_` can be told apart from those outside. -/
def setRange (self : ByteClassSet) (start end_ : UInt8) : ByteClassSet :=
  let s := if start > 0 then self.set.add (start - 1) else self.set
  ⟨s.add end_⟩

def addSet (self : ByteClassSet) (set : ByteSet) : ByteClassSet :=
  set.iterRanges.foldl (fun acc (s, e) => acc.setRange s e) self

def byteClasses (self : ByteClassSet) : ByteClasses := Id.run do
  let mut classes := ByteClasses.empty
  let mut cls : UInt8 := 0
  for b in [0:256] do
    classes := classes.set b.toUInt8 cls
    if b < 255 && self.set.contains b.toUInt8 then cls := cls + 1
  return classes

end ByteClassSet

end Leangrep.RegexAutomata.Util.Alphabet
