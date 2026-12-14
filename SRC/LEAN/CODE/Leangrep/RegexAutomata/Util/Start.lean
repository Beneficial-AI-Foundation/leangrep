import CODE.Leangrep.RegexAutomata.Util.Look
import CODE.Leangrep.RegexAutomata.Util.Search
import CODE.Leangrep.RegexAutomata.Util.Wire

/-!
Port of `regex-automata-0.4.15/src/util/start.rs`: how a DFA picks its start state. The byte
just before the search (after it, in reverse) falls into one of six `Start` configurations
through a `StartByteMap`; `Config` carries that byte and the anchored mode.

Deliberate differences from Rust:
- `Config`'s fields are `lookBehind` and `anchored`, so Rust's by-value setters
  `look_behind` and `anchored` are `setLookBehind` and `setAnchored`.
- `StartByteMap.fromBytes` takes a buffer and an offset (`Util/Wire.lean`). `write_to`
  comes with P16.4.
- Not ported: `StartByteMap`'s `Debug` (no use yet).
-/
namespace Leangrep.RegexAutomata.Util.Start
open Wire
open Look (LookMatcher)

/-- The configuration a search starts in, from the byte before it. -/
inductive Start where
  | nonWordByte
  | wordByte
  | text
  | lineLF
  | lineCR
  | customLineTerminator
  deriving BEq, Repr, Inhabited

namespace Start

def fromUsize : Nat → Option Start
  | 0 => some .nonWordByte
  | 1 => some .wordByte
  | 2 => some .text
  | 3 => some .lineLF
  | 4 => some .lineCR
  | 5 => some .customLineTerminator
  | _ => none

def len : Nat := 6

def asU8 : Start → UInt8
  | .nonWordByte => 0
  | .wordByte => 1
  | .text => 2
  | .lineLF => 3
  | .lineCR => 4
  | .customLineTerminator => 5

def asUsize (self : Start) : Nat := self.asU8.toNat

/-- Rust's derived `Debug`: the variant's name. -/
def toDebug : Start → String
  | .nonWordByte => "NonWordByte"
  | .wordByte => "WordByte"
  | .text => "Text"
  | .lineLF => "LineLF"
  | .lineCR => "LineCR"
  | .customLineTerminator => "CustomLineTerminator"

end Start

/-- The start configuration of each byte. -/
structure StartByteMap where
  map : Array Start
  deriving BEq, Repr, Inhabited

namespace StartByteMap

/-- `new`: word bytes, `\n`, `\r`, and the matcher's line terminator if it is neither. -/
def new (lookm : LookMatcher) : StartByteMap := Id.run do
  let mut map := Array.replicate 256 Start.nonWordByte
  map := map.set! '\n'.toNat .lineLF
  map := map.set! '\r'.toNat .lineCR
  map := map.set! '_'.toNat .wordByte
  for (lo, hi) in [('0', '9'), ('A', 'Z'), ('a', 'z')] do
    for b in [lo.toNat:hi.toNat + 1] do
      map := map.set! b .wordByte
  let lineterm := lookm.getLineTerminator
  if lineterm != '\r'.toUInt8 && lineterm != '\n'.toUInt8 then
    map := map.set! lineterm.toNat .customLineTerminator
  return { map }

def get (self : StartByteMap) (byte : UInt8) : Start := self.map[byte.toNat]!

/-- `from_bytes`: 256 configurations at `off`. -/
def fromBytes (slice : ByteArray) (off : Nat) : Except DeserializeError (StartByteMap × Nat) := do
  checkSliceLen slice off 256 "start byte map"
  let mut map := #[]
  for i in [0:256] do
    let some start := Start.fromUsize slice[off + i]!.toNat
      | throw (.generic "found invalid starting configuration")
    map := map.push start
  return ({ map }, 256)

def writeToLen (_ : StartByteMap) : Nat := 256

/-- `write_to`: each byte's configuration as one byte. -/
def writeTo (self : StartByteMap) (dst : ByteArray) (off : Nat) :
    Except SerializeError (ByteArray × Nat) := Id.run do
  if dst.size - off < self.writeToLen then return .error (.bufferTooSmall "start byte map")
  let mut dst := dst
  for i in [0:256] do
    dst := dst.set! (off + i) self.map[i]!.asU8
  return .ok (dst, self.writeToLen)

end StartByteMap

/-- The parameters that pick a start state: the look-behind byte and the anchored mode. -/
structure Config where
  lookBehind : Option UInt8 := none
  anchored : Anchored := .no
  deriving BEq, Repr, Inhabited

namespace Config

def new : Config := {}

/-- `from_input_forward`: the byte just before the search, if any. -/
@[inline]
def fromInputForward (input : Input) : Config :=
  let lookBehind :=
    if input.start == input.haystackStart then none else input.haystack[input.start - 1]?
  { lookBehind, anchored := input.getAnchored }

/-- `from_input_reverse`: the byte just after the search, if any. -/
def fromInputReverse (input : Input) : Config :=
  { lookBehind := if input.end < input.haystackEnd then input.haystack[input.end]? else none,
    anchored := input.getAnchored }

def setLookBehind (self : Config) (byte : Option UInt8) : Config := { self with lookBehind := byte }
def setAnchored (self : Config) (mode : Anchored) : Config := { self with anchored := mode }
def getLookBehind (self : Config) : Option UInt8 := self.lookBehind
def getAnchored (self : Config) : Anchored := self.anchored

end Config

end Leangrep.RegexAutomata.Util.Start
