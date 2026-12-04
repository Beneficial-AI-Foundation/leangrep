import CODE.Leangrep.RegexAutomata.Util.Look

/-!
Port of `regex-automata-0.4.15/src/util/determinize/state.rs`: a DFA state as the
determinizer builds it, an ordered set of NFA states with its match patterns and look-around
facts, kept in Rust's byte format (`state.rs:333-385`):

- byte 0: flags (bit 0 is match, bit 1 has pattern IDs, bit 2 from word, bit 3 half CRLF);
- bytes 1..5 `look_have`, bytes 5..9 `look_need`;
- if bit 1: a `u32` count of pattern IDs at 9..13, then the IDs as `u32`s;
- then the NFA state IDs as zig-zag varint deltas from the previous one (the first from 0).

The format is kept although nothing serialises it (D-024): a state's byte length is its
`memory_usage`, and the bytes are the key of the determinizer's state cache.

Deliberate differences from Rust:
- Rust re-exports the four types from `util::determinize`, so they live in the
  `Util.Determinize` namespace (D-021). The three builders stay three types over the bytes.
- Rust's private `Repr` and `ReprVec` are namespaces of functions over the `ByteArray`:
  `ReprSlice` (a `Repr` namespace would clash with Lean's `Repr` class) and `ReprVec`, which
  return the updated buffer instead of writing through `&mut`.
- `iter_match_pattern_ids` and `iter_nfa_state_ids` return arrays (as elsewhere in the port).
- `Arc<[u8]>` is a `ByteArray`: Lean shares it by reference counting. `BEq` and `Hashable`
  are those of the bytes; `Ord` is not ported (nothing orders states).
- `StateBuilderEmpty.capacity` is the length of the buffer, which a `ByteArray` exposes in
  place of Rust's capacity (D-024's approximation of `determinize_size_limit`).
- Not ported: the `Debug` impls (Rust uses them only in trace logs).
- Integers are little-endian (D-024); `i32` is `Int32`.
-/
namespace Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexAutomata (PatternID StateID)
open RegexSyntax.Hir (LookSet)

/-! ## Varints -/

/-- `write_varu32`: LEB128, seven bits a byte, low bits first. -/
def writeVaru32 (data : ByteArray) (n : UInt32) : ByteArray := Id.run do
  let mut data := data
  let mut n := n
  while n >= 0x80 do
    data := data.push (n.toUInt8 ||| 0x80)
    n := n >>> 7
  return data.push n.toUInt8

/-- `read_varu32`: the value at `off` and the count of bytes read; `(0, 0)` if the input ends
inside the varint. -/
def readVaru32 (data : ByteArray) (off : Nat) : UInt32 × Nat := Id.run do
  let mut n : UInt32 := 0
  let mut shift : UInt32 := 0
  for i in [off:data.size] do
    let b := data[i]!
    if b < 0x80 then
      return (n ||| (b.toUInt32 <<< shift), i + 1 - off)
    n := n ||| ((b.toUInt32 &&& 0x7F) <<< shift)
    shift := shift + 7
  return (0, 0)

/-- `write_vari32`: zig-zag encoding, then `write_varu32`. -/
def writeVari32 (data : ByteArray) (n : Int32) : ByteArray :=
  let un := n.toUInt32 <<< 1
  writeVaru32 data (if n < 0 then ~~~un else un)

/-- `read_vari32`. -/
def readVari32 (data : ByteArray) (off : Nat) : Int32 × Nat :=
  let (un, i) := readVaru32 data off
  let n := (un >>> 1).toInt32
  (if un &&& 1 != 0 then ~~~n else n, i)

/-- `write_u32`: append `n` as four little-endian bytes. -/
def writeU32 (dst : ByteArray) (n : UInt32) : ByteArray :=
  dst.push n.toUInt8 |>.push (n >>> 8).toUInt8 |>.push (n >>> 16).toUInt8
    |>.push (n >>> 24).toUInt8

/-! ## Reading the format (Rust's `Repr`) -/

namespace ReprSlice

def isMatch (r : ByteArray) : Bool := r[0]! &&& 1 != 0
def hasPatternIds (r : ByteArray) : Bool := r[0]! &&& 2 != 0
def isFromWord (r : ByteArray) : Bool := r[0]! &&& 4 != 0
def isHalfCrlf (r : ByteArray) : Bool := r[0]! &&& 8 != 0
def lookHave (r : ByteArray) : LookSet := LookSet.readRepr r 1
def lookNeed (r : ByteArray) : LookSet := LookSet.readRepr r 5

def encodedPatternLen (r : ByteArray) : Nat :=
  if !hasPatternIds r then 0 else (Wire.readU32 r 9).toNat

def patternOffsetEnd (r : ByteArray) : Nat :=
  let encoded := encodedPatternLen r
  if encoded == 0 then 9 else encoded * 4 + 13

def matchLen (r : ByteArray) : Nat :=
  if !isMatch r then 0 else if !hasPatternIds r then 1 else encodedPatternLen r

def matchPattern (r : ByteArray) (index : Nat) : PatternID :=
  if !hasPatternIds r then PatternID.ZERO
  else (Wire.readPatternIdUnchecked r (13 + index * 4)).1

def iterMatchPatternIds (r : ByteArray) : Array PatternID := Id.run do
  if !isMatch r then return #[]
  if !hasPatternIds r then return #[PatternID.ZERO]
  let mut pids := #[]
  let mut off := 13
  while off < patternOffsetEnd r do
    pids := pids.push (PatternID.newUnchecked (Wire.readU32 r off).toNat)
    off := off + 4
  return pids

def matchPatternIds (r : ByteArray) : Option (Array PatternID) :=
  if !isMatch r then none else some (iterMatchPatternIds r)

def iterNfaStateIds (r : ByteArray) : Array StateID := Id.run do
  let mut sids := #[]
  let mut off := patternOffsetEnd r
  let mut prev : Int32 := 0
  while off < r.size do
    let (delta, nr) := readVari32 r off
    -- a truncated varint (the builder never writes one): Rust loops forever, this stops
    if nr == 0 then break
    off := off + nr
    let sid := prev + delta
    prev := sid
    sids := sids.push (StateID.newUnchecked sid.toNatClampNeg)
  return sids

end ReprSlice

/-! ## Writing the format (Rust's `ReprVec`) -/

namespace ReprVec

def setIsMatch (r : ByteArray) : ByteArray := r.set! 0 (r[0]! ||| 1)
def setHasPatternIds (r : ByteArray) : ByteArray := r.set! 0 (r[0]! ||| 2)
def setIsFromWord (r : ByteArray) : ByteArray := r.set! 0 (r[0]! ||| 4)
def setIsHalfCrlf (r : ByteArray) : ByteArray := r.set! 0 (r[0]! ||| 8)

def setLookHave (r : ByteArray) (set : LookSet → LookSet) : ByteArray :=
  (set (ReprSlice.lookHave r)).writeRepr r 1

def setLookNeed (r : ByteArray) (set : LookSet → LookSet) : ByteArray :=
  (set (ReprSlice.lookNeed r)).writeRepr r 5

/-- `add_match_pattern_id`. Pattern 0 alone sets only the match bit; any other pattern
switches to an explicit list (with a count slot), writing 0 first if it was already there. -/
def addMatchPatternId (r : ByteArray) (pid : PatternID) : ByteArray := Id.run do
  let mut r := r
  if !ReprSlice.hasPatternIds r then
    if pid == PatternID.ZERO then
      return setIsMatch r
    r := writeU32 r 0
    r := setHasPatternIds r
    if ReprSlice.isMatch r then
      r := writeU32 r 0
    else
      r := setIsMatch r
  return writeU32 r pid.asU32

/-- `close_match_pattern_ids`: write the count of pattern IDs at 9..13. -/
def closeMatchPatternIds (r : ByteArray) : ByteArray := Id.run do
  if !ReprSlice.hasPatternIds r then return r
  let count := ((r.size - 13) / 4).toUInt32
  let mut r := r
  for i in [0:4] do
    r := r.set! (9 + i) (count >>> (8 * i).toUInt32).toUInt8
  return r

/-- `add_nfa_state_id`: append the delta from `prev`; returns the buffer and the new `prev`. -/
def addNfaStateId (r : ByteArray) (prev sid : StateID) : ByteArray × StateID :=
  let delta := sid.asU32.toInt32 - prev.asU32.toInt32
  (writeVari32 r delta, sid)

end ReprVec

/-! ## The four types -/

/-- A finished DFA state, as bytes. Two states are equal when their bytes are. -/
structure State where
  bytes : ByteArray

instance : BEq State := ⟨fun a b => a.bytes.data == b.bytes.data⟩
instance : Hashable State := ⟨fun s => hash s.bytes.data⟩
instance : Inhabited State := ⟨⟨.empty⟩⟩

/-- A builder with no bytes yet. -/
structure StateBuilderEmpty where
  bytes : ByteArray := .empty

/-- A builder taking match pattern IDs and flags. -/
structure StateBuilderMatches where
  bytes : ByteArray

/-- A builder taking NFA state IDs. -/
structure StateBuilderNFA where
  repr : ByteArray
  prevNfaStateId : StateID

namespace StateBuilderEmpty

def new : StateBuilderEmpty := {}

def intoMatches (self : StateBuilderEmpty) : StateBuilderMatches :=
  ⟨self.bytes ++ ByteArray.mk (Array.replicate 9 0)⟩

def clear (_self : StateBuilderEmpty) : StateBuilderEmpty := {}

def capacity (self : StateBuilderEmpty) : Nat := self.bytes.size

end StateBuilderEmpty

namespace StateBuilderMatches

def intoNfa (self : StateBuilderMatches) : StateBuilderNFA :=
  { repr := ReprVec.closeMatchPatternIds self.bytes, prevNfaStateId := StateID.ZERO }

def setIsFromWord (self : StateBuilderMatches) : StateBuilderMatches :=
  ⟨ReprVec.setIsFromWord self.bytes⟩

def setIsHalfCrlf (self : StateBuilderMatches) : StateBuilderMatches :=
  ⟨ReprVec.setIsHalfCrlf self.bytes⟩

def lookHave (self : StateBuilderMatches) : LookSet := ReprSlice.lookHave self.bytes

def setLookHave (self : StateBuilderMatches) (set : LookSet → LookSet) : StateBuilderMatches :=
  ⟨ReprVec.setLookHave self.bytes set⟩

def addMatchPatternId (self : StateBuilderMatches) (pid : PatternID) : StateBuilderMatches :=
  ⟨ReprVec.addMatchPatternId self.bytes pid⟩

end StateBuilderMatches

namespace StateBuilderNFA

def toState (self : StateBuilderNFA) : State := ⟨self.repr⟩

def clear (self : StateBuilderNFA) : StateBuilderEmpty := StateBuilderEmpty.clear ⟨self.repr⟩

def lookNeed (self : StateBuilderNFA) : LookSet := ReprSlice.lookNeed self.repr

def setLookHave (self : StateBuilderNFA) (set : LookSet → LookSet) : StateBuilderNFA :=
  { self with repr := ReprVec.setLookHave self.repr set }

def setLookNeed (self : StateBuilderNFA) (set : LookSet → LookSet) : StateBuilderNFA :=
  { self with repr := ReprVec.setLookNeed self.repr set }

def addNfaStateId (self : StateBuilderNFA) (sid : StateID) : StateBuilderNFA :=
  let (repr, prev) := ReprVec.addNfaStateId self.repr self.prevNfaStateId sid
  { repr, prevNfaStateId := prev }

def asBytes (self : StateBuilderNFA) : ByteArray := self.repr

end StateBuilderNFA

namespace State

def dead : State := StateBuilderEmpty.new.intoMatches.intoNfa.toState

def isMatch (self : State) : Bool := ReprSlice.isMatch self.bytes
def isFromWord (self : State) : Bool := ReprSlice.isFromWord self.bytes
def isHalfCrlf (self : State) : Bool := ReprSlice.isHalfCrlf self.bytes
def lookHave (self : State) : LookSet := ReprSlice.lookHave self.bytes
def lookNeed (self : State) : LookSet := ReprSlice.lookNeed self.bytes
def matchLen (self : State) : Nat := ReprSlice.matchLen self.bytes
def matchPattern (self : State) (index : Nat) : PatternID :=
  ReprSlice.matchPattern self.bytes index
def matchPatternIds (self : State) : Option (Array PatternID) :=
  ReprSlice.matchPatternIds self.bytes
def iterMatchPatternIds (self : State) : Array PatternID :=
  ReprSlice.iterMatchPatternIds self.bytes
def iterNfaStateIds (self : State) : Array StateID := ReprSlice.iterNfaStateIds self.bytes
def memoryUsage (self : State) : Nat := self.bytes.size

end State

end Leangrep.RegexAutomata.Util.Determinize
