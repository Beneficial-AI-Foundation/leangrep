import Std.Data.HashSet
import CODE.Leangrep.RegexAutomata.Util.Alphabet
import CODE.Leangrep.RegexAutomata.Util.Start
import CODE.Leangrep.RegexAutomata.Dfa.Special
import CODE.Leangrep.RegexAutomata.Dfa.Start
import CODE.Leangrep.RegexAutomata.Dfa.Dense
import CODE.Leangrep.RegexAutomata.Dfa.Automaton

/-!
Port of `regex-automata-0.4.15/src/dfa/sparse.rs`: a sparse DFA read from its serialised
bytes (`from_bytes`), its states, its start table, its `Debug` form and the methods of its
`Automaton` impl that are not searches (`:1119-1247`). P16.4: `from_dense` (with
`StartTable::from_dense_dfa`), dense's `to_sparse`, and the writers (`write_to` of the DFA,
`Transitions`, `StartTable` and `State`), little-endian only.

Deliberate differences from Rust:
- `Dense.DFA.toSparse` is defined here (Rust: `dense.rs:1762`), since this module imports
  the dense one. `new`, `always_match` and `never_match` of the sparse DFA are not ported
  (each is a dense build then `to_sparse`). `StateMut` is not a type: `fromDense`'s second
  pass writes each target at the offset `state` decodes.
- The searches are `Dfa/Search.lean`'s, over the `Automaton` instance at the end of this
  module (Rust's impl repeats the trait's default bodies).
- `fromBytes` takes a buffer and an offset (`Util/Wire.lean`). The DFA keeps a copy of the
  transition bytes and of the start table, not a borrowed slice, so `as_ref` and `to_owned`
  are not ported. A state ID is the byte offset of the state in the transition bytes, as in
  Rust; `State` holds that `ByteArray` (shared, not copied) and offsets into it.
- No prefilter: a deserialised DFA never has one (`:1071`); `set_prefilter` and
  `get_prefilter` wait for Phase 12.
- Iterators (`states`, `StartTable.iter`) are arrays, as elsewhere in the port.
- `Seen` is always the `alloc` one (a set of state IDs).
- Rust's `state` and `State`'s readers slice without a check and panic on a bad ID; here
  `get!` panics. Only `fromBytes`'s checks make an ID valid, as in Rust.
-/

namespace Leangrep.RegexAutomata.Dfa.Sparse
open Leangrep.RegexAutomata.Dfa
open Util.Wire
open Util.Alphabet (ByteClasses ByteSet)
open Util.Start (Start StartByteMap Config)

def LABEL : String := "rust-regex-automata-dfa-sparse"
def VERSION : UInt32 := 2

/-- One state, decoded. Every offset is into `bytes`, the DFA's transition bytes. -/
structure State where
  bytes : ByteArray
  id : StateID
  isMatch : Bool
  ntrans : Nat
  /-- `ntrans` pairs of bytes, an inclusive range each; the last is the EOI transition's. -/
  inputRanges : Nat
  /-- `ntrans` state IDs (Rust's `next`; the name is taken by the method). -/
  nextOff : Nat
  patternIds : Nat
  patternIdsLen : Nat
  accel : Nat
  accelLen : Nat

namespace State

/-- `range`: the input range of transition `i`. -/
def range (self : State) (i : Nat) : UInt8 × UInt8 :=
  (self.bytes[self.inputRanges + i * 2]!, self.bytes[self.inputRanges + i * 2 + 1]!)

/-- `next_at`: the target of transition `i`. -/
def nextAt (self : State) (i : Nat) : StateID :=
  (readStateIdUnchecked self.bytes (self.nextOff + i * 4)).1

/-- `next`: the state after `input` (a byte class), by a linear scan of the ranges. -/
def next (self : State) (input : UInt8) : StateID := Id.run do
  for i in [0:self.ntrans - 1] do
    let (start, «end») := self.range i
    if start ≤ input && input ≤ «end» then return self.nextAt i
  return DEAD

/-- `next_eoi`: the last transition. -/
def nextEoi (self : State) : StateID := self.nextAt (self.ntrans - 1)

/-- `pattern_id`. -/
def patternId (self : State) (matchIndex : Nat) : PatternID :=
  (readPatternIdUnchecked self.bytes (self.patternIds + matchIndex * 4)).1

/-- `pattern_len`. -/
def patternLen (self : State) : Nat := self.patternIdsLen / 4

/-- `accelerator`: up to three bytes. -/
def accelerator (self : State) : ByteArray :=
  self.bytes.extract self.accel (self.accel + self.accelLen)

/-- `write_to_len`: the size of the state in the transition bytes. -/
def writeToLen (self : State) : Nat :=
  2 + self.ntrans * 2 + self.ntrans * 4 + (1 + self.accelLen) +
    (if self.isMatch then 4 + self.patternIdsLen else 0)

/-- `write_to::<LE>`: the transition length (the match bit set), the input ranges, the
targets, the pattern IDs with their count for a match state, then the accelerator. -/
def writeTo (self : State) (dst : ByteArray) (off : Nat) :
    Except SerializeError (ByteArray × Nat) := Id.run do
  let nwrite := self.writeToLen
  if dst.size - off < nwrite then return .error (.bufferTooSmall "sparse state transitions")
  let ntrans := if self.isMatch then self.ntrans ||| 0x8000 else self.ntrans
  let mut dst := writeU16 ntrans.toUInt16 dst off
  let mut pos := off + 2
  dst := self.bytes.copySlice self.inputRanges dst pos (self.ntrans * 2)
  pos := pos + self.ntrans * 2
  for i in [0:self.ntrans] do
    (dst, _) := writeStateId (self.nextAt i) dst pos
    pos := pos + 4
  if self.isMatch then
    dst := writeU32 self.patternLen.toUInt32 dst pos
    pos := pos + 4
    for i in [0:self.patternLen] do
      (dst, _) := writePatternId (self.patternId i) dst pos
      pos := pos + 4
  dst := dst.set! pos self.accelLen.toUInt8
  dst := self.bytes.copySlice self.accel dst (pos + 1) self.accelLen
  return .ok (dst, nwrite)

/-- Rust's `Debug`: the transitions that do not go to `DEAD`. -/
def toDebug (self : State) : String := Id.run do
  let mut parts : Array String := #[]
  for i in [0:self.ntrans - 1] do
    let next := self.nextAt i
    if next == DEAD then continue
    let (start, «end») := self.range i
    parts := parts.push <|
      if start == «end» then s!"{debugByte start} => {next.asUsize}"
      else s!"{debugByte start}-{debugByte «end»} => {next.asUsize}"
  let eoi := self.nextEoi
  if eoi != DEAD then parts := parts.push s!"EOI => {eoi.asUsize}"
  return ", ".intercalate parts.toList

end State

/-- `Seen`: the IDs of the states `Transitions.validate` decoded. -/
abbrev Seen := Std.HashSet Nat

/-- The transition bytes and what is needed to read them. -/
structure Transitions where
  sparse : ByteArray
  classes : ByteClasses
  stateLen : Nat
  patternLen : Nat

namespace Transitions

/-- `from_bytes_unchecked`. -/
def fromBytesUnchecked (slice : ByteArray) (off : Nat) :
    Except DeserializeError (Transitions × Nat) := do
  let mut pos := off
  let (stateLen, nr) ← tryReadU32AsUsize slice pos "state length"
  pos := pos + nr
  let (patternLen, nr) ← tryReadU32AsUsize slice pos "pattern length"
  pos := pos + nr
  let (classes, nr) ← ByteClasses.fromBytes slice pos
  pos := pos + nr
  let (len, nr) ← tryReadU32AsUsize slice pos "sparse transitions length"
  pos := pos + nr
  checkSliceLen slice pos len "sparse states byte length"
  let sparse := slice.extract pos (pos + len)
  pos := pos + len
  return ({ sparse, classes, stateLen, patternLen }, pos - off)

/-- `state`: decode the state at `id`, without checks. -/
def state (self : Transitions) (id : StateID) : State :=
  let s := self.sparse
  let pos := id.asUsize
  let raw := (readU16 s pos).toNat
  let isMatch := raw &&& 0x8000 != 0
  let ntrans := raw &&& 0x7FFF
  let inputRanges := pos + 2
  let nextOff := inputRanges + ntrans * 2
  let pos := nextOff + ntrans * 4
  let (patternIds, patternIdsLen) :=
    if isMatch then (pos + 4, (readU32 s pos).toNat * 4) else (pos, 0)
  let accelAt := patternIds + patternIdsLen
  { bytes := s, id, isMatch, ntrans, inputRanges, nextOff, patternIds, patternIdsLen,
    accel := accelAt + 1, accelLen := s[accelAt]!.toNat }

/-- `try_state`: decode the state at `id`, checking everything about it. -/
def tryState (self : Transitions) (sp : Special) (id : StateID) :
    Except DeserializeError State := do
  let err {α} (msg : String) : Except DeserializeError α := throw (.generic msg)
  let s := self.sparse
  if id.asUsize > s.size then err "invalid caller provided sparse state ID"
  let mut pos := id.asUsize
  let (raw, _) ← tryReadU16AsUsize s pos "state transition length"
  let isMatch := raw &&& 0x8000 != 0
  let ntrans := raw &&& 0x7FFF
  pos := pos + 2
  if ntrans > 257 || ntrans == 0 then err "invalid transition length"
  if isMatch && !sp.isMatchState id then
    err "state marked as match but not in match ID range"
  else if !isMatch && sp.isMatchState id then
    err "state in match ID range but not marked as match state"
  let inputRanges := pos
  checkSliceLen s pos (ntrans * 2) "sparse byte pairs"
  for i in [0:ntrans] do
    if s[pos + 2 * i]! > s[pos + 2 * i + 1]! then err "invalid input range"
  pos := pos + ntrans * 2
  let nextOff := pos
  checkSliceLen s pos (ntrans * 4) "sparse trans state IDs"
  for i in [0:ntrans] do
    let (to, _) ← readStateId s (pos + 4 * i) "sparse state ID in try_state"
    checkSliceLen s 0 to.asUsize "invalid sparse state ID"
  pos := pos + ntrans * 4
  let mut patternIds := pos
  let mut patternIdsLen := 0
  if isMatch then
    let (npats, nr) ← tryReadU32AsUsize s pos "pattern ID length"
    pos := pos + nr
    if npats == 0 then err "state marked as a match, but pattern length is zero"
    patternIdsLen ← mul npats 4 "sparse pattern ID byte length"
    checkSliceLen s pos patternIdsLen "sparse pattern IDs"
    for i in [0:npats] do
      let _ ← readPatternId s (pos + 4 * i) "sparse pattern ID in try_state"
    patternIds := pos
    pos := pos + patternIdsLen
  if isMatch && patternIdsLen == 0 then
    err "state marked as a match, but has no pattern IDs"
  if sp.isMatchState id && patternIdsLen == 0 then
    err "state marked special as a match, but has no pattern IDs"
  if sp.isMatchState id != isMatch then
    err "whether state is a match or not is inconsistent"
  if pos ≥ s.size then err "no accelerator length"
  let accelLen := s[pos]!.toNat
  pos := pos + 1
  if accelLen > 3 then err "sparse invalid accelerator length"
  else if accelLen == 0 && sp.isAccelState id then
    err "got no accelerators in state, but in accelerator ID range"
  else if accelLen > 0 && !sp.isAccelState id then
    err "state in accelerator ID range, but has no accelerators"
  checkSliceLen s pos accelLen "sparse corrupt accelerator length"
  let state : State := { bytes := s, id, isMatch, ntrans, inputRanges, nextOff, patternIds,
                         patternIdsLen, accel := pos, accelLen }
  if sp.isQuitState (state.nextAt (state.ntrans - 1)) then
    err "state with EOI transition to quit state is illegal"
  return state

/-- `states`: every state, in order. -/
def states (self : Transitions) : Array State :=
  go DEAD.asUsize #[]
where
  go (id : Nat) (acc : Array State) : Array State :=
    if id ≥ self.sparse.size then acc
    else
      let state := self.state (StateID.newUnchecked id)
      go (id + state.writeToLen) (acc.push state)
  termination_by self.sparse.size - id
  decreasing_by unfold State.writeToLen; omega

/-- `validate`: every state decodes, every transition goes to a state, and there are
`stateLen` states. Returns the IDs of the states. -/
def validate (self : Transitions) (sp : Special) : Except DeserializeError Seen := do
  let mut verified : Seen := {}
  let mut len := 0
  let mut id := DEAD
  while id.asUsize < self.sparse.size do
    if sp.isSpecialState id then
      let isActuallySpecial := sp.isDeadState id || sp.isQuitState id || sp.isMatchState id ||
        sp.isStartState id || sp.isAccelState id
      if !isActuallySpecial then
        throw (.generic "found sparse state tagged as special but wasn't actually special")
    let state ← self.tryState sp id
    verified := verified.insert id.asUsize
    let nextId ← add id.asUsize state.writeToLen "next state ID offset"
    id ← match StateID.new nextId with
      | .ok sid => pure sid
      | .error e => throw (.stateID e "next state ID offset")
    len := len + 1
  for state in self.states do
    for i in [0:state.ntrans] do
      if !verified.contains (state.nextAt i).asUsize then
        throw (.generic "found transition that points to a non-existent state")
  if len != self.stateLen then throw (.generic "mismatching sparse state length")
  return verified

def memoryUsage (self : Transitions) : Nat := self.sparse.size

def writeToLen (self : Transitions) : Nat := 4 + 4 + self.classes.writeToLen + 4 + self.sparse.size

/-- `write_to`: the state length, the pattern length, the class map, the byte length of the
states, then each state. -/
def writeTo (self : Transitions) (dst : ByteArray) (off : Nat) :
    Except SerializeError (ByteArray × Nat) := do
  let nwrite := self.writeToLen
  if dst.size - off < nwrite then throw (.bufferTooSmall "sparse transition table")
  let dst := writeU32 self.stateLen.toUInt32 dst off
  let dst := writeU32 self.patternLen.toUInt32 dst (off + 4)
  let (dst, n) ← self.classes.writeTo dst (off + 8)
  let pos := off + 8 + n
  let dst := writeU32 self.sparse.size.toUInt32 dst pos
  let mut dst := dst
  let mut pos := pos + 4
  for state in self.states do
    let (d, n) ← state.writeTo dst pos
    dst := d
    pos := pos + n
  return (dst, nwrite)

end Transitions

/-- The start states: `stride` IDs for unanchored searches, `stride` for anchored ones, then
`stride` per pattern when there are starts for each pattern. -/
structure StartTable where
  table : ByteArray
  kind : StartKind
  startMap : StartByteMap
  stride : Nat
  patternLen : Option Nat
  universalStartUnanchored : Option StateID
  universalStartAnchored : Option StateID

namespace StartTable

/-- `from_bytes_unchecked`. -/
def fromBytesUnchecked (slice : ByteArray) (off : Nat) :
    Except DeserializeError (StartTable × Nat) := do
  let mut pos := off
  let (kind, nr) ← StartKind.fromBytes slice pos
  pos := pos + nr
  let (startMap, nr) ← StartByteMap.fromBytes slice pos
  pos := pos + nr
  let (stride, nr) ← tryReadU32AsUsize slice pos "sparse start table stride"
  pos := pos + nr
  if stride != Start.len then throw (.generic "invalid sparse starting table stride")
  let (maybePatternLen, nr) ← tryReadU32AsUsize slice pos "sparse start table patterns"
  pos := pos + nr
  let patternLen := if maybePatternLen == 0xFFFFFFFF then none else some maybePatternLen
  if patternLen.any (· > PatternID.LIMIT) then
    throw (.generic "sparse invalid number of patterns")
  let readUniversal (pos : Nat) (what : String) :
      Except DeserializeError (Option StateID × Nat) := do
    let (n, nr) ← tryReadU32 slice pos what
    if n == 0xFFFFFFFF then return (none, nr)
    match StateID.new n.toNat with
    | .ok sid => return (some sid, nr)
    | .error e => throw (.stateID e what)
  let (universalStartUnanchored, nr) ← readUniversal pos "universal unanchored start"
  pos := pos + nr
  let (universalStartAnchored, nr) ← readUniversal pos "universal anchored start"
  pos := pos + nr
  let patternTableSize ← mul stride (patternLen.getD 0) "sparse invalid pattern length"
  let startStateLen ← add (← mul 2 stride "start state stride too big") patternTableSize
    "sparse invalid 'any' pattern starts size"
  let tableBytesLen ← mul startStateLen 4 "sparse pattern table bytes length"
  checkSliceLen slice pos tableBytesLen "sparse start ID table"
  let table := slice.extract pos (pos + tableBytesLen)
  pos := pos + tableBytesLen
  return ({ table, kind, startMap, stride, patternLen, universalStartUnanchored,
            universalStartAnchored }, pos - off)

/-- `len`: the number of start IDs. -/
def len (self : StartTable) : Nat := self.table.size / 4

/-- `iter`: each start ID with its anchored mode and configuration. -/
def iter (self : StartTable) : Array (StateID × Anchored × Start) :=
  (Array.range self.len).map fun i =>
    let startType := (Start.fromUsize (i % self.stride)).getD .text
    let anchored : Anchored :=
      if i < self.stride then .no
      else if i < 2 * self.stride then .yes
      else .pattern (PatternID.newUnchecked ((i - 2 * self.stride) / self.stride))
    ((readStateIdUnchecked self.table (i * 4)).1, anchored, startType)

/-- `validate`: every start ID is a state and none is a match state. -/
def validate (self : StartTable) (sp : Special) (seen : Seen) : Except DeserializeError PUnit := do
  for (id, _, _) in self.iter do
    if !seen.contains id.asUsize then throw (.generic "found invalid starting state ID")
    if sp.isMatchState id then throw (.generic "start states cannot be match states")

/-- `start`: the start state for an anchored mode and a configuration. -/
def start (self : StartTable) (anchored : Anchored) (start : Start) :
    Except StartError StateID := do
  let startIndex := start.asUsize
  let index ← match anchored with
    | .no =>
      if !self.kind.hasUnanchored then throw (.unsupportedAnchored anchored)
      pure startIndex
    | .yes =>
      if !self.kind.hasAnchored then throw (.unsupportedAnchored anchored)
      pure (self.stride + startIndex)
    | .pattern pid =>
      let some len := self.patternLen | throw (.unsupportedAnchored anchored)
      if pid.asUsize ≥ len then return DEAD
      pure (2 * self.stride + self.stride * pid.asUsize + startIndex)
  return (readStateIdUnchecked self.table (index * 4)).1

def memoryUsage (self : StartTable) : Nat := self.table.size

/-- `from_dense_dfa`: the dense DFA's start table, each ID through `remap` (indexed by the
dense state's index). -/
def fromDenseDfa (dfa : Dense.DFA) (remap : Array StateID) : StartTable := Id.run do
  let startPatternLen := if dfa.startsForEachPattern then some dfa.patternLen else none
  let stride := Start.len
  let mut table := ByteArray.mk (Array.replicate ((stride * startPatternLen.getD 0 + stride * 2) * 4) 0)
  let re (id : StateID) := remap[dfa.toIndex id]!
  -- `new`, then `set_start` for each start state: the dense table's order is the same.
  let mut i := 0
  for (oldId, _, _) in dfa.starts do
    table := (writeStateId (re oldId) table (i * 4)).1
    i := i + 1
  return { table, kind := dfa.startKind, startMap := dfa.st.startMap, stride,
           patternLen := startPatternLen,
           universalStartUnanchored := (dfa.universalStartState .no).map re,
           universalStartAnchored := (dfa.universalStartState .yes).map re }

def writeToLen (self : StartTable) : Nat :=
  self.kind.writeToLen + self.startMap.writeToLen + 4 * 4 + self.table.size

/-- `write_to`: as the dense start table's, the IDs from `iter`. -/
def writeTo (self : StartTable) (dst : ByteArray) (off : Nat) :
    Except SerializeError (ByteArray × Nat) := do
  let nwrite := self.writeToLen
  if dst.size - off < nwrite then throw (.bufferTooSmall "sparse starting table ids")
  let (dst, n) ← self.kind.writeTo dst off
  let mut pos := off + n
  let (dst, n) ← self.startMap.writeTo dst pos
  pos := pos + n
  let opt (id : Option StateID) : UInt32 := id.elim 0xFFFFFFFF (·.asUsize.toUInt32)
  let mut dst := writeU32 self.stride.toUInt32 dst pos
  dst := writeU32 (self.patternLen.elim 0xFFFFFFFF (·.toUInt32)) dst (pos + 4)
  dst := writeU32 (opt self.universalStartUnanchored) dst (pos + 8)
  dst := writeU32 (opt self.universalStartAnchored) dst (pos + 12)
  pos := pos + 16
  for (sid, _, _) in self.iter do
    dst := writeU32 sid.asUsize.toUInt32 dst pos
    pos := pos + 4
  return (dst, nwrite)

end StartTable

/-- A sparse DFA. -/
structure DFA where
  tt : Transitions
  st : StartTable
  special : Special
  quitset : ByteSet
  flags : Flags

namespace DFA

/-- `from_bytes_unchecked`: read a DFA at `off` without validating its states. -/
def fromBytesUnchecked (slice : ByteArray) (off : Nat := 0) :
    Except DeserializeError (DFA × Nat) := do
  let mut nr := off
  nr := nr + (← readLabel slice nr LABEL)
  nr := nr + (← readEndiannessCheck slice nr)
  nr := nr + (← readVersion slice nr VERSION)
  let _unused ← tryReadU32 slice nr "unused space"
  nr := nr + 4
  let (flags, nread) ← Flags.fromBytes slice nr
  nr := nr + nread
  let (tt, nread) ← Transitions.fromBytesUnchecked slice nr
  nr := nr + nread
  let (st, nread) ← StartTable.fromBytesUnchecked slice nr
  nr := nr + nread
  let (special, nread) ← Special.fromBytes slice nr
  nr := nr + nread
  if special.max.asUsize ≥ tt.sparse.size then
    throw (.generic "max should not be greater than or equal to sparse bytes")
  let (quitset, nread) ← ByteSet.fromBytes slice nr
  nr := nr + nread
  return ({ tt, st, special, quitset, flags }, nr - off)

/-- `from_bytes`: read a DFA at `off` and validate it. Returns it with the bytes read. -/
def fromBytes (slice : ByteArray) (off : Nat := 0) : Except DeserializeError (DFA × Nat) := do
  let (dfa, nread) ← fromBytesUnchecked slice off
  let seen ← dfa.tt.validate dfa.special
  dfa.st.validate dfa.special seen
  return (dfa, nread)

/-- `from_dense`: two passes. The first lays out each state with its targets zeroed and
records where it went (`remap`, by dense index); the second fills in the targets. -/
def fromDense (dfa : Dense.DFA) : Except Dense.BuildError DFA := do
  let mut sparse := ByteArray.emptyWithCapacity (4 * dfa.stateLen)
  let mut remap : Array StateID := Array.replicate dfa.stateLen DEAD
  for state in dfa.states do
    let pos := sparse.size
    let id ← (StateID.new pos).mapError fun _ => Dense.BuildError.tooManyStates
    remap := remap.set! (dfa.toIndex state.id) id
    sparse := sparse.push 0 |>.push 0
    let mut transitionLen := 0
    for (unit1, unit2, _) in state.sparseTransitions do
      match unit1.asU8, unit2.asU8 with
      | some b1, some b2 =>
        transitionLen := transitionLen + 1
        sparse := sparse.push b1 |>.push b2
      | _, _ => pure () -- the EOI transition, always alone (`sparse_transitions`)
    -- The EOI transition's place, written whether or not it goes to `DEAD`.
    transitionLen := transitionLen + 1
    sparse := sparse.push 0 |>.push 0
    let isMatch := dfa.isMatchState state.id
    let ntrans := if isMatch then transitionLen ||| 0x8000 else transitionLen
    sparse := writeU16 ntrans.toUInt16 sparse pos
    sparse := sparse ++ ByteArray.mk (Array.replicate (transitionLen * 4) 0)
    if isMatch then
      let pids := dfa.ms.patternIdSlice (dfa.matchStateIndex state.id)
      let mut p := sparse.size
      sparse := sparse ++ ByteArray.mk (Array.replicate (4 + 4 * pids.size) 0)
      sparse := writeU32 pids.size.toUInt32 sparse p
      p := p + 4
      for pid in pids do
        (sparse, _) := writePatternId pid sparse p
        p := p + 4
    let accel := dfa.accelerator state.id
    sparse := sparse.push accel.size.toUInt8 ++ accel
  let tt : Transitions := { sparse, classes := dfa.byteClasses, stateLen := dfa.stateLen,
                            patternLen := dfa.patternLen }
  -- The second pass.
  let mut bytes := tt.sparse
  for oldState in dfa.states do
    let newState := tt.state remap[dfa.toIndex oldState.id]!
    let mut i := 0
    for (_, _, next) in oldState.sparseTransitions do
      (bytes, _) := writeStateId remap[dfa.toIndex next]! bytes (newState.nextOff + i * 4)
      i := i + 1
  return { tt := { tt with sparse := bytes }, st := StartTable.fromDenseDfa dfa remap,
           special := dfa.special.remap (remap[dfa.toIndex ·]!), quitset := dfa.quitset,
           flags := dfa.flags }

/-- `write_to_len`. -/
def writeToLen (self : DFA) : Nat :=
  writeLabelLen LABEL + writeEndiannessCheckLen + writeVersionLen + 4 + self.flags.writeToLen +
    self.tt.writeToLen + self.st.writeToLen + self.special.writeToLen + self.quitset.writeToLen

/-- `write_to::<LE>`: the serialised DFA at `dst[off..]`, and the count written. -/
def writeTo (self : DFA) (dst : ByteArray) (off : Nat := 0) :
    Except SerializeError (ByteArray × Nat) := do
  let mut dst := dst
  let mut nw := off
  let step (r : ByteArray × Nat) (nw : Nat) := (r.1, nw + r.2)
  (dst, nw) := step (← writeLabel LABEL dst nw) nw
  (dst, nw) := step (← writeEndiannessCheck dst nw) nw
  (dst, nw) := step (← writeVersion VERSION dst nw) nw
  -- Unused, for future flexibility.
  (dst, nw) := (writeU32 0 dst nw, nw + 4)
  (dst, nw) := step (← self.flags.writeTo dst nw) nw
  (dst, nw) := step (← self.tt.writeTo dst nw) nw
  (dst, nw) := step (← self.st.writeTo dst nw) nw
  (dst, nw) := step (← self.special.writeTo dst nw) nw
  (dst, nw) := step (← self.quitset.writeTo dst nw) nw
  return (dst, nw - off)

/-- `to_bytes_little_endian`. -/
def toBytesLittleEndian (self : DFA) : ByteArray :=
  let buf := ByteArray.mk (Array.replicate self.writeToLen 0)
  match self.writeTo buf with
  | .ok (buf, _) => buf
  | .error e => panic! s!"{e}" -- unreachable: the buffer is `write_to_len` bytes

def startKind (self : DFA) : StartKind := self.st.kind
def startsForEachPattern (self : DFA) : Bool := self.st.patternLen.isSome
def byteClasses (self : DFA) : ByteClasses := self.tt.classes
def memoryUsage (self : DFA) : Nat := self.tt.memoryUsage + self.st.memoryUsage

/-! The `Automaton` impl, without the searches. -/

def isSpecialState (self : DFA) (id : StateID) : Bool := self.special.isSpecialState id
def isDeadState (self : DFA) (id : StateID) : Bool := self.special.isDeadState id
def isQuitState (self : DFA) (id : StateID) : Bool := self.special.isQuitState id
def isMatchState (self : DFA) (id : StateID) : Bool := self.special.isMatchState id
def isStartState (self : DFA) (id : StateID) : Bool := self.special.isStartState id
def isAccelState (self : DFA) (id : StateID) : Bool := self.special.isAccelState id

def nextState (self : DFA) (current : StateID) (input : UInt8) : StateID :=
  (self.tt.state current).next (self.tt.classes.get input)

def nextStateUnchecked (self : DFA) (current : StateID) (input : UInt8) : StateID :=
  self.nextState current input

def nextEoiState (self : DFA) (current : StateID) : StateID := (self.tt.state current).nextEoi

def patternLen (self : DFA) : Nat := self.tt.patternLen

def matchLen (self : DFA) (id : StateID) : Nat := (self.tt.state id).patternLen

def matchPattern (self : DFA) (id : StateID) (matchIndex : Nat) : PatternID :=
  if self.tt.patternLen == 1 then PatternID.ZERO else (self.tt.state id).patternId matchIndex

def hasEmpty (self : DFA) : Bool := self.flags.hasEmpty
def isUtf8 (self : DFA) : Bool := self.flags.isUtf8
def isAlwaysStartAnchored (self : DFA) : Bool := self.flags.isAlwaysStartAnchored

def startState (self : DFA) (config : Config) : Except StartError StateID := do
  let anchored := config.getAnchored
  let start ← match config.getLookBehind with
    | none => pure Start.text
    | some byte =>
      if !self.quitset.isEmpty && self.quitset.contains byte then throw (.quit byte)
      pure (self.st.startMap.get byte)
  self.st.start anchored start

def universalStartState (self : DFA) : Anchored → Option StateID
  | .no => self.st.universalStartUnanchored
  | .yes => self.st.universalStartAnchored
  | .pattern _ => none

def accelerator (self : DFA) (id : StateID) : ByteArray := (self.tt.state id).accelerator

instance : Automaton DFA where
  nextState := nextState
  nextStateUnchecked := nextStateUnchecked
  nextEoiState := nextEoiState
  startState := startState
  universalStartState := universalStartState
  isSpecialState := isSpecialState
  isDeadState := isDeadState
  isQuitState := isQuitState
  isMatchState := isMatchState
  isStartState := isStartState
  isAccelState := isAccelState
  patternLen := patternLen
  matchLen := matchLen
  matchPattern := matchPattern
  hasEmpty := hasEmpty
  isUtf8 := isUtf8
  isAlwaysStartAnchored := isAlwaysStartAnchored
  accelerator := accelerator

/-- Rust's `{:06?}` of a `usize`. -/
private def pad6 (n : Nat) : String :=
  let s := toString n
  "".pushn '0' (6 - s.length) ++ s

/-- Rust's `Debug`. -/
def toDebug (self : DFA) : String := Id.run do
  let mut out := "sparse::DFA(\n"
  for state in self.tt.states do
    out := out ++ fmtStateIndicator self state.id ++
      s!"{pad6 state.id.asUsize}: {state.toDebug}\n"
  out := out ++ "\n"
  let mut i := 0
  for (startId, anchored, sty) in self.st.iter do
    if i % self.st.stride == 0 then
      out := out ++ match anchored with
        | .no => "START-GROUP(unanchored)\n"
        | .yes => "START-GROUP(anchored)\n"
        | .pattern pid => s!"START_GROUP(pattern: {repr pid})\n"
    out := out ++ s!"  {sty.toDebug} => {pad6 startId.asUsize}\n"
    i := i + 1
  let b (x : Bool) := if x then "true" else "false"
  let f := self.flags
  out := out ++ s!"state length: {self.tt.stateLen}\npattern length: {self.patternLen}\n" ++
    "flags: Flags { has_empty: " ++ b f.hasEmpty ++ ", is_utf8: " ++ b f.isUtf8 ++ ", " ++
    "is_always_start_anchored: " ++ b f.isAlwaysStartAnchored ++ " }\n)\n"
  return out

end DFA

end Leangrep.RegexAutomata.Dfa.Sparse

namespace Leangrep.RegexAutomata.Dfa.Dense.DFA

/-- `to_sparse` (`dense.rs:1762`). -/
def toSparse (self : DFA) : Except BuildError Sparse.DFA := Sparse.DFA.fromDense self

end Leangrep.RegexAutomata.Dfa.Dense.DFA
