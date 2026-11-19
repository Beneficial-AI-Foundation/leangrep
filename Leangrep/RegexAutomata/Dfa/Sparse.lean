import Std.Data.HashSet
import Leangrep.RegexAutomata.Util.Alphabet
import Leangrep.RegexAutomata.Util.Start
import Leangrep.RegexAutomata.Dfa.Special
import Leangrep.RegexAutomata.Dfa.Start
import Leangrep.RegexAutomata.Dfa.Dense
import Leangrep.RegexAutomata.Dfa.Automaton

/-!
Port of `regex-automata-0.4.15/src/dfa/sparse.rs`, the reading half: a sparse DFA read from
its serialised bytes (`from_bytes`), its states, its start table, its `Debug` form and the
methods of its `Automaton` impl that are not searches (`:1119-1247`).

Deliberate differences from Rust:
- Reading only. `from_dense`, `new`, `always_match`, `never_match`, the writers and
  `StateMut` come with P16.4. The searches are `Dfa/Search.lean`'s, over the `Automaton`
  instance at the end of this module (Rust's impl repeats the trait's default bodies).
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
partial def states (self : Transitions) : Array State :=
  go DEAD.asUsize #[]
where
  go (id : Nat) (acc : Array State) : Array State :=
    if id ≥ self.sparse.size then acc
    else
      let state := self.state (StateID.newUnchecked id)
      go (id + state.writeToLen) (acc.push state)

/-- `validate`: every state decodes, every transition goes to a state, and there are
`stateLen` states. Returns the IDs of the states. -/
partial def validate (self : Transitions) (sp : Special) : Except DeserializeError Seen := do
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
        | .pattern pid => s!"START_GROUP(pattern: {pid.asUsize})\n"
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
