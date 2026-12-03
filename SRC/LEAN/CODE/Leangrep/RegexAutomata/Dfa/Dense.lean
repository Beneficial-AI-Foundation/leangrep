import CODE.Leangrep.RegexAutomata.Util.Wire
import CODE.Leangrep.RegexAutomata.Util.Alphabet
import CODE.Leangrep.RegexAutomata.Util.Start
import CODE.Leangrep.RegexAutomata.Nfa.Thompson.Nfa
import CODE.Leangrep.RegexAutomata.Nfa.Thompson.Error
import CODE.Leangrep.RegexAutomata.Dfa.Special
import CODE.Leangrep.RegexAutomata.Dfa.Start
import CODE.Leangrep.RegexAutomata.Dfa.Automaton
import CODE.Leangrep.RegexAutomata.Dfa.Remapper
import CODE.Leangrep.RegexAutomata.Dfa.Accel
import Std.Data.TreeMap

/-!
Port of `regex-automata-0.4.15/src/dfa/dense.rs`: the dense DFA, a table of `stride` state
IDs per state (one per byte class and one for end of input), its start table, its match
states, the shuffle that puts the special states first, `Debug`, the `Automaton` instance
and `BuildError`. `Flags` (`:4700-4747`) came first, with P15.2, for the sparse DFA.

A state ID is premultiplied as in Rust: a state's index shifted left by `stride2`, so a
transition is one addition away.

Deliberate differences from Rust:
- `Builder`, `build_from_nfa`, `DFA::new`, `always_match` and `never_match` are in
  `Dfa/Determinize.lean`, which needs this module (Rust's modules import each other; Lean's
  cannot).
- Tables are `Array`s of IDs (Rust: `Vec<u32>`), and methods that change the DFA return it.
- `Config` has public fields and getters, as the Thompson `Config` (no setters). No
  `prefilter` field and no `pre` in the DFA (Phase 12).
- `accelerate` keeps Rust's maps (`BTreeMap`) as `Std.TreeMap`s keyed by the premultiplied
  ID, so it iterates in Rust's order; its `assert!`s are left out as `shuffle`'s are.
- The `assert!`s and the `expect` on `Special.validate` in `shuffle` are left out; the tests
  validate every DFA they build.
- `minimize` is in `Dfa/Minimize.lean`, which needs this module.
- Serialisation (P16.4) writes little-endian with no padding in front (`to_bytes` returns
  only the bytes; a `ByteArray` has no alignment, D-024). Not ported: the reader
  (`from_bytes`) and each table's `validate`, since nothing here reads a dense file.
- `to_sparse` is `Sparse.DFA.fromDense`, in `Dfa/Sparse.lean`, which needs this module.
-/
namespace Leangrep.RegexAutomata.Dfa
open Util.Wire

/-- The flags dense and sparse DFAs share, serialised as a bit set. -/
structure Flags where
  /-- The DFA can match the empty string. -/
  hasEmpty : Bool
  /-- Matches must be spans of valid UTF-8. -/
  isUtf8 : Bool
  /-- Every search is anchored, whatever the `Input` says. -/
  isAlwaysStartAnchored : Bool
  deriving BEq, Repr, Inhabited

namespace Flags

/-- `from_nfa`. -/
def fromNfa (nfa : Nfa.Thompson.NFA) : Flags :=
  { hasEmpty := nfa.hasEmpty, isUtf8 := nfa.isUtf8,
    isAlwaysStartAnchored := nfa.isAlwaysStartAnchored }

/-- `from_bytes`: a `u32` bit set at `off`; bits above 2 are ignored. -/
def fromBytes (slice : ByteArray) (off : Nat) : Except DeserializeError (Flags × Nat) := do
  let (bits, nread) ← tryReadU32 slice off "flag bitset"
  return ({ hasEmpty := bits &&& 1 != 0, isUtf8 := bits &&& 2 != 0,
            isAlwaysStartAnchored := bits &&& 4 != 0 }, nread)

def writeToLen (_ : Flags) : Nat := 4

/-- `write_to`: the bit set. -/
def writeTo (self : Flags) (dst : ByteArray) (off : Nat) :
    Except SerializeError (ByteArray × Nat) :=
  let bit (b : Bool) (i : Nat) : UInt32 := if b then 1 <<< i.toUInt32 else 0
  let bits := bit self.hasEmpty 0 ||| bit self.isUtf8 1 ||| bit self.isAlwaysStartAnchored 2
  if dst.size - off < self.writeToLen then .error (.bufferTooSmall "flag bitset")
  else .ok (writeU32 bits dst off, self.writeToLen)

/-- Rust's derived `Debug`. -/
def toDebug (f : Flags) : String :=
  let b (x : Bool) := if x then "true" else "false"
  "Flags { has_empty: " ++ b f.hasEmpty ++ ", is_utf8: " ++ b f.isUtf8 ++ ", " ++
    "is_always_start_anchored: " ++ b f.isAlwaysStartAnchored ++ " }"

end Flags

namespace Dense
open Util.Alphabet (ByteClasses ByteSet)

def LABEL : String := "rust-regex-automata-dfa-dense"
def VERSION : UInt32 := 2

/-- Write each ID of `ids` at `off`, four bytes each. -/
private def writeIds (ids : Array StateID) (dst : ByteArray) (off : Nat) : ByteArray := Id.run do
  let mut dst := dst
  for i in [0:ids.size] do
    dst := (writeStateId ids[i]! dst (off + 4 * i)).1
  return dst
open Util.Start (Start StartByteMap)
open Nfa.Thompson (NFA)

/-! ### Config -/

/-- The options of a dense DFA. `none` means "not set": the getters give the default. -/
structure Config where
  accelerate : Option Bool := none
  minimize : Option Bool := none
  matchKind : Option MatchKind := none
  startKind : Option StartKind := none
  startsForEachPattern : Option Bool := none
  byteClasses : Option Bool := none
  unicodeWordBoundary : Option Bool := none
  quitset : Option ByteSet := none
  specializeStartStates : Option Bool := none
  dfaSizeLimit : Option (Option Nat) := none
  determinizeSizeLimit : Option (Option Nat) := none
  deriving Inhabited

namespace Config

def new : Config := {}

def getAccelerate (self : Config) : Bool := self.accelerate.getD true
def getMinimize (self : Config) : Bool := self.minimize.getD false
def getMatchKind (self : Config) : MatchKind := self.matchKind.getD .leftmostFirst
def getStarts (self : Config) : StartKind := self.startKind.getD .both
def getStartsForEachPattern (self : Config) : Bool := self.startsForEachPattern.getD false
def getByteClasses (self : Config) : Bool := self.byteClasses.getD true
def getUnicodeWordBoundary (self : Config) : Bool := self.unicodeWordBoundary.getD false
def getQuit (self : Config) (byte : UInt8) : Bool := self.quitset.any (·.contains byte)
def getSpecializeStartStates (self : Config) : Bool := self.specializeStartStates.getD false
def getDfaSizeLimit (self : Config) : Option Nat := self.dfaSizeLimit.getD none
def getDeterminizeSizeLimit (self : Config) : Option Nat := self.determinizeSizeLimit.getD none

/-- The options set in `o`, and for the others those of `self`. -/
def overwrite (self o : Config) : Config where
  accelerate := o.accelerate <|> self.accelerate
  minimize := o.minimize <|> self.minimize
  matchKind := o.matchKind <|> self.matchKind
  startKind := o.startKind <|> self.startKind
  startsForEachPattern := o.startsForEachPattern <|> self.startsForEachPattern
  byteClasses := o.byteClasses <|> self.byteClasses
  unicodeWordBoundary := o.unicodeWordBoundary <|> self.unicodeWordBoundary
  quitset := o.quitset <|> self.quitset
  specializeStartStates := o.specializeStartStates <|> self.specializeStartStates
  dfaSizeLimit := o.dfaSizeLimit <|> self.dfaSizeLimit
  determinizeSizeLimit := o.determinizeSizeLimit <|> self.determinizeSizeLimit

end Config

/-! ### BuildError -/

/-- An error from building a dense DFA. Rust's `BuildError` and its `BuildErrorKind`. -/
inductive BuildError where
  | nfa (err : Nfa.Thompson.BuildError)
  | unsupported (msg : String)
  | tooManyStates
  | tooManyStartStates
  | tooManyMatchPatternIds
  | dfaExceededSizeLimit (limit : Nat)
  | determinizeExceededSizeLimit (limit : Nat)

namespace BuildError

def unsupportedDfaWordBoundaryUnicode : BuildError :=
  .unsupported <| "cannot build DFAs for regexes with Unicode word " ++
    "boundaries; switch to ASCII word boundaries, or " ++
    "heuristically enable Unicode word boundaries or use a " ++
    "different regex engine"

def isSizeLimitExceeded : BuildError → Bool
  | .nfa _ | .unsupported _ => false
  | _ => true

/-- Rust's `Display`. -/
def toString : BuildError → String
  | .nfa _ => "error building NFA"
  | .unsupported msg => s!"unsupported regex feature for DFAs: {msg}"
  | .tooManyStates => s!"number of DFA states exceeds limit of {SmallIndex.LIMIT}"
  | .tooManyStartStates =>
    let stride := Start.len
    let max := 2 ^ 63 - 1
    s!"compiling DFA with start states exceeds pattern pattern limit of {(max - stride) / stride}"
  | .tooManyMatchPatternIds =>
    "compiling DFA with total patterns in all match states exceeds limit of " ++
      s!"{PatternID.LIMIT}"
  | .dfaExceededSizeLimit limit => s!"DFA exceeded size limit of {limit} during determinization"
  | .determinizeExceededSizeLimit limit => s!"determinization exceeded size limit of {limit}"

end BuildError

instance : ToString BuildError := ⟨BuildError.toString⟩

/-! ### States -/

/-- One state of the transition table: its ID and its `alphabet_len` transitions, the
end-of-input one last. -/
structure State where
  id : StateID
  stride2 : Nat
  transitions : Array StateID

namespace State

/-- `transitions`: each class (as a byte unit, the last as end of input) and its target. -/
def transitionsIter (self : State) : Array (Util.Alphabet.Unit × StateID) :=
  self.transitions.mapIdx fun i id =>
    (if i + 1 == self.transitions.size then .eoi i.toUInt16 else .u8 i.toUInt8, id)

/-- `sparse_transitions`: runs of classes with the same target, the ones to `DEAD` left out.
The end-of-input class is a run of its own. -/
def sparseTransitions (self : State) : Array (Util.Alphabet.Unit × Util.Alphabet.Unit × StateID) := Id.run do
  let mut out := #[]
  let mut cur : Option (Util.Alphabet.Unit × Util.Alphabet.Unit × StateID) := none
  for (unit, next) in self.transitionsIter do
    match cur with
    | none => cur := some (unit, unit, next)
    | some (prevStart, prevEnd, prevNext) =>
      if prevNext == next && !unit.isEoi then
        cur := some (prevStart, unit, prevNext)
      else
        cur := some (unit, unit, next)
        if prevNext != DEAD then out := out.push (prevStart, prevEnd, prevNext)
  if let some (start, «end», next) := cur then
    if next != DEAD then out := out.push (start, «end», next)
  return out

/-- `accelerate`: the bytes (one to three, never a space) that leave this state, if every
other byte loops back to it. -/
def accelerate (self : State) (classes : ByteClasses) : Option ByteArray := Id.run do
  let mut accel := ByteArray.empty
  for (cls, id) in self.transitionsIter do
    if id == self.id then continue
    for unit in classes.elements cls do
      if let some byte := unit.asU8 then
        if accel.size ≥ 3 || byte == ' '.toUInt8 then return none
        accel := accel.push byte
  return if accel.isEmpty then none else some accel

/-- Rust's `Debug`: premultiplied IDs when `alternate` (`{:#?}`), indices otherwise. -/
def toDebug (self : State) (alternate : Bool := false) : String :=
  let parts := self.sparseTransitions.map fun (start, «end», sid) =>
    let id := if alternate then sid.asUsize else sid.asUsize >>> self.stride2
    if start == «end» then s!"{start.toDebug} => {id}"
    else s!"{start.toDebug}-{«end».toDebug} => {id}"
  ", ".intercalate parts.toList

end State

/-! ### TransitionTable -/

/-- Every state's transitions, `2^stride2` slots per state. -/
structure TransitionTable where
  table : Array StateID
  classes : ByteClasses
  stride2 : Nat
  deriving Inhabited

namespace TransitionTable

def stride (self : TransitionTable) : Nat := 1 <<< self.stride2
def alphabetLen (self : TransitionTable) : Nat := self.classes.alphabetLen
def len (self : TransitionTable) : Nat := self.table.size >>> self.stride2
def toIndex (self : TransitionTable) (id : StateID) : Nat := id.asUsize >>> self.stride2
def toStateId (self : TransitionTable) (index : Nat) : StateID :=
  StateID.newUnchecked (index <<< self.stride2)
def nextStateId (self : TransitionTable) (id : StateID) : StateID :=
  self.toStateId (self.toIndex id + 1)
def prevStateId (self : TransitionTable) (id : StateID) : StateID :=
  self.toStateId (self.toIndex id - 1)
def isValid (self : TransitionTable) (id : StateID) : Bool :=
  id.asUsize < self.table.size && id.asUsize % self.stride == 0
def memoryUsage (self : TransitionTable) : Nat := self.table.size * 4

/-- `add_empty_state`: a new state whose transitions all go to `DEAD`. -/
def addEmptyState (self : TransitionTable) : Except BuildError (TransitionTable × StateID) := do
  let next := self.table.size
  let id ← (StateID.new next).mapError fun _ => BuildError.tooManyStates
  return ({ self with table := self.table ++ Array.replicate self.stride DEAD }, id)

/-- `minimal`: the dead state and the quit state. -/
def minimal (classes : ByteClasses) : TransitionTable :=
  let tt : TransitionTable := { table := #[], classes, stride2 := classes.stride2 }
  -- Two states always fit.
  let add (tt : TransitionTable) := match tt.addEmptyState with
    | .ok (tt, _) => tt
    | .error _ => tt
  add (add tt)

def set (self : TransitionTable) («from» : StateID) (unit : Util.Alphabet.Unit) (to : StateID) :
    TransitionTable :=
  { self with table := self.table.set! («from».asUsize + self.classes.getByUnit unit) to }

def swap (self : TransitionTable) (id1 id2 : StateID) : TransitionTable := Id.run do
  let mut table := self.table
  for b in [0:self.alphabetLen] do
    table := table.swapIfInBounds (id1.asUsize + b) (id2.asUsize + b)
  return { self with table }

/-- `remap`: one state's transitions through `map`. -/
def remap (self : TransitionTable) (id : StateID) (map : StateID → StateID) : TransitionTable :=
  Id.run do
  let mut table := self.table
  for b in [0:self.alphabetLen] do
    table := table.modify (id.asUsize + b) map
  return { self with table }

/-- `truncate`: keep the first `len` states. -/
def truncate (self : TransitionTable) (len : Nat) : TransitionTable :=
  { self with table := self.table.extract 0 (len <<< self.stride2) }

def state (self : TransitionTable) (id : StateID) : State :=
  let i := id.asUsize
  { id, stride2 := self.stride2, transitions := self.table.extract i (i + self.alphabetLen) }

def states (self : TransitionTable) : Array State :=
  (Array.range self.len).map fun i => self.state (self.toStateId i)

def writeToLen (self : TransitionTable) : Nat := 4 + 4 + self.classes.writeToLen + self.table.size * 4

/-- `write_to`: the state length, `stride2`, the class map, then every slot of the table. -/
def writeTo (self : TransitionTable) (dst : ByteArray) (off : Nat) :
    Except SerializeError (ByteArray × Nat) := do
  let nwrite := self.writeToLen
  if dst.size - off < nwrite then throw (.bufferTooSmall "transition table")
  let dst := writeU32 self.len.toUInt32 dst off
  let dst := writeU32 self.stride2.toUInt32 dst (off + 4)
  let (dst, n) ← self.classes.writeTo dst (off + 8)
  return (writeIds self.table dst (off + 8 + n), nwrite)

end TransitionTable

/-! ### StartTable -/

/-- The start state of each start configuration: unanchored, anchored, then one group per
pattern when `patternLen` is set. `stride` is `Start.len`. -/
structure StartTable where
  table : Array StateID
  kind : StartKind
  startMap : StartByteMap
  stride : Nat
  patternLen : Option Nat
  universalStartUnanchored : Option StateID
  universalStartAnchored : Option StateID
  deriving Inhabited

namespace StartTable

/-- `dead`: every start state is `DEAD`. -/
def dead (kind : StartKind) (lookm : Util.Look.LookMatcher) (patternLen : Option Nat) :
    Except BuildError StartTable := do
  let stride := Start.len
  let tableLen := stride * 2 + stride * patternLen.getD 0
  if tableLen > 2 ^ 63 - 1 then throw .tooManyStartStates
  return { table := Array.replicate tableLen DEAD, kind, startMap := StartByteMap.new lookm,
           stride, patternLen, universalStartUnanchored := none,
           universalStartAnchored := none }

/-- `start`: the start state of a configuration. -/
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
      match self.patternLen with
      | none => throw (.unsupportedAnchored anchored)
      | some len =>
        if pid.asUsize ≥ len then return DEAD
        pure (2 * self.stride + self.stride * pid.asUsize + startIndex)
  return self.table[index]!

def setStart (self : StartTable) (anchored : Anchored) (start : Start) (id : StateID) :
    StartTable :=
  let startIndex := start.asUsize
  let index := match anchored with
    | .no => startIndex
    | .yes => self.stride + startIndex
    | .pattern pid => self.stride * pid.asUsize + 2 * self.stride + startIndex
  { self with table := self.table.set! index id }

/-- `iter`: each start state with its anchored mode and start configuration. -/
def iter (self : StartTable) : Array (StateID × Anchored × Start) :=
  self.table.mapIdx fun i id =>
    let anchored : Anchored :=
      if i < self.stride then .no
      else if i < 2 * self.stride then .yes
      else .pattern (PatternID.newUnchecked ((i - 2 * self.stride) / self.stride))
    (id, anchored, (Start.fromUsize (i % self.stride)).getD .nonWordByte)

def memoryUsage (self : StartTable) : Nat := self.table.size * 4

def writeToLen (self : StartTable) : Nat :=
  self.kind.writeToLen + self.startMap.writeToLen + 4 * 4 + self.table.size * 4

/-- `write_to`: the start kind, the start byte map, the stride, the pattern length
(`0xFFFFFFFF` for none), both universal starts (`u32::MAX` for none), then the table. -/
def writeTo (self : StartTable) (dst : ByteArray) (off : Nat) :
    Except SerializeError (ByteArray × Nat) := do
  let nwrite := self.writeToLen
  if dst.size - off < nwrite then throw (.bufferTooSmall "starting table ids")
  let (dst, n) ← self.kind.writeTo dst off
  let mut pos := off + n
  let (dst, n) ← self.startMap.writeTo dst pos
  pos := pos + n
  let opt (id : Option StateID) : UInt32 := id.elim 0xFFFFFFFF (·.asUsize.toUInt32)
  let dst := writeU32 self.stride.toUInt32 dst pos
  let dst := writeU32 (self.patternLen.elim 0xFFFFFFFF (·.toUInt32)) dst (pos + 4)
  let dst := writeU32 (opt self.universalStartUnanchored) dst (pos + 8)
  let dst := writeU32 (opt self.universalStartAnchored) dst (pos + 12)
  return (writeIds self.table dst (pos + 16), nwrite)

end StartTable

/-! ### MatchStates -/

/-- The patterns of each match state, in the order of the match states: `slices` holds a
start offset into `patternIds` and a length for each. -/
structure MatchStates where
  slices : Array Nat
  patternIds : Array PatternID
  patternLen : Nat
  deriving Inhabited

namespace MatchStates

def empty (patternLen : Nat) : MatchStates := { slices := #[], patternIds := #[], patternLen }

/-- `new`: from the match states, in increasing ID order, and their patterns. -/
def new (matchMap : Array (StateID × Array PatternID)) (patternLen : Nat) :
    Except BuildError MatchStates := do
  let mut m := empty patternLen
  for (_, pids) in matchMap do
    let start ← (PatternID.new m.patternIds.size).mapError fun _ => BuildError.tooManyMatchPatternIds
    m := { m with slices := m.slices.push start.asUsize |>.push pids.size,
                  patternIds := m.patternIds ++ pids }
  return m

def newWithMap (self : MatchStates) (matchMap : Array (StateID × Array PatternID)) :
    Except BuildError MatchStates :=
  new matchMap self.patternLen

def len (self : MatchStates) : Nat := self.slices.size / 2
def patternLenOf (self : MatchStates) (stateIndex : Nat) : Nat := self.slices[stateIndex * 2 + 1]!
def patternIdSlice (self : MatchStates) (stateIndex : Nat) : Array PatternID :=
  let start := self.slices[stateIndex * 2]!
  self.patternIds.extract start (start + self.patternLenOf stateIndex)
def patternId (self : MatchStates) (stateIndex matchIndex : Nat) : PatternID :=
  (self.patternIdSlice stateIndex)[matchIndex]!
def memoryUsage (self : MatchStates) : Nat := (self.slices.size + self.patternIds.size) * 4

def writeToLen (self : MatchStates) : Nat := 4 + self.slices.size * 4 + 4 + 4 + self.patternIds.size * 4

/-- `write_to`: the match state length, the slices, the pattern length, the length of the
pattern IDs, then the pattern IDs. -/
def writeTo (self : MatchStates) (dst : ByteArray) (off : Nat) :
    Except SerializeError (ByteArray × Nat) := Id.run do
  let nwrite := self.writeToLen
  if dst.size - off < nwrite then return .error (.bufferTooSmall "match states")
  let mut dst := writeU32 self.len.toUInt32 dst off
  let mut pos := off + 4
  for n in self.slices do
    dst := writeU32 n.toUInt32 dst pos
    pos := pos + 4
  dst := writeU32 self.patternLen.toUInt32 dst pos
  dst := writeU32 self.patternIds.size.toUInt32 dst (pos + 4)
  pos := pos + 8
  for pid in self.patternIds do
    (dst, _) := writePatternId pid dst pos
    pos := pos + 4
  return .ok (dst, nwrite)

/-- `match_state_id`: the ID of the match state at `index` among the match states. -/
def matchStateId (minMatch : StateID) (stride2 index : Nat) : StateID :=
  StateID.newUnchecked (minMatch.asUsize + (index <<< stride2))

/-- `to_map`: each match state's patterns, keyed by the state's ID. -/
def toMap (self : MatchStates) (minMatch : StateID) (stride2 : Nat) :
    Std.TreeMap Nat (Array PatternID) := Id.run do
  let mut map := {}
  for i in [0:self.len] do
    map := map.insert (matchStateId minMatch stride2 i).asUsize (self.patternIdSlice i)
  return map

end MatchStates

/-! ### DFA -/

/-- A dense DFA. -/
structure DFA where
  tt : TransitionTable
  st : StartTable
  ms : MatchStates
  special : Special
  accels : Accel.Accels
  quitset : ByteSet
  flags : Flags
  deriving Inhabited

namespace DFA

/-- `initial`: the dead and quit states, every start state `DEAD`, no match states. -/
def initial (classes : ByteClasses) (patternLen : Nat) (starts : StartKind) (lookm : Util.Look.LookMatcher)
    (startsForEachPattern : Bool) (quitset : ByteSet) (flags : Flags) :
    Except BuildError DFA := do
  let startPatternLen := if startsForEachPattern then some patternLen else none
  return { tt := TransitionTable.minimal classes,
           st := ← StartTable.dead starts lookm startPatternLen,
           ms := MatchStates.empty patternLen, special := Special.new, accels := Accel.Accels.empty,
           quitset, flags }

def stride2 (self : DFA) : Nat := self.tt.stride2
def stride (self : DFA) : Nat := self.tt.stride
def byteClasses (self : DFA) : ByteClasses := self.tt.classes
def startKind (self : DFA) : StartKind := self.st.kind
def startsForEachPattern (self : DFA) : Bool := self.st.patternLen.isSome
def memoryUsage (self : DFA) : Nat :=
  self.tt.memoryUsage + self.st.memoryUsage + self.ms.memoryUsage + self.accels.memoryUsage

def states (self : DFA) : Array State := self.tt.states
def stateLen (self : DFA) : Nat := self.tt.len
def toIndex (self : DFA) (id : StateID) : Nat := self.tt.toIndex id
def toStateId (self : DFA) (index : Nat) : StateID := self.tt.toStateId index
def quitId (self : DFA) : StateID := self.toStateId 1
def starts (self : DFA) : Array (StateID × Anchored × Start) := self.st.iter
def patternLen (self : DFA) : Nat := self.ms.patternLen

def isSpecialState (self : DFA) (id : StateID) : Bool := self.special.isSpecialState id
def isDeadState (self : DFA) (id : StateID) : Bool := self.special.isDeadState id
def isQuitState (self : DFA) (id : StateID) : Bool := self.special.isQuitState id
def isMatchState (self : DFA) (id : StateID) : Bool := self.special.isMatchState id
def isStartState (self : DFA) (id : StateID) : Bool := self.special.isStartState id
def isAccelState (self : DFA) (id : StateID) : Bool := self.special.isAccelState id

/-- `match_state_index`: match states are contiguous from `min_match`. -/
def matchStateIndex (self : DFA) (id : StateID) : Nat :=
  self.toIndex (StateID.newUnchecked (id.asUsize - self.special.minMatch.asUsize))

def matchPatternLen (self : DFA) (id : StateID) : Nat :=
  self.ms.patternLenOf (self.matchStateIndex id)

/-- `match_state_id`: the ID of the match state at `index` among the match states. -/
def matchStateId (self : DFA) (index : Nat) : StateID :=
  MatchStates.matchStateId self.special.minMatch self.stride2 index

-- The builder's methods.

def setStartState (self : DFA) (anchored : Anchored) (start : Start) (id : StateID) : DFA :=
  { self with st := self.st.setStart anchored start id }

def setTransition (self : DFA) («from» : StateID) (unit : Util.Alphabet.Unit) (to : StateID) : DFA :=
  { self with tt := self.tt.set «from» unit to }

def addEmptyState (self : DFA) : Except BuildError (DFA × StateID) := do
  let (tt, id) ← self.tt.addEmptyState
  return ({ self with tt }, id)

def swapStates (self : DFA) (id1 id2 : StateID) : DFA := { self with tt := self.tt.swap id1 id2 }

/-- `remap`: every transition and start state through `map`. -/
def remap (self : DFA) (map : StateID → StateID) : DFA :=
  { self with tt := { self.tt with table := self.tt.table.map map },
              st := { self.st with table := self.st.table.map map } }

/-- `remap_state`: one state's transitions through `map`. -/
def remapState (self : DFA) (id : StateID) (map : StateID → StateID) : DFA :=
  { self with tt := self.tt.remap id map }

/-- `truncate_states`: keep the first `len` states. -/
def truncateStates (self : DFA) (len : Nat) : DFA := { self with tt := self.tt.truncate len }

def setPatternMap (self : DFA) (map : Array (StateID × Array PatternID)) :
    Except BuildError DFA := do
  return { self with ms := ← self.ms.newWithMap map }

instance : Remappable DFA where
  stateLen := stateLen
  stride2 := stride2
  swapStates := swapStates
  remap := remap

/-- `accelerate`: find the states with one to three bytes that leave them, and move them
into one contiguous range: accelerated match states to the end of the match states,
accelerated normal states between the match and start states, accelerated start states to
the start of the start states. -/
def accelerate (self : DFA) : Except BuildError DFA := do
  if self.stateLen ≤ 2 then return self
  let mut accels : Std.TreeMap Nat ByteArray := {}
  let mut cmatch := 0
  let mut cstart := 0
  let mut cnormal := 0
  for state in self.states do
    if let some accel := state.accelerate self.byteClasses then
      accels := accels.insert state.id.asUsize accel
      if self.isMatchState state.id then cmatch := cmatch + 1
      else if self.isStartState state.id then cstart := cstart + 1
      else cnormal := cnormal + 1
  if accels.isEmpty then return self
  let mut dfa := self
  let mut remapper := Remapper.new dfa
  let mut newMatches := dfa.ms.toMap dfa.special.minMatch dfa.stride2
  let mut special := { dfa.special with minAccel := StateID.MAX, maxAccel := StateID.ZERO }
  let updateSpecialAccel (special : Special) (accelId : StateID) : Special :=
    { special with
      minAccel := if accelId.asUsize < special.minAccel.asUsize then accelId else special.minAccel
      maxAccel := if accelId.asUsize > special.maxAccel.asUsize then accelId else special.maxAccel }
  -- Accelerated match states go to the end of the match states.
  if cmatch > 0 && special.«matches» then
    let mut nextId := special.maxMatch
    let mut curId := nextId
    while curId.asUsize ≥ special.minMatch.asUsize do
      if let some accel := accels.get? curId.asUsize then
        accels := accels.erase curId.asUsize |>.insert nextId.asUsize accel
        special := updateSpecialAccel special nextId
        if curId != nextId then
          (remapper, dfa) := remapper.swap dfa curId nextId
          let curPids := newMatches.get! curId.asUsize
          let nextPids := newMatches.get! nextId.asUsize
          newMatches := newMatches.insert curId.asUsize nextPids |>.insert nextId.asUsize curPids
        nextId := dfa.tt.prevStateId nextId
      curId := dfa.tt.prevStateId curId
  -- Accelerated normal states go between the match states and the start states: each is
  -- swapped with the first start state, which is swapped with the first normal state.
  if cnormal > 0 then
    let mut nextStartId := special.minStart
    let mut curId := dfa.toStateId (dfa.stateLen - 1)
    let mut nextNormId := dfa.tt.nextStateId special.maxStart
    while curId.asUsize ≥ nextNormId.asUsize do
      if let some accel := accels.get? curId.asUsize then
        accels := accels.erase curId.asUsize
        (remapper, dfa) := remapper.swap dfa nextStartId curId
        (remapper, dfa) := remapper.swap dfa nextNormId curId
        if let some accel2 := accels.get? nextNormId.asUsize then
          accels := accels.erase nextNormId.asUsize |>.insert curId.asUsize accel2
        if let some accel2 := accels.get? nextStartId.asUsize then
          accels := accels.erase nextStartId.asUsize |>.insert nextNormId.asUsize accel2
        accels := accels.insert nextStartId.asUsize accel
        special := updateSpecialAccel special nextStartId
        special := { special with minStart := dfa.tt.nextStateId special.minStart,
                                  maxStart := dfa.tt.nextStateId special.maxStart }
        nextStartId := dfa.tt.nextStateId nextStartId
        nextNormId := dfa.tt.nextStateId nextNormId
      -- When the state swapped into `curId` is accelerated too, look at it again.
      if !accels.contains curId.asUsize then
        curId := dfa.tt.prevStateId curId
  -- Accelerated start states go to the start of the start states.
  if cstart > 0 then
    let mut nextId := special.minStart
    let mut curId := nextId
    while curId.asUsize ≤ special.maxStart.asUsize do
      if let some accel := accels.get? curId.asUsize then
        accels := accels.erase curId.asUsize
        (remapper, dfa) := remapper.swap dfa curId nextId
        accels := accels.insert nextId.asUsize accel
        special := updateSpecialAccel special nextId
        nextId := dfa.tt.nextStateId nextId
      curId := dfa.tt.nextStateId curId
  dfa := remapper.remap { dfa with special }
  dfa ← dfa.setPatternMap (newMatches.toArray.map fun (id, pids) => (StateID.newUnchecked id, pids))
  dfa := { dfa with special := dfa.special.setMax }
  let mut table := dfa.accels
  for (_, accel) in accels do
    table := table.add accel
  return { dfa with accels := table }

/-- `accelerator_index`: accelerated states are contiguous from `min_accel`. -/
def acceleratorIndex (self : DFA) (id : StateID) : Nat :=
  self.toIndex (StateID.newUnchecked (id.asUsize - self.special.minAccel.asUsize))

/-- `accelerator`: the needles of an accelerated state, none for any other. -/
def accelerator (self : DFA) (id : StateID) : ByteArray :=
  if !self.isAccelState id then ByteArray.empty
  else self.accels.needles (self.acceleratorIndex id)

/-- An ordered set of state IDs (Rust's `BTreeSet`). -/
private def insertSorted (set : Array StateID) (id : StateID) : Array StateID :=
  if set.contains id then set else (set.push id).qsort (·.asUsize < ·.asUsize)

/-- `shuffle`: move the match states right after the quit state, then the start states,
and record the match states' patterns. `matchMap` is ordered by state ID. -/
def shuffle (self : DFA) (matchMap : Array (StateID × Array PatternID)) :
    Except BuildError DFA := do
  let mut dfa := self
  dfa := { dfa with special := { dfa.special with quitId := dfa.toStateId 1 } }
  if dfa.stateLen ≤ 2 then
    return { dfa with special := dfa.special.setMax }
  let mut isStart : Array StateID := #[]
  for (startId, _, _) in dfa.starts do
    if startId == DEAD then continue
    isStart := insertSorted isStart startId
  let mut remapper := Remapper.new dfa
  let mut matchMap := matchMap
  if matchMap.isEmpty then
    dfa := { dfa with special := { dfa.special with minMatch := DEAD, maxMatch := DEAD } }
  else
    let mut nextId := dfa.toStateId 2
    let mut newMatches := #[]
    dfa := { dfa with special := { dfa.special with minMatch := nextId } }
    for (id, pids) in matchMap do
      let (r, d) := remapper.swap dfa nextId id
      remapper := r
      dfa := d
      newMatches := newMatches.push (nextId, pids)
      if isStart.contains nextId then
        isStart := insertSorted (isStart.erase nextId) id
      nextId := dfa.tt.nextStateId nextId
    matchMap := newMatches
    let prev := dfa.tt.prevStateId nextId
    let minMatch := dfa.special.minMatch
    dfa := { dfa with special := { dfa.special with
      maxMatch := if minMatch.asUsize ≥ prev.asUsize then minMatch else prev } }
  let mut nextId := dfa.toStateId 2
  if dfa.special.«matches» then nextId := dfa.tt.nextStateId dfa.special.maxMatch
  dfa := { dfa with special := { dfa.special with minStart := nextId } }
  for id in isStart do
    let (r, d) := remapper.swap dfa nextId id
    remapper := r
    dfa := d
    nextId := dfa.tt.nextStateId nextId
  let prev := dfa.tt.prevStateId nextId
  let minStart := dfa.special.minStart
  dfa := { dfa with special := { dfa.special with
    maxStart := if minStart.asUsize ≥ prev.asUsize then minStart else prev } }
  dfa := remapper.remap dfa
  dfa ← dfa.setPatternMap matchMap
  return { dfa with special := dfa.special.setMax }

/-- `set_universal_starts`: a start state that every configuration of an anchored mode
shares is that mode's universal start state. -/
def setUniversalStarts (self : DFA) : DFA := Id.run do
  let all := #[Start.nonWordByte, .wordByte, .text, .lineLF, .lineCR, .customLineTerminator]
  let universal (anchored : Anchored) : Option StateID :=
    let ids := all.map fun s => (self.st.start anchored s).toOption.getD DEAD
    if ids.all (· == ids[0]!) then some ids[0]! else none
  let mut st := self.st
  if self.startKind.hasUnanchored then
    if let some sid := universal .no then st := { st with universalStartUnanchored := some sid }
  if self.startKind.hasAnchored then
    if let some sid := universal .yes then st := { st with universalStartAnchored := some sid }
  return { self with st }

-- The `Automaton` methods.

def nextState (self : DFA) (current : StateID) (input : UInt8) : StateID :=
  self.tt.table[current.asUsize + (self.byteClasses.get input).toNat]!

def nextEoiState (self : DFA) (current : StateID) : StateID :=
  self.tt.table[current.asUsize + self.byteClasses.eoi.asUsize]!

def matchLen (self : DFA) (id : StateID) : Nat := self.matchPatternLen id

def matchPattern (self : DFA) (id : StateID) (matchIndex : Nat) : PatternID :=
  if self.ms.patternLen == 1 then PatternID.ZERO
  else self.ms.patternId (self.matchStateIndex id) matchIndex

def startState (self : DFA) (config : Util.Start.Config) : Except StartError StateID := do
  let start ← match config.getLookBehind with
    | none => pure Start.text
    | some byte =>
      if !self.quitset.isEmpty && self.quitset.contains byte then throw (.quit byte)
      pure (self.st.startMap.get byte)
  self.st.start config.getAnchored start

def universalStartState (self : DFA) : Anchored → Option StateID
  | .no => self.st.universalStartUnanchored
  | .yes => self.st.universalStartAnchored
  | .pattern _ => none

instance : Automaton DFA where
  nextState := nextState
  nextStateUnchecked := nextState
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
  hasEmpty := fun d => d.flags.hasEmpty
  isUtf8 := fun d => d.flags.isUtf8
  isAlwaysStartAnchored := fun d => d.flags.isAlwaysStartAnchored
  accelerator := accelerator

/-- `write_to_len`. -/
def writeToLen (self : DFA) : Nat :=
  writeLabelLen LABEL + writeEndiannessCheckLen + writeVersionLen + 4 + self.flags.writeToLen +
    self.tt.writeToLen + self.st.writeToLen + self.ms.writeToLen + self.special.writeToLen +
    self.accels.writeToLen + self.quitset.writeToLen

/-- `write_to::<LE>`: the serialised DFA at `dst[off..]`, and the count written. -/
def writeTo (self : DFA) (dst : ByteArray) (off : Nat := 0) :
    Except SerializeError (ByteArray × Nat) := do
  let nwrite := self.writeToLen
  if dst.size - off < nwrite then throw (.bufferTooSmall "dense DFA")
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
  (dst, nw) := step (← self.ms.writeTo dst nw) nw
  (dst, nw) := step (← self.special.writeTo dst nw) nw
  (dst, nw) := step (← self.accels.writeTo dst nw) nw
  (dst, nw) := step (← self.quitset.writeTo dst nw) nw
  return (dst, nw - off)

/-- `to_bytes_little_endian`, without the padding Rust puts in front for alignment. -/
def toBytesLittleEndian (self : DFA) : ByteArray :=
  let buf := ByteArray.mk (Array.replicate self.writeToLen 0)
  match self.writeTo buf with
  | .ok (buf, _) => buf
  | .error e => panic! s!"{e}" -- unreachable: the buffer is `write_to_len` bytes

/-- Rust's `{:06?}` of a `usize`. -/
private def pad6 (n : Nat) : String :=
  let s := toString n
  "".pushn '0' (6 - s.length) ++ s

/-- Rust's `Debug`: premultiplied IDs when `alternate` (`{:#?}`), indices otherwise. -/
def toDebug (self : DFA) (alternate : Bool := false) : String := Id.run do
  let fmtId (id : StateID) := pad6 (if alternate then id.asUsize else self.toIndex id)
  let mut out := "dense::DFA(\n"
  for state in self.states do
    out := out ++ fmtStateIndicator self state.id ++ s!"{fmtId state.id}: " ++
      state.toDebug alternate ++ "\n"
  out := out ++ "\n"
  let mut i := 0
  for (startId, anchored, sty) in self.starts do
    if i % self.st.stride == 0 then
      out := out ++ match anchored with
        | .no => "START-GROUP(unanchored)\n"
        | .yes => "START-GROUP(anchored)\n"
        | .pattern pid => s!"START_GROUP(pattern: {repr pid})\n"
    out := out ++ s!"  {sty.toDebug} => {fmtId startId}\n"
    i := i + 1
  if self.patternLen > 1 then
    out := out ++ "\n"
    for k in [0:self.ms.len] do
      let pids := (self.ms.patternIdSlice k).map fun pid => s!"{repr pid}"
      out := out ++ s!"MATCH({fmtId (self.matchStateId k)}): " ++ ", ".intercalate pids.toList ++ "\n"
  out := out ++ s!"state length: {self.stateLen}\npattern length: {self.patternLen}\n" ++
    s!"flags: {self.flags.toDebug}\n)\n"
  return out

end DFA

end Dense

end Leangrep.RegexAutomata.Dfa
