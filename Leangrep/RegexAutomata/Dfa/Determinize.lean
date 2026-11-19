import Std.Data.HashMap
import Leangrep.RegexAutomata.Dfa.Dense
import Leangrep.RegexAutomata.Util.Determinize
import Leangrep.RegexAutomata.Nfa.Thompson.Compiler
import Leangrep.RegexAutomata.Nfa.Thompson.Builder

/-!
Port of `regex-automata-0.4.15/src/dfa/determinize.rs`: the powerset construction of a dense
DFA from a Thompson NFA, over the shared half in `Util/Determinize.lean`. Also the dense
`Builder` (`dense.rs:1133-1283`) and `DFA::new`, `new_many`, `always_match`, `never_match`
(`dense.rs:1394-1460`), which need the runner (see `Dfa/Dense.lean`).

Deliberate differences from Rust:
- The runner is a `StateT` over `Except BuildError`; the DFA it fills is part of its state.
- The cache is a `Std.HashMap` from state to ID. It is only looked up, never iterated, so the
  states are numbered in the order they are found, as in Rust.
- `memory_usage` counts the stack's length and the scratch builder's length where Rust
  counts their capacities (a Lean array has none). See the `ponytail` note there.
- `STUB` (P16.3): `minimize` set to true makes `build_from_nfa` return an error.
- No `Builder::build_from_nfa` logging.
-/
namespace Leangrep.RegexAutomata.Dfa
open Util.Alphabet (ByteSet)
open Util.Start (Start)
open Util.Determinize (StateBuilderEmpty StateBuilderNFA)
open Nfa.Thompson (NFA)
open Dense (DFA BuildError)

namespace Determinize

/-- The options of one determinization. -/
structure Config where
  matchKind : MatchKind := .leftmostFirst
  quit : ByteSet := ByteSet.empty
  dfaSizeLimit : Option Nat := none
  determinizeSizeLimit : Option Nat := none

/-- The determinizer's state: the DFA so far, the NFA-state set of each DFA state (by
index) and the map back, and scratch space. -/
structure Runner where
  config : Config
  nfa : NFA
  dfa : DFA
  builderStates : Array Util.Determinize.State
  cache : Std.HashMap Util.Determinize.State StateID
  memoryUsageState : Nat
  sparses : Util.SparseSets
  stack : Array StateID
  scratchStateBuilder : StateBuilderEmpty

abbrev RunM := StateT Runner (Except BuildError)

namespace Runner

/-- `memory_usage`: Rust's sizes (16 bytes for a `State`, 4 for a `StateID`). -/
def memoryUsage (self : Runner) : Nat :=
  self.builderStates.size * 16
  + self.cache.size * (16 + 4)
  + self.memoryUsageState
  -- ponytail: lengths, not Rust's capacities (which only grow); off by a few bytes from
  -- Rust near a limit. Track the largest length seen if a test needs the exact count.
  + self.stack.size * 4
  + self.scratchStateBuilder.capacity

def getStateBuilder : RunM StateBuilderEmpty :=
  modifyGet fun r => (r.scratchStateBuilder, { r with scratchStateBuilder := StateBuilderEmpty.new })

-- The two `take` functions move a field out of the state, so that the caller holds the only
-- reference and Lean updates it in place.
def takeDfa : RunM DFA := modifyGet fun r => (r.dfa, { r with dfa := default })
def takeScratch : RunM (Util.SparseSets × Array StateID) :=
  modifyGet fun r => ((r.sparses, r.stack), { r with sparses := ⟨default, default⟩, stack := #[] })

def putStateBuilder (builder : StateBuilderNFA) : RunM PUnit :=
  modify fun r => { r with scratchStateBuilder := builder.clear }

/-- `add_state`: a new DFA state for `builder`'s NFA states, its quit bytes going to the quit
state; then the size limits. -/
def addState (builder : StateBuilderNFA) : RunM StateID := do
  let (dfa, id) ← (← takeDfa).addEmptyState
  let quit := (← get).config.quit
  let mut dfa := dfa
  if !quit.isEmpty then
    for b in quit.iter do
      dfa := dfa.setTransition id (.u8 b) dfa.quitId
  let state := builder.toState
  modify fun r => { r with dfa, memoryUsageState := r.memoryUsageState + state.memoryUsage,
                           builderStates := r.builderStates.push state,
                           cache := r.cache.insert state id }
  putStateBuilder builder
  let r ← get
  if let some limit := r.config.dfaSizeLimit then
    if r.dfa.memoryUsage > limit then throw (.dfaExceededSizeLimit limit)
  if let some limit := r.config.determinizeSizeLimit then
    if r.memoryUsage > limit then throw (.determinizeExceededSizeLimit limit)
  return id

/-- `maybe_add_state`: the cached ID of `builder`'s state, or a new state. -/
def maybeAddState (builder : StateBuilderNFA) : RunM (StateID × Bool) := do
  if let some cachedId := (← get).cache.get? builder.toState then
    putStateBuilder builder
    return (cachedId, false)
  return (← addState builder, true)

/-- `cached_state`: the state reached from `dfaId` on `unit`, and whether it is new. -/
def cachedState (dfaId : StateID) (unit : Util.Alphabet.Unit) : RunM (StateID × Bool) := do
  let emptyBuilder ← getStateBuilder
  let (sparses, stack) ← takeScratch
  let r ← get
  let (builder, sparses, stack) := Util.Determinize.next r.nfa r.config.matchKind sparses
    stack r.builderStates[r.dfa.toIndex dfaId]! unit emptyBuilder
  modify fun r => { r with sparses, stack }
  maybeAddState builder

/-- `add_one_start`: the start state of `nfaStart` under the look-behind facts of `start`. -/
def addOneStart (nfaStart : StateID) (start : Start) : RunM (StateID × Bool) := do
  let builderMatches := (← getStateBuilder).intoMatches
  let (sparses, stack) ← takeScratch
  let nfa := (← get).nfa
  let builderMatches := Util.Determinize.setLookbehindFromStart nfa start builderMatches
  let (stack, set1) := Util.Determinize.epsilonClosure nfa nfaStart builderMatches.lookHave
    stack sparses.set1.clear
  modify fun r => { r with stack, sparses := { sparses with set1 } }
  let builder := Util.Determinize.addNfaStates nfa set1 builderMatches.intoNfa
  maybeAddState builder

def setStartState (anchored : Anchored) (start : Start) (id : StateID) : RunM PUnit :=
  modify fun r => { r with dfa := r.dfa.setStartState anchored start id }

/-- `add_start_group`: the start states of one anchored mode. A start configuration the
NFA's prefix assertions cannot tell apart shares the state of `NonWordByte`. -/
def addStartGroup (anchored : Anchored) (dfaStateIds : Array StateID) :
    RunM (Array StateID) := do
  let mut ids := dfaStateIds
  let nfa := (← get).nfa
  let nfaStart := match anchored with
    | .no => nfa.startUnanchored
    | .yes => nfa.startAnchored
    | .pattern pid => (nfa.startPattern pid).getD DEAD
  let (id, isNew) ← addOneStart nfaStart .nonWordByte
  setStartState anchored .nonWordByte id
  if isNew then ids := ids.push id
  if !nfa.lookSetPrefixAny.containsWord then
    setStartState anchored .wordByte id
  else
    let (id, isNew) ← addOneStart nfaStart .wordByte
    setStartState anchored .wordByte id
    if isNew then ids := ids.push id
  if !nfa.lookSetPrefixAny.containsAnchor then
    for s in #[Start.text, .lineLF, .lineCR, .customLineTerminator] do
      setStartState anchored s id
  else
    for s in #[Start.text, .lineLF, .lineCR, .customLineTerminator] do
      let (id, isNew) ← addOneStart nfaStart s
      setStartState anchored s id
      if isNew then ids := ids.push id
  return ids

/-- `add_all_starts`: unanchored, anchored, then each pattern's, as the DFA asks. -/
def addAllStarts : RunM (Array StateID) := do
  let r ← get
  let mut ids := #[]
  if r.dfa.startKind.hasUnanchored then ids ← addStartGroup .no ids
  if r.dfa.startKind.hasAnchored then ids ← addStartGroup .yes ids
  if r.dfa.startsForEachPattern then
    for pid in r.nfa.patterns do
      ids ← addStartGroup (.pattern pid) ids
  return ids

/-- `run`: every state reachable from the start states, then the shuffle. -/
def run : RunM PUnit := do
  let r ← get
  if r.nfa.lookSetAny.containsWordUnicode && !r.config.quit.containsRange 0x80 0xFF then
    throw BuildError.unsupportedDfaWordBoundaryUnicode
  let representatives := r.dfa.byteClasses.representatives
  let quit := r.config.quit
  let mut uncompiled ← addAllStarts
  while h : uncompiled.size > 0 do
    let dfaId := uncompiled[uncompiled.size - 1]
    uncompiled := uncompiled.pop
    for unit in representatives do
      if unit.asU8.any quit.contains then continue
      let (nextDfaId, isNew) ← cachedState dfaId unit
      let dfa := (← takeDfa).setTransition dfaId unit nextDfaId
      modify fun r => { r with dfa }
      if isNew then uncompiled := uncompiled.push nextDfaId
  let r ← get
  let mut matchMap := #[]
  for h : i in [0:r.builderStates.size] do
    if let some pids := r.builderStates[i].matchPatternIds then
      matchMap := matchMap.push (r.dfa.toStateId i, pids)
  let dfa ← match r.dfa.shuffle matchMap with
    | .ok d => pure d
    | .error e => throw e
  set { r with dfa, cache := {} }

end Runner

/-- `Config::run`: determinize `nfa` into `dfa`, which holds only the dead and quit states. -/
def Config.run (self : Config) (nfa : NFA) (dfa : DFA) : Except BuildError DFA := do
  let dead := Util.Determinize.State.dead
  let runner : Runner := {
    config := self, nfa, dfa, builderStates := #[dead, dead],
    cache := ({} : Std.HashMap _ _).insert dead DEAD, memoryUsageState := 0,
    sparses := Util.SparseSets.new nfa.states.size, stack := #[],
    scratchStateBuilder := StateBuilderEmpty.new }
  let ((), r) ← Runner.run.run runner
  return r.dfa

end Determinize

namespace Dense

/-- Builds dense DFAs: the DFA options and the Thompson compiler (with its parser). -/
structure Builder where
  config : Config := {}
  thompson : Nfa.Thompson.Compiler := {}
  deriving Inhabited

namespace Builder

def new : Builder := {}

def configure (self : Builder) (config : Config) : Builder :=
  { self with config := self.config.overwrite config }

def «syntax» (self : Builder) (config : SyntaxConfig) : Builder :=
  { self with thompson := self.thompson.syntax config }

def thompson' (self : Builder) (config : Nfa.Thompson.Config) : Builder :=
  { self with thompson := self.thompson.configure config }

/-- `build_from_nfa`. -/
def buildFromNfa (self : Builder) (nfa : NFA) : Except BuildError DFA := do
  let mut quitset := self.config.quitset.getD ByteSet.empty
  if self.config.getUnicodeWordBoundary && nfa.lookSetAny.containsWordUnicode then
    for b in [0x80:0x100] do
      quitset := quitset.add b.toUInt8
  let classes :=
    if !self.config.getByteClasses then Util.Alphabet.ByteClasses.singletons
    else
      let set := nfa.byteClassSet?
      let set := if !quitset.isEmpty then set.addSet quitset else set
      set.byteClasses
  let dfa ← DFA.initial classes nfa.patternLen self.config.getStarts nfa.lookMatcher
    self.config.getStartsForEachPattern quitset (Flags.fromNfa nfa)
  let mut dfa ← ({ matchKind := self.config.getMatchKind, quit := quitset,
                   dfaSizeLimit := self.config.getDfaSizeLimit,
                   determinizeSizeLimit := self.config.getDeterminizeSizeLimit } :
                  Determinize.Config).run nfa dfa
  if self.config.getMinimize then
    -- STUB (P16.3): minimization.
    throw (.unsupported "minimization is not ported yet (P16.3)")
  if self.config.getAccelerate then
    dfa ← dfa.accelerate
  if !self.config.getSpecializeStartStates then
    dfa := { dfa with special := dfa.special.setNoSpecialStartStates }
  return dfa.setUniversalStarts

/-- `build_many`: compile the patterns without captures, then determinize. -/
def buildMany (self : Builder) (patterns : Array String) : Except BuildError DFA := do
  let nfa ← (self.thompson.configure { whichCaptures := some .none }).buildMany patterns
    |>.mapError .nfa
  self.buildFromNfa nfa

def build (self : Builder) (pattern : String) : Except BuildError DFA :=
  self.buildMany #[pattern]

end Builder

namespace DFA

def new (pattern : String) : Except BuildError DFA := Builder.new.build pattern
def newMany (patterns : Array String) : Except BuildError DFA := Builder.new.buildMany patterns

/-- `always_match`: a DFA that matchMap every position. -/
def alwaysMatch : Except BuildError DFA := Builder.new.buildFromNfa NFA.alwaysMatch

/-- `never_match`: a DFA that matchMap nothing. -/
def neverMatch : Except BuildError DFA := Builder.new.buildFromNfa NFA.neverMatch

end DFA

end Dense

end Leangrep.RegexAutomata.Dfa
