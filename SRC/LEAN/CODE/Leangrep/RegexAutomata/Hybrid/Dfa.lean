import Std.Data.HashMap
import CODE.Leangrep.RegexAutomata.Hybrid.Error
import CODE.Leangrep.RegexAutomata.Util.Alphabet
import CODE.Leangrep.RegexAutomata.Util.Start
import CODE.Leangrep.RegexAutomata.Util.Prefilter
import CODE.Leangrep.RegexAutomata.Util.Determinize.State
import CODE.Leangrep.RegexAutomata.Util.Determinize
import CODE.Leangrep.RegexAutomata.Util.SparseSet
import CODE.Leangrep.RegexAutomata.Nfa.Thompson.Nfa
import CODE.Leangrep.RegexAutomata.Nfa.Thompson.Compiler

/-!
Port of `regex-automata-0.4.15/src/hybrid/dfa.rs`: the lazy DFA `DFA` (immutable: its
options, the NFA, the byte classes, the start byte map, the quit set and the cache capacity),
its `Config` and `Builder`, `minimum_lazy_state_id` and `minimum_cache_capacity` (P17.1); and
the `Cache`, the start states, the transitions and the clearing of the cache (P17.2): `Cache`,
`SearchProgress`, `StateSaver`, `Lazy` and `LazyRef`, and `DFA`'s `next_state`,
`next_state_untagged`, `next_eoi_state`, `start_state`, `start_state_forward`,
`start_state_reverse`, `match_len`, `match_pattern`, `create_cache` and `reset_cache`. The
searches come in P17.3, in `Hybrid/Search.lean`.

Deliberate differences from Rust:
- `Config` has public fields and getters, as the dense `Config` (P16.1), and no setters, with
  one exception: `prefilter`, whose Rust setter also decides `specialize_start_states`.
  Not ported: the `quit` setter and its panic (`quit_panics`, D-031): set `quitset`.
- `Builder.build_from_nfa` has no `debug!` line (D-031: the logging facade is not used here).
- `DFA.config()` and `DFA.builder()` are `Config.new` and `Builder.new`. `DFA.new`,
  `new_many`, `always_match` and `never_match` follow `Builder`, which they need.
- Sizes are those of the 64-bit reference build, as constants (`ID_SIZE`, `STATE_SIZE`,
  `NFA_STATE_ID_SIZE`): `minimum_cache_capacity` is Rust's sum exactly, so the capacity check
  fails at the same capacities (D-031).
- What Rust does through `&mut Cache` runs in `LazyM ε`, which is `ExceptT ε (StateM Cache)`:
  running one gives `(Except ε α, Cache)`, so a failed call (a give-up, a quit) still returns
  the cache it had built, as Rust's `&mut` does. `Lazy` and `LazyRef` are not types: their
  methods are functions of the DFA in that monad, or pure functions of the DFA and the cache.
  `Lazy`'s methods are in `namespace Lazy`, `LazyRef`'s in `namespace LazyRef`.
- `Cache` has no `stack` and no scratch state builder. The stack is empty between calls, so
  the cache keeps only what Rust adds to `memory_usage` for it, the `Vec`'s capacity
  (`stackCapacity`, modelled by `Util.Determinize.Stack`: PR-13, accepted as A-23); a clear and
  a `reset` keep it, as they keep Rust's `stack`. The scratch builder is not kept: it is always
  out of the cache when `memory_usage` is compared with the capacity (D-031), and its capacity
  is the one term of a reading of `memory_usage` after a search that the port lacks.
- The `assert!`s of `set_transition` and `set_start_state` (that an ID is valid) are not
  ported; `Array.set!` panics on an index out of range.
- `trace!` lines are not ported.
- `Cache.misses` counts the transition misses (the calls of `cache_next_state`): a test hook, not
  Rust's (P17.5).
- `Cache.search_update` and `search_finish` panic with no search in progress, as Rust's
  `expect` does.
- `add_state`, `next_state_id`, `try_clear_cache`, `clear_cache` and `init_cache` are not one
  mutual recursion (PLAN.md P19.13): a clear pushes the sentinels and the saved state with
  `pushState` and `nextStateIdFresh`, which never clear, where Rust calls `add_state`, which could
  clear again. The minimum cache capacity, checked when the DFA is built, leaves room for those
  states, so Rust's second clear is never taken. The five come in the reverse of Rust's order
  (Lean needs a definition before its use).
-/
namespace Leangrep.RegexAutomata.Hybrid
open Util.Alphabet (ByteClasses ByteSet)
open Util.Start (Start StartByteMap)
open Nfa.Thompson (NFA)
open Util (SparseSets)
open Util.Determinize (State StateBuilderEmpty StateBuilderNFA)

/-- The number of sentinel states every lazy DFA starts with: unknown, dead and quit. -/
def SENTINEL_STATES : Nat := 3

/-- The fewest states a cache must hold: the sentinels, one to save across a clear and one
more, so that adding a state after a clear cannot loop. -/
def MIN_STATES : Nat := SENTINEL_STATES + 2

/-- `size_of::<LazyStateID>()`. -/
def ID_SIZE : Nat := 4
/-- `size_of::<State>()`: an `Arc<[u8]>`, a pointer and a length. -/
def STATE_SIZE : Nat := 16
/-- `NFAStateID::SIZE`. -/
def NFA_STATE_ID_SIZE : Nat := 4

/-! ### Config -/

/-- The options of a lazy DFA. `none` means "not set": the getters give the default. -/
structure Config where
  matchKind : Option MatchKind := none
  /-- `Some None` is "set to no prefilter"; the setter tells it from "not set". -/
  pre : Option (Option Util.Prefilter) := none
  startsForEachPattern : Option Bool := none
  byteClasses : Option Bool := none
  unicodeWordBoundary : Option Bool := none
  quitset : Option ByteSet := none
  specializeStartStates : Option Bool := none
  cacheCapacity : Option Nat := none
  skipCacheCapacityCheck : Option Bool := none
  minimumCacheClearCount : Option (Option Nat) := none
  minimumBytesPerState : Option (Option Nat) := none
  deriving Inhabited

namespace Config

def new : Config := {}

def getMatchKind (self : Config) : MatchKind := self.matchKind.getD .leftmostFirst
def getPrefilter (self : Config) : Option Util.Prefilter := self.pre.getD none
def getStartsForEachPattern (self : Config) : Bool := self.startsForEachPattern.getD false
def getByteClasses (self : Config) : Bool := self.byteClasses.getD true
def getUnicodeWordBoundary (self : Config) : Bool := self.unicodeWordBoundary.getD false
def getQuit (self : Config) (byte : UInt8) : Bool := self.quitset.any (·.contains byte)
def getSpecializeStartStates (self : Config) : Bool := self.specializeStartStates.getD false
/-- Two MiB by default. -/
def getCacheCapacity (self : Config) : Nat := self.cacheCapacity.getD (2 * (1 <<< 20))
def getSkipCacheCapacityCheck (self : Config) : Bool := self.skipCacheCapacityCheck.getD false
def getMinimumCacheClearCount (self : Config) : Option Nat := self.minimumCacheClearCount.getD none
def getMinimumBytesPerState (self : Config) : Option Nat := self.minimumBytesPerState.getD none

/-- `prefilter`: set the prefilter (or none). If `specialize_start_states` was not set it
becomes whether a prefilter was given, `false` included. -/
def prefilter (self : Config) (pre : Option Util.Prefilter) : Config :=
  let self := { self with pre := some pre }
  if self.specializeStartStates.isNone then
    { self with specializeStartStates := some self.getPrefilter.isSome }
  else self

/-- `overwrite`: the options set in `o`, and for the others those of `self`. -/
def overwrite (self o : Config) : Config where
  matchKind := o.matchKind <|> self.matchKind
  pre := o.pre <|> self.pre
  startsForEachPattern := o.startsForEachPattern <|> self.startsForEachPattern
  byteClasses := o.byteClasses <|> self.byteClasses
  unicodeWordBoundary := o.unicodeWordBoundary <|> self.unicodeWordBoundary
  quitset := o.quitset <|> self.quitset
  specializeStartStates := o.specializeStartStates <|> self.specializeStartStates
  cacheCapacity := o.cacheCapacity <|> self.cacheCapacity
  skipCacheCapacityCheck := o.skipCacheCapacityCheck <|> self.skipCacheCapacityCheck
  minimumCacheClearCount := o.minimumCacheClearCount <|> self.minimumCacheClearCount
  minimumBytesPerState := o.minimumBytesPerState <|> self.minimumBytesPerState

/-- `quit_set_from_nfa`: the quit set, with every byte from 0x80 added when the NFA has a
Unicode word boundary and the heuristic is on. With it off, the set the caller gave must
already cover them, or the build fails. -/
def quitSetFromNfa (self : Config) (nfa : NFA) : Except BuildError ByteSet := do
  let mut quit := self.quitset.getD ByteSet.empty
  if nfa.lookSetAny.containsWordUnicode then
    if self.getUnicodeWordBoundary then
      for b in [0x80:0x100] do
        quit := quit.add b.toUInt8
    else if !quit.containsRange 0x80 0xFF then
      throw BuildError.unsupportedDfaWordBoundaryUnicode
  return quit

/-- `byte_classes_from_nfa`: the NFA's classes, split so that no quit byte shares a class
with a byte that is not one; one class per byte when the option is off. -/
def byteClassesFromNfa (self : Config) (nfa : NFA) (quit : ByteSet) : ByteClasses :=
  if !self.getByteClasses then ByteClasses.singletons
  else
    let set := nfa.byteClassSet?
    let set := if !quit.isEmpty then set.addSet quit else set
    set.byteClasses

end Config

/-! ### The minimum cache capacity -/

/-- `minimum_lazy_state_id`: the ID of the last of the `MIN_STATES` states, which has to fit. -/
def minimumLazyStateId (classes : ByteClasses) : Except LazyStateIDError LazyStateID :=
  let stride := 1 <<< classes.stride2
  LazyStateID.new ((MIN_STATES - 1) * stride)

/-- `minimum_cache_capacity`: the memory of a cache that holds `MIN_STATES` states, each of the
largest size (the worst case, not reachable) except the three sentinels. -/
def minimumCacheCapacity (nfa : NFA) (classes : ByteClasses) (startsForEachPattern : Bool) : Nat :=
  let stride := 1 <<< classes.stride2
  let statesLen := nfa.states.size
  let sparses := 2 * statesLen * NFA_STATE_ID_SIZE
  let trans := MIN_STATES * stride * ID_SIZE
  let starts := Start.len * ID_SIZE +
    (if startsForEachPattern then Start.len * nfa.patternLen * ID_SIZE else 0)
  let nonSentinel := MIN_STATES - SENTINEL_STATES
  -- A state's bytes: 5 of flags, 4 for the pattern count, 4 per pattern, and at worst 5 per
  -- NFA state (a varint).
  let deadStateSize := State.dead.memoryUsage
  let maxStateSize := 5 + 4 + (nfa.patternLen * 4) + (statesLen * 5)
  let states := (SENTINEL_STATES * (STATE_SIZE + deadStateSize)) +
    (nonSentinel * (STATE_SIZE + maxStateSize))
  let statesToSid := (MIN_STATES * STATE_SIZE) + (MIN_STATES * ID_SIZE)
  let stack := statesLen * NFA_STATE_ID_SIZE
  let scratchStateBuilder := maxStateSize
  trans + starts + states + statesToSid + sparses + stack + scratchStateBuilder

namespace Config

/-- `get_minimum_cache_capacity`: the least capacity `nfa` builds with under this `Config`. -/
def getMinimumCacheCapacity (self : Config) (nfa : NFA) : Except BuildError Nat := do
  let quitset ← self.quitSetFromNfa nfa
  let classes := self.byteClassesFromNfa nfa quitset
  return minimumCacheCapacity nfa classes self.getStartsForEachPattern

end Config

/-! ### The DFA -/

/-- A lazy DFA: immutable. Everything a search builds lives in its `Cache` (P17.2). -/
structure DFA where
  config : Config
  nfa : NFA
  stride2 : Nat
  startMap : StartByteMap
  classes : ByteClasses
  quitset : ByteSet
  /-- The configured capacity, or the minimum when that was below it and the check was
  skipped. -/
  cacheCapacity : Nat
  deriving Inhabited

namespace DFA

@[inline]
def patternLen (self : DFA) : Nat := self.nfa.patternLen
def byteClasses (self : DFA) : ByteClasses := self.classes
def getConfig (self : DFA) : Config := self.config
def getNfa (self : DFA) : NFA := self.nfa
def stride (self : DFA) : Nat := 1 <<< self.stride2

/-- `memory_usage`: 0. The only heap memory is the NFA's, which is shared (Rust's comment). -/
def memoryUsage (_ : DFA) : Nat := 0

end DFA

/-! ### Builder -/

/-- Builds lazy DFAs: the options and the Thompson compiler (with its parser). -/
structure Builder where
  config : Config := {}
  thompson : Nfa.Thompson.Compiler := {}
  deriving Inhabited

namespace Builder

def new : Builder := {}

/-- `configure`: the options set in `config`, and for the others the builder's. -/
def configure (self : Builder) (config : Config) : Builder :=
  { self with config := self.config.overwrite config }

def «syntax» (self : Builder) (config : SyntaxConfig) : Builder :=
  { self with thompson := self.thompson.syntax config }

def thompson' (self : Builder) (config : Nfa.Thompson.Config) : Builder :=
  { self with thompson := self.thompson.configure config }

/-- `build_from_nfa`, in Rust's order: the quit set, the byte classes, the cache capacity
against the minimum, the state ID space. -/
def buildFromNfa (self : Builder) (nfa : NFA) : Except BuildError DFA := do
  let quitset ← self.config.quitSetFromNfa nfa
  let classes := self.config.byteClassesFromNfa nfa quitset
  let minCache := minimumCacheCapacity nfa classes self.config.getStartsForEachPattern
  let mut cacheCapacity := self.config.getCacheCapacity
  if cacheCapacity < minCache then
    if self.config.getSkipCacheCapacityCheck then
      cacheCapacity := minCache
    else
      throw (.insufficientCacheCapacity minCache cacheCapacity)
  if let .error err := minimumLazyStateId classes then
    throw (.insufficientStateIdCapacity err)
  return { config := self.config, nfa, stride2 := classes.stride2,
           startMap := StartByteMap.new nfa.lookMatcher, classes, quitset, cacheCapacity }

/-- `build_many`: compile the patterns without captures (a DFA has none), then
`build_from_nfa`. -/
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

/-- `always_match`: a DFA that matches the empty string at every position. -/
def alwaysMatch : Except BuildError DFA := Builder.new.buildFromNfa NFA.alwaysMatch

/-- `never_match`: a DFA that matches nothing. -/
def neverMatch : Except BuildError DFA := Builder.new.buildFromNfa NFA.neverMatch

end DFA

/-! ### The cache -/

/-- `SearchProgress`: where the search in progress began and where it has got to (`at` in
Rust). It is read only by `Cache.searchTotalLen`, for `try_clear_cache`'s efficiency test. -/
structure SearchProgress where
  start : Nat
  pos : Nat
  deriving Inhabited

namespace SearchProgress

/-- The distance between the two, whichever way the search goes. -/
@[inline]
def len (self : SearchProgress) : Nat :=
  if self.start ≤ self.pos then self.pos - self.start else self.start - self.pos

end SearchProgress

/-- `StateSaver`: how a state survives a cache clear. `toSave` is set before an insertion that
might clear the cache; the clear adds the state back and sets `saved` with its new ID;
`savedStateId` reads either. -/
inductive StateSaver where
  | none
  | toSave (id : LazyStateID) (state : State)
  | saved (id : LazyStateID)
  deriving Inhabited

/-- Everything a search builds: the transition table (one row of `stride` IDs per state), the
start table, the states in ID order, the map from state to ID, and the determinizer's sparse
sets. A fresh cache comes from `Cache.new`. -/
structure Cache where
  trans : Array LazyStateID := #[]
  starts : Array LazyStateID := #[]
  states : Array State := #[]
  -- Looked up and inserted into, never iterated, as in `Dfa/Determinize.lean`.
  statesToId : Std.HashMap State LazyStateID := {}
  sparses : SparseSets
  stateSaver : StateSaver := .none
  memoryUsageState : Nat := 0
  clearCount : Nat := 0
  bytesSearched : Nat := 0
  progress : Option SearchProgress := none
  /-- The capacity of Rust's `stack` (`Vec<StateID>`) after the closures computed so far,
  from `Util.Determinize.Stack`: 0 in a new cache, kept by a clear and by `reset`. -/
  stackCapacity : Nat := 0
  /-- Transition misses: the calls of `cacheNextState` since the cache was made. Not Rust's, and
  never cleared (not by a clear, not by `reset`): a test hook, so that a test can say that a
  second search took no miss (P17.5). -/
  misses : Nat := 0
  deriving Inhabited

/-- What Rust does through `&mut Cache`: an operation that can fail with `ε` and keeps the
cache either way. -/
abbrev LazyM (ε : Type) := ExceptT ε (StateM Cache)

/-- Run a `LazyM` on a cache: its result and the cache it left. -/
def LazyM.runOn (x : LazyM ε α) (cache : Cache) : Except ε α × Cache :=
  Id.run (x.run.run cache)

namespace Cache

/-- `memory_usage`, without the scratch builder's capacity (see the header). -/
def memoryUsage (self : Cache) : Nat :=
  self.trans.size * ID_SIZE
  + self.starts.size * ID_SIZE
  + self.states.size * STATE_SIZE
  + self.statesToId.size * (STATE_SIZE + ID_SIZE)
  + self.sparses.memoryUsage
  + self.stackCapacity * ID_SIZE
  + self.memoryUsageState

/-- `search_start`: a search begins at `pos`. One not finished is finished at once. -/
@[inline]
def searchStart (pos : Nat) : StateM Cache Unit :=
  modify fun c =>
    let bytes := match c.progress with
      | some p => c.bytesSearched + p.len
      | none => c.bytesSearched
    { c with bytesSearched := bytes, progress := some ⟨pos, pos⟩ }

/-- `search_update`: the search in progress has reached `pos`. -/
@[inline]
def searchUpdate (pos : Nat) : StateM Cache Unit :=
  modify fun c =>
    match c.progress with
    | some p => { c with progress := some { p with pos } }
    | none => panic! "no in-progress search to update" -- unreachable: the search loop calls searchStart first

/-- `search_finish`: the search in progress ended at `pos`; its length is counted. -/
@[inline]
def searchFinish (pos : Nat) : StateM Cache Unit :=
  modify fun c =>
    match c.progress with
    | some p => { c with bytesSearched := c.bytesSearched + { p with pos }.len, progress := none }
    | none => panic! "no in-progress search to finish" -- unreachable: the search loop calls searchStart first

/-- `search_total_len`: the bytes searched since the last clear, the search in progress
included. -/
def searchTotalLen (self : Cache) : Nat :=
  self.bytesSearched + (self.progress.map (·.len)).getD 0

end Cache

/-! ### `LazyRef`: what only reads the cache -/

namespace DFA

/-- `unknown_id`: offset 0, tagged unknown. -/
def unknownId (_ : DFA) : LazyStateID := (LazyStateID.newUnchecked 0).toUnknown
/-- `dead_id`: one stride in, tagged dead. -/
def deadId (self : DFA) : LazyStateID := (LazyStateID.newUnchecked (1 <<< self.stride2)).toDead
/-- `quit_id`: two strides in, tagged quit. -/
def quitId (self : DFA) : LazyStateID := (LazyStateID.newUnchecked (2 <<< self.stride2)).toQuit

def isSentinel (self : DFA) (id : LazyStateID) : Bool :=
  id == self.unknownId || id == self.deadId || id == self.quitId

/-- `get_cached_state`. -/
def getCachedState (self : DFA) (cache : Cache) (sid : LazyStateID) : State :=
  cache.states[sid.asUsizeUntagged >>> self.stride2]!

/-- `memory_usage_for_one_more_state`: a row of the table, a slot in `states` and in the map,
and the state's own bytes. -/
def memoryUsageForOneMoreState (self : DFA) (stateHeapSize : Nat) : Nat :=
  self.stride * ID_SIZE + STATE_SIZE + (STATE_SIZE + ID_SIZE) + stateHeapSize

/-- `state_fits_in_cache`, for a state of `stateHeapSize` bytes. (Rust has a version for a
state and one for a builder; both come to this.) -/
def stateFitsInCache (self : DFA) (cache : Cache) (stateHeapSize : Nat) : Bool :=
  cache.memoryUsage + self.memoryUsageForOneMoreState stateHeapSize ≤ self.cacheCapacity

/-- `get_cached_start_id`: the start table's entry for this mode and configuration (the unknown
ID if not computed yet), the dead ID for a pattern the DFA does not have. -/
@[inline]
def getCachedStartId (self : DFA) (cache : Cache) (anchored : Anchored) (start : Start) :
    Except StartError LazyStateID :=
  let startIndex := start.asUsize
  match anchored with
  | .no => .ok cache.starts[startIndex]!
  | .yes => .ok cache.starts[Start.len + startIndex]!
  | .pattern pid =>
    if !self.config.getStartsForEachPattern then .error (.unsupportedAnchored anchored)
    else if pid.asUsize ≥ self.patternLen then .ok self.deadId
    else .ok cache.starts[2 * Start.len + Start.len * pid.asUsize + startIndex]!

end DFA

/-! ### `Lazy`: what builds the cache -/

namespace Lazy

/-- `set_transition`. -/
def setTransition (dfa : DFA) (from_ : LazyStateID) (unit : Util.Alphabet.Unit)
    (to : LazyStateID) : StateM Cache Unit :=
  let offset := from_.asUsizeUntagged + dfa.classes.getByUnit unit
  modify fun c => { c with trans := c.trans.set! offset to }

/-- `set_all_transitions`: one transition per byte class and for end of input. -/
def setAllTransitions (dfa : DFA) (from_ to : LazyStateID) : StateM Cache Unit := do
  for unit in dfa.classes.representatives do
    setTransition dfa from_ unit to

/-- `set_start_state`. -/
def setStartState (_dfa : DFA) (anchored : Anchored) (start : Start) (id : LazyStateID) :
    StateM Cache Unit :=
  let startIndex := start.asUsize
  let index := match anchored with
    | .no => startIndex
    | .yes => Start.len + startIndex
    | .pattern pid => 2 * Start.len + Start.len * pid.asUsize + startIndex
  modify fun c => { c with starts := c.starts.set! index id }

/-- `save_state`: remember `id` and its state, which a clear in the next call may move. -/
def saveState (dfa : DFA) (id : LazyStateID) : StateM Cache Unit :=
  modify fun c => { c with stateSaver := .toSave id (dfa.getCachedState c id) }

/-- `saved_state_id`: the saved state's ID, as it is now; the saver is empty afterwards. -/
def savedStateId : StateM Cache LazyStateID := do
  let saver := (← get).stateSaver
  modify fun c => { c with stateSaver := .none }
  match saver with
  | .none => panic! "state saver does not have saved state ID" -- unreachable: cacheNextState saves first
  | .saved id | .toSave id _ => pure id

/-- `next_state_id` right after a clear (Lean only): the table is then far below `MAX`. -/
def nextStateIdFresh : LazyM CacheError LazyStateID := do
  match LazyStateID.new (← get).trans.size with
  | .ok sid => pure sid
  | .error _ => panic! "an empty table has no ID beyond MAX" -- unreachable: the builder checked that MIN_STATES IDs fit

/-- The part of `add_state` after room is made and the ID taken (Lean only): extend the table
with a row of unknown transitions, set the quit transitions, and record the state. A match
state's ID is tagged here. -/
def pushState (dfa : DFA) (state : State) (id : LazyStateID) : LazyM CacheError LazyStateID := do
  let mut id := id
  if state.isMatch then id := id.toMatch
  modify fun c => { c with trans := c.trans ++ Array.replicate dfa.stride dfa.unknownId }
  -- No quit transitions for a sentinel: the quit state may not exist yet.
  if !dfa.quitset.isEmpty && !dfa.isSentinel id then
    for b in dfa.quitset.iter do
      setTransition dfa id (.u8 b) dfa.quitId
  modify fun c => { c with
    memoryUsageState := c.memoryUsageState + state.memoryUsage
    states := c.states.push state
    statesToId := c.statesToId.insert state id }
  return id

/-- `init_cache`: room for the start states, and the three sentinels, all the dead state, each
looping to itself; only the dead one is in the map. Rust adds the sentinels with `add_state`,
which clears the cache when a state does not fit; right after a clear they always fit (the
minimum cache capacity, checked when the DFA is built, counts them), so they are pushed
directly, and the clear and the add are not mutually recursive. -/
def initCache (dfa : DFA) : LazyM CacheError Unit := do
  let mut startsLen := Start.len * 2
  if dfa.config.getStartsForEachPattern then
    startsLen := startsLen + Start.len * dfa.patternLen
  modify fun c => { c with starts := c.starts ++ Array.replicate startsLen dfa.unknownId }
  let dead := State.dead
  let unkId ← pushState dfa dead (← nextStateIdFresh).toUnknown
  let deadId ← pushState dfa dead (← nextStateIdFresh).toDead
  let quitId ← pushState dfa dead (← nextStateIdFresh).toQuit
  -- `assert_eq!`s of Rust: the IDs are the ones `unknownId`, `deadId` and `quitId` give.
  if unkId != dfa.unknownId || deadId != dfa.deadId || quitId != dfa.quitId then
    panic! "the sentinel states have the wrong IDs" -- unreachable: they are the first three states added
  setAllTransitions dfa unkId unkId
  setAllTransitions dfa deadId deadId
  setAllTransitions dfa quitId quitId
  -- The dead state is the one a state with no NFA states must map to.
  modify fun c => { c with statesToId := c.statesToId.insert dead deadId }

/-- `clear_cache`: empty the tables, count the clear, restart the bytes-searched count, put the
sentinels back and then the state that was saved, under its new ID (pushed directly, as in
`initCache`: the minimum capacity leaves room for it). -/
def clearCache (dfa : DFA) : LazyM CacheError Unit := do
  modify fun c => { c with
    trans := #[], starts := #[], states := #[], statesToId := {}, memoryUsageState := 0
    clearCount := c.clearCount + 1
    bytesSearched := 0
    progress := c.progress.map fun p => { p with start := p.pos } }
  initCache dfa
  -- `take_to_save`: a `saved` or empty saver is emptied too.
  let saver := (← get).stateSaver
  modify fun c => { c with stateSaver := .none }
  if let .toSave oldId state := saver then
    -- A sentinel is never saved: nothing leaves one.
    let id ← nextStateIdFresh
    let newId ← pushState dfa state (if oldId.isStart then id.toStart else id)
    modify fun c => { c with stateSaver := .saved newId }

/-- `try_clear_cache`: clear, unless the DFA has cleared `minimum_cache_clear_count` times
already and either has no `minimum_bytes_per_state` or has searched fewer bytes since the last
clear than that many per state: then fail. -/
def tryClearCache (dfa : DFA) : LazyM CacheError Unit := do
  let c := dfa.config
  let cache ← get
  if let some minCount := c.getMinimumCacheClearCount then
    if cache.clearCount ≥ minCount then
      if let some minBytesPer := c.getMinimumBytesPerState then
        -- `saturating_mul` in Rust; a `Nat` does not overflow.
        if cache.searchTotalLen < minBytesPer * cache.states.size then
          throw CacheError.badEfficiency
      else
        throw CacheError.tooManyCacheClears
  clearCache dfa

/-- `next_state_id`: the next ID is the table's size; if that is beyond `MAX`, clear first. -/
def nextStateId (dfa : DFA) : LazyM CacheError LazyStateID := do
  match LazyStateID.new (← get).trans.size with
  | .ok sid => pure sid
  | .error _ =>
    tryClearCache dfa
    nextStateIdFresh

/-- `add_state`: make room (clearing the cache if the state does not fit), take the next ID,
and push the state (`pushState`). `idmap` tags the ID (start, or a sentinel's tag). -/
def addState (dfa : DFA) (state : State) (idmap : LazyStateID → LazyStateID) :
    LazyM CacheError LazyStateID := do
  if !dfa.stateFitsInCache (← get) state.memoryUsage then
    tryClearCache dfa
  -- After the clear, which may empty the table: an ID made before it would be bunk.
  pushState dfa state (idmap (← nextStateId dfa))

/-- `reset_cache`: as a new cache for `dfa`, with the sparse sets sized for its NFA. -/
def resetCache (dfa : DFA) : StateM Cache Unit := do
  modify fun c => { c with stateSaver := .none }
  match ← (clearCache dfa).run with
  | .ok _ => pure ()
  | .error _ => panic! "clearing the cache failed" -- unreachable: init_cache's states fit (the builder checked)
  modify fun c => { c with
    sparses := c.sparses.resize dfa.nfa.states.size
    clearCount := 0
    progress := none }

/-- `add_builder_state`: the ID of the state if the cache has it, else add it. -/
def addBuilderState (dfa : DFA) (builder : StateBuilderNFA) (idmap : LazyStateID → LazyStateID) :
    LazyM CacheError LazyStateID := do
  match (← get).statesToId.get? ⟨builder.asBytes⟩ with
  | some cachedId => pure cachedId
  | none => addState dfa builder.toState idmap

/-- `cache_next_state`: determinize `current` on `unit`, find or add the state, and write the
transition. If adding might clear the cache, `current` is saved first and its ID read back
after, since a clear may give its old offset to another state. -/
def cacheNextState (dfa : DFA) (current : LazyStateID) (unit : Util.Alphabet.Unit) :
    LazyM CacheError LazyStateID := do
  let mut current := current
  modify fun c => { c with misses := c.misses + 1 }
  -- The sparse sets are taken out of the cache so that `next` does not copy them.
  let sparses ← modifyGet fun c => (c.sparses, { c with sparses := default })
  let state := dfa.getCachedState (← get) current
  let (builder, sparses, stack) :=
    Util.Determinize.next dfa.nfa dfa.config.getMatchKind sparses { cap := (← get).stackCapacity }
      state unit StateBuilderEmpty.new
  modify fun c => { c with sparses, stackCapacity := stack.cap }
  -- A state is not saved every time: it is costly. Only when the next state might clear.
  let saving := !dfa.stateFitsInCache (← get) builder.asBytes.size
    || (← get).trans.size ≥ LazyStateID.MAX
  if saving then saveState dfa current
  let next ← addBuilderState dfa builder id
  if saving then current ← savedStateId
  setTransition dfa current unit next
  return next

/-- `cache_start_one`: the start state of one NFA start state and `Start` configuration. -/
def cacheStartOne (dfa : DFA) (nfaStartId : StateID) (start : Start) :
    LazyM CacheError LazyStateID := do
  let builderMatches := Util.Determinize.setLookbehindFromStart dfa.nfa start
    StateBuilderEmpty.new.intoMatches
  let sparses ← modifyGet fun c => (c.sparses, { c with sparses := default })
  let (stack, set1) := Util.Determinize.epsilonClosure dfa.nfa nfaStartId builderMatches.lookHave
    { cap := (← get).stackCapacity } sparses.set1.clear
  let builder := Util.Determinize.addNfaStates dfa.nfa set1 builderMatches.intoNfa
  modify fun c => { c with sparses := { sparses with set1 }, stackCapacity := stack.cap }
  let tagStarts := dfa.config.getSpecializeStartStates
  addBuilderState dfa builder fun id => if tagStarts then id.toStart else id

/-- `cache_start_group`: compute, store and return a start state. -/
def cacheStartGroup (dfa : DFA) (anchored : Anchored) (start : Start) :
    LazyM StartError LazyStateID := do
  let nfaStartId ← match anchored with
    | .no => pure (some dfa.nfa.startUnanchored)
    | .yes => pure (some dfa.nfa.startAnchored)
    | .pattern pid =>
      if !dfa.config.getStartsForEachPattern then throw (.unsupportedAnchored anchored)
      else pure (dfa.nfa.startPattern pid)
  match nfaStartId with
  | none => return dfa.deadId
  | some nfaStartId =>
    let id ← ExceptT.adapt StartError.cache (cacheStartOne dfa nfaStartId start)
    setStartState dfa anchored start id
    return id

end Lazy

/-! ### The cache, from the DFA -/

namespace Cache

/-- `Cache::new`: a cache for `dfa`, with the sentinels in it. -/
def new (dfa : DFA) : Cache :=
  let cache : Cache := { sparses := SparseSets.new dfa.nfa.states.size }
  match (Lazy.initCache dfa).runOn cache with
  | (.ok _, cache) => cache
  | (.error _, _) =>
    panic! "a new cache does not hold the sentinel states" -- unreachable: the builder checked that the capacity holds the three sentinels

/-- `Cache::reset`: as a new cache for `dfa`, keeping what can be kept. -/
def reset (self : Cache) (dfa : DFA) : Cache :=
  Id.run ((Lazy.resetCache dfa).run self) |>.2

end Cache

namespace DFA

/-- `create_cache`. -/
def createCache (self : DFA) : Cache := Cache.new self

/-- `reset_cache`. -/
def resetCache (self : DFA) (cache : Cache) : Cache := cache.reset self

/-- `next_state`: the state after `input` from `current`, computed (and cached) if the table
does not have it. `current` must be a valid ID of this cache, tagged or not. -/
@[inline]
def nextState (self : DFA) (current : LazyStateID) (input : UInt8) :
    LazyM CacheError LazyStateID := do
  let cls := (self.classes.get input).toNat
  let sid := (← get).trans[current.asUsizeUntagged + cls]!
  if !sid.isUnknown then return sid
  Lazy.cacheNextState self current (.u8 input)

/-- `next_state_untagged`: the table's entry, which may be the unknown ID, for an untagged
`current`. Does not change the cache. -/
def nextStateUntagged (self : DFA) (cache : Cache) (current : LazyStateID) (input : UInt8) :
    LazyStateID :=
  cache.trans[current.asUsizeUnchecked + (self.classes.get input).toNat]!

/-- `next_eoi_state`: as `nextState` on the end of input. -/
@[inline]
def nextEoiState (self : DFA) (current : LazyStateID) : LazyM CacheError LazyStateID := do
  let eoi := self.classes.eoi
  let sid := (← get).trans[current.asUsizeUntagged + eoi.asUsize]!
  if !sid.isUnknown then return sid
  Lazy.cacheNextState self current eoi

/-- `start_state`: the start state for a look-behind byte and an anchored mode. -/
@[inline]
def startState (self : DFA) (config : Util.Start.Config) : LazyM StartError LazyStateID := do
  let anchored := config.getAnchored
  let start ← match config.getLookBehind with
    | none => pure Start.text
    | some byte =>
      if !self.quitset.isEmpty && self.quitset.contains byte then throw (.quit byte)
      else pure (self.startMap.get byte)
  let startId ← liftM (self.getCachedStartId (← get) anchored start : Except StartError LazyStateID)
  if !startId.isUnknown then return startId
  Lazy.cacheStartGroup self anchored start

/-- `start_state_forward`: the start state of a forward search of `input`. -/
@[inline]
def startStateForward (self : DFA) (input : Input) : LazyM MatchError LazyStateID :=
  ExceptT.adapt (fun err => match err with
    | .cache _ => MatchError.gaveUp input.start
    | .quit byte => MatchError.quit byte (input.start - 1)
    | .unsupportedAnchored mode => MatchError.unsupportedAnchored mode)
    (self.startState (Util.Start.Config.fromInputForward input))

/-- `start_state_reverse`: the start state of a reverse search of `input`. -/
@[inline]
def startStateReverse (self : DFA) (input : Input) : LazyM MatchError LazyStateID :=
  ExceptT.adapt (fun err => match err with
    | .cache _ => MatchError.gaveUp input.end
    | .quit byte => MatchError.quit byte input.end
    | .unsupportedAnchored mode => MatchError.unsupportedAnchored mode)
    (self.startState (Util.Start.Config.fromInputReverse input))

/-- `match_len`: the number of patterns that match in a match state. -/
def matchLen (self : DFA) (cache : Cache) (id : LazyStateID) : Nat :=
  if !id.isMatch then panic! "matchLen of a state that is not a match state" -- unreachable: callers test isMatch
  else (self.getCachedState cache id).matchLen

/-- `match_pattern`: the pattern of the `matchIndex`th match of a match state. -/
@[inline]
def matchPattern (self : DFA) (cache : Cache) (id : LazyStateID) (matchIndex : Nat) : PatternID :=
  -- The common case of one pattern skips the state's bytes.
  if self.patternLen == 1 then PatternID.ZERO
  else (self.getCachedState cache id).matchPattern matchIndex

end DFA

end Leangrep.RegexAutomata.Hybrid
