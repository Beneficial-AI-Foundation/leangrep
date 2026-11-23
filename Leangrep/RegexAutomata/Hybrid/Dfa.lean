import Leangrep.RegexAutomata.Hybrid.Error
import Leangrep.RegexAutomata.Util.Alphabet
import Leangrep.RegexAutomata.Util.Start
import Leangrep.RegexAutomata.Util.Prefilter
import Leangrep.RegexAutomata.Util.Determinize.State
import Leangrep.RegexAutomata.Nfa.Thompson.Nfa
import Leangrep.RegexAutomata.Nfa.Thompson.Compiler

/-!
Port of `regex-automata-0.4.15/src/hybrid/dfa.rs`, the build half (P17.1): the lazy DFA
`DFA` (immutable: its options, the NFA, the byte classes, the start byte map, the quit set
and the cache capacity), its `Config` and `Builder`, `minimum_lazy_state_id` and
`minimum_cache_capacity`. The cache (`Cache`, `Lazy`, `LazyRef`, `StateSaver`), the start
states, the transitions and the searches come in P17.2 and P17.3 and are added to this file.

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
-/
namespace Leangrep.RegexAutomata.Hybrid
open Util.Alphabet (ByteClasses ByteSet)
open Util.Start (Start StartByteMap)
open Nfa.Thompson (NFA)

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
  let deadStateSize := Util.Determinize.State.dead.memoryUsage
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

end Leangrep.RegexAutomata.Hybrid
