import Leangrep.RegexAutomata.Nfa.Thompson.Compiler
import Leangrep.RegexAutomata.Util.SparseSet
import Leangrep.RegexAutomata.Util.Empty
import Leangrep.RegexAutomata.Util.Iter

/-!
Port of `regex-automata-0.4.15/src/nfa/thompson/pikevm.rs`: the PikeVM, a simulation of the
Thompson NFA that tracks every active state at once, with capture slots per state.

Names (D-021): the module is named after its main type, so `PikeVM` is
`Leangrep.RegexAutomata.Nfa.Thompson.PikeVM`, and `Config`, `Builder` and `Cache` live in its
namespace.

Deliberate differences from Rust:
- Order: Lean needs a definition before its use, so much of the file runs the other way
  from `pikevm.rs`. The `PikeVM` structure comes before its `Builder`, whose `build*`
  methods go callee first (`build_from_nfa`, `build_many`, `build`). `FollowEpsilon`,
  `SlotTable`, `ActiveStates` and `Cache` (last in Rust) come before the `PikeVM` methods.
  Of those, the private search helpers come first, callee before caller
  (`epsilon_closure_explore`, `epsilon_closure`, `next`, `nexts`, `start_config`,
  `search_imp`, `search_slots_imp`), then `search_slots` and `search`, then `is_match`,
  `find` and `captures`, which Rust puts first, and the iterators last.
- The search functions run in `StateM Cache` (Rust: a `&mut Cache` argument). `search_slots`
  takes the slots and returns them filled with the result.
- `epsilon_closure` takes the slots of the state it starts from as a copy (Rust: a slice into
  the current slot table, or the always-absent tail of the next one). Every slot the closure
  writes it restores before it returns, so the copy and the slice end up the same. The
  always-absent slots are a new array of `none`s.
- `Config` has no prefilter (Phase 12, D-013); the search loop's prefilter skip is left out.
- `build_from_nfa` does not check that the Unicode word data is available: it always is
  (`Util/Look.lean`).
- `find_iter` and `captures_iter` return iterator values (`FindMatches`, `CapturesMatches`)
  whose `next` runs in `StateM Cache` and returns the item and the rest; `toArray` collects
  at most `limit` items (Rust: `.take(limit).collect()`).
- Not ported: `which_overlapping_matches` and its helpers (overlapping search; nothing in
  ripgrep uses it, and its suite tests are skipped, PLAN.md P3.10); `memory_usage`; the
  `instrument!` counters (a debugging feature).
-/
namespace Leangrep.RegexAutomata.Nfa.Thompson
open Util (SparseSet Captures)

/-- The configuration of a PikeVM; `none` means "not set" (the getter gives the default). -/
structure PikeVM.Config where
  matchKind : Option MatchKind := none
  deriving Inhabited

namespace PikeVM.Config

def new : Config := {}
def getMatchKind (self : Config) : MatchKind := self.matchKind.getD .leftmostFirst
/-- The options set in `o`, and for the others those of `self`. -/
def overwrite (self o : Config) : Config := { matchKind := o.matchKind <|> self.matchKind }

end PikeVM.Config

/-- A PikeVM over a Thompson NFA. -/
structure PikeVM where
  config : PikeVM.Config
  nfa : NFA
  deriving Inhabited

/-- Builds a PikeVM from patterns (through the Thompson compiler) or from an NFA. -/
structure PikeVM.Builder where
  config : PikeVM.Config := {}
  thompson : Compiler := {}
  deriving Inhabited

namespace PikeVM.Builder

def new : Builder := {}

def buildFromNfa (self : Builder) (nfa : NFA) : Except BuildError PikeVM :=
  pure { config := self.config, nfa }

def buildMany (self : Builder) (patterns : Array String) : Except BuildError PikeVM := do
  self.buildFromNfa (← self.thompson.buildMany patterns)

def build (self : Builder) (pattern : String) : Except BuildError PikeVM :=
  self.buildMany #[pattern]

def configure (self : Builder) (config : Config) : Builder :=
  { self with config := self.config.overwrite config }

/-- Apply the parser options in `config`. -/
def «syntax» (self : Builder) (config : SyntaxConfig) : Builder :=
  { self with thompson := self.thompson.syntax config }

/-- Apply the Thompson compiler options set in `config`. -/
def thompson? (self : Builder) (config : Thompson.Config) : Builder :=
  { self with thompson := self.thompson.configure config }

end PikeVM.Builder

/-- A frame of the explicit stack of the epsilon closure. -/
inductive PikeVM.FollowEpsilon where
  /-- Explore the epsilon transitions of this state. -/
  | explore (sid : StateID)
  /-- Put `offset` back into capture slot `slot`. -/
  | restoreCapture (slot : Nat) (offset : Option Nat)
  deriving Inhabited

/-- The capture slots of every active state, `slotsPerState` per state, followed by room for
one more set of slots (the always-absent ones). Only the first `slotsForCaptures` slots of
each state are used in a search: as many as the caller asked for. -/
structure PikeVM.SlotTable where
  table : Array (Option Nat) := #[]
  slotsPerState : Nat := 0
  slotsForCaptures : Nat := 0
  deriving Inhabited

namespace PikeVM.SlotTable

def reset (_ : SlotTable) (re : PikeVM) : SlotTable :=
  let slotsPerState := re.nfa.groupInfo.slotLen
  let slotsForCaptures := max slotsPerState (re.nfa.patternLen * 2)
  let len := re.nfa.states.size * slotsPerState + slotsForCaptures
  { table := Array.replicate len none, slotsPerState, slotsForCaptures }

def setupSearch (self : SlotTable) (capturesSlotLen : Nat) : SlotTable :=
  { self with slotsForCaptures := capturesSlotLen }

/-- A copy of the slots of state `sid`. -/
def forState (self : SlotTable) (sid : StateID) : Array (Option Nat) :=
  let i := sid.asUsize * self.slotsPerState
  self.table.extract i (i + self.slotsForCaptures)

/-- Overwrite the slots of state `sid` with `slots` (Rust: `copy_from_slice`). -/
def setForState (self : SlotTable) (sid : StateID) (slots : Array (Option Nat)) : SlotTable :=
  let i := sid.asUsize * self.slotsPerState
  let table := (List.range self.slotsForCaptures).foldl (fun t j => t.set! (i + j) slots[j]!) self.table
  { self with table }

end PikeVM.SlotTable

/-- A set of active states with their capture slots. -/
structure PikeVM.ActiveStates where
  set : SparseSet
  slotTable : SlotTable
  deriving Inhabited

namespace PikeVM.ActiveStates

def reset (self : ActiveStates) (re : PikeVM) : ActiveStates :=
  { set := self.set.resize re.nfa.states.size, slotTable := self.slotTable.reset re }

def new (re : PikeVM) : ActiveStates :=
  ({ set := SparseSet.new 0, slotTable := {} } : ActiveStates).reset re

def setupSearch (self : ActiveStates) (capturesSlotLen : Nat) : ActiveStates :=
  { set := self.set.clear, slotTable := self.slotTable.setupSearch capturesSlotLen }

end PikeVM.ActiveStates

/-- The mutable state of a search: the closure's stack and the current and next active
states. A cache must come from the PikeVM it is used with. -/
structure PikeVM.Cache where
  stack : Array FollowEpsilon
  curr : ActiveStates
  next : ActiveStates
  deriving Inhabited

namespace PikeVM.Cache

def new (re : PikeVM) : Cache := { stack := #[], curr := .new re, next := .new re }

def reset (self : Cache) (re : PikeVM) : Cache :=
  { self with curr := self.curr.reset re, next := self.next.reset re }

def setupSearch (self : Cache) (capturesSlotLen : Nat) : Cache :=
  { stack := #[], curr := self.curr.setupSearch capturesSlotLen,
    next := self.next.setupSearch capturesSlotLen }

end PikeVM.Cache

namespace PikeVM

def new (pattern : String) : Except BuildError PikeVM := Builder.new.build pattern
def newMany (patterns : Array String) : Except BuildError PikeVM := Builder.new.buildMany patterns
def newFromNfa (nfa : NFA) : Except BuildError PikeVM := Builder.new.buildFromNfa nfa
def alwaysMatch : Except BuildError PikeVM := newFromNfa NFA.alwaysMatch
def neverMatch : Except BuildError PikeVM := newFromNfa NFA.neverMatch
/-- Rust's `PikeVM::config()`; `config` is the field (D-021). -/
def config? : Config := {}
def builder : Builder := {}

def createCaptures (self : PikeVM) : Captures := Captures.all self.nfa.groupInfo
def createCache (self : PikeVM) : Cache := Cache.new self
def resetCache (self : PikeVM) (cache : Cache) : Cache := cache.reset self
def patternLen (self : PikeVM) : Nat := self.nfa.patternLen
def getConfig (self : PikeVM) : Config := self.config
def getNfa (self : PikeVM) : NFA := self.nfa

/-! ### The search -/

/-- The epsilon transitions out of `sid`, one path at a time, adding every state reached to
`next` (once) with the slots it was reached with. The paths not taken are pushed on the
stack, the preferred one last, so they are explored in priority order. -/
def epsilonClosureExplore (self : PikeVM) (stack : Array FollowEpsilon)
    (currSlots : Array (Option Nat)) (next : ActiveStates) (input : Input) (pos : Nat)
    (sid : StateID) : Array FollowEpsilon × Array (Option Nat) × ActiveStates := Id.run do
  let mut stack := stack
  let mut currSlots := currSlots
  let mut next := next
  let mut sid := sid
  repeat
    let (set, inserted) := next.set.insert sid
    next := { next with set }
    if !inserted then break
    match self.nfa.state sid with
    | .fail | .match _ | .byteRange _ | .sparse _ =>
      next := { next with slotTable := next.slotTable.setForState sid currSlots }
      break
    | .look look n =>
      if !self.nfa.lookMatcher.matches look input.haystack pos then break
      sid := n
    | .union alternates =>
      match alternates[0]? with
      | none => break
      | some first =>
        sid := first
        for i in [1:alternates.size] do
          stack := stack.push (.explore alternates[alternates.size - i]!)
    | .binaryUnion alt1 alt2 =>
      sid := alt1
      stack := stack.push (.explore alt2)
    | .capture n _ _ slot =>
      let slot := slot.asUsize
      if slot < currSlots.size then
        stack := stack.push (.restoreCapture slot currSlots[slot]!)
        currSlots := currSlots.set! slot (some pos)
      sid := n
  return (stack, currSlots, next)

/-- Add every state reachable from `sid` by epsilon transitions at `pos` to `next`, in
priority order, each with its capture slots. `currSlots` comes back as it was given. -/
def epsilonClosure (self : PikeVM) (stack : Array FollowEpsilon)
    (currSlots : Array (Option Nat)) (next : ActiveStates) (input : Input) (pos : Nat)
    (sid : StateID) : Array FollowEpsilon × Array (Option Nat) × ActiveStates := Id.run do
  let mut stack := stack.push (.explore sid)
  let mut currSlots := currSlots
  let mut next := next
  repeat
    match stack.back? with
    | none => break
    | some frame =>
      stack := stack.pop
      match frame with
      | .restoreCapture slot offset => currSlots := currSlots.set! slot offset
      | .explore sid =>
        (stack, currSlots, next) := self.epsilonClosureExplore stack currSlots next input pos sid
  return (stack, currSlots, next)

/-- Step the active state `sid` over the byte at `pos`: if it matches, follow the epsilon
closure of its target into `next` at `pos + 1`. A match state gives its pattern. -/
def next (self : PikeVM) (stack : Array FollowEpsilon) (currSlotTable : SlotTable)
    (next : ActiveStates) (input : Input) (pos : Nat) (sid : StateID) :
    Option PatternID × Array FollowEpsilon × ActiveStates :=
  let follow (target : StateID) :=
    let (stack, _, next) :=
      self.epsilonClosure stack (currSlotTable.forState sid) next input (pos + 1) target
    (none, stack, next)
  match self.nfa.state sid with
  | .fail | .look .. | .union _ | .binaryUnion .. | .capture .. => (none, stack, next)
  | .byteRange trans =>
    if trans.matchesAt input.haystack pos then follow trans.next else (none, stack, next)
  | .sparse sparse =>
    match sparse.matchesAt input.haystack pos with
    | some nextSid => follow nextSid
    | none => (none, stack, next)
  | .match pid => (some pid, stack, next)

/-- Step every active state of `curr`, in priority order, into `next`. On a match, copy the
matching state's slots into `slots`; with leftmost-first semantics, the states after it
have lower priority and are dropped. -/
def nexts (self : PikeVM) (stack : Array FollowEpsilon) (curr : ActiveStates)
    (next : ActiveStates) (input : Input) (pos : Nat) (slots : Array (Option Nat)) :
    Option PatternID × Array FollowEpsilon × ActiveStates × Array (Option Nat) := Id.run do
  let mut pid := none
  let mut stack := stack
  let mut next := next
  let mut slots := slots
  for sid in curr.set.iter do
    let (p, stack', next') := self.next stack curr.slotTable next input pos sid
    stack := stack'
    next := next'
    match p with
    | none => continue
    | some p =>
      pid := some p
      slots := curr.slotTable.forState sid
      if !self.config.getMatchKind.continuePastFirstMatch then break
  return (pid, stack, next, slots)

/-- Whether the search is anchored, and the state it starts from; `none` if the anchored
pattern does not exist. -/
def startConfig (self : PikeVM) (input : Input) : Option (Bool × StateID) :=
  match input.getAnchored with
  | .no => some (self.nfa.isAlwaysStartAnchored, self.nfa.startAnchored)
  | .yes => some (true, self.nfa.startAnchored)
  | .pattern pid => (true, ·) <$> self.nfa.startPattern pid

/-- The search loop. Matches are seen one byte late, so the loop runs to `input.end`
inclusive. An unanchored search simulates the `(?s-u:.)*?` prefix by adding the anchored
start state's closure at every position until there is a match. -/
def searchImp (self : PikeVM) (input : Input) (slots : Array (Option Nat)) :
    StateM Cache (Option HalfMatch × Array (Option Nat)) := do
  let cache := (← get).setupSearch slots.size
  set cache
  if input.isDone then return (none, slots)
  let allmatches := self.config.getMatchKind.continuePastFirstMatch
  let some (anchored, startId) := self.startConfig input | return (none, slots)
  let { stack, curr, next } := cache
  set ({ stack := #[], curr := default, next := default } : Cache)
  let mut stack := stack
  let mut curr := curr
  let mut next := next
  let mut slots := slots
  let mut hm := none
  let mut pos := input.start
  while pos ≤ input.end do
    if curr.set.isEmpty then
      if hm.isSome && !allmatches then break
      if anchored && pos > input.start then break
    if (hm.isNone || allmatches) && (!anchored || pos == input.start) then
      let absent := Array.replicate slots.size none
      let (stack', _, curr') := self.epsilonClosure stack absent curr input pos startId
      stack := stack'
      curr := curr'
    let (pid, stack', next', slots') := self.nexts stack curr next input pos slots
    stack := stack'
    next := next'
    slots := slots'
    if let some pid := pid then hm := some (HalfMatch.new pid pos)
    if input.getEarliest && hm.isSome then break
    let tmp := curr
    curr := { next with set := next.set }
    next := { tmp with set := tmp.set.clear }
    pos := pos + 1
  set ({ stack, curr, next } : Cache)
  return (hm, slots)

/-- `searchImp`, and in UTF-8 mode, for a regex that can match the empty string, skip
matches that end inside a code point (`Util/Empty.lean`). -/
def searchSlotsImp (self : PikeVM) (input : Input) (slots : Array (Option Nat)) :
    StateM Cache (Option HalfMatch × Array (Option Nat)) := do
  let utf8empty := self.nfa.hasEmpty && self.nfa.isUtf8
  let (hm, slots) ← self.searchImp input slots
  match hm with
  | none => return (none, slots)
  | some hm =>
    if !utf8empty then return (some hm, slots)
    -- The slots of the last search are the ones that go with its match.
    let find (input : Input) : ExceptT MatchError (StateT (Array (Option Nat)) (StateM Cache))
        (Option (HalfMatch × Nat)) := do
      let (hm, slots') ← (self.searchImp input (← get) : StateM Cache _)
      set slots'
      return hm.map fun hm => (hm, hm.offset)
    let (r, slots) ← (Util.Empty.skipSplitsFwd input hm hm.offset find).run.run slots
    match r with
    | .ok hm => return (hm, slots)
    | .error _ => panic! "the PikeVM never errors" -- unreachable: `find` never throws

/-- Search, writing the match's slots into `slots` (as many as it has room for), and return
the pattern that matched. -/
def searchSlots (self : PikeVM) (input : Input) (slots : Array (Option Nat)) :
    StateM Cache (Option PatternID × Array (Option Nat)) := do
  let utf8empty := self.nfa.hasEmpty && self.nfa.isUtf8
  if !utf8empty then
    let (hm, slots) ← self.searchSlotsImp input slots
    return (hm.map (·.pattern), slots)
  -- Skipping split code points needs the bounds of each match: give the search room for at
  -- least the implicit slots.
  let min := self.nfa.groupInfo.implicitSlotLen
  if slots.size ≥ min then
    let (hm, slots) ← self.searchSlotsImp input slots
    return (hm.map (·.pattern), slots)
  let (hm, enough) ← self.searchSlotsImp input (Array.replicate min none)
  return (hm.map (·.pattern), enough.extract 0 slots.size)

/-- Search, filling `caps` with the match and its capture groups (`caps` must come from this
PikeVM's group info). -/
def search (self : PikeVM) (input : Input) (caps : Captures) : StateM Cache Captures := do
  let (pid, slots) ← self.searchSlots input caps.slots
  return { caps with pid, slots }

/-- Is there a match? An earliest search: it stops at the first match state it sees. -/
def isMatch (self : PikeVM) (input : Input) : StateM Cache Bool := do
  return (← self.searchSlots (input.setEarliest true) #[]).1.isSome

/-- The leftmost-first match, without capture groups. -/
def find (self : PikeVM) (input : Input) : StateM Cache (Option Match) := do
  let slotsLen := self.nfa.groupInfo.implicitSlotLen
  let (pid, slots) ← self.searchSlots input (Array.replicate slotsLen none)
  return do
    let pid ← pid
    -- One pattern needs slots 0 and 1, which is `pid * 2` too.
    let start ← slots[pid.asUsize * 2]?.join
    let stop ← slots[pid.asUsize * 2 + 1]?.join
    return Match.new pid ⟨start, stop⟩

/-- The leftmost-first match with its capture groups, in `caps`. -/
def captures (self : PikeVM) (input : Input) (caps : Captures) : StateM Cache Captures :=
  self.search input caps

/-! ### Iteration -/

/-- The iterator of `findIter`: successive non-overlapping matches. -/
structure FindMatches where
  re : PikeVM
  caps : Captures
  it : Util.Iter.Searcher

/-- The iterator of `capturesIter`: successive non-overlapping matches with their groups. -/
structure CapturesMatches where
  re : PikeVM
  caps : Captures
  it : Util.Iter.Searcher

/-- One step of either iterator: search from the searcher's input with `caps`, and give the
match, the searcher after it, and the captures of the last search. -/
def advance (re : PikeVM) (caps : Captures) (it : Util.Iter.Searcher) :
    StateM Cache (Option Match × Util.Iter.Searcher × Captures) := do
  let finder (input : Input) :
      ExceptT MatchError (StateT Captures (StateM Cache)) (Option Match) := do
    let caps ← (re.search input (← get) : StateM Cache Captures)
    set caps
    return caps.getMatch
  match ← ((Util.Iter.Searcher.tryAdvance finder).run it).run.run caps with
  | (.ok (m, it), caps) => return (m, it, caps)
  | (.error _, _) => panic! "the PikeVM never errors" -- unreachable: `finder` never throws

def findIter (self : PikeVM) (input : Input) : FindMatches :=
  { re := self, caps := Captures.matches self.nfa.groupInfo, it := .new input }

def capturesIter (self : PikeVM) (input : Input) : CapturesMatches :=
  { re := self, caps := self.createCaptures, it := .new input }

def FindMatches.next (self : FindMatches) : StateM Cache (Option (Match × FindMatches)) := do
  let (m, it, caps) ← advance self.re self.caps self.it
  return m.map fun m => (m, { self with it, caps })

def CapturesMatches.next (self : CapturesMatches) :
    StateM Cache (Option (Captures × CapturesMatches)) := do
  let (_, it, caps) ← advance self.re self.caps self.it
  return if caps.isMatch then some (caps, { self with it, caps }) else none

/-- Up to `limit` matches (all of them by default). -/
partial def FindMatches.toArray (self : FindMatches) (limit : Option Nat := none) :
    StateM Cache (Array Match) :=
  go self #[]
where
  go (it : FindMatches) (acc : Array Match) : StateM Cache (Array Match) := do
    if limit.any (acc.size ≥ ·) then return acc
    match ← it.next with
    | none => return acc
    | some (m, it) => go it (acc.push m)

/-- Up to `limit` matches with their groups (all of them by default). -/
partial def CapturesMatches.toArray (self : CapturesMatches) (limit : Option Nat := none) :
    StateM Cache (Array Captures) :=
  go self #[]
where
  go (it : CapturesMatches) (acc : Array Captures) : StateM Cache (Array Captures) := do
    if limit.any (acc.size ≥ ·) then return acc
    match ← it.next with
    | none => return acc
    | some (c, it) => go it (acc.push c)

end PikeVM

end Leangrep.RegexAutomata.Nfa.Thompson
