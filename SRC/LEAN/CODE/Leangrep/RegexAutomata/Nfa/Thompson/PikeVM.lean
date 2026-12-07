import CODE.Leangrep.RegexAutomata.Nfa.Thompson.Compiler
import CODE.Leangrep.RegexAutomata.Util.SparseSet
import CODE.Leangrep.RegexAutomata.Util.Empty
import CODE.Leangrep.RegexAutomata.Util.Iter
import CODE.Leangrep.RegexAutomata.Util.Prefilter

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
  `SlotTable`, `ActiveStates` and `Cache` (last in Rust) come before the `PikeVM` methods,
  with this port's `Slot` and `SearchState` (below).
  Of those, the private search helpers come first, callee before caller
  (`epsilon_closure_explore`, `epsilon_closure`, `next`, `nexts`, `start_config`,
  `search_imp`, `search_slots_imp`), then `search_slots` and `search`, then `is_match`,
  `find` and `captures`, which Rust puts first, and the iterators last.
- The search functions run in `StateM Cache` (Rust: a `&mut Cache` argument). `search_slots`
  takes the slots and returns them filled with the result.
- The search allocates nothing per byte (P12.3; the Unicode word-boundary assertions of
  `Util/Look.lean` still do), which shapes its helpers; Rust writes through `&mut`
  references and slices, where Lean returns new values:
  - `search_imp` takes the cache apart into one flat `SearchState` that every helper takes
    and returns (a tuple of results would be a new heap cell per call), and puts it back
    together at the end. Its loop is `searchLoop`, and `nexts` loops in `nexts.go`.
  - Each helper updates the state once per path and reads it through borrowing, non-inlined
    tests (`nextContains`, `currIsEmpty`, `matched`) before it branches: otherwise Lean
    allocates the updated state instead of reusing it.
  - Slots inside the PikeVM are numbers, 0 for none and the offset plus one for some offset
    (`Slot`), and the closure's stack frames are numbers too (`FollowEpsilon`): `Option Nat`
    and a frame constructor would be heap cells. The caller's slots are written once, when
    the search ends with a match, from the copy `nexts` keeps in `matchSlots` (Rust copies
    them at every match it sees, which gives the same result).
  - Rust's slot slices are offsets into the tables (`for_state` is `sid * slotsPerState`,
    `all_absent` the last `slotsForCaptures` slots). The closure always reads `currTable`
    and adds to `next`; the start closure, which Rust adds to `curr` from `next`'s
    always-absent slots, runs between two swaps of `curr` and `next`. `nexts` walks the
    occupied prefix of `curr`'s `dense` array where Rust iterates the set.
  - A sparse transition is looked up by `sparseMatchesAt`, which gives a number, not an
    `Option StateID`; `SparseSet.add` inserts without returning a pair.
- The prefilter skip of the search loop (P12.5) moves `pos` to the prefilter's candidate,
  and past `input.end` when there is none, where Rust assigns `at` or breaks.
- `build_from_nfa` does not check that the Unicode word data is available: it always is
  (`Util/Look.lean`).
- `find_iter` and `captures_iter` return iterator values (`FindMatches`, `CapturesMatches`)
  whose `next` runs in `StateM Cache` and returns the item and the rest; `toArray` collects
  at most `limit` items (Rust: `.take(limit).collect()`).
- `searchHalf` is not Rust's (PLAN.md P20.15): `searchSlotsImp` with no slots, for `meta`'s
  `searchHalfNofail`.
- Not ported: `which_overlapping_matches` and its helpers (overlapping search; nothing in
  ripgrep uses it, and its suite tests are skipped, PLAN.md P3.10); `memory_usage`; the
  `instrument!` counters (a debugging feature).
-/
namespace Leangrep.RegexAutomata.Nfa.Thompson
open Util (SparseSet Captures)

/-- The configuration of a PikeVM; `none` means "not set" (the getter gives the default). -/
structure PikeVM.Config where
  matchKind : Option MatchKind := none
  /-- The prefilter; `some none` sets "no prefilter". -/
  pre : Option (Option Util.Prefilter) := none
  deriving Inhabited

namespace PikeVM.Config

def new : Config := {}
def getMatchKind (self : Config) : MatchKind := self.matchKind.getD .leftmostFirst
def getPrefilter (self : Config) : Option Util.Prefilter := self.pre.getD none
/-- The options set in `o`, and for the others those of `self`. -/
def overwrite (self o : Config) : Config :=
  { matchKind := o.matchKind <|> self.matchKind, pre := o.pre <|> self.pre }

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

namespace PikeVM.FollowEpsilon

/-- A frame of the explicit stack of the epsilon closure is a number: a constructor with a
field is a heap cell in Lean, and the closure pushes a frame for every alternative.
`explore sid` (explore the epsilon transitions of `sid`) is `2 * sid`. -/
@[inline] def explore (sid : StateID) : Nat := 2 * sid.asUsize

/-- `restoreCapture slot offset` (put `offset` back into capture slot `slot`) is two entries:
the offset as the slot table holds it (`Slot`), under `2 * slot + 1`. -/
@[inline] def restoreCapture (slot : Nat) : Nat := 2 * slot + 1

end PikeVM.FollowEpsilon

namespace PikeVM.Slot

/-- A capture slot as the slot table holds it: `0` for none and `offset + 1` for
`some offset`, the trick of Rust's `Option<NonMaxUsize>`. In Lean `some offset` is a heap
cell, and the closure writes an offset at every capture transition. -/
@[inline] def encode : Option Nat → Nat
  | none => 0
  | some offset => offset + 1

@[inline] def decode (slot : Nat) : Option Nat := if slot == 0 then none else some (slot - 1)

end PikeVM.Slot

/-- The capture slots of every active state (`Slot`s), `slotsPerState` per state, followed by
room for one more set of slots (the always-absent ones). Only the first `slotsForCaptures`
slots of each state are used in a search: as many as the caller asked for. Rust's `for_state`
and `all_absent` are slices; here a search computes where they start: `sid * slotsPerState`,
and the last `slotsForCaptures` slots, which no state's slots reach. -/
structure PikeVM.SlotTable where
  table : Array Nat := #[]
  slotsPerState : Nat := 0
  slotsForCaptures : Nat := 0
  deriving Inhabited

namespace PikeVM.SlotTable

def reset (_ : SlotTable) (re : PikeVM) : SlotTable :=
  let slotsPerState := re.nfa.groupInfo.slotLen
  let slotsForCaptures := max slotsPerState (re.nfa.patternLen * 2)
  let len := re.nfa.states.size * slotsPerState + slotsForCaptures
  { table := Array.replicate len 0, slotsPerState, slotsForCaptures }

def setupSearch (self : SlotTable) (capturesSlotLen : Nat) : SlotTable :=
  { self with slotsForCaptures := capturesSlotLen }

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

/-- The mutable state of a search: the closure's stack (of `FollowEpsilon` frames) and the
current and next active states. A cache must come from the PikeVM it is used with. -/
structure PikeVM.Cache where
  stack : Array Nat
  curr : ActiveStates
  next : ActiveStates
  deriving Inhabited

namespace PikeVM.Cache

def new (re : PikeVM) : Cache := { stack := #[], curr := .new re, next := .new re }

def reset (self : Cache) (re : PikeVM) : Cache :=
  { self with curr := self.curr.reset re, next := self.next.reset re }

/-- Empties the stack (keeping its room, as Rust's `clear`) and the active states. -/
def setupSearch (self : Cache) (capturesSlotLen : Nat) : Cache :=
  { stack := self.stack.shrink 0, curr := self.curr.setupSearch capturesSlotLen,
    next := self.next.setupSearch capturesSlotLen }

end PikeVM.Cache

/-- The cache taken apart for one search (Rust destructures `Cache` the same way), with the
match `nexts` saw. Every search helper takes it and gives it back: Lean gives several
results as a tuple, a new heap cell for every call, where a structure that only its user
holds is updated where it stands. `curr` and `next` are flattened so that the closure can
change one table while it writes the other. The closure always reads `currTable` and adds
to `next`; the start closure, which Rust adds to `curr`, runs between two `swap`s. -/
structure PikeVM.SearchState where
  stack : Array Nat
  currSet : SparseSet
  currTable : Array Nat
  nextSet : SparseSet
  nextTable : Array Nat
  /-- The pattern of the last match `nexts` saw at this position, plus one; 0 for none (Rust:
  its return value). -/
  pid : Nat
  /-- The slots of the last match seen (Rust: `nexts` copies them into the caller's slots;
  here they are decoded into those once, when the search ends with a match). -/
  matchSlots : Array Nat

namespace PikeVM.SearchState

/-- Whether `next` holds `sid`. This and the next two read `st` without taking it apart (not
inlined, `st` borrowed): a function that gives `st` back unchanged on one path and updates
it on another must not take it apart before it branches, or Lean allocates the update
instead of reusing `st`. -/
@[noinline] def nextContains (st : @& SearchState) (sid : StateID) : Bool :=
  st.nextSet.contains sid

/-- Whether `curr` is empty. -/
@[noinline] def currIsEmpty (st : @& SearchState) : Bool := st.currSet.isEmpty

/-- `pid`. -/
@[noinline] def matched (st : @& SearchState) : Nat := st.pid

end PikeVM.SearchState

/-- `curr` and `next` change places (Rust: `mem::swap`). -/
@[inline] def PikeVM.SearchState.swap (st : SearchState) : SearchState :=
  { st with currSet := st.nextSet, currTable := st.nextTable,
            nextSet := st.currSet, nextTable := st.currTable }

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

/-- `dst[dstOff + j] := src[srcOff + j]` for `j < n` (Rust: `copy_from_slice`). -/
def copySlots (src : @& Array Nat) (srcOff : Nat) (dst : Array Nat) (dstOff : Nat) :
    Nat → Array Nat
  | 0 => dst
  | j + 1 => copySlots src srcOff (dst.set! (dstOff + j) src[srcOff + j]!) dstOff j

/-- Push an `explore` frame for each of `alternates[1:i]`, the last first (Rust:
`stack.extend(alternates[1..].iter().rev()...)`, with `i` the length). -/
def pushAlternates (alternates : @& Array StateID) (stack : Array Nat) : Nat → Array Nat
  | 0 | 1 => stack
  | i + 1 => pushAlternates alternates (stack.push (FollowEpsilon.explore alternates[i]!)) i

/-- `SparseTransitions.matchesAt`, giving the target state's ID plus one, or 0: an
`Option StateID` would be a heap cell for every byte that moves a thread. -/
def sparseMatchesAt (sparse : @& SparseTransitions) (haystack : @& ByteArray) (pos : Nat) :
    Nat :=
  if h : pos < haystack.size then go haystack[pos] 0 else 0
where
  go (byte : UInt8) (i : Nat) : Nat :=
    if h : i < sparse.transitions.size then
      let t := sparse.transitions[i]
      if t.start > byte then 0
      else if t.matchesByte byte then t.next.asUsize + 1
      else go byte (i + 1)
    else 0

/-- The epsilon transitions out of `sid`, one path at a time, adding every state reached to
`next` (once) with the slots it was reached with: those at `currTable[off:off + n]`
(`n` = `slotsForCaptures`, `sps` = `slotsPerState`). The paths not taken are pushed on the
stack, the preferred one last, so they are explored in priority order. Each branch updates
`st` once, `sid`'s insertion included (Rust inserts before it looks at the state): an update
built on an earlier one in the same function makes Lean allocate a new structure instead of
reusing the old one. -/
def epsilonClosureExplore (self : PikeVM) (input : Input) (pos off n sps : Nat)
    (st : SearchState) (sid : StateID) : SearchState :=
  if st.nextContains sid then st else
  match self.nfa.state sid with
  | .fail | .match _ | .byteRange _ | .sparse _ =>
    { st with
      nextSet := st.nextSet.add sid
      nextTable := copySlots st.currTable off st.nextTable (sid.asUsize * sps) n }
  | .look look next =>
    let st := { st with nextSet := st.nextSet.add sid }
    if !self.nfa.lookMatcher.matches look input.haystack pos input.haystackStart then st
    else self.epsilonClosureExplore input pos off n sps st next
  | .union alternates =>
    if h : 0 < alternates.size then
      let st := { st with
        nextSet := st.nextSet.add sid
        stack := pushAlternates alternates st.stack alternates.size }
      self.epsilonClosureExplore input pos off n sps st alternates[0]
    else { st with nextSet := st.nextSet.add sid }
  | .binaryUnion alt1 alt2 =>
    let st := { st with
      nextSet := st.nextSet.add sid
      stack := st.stack.push (FollowEpsilon.explore alt2) }
    self.epsilonClosureExplore input pos off n sps st alt1
  | .capture next _ _ slot =>
    let slot := slot.asUsize
    let st := if slot < n then
        { st with
          nextSet := st.nextSet.add sid
          stack := (st.stack.push st.currTable[off + slot]!).push (FollowEpsilon.restoreCapture slot)
          currTable := st.currTable.set! (off + slot) (Slot.encode (some pos)) }
      else { st with nextSet := st.nextSet.add sid }
    self.epsilonClosureExplore input pos off n sps st next
partial_fixpoint

/-- Add every state reachable from `sid` by epsilon transitions at `pos` to `next`, in
priority order, each with its capture slots, starting from those at `currTable[off:off + n]`,
which come back as they were. -/
def epsilonClosure (self : PikeVM) (input : Input) (pos off n sps : Nat)
    (st : SearchState) (sid : StateID) : SearchState :=
  go { st with stack := st.stack.push (FollowEpsilon.explore sid) }
where
  go (st : SearchState) : SearchState :=
    let size := st.stack.size
    if size == 0 then st else
    let frame := st.stack[size - 1]!
    if frame % 2 == 1 then
      let offset := st.stack[size - 2]!
      go { st with stack := st.stack.pop.pop, currTable := st.currTable.set! (off + frame / 2) offset }
    else
      let st := { st with stack := st.stack.pop }
      go (self.epsilonClosureExplore input pos off n sps st (StateID.newUnchecked (frame / 2)))
  partial_fixpoint

/-- Step the active state `sid` over the byte at `pos`: if it matches, follow the epsilon
closure of its target into `next` at `pos + 1`, from the slots of `sid` in `currTable`. A
match state gives its pattern. -/
@[inline] def next (self : PikeVM) (input : Input) (pos n sps : Nat) (st : SearchState)
    (sid : StateID) : Option PatternID × SearchState :=
  let off := sid.asUsize * sps
  match self.nfa.state sid with
  | .fail | .look .. | .union _ | .binaryUnion .. | .capture .. => (none, st)
  | .byteRange trans =>
    if trans.matchesAt input.haystack pos then
      (none, self.epsilonClosure input (pos + 1) off n sps st trans.next)
    else (none, st)
  | .sparse sparse =>
    let target := sparseMatchesAt sparse input.haystack pos
    if target == 0 then (none, st)
    else (none, self.epsilonClosure input (pos + 1) off n sps st (StateID.newUnchecked (target - 1)))
  | .match pid => (some pid, st)

/-- Step every active state of `curr`, in priority order, into `next`. On a match, record its
pattern and copy the matching state's slots into `matchSlots`; with leftmost-first
semantics, the states after it have lower priority and are dropped. -/
def nexts (self : PikeVM) (input : Input) (pos n sps : Nat) (st : SearchState) :
    SearchState :=
  go 0 { st with pid := 0 }
where
  go (i : Nat) (st : SearchState) : SearchState :=
    if i ≥ st.currSet.len then st else
    let sid := st.currSet.dense[i]!
    match self.next input pos n sps st sid with
    | (none, st) => go (i + 1) st
    | (some pid, st) =>
      let st := { st with
        pid := pid.asUsize + 1
        matchSlots := copySlots st.currTable (sid.asUsize * sps) st.matchSlots 0 n }
      if self.config.getMatchKind.continuePastFirstMatch then go (i + 1) st else st
  partial_fixpoint

/-- Whether the search is anchored, and the state it starts from; `none` if the anchored
pattern does not exist. -/
def startConfig (self : PikeVM) (input : Input) : Option (Bool × StateID) :=
  match input.getAnchored with
  | .no => some (self.nfa.isAlwaysStartAnchored, self.nfa.startAnchored)
  | .yes => some (true, self.nfa.startAnchored)
  | .pattern pid => (true, ·) <$> self.nfa.startPattern pid

/-- The loop of `searchImp`, from `pos`; the last match is `hmPid` (its pattern plus one, 0
for none) at `hmAt`. `absent` is where the always-absent slots start. -/
def searchLoop (self : PikeVM) (input : Input) (anchored allmatches : Bool)
    (pre : Option Util.Prefilter)
    (startId : StateID) (n sps absent pos hmPid hmAt : Nat) (st : SearchState) :
    Option HalfMatch × SearchState :=
  let done := fun (st : SearchState) =>
    (if hmPid == 0 then none else some (HalfMatch.new (PatternID.newUnchecked (hmPid - 1)) hmAt), st)
  if pos > input.end then done st else
  if st.currIsEmpty && ((hmPid != 0 && !allmatches) || (anchored && pos > input.start)) then
    done st else
  -- With no thread alive, skip to the prefilter's next candidate (past the end if none).
  let pos := match pre with
    | some pre =>
      if st.currIsEmpty then
        match pre.find input.haystack ⟨pos, input.end⟩ with
        | some sp => sp.start
        | none => input.end + 1
      else pos
    | none => pos
  if pos > input.end then done st else
  let st := if (hmPid == 0 || allmatches) && (!anchored || pos == input.start) then
      -- Into `curr`, from the always-absent slots of `next`'s table.
      (self.epsilonClosure input pos absent n sps st.swap startId).swap
    else st
  let st := self.nexts input pos n sps st
  let pid := st.matched
  let hmAt := if pid != 0 then pos else hmAt
  let hmPid := if pid != 0 then pid else hmPid
  if input.getEarliest && hmPid != 0 then
    (some (HalfMatch.new (PatternID.newUnchecked (hmPid - 1)) hmAt), st) else
  let st := st.swap
  self.searchLoop input anchored allmatches pre startId n sps absent (pos + 1) hmPid hmAt
    { st with nextSet := st.nextSet.clear }
partial_fixpoint

/-- `slots[j] := row[j]` for `j < n`, decoded (`Slot`). -/
def decodeSlots (row : @& Array Nat) (slots : Array (Option Nat)) : Nat → Array (Option Nat)
  | 0 => slots
  | j + 1 => decodeSlots row (slots.set! j (Slot.decode row[j]!)) j

/-- The search loop. Matches are seen one byte late, so the loop runs to `input.end`
inclusive. An unanchored search simulates the `(?s-u:.)*?` prefix by adding the anchored
start state's closure at every position until there is a match. `slots` is written only when
there is a match. -/
def searchImp (self : PikeVM) (input : Input) (slots : Array (Option Nat)) :
    StateM Cache (Option HalfMatch × Array (Option Nat)) := do
  -- Take the cache out of the state, so that this search holds it alone.
  let cache := (← modifyGet fun c => (c, default)).setupSearch slots.size
  if input.isDone then set cache; return (none, slots)
  let allmatches := self.config.getMatchKind.continuePastFirstMatch
  let some (anchored, startId) := self.startConfig input | set cache; return (none, slots)
  let { stack, curr := { set := currSet, slotTable := currSlots },
        next := { set := nextSet, slotTable := nextSlots } } := cache
  let { table := currTable, slotsPerState := sps, slotsForCaptures := n } := currSlots
  let { table := nextTable, .. } := nextSlots
  let absent := currTable.size - n -- Rust: `all_absent`
  let st : SearchState :=
    { stack, currSet, currTable, nextSet, nextTable, pid := 0, matchSlots := Array.replicate n 0 }
  let pre := if anchored then none else self.config.getPrefilter
  let (hm, st) := self.searchLoop input anchored allmatches pre startId n sps absent input.start 0 0 st
  let { stack, currSet, currTable, nextSet, nextTable, matchSlots, .. } := st
  let slotTable (table : Array Nat) : SlotTable := { table, slotsPerState := sps, slotsForCaptures := n }
  set ({ stack, curr := { set := currSet, slotTable := slotTable currTable },
         next := { set := nextSet, slotTable := slotTable nextTable } } : Cache)
  return (hm, if hm.isSome then decodeSlots matchSlots slots n else slots)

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
  let input := input.toEnd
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

/-- The end of the leftmost-first match and its pattern, without capture groups: `searchSlotsImp`
with no slots (PLAN.md P20.15; Rust's PikeVM has no half search, `meta` finds the whole match and
drops its start). -/
def searchHalf (self : PikeVM) (input : Input) : StateM Cache (Option HalfMatch) := do
  return (← self.searchSlotsImp input.toEnd #[]).1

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
def FindMatches.toArray (self : FindMatches) (limit : Option Nat := none) :
    StateM Cache (Array Match) :=
  Util.Iter.collect FindMatches.next self limit

/-- Up to `limit` matches with their groups (all of them by default). -/
def CapturesMatches.toArray (self : CapturesMatches) (limit : Option Nat := none) :
    StateM Cache (Array Captures) :=
  Util.Iter.collect CapturesMatches.next self limit

end PikeVM

end Leangrep.RegexAutomata.Nfa.Thompson
