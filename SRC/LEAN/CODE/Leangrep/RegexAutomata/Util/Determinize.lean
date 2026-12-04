import CODE.Leangrep.RegexAutomata.Util.Determinize.State
import CODE.Leangrep.RegexAutomata.Util.SparseSet
import CODE.Leangrep.RegexAutomata.Util.Start
import CODE.Leangrep.RegexAutomata.Nfa.Thompson.Nfa

/-!
Port of `regex-automata-0.4.15/src/util/determinize/mod.rs`: the half of determinization the
lazy DFA and the dense DFA share. From a DFA state (a set of NFA states) and one unit of
input, `next` computes the next DFA state; `epsilon_closure`, `add_nfa_states` and
`set_lookbehind_from_start` also build start states. Matches are delayed by one unit: a state
is a match state when the state it came from held an NFA match state.

Deliberate differences from Rust:
- Order: `epsilon_closure` and `add_nfa_states` come before `next`, which calls them (Lean
  needs a definition before its use).
- The scratch space (`sparses`, `stack`) is passed in and returned with the result, in place
  of Rust's `&mut` arguments. `epsilon_closure` returns the stack (empty again) and the set.
- The stack is a `Stack`: the elements and the capacity Rust's `Vec<StateID>` would have after
  the same pushes and extends (std's growth rule). Nothing here reads the capacity; the lazy
  DFA adds it to its memory count (`Cache::memory_usage`, PR-13), which decides when it clears
  its cache and so when a search gives up.
- No `Dense` NFA state: the port has none (P3.5), so `next` and `add_nfa_states` have no arm
  for it.
- `epsilon_closure` does not `assert!` that the stack is empty: every caller passes the stack
  an earlier call returned, which is empty.
-/
namespace Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexAutomata (StateID MatchKind)
open RegexSyntax.Hir (Look LookSet)
open Nfa.Thompson (NFA)

open Util.Start (Start)

/-- The determinizer's scratch stack, Rust's `Vec<StateID>`: the elements, and the capacity the
`Vec` would have after the pushes and extends so far, which only the lazy DFA reads. A `Vec`
grows when it is full (`RawVec::grow_amortized`): to twice its capacity or what is needed if
more, and at least `MIN_NON_ZERO_CAP`, 4 for 4-byte elements. `push` reserves one; `extend` of
an iterator of known length (the one `epsilon_closure` extends with is `TrustedLen`) reserves
its length. Neither shrinks: the capacity of a cleared or emptied `Vec` stays. -/
structure Stack where
  items : Array StateID := #[]
  /-- `Vec::capacity`. -/
  cap : Nat := 0
  deriving Inhabited

namespace Stack

/-- `RawVec::MIN_NON_ZERO_CAP` for elements of 4 bytes (at most 1,024). -/
def MIN_NON_ZERO_CAP : Nat := 4

/-- `Vec::reserve`: grow if `additional` more elements do not fit. -/
def reserve (self : Stack) (additional : Nat) : Stack :=
  if additional > self.cap - self.items.size then
    { self with cap := max MIN_NON_ZERO_CAP (max (2 * self.cap) (self.items.size + additional)) }
  else self

/-- `Vec::push`. -/
def push (self : Stack) (id : StateID) : Stack :=
  let self := self.reserve 1
  { self with items := self.items.push id }

/-- `Vec::extend` with an iterator of known length. -/
def extend (self : Stack) (ids : Array StateID) : Stack :=
  let self := self.reserve ids.size
  { self with items := self.items ++ ids }

/-- `Vec::pop` (the last element is read by the caller): the capacity stays. -/
def pop (self : Stack) : Stack := { self with items := self.items.pop }

end Stack

/-- `epsilon_closure`: add to `set`, in the order visited, every NFA state reachable from
`startNfaId` without consuming input, following a look state only if `lookHave` has its
assertion. Earlier alternates of a union are visited first. -/
def epsilonClosure (nfa : NFA) (startNfaId : StateID) (lookHave : LookSet)
    (stack : Stack) (set : SparseSet) : Stack × SparseSet := Id.run do
  if !(nfa.state startNfaId).isEpsilon then
    return (stack, (set.insert startNfaId).1)
  let mut stack := stack.push startNfaId
  let mut set := set
  while h : stack.items.size > 0 do
    let mut id := stack.items[stack.items.size - 1]
    stack := stack.pop
    repeat
      let (set', isNew) := set.insert id
      set := set'
      if !isNew then break
      match nfa.state id with
      | .byteRange .. | .sparse .. | .fail | .match .. => break
      | .look look nxt =>
        if !lookHave.contains look then break
        id := nxt
      | .union alternates =>
        match alternates[0]? with
        | none => break
        | some first =>
          id := first
          stack := stack.extend (alternates.extract 1).reverse
      | .binaryUnion alt1 alt2 =>
        id := alt1
        stack := stack.push alt2
      | .capture nxt .. => id := nxt
  return (stack, set)

/-- `add_nfa_states`: add the NFA states of `set` that a DFA state must remember, in the
set's order, and the assertions its look states need. Capture states are left out. A state
that needs no assertion forgets the ones it has. -/
def addNfaStates (nfa : NFA) (set : SparseSet) (builder : StateBuilderNFA) :
    StateBuilderNFA := Id.run do
  let mut builder := builder
  for nfaId in set.iter do
    match nfa.state nfaId with
    | .byteRange .. | .sparse .. => builder := builder.addNfaStateId nfaId
    | .look look _ =>
      builder := builder.addNfaStateId nfaId
      builder := builder.setLookNeed (·.insert look)
    -- Unions are kept: `(?:\b|%)+` on `z%` needs them (Rust's comment, `mod.rs:505-550`).
    | .union .. | .binaryUnion .. => builder := builder.addNfaStateId nfaId
    | .capture .. => pure ()
    | .fail => builder := builder.addNfaStateId nfaId
    -- Kept so that `next` sees the match, one unit later.
    | .match _ => builder := builder.addNfaStateId nfaId
  if builder.lookNeed.isEmpty then
    builder := builder.setLookHave fun _ => LookSet.empty
  return builder

/-- `next`: the DFA state reached from `state` on `unit`, as a finished builder, with the
scratch space. `sparses` must have the NFA's state count as capacity; `stack` must be empty.
Under leftmost-first, NFA states after the first match state are dropped. -/
-- ponytail: allocates an array per DFA state read (`iterNfaStateIds`) and per builder, where
-- Rust iterates in place; a reverse `\w` dense DFA (1,435 states) takes about 16 s. Iterate
-- the varints in place and reuse the builders if Phase 12 needs dense DFAs at run time.
def next (nfa : NFA) (matchKind : MatchKind) (sparses : SparseSets) (stack : Stack)
    (state : State) (unit : Alphabet.Unit) (emptyBuilder : StateBuilderEmpty) :
    StateBuilderNFA × SparseSets × Stack := Id.run do
  let ⟨set1, set2⟩ := sparses.clear
  let mut set1 := set1
  let mut set2 := set2
  let mut stack := stack
  let rev := nfa.isReverse
  let lookm := nfa.lookMatcher
  for nfaId in state.iterNfaStateIds do
    set1 := (set1.insert nfaId).1
  -- Look-ahead assertions the unit makes true: if the state needs one of them, its closure
  -- is computed again.
  if !state.lookNeed.isEmpty then
    let mut lookHave := state.lookHave
    if unit.isByte '\r'.toUInt8 then
      if !rev || !state.isHalfCrlf then lookHave := lookHave.insert .endCRLF
    else if unit.isByte '\n'.toUInt8 then
      if rev || !state.isHalfCrlf then lookHave := lookHave.insert .endCRLF
    else if unit.isEoi then
      lookHave := lookHave.insert .end |>.insert .endLF |>.insert .endCRLF
    if unit.isByte lookm.getLineTerminator then
      lookHave := lookHave.insert .endLF
    if state.isHalfCrlf
        && ((rev && !unit.isByte '\r'.toUInt8) || (!rev && !unit.isByte '\n'.toUInt8)) then
      lookHave := lookHave.insert .startCRLF
    if state.isFromWord == unit.isWordByte then
      lookHave := lookHave.insert .wordAsciiNegate |>.insert .wordUnicodeNegate
    else
      lookHave := lookHave.insert .wordAscii |>.insert .wordUnicode
    if !unit.isWordByte then
      lookHave := lookHave.insert .wordEndHalfAscii |>.insert .wordEndHalfUnicode
    if state.isFromWord && !unit.isWordByte then
      lookHave := lookHave.insert .wordEndAscii |>.insert .wordEndUnicode
    else if !state.isFromWord && unit.isWordByte then
      lookHave := lookHave.insert .wordStartAscii |>.insert .wordStartUnicode
    if !(lookHave.subtract state.lookHave |>.intersect state.lookNeed).isEmpty then
      for nfaId in set1.iter do
        let (st, s2) := epsilonClosure nfa nfaId lookHave stack set2
        stack := st
        set2 := s2
      -- `sparses.swap()` then `set2.clear()`
      let old := set1
      set1 := set2
      set2 := old.clear
  let lookSetAny := nfa.lookSetAny
  let mut builder := emptyBuilder.intoMatches
  if lookSetAny.containsAnchorLine && unit.isByte lookm.getLineTerminator then
    builder := builder.setLookHave (·.insert .startLF)
  if lookSetAny.containsAnchorCrlf
      && ((rev && unit.isByte '\r'.toUInt8) || (!rev && unit.isByte '\n'.toUInt8)) then
    builder := builder.setLookHave (·.insert .startCRLF)
  if lookSetAny.containsWord && !unit.isWordByte then
    builder := builder.setLookHave (·.insert .wordStartHalfAscii |>.insert .wordStartHalfUnicode)
  for nfaId in set1.iter do
    match nfa.state nfaId with
    | .union .. | .binaryUnion .. | .fail | .look .. | .capture .. => pure ()
    | .match pid =>
      -- The new state matches because the old one holds an NFA match state: the delay.
      builder := builder.addMatchPatternId pid
      if !matchKind.continuePastFirstMatch then break
    | .byteRange trans =>
      if trans.matchesUnit unit then
        let (st, s2) := epsilonClosure nfa trans.next builder.lookHave stack set2
        stack := st
        set2 := s2
    | .sparse sparse =>
      if let some nxt := sparse.matchesUnit unit then
        let (st, s2) := epsilonClosure nfa nxt builder.lookHave stack set2
        stack := st
        set2 := s2
  -- Look-behind facts only for a state with NFA states, so that a dead state stays dead.
  if !set2.isEmpty then
    if lookSetAny.containsWord && unit.isWordByte then
      builder := builder.setIsFromWord
    if lookSetAny.containsAnchorCrlf
        && ((rev && unit.isByte '\n'.toUInt8) || (!rev && unit.isByte '\r'.toUInt8)) then
      builder := builder.setIsHalfCrlf
  let builderNfa := addNfaStates nfa set2 builder.intoNfa
  return (builderNfa, ⟨set1, set2⟩, stack)

/-- `set_lookbehind_from_start`: the look-behind facts a start configuration makes true. -/
def setLookbehindFromStart (nfa : NFA) (start : Start) (builder : StateBuilderMatches) :
    StateBuilderMatches := Id.run do
  let rev := nfa.isReverse
  let lineterm := nfa.lookMatcher.getLineTerminator
  let lookset := nfa.lookSetAny
  let halfWord (b : StateBuilderMatches) :=
    b.setLookHave (·.insert .wordStartHalfAscii |>.insert .wordStartHalfUnicode)
  let mut builder := builder
  match start with
  | .nonWordByte =>
    if lookset.containsWord then builder := halfWord builder
  | .wordByte =>
    if lookset.containsWord then builder := builder.setIsFromWord
  | .text =>
    if lookset.containsAnchorHaystack then
      builder := builder.setLookHave (·.insert .start)
    if lookset.containsAnchorLine then
      builder := builder.setLookHave (·.insert .startLF |>.insert .startCRLF)
    if lookset.containsWord then builder := halfWord builder
  | .lineLF =>
    if rev then
      if lookset.containsAnchorCrlf then builder := builder.setIsHalfCrlf
      if lookset.containsAnchorLine then builder := builder.setLookHave (·.insert .startLF)
    else
      if lookset.containsAnchorLine then builder := builder.setLookHave (·.insert .startCRLF)
    if lookset.containsAnchorLine && lineterm == '\n'.toUInt8 then
      builder := builder.setLookHave (·.insert .startLF)
    if lookset.containsWord then builder := halfWord builder
  | .lineCR =>
    if lookset.containsAnchorCrlf then
      if rev then builder := builder.setLookHave (·.insert .startCRLF)
      else builder := builder.setIsHalfCrlf
    if lookset.containsAnchorLine && lineterm == '\r'.toUInt8 then
      builder := builder.setLookHave (·.insert .startLF)
    if lookset.containsWord then builder := halfWord builder
  | .customLineTerminator =>
    if lookset.containsAnchorLine then builder := builder.setLookHave (·.insert .startLF)
    -- A line terminator that is a word byte starts as `WordByte` would.
    if lookset.containsWord then
      if RegexSyntax.isWordByte lineterm then builder := builder.setIsFromWord
      else builder := halfWord builder
  return builder

end Leangrep.RegexAutomata.Util.Determinize
