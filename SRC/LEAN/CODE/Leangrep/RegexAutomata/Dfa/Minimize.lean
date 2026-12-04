import CODE.Leangrep.RegexAutomata.Dfa.Dense
import Std.Data.TreeMap

/-!
Port of `regex-automata-0.4.15/src/dfa/minimize.rs`: Hopcroft's algorithm over a dense DFA,
in Rust's order throughout (initial partitions, the `waiting` stack, which half is pushed),
since the numbering of the minimal states follows from it.

Deliberate differences from Rust:
- `StateSet` is a sorted `Array StateID` with value semantics. Rust shares sets through
  `Rc<RefCell<..>>`, but only mutates sets nobody else holds (the scratch sets are
  deep-cloned before they are kept), and `find_waiting` compares contents.
- `Minimizer` holds the DFA by value; `run` returns the minimal DFA. It returns the error of
  `set_pattern_map`, which Rust unwraps (it cannot fail: the minimal DFA has no more match
  states than the original).
- No `Debug` for `Minimizer` (Rust's is for debugging only).
-/
namespace Leangrep.RegexAutomata.Dfa.Minimize
open Dense (DFA BuildError)

/-- A set of state IDs, sorted and without duplicates once canonicalized. -/
abbrev StateSet := Array StateID

namespace StateSet

/-- `canonicalize`: sort and dedup. -/
def canonicalize (self : StateSet) : StateSet :=
  (self.qsort (·.asUsize < ·.asUsize)).foldl (init := #[]) fun out id =>
    if out.back? == some id then out else out.push id

/-- `min`: the first ID of a non-empty canonical set. -/
def min (self : StateSet) : StateID := self[0]!

/-- `intersection`: both sets canonical. -/
def intersection (self other : StateSet) : StateSet := Id.run do
  let mut dest := #[]
  let mut i := 0
  let mut j := 0
  while i < self.size && j < other.size do
    let a := self[i]!
    let b := other[j]!
    if a == b then
      dest := dest.push a
      i := i + 1
      j := j + 1
    else if a.asUsize < b.asUsize then i := i + 1
    else j := j + 1
  return dest

/-- `subtract`: the IDs of `self` not in `other`, both sets canonical. -/
def subtract (self other : StateSet) : StateSet := Id.run do
  let mut dest := #[]
  let mut j := 0
  for a in self do
    while j < other.size && other[j]!.asUsize < a.asUsize do
      j := j + 1
    if !(j < other.size && other[j]! == a) then dest := dest.push a
  return dest

end StateSet

/-- The state of Hopcroft's algorithm. -/
structure Minimizer where
  dfa : DFA
  inTransitions : Array (Array (Array StateID))
  partitions : Array StateSet
  waiting : Array StateSet

namespace Minimizer

/-- `incoming_transitions`: for each state and each class, the states that go to it. -/
def incomingTransitions (dfa : DFA) : Array (Array (Array StateID)) := Id.run do
  let alphabetLen := dfa.tt.alphabetLen
  let mut incoming := Array.replicate dfa.stateLen (Array.replicate alphabetLen #[])
  for state in dfa.states do
    for (b, next) in state.transitionsIter do
      let i := dfa.toIndex next
      incoming := incoming.modify i fun row => row.modify b.asUsize (·.push state.id)
  return incoming

/-- `initial_partitions`: the match states grouped by their pattern lists (in the lists'
order), then the other states, then the quit state. -/
def initialPartitions (dfa : DFA) : Array StateSet := Id.run do
  let mut matching : Std.TreeMap (List Nat) StateSet := {}
  let mut isQuit : StateSet := #[]
  let mut noMatch : StateSet := #[]
  for state in dfa.states do
    let id := state.id
    if dfa.isMatchState id then
      let pids := (List.range (dfa.matchLen id)).map fun i => (dfa.matchPattern id i).asUsize
      matching := matching.alter pids fun s => some ((s.getD #[]).push id)
    else if dfa.isQuitState id then
      isQuit := isQuit.push id
    else
      noMatch := noMatch.push id
  return (matching.toArray.map (·.2)).push noMatch |>.push isQuit

/-- `new`. -/
def new (dfa : DFA) : Minimizer :=
  let partitions := initialPartitions dfa
  { dfa, inTransitions := incomingTransitions dfa, partitions, waiting := partitions }

/-- `find_incoming_to`: the states with a transition on `b` into `set`. -/
def findIncomingTo (self : Minimizer) (b : Util.Alphabet.Unit) (set : StateSet) : StateSet :=
  StateSet.canonicalize <| set.foldl (init := #[]) fun acc id =>
    acc ++ self.inTransitions[self.dfa.toIndex id]![b.asUsize]!

/-- `find_waiting`. -/
def findWaiting (self : Minimizer) (set : StateSet) : Option Nat :=
  self.waiting.findIdx? (· == set)

/-- `run`: refine the partitions, then merge each partition into its smallest state. -/
def run (self : Minimizer) : Except BuildError DFA := do
  let mut self := self
  let stride2 := self.dfa.stride2
  let asStateId := fun (index : Nat) => StateID.newUnchecked (index <<< stride2)
  let asIndex := fun (id : StateID) => id.asUsize >>> stride2

  while true do
    let some set := self.waiting.back? | break
    self := { self with waiting := self.waiting.pop }
    for b in self.dfa.byteClasses.iter do
      let incoming := self.findIncomingTo b set
      if incoming.isEmpty then continue
      let mut newparts : Array StateSet := #[]
      for p in [0:self.partitions.size] do
        let part := self.partitions[p]!
        let x := StateSet.intersection part incoming
        if x.isEmpty then
          newparts := newparts.push part
          continue
        let y := StateSet.subtract part incoming
        if y.isEmpty then
          newparts := newparts.push part
          continue
        newparts := newparts.push x |>.push y
        match self.findWaiting part with
        | some i => self := { self with waiting := self.waiting.set! i x |>.push y }
        | none =>
          self := { self with waiting := self.waiting.push (if x.size ≤ y.size then x else y) }
      self := { self with partitions := newparts }

  let stateLen := self.dfa.stateLen
  let mut stateToPart := Array.replicate stateLen DEAD
  for p in self.partitions do
    for id in p do
      stateToPart := stateToPart.set! (asIndex id) (StateSet.min p)

  let mut minimalIds := Array.replicate stateLen DEAD
  let mut newIndex := 0
  for i in [0:stateLen] do
    let id := asStateId i
    if stateToPart[i]! == id then
      minimalIds := minimalIds.set! i (asStateId newIndex)
      newIndex := newIndex + 1
  let minimalCount := newIndex
  let remap := fun (old : StateID) => minimalIds[asIndex stateToPart[asIndex old]!]!

  let mut dfa := self.dfa
  for i in [0:stateLen] do
    let id := asStateId i
    if stateToPart[i]! != id then continue
    dfa := (dfa.remapState id remap).swapStates id minimalIds[i]!
  dfa := dfa.truncateStates minimalCount

  for (oldStartId, anchored, startType) in dfa.starts do
    dfa := dfa.setStartState anchored startType (remap oldStartId)

  let mut pmap : Std.TreeMap Nat (Array PatternID) := {}
  for (matchId, patternIds) in dfa.ms.toMap dfa.special.minMatch stride2 do
    pmap := pmap.insert (remap (StateID.newUnchecked matchId)).asUsize patternIds
  dfa ← dfa.setPatternMap (pmap.toArray.map fun (id, pids) => (StateID.newUnchecked id, pids))

  let old := dfa.special
  let mut new := old
  if old.«matches» then
    new := { new with minMatch := StateID.MAX, maxMatch := StateID.ZERO }
    for i in [asIndex old.minMatch:asIndex old.maxMatch + 1] do
      let newId := remap (asStateId i)
      if newId.asUsize < new.minMatch.asUsize then new := { new with minMatch := newId }
      if newId.asUsize > new.maxMatch.asUsize then new := { new with maxMatch := newId }
  if old.starts then
    new := { new with minStart := StateID.MAX, maxStart := StateID.ZERO }
    for i in [asIndex old.minStart:asIndex old.maxStart + 1] do
      let newId := remap (asStateId i)
      if newId == DEAD then continue
      if newId.asUsize < new.minStart.asUsize then new := { new with minStart := newId }
      if newId.asUsize > new.maxStart.asUsize then new := { new with maxStart := newId }
    if new.maxStart == DEAD then new := { new with minStart := DEAD }
  new := { new with quitId := remap new.quitId }
  return { dfa with special := new.setMax }

end Minimizer

end Leangrep.RegexAutomata.Dfa.Minimize

namespace Leangrep.RegexAutomata.Dfa.Dense.DFA

/-- `minimize`: Hopcroft's algorithm (`Dfa/Minimize.lean`). -/
def minimize (self : DFA) : Except BuildError DFA :=
  (Minimize.Minimizer.new self).run

end Leangrep.RegexAutomata.Dfa.Dense.DFA
