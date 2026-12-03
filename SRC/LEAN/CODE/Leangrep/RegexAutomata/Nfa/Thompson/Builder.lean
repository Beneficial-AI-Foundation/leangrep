import CODE.Leangrep.RegexAutomata.Nfa.Thompson.Nfa
import CODE.Leangrep.RegexAutomata.Nfa.Thompson.Error

/-!
Port of `regex-automata-0.4.15/src/nfa/thompson/builder.rs`: `Builder`, which assembles an NFA
state by state (with transitions patched in later), then removes empty states and builds the
final `NFA`.

Deliberate differences from Rust:
- Methods that take `&mut self` and can fail run in `BuilderM`, a state monad over the builder
  with `BuildError`s (`StateT Builder (Except BuildError)`); they are written as functions on
  the builder value, so its arrays are updated in place. Methods that cannot fail (`clear`,
  the setters) return the new builder.
- The builder's private `State` is `Builder.State`; `State::Match` is `«match»` (D-021). The
  field holding each pattern's start state is `startPatterns`, since `startPattern` is the
  method that begins a pattern.
- Byte counts for the size limit use Rust's 64-bit sizes: a builder state is 32 bytes (Rust's
  `state_has_small_size` test), a `Transition` 8 and a `StateID` 4. So `memoryUsage` and
  every `exceededSizeLimit` error are what Rust gives.
- A call that fails leaves the builder as it was (the state monad drops it). Rust keeps what
  the call changed before the size check (a pushed state or alternate, a new limit). After an
  error the compiler stops, so nothing sees the difference.
- `patch` on an ID out of range does nothing (Rust panics on the index).
- `NFA::always_match` and `NFA::never_match` (from `nfa.rs`) are at the end of this file.
- Not ported: the `debug!` log lines.
-/
namespace Leangrep.RegexAutomata.Nfa.Thompson
open RegexSyntax.Hir (Look)
open Util.Look (LookMatcher)

namespace Builder

/-- A state of the NFA under construction. -/
inductive State where
  /-- An epsilon transition to `next`, removed by `build`. -/
  | empty (next : StateID)
  | byteRange (trans : Transition)
  | sparse (transitions : Array Transition)
  | look (look : Look) (next : StateID)
  | captureStart (patternId : PatternID) (groupIndex : SmallIndex) (next : StateID)
  | captureEnd (patternId : PatternID) (groupIndex : SmallIndex) (next : StateID)
  /-- Alternates, earlier ones preferred. -/
  | union (alternates : Array StateID)
  /-- Alternates, later ones preferred. -/
  | unionReverse (alternates : Array StateID)
  | fail
  | «match» (patternId : PatternID)
  deriving BEq, Repr, Inhabited

namespace State

/-- The one state this state leads to unconditionally, if it is that kind of state. -/
def goto : State → Option StateID
  | .empty next => some next
  | .union alternates | .unionReverse alternates =>
    if h : alternates.size = 1 then some alternates[0] else none
  | _ => none

/-- Heap bytes beyond the state itself, as in Rust. -/
def memoryUsage : State → Nat
  | .sparse transitions => transitions.size * 8
  | .union alternates | .unionReverse alternates => alternates.size * 4
  | _ => 0

end State

end Builder

/-- Builds an NFA state by state. -/
structure Builder where
  /-- The pattern being added, between `startPattern` and `finishPattern`. -/
  patternId : Option PatternID := none
  states : Array Builder.State := #[]
  startPatterns : Array StateID := #[]
  /-- For each pattern, the name of each capture group by index. -/
  captures : Array (Array (Option String)) := #[]
  memoryStates : Nat := 0
  utf8 : Bool := false
  reverse : Bool := false
  lookMatcher : LookMatcher := {}
  sizeLimit : Option Nat := none
  deriving Inhabited

/-- `&mut Builder` methods that can fail. -/
abbrev BuilderM := StateT Builder (Except BuildError)

namespace Builder

def new : Builder := {}

/-- Forget every state and pattern; keep the configuration. -/
def clear (self : Builder) : Builder :=
  { self with patternId := none, states := #[], startPatterns := #[], captures := #[],
              memoryStates := 0 }

def setUtf8 (self : Builder) (yes : Bool) : Builder := { self with utf8 := yes }
def getUtf8 (self : Builder) : Bool := self.utf8
def setReverse (self : Builder) (yes : Bool) : Builder := { self with reverse := yes }
def getReverse (self : Builder) : Bool := self.reverse
def setLookMatcher (self : Builder) (m : LookMatcher) : Builder := { self with lookMatcher := m }
def getLookMatcher (self : Builder) : LookMatcher := self.lookMatcher
def getSizeLimit (self : Builder) : Option Nat := self.sizeLimit

/-- Approximate heap bytes used, counted as Rust counts them. -/
def memoryUsage (self : Builder) : Nat := self.states.size * 32 + self.memoryStates

def checkSizeLimit (self : Builder) : Except BuildError Unit :=
  match self.sizeLimit with
  | some limit => if self.memoryUsage > limit then throw (.exceededSizeLimit limit) else pure ()
  | none => pure ()

/-- Set the size limit; fails if the builder is already over it. -/
def setSizeLimit (limit : Option Nat) : BuilderM Unit := fun self => do
  let self := { self with sizeLimit := limit }
  self.checkSizeLimit
  return ((), self)

/-- The pattern being added. -/
def currentPatternId (self : Builder) : PatternID :=
  match self.patternId with
  | some pid => pid
  | none => panic! "must call 'start_pattern' first" -- unreachable: callers start a pattern first

def patternLen (self : Builder) : Nat := self.startPatterns.size

/-- Build the NFA with the given anchored and unanchored start states. Empty states (and
unions of one alternate) are removed: whatever points to one points to the first state after
the chain instead. -/
def build (self : Builder) (startAnchored startUnanchored : StateID) : Except BuildError NFA := do
  if self.patternId.isSome then
    panic! "must call 'finish_pattern' first" -- unreachable: callers finish each pattern
  let mut nfa : NFA := ({} : NFA).setUtf8 self.utf8 |>.setReverse self.reverse
    |>.setLookMatcher self.lookMatcher
  let mut empties : Array (Nat × StateID) := #[]
  let mut remap := Array.replicate self.states.size StateID.ZERO
  nfa := nfa.setStarts startAnchored startUnanchored self.startPatterns
  nfa ← match nfa.setCaptures self.captures with
    | .ok n => pure n
    | .error err => throw (.captures err)
  let add (n : NFA) (st : Thompson.State) := n.add st
  for h : sid in [0:self.states.size] do
    let (nfa', id) ← match self.states[sid] with
      | .empty next =>
        empties := empties.push (sid, next)
        pure (nfa, remap[sid]!)
      | .byteRange trans => pure (add nfa (.byteRange trans))
      | .sparse transitions =>
        pure <| match transitions.size with
          | 0 => add nfa .fail
          | 1 => add nfa (.byteRange transitions[0]!)
          | _ => add nfa (.sparse { transitions })
      | .look lk next => pure (add nfa (.look lk next))
      | .captureStart pid groupIndex next =>
        let slot := match nfa.groupInfo.slot pid groupIndex.asUsize with
          | some slot => slot
          | none => panic! "invalid capture index" -- unreachable: the group was registered
        pure (add nfa (.capture next pid groupIndex (SmallIndex.must slot)))
      | .captureEnd pid groupIndex next =>
        let slot := match nfa.groupInfo.slot pid groupIndex.asUsize with
          | some slot => slot + 1
          | none => panic! "invalid capture index" -- unreachable: the group was registered
        pure (add nfa (.capture next pid groupIndex (SmallIndex.must slot)))
      | .union alternates =>
        if h : alternates.size = 0 then pure (add nfa .fail)
        else if h : alternates.size = 1 then
          empties := empties.push (sid, alternates[0])
          pure (nfa, alternates[0])
        else if h : alternates.size = 2 then pure (add nfa (.binaryUnion alternates[0] alternates[1]))
        else pure (add nfa (.union alternates))
      | .unionReverse alternates =>
        if h : alternates.size = 0 then pure (add nfa .fail)
        else if h : alternates.size = 1 then
          empties := empties.push (sid, alternates[0])
          pure (nfa, alternates[0])
        else if h : alternates.size = 2 then pure (add nfa (.binaryUnion alternates[1] alternates[0]))
        else pure (add nfa (.union alternates.reverse))
      | .fail => pure (add nfa .fail)
      | .match pid => pure (add nfa (.match pid))
    nfa := nfa'
    remap := remap.set! sid id
  -- Point each empty state, and every empty state after it, at the first non-empty state
  -- after the chain.
  let mut remapped := Array.replicate self.states.size false
  for (emptyId, emptyNext) in empties do
    if remapped[emptyId]! then continue
    let mut newNext := emptyNext
    repeat
      match self.states[newNext.asUsize]!.goto with
      | some next => newNext := next
      | none => break
    remap := remap.set! emptyId remap[newNext.asUsize]!
    remapped := remapped.set! emptyId true
    let mut next2 := emptyNext
    repeat
      match self.states[next2.asUsize]!.goto with
      | some next =>
        remap := remap.set! next2.asUsize remap[newNext.asUsize]!
        remapped := remapped.set! next2.asUsize true
        next2 := next
      | none => break
  return (nfa.remap remap).intoNfa

/-- `build` at the end of a run of builder calls. -/
def buildM (startAnchored startUnanchored : StateID) : BuilderM NFA := fun self => do
  return (← self.build startAnchored startUnanchored, self)

/-- Begin a new pattern; returns its ID. -/
def startPattern : BuilderM PatternID := fun self => do
  if self.patternId.isSome then
    panic! "must call 'finish_pattern' first" -- unreachable: callers finish each pattern
  let proposed := self.startPatterns.size
  let pid ← match PatternID.new proposed with
    | .ok pid => pure pid
    | .error _ => throw (BuildError.tooManyPatterns proposed)
  return (pid, { self with patternId := some pid, startPatterns := self.startPatterns.push .ZERO })

/-- End the current pattern, whose anchored start state is `startId`. -/
def finishPattern (startId : StateID) : BuilderM PatternID := fun self => do
  let pid := self.currentPatternId
  return (pid, { self with startPatterns := self.startPatterns.set! pid.asUsize startId,
                           patternId := none })

/-- Append a state; fails if there are too many or the size limit is exceeded. -/
private def add (state : State) : BuilderM StateID := fun self => do
  let id ← match StateID.new self.states.size with
    | .ok id => pure id
    | .error _ => throw (BuildError.tooManyStates self.states.size)
  let self := { self with memoryStates := self.memoryStates + state.memoryUsage,
                          states := self.states.push state }
  self.checkSizeLimit
  return (id, self)

/-- An empty state; patch its target in later. -/
def addEmpty : BuilderM StateID := add (.empty .ZERO)
def addUnion (alternates : Array StateID) : BuilderM StateID := add (.union alternates)
def addUnionReverse (alternates : Array StateID) : BuilderM StateID :=
  add (.unionReverse alternates)
def addRange (trans : Transition) : BuilderM StateID := add (.byteRange trans)
/-- Transitions must be sorted and non-overlapping; they cannot be patched later. -/
def addSparse (transitions : Array Transition) : BuilderM StateID := add (.sparse transitions)
def addLook (next : StateID) (look : Look) : BuilderM StateID := add (.look look next)

/-- The start of capture group `groupIndex` of the current pattern. The first start of a
group records its name; groups skipped over get no name. -/
def addCaptureStart (next : StateID) (groupIndex : UInt32) (name : Option String) :
    BuilderM StateID := fun self => do
  let pid := self.currentPatternId
  let gi ← match SmallIndex.new groupIndex.toNat with
    | .ok gi => pure gi
    | .error _ => throw (BuildError.invalidCaptureIndex groupIndex)
  let mut captures := self.captures
  while pid.asUsize ≥ captures.size do
    captures := captures.push #[]
  let pidx := pid.asUsize
  if gi.asUsize ≥ captures[pidx]!.size then
    captures := captures.modify pidx fun names =>
      (names ++ Array.replicate (gi.asUsize - names.size) none).push name
  add (.captureStart pid gi next) { self with captures }

/-- The end of capture group `groupIndex` of the current pattern. -/
def addCaptureEnd (next : StateID) (groupIndex : UInt32) : BuilderM StateID := fun self => do
  let pid := self.currentPatternId
  let gi ← match SmallIndex.new groupIndex.toNat with
    | .ok gi => pure gi
    | .error _ => throw (BuildError.invalidCaptureIndex groupIndex)
  add (.captureEnd pid gi next) self

def addFail : BuilderM StateID := add .fail

/-- A match state for the current pattern. -/
def addMatch : BuilderM StateID := fun self => add (.match self.currentPatternId) self

/-- Add a transition from `fromId` to `toId`: set the target of a state with one, or append
an alternate to a union. Match and fail states are left alone. -/
def patch (fromId toId : StateID) : BuilderM Unit := fun self => do
  let i := fromId.asUsize
  let grows ← match self.states[i]? with
    | some (.union _) | some (.unionReverse _) => pure true
    | some (.sparse _) =>
      panic! "cannot patch from a sparse NFA state" -- unreachable: callers never do
    | _ => pure false
  let patchOne : State → State
    | .empty _ => .empty toId
    | .byteRange trans => .byteRange { trans with next := toId }
    | .look lk _ => .look lk toId
    | .union alternates => .union (alternates.push toId)
    | .unionReverse alternates => .unionReverse (alternates.push toId)
    | .captureStart pid gi _ => .captureStart pid gi toId
    | .captureEnd pid gi _ => .captureEnd pid gi toId
    | st => st
  let self := { self with states := self.states.modify i patchOne,
                          memoryStates := self.memoryStates + if grows then 4 else 0 }
  if grows then self.checkSizeLimit
  return ((), self)

end Builder

namespace NFA

/-- An NFA with one pattern that matches the empty string at every position. -/
def alwaysMatch : NFA :=
  let m : BuilderM NFA := do
    let _ ← Builder.startPattern
    let startId ← Builder.addCaptureStart .ZERO 0 none
    let endId ← Builder.addCaptureEnd .ZERO 0
    let matchId ← Builder.addMatch
    Builder.patch startId endId
    Builder.patch endId matchId
    let _ ← Builder.finishPattern startId
    Builder.buildM startId startId
  match m.run' Builder.new with
  | .ok nfa => nfa
  | .error _ => panic! "always_match" -- unreachable: well under every limit

/-- An NFA with no patterns that never matches. -/
def neverMatch : NFA :=
  let m : BuilderM NFA := do
    let sid ← Builder.addFail
    Builder.buildM sid sid
  match m.run' Builder.new with
  | .ok nfa => nfa
  | .error _ => panic! "never_match" -- unreachable: well under every limit

end NFA

end Leangrep.RegexAutomata.Nfa.Thompson
