import CODE.Leangrep.RegexSyntax.Hir
import CODE.Leangrep.RegexAutomata.Util.Primitives
import CODE.Leangrep.RegexAutomata.Util.Search
import CODE.Leangrep.RegexAutomata.Util.Look
import CODE.Leangrep.RegexAutomata.Util.Captures
import CODE.Leangrep.RegexAutomata.Util.Alphabet

/-!
Port of `regex-automata-0.4.15/src/nfa/thompson/nfa.rs`: the Thompson `NFA`, its `State`s and
their `Transition`s.

Names: Rust re-exports `NFA`, `State`, `Transition` and `SparseTransitions` as
`nfa::thompson::*`, so they live in the namespace `Leangrep.RegexAutomata.Nfa.Thompson`.

Deliberate differences from Rust:
- `NFA` is a plain structure with the fields of Rust's `Inner` (no `Arc`), and `Inner`'s
  crate-internal methods (`add`, `set_starts`, `set_captures`, `remap`, `into_nfa`) are
  functions on it that return the new value. The field holding every pattern's start state is
  `startPatterns`, since `startPattern` is the method that looks one up.
- No `Dense` state and no `DenseTransitions`: Rust's builder never makes one.
- `State::Match` is `State.«match»` (a Lean keyword, D-021). `matches` (a Lean keyword) is
  `matchesAt`.
- `always_match` and `never_match` are in `Builder.lean`: they use the builder, which Lean
  needs defined first. `new`, `new_many`, `config` and `compiler` come with the compiler
  (P3.6).
- Not ported: `memory_usage` and `memory_extra` (only the builder's size limit counts bytes),
  `PatternIter` (`patterns` is an array), the `state_has_small_size` tests (Rust layout). The `always_match` and `never_match` tests,
  which search with the PikeVM, are in `automata-nfa`.
-/
namespace Leangrep.RegexAutomata.Nfa.Thompson
open RegexSyntax.Hir (Look LookSet)
open Util.Look (LookMatcher)
open Util.Captures (GroupInfo GroupInfoError)
open Util.Alphabet (ByteClassSet ByteClasses)

/-- A transition on the bytes `start` to `end`, both included, to the state `next`. -/
structure Transition where
  start : UInt8
  «end» : UInt8
  next : StateID
  deriving BEq, Hashable, Repr, Inhabited

namespace Transition

def matchesByte (self : Transition) (byte : UInt8) : Bool :=
  self.start ≤ byte && byte ≤ self.end

/-- Does the byte at `pos` of the haystack match? `false` past its end. -/
def matchesAt (self : Transition) (haystack : ByteArray) (pos : Nat) : Bool :=
  match haystack[pos]? with
  | some b => self.matchesByte b
  | none => false

/-- Does the alphabet unit fall in the range? Never for end of input. -/
def matchesUnit (self : Transition) (unit : Util.Alphabet.Unit) : Bool :=
  unit.asU8.any self.matchesByte

/-- Rust's `Debug for Transition`. -/
def toDebug (self : Transition) : String :=
  if self.start == self.end then s!"{debugByte self.start} => {self.next.asUsize}"
  else s!"{debugByte self.start}-{debugByte self.end} => {self.next.asUsize}"

end Transition

/-- Non-overlapping transitions sorted by byte range. -/
structure SparseTransitions where
  transitions : Array Transition
  deriving BEq, Repr, Inhabited

namespace SparseTransitions

/-- The state the byte `byte` leads to, if any. A linear scan, as in Rust. -/
def matchesByte (self : SparseTransitions) (byte : UInt8) : Option StateID := Id.run do
  for t in self.transitions do
    if t.start > byte then return none
    else if t.matchesByte byte then return some t.next
  return none

/-- The state the byte at `pos` leads to; `none` past the haystack's end. -/
def matchesAt (self : SparseTransitions) (haystack : ByteArray) (pos : Nat) : Option StateID :=
  haystack[pos]? >>= self.matchesByte

/-- The state the alphabet unit leads to; `none` for end of input. -/
def matchesUnit (self : SparseTransitions) (unit : Util.Alphabet.Unit) : Option StateID :=
  unit.asU8 >>= self.matchesByte

end SparseTransitions

/-- A state of a Thompson NFA. -/
inductive State where
  /-- One transition on a contiguous range of bytes. -/
  | byteRange (trans : Transition)
  /-- Several transitions; no byte matches more than one. -/
  | sparse (s : SparseTransitions)
  /-- A conditional epsilon transition, taken if the assertion holds. -/
  | look (look : Look) (next : StateID)
  /-- Epsilon transitions to each alternate; earlier ones are preferred. -/
  | union (alternates : Array StateID)
  /-- A union of exactly two alternates, `alt1` preferred. -/
  | binaryUnion (alt1 alt2 : StateID)
  /-- An epsilon transition that records the current position in capture slot `slot`. -/
  | capture (next : StateID) (patternId : PatternID) (groupIndex : SmallIndex) (slot : SmallIndex)
  /-- A dead state: no transitions. -/
  | fail
  /-- A match of pattern `patternId`. -/
  | «match» (patternId : PatternID)
  deriving BEq, Repr, Inhabited

namespace State

/-- Does this state have only epsilon transitions? -/
def isEpsilon : State → Bool
  | .byteRange .. | .sparse .. | .fail | .match .. => false
  | .look .. | .union .. | .binaryUnion .. | .capture .. => true

/-- Rewrite every state ID this state points to through `remap`. -/
def remap (self : State) (remap : Array StateID) : State :=
  let r (sid : StateID) : StateID := remap[sid.asUsize]!
  match self with
  | .byteRange trans => .byteRange { trans with next := r trans.next }
  | .sparse s => .sparse ⟨s.transitions.map fun t => { t with next := r t.next }⟩
  | .look lk next => .look lk (r next)
  | .union alternates => .union (alternates.map r)
  | .binaryUnion alt1 alt2 => .binaryUnion (r alt1) (r alt2)
  | .capture next pid group slot => .capture (r next) pid group slot
  | .fail => .fail
  | .match pid => .match pid

/-- Rust's `Debug for Look`: the variant's name. -/
def lookName : Look → String
  | .start => "Start" | .end => "End" | .startLF => "StartLF" | .endLF => "EndLF"
  | .startCRLF => "StartCRLF" | .endCRLF => "EndCRLF"
  | .wordAscii => "WordAscii" | .wordAsciiNegate => "WordAsciiNegate"
  | .wordUnicode => "WordUnicode" | .wordUnicodeNegate => "WordUnicodeNegate"
  | .wordStartAscii => "WordStartAscii" | .wordEndAscii => "WordEndAscii"
  | .wordStartUnicode => "WordStartUnicode" | .wordEndUnicode => "WordEndUnicode"
  | .wordStartHalfAscii => "WordStartHalfAscii" | .wordEndHalfAscii => "WordEndHalfAscii"
  | .wordStartHalfUnicode => "WordStartHalfUnicode"
  | .wordEndHalfUnicode => "WordEndHalfUnicode"

/-- Rust's `Debug for State`. -/
def toDebug : State → String
  | .byteRange trans => trans.toDebug
  | .sparse s => s!"sparse({", ".intercalate (s.transitions.map (·.toDebug)).toList})"
  | .look lk next => s!"{lookName lk} => {next.asUsize}"
  | .union alternates =>
    s!"union({", ".intercalate (alternates.map (toString ·.asUsize)).toList})"
  | .binaryUnion alt1 alt2 => s!"binary-union({alt1.asUsize}, {alt2.asUsize})"
  | .capture next pid group slot =>
    s!"capture(pid={pid.asUsize}, group={group.asUsize}, slot={slot.asUsize}) => {next.asUsize}"
  | .fail => "FAIL"
  | .match pid => s!"MATCH({pid.asUsize})"

end State

/-- A Thompson NFA: states, start states, capture groups, and facts computed while building. -/
structure NFA where
  states : Array State := #[]
  startAnchored : StateID := StateID.ZERO
  startUnanchored : StateID := StateID.ZERO
  /-- The anchored start state of each pattern. -/
  startPatterns : Array StateID := #[]
  groupInfo : GroupInfo := {}
  /-- The boundaries of the byte equivalence classes, collected as states are added. Two
  bytes in one class never decide between a match and a non-match. -/
  byteClassSet : ByteClassSet := {}
  /-- `byteClassSet` as a map from byte to class, computed by `intoNfa`. -/
  byteClasses : ByteClasses := ByteClasses.empty
  /-- Is there a capture state? -/
  hasCapture : Bool := false
  /-- Can some pattern match the empty string (is a match state reachable from a pattern's
  start through epsilon transitions)? -/
  hasEmpty : Bool := false
  utf8 : Bool := false
  reverse : Bool := false
  lookMatcher : LookMatcher := {}
  /-- Every assertion in some look state. -/
  lookSetAny : LookSet := LookSet.empty
  /-- Every assertion reachable from some pattern's start through epsilon transitions. -/
  lookSetPrefixAny : LookSet := LookSet.empty
  deriving Inhabited

namespace NFA

/-- The pattern IDs, in order. -/
def patterns (self : NFA) : Array PatternID :=
  (Array.range self.startPatterns.size).map PatternID.newUnchecked

def patternLen (self : NFA) : Nat := self.startPatterns.size

/-- The anchored start state of pattern `pid`. -/
def startPattern (self : NFA) (pid : PatternID) : Option StateID :=
  self.startPatterns[pid.asUsize]?

def state (self : NFA) (id : StateID) : State := self.states[id.asUsize]!

/-- The boundaries of the byte classes, as a set. -/
def byteClassSet? (self : NFA) : ByteClassSet := self.byteClassSet

/-- The byte equivalence classes of this NFA's transitions and assertions. -/
def byteClasses? (self : NFA) : ByteClasses := self.byteClasses

def isUtf8 (self : NFA) : Bool := self.utf8
def isReverse (self : NFA) : Bool := self.reverse
def isAlwaysStartAnchored (self : NFA) : Bool := self.startAnchored == self.startUnanchored

-- Rust's `Inner` methods, used by the builder.

/-- Compute the byte classes, `hasEmpty` and `lookSetPrefixAny` once every state is in place. -/
def intoNfa (self : NFA) : NFA := Id.run do
  let self := { self with byteClasses := self.byteClassSet.byteClasses }
  let mut hasEmpty := self.hasEmpty
  let mut lookSetPrefixAny := self.lookSetPrefixAny
  for startId in self.startPatterns do
    let mut stack := #[startId]
    let mut seen := Array.replicate self.states.size false
    let mut prefixAny := LookSet.empty
    while h : stack.size > 0 do
      let sid := stack[stack.size - 1]
      stack := stack.pop
      if seen[sid.asUsize]! then continue
      seen := seen.set! sid.asUsize true
      match self.states[sid.asUsize]! with
      | .byteRange .. | .sparse .. | .fail => continue
      | .match .. => hasEmpty := true
      | .look lk next =>
        prefixAny := prefixAny.insert lk
        stack := stack.push next
      | .union alternates => stack := stack ++ alternates
      | .binaryUnion alt1 alt2 => stack := stack.push alt2 |>.push alt1
      | .capture next .. => stack := stack.push next
    lookSetPrefixAny := lookSetPrefixAny.union prefixAny
  return { self with hasEmpty, lookSetPrefixAny }

/-- Append a state, recording what it says about the NFA, and return its ID. -/
def add (self : NFA) (state : State) : NFA × StateID :=
  let self := match state with
    | .byteRange t => { self with byteClassSet := self.byteClassSet.setRange t.start t.end }
    | .sparse s =>
      let set := s.transitions.foldl (fun (acc : ByteClassSet) (t : Transition) => acc.setRange t.start t.end) self.byteClassSet
      { self with byteClassSet := set }
    | .look lk _ =>
      { self with
        byteClassSet := self.lookMatcher.addToByteset lk self.byteClassSet
        lookSetAny := self.lookSetAny.insert lk }
    | .capture .. => { self with hasCapture := true }
    | _ => self
  let id := StateID.must self.states.size
  ({ self with states := self.states.push state }, id)

def setStarts (self : NFA) (startAnchored startUnanchored : StateID)
    (startPattern : Array StateID) : NFA :=
  { self with startAnchored, startUnanchored, startPatterns := startPattern }

def setUtf8 (self : NFA) (yes : Bool) : NFA := { self with utf8 := yes }
def setReverse (self : NFA) (yes : Bool) : NFA := { self with reverse := yes }
def setLookMatcher (self : NFA) (m : LookMatcher) : NFA := { self with lookMatcher := m }

def setCaptures (self : NFA) (captures : Array (Array (Option String))) :
    Except GroupInfoError NFA := do
  return { self with groupInfo := ← GroupInfo.new captures }

/-- Rewrite every state ID through `oldToNew`. -/
def remap (self : NFA) (oldToNew : Array StateID) : NFA :=
  let r (sid : StateID) : StateID := oldToNew[sid.asUsize]!
  { self with
    states := self.states.map (·.remap oldToNew)
    startAnchored := r self.startAnchored
    startUnanchored := r self.startUnanchored
    startPatterns := self.startPatterns.map r }

/-- Rust's `Debug for NFA`. -/
def toDebug (self : NFA) : String := Id.run do
  let pad (n : Nat) : String := "".pushn '0' (6 - (toString n).length) ++ toString n
  let mut out := "thompson::NFA(\n"
  for h : i in [0:self.states.size] do
    let status :=
      if i == self.startAnchored.asUsize then '^'
      else if i == self.startUnanchored.asUsize then '>' else ' '
    out := out ++ s!"{status}{pad i}: {self.states[i].toDebug}\n"
  if self.startPatterns.size > 1 then
    out := out ++ "\n"
    for h : pid in [0:self.startPatterns.size] do
      out := out ++ s!"START({pad pid}): {self.startPatterns[pid].asUsize}\n"
  return out ++ s!"\ntransition equivalence classes: {self.byteClasses.toDebug}\n)\n"

end NFA

end Leangrep.RegexAutomata.Nfa.Thompson
