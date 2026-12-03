import Std.Data.HashMap
import CODE.Leangrep.RegexAutomata.Util.Primitives
import CODE.Leangrep.RegexAutomata.Util.Search

/-!
Port of `regex-automata-0.4.15/src/util/captures.rs`: `GroupInfo`, which maps each pattern's
capture groups to names and to slots, and `Captures`, the slots a search fills in.

Names (D-021): the module is named after its main type, so `Captures` is
`Leangrep.RegexAutomata.Util.Captures` and the module's other types live in its namespace:
`Captures.GroupInfo`, `Captures.GroupInfoError`.

Deliberate differences from Rust:
- `GroupInfo` is a plain structure with the fields of Rust's `GroupInfoInner`: Lean values are
  shared by reference already, so the `Arc` goes. The inner `pattern_len`, `group_len` and
  `small_slot_len` are the outer methods. The `assert_eq!`s of `add_first_group` and
  `add_explicit_group` check only `new`'s own bookkeeping and are left out, and with them
  `add_first_group`'s pattern ID parameter.
- The inner helpers come before `new` (Lean needs a definition before its use).
- Slots are `Option Nat` (Rust's `Option<NonMaxUsize>`). There is no `slots_mut`: an engine
  updates the `slots` field (`{ caps with slots := ... }`). Methods that mutate (`clear`,
  `setPattern`) return the new value.
- Iterators are arrays: `Captures.iter`, `GroupInfo.patternNames`, `GroupInfo.allNames`.
- `Captures::matches` is `«matches»` (a Lean keyword); `GroupInfo::new` takes an array of
  arrays of names instead of nested iterators.
- Not ported: `interpolate_string`, `interpolate_string_into`, `interpolate_bytes`,
  `interpolate_bytes_into` (`util/interpolate.rs` is skipped: ripgrep interpolates with
  grep-matcher's own), `extract` and `extract_bytes` (ripgrep does not call them),
  `memory_usage` (no byte counts in Lean), and the `Debug` impls.
-/
namespace Leangrep.RegexAutomata.Util

namespace Captures

/-- Why building a `GroupInfo` failed. -/
inductive GroupInfoErrorKind where
  /-- More patterns than a `PatternID` can number. -/
  | tooManyPatterns (err : PatternIDError)
  /-- A pattern has more groups (at least `minimum`) than slot indices can number. -/
  | tooManyGroups (pattern : PatternID) (minimum : Nat)
  /-- A pattern has no groups at all, not even the implicit group 0. -/
  | missingGroups (pattern : PatternID)
  /-- A pattern's group 0 has a name. -/
  | firstMustBeUnnamed (pattern : PatternID)
  /-- Two groups of one pattern have the same name. -/
  | duplicate (pattern : PatternID) (name : String)
  deriving BEq, Repr, Inhabited

/-- An error from `GroupInfo.new`. -/
structure GroupInfoError where
  kind : GroupInfoErrorKind
  deriving BEq, Repr, Inhabited

namespace GroupInfoError

def tooManyPatterns (err : PatternIDError) : GroupInfoError := ⟨.tooManyPatterns err⟩
def tooManyGroups (pattern : PatternID) (minimum : Nat) : GroupInfoError :=
  ⟨.tooManyGroups pattern minimum⟩
def missingGroups (pattern : PatternID) : GroupInfoError := ⟨.missingGroups pattern⟩
def firstMustBeUnnamed (pattern : PatternID) : GroupInfoError := ⟨.firstMustBeUnnamed pattern⟩
def duplicate (pattern : PatternID) (name : String) : GroupInfoError := ⟨.duplicate pattern name⟩

/-- Rust's `Display for GroupInfoError`. -/
def toString (self : GroupInfoError) : String :=
  match self.kind with
  | .tooManyPatterns err => s!"too many patterns to build capture info: {err.toString}"
  | .tooManyGroups pattern minimum =>
    s!"too many capture groups (at least {minimum}) were found for pattern {pattern.asUsize}"
  | .missingGroups pattern =>
    s!"no capturing groups found for pattern {pattern.asUsize} \
      (either all patterns have zero groups or all patterns have at least one group)"
  | .firstMustBeUnnamed pattern =>
    s!"first capture group (at index 0) for pattern {pattern.asUsize} has a name \
      (it must be unnamed)"
  | .duplicate pattern name =>
    s!"duplicate capture group name '{name}' found for pattern {pattern.asUsize}"

instance : ToString GroupInfoError := ⟨toString⟩

end GroupInfoError

/-- The capture groups of every pattern of a regex: their names, and the slots a search
writes their offsets to.

Slots: the implicit group 0 of pattern `pid` has slots `2 * pid` and `2 * pid + 1`. The
explicit groups (index > 0) follow all implicit ones, pattern by pattern, two slots per group
in index order. With one pattern, group `i` has slots `2 * i` and `2 * i + 1`. -/
structure GroupInfo where
  /-- For each pattern, the slots of its explicit groups, `[start, end)`. -/
  slotRanges : Array (SmallIndex × SmallIndex) := #[]
  /-- For each pattern, a map from its group names to their indices. -/
  nameToIndex : Array (Std.HashMap String SmallIndex) := #[]
  /-- For each pattern, the name of each group, by index. -/
  indexToName : Array (Array (Option String)) := #[]

instance : Inhabited GroupInfo := ⟨{}⟩

namespace GroupInfo

/-- The number of patterns. -/
def patternLen (self : GroupInfo) : Nat := self.slotRanges.size

/-- The number of groups of a pattern, the implicit group included; 0 for an invalid
pattern. -/
def groupLen (self : GroupInfo) (pid : PatternID) : Nat :=
  match self.slotRanges[pid.asUsize]? with
  | none => 0
  | some (start, stop) => 1 + (stop.asUsize - start.asUsize) / 2

/-- The number of slots: the end of the last pattern's slot range. -/
def smallSlotLen (self : GroupInfo) : SmallIndex :=
  match self.slotRanges.back? with
  | none => SmallIndex.ZERO
  | some (_, stop) => stop

/-- Start the next pattern, with its unnamed group 0. Its explicit slots start at the current
slot count; `fixupSlotRanges` later shifts them past the implicit slots. -/
def addFirstGroup (self : GroupInfo) : GroupInfo :=
  let slotStart := self.smallSlotLen
  let { slotRanges, nameToIndex, indexToName } := self
  { slotRanges := slotRanges.push (slotStart, slotStart)
    nameToIndex := nameToIndex.push {}
    indexToName := indexToName.push #[none] }

/-- Add explicit group `group` of pattern `pid`, the last pattern started. An error if its
slots overflow or the pattern already has a group of this name. -/
def addExplicitGroup (self : GroupInfo) (pid : PatternID) (group : SmallIndex)
    (maybeName : Option String) : Except GroupInfoError GroupInfo := do
  let p := pid.asUsize
  let { slotRanges, nameToIndex, indexToName } := self
  let (start, stop) := slotRanges[p]!
  let stop ← match SmallIndex.new (stop.asUsize + 2) with
    | .ok stop => pure stop
    | .error _ => throw (.tooManyGroups pid group.asUsize)
  let slotRanges := slotRanges.set! p (start, stop)
  match maybeName with
  | some name =>
    if nameToIndex[p]!.contains name then throw (.duplicate pid name)
    return { slotRanges
             nameToIndex := nameToIndex.modify p (·.insert name group)
             indexToName := indexToName.modify p (·.push (some name)) }
  | none =>
    return { slotRanges, nameToIndex, indexToName := indexToName.modify p (·.push none) }

/-- Shift every explicit slot range past the implicit slots (two per pattern). -/
def fixupSlotRanges (self : GroupInfo) : Except GroupInfoError GroupInfo := do
  let offset := self.patternLen * 2
  let slotRanges ← self.slotRanges.mapIdxM fun i (start, stop) => do
    let groupLen := 1 + (stop.asUsize - start.asUsize) / 2
    let newEnd ← match SmallIndex.new (stop.asUsize + offset) with
      | .ok e => pure e
      | .error _ => throw (GroupInfoError.tooManyGroups (PatternID.newUnchecked i) groupLen)
    -- Since start ≤ end, a valid end makes a valid start.
    pure (SmallIndex.must (start.asUsize + offset), newEnd)
  return { self with slotRanges }

/-- Build the group information from, for each pattern in order, the names of its groups in
index order (`none` for an unnamed group). Group 0 must exist and be unnamed, and names must
be distinct within a pattern. No patterns at all is allowed. -/
def new (patternGroups : Array (Array (Option String))) : Except GroupInfoError GroupInfo := do
  let mut info : GroupInfo := {}
  for h : patternIndex in [0:patternGroups.size] do
    let pid ← match PatternID.new patternIndex with
      | .ok pid => pure pid
      | .error err => throw (GroupInfoError.tooManyPatterns err)
    let groups := patternGroups[patternIndex]
    match groups[0]? with
    | none => throw (GroupInfoError.missingGroups pid)
    | some (some _) => throw (GroupInfoError.firstMustBeUnnamed pid)
    | some none => pure ()
    info := info.addFirstGroup
    for h : groupIndex in [1:groups.size] do
      let group ← match SmallIndex.new groupIndex with
        | .ok group => pure group
        | .error _ => throw (GroupInfoError.tooManyGroups pid groupIndex)
      info ← info.addExplicitGroup pid group groups[groupIndex]
  info.fixupSlotRanges

/-- No patterns, no groups, no slots: `new #[]`. -/
def empty : GroupInfo := {}

/-- The index of the group of pattern `pid` named `name`, if there is one. -/
def toIndex (self : GroupInfo) (pid : PatternID) (name : String) : Option Nat := do
  let indices ← self.nameToIndex[pid.asUsize]?
  let index ← indices[name]?
  return index.asUsize

/-- The name of group `groupIndex` of pattern `pid`; `none` if it has none or does not
exist. -/
def toName (self : GroupInfo) (pid : PatternID) (groupIndex : Nat) : Option String :=
  (self.indexToName[pid.asUsize]? >>= (·[groupIndex]?)).join

/-- The name of each group of pattern `pid`, by index; empty for an invalid pattern. -/
def patternNames (self : GroupInfo) (pid : PatternID) : Array (Option String) :=
  self.indexToName[pid.asUsize]?.getD #[]

/-- Every group of every pattern: pattern, group index, name. -/
def allNames (self : GroupInfo) : Array (PatternID × Nat × Option String) := Id.run do
  let mut out := #[]
  for p in [0:self.patternLen] do
    let pid := PatternID.newUnchecked p
    for h : i in [0:(self.patternNames pid).size] do
      out := out.push (pid, i, (self.patternNames pid)[i])
  return out

/-- The start slot of group `groupIndex` of pattern `pid` (its end slot is one more); `none`
if either is invalid. -/
def slot (self : GroupInfo) (pid : PatternID) (groupIndex : Nat) : Option Nat :=
  if groupIndex ≥ self.groupLen pid then none
  else if groupIndex == 0 then some (pid.asUsize * 2)
  else some (self.slotRanges[pid.asUsize]!.1.asUsize + (groupIndex - 1) * 2)

/-- The start and end slots of group `groupIndex` of pattern `pid`. -/
def slots (self : GroupInfo) (pid : PatternID) (groupIndex : Nat) : Option (Nat × Nat) :=
  (self.slot pid groupIndex).map fun start => (start, start + 1)

/-- The number of slots, two per group. -/
def slotLen (self : GroupInfo) : Nat := self.smallSlotLen.asUsize

/-- The number of groups over all patterns, implicit groups included. -/
def allGroupLen (self : GroupInfo) : Nat := self.slotLen / 2

/-- The number of slots of the implicit groups: two per pattern. -/
def implicitSlotLen (self : GroupInfo) : Nat := self.patternLen * 2

/-- The number of slots of the explicit groups. -/
def explicitSlotLen (self : GroupInfo) : Nat := self.slotLen - self.implicitSlotLen

end GroupInfo

end Captures

/-- The offsets of the capture groups of a match, as slots laid out by a `GroupInfo`. -/
structure Captures where
  groupInfo : Captures.GroupInfo
  /-- The pattern that matched; `none` when there is no match. -/
  pid : Option PatternID
  /-- The slots: the start and end offset of each group, `none` where unset. -/
  slots : Array (Option Nat)
  deriving Inhabited

namespace Captures

/-- Room for every slot: the spans of the match and of every group that took part. -/
def all (groupInfo : GroupInfo) : Captures :=
  { groupInfo, pid := none, slots := Array.replicate groupInfo.slotLen none }

/-- Room for the implicit slots only: the span of the match, no groups. -/
def «matches» (groupInfo : GroupInfo) : Captures :=
  { groupInfo, pid := none, slots := Array.replicate (groupInfo.patternLen * 2) none }

/-- No slots: only which pattern matched. -/
def empty (groupInfo : GroupInfo) : Captures := { groupInfo, pid := none, slots := #[] }

def isMatch (self : Captures) : Bool := self.pid.isSome

/-- The pattern that matched, if any. -/
def pattern (self : Captures) : Option PatternID := self.pid

/-- The span of group `index` of the matching pattern, if there is a match, the group exists,
took part in the match, and has slots here. -/
def getGroup (self : Captures) (index : Nat) : Option Span := do
  let pid ← self.pattern
  let (slotStart, slotEnd) ←
    if self.groupInfo.patternLen == 1 then some (index * 2, index * 2 + 1)
    else self.groupInfo.slots pid index
  let start ← self.slots[slotStart]?.join
  let stop ← self.slots[slotEnd]?.join
  return ⟨start, stop⟩

/-- The pattern and span of the match, if there is one and its slots are kept. -/
def getMatch (self : Captures) : Option Match := do
  return Match.new (← self.pattern) (← self.getGroup 0)

/-- `getGroup` for the matching pattern's group named `name`. -/
def getGroupByName (self : Captures) (name : String) : Option Span := do
  let index ← self.groupInfo.toIndex (← self.pattern) name
  self.getGroup index

/-- The span of every group of the matching pattern, `none` for those that did not take part;
empty when there is no match. -/
def iter (self : Captures) : Array (Option Span) :=
  match self.pattern with
  | none => #[]
  | some pid => (self.groupInfo.patternNames pid).mapIdx fun i _ => self.getGroup i

/-- The number of groups of the matching pattern; 0 when there is no match. -/
def groupLen (self : Captures) : Nat :=
  match self.pattern with
  | none => 0
  | some pid => self.groupInfo.groupLen pid

/-- No match, and every slot unset. -/
def clear (self : Captures) : Captures :=
  { self with pid := none, slots := self.slots.map fun _ => none }

/-- Set the matching pattern; the slots are unchanged. -/
def setPattern (self : Captures) (pid : Option PatternID) : Captures := { self with pid }

end Captures

end Leangrep.RegexAutomata.Util
