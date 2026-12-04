import CODE.Leangrep.RegexSyntax.Parser
import CODE.Leangrep.RegexAutomata.Util.Captures
import Tests.Harness

/-!
Suite `automata-captures` (PLAN.md P3.4): the doc examples of
`regex-automata-0.4.15/src/util/captures.rs`, every assertion, in file order.

There is no NFA or PikeVM yet (P3.5, P3.9), so two things are done by hand:
- `NFA::new_many(patterns).group_info()` is `nfaInfo patterns`: `GroupInfo.new` over the
  capture groups of each pattern as parsed by `RegexSyntax.parse`. `NFA::always_match()`
  has one pattern with one unnamed group, `NFA::never_match()` and NFAs built with
  `WhichCaptures::None` have none (`GroupInfo.new #[]`).
- `re.captures(&mut cache, hay, &mut caps)` is `found caps pid slots`: the pattern and slots
  the PikeVM leaves for that example, read off the example's own assertions (or, for the
  date examples, the obvious spans).

Not ported: the examples of `interpolate_string`, `interpolate_string_into`,
`interpolate_bytes`, `interpolate_bytes_into`, `extract` and `extract_bytes`, whose functions
are not ported (`Util/Captures.lean` header).
-/
namespace Tests.AutomataCaptures
open Leangrep.RegexSyntax (Hir)
open Leangrep.RegexAutomata (PatternID Span Match)
open Leangrep.RegexAutomata.Util (Captures)
open Leangrep.RegexAutomata.Util.Captures (GroupInfo GroupInfoErrorKind)

/-- The names of the explicit capture groups of `h`, in index order (the order of their
opening parentheses, which is a pre-order walk). -/
partial def captureNames (h : Hir) : Array (Option String) :=
  (match h.kind with | .capture c => #[c.name] | _ => #[]) ++
    h.kind.subs.flatMap captureNames

/-- `NFA::new_many(patterns).group_info()`. -/
def nfaInfo (name : String) (patterns : Array String) : TestM GroupInfo := do
  let mut groups := #[]
  for p in patterns do
    match Leangrep.RegexSyntax.parse p with
    | .ok h => groups := groups.push (#[none] ++ captureNames h)
    | .error _ => fail name s!"pattern {repr p} does not parse"; return {}
  match GroupInfo.new groups with
  | .ok info => return info
  | .error e => fail name s!"GroupInfo.new: {e}"; return {}

/-- The `Captures` after a search that matched pattern `pid`, with the slots the PikeVM
writes. The slot count must be the one `caps` was created with. -/
def found (name : String) (caps : Captures) (pid : Nat) (slots : Array (Option Nat)) :
    TestM Captures := do
  checkEq s!"{name}: slot count" caps.slots.size slots.size
  return { caps with pid := some (PatternID.must pid), slots }

def sp (start stop : Nat) : Option Span := some ⟨start, stop⟩
def pid (n : Nat) : PatternID := PatternID.must n

/-- The error kind of a failed `GroupInfo.new`, `none` on success. -/
def errKind : Except Captures.GroupInfoError GroupInfo → Option GroupInfoErrorKind
  | .ok _ => none
  | .error e => some e.kind

/-- The slots of `^(?P<first>\pL+)\s+(?P<last>\pL+)$` on "Bruce Springsteen". -/
def bruceSlots : Array (Option Nat) := #[some 0, some 17, some 0, some 5, some 6, some 17]

-- `Captures` (type), example
def capturesDate : TestM Unit := do
  let n := "Captures"
  let info ← nfaInfo n #[r"^([0-9]{4})-([0-9]{2})-([0-9]{2})$"]
  let caps ← found n (Captures.all info) 0 #[some 0, some 10, some 0, some 4, some 5, some 7,
    some 8, some 10]
  check s!"{n}: is_match" caps.isMatch
  checkEq s!"{n}: group 1" (caps.getGroup 1) (sp 0 4)
  checkEq s!"{n}: group 2" (caps.getGroup 2) (sp 5 7)
  checkEq s!"{n}: group 3" (caps.getGroup 3) (sp 8 10)

-- `Captures` (type), example: named capturing groups
def capturesDateNamed : TestM Unit := do
  let n := "Captures named"
  let info ← nfaInfo n #[r"^(?P<y>[0-9]{4})-(?P<m>[0-9]{2})-(?P<d>[0-9]{2})$"]
  let caps ← found n (Captures.all info) 0 #[some 0, some 10, some 0, some 4, some 5, some 7,
    some 8, some 10]
  check s!"{n}: is_match" caps.isMatch
  checkEq s!"{n}: y" (caps.getGroupByName "y") (sp 0 4)
  checkEq s!"{n}: m" (caps.getGroupByName "m") (sp 5 7)
  checkEq s!"{n}: d" (caps.getGroupByName "d") (sp 8 10)

def lowerUpperDigits : String := r"^(?:(?P<lower>[a-z]+)|(?P<upper>[A-Z]+))(?P<digits>[0-9]+)$"

-- `Captures::all`
def capturesAll : TestM Unit := do
  let n := "Captures::all"
  let info ← nfaInfo n #[lowerUpperDigits]
  let caps ← found n (Captures.all info) 0 #[some 0, some 6, none, none, some 0, some 3,
    some 3, some 6]
  check s!"{n}: is_match" caps.isMatch
  checkEq s!"{n}: get_match" caps.getMatch (some (Match.must 0 ⟨0, 6⟩))
  checkEq s!"{n}: lower" (caps.getGroupByName "lower") none
  checkEq s!"{n}: upper" (caps.getGroupByName "upper") (sp 0 3)
  checkEq s!"{n}: digits" (caps.getGroupByName "digits") (sp 3 6)

-- `Captures::matches`
def capturesMatches : TestM Unit := do
  let n := "Captures::matches"
  let info ← nfaInfo n #[lowerUpperDigits]
  let caps ← found n (Captures.matches info) 0 #[some 0, some 6]
  check s!"{n}: is_match" caps.isMatch
  checkEq s!"{n}: get_match" caps.getMatch (some (Match.must 0 ⟨0, 6⟩))
  checkEq s!"{n}: lower" (caps.getGroupByName "lower") none
  checkEq s!"{n}: upper" (caps.getGroupByName "upper") none
  checkEq s!"{n}: digits" (caps.getGroupByName "digits") none

-- `Captures::empty`
def capturesEmpty : TestM Unit := do
  let n := "Captures::empty"
  let info ← nfaInfo n #[r"[a-z]+", r"[A-Z]+"]
  let caps ← found n (Captures.empty info) 0 #[]
  check s!"{n}: is_match" caps.isMatch
  checkEq s!"{n}: pattern" caps.pattern (some (pid 0))
  checkEq s!"{n}: get_match" caps.getMatch none
  let caps ← found n caps 1 #[]
  check s!"{n}: is_match 2" caps.isMatch
  checkEq s!"{n}: pattern 2" caps.pattern (some (pid 1))
  checkEq s!"{n}: get_match 2" caps.getMatch none

-- `Captures::is_match`
def capturesIsMatch : TestM Unit := do
  let n := "Captures::is_match"
  let info ← nfaInfo n #[r"[a-z]+"]
  let caps ← found n (Captures.empty info) 0 #[]
  check s!"{n}" caps.isMatch
  check s!"{n}: no match" !(Captures.empty info).isMatch

-- `Captures::pattern`
def capturesPattern : TestM Unit := do
  let n := "Captures::pattern"
  let info ← nfaInfo n #[r"[a-z]+", r"[A-Z]+"]
  let caps ← found n (Captures.empty info) 1 #[]
  checkEq s!"{n}" caps.pattern (some (pid 1))
  checkEq s!"{n}: get_match" caps.getMatch none

-- `Captures::get_match`
def capturesGetMatch : TestM Unit := do
  let n := "Captures::get_match"
  let info ← nfaInfo n #[r"[a-z]+", r"[A-Z]+"]
  let caps ← found n (Captures.all info) 1 #[none, none, some 0, some 3]
  checkEq s!"{n}" caps.getMatch (some (Match.must 1 ⟨0, 3⟩))

def firstLast : String := r"^(?P<first>\pL+)\s+(?P<last>\pL+)$"

-- `Captures::get_group`
def capturesGetGroup : TestM Unit := do
  let n := "Captures::get_group"
  let info ← nfaInfo n #[firstLast]
  let caps ← found n (Captures.all info) 0 bruceSlots
  checkEq s!"{n}: get_match" caps.getMatch (some (Match.must 0 ⟨0, 17⟩))
  checkEq s!"{n}: 1" (caps.getGroup 1) (sp 0 5)
  checkEq s!"{n}: 2" (caps.getGroup 2) (sp 6 17)
  checkEq s!"{n}: 3" (caps.getGroup 3) none
  checkEq s!"{n}: huge" (caps.getGroup 9944060567225171988) none

-- `Captures::get_group_by_name`
def capturesGetGroupByName : TestM Unit := do
  let n := "Captures::get_group_by_name"
  let info ← nfaInfo n #[firstLast]
  let caps ← found n (Captures.all info) 0 bruceSlots
  checkEq s!"{n}: get_match" caps.getMatch (some (Match.must 0 ⟨0, 17⟩))
  checkEq s!"{n}: first" (caps.getGroupByName "first") (sp 0 5)
  checkEq s!"{n}: last" (caps.getGroupByName "last") (sp 6 17)
  checkEq s!"{n}: middle" (caps.getGroupByName "middle") none

def firstMiddleLast : String := r"^(?P<first>\pL+)\s+(?:(?P<middle>\pL+)\s+)?(?P<last>\pL+)$"

-- `Captures::iter`, both examples
def capturesIter : TestM Unit := do
  let n := "Captures::iter"
  let info ← nfaInfo n #[firstMiddleLast]
  let caps ← found n (Captures.all info) 0 #[some 0, some 18, some 0, some 5, some 6, some 11,
    some 12, some 18]
  check s!"{n}: is_match" caps.isMatch
  checkEq s!"{n}: Harry James Potter" caps.iter #[sp 0 18, sp 0 5, sp 6 11, sp 12 18]
  let caps ← found n (Captures.all info) 0 #[some 0, some 12, some 0, some 5, none, none,
    some 6, some 12]
  check s!"{n}: is_match 2" caps.isMatch
  checkEq s!"{n}: Harry Potter" caps.iter #[sp 0 12, sp 0 5, none, sp 6 12]
  checkEq s!"{n}: no match" (Captures.all info).iter #[]

-- `Captures::group_len`
def capturesGroupLen : TestM Unit := do
  let n := "Captures::group_len"
  let info ← nfaInfo n #[firstMiddleLast]
  let caps ← found n (Captures.all info) 0 #[some 0, some 12, some 0, some 5, none, none,
    some 6, some 12]
  checkEq s!"{n}" caps.groupLen 4
  checkEq s!"{n}: no match" (Captures.all info).groupLen 0

-- `Captures::group_info`
def capturesGroupInfo : TestM Unit := do
  let n := "Captures::group_info"
  let info ← nfaInfo n #[r"(?P<foo>a)", r"(a)(b)", r"ab", r"(?P<bar>a)(?P<quux>a)",
    r"(?P<foo>z)"]
  let caps := Captures.all info
  checkEq s!"{n}" caps.groupInfo.allNames #[
    (pid 0, 0, none), (pid 0, 1, some "foo"),
    (pid 1, 0, none), (pid 1, 1, none), (pid 1, 2, none),
    (pid 2, 0, none),
    (pid 3, 0, none), (pid 3, 1, some "bar"), (pid 3, 2, some "quux"),
    (pid 4, 0, none), (pid 4, 1, some "foo")]

-- `Captures::clear`
def capturesClear : TestM Unit := do
  let n := "Captures::clear"
  let info ← nfaInfo n #[firstLast]
  let caps ← found n (Captures.all info) 0 bruceSlots
  check s!"{n}: is_match" caps.isMatch
  checkEq s!"{n}: slots" caps.slots bruceSlots
  let caps := caps.clear
  check s!"{n}: cleared, no match" !caps.isMatch
  checkEq s!"{n}: cleared slots" caps.slots #[none, none, none, none, none, none]

-- `Captures::set_pattern`
def capturesSetPattern : TestM Unit := do
  let n := "Captures::set_pattern"
  let info ← nfaInfo n #[firstLast]
  let caps ← found n (Captures.all info) 0 bruceSlots
  check s!"{n}: is_match" caps.isMatch
  check s!"{n}: pattern is some" caps.pattern.isSome
  checkEq s!"{n}: slots" caps.slots bruceSlots
  let caps := caps.setPattern none
  check s!"{n}: no match" !caps.isMatch
  check s!"{n}: pattern is none" !caps.pattern.isSome
  checkEq s!"{n}: slots kept" caps.slots bruceSlots

-- `Captures::slots`
def capturesSlots : TestM Unit := do
  let n := "Captures::slots"
  let info ← nfaInfo n #[r"[a-z]+", r"[0-9]+"]
  let caps ← found n (Captures.all info) 1 #[none, none, some 0, some 3]
  checkEq s!"{n}: pattern" caps.pattern (some (pid 1))
  checkEq s!"{n}" caps.slots #[none, none, some 0, some 3]

/-- The group names of the `GroupInfo` examples. -/
def exampleGroups : Array (Array (Option String)) := #[
  #[none, some "foo"],
  #[none],
  #[none, none, none, some "bar", none],
  #[none, none, some "foo"]]

def exampleInfo (n : String) : TestM GroupInfo :=
  match GroupInfo.new exampleGroups with
  | .ok info => return info
  | .error e => do fail n s!"GroupInfo.new: {e}"; return {}

-- `GroupInfo` (type), example
def groupInfoType : TestM Unit := do
  let n := "GroupInfo"
  let info ← exampleInfo n
  checkEq s!"{n}: pattern_len" info.patternLen 4
  checkEq s!"{n}: group_len 0" (info.groupLen (pid 0)) 2
  checkEq s!"{n}: group_len 1" (info.groupLen (pid 1)) 1
  checkEq s!"{n}: group_len 2" (info.groupLen (pid 2)) 5
  checkEq s!"{n}: group_len 3" (info.groupLen (pid 3)) 3
  checkEq s!"{n}: group_len 999" (info.groupLen (pid 999)) 0
  checkEq s!"{n}: slot_len" info.slotLen 22
  checkEq s!"{n}: to_name 3 2" (info.toName (pid 3) 2) (some "foo")
  checkEq s!"{n}: to_name 2 4" (info.toName (pid 2) 4) none
  checkEq s!"{n}: to_index 0 foo" (info.toIndex (pid 0) "foo") (some 1)
  checkEq s!"{n}: to_index 3 foo" (info.toIndex (pid 3) "foo") (some 2)

-- `GroupInfo` (type), example: mapping from capture groups to slots
def groupInfoSlots : TestM Unit := do
  let n := "GroupInfo slots"
  let info ← exampleInfo n
  for (p, g, expected) in [
      (0, 0, some (0, 1)), (1, 0, some (2, 3)), (2, 0, some (4, 5)), (3, 0, some (6, 7)),
      (0, 1, some (8, 9)), (2, 1, some (10, 11)), (2, 2, some (12, 13)),
      (2, 3, some (14, 15)), (2, 4, some (16, 17)), (3, 1, some (18, 19)),
      (3, 2, some (20, 21)),
      (5, 0, none), (1, 1, none)] do
    checkEq s!"{n}: {p} {g}" (info.slots (pid p) g) expected

-- `GroupInfo::new`: the example, empty `GroupInfo`, error conditions
def groupInfoNew : TestM Unit := do
  let n := "GroupInfo::new"
  let info ← exampleInfo n
  checkEq s!"{n}: pattern_len" info.patternLen 4
  checkEq s!"{n}: slot_len" info.slotLen 22
  let info := GroupInfo.empty
  checkEq s!"{n}: empty pattern_len" info.patternLen 0
  checkEq s!"{n}: empty slot_len" info.slotLen 0
  checkEq s!"{n}: a pattern without groups"
    (errKind (GroupInfo.new #[#[none, some "a"], #[none], #[]])) (some (.missingGroups (pid 2)))
  checkEq s!"{n}: no patterns" (errKind (GroupInfo.new #[])) none
  checkEq s!"{n}: group 0 named"
    (errKind (GroupInfo.new #[#[some "foo"]])) (some (.firstMustBeUnnamed (pid 0)))
  checkEq s!"{n}: duplicate name"
    (errKind (GroupInfo.new #[#[none, some "foo", some "foo"]]))
    (some (.duplicate (pid 0) "foo"))
  checkEq s!"{n}: same name in two patterns"
    (errKind (GroupInfo.new #[#[none, some "foo"], #[none, some "foo"]])) none

-- `GroupInfo::empty`
def groupInfoEmpty : TestM Unit := do
  let n := "GroupInfo::empty"
  let info := GroupInfo.empty
  checkEq s!"{n}: pattern_len" info.patternLen 0
  checkEq s!"{n}: all_group_len" info.allGroupLen 0
  checkEq s!"{n}: slot_len" info.slotLen 0

-- `GroupInfo::to_index`
def groupInfoToIndex : TestM Unit := do
  let n := "GroupInfo::to_index"
  let groups ← nfaInfo n #[r"a(?P<quux>\w+)z(?P<foo>\s+)", r"a(?P<foo>\d+)z"]
  checkEq s!"{n}: 0 foo" (groups.toIndex (pid 0) "foo") (some 2)
  checkEq s!"{n}: 1 foo" (groups.toIndex (pid 1) "foo") (some 1)
  check s!"{n}: 0 quux" (groups.toIndex (pid 0) "quux").isSome
  check s!"{n}: 1 quux" (groups.toIndex (pid 1) "quux").isNone

-- `GroupInfo::to_name`
def groupInfoToName : TestM Unit := do
  let n := "GroupInfo::to_name"
  let groups ← nfaInfo n #[r"a(?P<foo>\w+)z(\s+)x(\d+)", r"a(\d+)z(?P<foo>\s+)"]
  for (p, i, expected) in [
      (0, 0, none), (0, 1, some "foo"), (0, 2, none), (0, 3, none),
      (1, 0, none), (1, 1, none), (1, 2, some "foo"), (1, 3, none)] do
    checkEq s!"{n}: {p} {i}" (groups.toName (pid p) i) expected

-- `GroupInfo::pattern_names`
def groupInfoPatternNames : TestM Unit := do
  let n := "GroupInfo::pattern_names"
  let info ← nfaInfo n #[r"(a)(?P<foo>b)(c)(d)(?P<bar>e)"]
  checkEq s!"{n}" (info.patternNames PatternID.ZERO)
    #[none, none, some "foo", none, none, some "bar"]
  checkEq s!"{n}: invalid pattern" (info.patternNames (pid 999)).size 0

-- `GroupInfo::all_names`, both examples
def groupInfoAllNames : TestM Unit := do
  let n := "GroupInfo::all_names"
  let info ← nfaInfo n #[r"(?P<foo>a)", r"a", r"(a)"]
  checkEq s!"{n}" info.allNames #[
    (pid 0, 0, none), (pid 0, 1, some "foo"), (pid 1, 0, none), (pid 2, 0, none),
    (pid 2, 1, none)]
  -- `WhichCaptures::None`: the NFA's group info is empty.
  checkEq s!"{n}: no captures" GroupInfo.empty.allNames.size 0

-- `GroupInfo::slots` and `GroupInfo::slot`
def groupInfoSlot : TestM Unit := do
  let n := "GroupInfo::slots"
  let info ← nfaInfo n #[r"a", r"b"]
  check s!"{n}: distinct patterns" (info.slots (pid 0) 0 != info.slots (pid 1) 0)
  match info.slots PatternID.ZERO 0 with
  | some (start, stop) => check s!"{n}: start != end" (start != stop)
  | none => fail s!"{n}: start != end" "no slots for group 0"
  check "GroupInfo::slot: distinct patterns" (info.slot (pid 0) 0 != info.slot (pid 1) 0)

/-- `NFA::always_match().group_info()`: one pattern, its unnamed group 0. -/
def alwaysMatchInfo : GroupInfo :=
  match GroupInfo.new #[#[none]] with
  | .ok info => info
  | .error _ => {}

-- `GroupInfo::pattern_len`
def groupInfoPatternLen : TestM Unit := do
  let n := "GroupInfo::pattern_len"
  let info ← nfaInfo n #[r"[0-9]+", r"[a-z]+", r"[A-Z]+"]
  checkEq s!"{n}" info.patternLen 3
  checkEq s!"{n}: never_match" GroupInfo.empty.patternLen 0
  checkEq s!"{n}: always_match" alwaysMatchInfo.patternLen 1

-- `GroupInfo::group_len`
def groupInfoGroupLen : TestM Unit := do
  let n := "GroupInfo::group_len"
  let info ← nfaInfo n #[r"(a)(b)(c)"]
  checkEq s!"{n}: (a)(b)(c)" (info.groupLen PatternID.ZERO) 4
  let info ← nfaInfo n #[r"abc"]
  checkEq s!"{n}: abc" (info.groupLen PatternID.ZERO) 1
  -- `WhichCaptures::None`, for `abc` and for `(a)(b)(c)`.
  checkEq s!"{n}: no captures" (GroupInfo.empty.groupLen PatternID.ZERO) 0

-- `GroupInfo::all_group_len`
def groupInfoAllGroupLen : TestM Unit := do
  let n := "GroupInfo::all_group_len"
  let info ← nfaInfo n #[r"(a)(b)(c)"]
  checkEq s!"{n}: (a)(b)(c)" info.allGroupLen 4
  let info ← nfaInfo n #[r"abc"]
  checkEq s!"{n}: abc" info.allGroupLen 1
  let info ← nfaInfo n #[r"(a)", r"b", r"(c)"]
  checkEq s!"{n}: three patterns" info.allGroupLen 5
  -- `WhichCaptures::None`, for `abc` and for `(a)(b)(c)`.
  checkEq s!"{n}: no captures" GroupInfo.empty.allGroupLen 0
  checkEq s!"{n}: no captures, group_len" (GroupInfo.empty.groupLen PatternID.ZERO) 0

-- `GroupInfo::slot_len`
def groupInfoSlotLen : TestM Unit := do
  let info ← exampleInfo "GroupInfo::slot_len"
  checkEq "GroupInfo::slot_len" info.slotLen 22

-- `GroupInfo::implicit_slot_len` and `GroupInfo::explicit_slot_len` (the same example)
def groupInfoImplicitExplicit : TestM Unit := do
  for n in ["GroupInfo::implicit_slot_len", "GroupInfo::explicit_slot_len"] do
    match GroupInfo.new #[#[none, some "foo", some "bar"]] with
    | .error e => fail n s!"GroupInfo.new: {e}"
    | .ok info =>
      checkEq s!"{n}: slot_len" info.slotLen 6
      checkEq s!"{n}: implicit" info.implicitSlotLen 2
      checkEq s!"{n}: explicit" info.explicitSlotLen 4

/-- Not from Rust: the error messages, and `get_group` through the multi-pattern slot
mapping. -/
def extra : TestM Unit := do
  let n := "extra"
  checkEq s!"{n}: missing groups message"
    (toString (Captures.GroupInfoError.missingGroups (pid 2)))
    ("no capturing groups found for pattern 2 (either all patterns have zero groups or all " ++
      "patterns have at least one group)")
  checkEq s!"{n}: duplicate message" (toString (Captures.GroupInfoError.duplicate (pid 0) "x"))
    "duplicate capture group name 'x' found for pattern 0"
  -- Pattern 3 of the example: group 0 at slots 6..7, groups 1 and 2 at 18..21.
  let info ← exampleInfo n
  let slots := (Array.replicate 22 none).set! 6 (some 1) |>.set! 7 (some 9)
    |>.set! 18 (some 2) |>.set! 19 (some 3) |>.set! 20 (some 4) |>.set! 21 (some 8)
  let caps ← found n (Captures.all info) 3 slots
  checkEq s!"{n}: multi-pattern iter" caps.iter #[sp 1 9, sp 2 3, sp 4 8]
  checkEq s!"{n}: multi-pattern by name" (caps.getGroupByName "foo") (sp 4 8)
  checkEq s!"{n}: multi-pattern beyond group_len" (caps.getGroup 3) none
  checkEq s!"{n}: explicit_slot_len" info.explicitSlotLen 14
  checkEq s!"{n}: empty explicit_slot_len" GroupInfo.empty.explicitSlotLen 0

def run : TestM Unit := do
  capturesDate
  capturesDateNamed
  capturesAll
  capturesMatches
  capturesEmpty
  capturesIsMatch
  capturesPattern
  capturesGetMatch
  capturesGetGroup
  capturesGetGroupByName
  capturesIter
  capturesGroupLen
  capturesGroupInfo
  capturesClear
  capturesSetPattern
  capturesSlots
  groupInfoType
  groupInfoSlots
  groupInfoNew
  groupInfoEmpty
  groupInfoToIndex
  groupInfoToName
  groupInfoPatternNames
  groupInfoAllNames
  groupInfoSlot
  groupInfoPatternLen
  groupInfoGroupLen
  groupInfoAllGroupLen
  groupInfoSlotLen
  groupInfoImplicitExplicit
  extra

end Tests.AutomataCaptures
