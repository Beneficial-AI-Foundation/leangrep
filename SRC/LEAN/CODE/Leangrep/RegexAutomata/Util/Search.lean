import CODE.Leangrep.RegexAutomata.Util.Primitives
import CODE.Leangrep.RegexAutomata.Util.Utf8

/-!
Port of `regex-automata-0.4.15/src/util/search.rs`: the search parameters (`Input`), spans,
matches, half matches, pattern sets, the anchored modes, match kinds and match errors.

Names: Rust re-exports these at the crate root (`regex_automata::Input`), so they live in the
namespace `Leangrep.RegexAutomata`, as do the primitives.

Deliberate differences from Rust:
- `Input` holds the haystack as a `ByteArray`. Rust's by-value builders (`span`, `range`,
  `anchored`, `earliest`) and in-place setters (`set_span`, ...) are the same thing for an
  immutable value; both port to the `set*` functions, which return the new `Input`.
  Updating fields directly (`{ input with span := s }`) skips the bounds check.
- Ranges are given as two offsets, end exclusive: Rust's `range(2..=4)` is `setRange 2 5`, and
  `range(6..)` is `setRange 6`.
- Methods that mutate a `PatternSet` return the new set first, then the Rust result.
- `Anchored::pattern()` is `Anchored.pattern?`: the name `Anchored.pattern` is the constructor.
- `MatchError` holds its kind directly; Rust boxes it.
- `Input.haystackStart` (P12.8b, PR-8) makes `haystack[haystackStart..]` the haystack for
  look-around, with offsets still those of `haystack`: Rust's search of the sub-slice
  `&haystack[start..]` without copying it. `meta`'s path (the PikeVM, `Start.config`,
  `RegexInfo.isImpossible`) reads it, and so do the DFA searches that take a logical start: the
  forward start state (`Start.Config.fromInputForward`) and the reverse search's end-of-input
  step (`Dfa.Search.eoiRev`, which also keeps the reverse accelerator at or above
  `input.start`, P12R.3). The overlapping searches and the lazy DFA are not ported.
- `Input.haystackEnd` (PLAN.md P21.19, A-73, A-80), the twin of `haystackStart`: the logical
  haystack is `haystack[..haystackEnd]` (`Input.logical`), so that a search can end at a line's end
  without a copy of the buffer up to it. By default the haystack's size, which changes nothing. Not
  Rust's. Every search entry of `meta`, the PikeVM and the lazy DFA honours it by searching
  `Input.toEnd` (the copy cut at the end when the end is below the size, `Input.cut`), and
  `RegexInfo.isImpossible` reads it; the dense DFA (`Dfa.Search`, bstr's grapheme machines) and the
  overlapping searches do not.
-/
namespace Leangrep.RegexAutomata

/-- A half-open byte range `[start, end)`. -/
structure Span where
  start : Nat
  «end» : Nat
  deriving BEq, Hashable, Inhabited

/-- Rust's `Debug` format, `start..end`. -/
instance : Repr Span := ⟨fun s _ => s!"{s.start}..{s.end}"⟩

namespace Span

/-- The span as a `(start, end)` pair (Rust `Range<usize>`). -/
def range (self : Span) : Nat × Nat := (self.start, self.end)

/-- Is `start ≥ end`? -/
def isEmpty (self : Span) : Bool := self.start ≥ self.end

/-- `end - start`, or 0 when empty. -/
def len (self : Span) : Nat := self.end - self.start

/-- As in Rust: false for an empty span, else `start ≤ offset ≤ end` (the end included). -/
def contains (self : Span) (offset : Nat) : Bool :=
  !self.isEmpty && self.start ≤ offset && offset ≤ self.end

/-- Shift both ends right by `offset`. -/
def offset (self : Span) (offset : Nat) : Span := ⟨self.start + offset, self.end + offset⟩

end Span

/-- The kind of anchored search to run. -/
inductive Anchored where
  /-- A match may start anywhere at or after the start of the search. -/
  | no
  /-- A match must start at the start of the search. -/
  | yes
  /-- Like `yes`, and only for this pattern. -/
  | pattern (pid : PatternID)
  deriving BEq, Repr, Inhabited

namespace Anchored

def isAnchored : Anchored → Bool
  | .no => false
  | .yes | .pattern _ => true

def pattern? : Anchored → Option PatternID
  | .pattern pid => some pid
  | _ => none

end Anchored

/-- The parameters of a search: the haystack, the span to search, the anchored mode, and
whether to stop at the earliest match. -/
structure Input where
  haystack : ByteArray
  span : Span
  anchored : Anchored
  earliest : Bool
  /-- The logical haystack's start: look-around treats it as the start of the haystack and
  never looks before it (not Rust's; see the module header). -/
  haystackStart : Nat := 0
  /-- The logical haystack's end: a search reads no byte at or after it, and its end of input is
  there (not Rust's; see the module header). By default the haystack's size. -/
  haystackEnd : Nat := haystack.size
  deriving Inhabited

namespace Input

/-- Search the whole haystack, unanchored, not earliest. -/
def new (haystack : ByteArray) : Input :=
  { haystack, span := ⟨0, haystack.size⟩, anchored := .no, earliest := false }

/-- Set the span. Valid spans end within the haystack and start at most one past their end
(a start one past the end means the search is done). -/
def setSpan (self : Input) (span : Span) : Input :=
  if span.end ≤ self.haystack.size && span.start ≤ span.end + 1 then { self with span }
  else panic! s!"invalid span {repr span} for haystack of length {self.haystack.size}" -- unreachable: callers pass bounds valid for the haystack, as Rust asserts

/-- Set the span from `start` to `end` (exclusive), by default to the end of the haystack. -/
def setRange (self : Input) (start : Nat) («end» : Nat := self.haystack.size) : Input :=
  self.setSpan ⟨start, «end»⟩

def setStart (self : Input) (start : Nat) : Input := self.setSpan { self.span with start }
def setEnd (self : Input) («end» : Nat) : Input := self.setSpan { self.span with «end» }
def setAnchored (self : Input) (mode : Anchored) : Input := { self with anchored := mode }
def setEarliest (self : Input) (yes : Bool) : Input := { self with earliest := yes }

@[inline]
def getSpan (self : Input) : Span := self.span
def getRange (self : Input) : Nat × Nat := self.span.range
@[inline]
def getAnchored (self : Input) : Anchored := self.anchored
@[inline]
def getEarliest (self : Input) : Bool := self.earliest
@[inline]
def start (self : Input) : Nat := self.span.start
@[inline]
def «end» (self : Input) : Nat := self.span.end

/-- Can this search report no further matches (start past end)? -/
@[inline]
def isDone (self : Input) : Bool := self.span.start > self.span.end

/-- Does `offset` fall on a UTF-8 boundary of the haystack? Unspecified for invalid UTF-8. -/
def isCharBoundary (self : Input) (offset : Nat) : Bool :=
  Util.Utf8.isBoundary self.haystack offset

/-- The bytes a search of `self` reads: its haystack up to its end (A-80). -/
def logical (self : Input) : ByteArray := self.haystack.extract 0 self.haystackEnd

/-- The same search on the copy of the haystack cut at its end. -/
def cut (self : Input) : Input := { self with haystack := self.logical, haystackEnd := self.logical.size }

/-- The input a search entry runs on: the cut when the end is below the haystack's size (a copy),
`self` otherwise. Nothing sets an end below the size yet (PLAN.md P21.19), so the copy is never made. The lazy DFA
takes it only where its search would read past the end (`Hybrid.DFA.endInput`, P21.20). -/
@[inline] def toEnd (self : Input) : Input :=
  if self.haystackEnd < self.haystack.size then self.cut else self

-- ponytail: every search entry but the lazy DFA's runs on `toEnd`, a copy whenever an end is below the size; the
-- PikeVM reading the end itself (PLAN.md step 5) would take the copy away.

end Input

/-- The end (forward search) or start (reverse search) of a match, with its pattern. -/
structure HalfMatch where
  pattern : PatternID
  offset : Nat
  deriving BEq, Hashable, Repr, Inhabited

namespace HalfMatch
@[inline]
def new (pattern : PatternID) (offset : Nat) : HalfMatch := { pattern, offset }
def must (pattern : Nat) (offset : Nat) : HalfMatch := new (PatternID.must pattern) offset
end HalfMatch

/-- A match: the pattern and the span, with `start ≤ end`. -/
structure Match where
  pattern : PatternID
  span : Span
  deriving BEq, Hashable, Repr, Inhabited

namespace Match

def new (pattern : PatternID) (span : Span) : Match :=
  if span.start ≤ span.end then { pattern, span }
  else panic! "invalid match span" -- unreachable: engines only report spans with start ≤ end

def must (pattern : Nat) (span : Span) : Match := new (PatternID.must pattern) span

def start (self : Match) : Nat := self.span.start
def «end» (self : Match) : Nat := self.span.end
def range (self : Match) : Nat × Nat := self.span.range
def isEmpty (self : Match) : Bool := self.span.isEmpty
def len (self : Match) : Nat := self.span.len

end Match

/-- An attempt to insert a pattern ID beyond a `PatternSet`'s capacity. -/
structure PatternSetInsertError where
  attempted : PatternID
  capacity : Nat
  deriving BEq, Repr, Inhabited

def PatternSetInsertError.toString (e : PatternSetInsertError) : String :=
  s!"failed to insert pattern ID {e.attempted.asUsize} into pattern set \
    with insufficient capacity of {e.capacity}"

/-- A set of pattern IDs below a fixed capacity. -/
structure PatternSet where
  /-- The number of members. -/
  len : Nat
  /-- `which[i]` is whether pattern `i` is a member. -/
  which : Array Bool
  deriving BEq, Repr, Inhabited

namespace PatternSet

def new (capacity : Nat) : PatternSet :=
  if capacity ≤ PatternID.LIMIT then { len := 0, which := Array.replicate capacity false }
  else panic! s!"pattern set capacity exceeds limit of {PatternID.LIMIT}" -- unreachable: capacities come from a built regex's pattern count

def capacity (self : PatternSet) : Nat := self.which.size

def clear (self : PatternSet) : PatternSet := new self.capacity

def contains (self : PatternSet) (pid : PatternID) : Bool :=
  pid.asUsize < self.capacity && self.which[pid.asUsize]!

/-- Insert `pid`; the `Bool` says whether it was new. An error if `pid` is beyond capacity. -/
def tryInsert (self : PatternSet) (pid : PatternID) :
    Except PatternSetInsertError (PatternSet × Bool) :=
  if pid.asUsize ≥ self.capacity then .error { attempted := pid, capacity := self.capacity }
  else if self.which[pid.asUsize]! then .ok (self, false)
  else .ok ({ len := self.len + 1, which := self.which.set! pid.asUsize true }, true)

/-- `tryInsert` for a `pid` known to be within capacity. -/
def insert (self : PatternSet) (pid : PatternID) : PatternSet × Bool :=
  match self.tryInsert pid with
  | .ok r => r
  | .error _ => panic! "PatternSet should have sufficient capacity" -- unreachable: callers size the set from the regex's pattern count

def isEmpty (self : PatternSet) : Bool := self.len == 0
def isFull (self : PatternSet) : Bool := self.len == self.capacity

/-- The members in ascending order. -/
def iter (self : PatternSet) : List PatternID :=
  (List.range self.capacity).filterMap fun i =>
    if self.which[i]! then some (PatternID.newUnchecked i) else none

end PatternSet

/-- Which matches to report when several start at the same place. -/
inductive MatchKind where
  /-- Report all possible matches. -/
  | all
  /-- Report the leftmost match; among those, the one that comes first in the pattern. -/
  | leftmostFirst
  deriving BEq, Repr

/-- Rust's `Default`: `LeftmostFirst`. -/
instance : Inhabited MatchKind := ⟨.leftmostFirst⟩

def MatchKind.continuePastFirstMatch (self : MatchKind) : Bool := self == .all

/-- Why a search stopped before deciding whether there is a match. -/
inductive MatchErrorKind where
  /-- A quit byte was seen at `offset`. -/
  | quit (byte : UInt8) (offset : Nat)
  /-- The engine gave up at `offset` (lazy DFA heuristics). -/
  | gaveUp (offset : Nat)
  /-- The haystack is too long for the engine (bounded backtracker). -/
  | haystackTooLong (len : Nat)
  /-- The engine does not support this anchored mode. -/
  | unsupportedAnchored (mode : Anchored)
  deriving BEq, Repr, Inhabited

/-- An error from a search that stopped early. -/
structure MatchError where
  kind : MatchErrorKind
  deriving BEq, Repr, Inhabited

/-- A byte as Rust's `DebugByte` shows it: `' '`, an `escape_default` escape with uppercase
hex digits, or the ASCII character.
(`util/escape.rs`, which is otherwise not ported.) -/
def debugByte (b : UInt8) : String :=
  if b == 0x20 then "' '"
  else if b == 0x09 then "\\t" else if b == 0x0D then "\\r" else if b == 0x0A then "\\n"
  else if b == 0x27 then "\\'" else if b == 0x22 then "\\\"" else if b == 0x5C then "\\\\"
  else if 0x20 ≤ b && b < 0x7F then (Char.ofUInt8 b).toString
  else
    let hex (d : UInt8) : Char := "0123456789ABCDEF".toList[d.toNat]!
    s!"\\x{hex (b >>> 4)}{hex (b &&& 0xF)}"

namespace MatchError

def new (kind : MatchErrorKind) : MatchError := { kind }
def quit (byte : UInt8) (offset : Nat) : MatchError := new (.quit byte offset)
def gaveUp (offset : Nat) : MatchError := new (.gaveUp offset)
def haystackTooLong (len : Nat) : MatchError := new (.haystackTooLong len)
def unsupportedAnchored (mode : Anchored) : MatchError := new (.unsupportedAnchored mode)

/-- Rust's `Display for MatchError`. -/
def toString (self : MatchError) : String :=
  match self.kind with
  | .quit byte offset => s!"quit search after observing byte {debugByte byte} at offset {offset}"
  | .gaveUp offset => s!"gave up searching at offset {offset}"
  | .haystackTooLong len => s!"haystack of length {len} is too long"
  | .unsupportedAnchored .yes => "anchored searches are not supported or enabled"
  | .unsupportedAnchored .no => "unanchored searches are not supported or enabled"
  | .unsupportedAnchored (.pattern pid) =>
    s!"anchored searches for a specific pattern ({pid.asUsize}) are not supported or enabled"

instance : ToString MatchError := ⟨toString⟩

end MatchError

end Leangrep.RegexAutomata
