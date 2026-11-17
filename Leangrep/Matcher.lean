/-!
Port of `ripgrep/crates/matcher/src/lib.rs` (grep-matcher). So far (P1.5) the types, the
`Captures` class and the `Matcher` class with its required and overridable methods; the
provided methods built on them (`find`, `find_iter_at`, `captures_iter_at`, `replace`,
`is_match`, ...) and `Captures::interpolate` come with task P4.1.

Names (DECISIONS.md D-021): the class is `Leangrep.Matcher`; the crate's other types live in
its namespace (`Matcher.Match`, `Matcher.LineTerminator`, `Matcher.Captures`, ...).

Deliberate differences from Rust:
- Haystacks are `ByteArray`s and play the role of Rust's `&[u8]`: a caller that searches a
  sub-slice passes a copy (`extract`), because the slice's ends are the haystack's ends for
  anchors and word boundaries. See the performance note in PROGRESS.md.
- `Matcher`'s associated types are the class's `outParam`s `Caps` and `Err`. Its fields are
  the required methods (`findAt`, `newCaptures`) and the methods ripgrep's matchers override,
  with Rust's defaults. `try_find_iter`, overridden by `RegexMatcher` but called only by the
  matcher's own tests, is left to P4.1.
- `captures_at` fills `caps` in place in Rust; here it returns the captures with the Rust
  result (`(caps, matched)`).
- `ByteSet` operations return the new set instead of mutating.
- `NoError` has no values, so a matcher using it cannot fail.
-/
namespace Leangrep

/-- A match: a possibly empty byte range with `start ≤ end`. -/
structure Matcher.Match where
  start : Nat
  «end» : Nat
  deriving BEq, Hashable, Repr, Inhabited

namespace Matcher.Match

def new (start «end» : Nat) : Match :=
  if start ≤ «end» then { start, «end» }
  else panic! s!"invalid match {start}..{«end»}" -- unreachable: callers pass start ≤ end, as Rust asserts

/-- An empty match at `offset`. -/
def zero (offset : Nat) : Match := { start := offset, «end» := offset }

def withStart (self : Match) (start : Nat) : Match :=
  if start ≤ self.end then { self with start }
  else panic! s!"{start} is not <= {self.end}" -- unreachable: callers keep start ≤ end, as Rust asserts

def withEnd (self : Match) («end» : Nat) : Match :=
  if self.start ≤ «end» then { self with «end» }
  else panic! s!"{self.start} is not <= {«end»}" -- unreachable: callers keep start ≤ end, as Rust asserts

/-- Shift the match right by `amount`. -/
def offset (self : Match) (amount : Nat) : Match :=
  { start := self.start + amount, «end» := self.end + amount }

def len (self : Match) : Nat := self.end - self.start
def isEmpty (self : Match) : Bool := self.len == 0

end Matcher.Match

/-- A line terminator: any single byte, or `\r\n`. -/
inductive Matcher.LineTerminator where
  | byte (b : UInt8)
  /-- `\r\n`; consumers may also treat a lone `\n` as a terminator. -/
  | crlf
  deriving BEq, Hashable, Repr

/-- Rust's `Default`: `\n`. -/
instance : Inhabited Matcher.LineTerminator := ⟨.byte '\n'.toUInt8⟩

namespace Matcher.LineTerminator

def isCrlf : LineTerminator → Bool
  | .crlf => true
  | .byte _ => false

/-- The terminator as one byte; `\n` for CRLF. -/
def asByte : LineTerminator → UInt8
  | .byte b => b
  | .crlf => '\n'.toUInt8

/-- The terminator's bytes: one byte, or `\r\n`. -/
def asBytes : LineTerminator → ByteArray
  | .byte b => ByteArray.empty.push b
  | .crlf => "\r\n".toUTF8

/-- Does `slice` end with this terminator? For CRLF, only the final `\n` is checked. -/
def isSuffix (self : LineTerminator) (slice : ByteArray) : Bool :=
  slice.size > 0 && slice[slice.size - 1]! == self.asByte

end Matcher.LineTerminator

/-- A set of bytes, as four 64-bit words. -/
structure Matcher.ByteSet where
  bits : Array UInt64
  deriving BEq, Repr

namespace Matcher.ByteSet

def empty : ByteSet := ⟨#[0, 0, 0, 0]⟩
def full : ByteSet := ⟨#[0xFFFF_FFFF_FFFF_FFFF, 0xFFFF_FFFF_FFFF_FFFF, 0xFFFF_FFFF_FFFF_FFFF,
  0xFFFF_FFFF_FFFF_FFFF]⟩

def add (self : ByteSet) (byte : UInt8) : ByteSet :=
  ⟨self.bits.modify (byte / 64).toNat (· ||| ((1 : UInt64) <<< (byte % 64).toUInt64))⟩

def remove (self : ByteSet) (byte : UInt8) : ByteSet :=
  ⟨self.bits.modify (byte / 64).toNat (· &&& ~~~((1 : UInt64) <<< (byte % 64).toUInt64))⟩

def contains (self : ByteSet) (byte : UInt8) : Bool :=
  self.bits[(byte / 64).toNat]! &&& ((1 : UInt64) <<< (byte % 64).toUInt64) != 0

/-- The bytes `start ..= end`, empty when `start > end`. -/
private def range (start «end» : UInt8) : List UInt8 :=
  (List.range' start.toNat («end».toNat + 1 - start.toNat)).map (·.toUInt8)

/-- Add the inclusive range `start ..= end`. -/
def addAll (self : ByteSet) (start «end» : UInt8) : ByteSet := (range start «end»).foldl add self

/-- Remove the inclusive range `start ..= end`. -/
def removeAll (self : ByteSet) (start «end» : UInt8) : ByteSet :=
  (range start «end»).foldl remove self

end Matcher.ByteSet

instance : Inhabited Matcher.ByteSet := ⟨.empty⟩

/-- The capture groups of a match. Group 0, when present, is the overall match. -/
class Matcher.Captures (C : Type) where
  /-- The number of groups, matched or not. -/
  len : C → Nat
  /-- Group `i`, if it matched. -/
  get : C → Nat → Option Match

namespace Matcher.Captures

/-- Group 0. Only for captures of a successful match. -/
def asMatch [Captures C] (caps : C) : Match :=
  match get caps 0 with
  | some m => m
  | none => panic! "no overall match in captures" -- unreachable: called only after a match

def isEmpty [Captures C] (caps : C) : Bool := len caps == 0

end Matcher.Captures

/-- Captures for matchers without capture groups: always empty. -/
structure Matcher.NoCaptures where
  deriving Repr, Inhabited

def Matcher.NoCaptures.new : NoCaptures := {}

instance : Matcher.Captures Matcher.NoCaptures := ⟨fun _ => 0, fun _ _ => none⟩

/-- The error type of matchers that cannot fail. It has no values. -/
inductive Matcher.NoError : Type

instance : ToString Matcher.NoError := ⟨fun e => nomatch e⟩
instance : Repr Matcher.NoError := ⟨fun e _ => nomatch e⟩

/-- The result of `findCandidateLine`: a position inside a line. -/
inductive Matcher.LineMatchKind where
  /-- The line is known to contain a match. -/
  | confirmed (pos : Nat)
  /-- The line may contain a match and must be searched to confirm. -/
  | candidate (pos : Nat)
  deriving BEq, Repr, Inhabited

open Matcher in
/-- A regex implementation that the searcher and printer are written against. `Caps` and
`Err` are Rust's associated types `Captures` and `Error`. Offsets are always relative to the
start of the haystack. `pos` (Rust's `at`, a Lean keyword) is where the search starts;
look-around still sees the bytes before it. -/
class Matcher (M : Type) (Caps : outParam Type) (Err : outParam Type) where
  /-- The first match starting at or after `pos`. -/
  findAt : M → ByteArray → Nat → Except Err (Option Match)
  /-- Empty captures for the capturing methods (`NoCaptures` if unsupported). -/
  newCaptures : M → Except Err Caps
  /-- The number of capture groups, 0 if unsupported, else at least 1. -/
  captureCount : M → Nat := fun _ => 0
  /-- The index of the named group. -/
  captureIndex : M → String → Option Nat := fun _ _ => none
  /-- Fill `caps` with the first match at or after `pos`; the `Bool` says whether there was
  one. By default captures are unsupported and nothing matches. -/
  capturesAt : M → ByteArray → Nat → Caps → Except Err (Caps × Bool) :=
    fun _ _ _ caps => .ok (caps, false)
  /-- An end offset of the first match at or after `pos`; it may be smaller than `findAt`'s. -/
  shortestMatchAt : M → ByteArray → Nat → Except Err (Option Nat) :=
    fun m haystack pos => (findAt m haystack pos).map (·.map (·.end))
  /-- Bytes that never occur in a match, if known. -/
  nonMatchingBytes : M → Option ByteSet := fun _ => none
  /-- The line terminator, if this is a line matcher whose matches never contain it. -/
  lineTerminator : M → Option LineTerminator := fun _ => none
  /-- A confirmed or candidate matching line, or none (never a false negative). -/
  findCandidateLine : M → ByteArray → Except Err (Option LineMatchKind) :=
    fun m haystack => (shortestMatchAt m haystack 0).map (·.map .confirmed)

end Leangrep
