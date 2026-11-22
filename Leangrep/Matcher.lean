import Leangrep.Matcher.Interpolate

/-!
Port of `ripgrep/crates/matcher/src/lib.rs` (grep-matcher). The types, the `Captures` class
with `interpolate`, the `Matcher` class with its required and overridable methods (P1.5), and
the provided methods built on them (P4.1).

Names (DECISIONS.md D-021): the class is `Leangrep.Matcher`; the crate's other types live in
its namespace (`Matcher.Match`, `Matcher.LineTerminator`, `Matcher.Captures`, ...).

Deliberate differences from Rust:
- Haystacks are `ByteArray`s and play the role of Rust's `&[u8]`: a caller that searches a
  sub-slice passes a copy (`extract`), because the slice's ends are the haystack's ends for
  anchors and word boundaries. See the performance note in PROGRESS.md.
- Two methods Rust does not have, `findWindow` and `findCandidateLineWindow` (P12.8b, PR-8),
  search the suffix `haystack[start..]` as the whole haystack without copying it, for the
  searcher's two calls on `&buf[pos..]` (the multi-line `find` and the candidate-line path,
  once per match: copying there was quadratic). Their defaults copy, so a matcher that does
  not override them answers as before; `RegexMatcher` overrides both with a window of its
  regex's `Input`. Only the start moves: both calls search to the end of the buffer.
- `Matcher`'s associated types are the class's `outParam`s `Caps` and `Err`. Its fields are
  the required methods (`findAt`, `newCaptures`) and the methods ripgrep's matchers override,
  with Rust's defaults. The other provided methods are functions after the class, so no
  matcher can override them. `RegexMatcher` overrides `try_find_iter` in Rust, only for speed
  (same matches), so here it uses the default.
- Rust's `FnMut` callbacks run in any monad `m` the caller picks (a state monad where Rust
  mutates captured variables). A callback that returns `Bool` says whether to go on. The
  infallible variants are the `try_` ones with the error type `Empty` (Rust: `()` and
  `unwrap`). The capturing iterations thread `caps` through the search and do not return it.
- `replace` and `replace_with_captures` take `dst` and return it (Rust's `&mut Vec<u8>`).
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

/-- Append `replacement` to `dst`, each capture reference replaced by the bytes of
`haystack` its group matched (nothing if it did not match). `haystack` must be the haystack
these captures came from. -/
def interpolate [Captures C] (caps : C) (nameToIndex : String → Option Nat)
    (haystack replacement dst : ByteArray) : ByteArray :=
  Interpolate.interpolate replacement
    (fun i dst => match get caps i with
      | some m => dst ++ haystack.extract m.start m.end
      | none => dst)
    nameToIndex dst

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
  /-- `find` on the haystack `haystack[start..]`, the bytes before `start` unseen (Rust's
  `find(&haystack[start..])`), with offsets in `haystack`. By default it searches a copy. -/
  findWindow : M → ByteArray → Nat → Except Err (Option Match) :=
    fun m haystack start =>
      (findAt m (haystack.extract start haystack.size) 0).map (·.map (·.offset start))
  /-- `findCandidateLine` on `haystack[start..]` (Rust's `find_candidate_line(&buf[start..])`),
  with positions in `haystack`. By default it searches a copy. -/
  findCandidateLineWindow : M → ByteArray → Nat → Except Err (Option LineMatchKind) :=
    fun m haystack start =>
      (findCandidateLine m (haystack.extract start haystack.size)).map (·.map fun
        | .confirmed i => .confirmed (i + start)
        | .candidate i => .candidate (i + start))

namespace Matcher

variable {M Caps Err : Type} [Matcher M Caps Err] {m : Type → Type} [Monad m] {E : Type}

def find (self : M) (haystack : ByteArray) : Except Err (Option Match) := findAt self haystack 0

/-- Call `matched` on each successive non-overlapping match at or after `pos`, until it says
stop or fails. An empty match right after the previous match is skipped. -/
def tryFindIterAt (self : M) (haystack : ByteArray) (pos : Nat)
    (matched : Match → m (Except E Bool)) : m (Except Err (Except E Unit)) := do
  let mut lastEnd := pos
  let mut lastMatch : Option Nat := none
  -- Each round moves `lastEnd` forward, and the loop ends once it passes the haystack's end,
  -- so `size + 2` rounds are enough (Rust's `loop`).
  for _ in [0:haystack.size + 2] do
    if lastEnd > haystack.size then return .ok (.ok ())
    let m ← match findAt self haystack lastEnd with
      | .error e => return .error e
      | .ok none => return .ok (.ok ())
      | .ok (some m) => pure m
    if m.start == m.end then
      -- Empty: the next match starts at least one byte later. Skip an empty match right
      -- after a match.
      lastEnd := m.end + 1
      if lastMatch == some m.end then continue
    else
      lastEnd := m.end
    lastMatch := some m.end
    match ← matched m with
    | .ok true => continue
    | .ok false => return .ok (.ok ())
    | .error err => return .ok (.error err)
  return .ok (.ok ())

def tryFindIter (self : M) (haystack : ByteArray) (matched : Match → m (Except E Bool)) :
    m (Except Err (Except E Unit)) :=
  tryFindIterAt self haystack 0 matched

/-- `tryFindIterAt` with a callback that cannot fail. -/
def findIterAt (self : M) (haystack : ByteArray) (pos : Nat) (matched : Match → m Bool) :
    m (Except Err Unit) := do
  let r ← tryFindIterAt (E := Empty) self haystack pos fun mat => Except.ok <$> matched mat
  return r.map fun | .ok () => () | .error e => nomatch e

def findIter (self : M) (haystack : ByteArray) (matched : Match → m Bool) :
    m (Except Err Unit) :=
  findIterAt self haystack 0 matched

def captures (self : M) (haystack : ByteArray) (caps : Caps) : Except Err (Caps × Bool) :=
  capturesAt self haystack 0 caps

/-- `tryFindIterAt` over captures: `matched` sees the captures of each match. Without capture
support (`capturesAt`'s default) it is never called. -/
def tryCapturesIterAt [Captures Caps] (self : M) (haystack : ByteArray) (pos : Nat)
    (caps : Caps) (matched : Caps → m (Except E Bool)) : m (Except Err (Except E Unit)) := do
  let mut lastEnd := pos
  let mut lastMatch : Option Nat := none
  let mut caps := caps
  for _ in [0:haystack.size + 2] do
    if lastEnd > haystack.size then return .ok (.ok ())
    match capturesAt self haystack lastEnd caps with
    | .error e => return .error e
    | .ok (_, false) => return .ok (.ok ())
    | .ok (c, true) => caps := c
    let m := Captures.asMatch caps
    if m.start == m.end then
      lastEnd := m.end + 1
      if lastMatch == some m.end then continue
    else
      lastEnd := m.end
    lastMatch := some m.end
    match ← matched caps with
    | .ok true => continue
    | .ok false => return .ok (.ok ())
    | .error err => return .ok (.error err)
  return .ok (.ok ())

def tryCapturesIter [Captures Caps] (self : M) (haystack : ByteArray) (caps : Caps)
    (matched : Caps → m (Except E Bool)) : m (Except Err (Except E Unit)) :=
  tryCapturesIterAt self haystack 0 caps matched

def capturesIterAt [Captures Caps] (self : M) (haystack : ByteArray) (pos : Nat) (caps : Caps)
    (matched : Caps → m Bool) : m (Except Err Unit) := do
  let r ← tryCapturesIterAt (E := Empty) self haystack pos caps fun c => Except.ok <$> matched c
  return r.map fun | .ok () => () | .error e => nomatch e

def capturesIter [Captures Caps] (self : M) (haystack : ByteArray) (caps : Caps)
    (matched : Caps → m Bool) : m (Except Err Unit) :=
  capturesIterAt self haystack 0 caps matched

/-- Append `haystack` to `dst` with each match replaced by what `append` writes; once
`append` says stop, the rest is copied unchanged. -/
def replace (self : M) (haystack dst : ByteArray)
    (append : Match → ByteArray → m (Bool × ByteArray)) : m (Except Err ByteArray) := do
  let step (mat : Match) : StateT (Nat × ByteArray) m Bool := do
    let (lastMatch, dst) ← get
    let (goOn, dst) ← append mat (dst ++ haystack.extract lastMatch mat.start)
    set (mat.end, dst)
    return goOn
  let (r, lastMatch, dst) ← (findIter self haystack step).run (0, dst)
  return r.map fun () => dst ++ haystack.extract lastMatch haystack.size

def replaceWithCapturesAt [Captures Caps] (self : M) (haystack : ByteArray) (pos : Nat)
    (caps : Caps) (dst : ByteArray) (append : Caps → ByteArray → m (Bool × ByteArray)) :
    m (Except Err ByteArray) := do
  let step (c : Caps) : StateT (Nat × ByteArray) m Bool := do
    let mat := Captures.asMatch c
    let (lastMatch, dst) ← get
    let (goOn, dst) ← append c (dst ++ haystack.extract lastMatch mat.start)
    set (mat.end, dst)
    return goOn
  let (r, lastMatch, dst) ← (capturesIterAt self haystack pos caps step).run (pos, dst)
  return r.map fun () => dst ++ haystack.extract lastMatch haystack.size

def replaceWithCaptures [Captures Caps] (self : M) (haystack : ByteArray) (caps : Caps)
    (dst : ByteArray) (append : Caps → ByteArray → m (Bool × ByteArray)) :
    m (Except Err ByteArray) :=
  replaceWithCapturesAt self haystack 0 caps dst append

def isMatchAt (self : M) (haystack : ByteArray) (pos : Nat) : Except Err Bool :=
  (shortestMatchAt self haystack pos).map Option.isSome

def isMatch (self : M) (haystack : ByteArray) : Except Err Bool := isMatchAt self haystack 0

def shortestMatch (self : M) (haystack : ByteArray) : Except Err (Option Nat) :=
  shortestMatchAt self haystack 0

end Matcher

end Leangrep
