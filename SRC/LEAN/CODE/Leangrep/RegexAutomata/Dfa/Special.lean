import CODE.Leangrep.RegexAutomata.Util.Wire

/-!
Port of `regex-automata-0.4.15/src/dfa/special.rs`: the ranges of state IDs a DFA reserves
for its dead, quit, match, accelerated and start states, so that one comparison
(`isSpecialState`) tells a search whether a state needs a closer look. Also `DEAD`, from
`dfa/mod.rs`.

Deliberate differences from Rust:
- `write_to` comes with P16.4.
- `fromBytes` takes a buffer and an offset (`Util/Wire.lean`).
- `StateID` is compared through `asUsize`.
-/
namespace Leangrep.RegexAutomata.Dfa
open Util.Wire

/-- `DEAD` (`dfa/mod.rs`): the dead state is always the first. -/
def DEAD : StateID := StateID.ZERO

/-- The special state IDs of a DFA. A range is empty when both its ends are `DEAD`. -/
structure Special where
  max : StateID
  quitId : StateID
  minMatch : StateID
  maxMatch : StateID
  minAccel : StateID
  maxAccel : StateID
  minStart : StateID
  maxStart : StateID
  deriving BEq, Repr, Inhabited

namespace Special

/-- `new`: every range holds only the dead state, which reads as empty. -/
def new : Special :=
  { max := DEAD, quitId := DEAD, minMatch := DEAD, maxMatch := DEAD, minAccel := DEAD,
    maxAccel := DEAD, minStart := DEAD, maxStart := DEAD }

/-- `remap`: every ID through `map`. -/
def remap (self : Special) (map : StateID → StateID) : Special :=
  { max := map self.max, quitId := map self.quitId, minMatch := map self.minMatch,
    maxMatch := map self.maxMatch, minAccel := map self.minAccel,
    maxAccel := map self.maxAccel, minStart := map self.minStart,
    maxStart := map self.maxStart }

private def maxId (a b : StateID) : StateID := if a.asUsize ≥ b.asUsize then a else b

/-- `set_max`: `max` is the largest special ID. -/
def setMax (self : Special) : Special :=
  { self with max := maxId self.quitId (maxId self.maxMatch (maxId self.maxAccel self.maxStart)) }

/-- `set_no_special_start_states`: start states are no longer special. -/
def setNoSpecialStartStates (self : Special) : Special :=
  { self with max := maxId self.quitId (maxId self.maxMatch self.maxAccel),
              minStart := DEAD, maxStart := DEAD }

def «matches» (self : Special) : Bool := self.minMatch != DEAD
def accels (self : Special) : Bool := self.minAccel != DEAD
def starts (self : Special) : Bool := self.minStart != DEAD

/-- `validate`: the ranges are ordered quit, match, accel, start, and all at most `max`. -/
def validate (self : Special) : Except DeserializeError PUnit := do
  let err (msg : String) : Except DeserializeError PUnit := throw (.generic msg)
  let n (s : StateID) := s.asUsize
  if self.minMatch == DEAD && self.maxMatch != DEAD then
    err "min_match is DEAD, but max_match is not"
  if self.minMatch != DEAD && self.maxMatch == DEAD then
    err "max_match is DEAD, but min_match is not"
  if self.minAccel == DEAD && self.maxAccel != DEAD then
    err "min_accel is DEAD, but max_accel is not"
  if self.minAccel != DEAD && self.maxAccel == DEAD then
    err "max_accel is DEAD, but min_accel is not"
  if self.minStart == DEAD && self.maxStart != DEAD then
    err "min_start is DEAD, but max_start is not"
  if self.minStart != DEAD && self.maxStart == DEAD then
    err "max_start is DEAD, but min_start is not"
  if n self.minMatch > n self.maxMatch then
    err "min_match should not be greater than max_match"
  if n self.minAccel > n self.maxAccel then
    err "min_accel should not be greater than max_accel"
  if n self.minStart > n self.maxStart then
    err "min_start should not be greater than max_start"
  if self.«matches» && n self.quitId ≥ n self.minMatch then
    err "quit_id should not be greater than min_match"
  if self.accels && n self.quitId ≥ n self.minAccel then
    err "quit_id should not be greater than min_accel"
  if self.starts && n self.quitId ≥ n self.minStart then
    err "quit_id should not be greater than min_start"
  if self.«matches» && self.accels && n self.minAccel < n self.minMatch then
    err "min_match should not be greater than min_accel"
  if self.«matches» && self.starts && n self.minStart < n self.minMatch then
    err "min_match should not be greater than min_start"
  if self.accels && self.starts && n self.minStart < n self.minAccel then
    err "min_accel should not be greater than min_start"
  if n self.max < n self.quitId then
    err "quit_id should not be greater than max"
  if n self.max < n self.maxMatch then
    err "max_match should not be greater than max"
  if n self.max < n self.maxAccel then
    err "max_accel should not be greater than max"
  if n self.max < n self.maxStart then
    err "max_start should not be greater than max"

/-- `write_to_len`: eight state IDs. -/
def writeToLen (_ : Special) : Nat := 8 * 4

/-- `write_to`: the eight state IDs. -/
def writeTo (self : Special) (dst : ByteArray) (off : Nat) :
    Except SerializeError (ByteArray × Nat) := Id.run do
  if dst.size - off < self.writeToLen then return .error (.bufferTooSmall "special state ids")
  let mut dst := dst
  let ids := #[self.max, self.quitId, self.minMatch, self.maxMatch, self.minAccel,
    self.maxAccel, self.minStart, self.maxStart]
  for i in [0:8] do
    dst := (writeStateId ids[i]! dst (off + 4 * i)).1
  return .ok (dst, self.writeToLen)

/-- `from_bytes`: eight state IDs at `off`, validated. -/
def fromBytes (slice : ByteArray) (off : Nat) : Except DeserializeError (Special × Nat) := do
  checkSliceLen slice off (8 * 4) "special states"
  let rd (i : Nat) (what : String) := return (← tryReadStateId slice (off + 4 * i) what).1
  let special : Special := {
    max := ← rd 0 "special max id"
    quitId := ← rd 1 "special quit id"
    minMatch := ← rd 2 "special min match id"
    maxMatch := ← rd 3 "special max match id"
    minAccel := ← rd 4 "special min accel id"
    maxAccel := ← rd 5 "special max accel id"
    minStart := ← rd 6 "special min start id"
    maxStart := ← rd 7 "special max start id" }
  special.validate
  return (special, special.writeToLen)

/-- `validate_state_len`: `max` names one of the `len` states of stride `2^stride2`. -/
def validateStateLen (self : Special) (len stride2 : Nat) : Except DeserializeError PUnit :=
  if self.max.asUsize >>> stride2 ≥ len then
    throw (.generic "max should not be greater than or equal to state length")
  else pure ⟨⟩

def isSpecialState (self : Special) (id : StateID) : Bool := id.asUsize ≤ self.max.asUsize
def isDeadState (_ : Special) (id : StateID) : Bool := id == DEAD
def isQuitState (self : Special) (id : StateID) : Bool :=
  !self.isDeadState id && self.quitId == id
def isMatchState (self : Special) (id : StateID) : Bool :=
  !self.isDeadState id && self.minMatch.asUsize ≤ id.asUsize && id.asUsize ≤ self.maxMatch.asUsize
def isAccelState (self : Special) (id : StateID) : Bool :=
  !self.isDeadState id && self.minAccel.asUsize ≤ id.asUsize && id.asUsize ≤ self.maxAccel.asUsize
def isStartState (self : Special) (id : StateID) : Bool :=
  !self.isDeadState id && self.minStart.asUsize ≤ id.asUsize && id.asUsize ≤ self.maxStart.asUsize

/-- `match_len`: the number of match states, for premultiplied IDs of stride `stride`. -/
def matchLen (self : Special) (stride : Nat) : Nat :=
  if self.«matches» then (self.maxMatch.asUsize - self.minMatch.asUsize + stride) / stride else 0

/-- `accel_len`: the number of accelerated states, for premultiplied IDs of stride `stride`. -/
def accelLen (self : Special) (stride : Nat) : Nat :=
  if self.accels then (self.maxAccel.asUsize - self.minAccel.asUsize + stride) / stride else 0

end Special

end Leangrep.RegexAutomata.Dfa
