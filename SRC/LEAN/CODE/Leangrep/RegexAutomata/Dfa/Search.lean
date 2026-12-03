import CODE.Leangrep.RegexAutomata.Util.Empty
import CODE.Leangrep.RegexAutomata.Dfa.Automaton
import CODE.Leangrep.RegexAutomata.Dfa.Accel

/-!
Port of `regex-automata-0.4.15/src/dfa/search.rs` (`find_fwd`, `find_rev`, `init_fwd`,
`init_rev`, `eoi_fwd`, `eoi_rev`), and the two searches of the `Automaton` trait
(`dfa/automaton.rs`: `try_search_fwd` `:1297`, `try_search_rev` `:1486`), which live here, in
namespace `Automaton`, because they need `find_fwd` (see `Dfa/Automaton.lean`).

Deliberate differences from Rust:
- `find_fwd_imp` and `find_rev_imp` unroll their inner loop four times; here it is one step
  per iteration. The states visited and the result are the same: the unrolled loop only stops
  early on a special state, which the one-step loop handles at once.
- Reverse searches honour `Input.haystackStart` (P12R.3): `eoiRev` takes the end-of-input
  transition at it and reports it as the offset, and the reverse accelerator never looks below
  `input.start` (Rust's `find_rev` scans down to 0).
- No prefilter: the `pre` branches of `find_fwd`, and `prefilter_restart`, wait for Phase 12.
- `earliest` is a run-time argument (Rust passes a constant to get two copies of the loop).
- Not ported: the overlapping searches (see `Dfa/Automaton.lean`).
-/
namespace Leangrep.RegexAutomata.Dfa
open Automaton

namespace Search

/-- `init_fwd`. -/
def initFwd [Automaton A] (dfa : A) (input : Input) : Except MatchError StateID :=
  startStateForward dfa input

/-- `init_rev`. -/
def initRev [Automaton A] (dfa : A) (input : Input) : Except MatchError StateID :=
  startStateReverse dfa input

/-- `eoi_fwd`: one more transition, on the byte after the span or on end of input. -/
def eoiFwd [Automaton A] (dfa : A) (input : Input) (sid : StateID) (mat : Option HalfMatch) :
    Except MatchError (StateID × Option HalfMatch) := do
  let sp := input.getSpan
  if h : sp.end < input.haystack.size then
    let b := input.haystack[sp.end]
    let sid := nextState dfa sid b
    if isMatchState dfa sid then
      return (sid, some (HalfMatch.new (matchPattern dfa sid 0) sp.end))
    else if isQuitState dfa sid then
      throw (MatchError.quit b sp.end)
    return (sid, mat)
  else
    let sid := nextEoiState dfa sid
    if isMatchState dfa sid then
      return (sid, some (HalfMatch.new (matchPattern dfa sid 0) input.haystack.size))
    return (sid, mat)

/-- `eoi_rev`: one more transition, on the byte before the span or on end of input. The end
of input is the logical start of the haystack, `input.haystackStart` (P12R.3; 0 in Rust). -/
def eoiRev [Automaton A] (dfa : A) (input : Input) (sid : StateID) (mat : Option HalfMatch) :
    Except MatchError (StateID × Option HalfMatch) := do
  let sp := input.getSpan
  if sp.start > input.haystackStart then
    let byte := input.haystack[sp.start - 1]!
    let sid := nextState dfa sid byte
    if isMatchState dfa sid then
      return (sid, some (HalfMatch.new (matchPattern dfa sid 0) sp.start))
    else if isQuitState dfa sid then
      throw (MatchError.quit byte (sp.start - 1))
    return (sid, mat)
  else
    let sid := nextEoiState dfa sid
    if isMatchState dfa sid then
      return (sid, some (HalfMatch.new (matchPattern dfa sid 0) input.haystackStart))
    return (sid, mat)

/-- `find_fwd_imp` without a prefilter. -/
def findFwdImp [Automaton A] (dfa : A) (input : Input) (earliest : Bool) :
    Except MatchError (Option HalfMatch) := do
  let hay := input.haystack
  let mut mat : Option HalfMatch := none
  let mut sid ← initFwd dfa input
  let mut «at» := input.start
  while «at» < input.end do
    sid := nextStateUnchecked dfa sid hay[«at»]!
    if isSpecialState dfa sid then
      if isStartState dfa sid then
        if isAccelState dfa sid then
          «at» := (Accel.findFwd (accelerator dfa sid) hay («at» + 1)).getD input.end
          continue
      else if isMatchState dfa sid then
        mat := some (HalfMatch.new (matchPattern dfa sid 0) «at»)
        if earliest then return mat
        if isAccelState dfa sid then
          «at» := (Accel.findFwd (accelerator dfa sid) hay («at» + 1)).getD input.end
          continue
      else if isAccelState dfa sid then
        «at» := (Accel.findFwd (accelerator dfa sid) hay («at» + 1)).getD input.end
        continue
      else if isDeadState dfa sid then
        return mat
      else
        throw (MatchError.quit hay[«at»]! «at»)
    «at» := «at» + 1
  return (← eoiFwd dfa input sid mat).2

/-- `find_fwd`: the end of the leftmost match (or the earliest one seen), if any. -/
def findFwd [Automaton A] (dfa : A) (input : Input) : Except MatchError (Option HalfMatch) :=
  if input.isDone then .ok none else findFwdImp dfa input input.getEarliest

/-- `find_rev_imp`. -/
def findRevImp [Automaton A] (dfa : A) (input : Input) (earliest : Bool) :
    Except MatchError (Option HalfMatch) := do
  let hay := input.haystack
  let mut mat : Option HalfMatch := none
  let mut sid ← initRev dfa input
  if input.start == input.end then
    return (← eoiRev dfa input sid mat).2
  let mut «at» := input.end - 1
  repeat
    sid := nextStateUnchecked dfa sid hay[«at»]!
    if isSpecialState dfa sid then
      if isStartState dfa sid then
        if isAccelState dfa sid then
          «at» := ((Accel.findRev (accelerator dfa sid) hay «at» input.start).map (· + 1)).getD input.start
      else if isMatchState dfa sid then
        mat := some (HalfMatch.new (matchPattern dfa sid 0) («at» + 1))
        if earliest then return mat
        if isAccelState dfa sid then
          «at» := ((Accel.findRev (accelerator dfa sid) hay «at» input.start).map (· + 1)).getD input.start
      else if isAccelState dfa sid then
        «at» := ((Accel.findRev (accelerator dfa sid) hay «at» input.start).map (· + 1)).getD input.start
      else if isDeadState dfa sid then
        return mat
      else
        throw (MatchError.quit hay[«at»]! «at»)
    if «at» == input.start then break
    «at» := «at» - 1
  return (← eoiRev dfa input sid mat).2

/-- `find_rev`: the start of the leftmost match found going backwards, if any. -/
def findRev [Automaton A] (dfa : A) (input : Input) : Except MatchError (Option HalfMatch) :=
  if input.isDone then .ok none else findRevImp dfa input input.getEarliest

end Search

namespace Automaton

/-- `try_search_fwd`: the end of a match, skipping empty matches that split a code point
when the DFA is in UTF-8 mode and can match the empty string. -/
def trySearchFwd [Automaton A] (dfa : A) (input : Input) : Except MatchError (Option HalfMatch) := do
  let utf8empty := hasEmpty dfa && isUtf8 dfa
  let some hm ← Search.findFwd dfa input | return none
  if !utf8empty then return some hm
  (Util.Empty.skipSplitsFwd (m := Id) input hm hm.offset fun input =>
    ExceptT.mk (pure ((Search.findFwd dfa input).map (·.map fun hm => (hm, hm.offset))))).run

/-- `try_search_rev`: the start of a match, searching backwards from the end of the span. -/
def trySearchRev [Automaton A] (dfa : A) (input : Input) : Except MatchError (Option HalfMatch) := do
  let utf8empty := hasEmpty dfa && isUtf8 dfa
  let some hm ← Search.findRev dfa input | return none
  if !utf8empty then return some hm
  (Util.Empty.skipSplitsRev (m := Id) input hm hm.offset fun input =>
    ExceptT.mk (pure ((Search.findRev dfa input).map (·.map fun hm => (hm, hm.offset))))).run

end Automaton

end Leangrep.RegexAutomata.Dfa
