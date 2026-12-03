import CODE.Leangrep.RegexAutomata.Util.Search

/-!
Port of `regex-automata-0.4.15/src/util/empty.rs`: in UTF-8 mode, skip empty matches that
split a code point.

A regex that can match the empty string, searched in UTF-8 mode, must not report an empty
match inside the UTF-8 encoding of a code point. When the engine reports a match ending at
such an offset, `skipSplitsFwd` searches again from one byte further on, until a match ends
on a code point boundary or there is no match. (Only an empty match can end inside a code
point in UTF-8 mode, so moving the start forward by one byte cannot skip a real match.)

Deliberate differences from Rust:
- The search `find` runs in a monad `m` (Rust: an `FnMut` closure owning the engine's
  cache), with errors through `ExceptT`.
- `skip_splits_rev` came with P15.4, for the DFA's reverse search.
-/
namespace Leangrep.RegexAutomata.Util.Empty

/-- Rust's `skip_splits`: starting from `initValue`, a match whose offset is `matchOffset`,
search again with the start (forward) or end (reverse) moved by one byte while the offset of
the last match is not on a code point boundary. An anchored search cannot move, so a split
there means no match. -/
def skipSplits [Monad m] (forward : Bool) (input : Input) (initValue : T) (matchOffset : Nat)
    (find : Input → ExceptT MatchError m (Option (T × Nat))) :
    ExceptT MatchError m (Option T) := do
  if input.getAnchored.isAnchored then
    return if input.isCharBoundary matchOffset then some initValue else none
  let mut value := initValue
  let mut input := input
  let mut matchOffset := matchOffset
  while !input.isCharBoundary matchOffset do
    if forward then
      input := input.setStart (input.start + 1)
    else
      match input.end with
      | 0 => return none
      | e + 1 => input := input.setEnd e
    match ← find input with
    | none => return none
    | some (newValue, newMatchEnd) =>
      value := newValue
      matchOffset := newMatchEnd
  return some value

/-- `skipSplits` for a forward search, where `matchOffset` is the end of the match. -/
def skipSplitsFwd [Monad m] (input : Input) (initValue : T) (matchOffset : Nat)
    (find : Input → ExceptT MatchError m (Option (T × Nat))) :
    ExceptT MatchError m (Option T) :=
  skipSplits true input initValue matchOffset find

/-- `skipSplits` for a reverse search, where `matchOffset` is the start of the match. -/
def skipSplitsRev [Monad m] (input : Input) (initValue : T) (matchOffset : Nat)
    (find : Input → ExceptT MatchError m (Option (T × Nat))) :
    ExceptT MatchError m (Option T) :=
  skipSplits false input initValue matchOffset find

end Leangrep.RegexAutomata.Util.Empty
