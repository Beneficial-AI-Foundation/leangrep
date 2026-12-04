import CODE.Leangrep.RegexAutomata.Util.Captures

/-!
Port of `regex-automata-0.4.15/src/util/iter.rs`: iterating over successive non-overlapping
matches, with the rule for empty matches.

An empty match that ends where the previous match ended is discarded, and the search runs
again one byte further on. That both guarantees progress and keeps an empty match from
abutting the previous match (`a*` on `aab` gives `0..2` and `3..3`, not `2..2`). The new start
may be inside a code point; engines in UTF-8 mode do not report matches that split one
(`Util/Empty.lean`).

Deliberate differences from Rust:
- The finder runs in a monad `m` with errors through `ExceptT` (Rust: an `FnMut` closure that
  owns the engine's cache). `Searcher` is a value: `tryAdvance` returns the match and the
  updated searcher through `StateT`.
- The iterator types (`TryMatchesIter`, `MatchesIter`, `TryCapturesIter`, ...) are not
  ported: an engine's iterator is a value whose `next` returns the item and the rest
  (`PikeVM.FindMatches`, as `Utf8Sequences` does). `advance` and `advance_half`, which turn an
  error into a panic, are left to callers: the PikeVM cannot fail, and the `meta` facade
  (P3.11) handles errors itself.
-/
namespace Leangrep.RegexAutomata.Util.Iter

/-- The state of an iteration: the input whose start moves past each match, and where the
last match ended. -/
structure Searcher where
  input : Input
  lastMatchEnd : Option Nat := none
  deriving Inhabited

namespace Searcher

def new (input : Input) : Searcher := { input }

/-- An empty match at the end of the previous one: discard it and search one byte later. -/
def handleOverlappingEmptyHalfMatch [Monad m]
    (finder : Input → ExceptT MatchError m (Option HalfMatch)) :
    StateT Searcher (ExceptT MatchError m) (Option HalfMatch) := do
  let self ← get
  let input := self.input.setStart (self.input.start + 1)
  set { self with input }
  finder input

/-- `handleOverlappingEmptyHalfMatch` for a match with a start and an end. -/
def handleOverlappingEmptyMatch [Monad m]
    (finder : Input → ExceptT MatchError m (Option Match)) :
    StateT Searcher (ExceptT MatchError m) (Option Match) := do
  let self ← get
  let input := self.input.setStart (self.input.start + 1)
  set { self with input }
  finder input

/-- The next half match (its end only), or `none` when there are no more. -/
def tryAdvanceHalf [Monad m] (finder : Input → ExceptT MatchError m (Option HalfMatch)) :
    StateT Searcher (ExceptT MatchError m) (Option HalfMatch) := do
  let some m ← finder (← get).input | return none
  let some m ←
      if some m.offset == (← get).lastMatchEnd then handleOverlappingEmptyHalfMatch finder
      else pure (some m)
    | return none
  modify fun s => { input := s.input.setStart m.offset, lastMatchEnd := some m.offset }
  return some m

/-- The next match, or `none` when there are no more. -/
def tryAdvance [Monad m] (finder : Input → ExceptT MatchError m (Option Match)) :
    StateT Searcher (ExceptT MatchError m) (Option Match) := do
  let some m ← finder (← get).input | return none
  let some m ←
      if m.isEmpty && some m.end == (← get).lastMatchEnd then handleOverlappingEmptyMatch finder
      else pure (some m)
    | return none
  modify fun s => { input := s.input.setStart m.end, lastMatchEnd := some m.end }
  return some m

end Searcher

/-- Up to `limit` items (all of them by default) of an iterator value `it`, whose `next` gives
an item and the rest of the iterator. Lean only: it stands in for `take` and `collect` on the
Rust iterator types that are not ported (above), for every engine's `toArray`. -/
partial def collect [Monad m] (next : ι → m (Option (α × ι))) (it : ι)
    (limit : Option Nat := none) (acc : Array α := #[]) : m (Array α) := do
  if limit.any (acc.size ≥ ·) then return acc
  match ← next it with
  | none => return acc
  | some (a, it) => collect next it limit (acc.push a)

end Leangrep.RegexAutomata.Util.Iter
