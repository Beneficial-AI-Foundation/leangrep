import CODE.Leangrep.RegexAutomata.Dfa.Determinize
import CODE.Leangrep.RegexAutomata.Dfa.Search
import CODE.Leangrep.RegexAutomata.Dfa.Sparse
import CODE.Leangrep.RegexAutomata.Util.Iter

/-!
Port of `regex-automata-0.4.15/src/dfa/regex.rs`: a regex of two DFAs, a forward one that
finds where a match ends and a reverse one, anchored, that finds where it starts.

Deliberate differences from Rust:
- `Regex` is generic over any `Automaton` with no default; `Builder.buildMany` gives dense
  DFAs, `Builder.buildManySparse` sparse ones (P16.4).
- `is_match`, `find` and the iterator turn a search error into a panic in Rust; here they
  return it (`Except MatchError`), as `try_search` does.
- `find_iter` returns an iterator value whose `next` gives the match and the rest
  (`Util/Iter.lean`); `FindMatches.toArray` collects at most `limit` of them.
- Rust's two `assert!`s after the reverse search of `try_search` (same pattern, start before
  end) are left out; its `expect` (the reverse search finds a start) is a panic here too.
-/
namespace Leangrep.RegexAutomata.Dfa
open Dense (DFA BuildError)

/-- A regex of a forward and a reverse DFA. -/
structure Regex (A : Type) where
  forward : A
  reverse : A

namespace Regex
variable [Automaton A]

def patternLen (self : Regex A) : Nat := Automaton.patternLen self.forward

/-- `is_anchored`: is a search of `input` anchored, by the input or by the forward DFA? -/
def isAnchored (self : Regex A) (input : Input) : Bool :=
  match input.getAnchored with
  | .no => Automaton.isAlwaysStartAnchored self.forward
  | .yes | .pattern _ => true

/-- `try_search`: the forward DFA finds the end, then the reverse DFA, anchored at it, the
start. -/
def trySearch (self : Regex A) (input : Input) : Except MatchError (Option Match) := do
  let some «end» ← Automaton.trySearchFwd self.forward input | return none
  if input.start == «end».offset then
    return some (Match.new «end».pattern ⟨«end».offset, «end».offset⟩)
  if self.isAnchored input then
    return some (Match.new «end».pattern ⟨input.start, «end».offset⟩)
  let revsearch := input.setSpan ⟨input.start, «end».offset⟩ |>.setAnchored .yes
    |>.setEarliest false
  let some start ← Automaton.trySearchRev self.reverse revsearch
    | panic! "reverse search must match if forward search does" -- unreachable: the reverse DFA matches the reverse of the forward DFA's language
  return some (Match.new «end».pattern ⟨start.offset, «end».offset⟩)

/-- `is_match`: an earliest forward search. -/
def isMatch (self : Regex A) (input : Input) : Except MatchError Bool :=
  (·.isSome) <$> Automaton.trySearchFwd self.forward (input.setEarliest true)

def find (self : Regex A) (input : Input) : Except MatchError (Option Match) :=
  self.trySearch input

/-- The iterator of `findIter`: successive non-overlapping matches. -/
structure FindMatches (A : Type) where
  re : Regex A
  it : Util.Iter.Searcher

def findIter (self : Regex A) (input : Input) : FindMatches A := { re := self, it := .new input }

def FindMatches.next (self : FindMatches A) : Except MatchError (Option (Match × FindMatches A)) := do
  let (m, it) ← (Util.Iter.Searcher.tryAdvance (m := Id)
    (fun input => ExceptT.mk (pure (self.re.trySearch input)))).run self.it |>.run
  return m.map fun m => (m, { self with it })

/-- At most `limit` matches (all of them by default). -/
def FindMatches.toArray (self : FindMatches A) (limit : Option Nat := none) :
    Except MatchError (Array Match) :=
  Util.Iter.collect FindMatches.next self limit

end Regex

/-- Builds a `Regex` from the dense builder's configuration. -/
structure Regex.Builder where
  dfa : Dense.Builder := {}
  deriving Inhabited

namespace Regex.Builder

def new : Regex.Builder := {}

/-- `build_many`: the forward DFA as configured, and the reverse DFA from the reverse NFA,
anchored, with `MatchKind.all` and no specialised start states. -/
def buildMany (self : Regex.Builder) (patterns : Array String) : Except BuildError (Regex DFA) := do
  let forward ← self.dfa.buildMany patterns
  let config : Dense.Config :=
    { specializeStartStates := some false, startKind := some .anchored, matchKind := some .all }
  let reverse ← ((self.dfa.configure config).thompson' { reverse := some true }).buildMany patterns
  return { forward, reverse }

def build (self : Regex.Builder) (pattern : String) : Except BuildError (Regex DFA) :=
  self.buildMany #[pattern]

/-- `build_many_sparse`: `build_many`, then both DFAs to sparse. -/
def buildManySparse (self : Regex.Builder) (patterns : Array String) :
    Except BuildError (Regex Sparse.DFA) := do
  let re ← self.buildMany patterns
  return { forward := ← re.forward.toSparse, reverse := ← re.reverse.toSparse }

def buildSparse (self : Regex.Builder) (pattern : String) : Except BuildError (Regex Sparse.DFA) :=
  self.buildManySparse #[pattern]

def buildFromDfas (_ : Regex.Builder) (forward reverse : A) : Regex A := { forward, reverse }

def «syntax» (self : Regex.Builder) (config : SyntaxConfig) : Regex.Builder :=
  { self with dfa := self.dfa.syntax config }

def thompson (self : Regex.Builder) (config : Nfa.Thompson.Config) : Regex.Builder :=
  { self with dfa := self.dfa.thompson' config }

def dense (self : Regex.Builder) (config : Dense.Config) : Regex.Builder :=
  { self with dfa := self.dfa.configure config }

end Regex.Builder

namespace Regex

def builder : Regex.Builder := .new
def new (pattern : String) : Except BuildError (Regex DFA) := Builder.new.build pattern
def newMany (patterns : Array String) : Except BuildError (Regex DFA) := Builder.new.buildMany patterns
def newSparse (pattern : String) : Except BuildError (Regex Sparse.DFA) := Builder.new.buildSparse pattern
def newManySparse (patterns : Array String) : Except BuildError (Regex Sparse.DFA) :=
  Builder.new.buildManySparse patterns

end Regex

end Leangrep.RegexAutomata.Dfa
