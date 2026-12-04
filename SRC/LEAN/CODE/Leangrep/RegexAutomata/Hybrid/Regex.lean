import CODE.Leangrep.RegexAutomata.Hybrid.Search
import CODE.Leangrep.RegexAutomata.Util.Iter

/-!
Port of `regex-automata-0.4.15/src/hybrid/regex.rs` (PLAN.md P17.4): a regex of two lazy
DFAs, a forward one that finds where a match ends and a reverse one, anchored at that end,
that finds where it starts.

Deliberate differences from Rust:
- Everything Rust does through `&mut Cache` runs in `Regex.M ε`, which is
  `ExceptT ε (StateM Regex.Cache)`: running one gives `(Except ε α, Regex.Cache)`, so a quit
  or a give-up still returns the cache both lazy DFAs had built, as Rust's `&mut` does
  (D-031). `Regex.Cache` is two `Hybrid.Cache`s, forward and reverse; each search runs the
  DFA's own `LazyM` on one half (`onForward`, `onReverse`).
- `is_match`, `find` and the iterator turn a search error into a panic in Rust; here they
  return it (`Regex.M MatchError`), as `try_search` does. `find_iter` returns an iterator
  value whose `next` gives the match and the rest, in the same monad (`Util/Iter.lean`);
  `FindMatches.next` is `Searcher.tryAdvance` over `ExceptT MatchError (StateM Regex.Cache)`,
  so a quit or a give-up ends the iteration with its error and the cache as it stands;
  `FindMatches.toArray` collects at most `limit` of the matches.
- Rust's two `debug_assert`s after the reverse search of `try_search` (same pattern, start
  not after end) are left out; its `expect` (the reverse search finds a start) is a panic
  here too.
- `Regex.Builder` has `build_many` as Rust has it (`:788-805`: the forward DFA as
  configured; the reverse one from the reverse NFA with `MatchKind.All`, no prefilter and
  start states not specialised). `Regex.new`, `new_many`, `builder`, `create_cache` and
  `reset_cache` follow. `forward`, `reverse` are the fields; the cache's accessors
  (`forward`, `reverse`, `forward_mut`, `as_parts`, ...) are its fields.
- `Cache.memory_usage` is the sum of the two lazy DFA caches', as Rust's.
-/
namespace Leangrep.RegexAutomata.Hybrid

/-- A regex of two lazy DFAs. -/
structure Regex where
  /-- The forward lazy DFA. It can only find the end of a match. -/
  forward : DFA
  /-- The reverse lazy DFA, from the reverse NFA, with `MatchKind.all`, no prefilter and start
  states not specialised: it finds the start of a match. -/
  reverse : DFA
  deriving Inhabited

namespace Regex

/-- `Cache`: a forward and a reverse lazy DFA cache. -/
structure Cache where
  forward : Hybrid.Cache
  reverse : Hybrid.Cache
  deriving Inhabited

/-- What Rust does through `&mut regex::Cache`. -/
abbrev M (ε : Type) := ExceptT ε (StateM Cache)

/-- Run an `M` on a cache: its result and the cache it left, on an error too. -/
def M.runOn (x : M ε α) (cache : Cache) : Except ε α × Cache :=
  x.run.run cache

/-- Run an operation on the forward cache. The cache is taken out of the pair for the
duration, so that the operation owns it (no copy of its arrays). -/
def onForward (act : LazyM ε α) : M ε α :=
  ExceptT.mk <| modifyGet fun rc =>
    let f := rc.forward
    let rc := { rc with forward := default }
    let (r, f) := act.runOn f
    (r, { rc with forward := f })

/-- Run an operation on the reverse cache. -/
def onReverse (act : LazyM ε α) : M ε α :=
  ExceptT.mk <| modifyGet fun rc =>
    let r := rc.reverse
    let rc := { rc with reverse := default }
    let (x, r) := act.runOn r
    (x, { rc with reverse := r })

namespace Cache

/-- `Cache::new`. -/
def new (re : Regex) : Cache :=
  { forward := Hybrid.Cache.new re.forward, reverse := Hybrid.Cache.new re.reverse }

/-- `Cache::reset`: both caches as new ones for `re`, keeping what can be kept (the clear
counts go to 0). -/
def reset (self : Cache) (re : Regex) : Cache :=
  { forward := self.forward.reset re.forward, reverse := self.reverse.reset re.reverse }

/-- `Cache::memory_usage`: the sum of the two caches'. -/
def memoryUsage (self : Cache) : Nat := self.forward.memoryUsage + self.reverse.memoryUsage

end Cache

def createCache (self : Regex) : Cache := Cache.new self

/-- `reset_cache`. -/
def resetCache (self : Regex) (cache : Cache) : Cache := cache.reset self

/-- `pattern_len`: the number of patterns (Rust asserts that both DFAs agree). -/
def patternLen (self : Regex) : Nat := self.forward.patternLen

/-- `is_anchored`: is a search of `input` anchored, by the input or by the NFA itself? -/
def isAnchored (self : Regex) (input : Input) : Bool :=
  match input.getAnchored with
  | .no => self.forward.getNfa.isAlwaysStartAnchored
  | .yes | .pattern _ => true

/-- `try_search` (`:442-505`): the forward DFA finds the end of the leftmost match; then, unless
the match is empty at the start of the search or the search is anchored (the start is then the
start of the search), the reverse DFA finds its start, searching backwards from the end over
`input.start..end`, anchored, with `earliest` off. The pattern is the forward one's. -/
def trySearch (self : Regex) (input : Input) : M MatchError (Option Match) :=
  -- Written out over the pair of caches (not through `onForward` and `onReverse`): the caches are
  -- taken apart, so each has one owner while its search runs, and no closure or tuple is
  -- allocated for the plumbing, which cost more than a short search (P17.5).
  ExceptT.mk fun rc =>
    let ⟨fc, rcache⟩ := rc
    match (self.forward.trySearchFwd input).runOn fc with
    | (.error e, fc) => (.error e, ⟨fc, rcache⟩)
    | (.ok none, fc) => (.ok none, ⟨fc, rcache⟩)
    | (.ok (some «end»), fc) =>
      -- An empty match at the beginning of the search: a reverse DFA cannot match past the start.
      if input.start == «end».offset then
        (.ok (some (Match.new «end».pattern ⟨«end».offset, «end».offset⟩)), ⟨fc, rcache⟩)
      -- An anchored search: the start of the match is the start of the search.
      else if self.isAnchored input then
        (.ok (some (Match.new «end».pattern ⟨input.start, «end».offset⟩)), ⟨fc, rcache⟩)
      else
        -- The original input, narrowed, anchored, and with `earliest` off: the reverse search has
        -- to match as much as it can to be leftmost, and only the match that ends at `end`. (One
        -- copy of the input, not three; the span is valid: the match ends within the search.)
        let revsearch :=
          { input with span := ⟨input.start, «end».offset⟩, anchored := .yes, earliest := false }
        match (self.reverse.trySearchRev revsearch).runOn rcache with
        | (.error e, rcache) => (.error e, ⟨fc, rcache⟩)
        | (.ok none, rcache) =>
          let r : Except MatchError (Option Match) :=
            panic! "reverse search must match if forward search does" -- unreachable: the reverse DFA matches the reverse of the forward DFA's language
          (r, ⟨fc, rcache⟩)
        | (.ok (some start), rcache) =>
          (.ok (some (Match.new «end».pattern ⟨start.offset, «end».offset⟩)), ⟨fc, rcache⟩)

/-- `is_match`: an earliest forward search; no reverse scan is needed. -/
def isMatch (self : Regex) (input : Input) : M MatchError Bool :=
  (·.isSome) <$> onForward (self.forward.trySearchFwd (input.setEarliest true))

def find (self : Regex) (input : Input) : M MatchError (Option Match) :=
  self.trySearch input

/-- The iterator of `findIter`: successive non-overlapping matches. -/
structure FindMatches where
  re : Regex
  it : Util.Iter.Searcher

def findIter (self : Regex) (input : Input) : FindMatches := { re := self, it := .new input }

/-- The next match and the rest of the iterator, or `none`. `Searcher.tryAdvance` runs over
`ExceptT MatchError (StateM Regex.Cache)`: an error ends the iteration and the cache it leaves
is the one the searches built. -/
def FindMatches.next (self : FindMatches) : M MatchError (Option (Match × FindMatches)) := do
  let (m, it) ← (Util.Iter.Searcher.tryAdvance (m := StateM Cache) self.re.trySearch).run self.it
  return m.map fun m => (m, { self with it })

/-- At most `limit` matches (all of them by default). An error ends the collection and is
returned (the matches before it are lost to the caller, as when `unwrap` panics; use
`FindMatches.next` to keep them). -/
def FindMatches.toArray (self : FindMatches) (limit : Option Nat := none) :
    M MatchError (Array Match) :=
  Util.Iter.collect FindMatches.next self limit

end Regex

/-- `regex::Builder`: the lazy DFA builder, which `build_many` configures twice. -/
structure Regex.Builder where
  dfa : Hybrid.Builder := {}
  deriving Inhabited

namespace Regex.Builder

def new : Regex.Builder := {}

/-- `build_many` (`:788-805`): the forward DFA as configured, and the reverse DFA from the
reverse NFA with `MatchKind.all`, no prefilter and start states not specialised. -/
def buildMany (self : Regex.Builder) (patterns : Array String) : Except BuildError Regex := do
  let forward ← self.dfa.buildMany patterns
  let config : Hybrid.Config :=
    { (Hybrid.Config.new.prefilter none) with specializeStartStates := some false,
                                              matchKind := some .all }
  let reverse ← ((self.dfa.configure config).thompson' { reverse := some true }).buildMany patterns
  return { forward, reverse }

def build (self : Regex.Builder) (pattern : String) : Except BuildError Regex :=
  self.buildMany #[pattern]

/-- `build_from_dfas`: no configuration is applied; the caller built both DFAs. -/
def buildFromDfas (_ : Regex.Builder) (forward reverse : DFA) : Regex := { forward, reverse }

def «syntax» (self : Regex.Builder) (config : SyntaxConfig) : Regex.Builder :=
  { self with dfa := self.dfa.syntax config }

def thompson (self : Regex.Builder) (config : Nfa.Thompson.Config) : Regex.Builder :=
  { self with dfa := self.dfa.thompson' config }

/-- `dfa`: the lazy DFA configuration (`Hybrid.Config`; the options set override the
builder's). -/
def dfa' (self : Regex.Builder) (config : Hybrid.Config) : Regex.Builder :=
  { self with dfa := self.dfa.configure config }

end Regex.Builder

namespace Regex

def builder : Regex.Builder := .new
def new (pattern : String) : Except BuildError Regex := Builder.new.build pattern
def newMany (patterns : Array String) : Except BuildError Regex := Builder.new.buildMany patterns

end Regex

end Leangrep.RegexAutomata.Hybrid
