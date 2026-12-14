import CODE.Leangrep.RegexAutomata.Meta.Strategy
import CODE.Leangrep.RegexAutomata.Util.Syntax

/-!
Port of `regex-automata-0.4.15/src/meta/regex.rs`: `meta::Regex`, the regex engine ripgrep
uses, and its `Builder`. Its strategies are `Pre`, a literal search alone, and `Core`, the PikeVM with an optional
prefilter (`Meta/Strategy.lean`, D-006).

Names (D-021): the module is named after its main type, so `Regex` is
`Leangrep.RegexAutomata.Meta.Regex`, with `Builder`, `FindMatches` and `CapturesMatches` in
its namespace. Rust's `Regex::config()` and `Regex::builder()` are `Regex.config?` and
`Regex.builder`.

Deliberate differences from Rust:
- No cache pool: a search without `_with` runs on a new cache (`createCache`). The `_with`
  variants run in `StateM Cache` (Rust: a `&mut Cache` argument). Iterators own their cache,
  as Rust's own a pool guard, and `next` returns the item and the rest.
- `Config` and `syntax::Config` are `Config` and `SyntaxConfig` in `Api.lean`, each field
  holding its effective value, so `configure` replaces the configuration (Rust merges the
  options that were set).
- `RegexInfo` and `Cache` are in `Meta/Strategy.lean` (module header there).
- `search_slots` returns the slots filled; `search_captures` and `captures` return the
  captures.
- Not ported: `split`, `splitn` (ripgrep does not use them), `which_overlapping_matches`
  (overlapping search, PLAN.md P3.10), `memory_usage`, `count` on the
  iterators (the default count gives the same number).
-/
namespace Leangrep.RegexAutomata.Meta
open Util (Captures)
open Util.Captures (GroupInfo)

/-- A compiled regex: the strategy that searches and what is known about the patterns. -/
structure Regex where
  strat : Strategy
  info : RegexInfo
  deriving Inhabited

/-- Builds a `Regex` from pattern strings or HIRs. -/
structure Regex.Builder where
  config : Config := {}
  ast : RegexSyntax.ParserConfig := {}
  hir : RegexSyntax.TranslatorConfig := {}
  deriving Inhabited

namespace Regex.Builder

def new : Builder := {}

def buildManyFromHir (self : Builder) (hirs : Array RegexSyntax.Hir) : Except BuildError Regex := do
  let info := RegexInfo.new self.config hirs
  let strat ← strategyNew info hirs
  return { strat, info }

def buildFromHir (self : Builder) (hir : RegexSyntax.Hir) : Except BuildError Regex :=
  self.buildManyFromHir #[hir]

/-- Parse every pattern, then translate every one, then compile. A syntax error names its
pattern. -/
def buildMany (self : Builder) (patterns : Array String) : Except BuildError Regex := do
  let mut asts := #[]
  for h : i in [0:patterns.size] do
    asts := asts.push (← (RegexSyntax.Ast.parse self.ast patterns[i]).mapError
      fun e => .syntax (PatternID.must i) (.parse e))
  let mut hirs := #[]
  for h : i in [0:patterns.size] do
    hirs := hirs.push (← (self.hir.build.translate patterns[i] asts[i]!).mapError
      fun e => .syntax (PatternID.must i) (.translate e))
  self.buildManyFromHir hirs

def build (self : Builder) (pattern : String) : Except BuildError Regex :=
  self.buildMany #[pattern]

def configure (self : Builder) (config : Config) : Builder := { self with config }

def «syntax» (self : Builder) (config : SyntaxConfig) : Builder :=
  { self with ast := config.applyAst self.ast, hir := config.applyHir self.hir }

end Regex.Builder

namespace Regex

def new (pattern : String) : Except BuildError Regex := Builder.new.build pattern
def newMany (patterns : Array String) : Except BuildError Regex := Builder.new.buildMany patterns
/-- Rust's `Regex::config()` (D-021: `config` would clash with `getConfig`'s field). -/
def config? : Config := {}
def builder : Builder := Builder.new

/-! ### Searches with a cache -/

def searchWith (self : Regex) (input : Input) : StateM Cache (Option Match) :=
  let input := input.toEnd
  if self.info.isImpossible input then pure none else self.strat.search input

def searchHalfWith (self : Regex) (input : Input) : StateM Cache (Option HalfMatch) :=
  let input := input.toEnd
  if self.info.isImpossible input then pure none else self.strat.searchHalf input

def searchSlotsWith (self : Regex) (input : Input) (slots : Array (Option Nat)) :
    StateM Cache (Option PatternID × Array (Option Nat)) :=
  let input := input.toEnd
  if self.info.isImpossible input then pure (none, slots) else self.strat.searchSlots input slots

def searchCapturesWith (self : Regex) (input : Input) (caps : Captures) : StateM Cache Captures := do
  let caps := caps.setPattern none
  let (pid, slots) ← self.searchSlotsWith input caps.slots
  return { caps with slots }.setPattern pid

/-- An earliest search: is there a match at all? -/
def isMatchWith (self : Regex) (input : Input) : StateM Cache Bool :=
  let input := (input.setEarliest true).toEnd
  if self.info.isImpossible input then pure false else self.strat.isMatch input

/-! ### Searches on a fresh cache -/

-- ponytail: a new `Cache` (the PikeVM's two slot tables) for every call, and grep-regex calls
-- once per line; callers keep a cache and use the `*With` searches (an `Api` proposal).

def createCache (self : Regex) : Cache := self.strat.createCache

def isMatch (self : Regex) (input : Input) : Bool := (self.isMatchWith input).run' self.createCache
def search (self : Regex) (input : Input) : Option Match := (self.searchWith input).run' self.createCache
def find (self : Regex) (input : Input) : Option Match := self.search input
def searchHalf (self : Regex) (input : Input) : Option HalfMatch :=
  (self.searchHalfWith input).run' self.createCache
def searchSlots (self : Regex) (input : Input) (slots : Array (Option Nat)) :
    Option PatternID × Array (Option Nat) :=
  (self.searchSlotsWith input slots).run' self.createCache
def searchCaptures (self : Regex) (input : Input) (caps : Captures) : Captures :=
  (self.searchCapturesWith input caps).run' self.createCache
def captures (self : Regex) (input : Input) (caps : Captures) : Captures :=
  self.searchCaptures input caps

/-! ### Information about the regex -/

def groupInfo (self : Regex) : GroupInfo := self.strat.groupInfo
def createCaptures (self : Regex) : Captures := Captures.all self.groupInfo
def patternLen (self : Regex) : Nat := self.info.patternLen
def capturesLen (self : Regex) : Nat :=
  self.info.propsUnion.explicitCapturesLen + self.patternLen
def staticCapturesLen (self : Regex) : Option Nat :=
  self.info.propsUnion.staticExplicitCapturesLen.map (· + 1)
def getConfig (self : Regex) : Config := self.info.config
/-- Whether a search can skip input with a fast literal search (P12.6 reads it). -/
def isAccelerated (self : Regex) : Bool := self.strat.isAccelerated

/-! ### Iteration -/

/-- The iterator of `findIter`: successive non-overlapping matches. -/
structure FindMatches where
  re : Regex
  cache : Cache
  it : Util.Iter.Searcher

/-- The iterator of `capturesIter`: successive non-overlapping matches with their groups. -/
structure CapturesMatches where
  re : Regex
  cache : Cache
  caps : Captures
  it : Util.Iter.Searcher

def findIter (self : Regex) (input : Input) : FindMatches :=
  { re := self, cache := self.createCache, it := .new input }

def capturesIter (self : Regex) (input : Input) : CapturesMatches :=
  { re := self, cache := self.createCache, caps := self.createCaptures, it := .new input }

def FindMatches.next (self : FindMatches) : Option (Match × FindMatches) :=
  let finder (input : Input) : ExceptT MatchError (StateM Cache) (Option Match) :=
    (self.re.searchWith input : StateM Cache _)
  match ((Util.Iter.Searcher.tryAdvance finder).run self.it).run.run self.cache with
  | (.ok (m, it), cache) => m.map fun m => (m, { self with it, cache })
  | (.error _, _) => panic! "the meta regex never errors" -- unreachable: `finder` never throws

def CapturesMatches.next (self : CapturesMatches) : Option (Captures × CapturesMatches) :=
  let finder (input : Input) : ExceptT MatchError (StateT Captures (StateM Cache)) (Option Match) := do
    let caps ← (self.re.searchCapturesWith input (← get) : StateM Cache Captures)
    set caps
    return caps.getMatch
  match (((Util.Iter.Searcher.tryAdvance finder).run self.it).run.run self.caps).run self.cache with
  | ((.ok (_, it), caps), cache) =>
    if caps.isMatch then some (caps, { self with it, caps, cache }) else none
  | ((.error _, _), _) => panic! "the meta regex never errors" -- unreachable: `finder` never throws

/-- Up to `limit` matches (all of them by default). -/
def FindMatches.toArray (self : FindMatches) (limit : Option Nat := none) : Array Match :=
  Util.Iter.collect (m := Id) FindMatches.next self limit

/-- Up to `limit` matches with their groups (all of them by default). -/
def CapturesMatches.toArray (self : CapturesMatches) (limit : Option Nat := none) :
    Array Captures :=
  Util.Iter.collect (m := Id) CapturesMatches.next self limit

end Regex

end Leangrep.RegexAutomata.Meta
