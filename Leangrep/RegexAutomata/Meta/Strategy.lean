import Leangrep.RegexAutomata.Api
import Leangrep.RegexAutomata.Meta.Error
import Leangrep.RegexAutomata.Nfa.Thompson.PikeVM

/-!
Port of `regex-automata-0.4.15/src/meta/strategy.rs`, the `Pre` and `Core` strategies, with
the PikeVM wrapper of `meta/wrappers.rs`, and `RegexInfo` and `Cache` of `meta/regex.rs`.

`Pre` (P12.5) answers a search with a prefilter alone, when the regex's prefix literals are
the whole language it matches (`Pre::from_prefixes`'s conditions). It builds no NFA, so
`nfa_size_limit` is not checked (D-026).
`Core` holds a forward NFA and a PikeVM and runs every search on the PikeVM, the path Rust's
`Core` takes when no DFA, one-pass DFA or backtracker applies. Its matches are leftmost-first.
The PikeVM gets `Core`'s prefilter, built from the prefix literals when `autoPrefilter` is
on and the regex is not always anchored at the start.
Rust differs from that in one known way (TESTING.md "Known divergences"): `ReverseSuffix`
can return other match bounds (D-022). `Core::new` builds the reverse NFA as Rust does
(`strategy.rs:493-520`), so its size limit applies, but no search uses it yet (D-024).

Deliberate differences from Rust:
- `RegexInfo` and `Cache` belong to `meta/regex.rs`, which imports this module; Lean modules
  cannot import each other, so they are defined here, before `Core`.
- `Strategy` is not a trait but an inductive with a constructor for each of `Pre` and
  `Core`, and its methods match on it. `Pre` is not generic over its prefilter: it holds a
  `Prefilter.Choice` (`Util/Prefilter.lean`). Not ported: `Pre::from_alternation_literals`
  (Aho-Corasick, D-013), `ReverseAnchored`, `ReverseSuffix`, `ReverseInner` (D-006), a
  prefilter given in the configuration (`Config::prefilter`; ripgrep sets none); in `Core`,
  the DFA, lazy DFA, one-pass and backtracker wrappers, so the `try_search_mayfail` branches
  always fall through.
- `Pre`'s cache is `Core`'s with a default (empty) PikeVM cache, Rust's `PikeVMCache::none()`.
- `Cache` holds the PikeVM's cache and the captures `search_nofail` uses; searches run in
  `StateM Cache`. `search_slots` returns the slots filled (as `PikeVM.searchSlots`).
- `which_captures` is not configurable (`Api.lean`): captures are always `all`, so Rust's
  `captures_disabled` check is always false and not ported. `which_overlapping_matches`
  and `memory_usage` are not ported.
-/
namespace Leangrep.RegexAutomata.Meta
open Nfa.Thompson (PikeVM NFA)
open Util (Captures Prefilter)
open Util.Captures (GroupInfo)

/-- What `meta::Regex` knows about its patterns besides the compiled engine. -/
structure RegexInfo where
  config : Config
  props : Array RegexSyntax.Hir.Properties
  propsUnion : RegexSyntax.Hir.Properties
  deriving Inhabited

namespace RegexInfo

def new (config : Config) (hirs : Array RegexSyntax.Hir) : RegexInfo :=
  let props := hirs.map (·.properties)
  { config, props, propsUnion := RegexSyntax.Hir.Properties.union props }

def patternLen (self : RegexInfo) : Nat := self.props.size

def isAlwaysAnchoredStart (self : RegexInfo) : Bool :=
  self.propsUnion.lookSetPrefix.contains .start

def isAlwaysAnchoredEnd (self : RegexInfo) : Bool :=
  self.propsUnion.lookSetSuffix.contains .end

def isAnchoredStart (self : RegexInfo) (input : Input) : Bool :=
  input.getAnchored.isAnchored || self.isAlwaysAnchoredStart

/-- The search cannot match, from the patterns' anchors and lengths alone. -/
def isImpossible (self : RegexInfo) (input : Input) : Bool := Id.run do
  if input.start > input.haystackStart && self.isAlwaysAnchoredStart then return true
  if input.end < input.haystack.size && self.isAlwaysAnchoredEnd then return true
  let some minlen := self.propsUnion.minimumLen | return false
  if input.getSpan.len < minlen then return true
  if self.isAnchoredStart input && self.isAlwaysAnchoredEnd then
    let some maxlen := self.propsUnion.maximumLen | return false
    if input.getSpan.len > maxlen then return true
  return false

end RegexInfo

/-- The mutable state of a search. A cache must come from the regex it is used with. -/
structure Cache where
  capmatches : Captures
  pikevm : PikeVM.Cache
  deriving Inhabited

/-- `wrappers::PikeVMEngine::new`: a PikeVM with the regex's match kind. -/
def pikevmEngineNew (info : RegexInfo) (pre : Option Prefilter) (nfa : NFA) :
    Except BuildError PikeVM :=
  (PikeVM.Builder.new.configure { matchKind := some info.config.matchKind, pre := some pre }
    |>.buildFromNfa nfa).mapError .nfa

/-- The strategy that runs a regex engine on the NFA (here always the PikeVM). -/
structure Core where
  info : RegexInfo
  pre : Option Prefilter
  nfa : NFA
  /-- For the DFAs; `none` when `hybrid` and `dfa` are both off. No search reads it yet. -/
  nfarev : Option NFA
  pikevm : PikeVM
  deriving Inhabited

/-- `copy_match_to_slots`: the match's bounds into its pattern's implicit slots, where there
is room. -/
def copyMatchToSlots (m : Match) (slots : Array (Option Nat)) : Array (Option Nat) :=
  let slotStart := m.pattern.asUsize * 2
  (slots.setIfInBounds slotStart (some m.start)).setIfInBounds (slotStart + 1) (some m.end)

namespace Core

def new (info : RegexInfo) (pre : Option Prefilter) (hirs : Array RegexSyntax.Hir) :
    Except BuildError Core := do
  let lookm := ({} : Util.Look.LookMatcher).setLineTerminator info.config.lineTerminator
  let thompsonConfig : Nfa.Thompson.Config := {
    utf8 := some info.config.utf8Empty
    nfaSizeLimit := some info.config.nfaSizeLimit
    whichCaptures := some .all
    lookMatcher := some lookm }
  let nfa ← (Nfa.Thompson.Compiler.new.configure thompsonConfig |>.buildManyFromHir hirs).mapError .nfa
  let pikevm ← pikevmEngineNew info pre nfa
  let nfarev ← if !info.config.hybrid && !info.config.dfa then pure none else
    some <$> (Nfa.Thompson.Compiler.new.configure
      { thompsonConfig with whichCaptures := some .none, reverse := some true }
      |>.buildManyFromHir hirs).mapError .nfa
  return { info, pre, nfa, nfarev, pikevm }

-- ponytail: these three keep the cache (`get`) while the PikeVM runs, so its arrays are shared
-- and copied once per search; take the PikeVM cache out of the state first (`modifyGet`).

/-- The search no DFA can fail: the overall match, through all of `capmatches`' slots. -/
def searchNofail (self : Core) (input : Input) : StateM Cache (Option Match) := do
  let cache ← get
  let caps := cache.capmatches.setPattern none
  let ((pid, slots), pc) := (self.pikevm.searchSlots input caps.slots).run cache.pikevm
  let caps := { caps with slots }.setPattern pid
  set { cache with capmatches := caps, pikevm := pc }
  return caps.getMatch

def searchHalfNofail (self : Core) (input : Input) : StateM Cache (Option HalfMatch) := do
  let some m ← self.searchNofail input | return none
  return some (HalfMatch.new m.pattern m.end)

def searchSlotsNofail (self : Core) (input : Input) (slots : Array (Option Nat)) :
    StateM Cache (Option PatternID × Array (Option Nat)) := do
  let cache ← get
  let (r, pc) := (self.pikevm.searchSlots input slots).run cache.pikevm
  set { cache with pikevm := pc }
  return r

def isMatchNofail (self : Core) (input : Input) : StateM Cache Bool := do
  let cache ← get
  let (r, pc) := (self.pikevm.isMatch input).run cache.pikevm
  set { cache with pikevm := pc }
  return r

def isCaptureSearchNeeded (self : Core) (slotsLen : Nat) : Bool :=
  slotsLen > self.nfa.groupInfo.implicitSlotLen

/-! ### The strategy's methods -/

def groupInfo (self : Core) : GroupInfo := self.nfa.groupInfo

def isAccelerated (self : Core) : Bool := self.pre.any (·.isFast)

def createCache (self : Core) : Cache :=
  { capmatches := Captures.all self.groupInfo, pikevm := self.pikevm.createCache }

def resetCache (self : Core) (cache : Cache) : Cache :=
  { cache with pikevm := self.pikevm.resetCache cache.pikevm }

def search (self : Core) (input : Input) : StateM Cache (Option Match) :=
  self.searchNofail input

def searchHalf (self : Core) (input : Input) : StateM Cache (Option HalfMatch) :=
  self.searchHalfNofail input

def isMatch (self : Core) (input : Input) : StateM Cache Bool :=
  self.isMatchNofail input

def searchSlots (self : Core) (input : Input) (slots : Array (Option Nat)) :
    StateM Cache (Option PatternID × Array (Option Nat)) := do
  if !self.isCaptureSearchNeeded slots.size then
    let some m ← self.search input | return (none, slots)
    return (some m.pattern, copyMatchToSlots m slots)
  self.searchSlotsNofail input slots

end Core

/-- The strategy that answers searches with a prefilter alone: one pattern, no captures. -/
structure Pre where
  pre : Prefilter.Choice
  groupInfo : GroupInfo
  deriving Inhabited

namespace Pre

def new (pre : Prefilter.Choice) : Pre :=
  match GroupInfo.new #[#[none]] with
  | .ok groupInfo => { pre, groupInfo }
  | .error _ => panic! "one implicit group is a valid GroupInfo" -- unreachable: Rust unwraps it too

/-- `Pre::from_prefixes`: a `Pre` when the prefixes are exact, there is one pattern without
explicit captures or look-around, the match kind is leftmost-first, and a prefilter applies. -/
def fromPrefixes (info : RegexInfo) (prefixes : RegexSyntax.Hir.Literal.Seq) : Option Pre := do
  let kind := info.config.matchKind
  guard prefixes.isExact
  guard (info.patternLen == 1)
  guard (info.props[0]!.explicitCapturesLen == 0)
  guard info.props[0]!.lookSet.isEmpty
  guard (kind == .leftmostFirst)
  -- Exact, so finite.
  let lits ← prefixes.literals
  let choice ← Prefilter.Choice.new kind (Prefilter.needles lits)
  return new choice

def createCache (self : Pre) : Cache :=
  { capmatches := Captures.all self.groupInfo, pikevm := default }

def search (self : Pre) (input : Input) : Option Match :=
  if input.isDone then none
  else if input.getAnchored.isAnchored then
    (self.pre.«prefix» input.haystack input.getSpan).map (Match.new PatternID.ZERO)
  else
    (self.pre.find input.haystack input.getSpan).map (Match.new PatternID.ZERO)

def searchSlots (self : Pre) (input : Input) (slots : Array (Option Nat)) :
    Option PatternID × Array (Option Nat) :=
  match self.search input with
  | none => (none, slots)
  | some m => (some m.pattern, (slots.setIfInBounds 0 (some m.start)).setIfInBounds 1 (some m.end))

end Pre

/-- `Strategy`: the meta regex's search strategy. -/
inductive Strategy where
  | pre (p : Pre)
  | core (c : Core)
  deriving Inhabited

namespace Strategy

def groupInfo : Strategy → GroupInfo
  | .pre p => p.groupInfo
  | .core c => c.groupInfo

def createCache : Strategy → Cache
  | .pre p => p.createCache
  | .core c => c.createCache

def resetCache : Strategy → Cache → Cache
  | .pre _, cache => cache
  | .core c, cache => c.resetCache cache

def isAccelerated : Strategy → Bool
  | .pre p => p.pre.isFast
  | .core c => c.isAccelerated

def search (self : Strategy) (input : Input) : StateM Cache (Option Match) :=
  match self with
  | .pre p => pure (p.search input)
  | .core c => c.search input

def searchHalf (self : Strategy) (input : Input) : StateM Cache (Option HalfMatch) :=
  match self with
  | .pre p => pure ((p.search input).map fun m => HalfMatch.new m.pattern m.end)
  | .core c => c.searchHalf input

def isMatch (self : Strategy) (input : Input) : StateM Cache Bool :=
  match self with
  | .pre p => pure (p.search input).isSome
  | .core c => c.isMatch input

def searchSlots (self : Strategy) (input : Input) (slots : Array (Option Nat)) :
    StateM Cache (Option PatternID × Array (Option Nat)) :=
  match self with
  | .pre p => pure (p.searchSlots input slots)
  | .core c => c.searchSlots input slots

end Strategy

/-- `strategy::new`: `Pre` when the prefix literals are the whole regex, else `Core` with a
prefilter from those literals when one applies (no reverse strategy, D-006). -/
def strategyNew (info : RegexInfo) (hirs : Array RegexSyntax.Hir) : Except BuildError Strategy := do
  let pre ← if info.isAlwaysAnchoredStart then pure none
    else if info.config.autoPrefilter then
      let kind := info.config.matchKind
      let prefixes := Prefilter.prefixes kind hirs
      if let some p := Pre.fromPrefixes info prefixes then return .pre p
      pure (prefixes.literals.bind fun lits => Prefilter.new kind (Prefilter.needles lits))
    else pure none
  return .core (← Core.new info pre hirs)

end Leangrep.RegexAutomata.Meta
