import CODE.Leangrep.RegexAutomata.Api
import CODE.Leangrep.RegexAutomata.Meta.Error
import CODE.Leangrep.RegexAutomata.Hybrid.Regex
import CODE.Leangrep.RegexAutomata.Nfa.Thompson.PikeVM

/-!
Port of `regex-automata-0.4.15/src/meta/strategy.rs`, the `Pre` and `Core` strategies, with
the PikeVM wrapper of `meta/wrappers.rs`, `RegexInfo` and `Cache` of `meta/regex.rs`, and
`alternation_literals` of `meta/literal.rs`.

`Pre` (P12.5) answers a search with a prefilter alone, when the regex's prefix literals are
the whole language it matches (`Pre::from_prefixes`'s conditions), or, since P18.6, when the regex
is a plain alternation of 3,000 literals or more (`Pre::from_alternation_literals`: Aho-Corasick
is the whole search). It builds no NFA, so `nfa_size_limit` is not checked (D-026).
`Core` holds a forward NFA, a PikeVM and, since P17.5, a lazy DFA (`Hybrid.Regex`, built from `Core`'s
own forward and reverse NFAs with the configuration of `wrappers.rs:558-587`, or `none` when it
does not build, `:588-612`). A search tries the lazy DFA first and, when it quits or gives up
(`RetryFailError`), runs the PikeVM, the search that cannot fail, on the original input and the
cache the lazy DFA left (`strategy.rs:706-861`). Its matches are leftmost-first.
The PikeVM and the lazy DFA get `Core`'s prefilter, built from the prefix literals when `autoPrefilter` is
on and the regex is not always anchored at the start.
Rust differs from that in one known way (TESTING.md "Known divergences"): `ReverseSuffix`
can return other match bounds (D-022). `Core::new` builds the reverse NFA as Rust does
(`strategy.rs:493-520`), so its size limit applies; the lazy DFA's reverse half uses it (D-024).

Deliberate differences from Rust:
- `RegexInfo` and `Cache` belong to `meta/regex.rs`, which imports this module; Lean modules
  cannot import each other, so they are defined here, before `Core`. `alternationLiterals`
  (`meta/literal.rs`) reads a `RegexInfo`, so it is here too, before `Pre`. Where Rust has
  an `unreachable` macro for an alternate that is not a literal or a concatenation of literals (the
  property `is_alternation_literal` excludes it), the port returns none.
- `Strategy` is not a trait but an inductive with a constructor for each of `Pre` and
  `Core`, and its methods match on it. `Pre` is not generic over its prefilter: it holds a
  `Prefilter.Choice` (`Util/Prefilter.lean`). Not ported: `ReverseAnchored`, `ReverseSuffix`,
  `ReverseInner` (D-006), a
  prefilter given in the configuration (`Config::prefilter`; ripgrep sets none); in `Core`,
  the dense DFA (`wrappers::DFA`, D-031: the lazy DFA also serves the regexes rg gives a dense
  one, `Core::new` does not skip it, `strategy.rs:526-531`), one-pass and backtracker wrappers,
  so `try_search_mayfail` is the lazy DFA or nothing, and `try_which_overlapping_matches`.
- Above the byte budget of `Choice.fromRabinKarp` (1,048,576 needle bytes) `Pre.fromAlternationLiterals` gives
  none (P18.6i2, A-39): the pattern is `Core` where rg's is Aho-Corasick, because the rolling scan, the only
  searcher the builder has there, is many times slower than the regex engine as the whole search.
- `Pre`'s cache is `Core`'s with a default (empty) PikeVM cache, Rust's `PikeVMCache::none()`.
- `Cache` holds the PikeVM's cache, the captures `search_nofail` uses and the lazy DFA's cache
  (`hybrid`, Rust's `HybridCache`, `none` when no lazy DFA was built); searches run in
  `StateM Cache`. `search_slots` returns the slots filled (as `PikeVM.searchSlots`).
  `Cache.nofail` is not Rust's: it counts the searches that ran on the PikeVM (the `*_nofail`
  searches), so a test can see that a lazy DFA failure was retried (P17.5). The lazy DFA's cache
  is taken out of the `Cache` while a search runs (`withHybrid`), so it has one owner and its
  tables are never copied (D-031, PR-12).
- `searchHalfNofail` is the PikeVM's half search (`PikeVM.searchHalf`), where Rust runs the whole
  search and drops the start (PLAN.md P20.15, DECISIONS.md PR-31): the same end and pattern (suite
  `regex-spec`, check `searchHalfNofail`), and a proof about it needs no capture slots.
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
  if input.end < min input.haystackEnd input.haystack.size && self.isAlwaysAnchoredEnd then return true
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
  /-- Rust's `HybridCache`: `none` when the regex has no lazy DFA (and for `Pre`). -/
  hybrid : Option Hybrid.Regex.Cache := none
  /-- Searches that ran on the PikeVM (test observation; not in Rust). -/
  nofail : Nat := 0
  deriving Inhabited

/-- `wrappers::PikeVMEngine::new`: a PikeVM with the regex's match kind. -/
def pikevmEngineNew (info : RegexInfo) (pre : Option Prefilter) (nfa : NFA) :
    Except BuildError PikeVM :=
  (PikeVM.Builder.new.configure { matchKind := some info.config.matchKind, pre := some pre }
    |>.buildFromNfa nfa).mapError .nfa

/-- `HybridEngine::new` (`wrappers.rs:547-624`): the lazy DFA of the forward and reverse NFAs, or
`none` when `hybrid` is off or either does not build (`insufficientCacheCapacity` is the one
that can happen: the capacity check is not skipped). The forward DFA has the regex's match kind,
`Core`'s prefilter, a start state for each pattern, the byte classes as configured, the
heuristic Unicode word boundary, start states specialised when there is a prefilter, the cache
capacity of the configuration, and gives up when the cache has been cleared 3 times and a clear
gets under 10 bytes per state. The reverse DFA is the same with `MatchKind.all`, no prefilter and
start states not specialised. -/
def hybridEngineNew (info : RegexInfo) (pre : Option Prefilter) (nfa nfarev : NFA) :
    Option Hybrid.Regex :=
  if !info.config.hybrid then none else
  let cfg : Hybrid.Config := {
    matchKind := some info.config.matchKind, pre := some pre,
    startsForEachPattern := some true, byteClasses := some info.config.byteClasses,
    unicodeWordBoundary := some true, specializeStartStates := some pre.isSome,
    cacheCapacity := some info.config.hybridCacheCapacity, skipCacheCapacityCheck := some false,
    minimumCacheClearCount := some (some 3), minimumBytesPerState := some (some 10) }
  let revCfg := { cfg with matchKind := some .all, pre := some none, specializeStartStates := some false }
  match (Hybrid.Builder.new.configure cfg).buildFromNfa nfa,
        (Hybrid.Builder.new.configure revCfg).buildFromNfa nfarev with
  | .ok forward, .ok reverse => some { forward, reverse }
  | _, _ => none

/-- The strategy that runs a regex engine on the NFA: the lazy DFA when there is one, then the
PikeVM. -/
structure Core where
  info : RegexInfo
  pre : Option Prefilter
  nfa : NFA
  /-- For the lazy DFA; `none` when `hybrid` and `dfa` are both off. -/
  nfarev : Option NFA
  pikevm : PikeVM
  /-- `wrappers::Hybrid`. -/
  hybrid : Option Hybrid.Regex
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
  -- The dense DFA is not ported (D-031), so the lazy DFA is built whenever `hybrid` is on.
  let hybrid := nfarev.bind fun nfarev => hybridEngineNew info pre nfa nfarev
  return { info, pre, nfa, nfarev, pikevm, hybrid }

-- The PikeVM's cache and the captures are taken out of the state while the PikeVM runs, so each
-- has one owner and the PikeVM's arrays are written in place. (Holding the `Cache` across the call, as
-- this file did through P17.6b, shared them and copied them once per search: P17.5 measured
-- about 7 of the 22 allocations of a short PikeVM search.)

/-- The search no DFA can fail: the overall match, through all of `capmatches`' slots. -/
def searchNofail (self : Core) (input : Input) : StateM Cache (Option Match) := do
  let (caps, pc) ← modifyGet fun c =>
    ((c.capmatches, c.pikevm), { c with capmatches := default, pikevm := default })
  -- `caps` is taken apart, so that its slots have one owner while the PikeVM writes them.
  let ⟨groupInfo, _, slots⟩ := caps
  let ((pid, slots), pc) := (self.pikevm.searchSlots input slots).run pc
  let caps : Captures := { groupInfo, pid, slots }
  modify fun c => { c with capmatches := caps, pikevm := pc, nofail := c.nofail + 1 }
  return caps.getMatch

/-- `search_half_nofail`: the PikeVM's half search (Rust runs the whole search and drops the
start; the end and the pattern are the same, PLAN.md P20.15). -/
def searchHalfNofail (self : Core) (input : Input) : StateM Cache (Option HalfMatch) := do
  let pc ← modifyGet fun c => (c.pikevm, { c with pikevm := default })
  let (r, pc) := (self.pikevm.searchHalf input).run pc
  modify fun c => { c with pikevm := pc, nofail := c.nofail + 1 }
  return r

def searchSlotsNofail (self : Core) (input : Input) (slots : Array (Option Nat)) :
    StateM Cache (Option PatternID × Array (Option Nat)) := do
  let pc ← modifyGet fun c => (c.pikevm, { c with pikevm := default })
  let (r, pc) := (self.pikevm.searchSlots input slots).run pc
  modify fun c => { c with pikevm := pc, nofail := c.nofail + 1 }
  return r

def isMatchNofail (self : Core) (input : Input) : StateM Cache Bool := do
  let pc ← modifyGet fun c => (c.pikevm, { c with pikevm := default })
  let (r, pc) := (self.pikevm.isMatch input).run pc
  modify fun c => { c with pikevm := pc, nofail := c.nofail + 1 }
  return r

/-- Run a lazy DFA search on the cache's `hybrid`. The lazy DFA's cache is taken out of the
`Cache` for the duration, so it has one owner while its tables are written (a copy of a
transition table per search would cost more than the search), and put back whatever the result:
a quit or a give-up returns the cache with what the search built, as Rust's `&mut` does. The
error is Rust's `From<MatchError> for RetryFailError`. -/
def withHybrid (act : Hybrid.Regex.M MatchError α) : StateM Cache (Except RetryFailError α) := do
  let hc ← modifyGet fun c => (c.hybrid, { c with hybrid := none })
  let hc := match hc with
    | some hc => hc
    | none => panic! "no lazy DFA cache" -- unreachable: Rust's `unwrap`; a cache comes from `createCache` of this regex
  let (r, hc) := Hybrid.Regex.M.runOn act hc
  modify fun c => { c with hybrid := some hc }
  return r.mapError RetryFailError.ofMatchError

/-- `try_search_mayfail`: `none` without a lazy DFA; else its search, which can fail. -/
def trySearchMayfail (self : Core) (input : Input) :
    StateM Cache (Option (Except RetryFailError (Option Match))) := do
  let some h := self.hybrid | return none
  return some (← withHybrid (h.trySearch input))

def isCaptureSearchNeeded (self : Core) (slotsLen : Nat) : Bool :=
  slotsLen > self.nfa.groupInfo.implicitSlotLen

/-! ### The strategy's methods -/

def groupInfo (self : Core) : GroupInfo := self.nfa.groupInfo

def isAccelerated (self : Core) : Bool := self.pre.any (·.isFast)

def createCache (self : Core) : Cache :=
  { capmatches := Captures.all self.groupInfo, pikevm := self.pikevm.createCache,
    hybrid := self.hybrid.map (·.createCache) }

def resetCache (self : Core) (cache : Cache) : Cache :=
  let hybrid := match self.hybrid, cache.hybrid with
    | some h, some hc => some (h.resetCache hc)
    | some _, none => panic! "no lazy DFA cache" -- unreachable: Rust's `unwrap`; a cache comes from `createCache` of this regex
    | none, hc => hc
  { cache with pikevm := self.pikevm.resetCache cache.pikevm, hybrid }

/-- `search` (`strategy.rs:706`): the lazy DFA, and on a quit or a give-up the PikeVM on the
original input. -/
def search (self : Core) (input : Input) : StateM Cache (Option Match) := do
  let some h := self.hybrid | self.searchNofail input
  match ← withHybrid (h.trySearch input) with
  | .ok m => return m
  | .error _ => self.searchNofail input

/-- `search_half` (`:733`): the forward lazy DFA alone (no reverse scan), then as `search`. -/
def searchHalf (self : Core) (input : Input) : StateM Cache (Option HalfMatch) := do
  let some h := self.hybrid | self.searchHalfNofail input
  match ← withHybrid (Hybrid.Regex.onForward (h.forward.trySearchFwd input)) with
  | .ok m => return m
  | .error _ => self.searchHalfNofail input

/-- `is_match` (`:765`): the forward lazy DFA alone. -/
def isMatch (self : Core) (input : Input) : StateM Cache Bool := do
  let some h := self.hybrid | self.isMatchNofail input
  match ← withHybrid (Hybrid.Regex.onForward (h.forward.trySearchFwd input)) with
  | .ok m => return m.isSome
  | .error _ => self.isMatchNofail input

/-- `search_slots` (`:796-861`). Without explicit groups asked for, a plain search. Otherwise the
lazy DFA, when there is one, finds the match; no match, then none. A failure or no lazy DFA runs
the capture search on the original input. After a match, the capture search runs on a copy of the
input (same bytes, same window origin) whose span is the match, anchored to the match's pattern. -/
def searchSlots (self : Core) (input : Input) (slots : Array (Option Nat)) :
    StateM Cache (Option PatternID × Array (Option Nat)) := do
  if !self.isCaptureSearchNeeded slots.size then
    let some m ← self.search input | return (none, slots)
    return (some m.pattern, copyMatchToSlots m slots)
  -- (The one-pass DFA is not ported: no early `search_slots_nofail` for it.)
  match ← self.trySearchMayfail input with
  | none | some (.error _) => self.searchSlotsNofail input slots
  | some (.ok none) => return (none, slots)
  | some (.ok (some m)) =>
    -- (A copy of the input with its span and anchoring changed: the bytes and the window origin stay.)
    let input := { input with span := ⟨m.start, m.end⟩, anchored := .pattern m.pattern }
    let (pid, slots) ← self.searchSlotsNofail input slots
    if pid.isNone then
      panic! "should find a match" -- unreachable: Rust's `expect`; the PikeVM finds the lazy DFA's match on its span
    return (pid, slots)

end Core

/-- `alternation_literals` (`meta/literal.rs`): the literals of a regex that is a plain
alternation of at least 3,000 of them (one pattern, no look-around, no capture group,
leftmost-first). Below that the lazy DFA is expected to be faster than Aho-Corasick. -/
def alternationLiterals (info : RegexInfo) (hirs : Array RegexSyntax.Hir) :
    Option (Array ByteArray) := do
  guard (hirs.size == 1)
  guard info.props[0]!.lookSet.isEmpty
  guard (info.props[0]!.explicitCapturesLen == 0)
  guard info.props[0]!.isAlternationLiteral
  guard (info.config.matchKind == .leftmostFirst)
  -- One literal isn't worth it.
  let .alternation alts := hirs[0]!.kind | none
  guard (alts.size ≥ 3000)
  let lits ← alts.mapM fun alt =>
    match alt.kind with
    | .literal lit => some lit.bytes
    | .concat exprs => exprs.foldlM (init := ByteArray.empty) fun acc e =>
        match e.kind with
        | .literal lit => some (acc ++ lit.bytes)
        | _ => none
    | _ => none
  return lits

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

/-- A `Pre` over `choice` when it is Aho-Corasick, and none when it is anything else (P18.6i2, A-39;
no Rust counterpart). `Choice.fromRabinKarp` returns the rolling scan above its byte budget, and as the
whole search of a pattern the rolling scan is many times slower than the regex engine the pattern gets
without this strategy. -/
def ofAhoCorasick (choice : Prefilter.Choice) : Option Pre :=
  match choice with
  | .ahoCorasick .. => some (new choice)
  | _ => none

/-- `Pre::from_alternation_literals`: Aho-Corasick as the whole strategy, for a plain
alternation of 3,000 literals or more. None above the byte budget of `Choice.fromRabinKarp`
(P18.6i2): `strategyNew` then goes on as it did before P18.6i. -/
def fromAlternationLiterals (info : RegexInfo) (hirs : Array RegexSyntax.Hir) : Option Pre := do
  let lits ← alternationLiterals info hirs
  let rk ← AhoCorasick.Packed.RabinKarp.new lits
  ofAhoCorasick (Prefilter.Choice.fromRabinKarp rk)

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

/-- `strategy::new`: `Pre` when the prefix literals are the whole regex or the regex is a large
alternation of literals, else `Core` with a prefilter from the prefix literals when one applies
(no reverse strategy, D-006). -/
def strategyNew (info : RegexInfo) (hirs : Array RegexSyntax.Hir) : Except BuildError Strategy := do
  let pre ← if info.isAlwaysAnchoredStart then pure none
    else if info.config.autoPrefilter then
      let kind := info.config.matchKind
      let prefixes := Prefilter.prefixes kind hirs
      if let some p := Pre.fromPrefixes info prefixes then return .pre p
      if let some p := Pre.fromAlternationLiterals info hirs then return .pre p
      pure (prefixes.literals.bind fun lits => Prefilter.new kind (Prefilter.needles lits))
    else pure none
  return .core (← Core.new info pre hirs)

end Leangrep.RegexAutomata.Meta
