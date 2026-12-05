import CODE.Leangrep.GrepRegex.Config
import CODE.Leangrep.GrepRegex.Literal
import CODE.Leangrep.Matcher

/-!
Port of `ripgrep/crates/regex/src/matcher.rs`: `RegexMatcherBuilder`, `RegexMatcher` and
`RegexCaptures`, with the `Matcher` and `Captures` instances.

Deliberate differences from Rust:
- The builder's setters that only assign one field of `Config` are not ported: set the field
  (`{ b with config.word := true }`). `line_terminator` (it wraps the byte) and `crlf` (it sets
  two fields) are ported.
- `try_find_iter` is not overridden: Rust's override is only faster (`Matcher.lean` header).
- The `log::trace!` call is dropped.
- `findWindow` and `findCandidateLineWindow` (not Rust's: `Matcher.lean` header) search with
  `Input.haystackStart`, so look-around sees the window's start as the haystack's.
- The cache (P17.6a, PR-12, A-22; Lean-specific, `Matcher.lean` header): Rust's `meta::Regex`
  keeps a pool of caches and each search takes one. Here `RegexCache` holds a `Meta.Cache` for
  `regex` and one for `fastLineRegex` when there is one, each from the regex's `createCache`, and
  the instance calls the `*With` searches (`searchWith`, `searchHalfWith`,
  `searchCapturesWith`) on them: the candidate-line search uses the fast-line regex's cache, the
  confirming searches the main regex's. The cache belongs to the matcher that made it.
- `scanCandidateLines` (PLAN.md Phase 21, step 2, P21.5; not Rust's: `Matcher.lean` header) is
  overridden where no fast-line regex confirms the lines: the `Pre` strategy's lines are the
  prefilter's (`preLines`), and the lazy DFA's are searched on its forward cache, taken out of the
  `RegexCache` once for the call, by the read-only loops of `Hybrid/Search.lean` (`coreLines`).
  `LeangrepProofs/GrepRegex/ScanLines.lean` proves the override equal to the default body, the
  cache included. `window`, `candidateLine` and `input` are no longer `private`: the proofs name them.
- `foldMatchesTo` (PLAN.md Phase 21, step 3, P21.12; not Rust's: `Matcher.lean` header) is overridden
  for the `Pre` strategy: the prefilter is called directly, one call a match (`preMatches`), on the buffer
  up to the end, without the default's copy: a prefilter reads only the span it is given when `preLocal`
  holds (`find_cut` in `LeangrepProofs/GrepRegex/FoldMatches.lean`), and the copy stays when it does not (two
  malformed choices that would read past the end). That file proves the override equal to the default body,
  the cache included.
  For the `Core` strategy with a lazy DFA, its cache is taken out of the `Meta.Cache` once for the line,
  the lazy DFA searched directly for each match and the PikeVM on a quit or a give-up (`coreMatches`, on the
  default's copy; PLAN.md P21.18).
-/
namespace Leangrep.GrepRegex

open Leangrep.Matcher (ByteSet LineTerminator Match NoError)
open Leangrep.RegexAutomata (Input PatternID)

/-- An implementation of `Matcher` on the `meta` regex. -/
structure RegexMatcher where
  /-- The configuration, with the line terminator the configured HIR supports. -/
  config : Config
  regex : RegexAutomata.Meta.Regex
  /-- A regex for inner literals that finds candidate lines (`literal.rs`), if any. -/
  fastLineRegex : Option RegexAutomata.Meta.Regex
  /-- Bytes that never appear in a match. -/
  nonMatchingBytes : ByteSet
  deriving Inhabited

/-- What `RegexMatcher`'s searches keep between calls: a `Meta.Cache` for `regex`, and one for
`fastLineRegex` when the matcher has one. Each belongs to its own regex: do not swap them. -/
structure RegexCache where
  regex : RegexAutomata.Meta.Cache
  fastLine : Option RegexAutomata.Meta.Cache

/-- The capture groups of a match; group 0 is the overall match. -/
structure RegexCaptures where
  caps : RegexAutomata.Util.Captures

/-- A builder of `RegexMatcher`s. -/
structure RegexMatcherBuilder where
  config : Config := {}

namespace RegexMatcherBuilder

def new : RegexMatcherBuilder := {}

/-- `build_many`: a matcher for the alternation of the patterns. -/
def buildMany (self : RegexMatcherBuilder) (patterns : Array String) :
    Except Error RegexMatcher := do
  let mut chir ← self.config.buildMany patterns
  -- `whole_line` is a strict subset of `word`.
  if chir.config.wholeLine then chir := chir.intoWholeLine
  else if chir.config.word then chir := chir.intoWord
  let regex ← chir.toRegex
  let nonMatchingBytes := chir.nonMatchingBytes
  -- With a line terminator, a regex for the inner literals finds candidate lines, which the
  -- searcher confirms with `regex` (for `\w+foo\w+`, look for `foo`).
  let fastLineRegex ← (InnerLiterals.new chir regex).oneRegex
  -- The configured HIR may not support the line terminator.
  let config := { self.config with lineTerminator := chir.lineTerminator }
  return { config, regex, fastLineRegex, nonMatchingBytes }

def build (self : RegexMatcherBuilder) (pattern : String) : Except Error RegexMatcher :=
  self.buildMany #[pattern]

/-- `build_literals`: the same as `build_many` (as in Rust). -/
def buildLiterals (self : RegexMatcherBuilder) (literals : Array String) :
    Except Error RegexMatcher :=
  self.buildMany literals

/-- `line_terminator`: a one-byte line terminator, or none. -/
def lineTerminator (self : RegexMatcherBuilder) (lineTerm : Option UInt8) : RegexMatcherBuilder :=
  { self with config.lineTerminator := lineTerm.map .byte }

/-- `crlf`: the line terminator is `\r\n` (or none when off), and `^`/`$` use CRLF mode. -/
def crlf (self : RegexMatcherBuilder) (yes : Bool) : RegexMatcherBuilder :=
  { self with config.lineTerminator := if yes then some .crlf else none, config.crlf := yes }

end RegexMatcherBuilder

namespace RegexMatcher

def new (pattern : String) : Except Error RegexMatcher := RegexMatcherBuilder.new.build pattern

/-- `new_line_matcher`: with the line terminator `\n`. -/
def newLineMatcher (pattern : String) : Except Error RegexMatcher :=
  (RegexMatcherBuilder.new.lineTerminator (some '\n'.toUInt8)).build pattern

def input (haystack : ByteArray) (pos : Nat) : Input := (Input.new haystack).setRange pos

/-- The search of `haystack[start..]` as a haystack of its own, with offsets in `haystack`. -/
def window (haystack : ByteArray) (start : Nat) : Input :=
  { (Input.new haystack).setRange start with haystackStart := start }

/-- Run a search of `regex` on the cache's main half, and give the cache back with the
result. The cache is taken apart first, so the `Meta.Cache` has one owner while it runs
(P12.3's lesson: a `{ cache with .. }` would copy it). -/
@[inline] private def onRegex {α : Type} (cache : RegexCache)
    (f : RegexAutomata.Meta.Cache → α × RegexAutomata.Meta.Cache) : α × RegexCache :=
  match cache with
  | { regex, fastLine } => let (a, regex) := f regex; (a, { regex, fastLine })

/-- `findCandidateLine`'s search on `input`: with a `fastLineRegex`, its cache decides and the
line is only a candidate; without, the main regex's cache confirms. -/
def candidateLine (m : RegexMatcher) (input : Input) (cache : RegexCache) :
    Option Matcher.LineMatchKind × RegexCache :=
  match m.fastLineRegex, cache with
  | some re, { regex, fastLine } =>
    -- `cache` comes from `newCache`, so it has one; a foreign cache gets a new one.
    let (r, fl) := (re.searchHalfWith input).run (fastLine.getD re.createCache)
    (r.map (.candidate ·.offset), { regex, fastLine := some fl })
  | none, _ =>
    onRegex cache fun c =>
      let (r, c) := (m.regex.searchHalfWith input).run c
      (r.map (.confirmed ·.offset), c)

/-! ### `scanCandidateLines` (PLAN.md Phase 21, step 2, P21.5) -/

open RegexAutomata (Input) in
/-- `info.isImpossible (window hay pos)`, for `pos ≤ hay.size`: the window starts at its own
haystack's start and ends at the haystack's end, so only the lengths are left. -/
@[inline] def impossibleAt (info : RegexAutomata.Meta.RegexInfo) (size pos : Nat) : Bool :=
  match info.propsUnion.minimumLen with
  | none => false
  | some minlen =>
    if size - pos < minlen then true
    else if info.isAlwaysAnchoredStart && info.isAlwaysAnchoredEnd then
      match info.propsUnion.maximumLen with
      | none => false
      | some maxlen => size - pos > maxlen
    else false

/-- The `Pre` strategy without a fast-line regex: each line's search is the prefilter's, pure.
The offset is the end of `Pre.search`'s match: the span's end, read through `Match.new` only for a
span that is not one (no prefilter answers one), so that the answer is the default's for every
`Choice`. -/
@[specialize] def preLines {σ : Type} (pre : RegexAutomata.Util.Prefilter.Choice) (info : RegexAutomata.Meta.RegexInfo)
    (hay : ByteArray) (step : σ → Nat → σ × Option Nat) : Nat → Nat → σ → σ × Option Nat
  | 0, _, s => (s, none)
  | fuel + 1, pos, s =>
    if pos ≥ hay.size || impossibleAt info hay.size pos then (s, none) else
    match pre.find hay ⟨pos, hay.size⟩ with
    | none => (s, none)
    | some sp =>
      let offset := if sp.start ≤ sp.end then sp.end
        else (RegexAutomata.Match.new RegexAutomata.PatternID.ZERO sp).end
      match step s offset with
      | (s, some next) => preLines pre info hay step fuel next s
      | (s, none) => (s, none)

open RegexAutomata RegexAutomata.Hybrid RegexAutomata.Hybrid.Search in
/-- The main regex's lazy DFA without a fast-line regex: the forward cache stays out of the
`RegexCache` from line to line, each line is searched by the read-only loops, and their counters
are summed (`acc`, `searched`) and written once (`addSearched`) before the cache goes back or is
written. A stop resumes the search where it stopped (`resumeFwd`) and an error falls back to the
PikeVM, as `Core.searchHalf` does. `inputF` is one `Input` for every line, the whole haystack with
`haystackStart = 0`: the read-only loops read of it only the haystack, its end and the anchored
mode once they are past the line's start (`fwdLoopRO_input`), so a prefilter's first candidate
outside `[pos, hay.size]` (no prefilter answers one) sends the line to `findFwdImp` itself. -/
@[specialize] def coreLines {σ : Type} (core : Meta.Core) (info : Meta.RegexInfo) (dfa : Hybrid.DFA)
    (pre : Option Util.Prefilter) (univ : Bool) (inputF : Input) (hay : ByteArray)
    (step : σ → Nat → σ × Option Nat) (capmatches : Util.Captures) (pikevm : Nfa.Thompson.PikeVM.Cache)
    (reverse : Hybrid.Cache) (nofail : Nat) (fastLine : Option Meta.Cache) :
    Nat → Nat → Hybrid.Cache → Nat → Bool → σ → RegexCache × (σ × Option Nat)
  | 0, _, forward, acc, searched, s =>
    let forward := if searched then addSearched forward acc else forward
    ({ regex := { capmatches, pikevm, hybrid := some { forward, reverse }, nofail }, fastLine }, (s, none))
  | fuel + 1, pos, forward, acc, searched, s =>
    let finish (forward : Hybrid.Cache) (acc : Nat) (searched : Bool) (s : σ) : RegexCache × (σ × Option Nat) :=
      let forward := if searched then addSearched forward acc else forward
      ({ regex := { capmatches, pikevm, hybrid := some { forward, reverse }, nofail }, fastLine }, (s, none))
    -- The step on a match at `off`, then the next line. The three places that find a match call the
    -- step only through `found` (P21.10): at one call site the compiler inlines the step, and
    -- builds neither its pair nor its `some`.
    let found (capmatches : Util.Captures) (pikevm : Nfa.Thompson.PikeVM.Cache) (reverse : Hybrid.Cache) (nofail : Nat)
        (forward : Hybrid.Cache) (acc : Nat) (searched : Bool) (s : σ) (off : Nat) : RegexCache × (σ × Option Nat) :=
      match step s off with
      | (s, some next) =>
        coreLines core info dfa pre univ inputF hay step capmatches pikevm reverse nofail fastLine fuel next
          forward acc searched s
      | (s, none) =>
        let forward := if searched then addSearched forward acc else forward
        ({ regex := { capmatches, pikevm, hybrid := some { forward, reverse }, nofail }, fastLine }, (s, none))
    if pos ≥ hay.size || impossibleAt info hay.size pos then finish forward acc searched s else
    let slow (forward : Hybrid.Cache) (acc : Nat) (searched : Bool) (s : σ)
        (act : LazyM MatchError (Option HalfMatch)) : RegexCache × (σ × Option Nat) :=
      let forward := if searched then addSearched forward acc else forward
      let w := RegexMatcher.window hay pos
      match act.runOn forward with
      | (.ok none, forward) => finish forward 0 false s
      | (.ok (some hm), forward) => found capmatches pikevm reverse nofail forward 0 false s hm.offset
      | (.error _, forward) =>
        let mc : Meta.Cache := { capmatches, pikevm, hybrid := some { forward, reverse }, nofail }
        let (r, mc) := (core.searchHalfNofail w).run mc
        match mc with
        | { capmatches, pikevm, hybrid := some { forward, reverse }, nofail } =>
          match r with
          | none =>
            ({ regex := { capmatches, pikevm, hybrid := some { forward, reverse }, nofail }, fastLine }, (s, none))
          | some hm => found capmatches pikevm reverse nofail forward 0 false s hm.offset
        | mc => ({ regex := mc, fastLine }, (s, none)) -- unreachable: `searchHalfNofail` keeps `hybrid`
    let entry : FwdStart := match pre with
      | none =>
        let sid := startStateRO dfa forward { lookBehind := none, anchored := .no }
        if sid.isUnknown then .fresh else .loop pos sid
      | some _ => fwdStartRO dfa forward (RegexMatcher.window hay pos) pre
    match entry with
    | .nothing => finish forward acc searched s
    | .fresh => slow forward acc searched s (findFwdImp dfa (RegexMatcher.window hay pos) pre false)
    | .restart at0 =>
      let w := RegexMatcher.window hay pos
      slow forward acc searched s (do
        let sid ← prefilterRestart dfa w at0
        Cache.searchStart at0
        fwdLoop dfa w pre false univ at0 sid none)
    | .loop at0 sid =>
      if at0 < pos || at0 > hay.size then
        slow forward acc searched s (findFwdImp dfa (RegexMatcher.window hay pos) pre false)
      else
      match fwdLoopRO dfa forward inputF pre false univ at0 sid unknownRO 0 at0 with
      | .done fin _ matAt =>
        let acc := acc + (fin - at0)
        if matAt = 0 then finish forward acc true s else
        found capmatches pikevm reverse nofail forward acc true s (matAt - 1)
      | r =>
        let w := RegexMatcher.window hay pos
        slow forward acc searched s (do
          Cache.searchStart at0
          resumeFwd dfa w pre false univ r)

/-- `scanCandidateLines` for `RegexMatcher`: the two loops above where they apply, else the
default body (a fast-line regex, another strategy, a lazy DFA that skips empty matches in UTF-8
mode, a cache without the lazy DFA's). -/
@[inline] def scanCandidateLinesImpl {σ : Type} (m : RegexMatcher) (hay : ByteArray) (start : Nat)
    (cache : RegexCache) (s : σ) (step : σ → Nat → σ × Option Nat) : RegexCache × Except NoError (σ × Option Nat) :=
  let dflt (cache : RegexCache) := Matcher.scanLines (fun pos cache =>
      let (r, cache) := m.candidateLine (window hay pos) cache
      (cache, (.ok r : Except NoError _))) hay.size step (hay.size + 1) start cache s
  match m.fastLineRegex, m.regex.strat with
  | none, .pre p => (cache, .ok (preLines p.pre m.regex.info hay step (hay.size + 1) start s))
  | none, .core c =>
    match c.hybrid, cache with
    | some h, { regex := { capmatches, pikevm, hybrid := some { forward, reverse }, nofail }, fastLine } =>
      let dfa := h.forward
      if dfa.nfa.hasEmpty && dfa.nfa.isUtf8 then
        dflt { regex := { capmatches, pikevm, hybrid := some { forward, reverse }, nofail }, fastLine }
      else
        let (cache, r) := coreLines c m.regex.info dfa dfa.config.getPrefilter dfa.nfa.lookSetPrefixAny.isEmpty
          (Input.new hay) hay step capmatches pikevm reverse nofail fastLine (hay.size + 1) start forward 0 false s
        (cache, .ok r)
    | _, cache => dflt cache
  | _, _ => dflt cache

/-! ### `foldMatchesTo` (PLAN.md Phase 21, step 3, P21.12) -/

/-- Whether the prefilter reads only the span it is given, so that its search of `haystack` up to an
end answers what its search of the copy cut there answers (`find_cut`). False only for a memmem finder
whose Two-Way critical position is not inside its needle, and for a Rabin-Karp skip table whose offset is
not below the hash length or a haystack of `USize.size` bytes or more: those would read past the end.
`Skip.new` builds no such table (`Skip.new_wf`, `SkipWF.k_lt`); that `Finder.new` builds no such finder is
checked by suite `printer-util`, not proved. Constant time. -/
def preLocal (c : RegexAutomata.Util.Prefilter.Choice) (haystack : ByteArray) : Bool :=
  match c with
  | .memmem f =>
    match f.kind with
    | .twoWay tw _ => tw.criticalPos < f.needle.size
    | _ => true
  | .rabinKarp rk (some s) => s.k < rk.hashLen && haystack.usize.toNat == haystack.size
  | _ => true

-- ponytail: a malformed memmem finder or skip table keeps the copy (`preLocal`); a proof that `Finder.new`'s
-- critical position is inside its needle (with `Skip.new_wf`) would let the override drop the test and the copy.

/-- `isImpossible` of the search of `haystack[..stop]` from `pos`, unanchored. -/
@[inline] def impossibleTo (info : RegexAutomata.Meta.RegexInfo) (pos stop : Nat) : Bool :=
  if pos > 0 && info.isAlwaysAnchoredStart then true else
  match info.propsUnion.minimumLen with
  | none => false
  | some minlen =>
    if stop - pos < minlen then true
    else if info.isAlwaysAnchoredStart && info.isAlwaysAnchoredEnd then
      match info.propsUnion.maximumLen with
      | none => false
      | some maxlen => stop - pos > maxlen
    else false

/-- The `Pre` strategy's matches in `hay[..stop]` from `lastEnd`: `Matcher.foldLoop`'s loop with the
prefilter's search, on the buffer itself. -/
@[specialize] def preMatches {σ : Type} (pre : RegexAutomata.Util.Prefilter.Choice)
    (info : RegexAutomata.Meta.RegexInfo) (hay : ByteArray) (stop : Nat) (step : σ → Match → σ × Bool) :
    Nat → Nat → Option Nat → σ → σ
  | 0, _, _, s => s
  | fuel + 1, lastEnd, lastMatch, s =>
    if lastEnd > stop || impossibleTo info lastEnd stop then s else
    match pre.find hay ⟨lastEnd, stop⟩ with
    | none => s
    | some sp =>
      let x := RegexAutomata.Match.new PatternID.ZERO sp
      let m := Match.new x.start x.end
      if m.start == m.end then
        if lastMatch == some m.end then preMatches pre info hay stop step fuel (m.end + 1) lastMatch s
        else match step s m with
          | (s, true) => preMatches pre info hay stop step fuel (m.end + 1) (some m.end) s
          | (s, false) => s
      else match step s m with
        | (s, true) => preMatches pre info hay stop step fuel m.end (some m.end) s
        | (s, false) => s

/-- The `Core` strategy's search of `hay` from `pos` (the default body's `searchWith` of `input hay pos`), on a
`Meta.Cache` split in two: `rest` (its `hybrid` unread) and the lazy DFA's cache `hc`, which the search writes in
place. The lazy DFA first, after `isImpossible` (as `Meta.Regex.searchWith`); on a quit or a give-up the PikeVM on
the same input (as `Meta.Core.search`). -/
@[inline] def coreFind (c : RegexAutomata.Meta.Core) (h : RegexAutomata.Hybrid.Regex)
    (info : RegexAutomata.Meta.RegexInfo) (hay : ByteArray) (pos : Nat) (rest : RegexAutomata.Meta.Cache)
    (hc : RegexAutomata.Hybrid.Regex.Cache) :
    Option RegexAutomata.Match × RegexAutomata.Meta.Cache × RegexAutomata.Hybrid.Regex.Cache :=
  let input : Input := { haystack := hay, span := ⟨pos, hay.size⟩, anchored := .no, earliest := false }
  if info.isImpossible input then (none, rest, hc) else
  match RegexAutomata.Hybrid.Regex.M.runOn (h.trySearch input) hc with
  | (.ok r, hc) => (r, rest, hc)
  | (.error _, hc) =>
    let (r, rest) := (c.searchNofail input).run rest
    (r, rest, hc)

/-- The `Core` strategy's matches in `hay` from `lastEnd`, when it has a lazy DFA: `Matcher.foldLoop`'s loop with
`coreFind`'s search, the lazy DFA's cache `hc` held apart from the rest of the `Meta.Cache` for the whole line
instead of taken out and put back for each match. It answers what the default body answers, the cache and the
state included (`LeangrepProofs/GrepRegex/FoldMatches.lean`, `coreMatches_eq`). -/
@[specialize] def coreMatches {σ : Type} (c : RegexAutomata.Meta.Core) (h : RegexAutomata.Hybrid.Regex)
    (info : RegexAutomata.Meta.RegexInfo) (hay : ByteArray) (step : σ → Match → σ × Bool) :
    Nat → Nat → Option Nat → RegexAutomata.Meta.Cache → RegexAutomata.Hybrid.Regex.Cache → σ →
      RegexAutomata.Meta.Cache × RegexAutomata.Hybrid.Regex.Cache × σ
  | 0, _, _, rest, hc, s => (rest, hc, s)
  | fuel + 1, lastEnd, lastMatch, rest, hc, s =>
    if lastEnd > hay.size then (rest, hc, s) else
    match coreFind c h info hay lastEnd rest hc with
    | (none, rest, hc) => (rest, hc, s)
    | (some x, rest, hc) =>
      let m := Match.new x.start x.end
      if m.start == m.end then
        if lastMatch == some m.end then coreMatches c h info hay step fuel (m.end + 1) lastMatch rest hc s
        else match step s m with
          | (s, true) => coreMatches c h info hay step fuel (m.end + 1) (some m.end) rest hc s
          | (s, false) => (rest, hc, s)
      else match step s m with
        | (s, true) => coreMatches c h info hay step fuel m.end (some m.end) rest hc s
        | (s, false) => (rest, hc, s)

/-- `foldMatchesTo` for `RegexMatcher`: for the `Pre` strategy, `preMatches` on the buffer when the prefilter is
`preLocal` (it reads only the span it is given: `find_cut`), and on the default body's copy otherwise; for the
`Core` strategy with a lazy DFA (and a cache that has its half), `coreMatches` on the default body's copy; for
the others, the default body. -/
@[inline] def foldMatchesToImpl {σ : Type} (m : RegexMatcher) (haystack : ByteArray) (pos stop : Nat)
    (cache : RegexCache) (s : σ) (step : σ → Match → σ × Bool) : (RegexCache × Except NoError Unit) × σ :=
  let dflt (_ : Unit) :=
    let hay := Matcher.cutAt haystack stop
    Matcher.foldLoop (fun pos cache =>
      let (r, cache) := RegexMatcher.onRegex cache fun c =>
        (m.regex.searchWith (RegexMatcher.input hay pos)).run c
      (cache, (.ok (r.map fun x => Match.new x.start x.end) : Except NoError _))) hay.size step (hay.size + 2)
      pos none cache s
  match m.regex.strat with
  | .pre p =>
    let stop := min stop haystack.size
    let hay := if preLocal p.pre haystack then haystack else Matcher.cutAt haystack stop
    ((cache, .ok ()), preMatches p.pre m.regex.info hay stop step (stop + 2) pos none s)
  | .core c =>
    match c.hybrid, cache with
    | some h, { regex := { capmatches, pikevm, hybrid := some hc, nofail }, fastLine } =>
      let hay := Matcher.cutAt haystack stop
      let (rest, hc, s) := coreMatches c h m.regex.info hay step (hay.size + 2) pos none
        { capmatches, pikevm, nofail } hc s
      (({ regex := { rest with hybrid := some hc }, fastLine }, .ok ()), s)
    | _, _ => dflt ()

end RegexMatcher

instance : Matcher.Captures RegexCaptures where
  len c := c.caps.groupInfo.allGroupLen
  get c i := (c.caps.getGroup i).map fun s => Match.new s.start s.end

instance : Matcher RegexMatcher RegexCaptures NoError RegexCache where
  newCache m := { regex := m.regex.createCache, fastLine := m.fastLineRegex.map (·.createCache) }
  findAt m haystack pos cache :=
    let (r, cache) := RegexMatcher.onRegex cache fun c =>
      (m.regex.searchWith (RegexMatcher.input haystack pos)).run c
    (cache, .ok (r.map fun x => Match.new x.start x.end))
  newCaptures m := .ok ⟨m.regex.createCaptures⟩
  captureCount m := m.regex.capturesLen
  captureIndex m name := m.regex.groupInfo.toIndex PatternID.ZERO name
  capturesAt m haystack pos caps cache :=
    let (c, cache) := RegexMatcher.onRegex cache fun c =>
      (m.regex.searchCapturesWith (RegexMatcher.input haystack pos) caps.caps).run c
    (cache, .ok (⟨c⟩, c.isMatch))
  shortestMatchAt m haystack pos cache :=
    let (r, cache) := RegexMatcher.onRegex cache fun c =>
      (m.regex.searchHalfWith (RegexMatcher.input haystack pos)).run c
    (cache, .ok (r.map (·.offset)))
  nonMatchingBytes m := some m.nonMatchingBytes
  lineTerminator m := m.config.lineTerminator
  findCandidateLine m haystack cache :=
    let (r, cache) := m.candidateLine (Input.new haystack) cache
    (cache, .ok r)
  findWindow m haystack start cache :=
    let (r, cache) := RegexMatcher.onRegex cache fun c =>
      (m.regex.searchWith (RegexMatcher.window haystack start)).run c
    (cache, .ok (r.map fun x => Match.new x.start x.end))
  findCandidateLineWindow m haystack start cache :=
    let (r, cache) := m.candidateLine (RegexMatcher.window haystack start) cache
    (cache, .ok r)
  scanCandidateLines := RegexMatcher.scanCandidateLinesImpl
  foldMatchesTo := RegexMatcher.foldMatchesToImpl

end Leangrep.GrepRegex
