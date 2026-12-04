import Tests.Harness
import Tests.Golden
import Tests.AutomataHybrid
import Tests.AutomataHybridSearch
import CODE.Leangrep.RegexAutomata.Hybrid.Regex
import CODE.Leangrep.RegexAutomata.Nfa.Thompson.PikeVM

/-!
Suite `automata-hybrid-regex` (PLAN.md P17.4; `lake test -- automata-hybrid` runs it with
`automata-hybrid`): the lazy DFA regex of `Hybrid/Regex.lean`.

- `docTests`: the doc examples of `hybrid/mod.rs` (`:23-63`) and of `hybrid/regex.rs`: the
  `Regex` type (the quit example, which is a `try_search`), `new`, `new_many`, `builder`,
  `reset_cache`, `is_match`, `find`, `find_iter`, `pattern_len`, `build_from_dfas`, `Cache::reset`.
- `builderTests`: what `build_many` makes of the reverse DFA (`MatchKind.all`, no prefilter,
  start states not specialised, a reverse NFA), whatever the forward DFA was given.
- `earlyReturnTests`: the two early returns of `try_search` leave the reverse cache untouched.
- `randomPairs`: 200 fixed-seed (patterns, haystack) pairs, built with no quit bytes and no
  give-up policy, complete with the PikeVM's leftmost-first match sequence.
- `fixtures`: fallible iterations on one cache with the matches before the error, the error and
  the clear counts, as Rust's `Searcher::try_advance` over `Regex::try_search` gives them (the
  expected values are the oracle's, not the port's).
- `regexGolden`: `testdata/golden/hybrid-regex.jsonl` (the oracle's `hybrid` subcommand,
  `scripts/hybrid-regex-corpus.py`; TESTING.md section 3): Rust's answer to every search of a
  chain on one cache, `try_search` and `try_advance` loops, with the bounds, the pattern and the
  clear counts of both lazy DFAs, an ambiguous start in a nonzero window and competing patterns
  among them.
-/
namespace Tests.AutomataHybridRegex
open Leangrep.RegexAutomata
open Leangrep.RegexAutomata.Hybrid
open Leangrep.RegexAutomata.Util.Alphabet (ByteSet)
open Leangrep.RegexAutomata.Nfa.Thompson (PikeVM)
open Tests.AutomataHybrid (hybridBuilder unhex)
open Lean (Json)

abbrev RCache := Hybrid.Regex.Cache

def ofStr (s : String) : Input := Input.new s.toUTF8

/-- A search on a cache: the result and the cache it leaves. -/
def runM (x : Regex.M ε α) (cache : RCache) : Except ε α × RCache := x.runOn cache

def spanOf (m : Match) : Nat × Nat := (m.start, m.end)

def showMatch (m : Match) : String := s!"{m.pattern.asUsize}:{m.start}..{m.end}"

def showErr (e : MatchError) : String :=
  match e.kind with
  | .quit b o => s!"quit {b.toNat} {o}"
  | .gaveUp o => s!"gave_up {o}"
  | .haystackTooLong n => s!"too_long {n}"
  | .unsupportedAnchored m => "unsupported " ++ Tests.AutomataHybridSearch.modeStr m

/-- `find` on a new cache. -/
def findOn (re : Regex) (input : Input) : Except MatchError (Option Match) :=
  (runM (re.find input) (re.createCache)).1

/-- All matches of an iteration on `cache`, up to `limit`, to its end or its error: the matches
before the error, the error, and the cache the iteration leaves, one `FindMatches.next` at a
time (`toArray` would lose the matches before an error). -/
def iterate (re : Regex) (cache : RCache) (input : Input) (limit : Nat := 1000000) :
    Array Match × Option MatchError × RCache := Id.run do
  let mut it := re.findIter input
  let mut cache := cache
  let mut ms := #[]
  while ms.size < limit do
    match (Regex.FindMatches.next it).runOn cache with
    | (.ok none, c) => return (ms, none, c)
    | (.ok (some (m, it')), c) =>
      ms := ms.push m
      it := it'
      cache := c
    | (.error e, c) => return (ms, some e, c)
  return (ms, none, cache)

def mkRe (patterns : Array String) (cfg : Hybrid.Config := {}) : TestM (Option Regex) := do
  match (Regex.builder.dfa' cfg).buildMany patterns with
  | .ok re => return some re
  | .error e => fail s!"build {patterns}" (toString e); return none

/-! ### The doc examples -/

def docTests : TestM Unit := do
  let expectIter (name : String) (re : Option Regex) (hay : String) (want : List (Nat × Nat × Nat)) :
      TestM Unit := do
    let some re := re | return
    let (ms, err, _) := iterate re re.createCache (ofStr hay)
    checkEq s!"doc/{name}" (ms.toList.map fun m => (m.pattern.asUsize, m.start, m.end)) want
    checkEq s!"doc/{name}/no error" (err.map showErr) none
  -- `hybrid/mod.rs:23`: basic regex searching.
  expectIter "mod/basic" (Regex.new "[0-9]{4}-[0-9]{2}-[0-9]{2}").toOption "2018-12-24 2016-10-08"
    [(0, 0, 10), (0, 11, 21)]
  -- `hybrid/mod.rs:41`: several regexes, leftmost-first.
  expectIter "mod/multi" (Regex.newMany #["\\w+", "\\S+"]).toOption "@foo bar" [(1, 0, 4), (0, 5, 8)]
  -- `Regex::new`.
  let some re := (Regex.new "foo[0-9]+bar").toOption | fail "doc/new" "does not build"; return
  checkEq "doc/new" ((findOn re (ofStr "zzzfoo12345barzzz")).toOption.map (·.map showMatch))
    (some (some "0:3..14"))
  -- `Regex::new_many`.
  expectIter "new_many" (Regex.newMany #["[a-z]+", "[0-9]+"]).toOption "abc 1 foo 4567 0 quux"
    [(0, 0, 3), (1, 4, 5), (0, 6, 9), (1, 10, 14), (1, 15, 16), (0, 17, 21)]
  -- `Regex::builder`: UTF-8 off everywhere.
  let b := Regex.builder.syntax { utf8 := false } |>.thompson { utf8 := some false }
  match b.build "foo(?-u:[^b])ar.*" with
  | .error e => fail "doc/builder" (toString e)
  | .ok re =>
    let hay : ByteArray := ⟨#[0xFE, 0x66, 0x6F, 0x6F, 0xFF, 0x61, 0x72, 0x7A, 0x7A, 0xE2, 0x98, 0xFF, 0x0A]⟩
    let got := (findOn re (Input.new hay)).toOption.bind id
    checkEq "doc/builder" (got.map showMatch) (some "0:1..9")
    checkEq "doc/builder/bytes" (got.map fun m => (hay.extract m.start m.end).toList)
      (some [0x66, 0x6F, 0x6F, 0xFF, 0x61, 0x72, 0x7A, 0x7A])
  -- `Regex::reset_cache` and `Cache::reset`: a cache re-purposed for another regex.
  let (some re1, some re2) := ((Regex.new "\\w").toOption, (Regex.new "\\W").toOption)
    | fail "doc/reset" "does not build"; return
  for (name, viaCache) in [("reset_cache", false), ("Cache::reset", true)] do
    let (r1, cache) := runM (re1.find (ofStr "Δ")) re1.createCache
    checkEq s!"doc/{name}/first" (r1.toOption.map (·.map showMatch)) (some (some "0:0..2"))
    let cache := if viaCache then cache.reset re2 else re2.resetCache cache
    let (r2, _) := runM (re2.find (ofStr "☃")) cache
    checkEq s!"doc/{name}/second" (r2.toOption.map (·.map showMatch)) (some (some "0:0..3"))
  -- `Regex::is_match`.
  let isMatch (re : Regex) (hay : String) : Option Bool :=
    (runM (re.isMatch (ofStr hay)) re.createCache).1.toOption
  checkEq "doc/is_match" (isMatch re "foo12345bar", isMatch re "foobar") (some true, some false)
  -- `Regex::find`.
  let some refoo := (Regex.new "foo[0-9]+").toOption | fail "doc/find" "does not build"; return
  checkEq "doc/find" ((findOn refoo (ofStr "zzzfoo12345zzz")).toOption.map (·.map showMatch))
    (some (some "0:3..11"))
  let some reabc := (Regex.new "abc|a").toOption | fail "doc/find" "does not build"; return
  checkEq "doc/find/leftmost-first" ((findOn reabc (ofStr "abc")).toOption.map (·.map showMatch))
    (some (some "0:0..3"))
  -- `Regex::find_iter`.
  expectIter "find_iter" (some refoo) "foo1 foo12 foo123" [(0, 0, 4), (0, 5, 10), (0, 11, 17)]
  -- `Regex::pattern_len`.
  match Regex.newMany #["[a-z]+", "[0-9]+", "\\w+"] with
  | .ok re => checkEq "doc/pattern_len" re.patternLen 3
  | .error e => fail "doc/pattern_len" (toString e)
  -- The `Regex` type's example, a `try_search`: a quit byte stops the search at its offset.
  let quitNl : Hybrid.Config := { quitset := some (ByteSet.empty.add 0x0A) }
  if let some re ← mkRe #["foo\\p{any}+bar"] quitNl then
    let (r, cache) := runM (re.trySearch (ofStr "foo\nbar")) re.createCache
    checkEq "doc/try_search" (r.map (·.map showMatch) |>.toOption, r.toOption.isSome)
      (none, false)
    checkEq "doc/try_search/error" (match r with | .error e => showErr e | .ok _ => "ok") "quit 10 3"
    -- The cache survives the error: it holds the states the search built (Rust's `&mut`).
    let fresh := re.createCache
    check "doc/try_search/cache kept" (cache.forward.states.size > fresh.forward.states.size)
      s!"{cache.forward.states.size} states after the error, {fresh.forward.states.size} in a new cache"
  -- `Builder::build_from_dfas`.
  let fwd := DFA.new "foo[0-9]+"
  let rev := ((Hybrid.Builder.new.configure { matchKind := some .all }).thompson' { reverse := some true }).build "foo[0-9]+"
  match fwd, rev with
  | .ok f, .ok r =>
    let re := Regex.builder.buildFromDfas f r
    checkEq "doc/build_from_dfas" (isMatch re "foo123") (some true)
    checkEq "doc/build_from_dfas/find" ((findOn re (ofStr "xfoo123y")).toOption.map (·.map showMatch))
      (some (some "0:1..7"))
  | _, _ => fail "doc/build_from_dfas" "does not build"

/-! ### What `build_many` makes of the reverse DFA -/

def builderTests : TestM Unit := do
  let cfgFor (name : String) (cfg : Hybrid.Config) : TestM Unit := do
    let some re ← mkRe #["foo", "bar"] cfg | return
    let r := re.reverse.getConfig
    checkEq s!"builder/{name}/reverse kind" r.getMatchKind MatchKind.all
    checkEq s!"builder/{name}/reverse prefilter" r.getPrefilter.isSome false
    checkEq s!"builder/{name}/reverse specialize" r.getSpecializeStartStates false
    checkEq s!"builder/{name}/reverse nfa" (re.reverse.getNfa.isReverse, re.forward.getNfa.isReverse) (true, false)
    -- The rest of the configuration is the forward DFA's.
    let f := re.forward.getConfig
    checkEq s!"builder/{name}/inherited" (r.getStartsForEachPattern, r.getByteClasses, r.getUnicodeWordBoundary,
      r.getCacheCapacity, r.getMinimumCacheClearCount)
      (f.getStartsForEachPattern, f.getByteClasses, f.getUnicodeWordBoundary, f.getCacheCapacity,
        f.getMinimumCacheClearCount)
    checkEq s!"builder/{name}/inherited quit" (re.reverse.quitset.contains 0x0A) (re.forward.quitset.contains 0x0A)
    checkEq s!"builder/{name}/forward kind" f.getMatchKind (cfg.getMatchKind)
    checkEq s!"builder/{name}/forward specialize" f.getSpecializeStartStates cfg.getSpecializeStartStates
    checkEq s!"builder/{name}/forward prefilter" f.getPrefilter.isSome cfg.getPrefilter.isSome
  cfgFor "default" {}
  cfgFor "specialized" { specializeStartStates := some true }
  let pre := Util.Prefilter.new .leftmostFirst #["foo".toUTF8, "bar".toUTF8]
  check "builder/a prefilter exists" pre.isSome "no prefilter for foo, bar"
  cfgFor "prefilter" (Hybrid.Config.new.prefilter pre)
  let everything : Hybrid.Config := {}
  let everything := { everything with startsForEachPattern := some true, byteClasses := some false }
  let everything := { everything with unicodeWordBoundary := some true, specializeStartStates := some true }
  let everything := { everything with cacheCapacity := some 100000, minimumCacheClearCount := some (some 3) }
  let everything := { everything with quitset := some (ByteSet.empty.add 0x0A), matchKind := some .all }
  cfgFor "everything" everything
  -- The prefilter is the forward DFA's alone, and so are the specialised start states.
  if let some re ← mkRe #["foo"] (Hybrid.Config.new.prefilter pre) then
    check "builder/prefilter forward" re.forward.getConfig.getPrefilter.isSome ""
    check "builder/specialize forward" re.forward.getConfig.getSpecializeStartStates ""
    -- A regex from `build_from_dfas` is not configured by the builder: the DFAs are as given.
    let re' := (Regex.builder.dfa' { matchKind := some .all }).buildFromDfas re.forward re.reverse
    checkEq "builder/build_from_dfas as given" (re'.forward.getConfig.getMatchKind, re'.reverse.getConfig.getMatchKind)
      (MatchKind.leftmostFirst, MatchKind.all)

/-! ### The early returns of `try_search` -/

/-- Is the cache as a new one for `dfa` is: no state beyond the sentinels, no transition, no
start state, nothing cleared? -/
def untouched (c : Hybrid.Cache) (dfa : DFA) : Bool :=
  let f := Hybrid.Cache.new dfa
  c.states.size == f.states.size && c.trans.size == f.trans.size && c.starts.all (·.isUnknown) &&
    c.clearCount == 0 && c.bytesSearched == f.bytesSearched

def earlyReturnTests : TestM Unit := do
  let go (name : String) (pattern : String) (hay : String) (mod : Input → Input) (want : Option String)
      (reverseRuns : Bool) (cfg : Hybrid.Config := {}) : TestM Unit := do
    let some re ← mkRe #[pattern] cfg | return
    let (r, cache) := runM (re.trySearch (mod (ofStr hay))) re.createCache
    checkEq s!"early/{name}/result" (r.toOption.map (·.map showMatch)) (some want)
    checkEq s!"early/{name}/reverse cache {if reverseRuns then "used" else "untouched"}"
      (!untouched cache.reverse re.reverse) reverseRuns
    check s!"early/{name}/forward cache used" (!untouched cache.forward re.forward) "the forward search did not run"
  -- An empty match at the start of the search: the reverse DFA is not run.
  go "empty at the start" "a*" "bab" id (some "0:0..0") false
  go "empty at a span start" "a*" "xbab" (·.setRange 1) (some "0:1..1") false
  go "empty, windowed" "(?m)^" "xx\nab" (fun i => { i.setRange 2 with haystackStart := 2 }) (some "0:2..2") false
  -- An anchored search, or an anchored regex: the start is the start of the search.
  go "anchored input" "abc" "abc" (·.setAnchored .yes) (some "0:0..3") false
  go "anchored pattern input" "abc" "abcd" (·.setAnchored (.pattern (PatternID.must 0))) (some "0:0..3") false
    { startsForEachPattern := some true }
  go "anchored regex" "\\Afoo" "foobar" id (some "0:0..3") false
  go "anchored regex, span" "\\Afoo" "xfoobar" (·.setRange 1 7 |> fun i => { i with haystackStart := 1 }) (some "0:1..4") false
  -- Controls: an unanchored search of a match that does not start at the start runs the reverse DFA.
  go "control: unanchored" "abc" "xabc" id (some "0:1..4") true
  go "control: unanchored, empty match later" "a*" "xxa" (·.setRange 0 3) (some "0:0..0") false
  go "control: unanchored with a span start" "abc" "xabc" (·.setRange 1) (some "0:1..4") true
  go "control: span start before the match" "abc" "xxabc" (·.setRange 1) (some "0:2..5") true
  -- `is_match` never runs the reverse DFA either.
  if let some re ← mkRe #["abc"] then
    let (r, cache) := runM (re.isMatch (ofStr "xabc")) re.createCache
    checkEq "early/is_match" (r.toOption) (some true)
    check "early/is_match reverse untouched" (untouched cache.reverse re.reverse) ""

/-! ### 200 fixed-seed pairs against the PikeVM -/

def pick (g : Rng) (xs : Array String) : String × Rng :=
  let (i, g) := g.below xs.size
  (xs[i]!, g)

def atoms : Array String :=
  #["a", "b", "c", "ab", "x", "é", "\\w", "[a-c]", "[^b]", ".", "(?-u)\\b", "(?-u)\\B", "^", "$", "(?m)^", "(?m)$",
    "[aé]", "\\s", " ", "(?i)A", "a|b", "(?:ab|a)", "(?:a|ab)", "\\n", "(?s).", "(?-u:\\w)", "\\z", "\\A", "b|"]

def quants : Array String := #["", "", "", "*", "+", "?", "{2}", "{1,3}", "*?", "+?", "??"]

def genPattern (g : Rng) : String × Rng := Id.run do
  let (n, g) := g.below 4
  let mut g := g
  let mut s := ""
  for _ in [0:n + 1] do
    let (a, g') := pick g atoms
    let (q, g') := pick g' quants
    s := s ++ (if q.isEmpty then a else s!"(?:{a}){q}")
    g := g'
  let (alt, g2) := g.below 5
  if alt == 0 then
    let (a, g3) := pick g2 atoms
    return (s ++ "|" ++ a, g3)
  return (s, g2)

/-- Bytes with multi-byte UTF-8 (`é`), an invalid byte, line terminators and runs. -/
def genHaystack (g : Rng) : ByteArray × Rng := Id.run do
  let parts : Array ByteArray := #["a", "b", "c", "x", " ", "é", "\n", "ab", "aab", "ba", "A"].map (·.toUTF8) |>.push ⟨#[0xFF]⟩
  let (n, g) := g.below 16
  let mut g := g
  let mut hay := ByteArray.empty
  for _ in [0:n] do
    let (i, g') := g.below parts.size
    hay := hay ++ parts[i]!
    g := g'
  return (hay, g)

/-- 200 pairs of patterns and haystack, built by the PikeVM and by a lazy DFA regex with no quit
bytes and no give-up policy (the default configuration), complete with the same match
sequence, and the same first match and `is_match`. -/
def randomPairs : TestM Unit := do
  let mut g : Rng := { state := 0x17B1D5EED }
  let mut pairs := 0
  let mut tries := 0
  let mut multi := 0
  let mut empties := 0
  let mut later := 0
  let mut twoPlus := 0
  let mut noMatch := 0
  let mut nonAscii := 0
  let mut diffs := 0
  while pairs < 200 && tries < 5000 do
    tries := tries + 1
    let (np, g1) := g.below 4
    g := g1
    let np := if np == 0 then 2 else if np == 1 then 3 else 1
    let mut pats := #[]
    for _ in [0:np] do
      let (p, g') := genPattern g
      pats := pats.push p
      g := g'
    let (hay, g') := genHaystack g
    g := g'
    let .ok vm := PikeVM.Builder.new.buildMany pats | continue
    let .ok re := Regex.newMany pats | continue
    pairs := pairs + 1
    let input := Input.new hay
    let want := ((vm.findIter input).toArray.run' vm.createCache)
    let (got, err, _) := iterate re re.createCache input
    if err.isSome then
      fail "hybrid-regex/pairs" s!"{pats} on {repr hay.data}: an error {err.map showErr}"
    if got.map showMatch != want.map showMatch then
      diffs := diffs + 1
      fail "hybrid-regex/pairs" s!"{pats} on {repr hay.data}: PikeVM {want.map showMatch}, lazy DFA {got.map showMatch}"
    else pass
    -- The first match, and `is_match`, on the same cache as the iteration used.
    let first := ((vm.find input).run' vm.createCache).map showMatch
    checkEq s!"hybrid-regex/pairs/find {pats}" ((findOn re input).toOption.map (·.map showMatch)) (some first)
    checkEq s!"hybrid-regex/pairs/is_match {pats}"
      ((runM (re.isMatch input) re.createCache).1.toOption) (some first.isSome)
    if np > 1 then multi := multi + 1
    if got.any (·.isEmpty) then empties := empties + 1
    if got.any (·.pattern.asUsize > 0) then later := later + 1
    if got.size ≥ 2 then twoPlus := twoPlus + 1
    if got.isEmpty then noMatch := noMatch + 1
    if !hay.data.all (· < 0x80) then nonAscii := nonAscii + 1
  IO.println s!"  [randomPairs] {pairs} pairs of {tries} tries: {multi} with several patterns, {empties} with an empty match, {later} where a later pattern matched, {twoPlus} with two or more matches, {noMatch} with none, {nonAscii} on non-ASCII haystacks"
  checkEq "hybrid-regex/pairs/count" pairs 200
  checkEq "hybrid-regex/pairs/differences" diffs 0
  for (k, n, floor) in [("several patterns", multi, 40), ("an empty match", empties, 25), ("a later pattern", later, 15),
      ("two or more matches", twoPlus, 60), ("no match", noMatch, 5), ("non-ASCII haystack", nonAscii, 20)] do
    check s!"hybrid-regex/pairs/covers {k}: {n}, at least {floor}" (n ≥ floor)

/-- The prefilter of the prefix literals, as the suite's `prefilter` test builds it. -/
def preFor (kind : MatchKind) (patterns : Array String) : Option Util.Prefilter := do
  let hirs ← (Util.Syntax.parseMany patterns).toOption
  let lits ← (Util.Prefilter.prefixes kind hirs).literals
  Util.Prefilter.new kind (Util.Prefilter.needles lits)

/-- The regex a `regex` line of the corpus describes, as the oracle's `hybrid_regex` builds it
(the options of `hybridBuilder`, and `pre`): the build result (its error text), and whether a
prefilter was built. The outer error is an option the port does not know. -/
def mkRegexOf (opts : String) (patterns : Array String) : Except String (Except String Regex × Bool) := do
  let optList := (opts.splitOn ",").filter (· != "-")
  let hasPre := optList.contains "pre"
  let rest := optList.filter (· != "pre")
  let (b, _) ← hybridBuilder (if rest.isEmpty then "-" else ",".intercalate rest)
  let kind : MatchKind := if optList.contains "all" then .all else .leftmostFirst
  let pre := if hasPre then preFor kind patterns else none
  -- The setter on the whole configuration, as the oracle does: an explicit `specialize` stays.
  let b := if hasPre then { b with config := b.config.prefilter pre } else b
  let re := ({ dfa := b } : Regex.Builder).buildMany patterns
  return (re.mapError toString, hasPre && pre.isSome)

/-! ### Fallible iterations -/

/-- One fallible iteration: what Rust's `Searcher::try_advance` over `Regex::try_search` gives, as
the oracle printed it (`hybrid-regex.jsonl` has the same lines, so the golden test checks them
again against the live oracle's output). -/
structure Fixture where
  name : String
  /-- Build options of the corpus language, and `pre` for a prefilter from the prefix literals. -/
  opts : String
  patterns : Array String
  hay : ByteArray
  span : Option (Nat × Nat) := none
  /-- The haystack's logical start (the oracle searches the slice from here). -/
  win : Nat := 0
  /-- The matches yielded before the iteration stopped: pattern, start, end. -/
  found : List (Nat × Nat × Nat)
  /-- The error that stopped it, as `showErr` prints it. -/
  error : Option String
  /-- The clear counts of the forward and the reverse lazy DFA cache after it. -/
  clears : Nat × Nat
  /-- The forward DFA alone does not fail where the regex does. -/
  forwardAlone : Option String := none

def abcWords : ByteArray := "qux a bb bar ccc ccc bar ccc".toUTF8

def fixtureList : List Fixture :=
  [ -- A quit byte after one match: `foo` at 0..3 is found, the second search reads `\n` at 7
    -- after the match of 4..7 (the match is delayed by a byte) and stops there.
    { name := "quit after a match", opts := "quit=10", patterns := #["foo"], hay := "foo foo\nfoo".toUTF8,
      found := [(0, 0, 3)], error := some "quit 10 7", clears := (0, 0) },
    -- The same byte before the first match: the first search stops.
    { name := "quit in the first search", opts := "quit=10", patterns := #["foo\\p{any}+bar"],
      hay := "foo\nbar".toUTF8, found := [], error := some "quit 10 3", clears := (0, 0) },
    -- A quit byte only the reverse search reads: the prefilter takes the forward search past
    -- `\n`, and the reverse search, one byte beyond the start of the match, reads it.
    { name := "quit read by the reverse search", opts := "pre,quit=10", patterns := #["foo"],
      hay := "\nxfoo".toUTF8, found := [], error := some "quit 10 0", clears := (0, 0),
      forwardAlone := some "match 0 5" },
    -- ... and one byte further on, it is not read.
    { name := "quit beyond the reverse search", opts := "pre,quit=10", patterns := #["foo"],
      hay := "\nxxfoo".toUTF8, found := [(0, 3, 6)], error := none, clears := (0, 0) },
    -- A give-up in the first search.
    { name := "give-up in the first search", opts := "maxclears=0,cap=0,skipcheck",
      patterns := #["[abc]+x|[abc]+"], hay := "abcabc".toUTF8, found := [], error := some "gave_up 6",
      clears := (0, 0) },
    -- A give-up after a match, no clear allowed.
    { name := "give-up after a match", opts := "cap=0,skipcheck,maxclears=0",
      patterns := #["[abc]+x|[abc]+"], hay := abcWords, found := [(0, 4, 5)], error := some "gave_up 7",
      clears := (0, 0) },
    -- A give-up after a match and a clear (one allowed, the second refused), in both caches.
    { name := "give-up after a clear", opts := "cap=0,skipcheck,maxclears=1", patterns := #["[a-z]+"],
      hay := abcWords, found := [(0, 0, 3)], error := some "gave_up 4", clears := (1, 1) },
    -- Two clears allowed, the third refused: two matches, and clears in both caches.
    { name := "give-up after two clears", opts := "cap=0,skipcheck,maxclears=2",
      patterns := #["[abc]+x|[abc]+"], hay := abcWords, found := [(0, 4, 5), (0, 6, 8)],
      error := some "gave_up 11", clears := (2, 1) },
    -- The reverse search gives up where the forward one finds the match (its offset 0 is the
    -- start of the reverse search's span): the forward DFA alone gives `match 0 7` from Rust.
    { name := "give-up in the reverse search", opts := "cap=783,skipcheck,maxclears=0",
      patterns := #["(ab)+c"], hay := "abababcababab foobarfoo xyzfoobar abababcababab".toUTF8,
      found := [], error := some "gave_up 0", clears := (0, 0), forwardAlone := some "match 0 7" } ]

def fixtures : TestM Unit := do
  for f in fixtureList do
    let mk := mkRegexOf f.opts f.patterns
    let .ok (.ok re, _) := mk | fail s!"fixture/{f.name}" s!"does not build: {repr (mk.map (·.2))}"; continue
    let (lo, hi) := f.span.getD (f.win, f.hay.size)
    let input : Input := { Input.new f.hay with span := ⟨lo, hi⟩, haystackStart := f.win }
    let (ms, err, cache) := iterate re re.createCache input
    checkEq s!"fixture/{f.name}/matches" (ms.toList.map fun m => (m.pattern.asUsize, m.start, m.end)) f.found
    checkEq s!"fixture/{f.name}/error" (err.map showErr) f.error
    checkEq s!"fixture/{f.name}/clears" (cache.forward.clearCount, cache.reverse.clearCount) f.clears
    -- The error did not cost the work: the cache is not a new one.
    check s!"fixture/{f.name}/cache after" (!untouched cache.forward re.forward)
      "the cache after the iteration is a new cache"
    -- A next call on the cache the error left continues from it: its states are all still there.
    if f.error.isSome then
      let (_, _, cache2) := iterate re cache input
      check s!"fixture/{f.name}/cache continued" (cache2.forward.states.size ≥ cache.forward.states.size ||
        cache2.forward.clearCount > cache.forward.clearCount) ""
    if let some want := f.forwardAlone then
      -- The error is the reverse search's: its cache keeps what the search built before it.
      check s!"fixture/{f.name}/reverse cache after" (!untouched cache.reverse re.reverse)
        "the reverse cache after the error is a new cache"
      let (r, _) := (re.forward.trySearchFwd input).runOn (Hybrid.Cache.new re.forward)
      checkEq s!"fixture/{f.name}/forward alone"
        (Tests.AutomataHybridSearch.actualOf r) want
  -- `toArray` ends with the error too (and so loses the matches before it).
  if let some re ← mkRe #["foo"] { quitset := some (ByteSet.empty.add 0x0A) } then
    let (r, cache) := runM ((re.findIter (ofStr "foo foo\nfoo")).toArray) re.createCache
    checkEq "fixture/toArray" (match r with | .error e => showErr e | .ok ms => s!"ok {ms.size}") "quit 10 7"
    check "fixture/toArray cache" (cache.forward.states.size > (re.createCache).forward.states.size) ""

/-! ### Rust's answers: `hybrid-regex.jsonl` -/

/-- One search of a record (see the oracle's `hybrid_regex`). -/
structure RSpec where
  anchored : Anchored := .no
  earliest : Bool := false
  span : Option (Nat × Nat) := none
  win : Nat := 0
  hay : Option ByteArray := none
  reset : Bool := false
  iter : Bool := false
  limit : Option Nat := none

def parseRSpec (spec : String) : Except String RSpec := do
  let mut r : RSpec := {}
  for o in (spec.splitOn ",").filter (· != "-") do
    let (k, v) := match o.splitOn "=" with
      | [k, v] => (k, v)
      | _ => (o, "")
    match k with
    | "anch" =>
      if v == "yes" then r := { r with anchored := .yes }
      else r := { r with anchored := .pattern (PatternID.must v.toNat!) }
    | "earliest" => r := { r with earliest := true }
    | "span" =>
      match v.splitOn ".." with
      | [lo, hi] => r := { r with span := some (lo.toNat!, hi.toNat!) }
      | _ => throw s!"bad span {v}"
    | "win" => r := { r with win := v.toNat! }
    | "hay" => r := { r with hay := some (unhex v) }
    | "reset" => r := { r with reset := true }
    | "iter" => r := { r with iter := true }
    | "limit" => r := { r with limit := some v.toNat! }
    | _ => throw s!"unknown search option {o}"
  return r

/-- A record's error object as `showErr` prints an error. -/
def errOfJson (e : Json) : Except String String := do
  match ← e.getObjValAs? String "kind" with
  | "quit" => return s!"quit {← e.getObjValAs? Nat "byte"} {← e.getObjValAs? Nat "offset"}"
  | "gave_up" => return s!"gave_up {← e.getObjValAs? Nat "offset"}"
  | "haystack_too_long" => return s!"too_long {← e.getObjValAs? Nat "len"}"
  | "unsupported_anchored" =>
    return s!"unsupported {(← e.getObjVal? "mode").compress.replace "\"" ""}"
  | k => throw s!"unknown error kind {k}"

def matchOfJson (m : Json) : Except String String := do
  let #[p, s, e] ← m.getArr? | throw "bad match"
  return s!"{← p.getNat?}:{← s.getNat?}..{← e.getNat?}"

/-- A search's outcome as the record states it: `null`, `match p:s..e`, an error, or for an
iteration `iter` with its matches and, if it stopped on one, `error ...`. -/
def expectedOf (j : Json) : Except String String := do
  let err ← (j.getObjVal? "error").toOption.mapM errOfJson
  if let .ok ms := j.getObjVal? "matches" then
    let items ← (← ms.getArr?).mapM matchOfJson
    return "iter " ++ " ".intercalate items.toList ++ (err.map (" | error " ++ ·)).getD ""
  if let some e := err then return e
  let m ← j.getObjVal? "match"
  if m.isNull then return "null"
  return s!"match {← matchOfJson m}"

def actualOf (r : Except MatchError (Option Match)) : String :=
  match r with
  | .ok none => "null"
  | .ok (some m) => s!"match {showMatch m}"
  | .error e => showErr e

def actualIter (ms : Array Match) (err : Option MatchError) : String :=
  "iter " ++ " ".intercalate (ms.map showMatch).toList ++ (err.map (" | error " ++ showErr ·)).getD ""

/-- What a record covers, from Rust's outcomes. -/
def coverSearch (sp : RSpec) (hay : ByteArray) (expected : String) (cover : Std.HashMap String Nat) :
    Std.HashMap String Nat := Id.run do
  let bump (c : Std.HashMap String Nat) (k : String) := c.insert k (c.getD k 0 + 1)
  let mut c := cover
  let (lo, hi) := sp.span.getD (sp.win, hay.size)
  let first := (expected.splitOn " ")[0]!
  c := bump c (if sp.iter then "iteration" else s!"search {first}")
  if sp.win > 0 then c := bump c "window origin > 0"
  if lo > 0 then c := bump c "span start > 0"
  if sp.win > 0 && lo > sp.win then c := bump c "window origin before a span start > 0"
  if sp.earliest then c := bump c "earliest"
  if sp.anchored.isAnchored then c := bump c "anchored"
  if sp.reset then c := bump c "reset"
  if hi < hay.size then c := bump c "span end inside"
  if sp.limit.isSome then c := bump c "limit"
  if sp.iter then
    let parts := expected.splitOn " | error "
    let ms := (parts[0]!.splitOn " ").filter (fun x => x != "iter" && x != "")
    if ms.length ≥ 2 then c := bump c "iteration of two or more matches"
    if parts.length > 1 then
      let k := (parts[1]!.splitOn " ")[0]!
      c := bump c s!"iteration ends on {k}"
      if !ms.isEmpty then c := bump c s!"iteration: matches, then {k}"
  else if first == "match" then
    let m := (expected.splitOn " ")[1]!
    let pid := (m.splitOn ":")[0]!
    if pid != "0" then c := bump c "match of a later pattern"
    let ends := (m.splitOn "..")
    let st := ((ends[0]!.splitOn ":")[1]!).toNat!
    let en := ends[1]!.toNat!
    if st == en then c := bump c "empty match"
    else if st > lo then c := bump c "match starting after the span start"
    else c := bump c "match starting at the span start"
    if st > 0 && lo > 0 && st > lo then c := bump c "match after a nonzero span start"
  return c

/-- One record's chain on one cache against Rust's outcomes: mismatches (the first few) and the
number of searches whose clear counts differ. -/
def runRegexChain (re : Regex) (opts : String) (patterns : Array String) (specs : List String)
    (results : List Json) (cover : Std.HashMap String Nat) :
    Array String × Nat × Std.HashMap String Nat := Id.run do
  let mut cache := re.createCache
  let mut hay : ByteArray := ByteArray.empty
  let mut bad : Array String := #[]
  let mut clearsDiffer := 0
  let mut cover := cover
  for (spec, res) in specs.zip results do
    let .ok sp := parseRSpec spec | return (#[s!"bad spec {spec}"], 0, cover)
    if let some h := sp.hay then hay := h
    if sp.reset then cache := re.resetCache cache
    let (lo, hi) := sp.span.getD (sp.win, hay.size)
    let input : Input := { Input.new hay with span := ⟨lo, hi⟩, anchored := sp.anchored, earliest := sp.earliest, haystackStart := sp.win }
    let mut actual := ""
    if sp.iter then
      let (ms, err, c) := iterate re cache input (sp.limit.getD 1000000)
      cache := c
      actual := actualIter ms err
    else
      let (r, c) := runM (re.trySearch input) cache
      cache := c
      actual := actualOf r
    let some expected := (expectedOf res).toOption | return (#[s!"bad result {res.compress}"], 0, cover)
    cover := coverSearch sp hay expected cover
    if actual != expected && bad.size < 3 then
      bad := bad.push s!"[{spec}] {opts} {patterns}: expected {expected}, got {actual}"
    if let .ok cl := res.getObjValAs? (Array Nat) "clears" then
      if cl != #[cache.forward.clearCount, cache.reverse.clearCount] then clearsDiffer := clearsDiffer + 1
  return (bad, clearsDiffer, cover)

/-! ### Earliest searches in a window, and competing patterns -/

/-- One search with its answer from Rust: pattern, start and end. -/
structure Named where
  name : String
  opts : String
  patterns : Array String
  hay : String
  spec : String
  want : Nat × Nat × Nat

/-- `earliest` searches (the forward search stops at the first match state; the reverse one must
not, and must be anchored at the end and narrowed to `input.start..end`) whose answers the oracle
gave (`Regex::try_search`, public API), checked on bounds and on the winning pattern: an ambiguous
start (`abc|c`: both end at 4, the leftmost start is 1), a span start that cuts a longer match
(`a+`), a window origin that makes `^` match (`(?m)^ab` after `z`), and competing patterns whose
winner is not the first. -/
def namedEarliest : List Named :=
  [ ⟨"abc|c, window 1", "-", #["abc|c"], "xabcx", "earliest,span=1..5,win=1", (0, 1, 4)⟩,
    ⟨"abc|c, span start cuts the long match", "-", #["abc|c"], "zzabcabc", "earliest,span=3..8,win=2", (0, 4, 5)⟩,
    ⟨"abc|c, ambiguous start after the span start", "-", #["abc|c"], "zzabcabc", "earliest,span=2..8,win=1", (0, 2, 5)⟩,
    ⟨"a+, span start inside a run", "-", #["a+"], "xaaaa", "earliest,span=2..5,win=1", (0, 2, 3)⟩,
    ⟨"a+, span start before the run", "-", #["a+"], "xaaaa", "earliest,span=1..5,win=1", (0, 1, 2)⟩,
    ⟨"^ab in a window", "-", #["(?m)^ab"], "zab\nab", "earliest,span=1..6,win=1", (0, 1, 3)⟩,
    ⟨"^ab with no window", "-", #["(?m)^ab"], "zab\nab", "earliest,span=1..6", (0, 4, 6)⟩,
    ⟨"competing: the first of three", "-", #["abc", "bc", "c"], "xabcx", "earliest,span=1..5,win=1", (0, 1, 4)⟩,
    ⟨"competing: a later pattern, span start 2", "-", #["abc", "bc", "c"], "xabcx", "earliest,span=2..5,win=2", (1, 2, 4)⟩,
    ⟨"competing: the last of three", "-", #["c", "bc", "abc"], "xabcx", "earliest,span=1..5,win=1", (2, 1, 4)⟩,
    ⟨"competing: the middle one, span start 2", "-", #["c", "bc", "abc"], "xabcx", "earliest,span=2..5,win=2", (1, 2, 4)⟩,
    ⟨"competing: b and ab", "-", #["b", "ab"], "zab", "earliest,span=1..3,win=1", (1, 1, 3)⟩,
    ⟨"competing: b and ab, span start 2", "-", #["b", "ab"], "zab", "earliest,span=2..3,win=1", (0, 2, 3)⟩,
    ⟨"competing, all", "all", #["a+", "ab+", "abc"], "zabc", "earliest,span=1..4,win=1", (0, 1, 2)⟩ ]

def earliestNamed : TestM Unit := do
  let mut windows := 0
  let mut later := 0
  for c in namedEarliest do
    let .ok (.ok re, _) := mkRegexOf c.opts c.patterns | fail s!"earliest/{c.name}" "does not build"; continue
    let .ok sp := parseRSpec c.spec | fail s!"earliest/{c.name}" "bad spec"; continue
    let hay := c.hay.toUTF8
    let (lo, hi) := sp.span.getD (sp.win, hay.size)
    let input : Input := { Input.new hay with span := ⟨lo, hi⟩, anchored := sp.anchored, earliest := sp.earliest, haystackStart := sp.win }
    check s!"earliest/{c.name}/is an earliest search" input.earliest ""
    let (r, _) := runM (re.trySearch input) re.createCache
    checkEq s!"earliest/{c.name}" (r.toOption.map fun o => o.map fun m => (m.pattern.asUsize, m.start, m.end))
      (some (some c.want))
    if sp.win > 0 && lo > 0 then windows := windows + 1
    if c.want.1 > 0 && c.patterns.size > 1 then later := later + 1
  check s!"earliest/in a window and a nonzero span start ({windows})" (windows ≥ 10) ""
  check s!"earliest/a later pattern wins ({later})" (later ≥ 4) ""

def regexGolden : TestM Unit := do
  let records ← Golden.load "hybrid-regex"
  check s!"hybrid-regex records ({records.size})" (records.size ≥ 3000)
  let mut searches := 0
  let mut builds := 0
  let mut withPre := 0
  let mut cover : Std.HashMap String Nat := {}
  for j in records do
    let r : Except String _ := do
      return (← j.getObjValAs? String "options", ← j.getObjValAs? String "searches",
        ← j.getObjValAs? (Array String) "patterns")
    let .ok (opts, specs, patterns) := r | fail "hybrid-regex record" s!"{j.compress.take 200}"
    let .ok (built, hasPre) := mkRegexOf opts patterns | fail s!"hybrid-regex {opts}" "an option the port does not know"; continue
    -- The oracle says whether its prefilter was built, and whether the build failed.
    if let .ok b := j.getObjValAs? Bool "prefilter" then
      checkEq s!"hybrid-regex {opts} {patterns.toList.take 2}: prefilter built" hasPre b
    if let .ok e := j.getObjValAs? String "build_error" then
      builds := builds + 1
      checkEq s!"hybrid-regex {opts} {patterns}: build error" (match built with | .error t => t | .ok _ => "built") e
      continue
    if hasPre then withPre := withPre + 1
    let .ok re := built | fail s!"hybrid-regex {opts} {patterns}" "does not build"; continue
    let some results := (j.getObjValAs? (Array Json) "results").toOption | fail "hybrid-regex record" "no results"; continue
    let specList := specs.splitOn ";"
    checkEq s!"hybrid-regex {opts} {patterns.toList.take 2}: one result per search" results.size specList.length
    searches := searches + specList.length
    let (bad, cd, cover') := runRegexChain re opts patterns specList results.toList cover
    cover := cover'
    checkEq s!"hybrid-regex {opts} {patterns.toList.take 3}: the answers of Rust" (bad, cd) (#[], 0)
  IO.println s!"  [regexGolden] {records.size} records, {searches} searches, {withPre} with a prefilter, {builds} build errors"
  check s!"hybrid-regex: searches ({searches})" (searches ≥ 40000)
  check s!"hybrid-regex: records with a prefilter ({withPre})" (withPre ≥ 500)
  let floors : List (String × Nat) :=
    [("search match", 10000), ("search null", 10000), ("iteration", 5000), ("search quit", 500),
     ("search gave_up", 100), ("search unsupported", 1),
     ("iteration ends on quit", 100), ("iteration ends on gave_up", 500),
     ("iteration: matches, then quit", 100), ("iteration: matches, then gave_up", 300),
     ("iteration of two or more matches", 1000),
     ("window origin > 0", 5000), ("span start > 0", 10000), ("window origin before a span start > 0", 2000),
     ("earliest", 10000), ("anchored", 5000), ("reset", 50), ("limit", 100), ("span end inside", 10000),
     ("match of a later pattern", 500), ("empty match", 1000),
     ("match starting after the span start", 3000), ("match starting at the span start", 3000),
     ("match after a nonzero span start", 1000)]
  for (k, floor) in floors do
    let n := cover.getD k 0
    check s!"hybrid-regex covers {k}: {n}, at least {floor}" (n ≥ floor)

def run : TestM Unit := do
  docTests
  builderTests
  earlyReturnTests
  randomPairs
  fixtures
  earliestNamed
  regexGolden

end Tests.AutomataHybridRegex
