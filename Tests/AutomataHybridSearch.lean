import Tests.Harness
import Tests.Golden
import Tests.AutomataHybrid
import Tests.AutomataDfa
import Leangrep.RegexAutomata.Hybrid.Search
import Leangrep.RegexAutomata.Dfa.Search

/-!
Suite `automata-hybrid-search` (PLAN.md P17.3; `lake test -- automata-hybrid` runs it with
`automata-hybrid`): the lazy DFA's forward and reverse searches.

- `rustTests`: the tests of `tests/hybrid/api.rs` (`quit_fwd` without its overlapping half,
  `quit_rev`, `unicode_word_implicitly_works`, `too_many_cache_resets_cause_quit` with its four
  non-overlapping searches on one cache) and of `dfa.rs` (`heuristic_unicode_reverse`), and the
  doc examples of `try_search_fwd`, `try_search_rev`, `unicode_word_boundary`, `quit`,
  `cache_capacity` and `minimum_cache_clear_count`; the doc example of `LazyStateID` (`id.rs`),
  a search loop written with the DFA's primitives only (`idDocTest`).
- `denseDifferential`: for each line of `scripts/dfa-corpus.txt` that the lazy DFA and the dense
  DFA of Phase 16 both build (the options they share; `minimize` and `accelerate` are left
  off, they change the dense table and not the language), `try_search_fwd` and `try_search_rev`
  of the two agree, result or error text, on every haystack of `baseHaystacks` (those of `scripts/dfa-search-corpus.py` and a few more) and of the line's
  patterns, over the whole haystack, from every start to the end, from 0 to every end and from
  1 to the end less one, unanchored and anchored (the modes the dense start kind supports),
  earliest and not; once more with a window origin; once more on the smallest
  cache (`cap=0 skipcheck`), one cache for all of a line's searches.
- `prefilterTests`, `prefilterBranchTests`: with a prefilter from the prefix literals
  (`Prefilter.prefixes`) and `specialize_start_states`, the forward search equals the search
  without one on 41 patterns, 11 with look-around in the prefix, over every span, window origin
  and anchored mode of 19 haystacks; the prefilter skipped work in most of them. A prefilter that
  looks for another needle than the pattern's pins where it is consulted (before the loop,
  in the loop with and without progress, never for an anchored search): the expected results
  are traced by hand against `search.rs`.
- `searchGolden`: `testdata/golden/hybrid-search.jsonl`, Rust's own answers (the oracle's
  `hybrid` subcommand, `scripts/hybrid-search-corpus.py`; TESTING.md section 3): a miss, a
  half-match (pattern and offset) or an error (quit with its byte, give-up, unsupported anchored
  mode) for each of 50,000 searches, with the offsets rebased for the port's window origin. A
  record with a give-up policy may differ from the port by Rust's stack term (D-031); the test
  then requires the port to agree once its capacity is lowered by 16 bytes, answers and clear
  counts both, and nothing else.
-/
namespace Tests.AutomataHybridSearch
open Leangrep.RegexAutomata
open Leangrep.RegexAutomata.Hybrid
open Leangrep.RegexAutomata.Util.Alphabet (ByteSet)
open Tests.AutomataHybrid (hybridBuilder)
open Lean (Json)

/-- A search's result as the Dense tests print it. -/
def show' : Except MatchError (Option HalfMatch) → String
  | .ok none => "null"
  | .ok (some hm) => s!"match {hm.pattern.asUsize} {hm.offset}"
  | .error e => s!"error {e}"

/-- A search on a cache; the cache it leaves. -/
def runFwd (dfa : DFA) (cache : Cache) (input : Input) :
    Except MatchError (Option HalfMatch) × Cache :=
  (dfa.trySearchFwd input).runOn cache

def runRev (dfa : DFA) (cache : Cache) (input : Input) :
    Except MatchError (Option HalfMatch) × Cache :=
  (dfa.trySearchRev input).runOn cache

/-- A DFA from options of the corpus language (see `hybridBuilder`) or a test failure. -/
def mk (opts : String) (patterns : Array String) : TestM (Option DFA) := do
  match hybridBuilder opts with
  | .error e => fail s!"options {opts}" e; return none
  | .ok (b, _) =>
    match b.buildMany patterns with
    | .error e => fail s!"build {patterns}" (toString e); return none
    | .ok d => return some d

def ofStr (s : String) : Input := Input.new s.toUTF8

/-- One search of a fresh cache. -/
def fwd (dfa : DFA) (input : Input) : String := show' (runFwd dfa (Cache.new dfa) input).1
def rev (dfa : DFA) (input : Input) : String := show' (runRev dfa (Cache.new dfa) input).1

def rustTests : TestM Unit := do
  -- `quit_fwd`: a quit byte stops the search, at its offset.
  if let some d ← mk "quit=0x78" #["[[:word:]]+$"] then
    checkEq "quit_fwd" (fwd d (ofStr "abcxyz")) "error quit search after observing byte x at offset 3"
  -- `quit_rev`.
  if let some d ← mk "quit=0x78,reverse" #["^[[:word:]]+"] then
    checkEq "quit_rev" (rev d (ofStr "abcxyz")) "error quit search after observing byte x at offset 3"
  -- `unicode_word_implicitly_works`: every byte from 0x80 a quit byte enables `\b`.
  if let some d ← mk "quit=0x80..0xFF" #["\\b"] then
    checkEq "unicode_word_implicitly_works" (fwd d (ofStr " a")) "match 0 1"
  -- `heuristic_unicode_reverse` (`dfa.rs`): the look-behind byte of a reverse search is
  -- checked against the quit set (here, the byte after the span).
  if let some d ← mk "uwb,reverse" #["\\b[0-9]+\\b"] then
    checkEq "heuristic_unicode_reverse: look-behind byte"
      (rev d { ofStr "β123" with span := ⟨2, 5⟩ }) "error quit search after observing byte \\xB2 at offset 1"
    checkEq "heuristic_unicode_reverse: look-ahead byte"
      (rev d { ofStr "123β" with span := ⟨0, 3⟩ }) "error quit search after observing byte \\xCE at offset 3"
  -- `too_many_cache_resets_cause_quit`: Rust's four non-overlapping searches on one cache
  -- (between its first two, Rust runs an overlapping search that gives up at 24 as well).
  if let some d ← mk "cap=0,skipcheck,maxclears=0" #["[aβ]{99}"] then
    let a := (String.join (List.replicate 101 "a")).toUTF8
    let beta := (String.join (List.replicate 101 "β")).toUTF8
    -- The cache is reused, so each search of the ASCII haystack makes the same progress.
    let (r1, cache) := runFwd d (Cache.new d) (Input.new a)
    checkEq "too_many_cache_resets_cause_quit: ASCII fills the cache" (show' r1) "error gave up searching at offset 24"
    let (r2, cache) := runFwd d cache (Input.new beta)
    checkEq "too_many_cache_resets_cause_quit: beta needs a new state" (show' r2) "error gave up searching at offset 2"
    -- After a reset, more states can be made.
    let cache := d.resetCache cache
    let (r3, cache) := runFwd d cache (Input.new beta)
    checkEq "too_many_cache_resets_cause_quit: beta after reset" (show' r3) "error gave up searching at offset 26"
    -- Switching back to ASCII still makes progress: it only sets transitions on existing states.
    let (r4, _) := runFwd d cache (Input.new a)
    checkEq "too_many_cache_resets_cause_quit: ASCII after beta" (show' r4) "error gave up searching at offset 13"
    -- With a second ASCII search in the middle (what the overlapping search is to the cache).
    let (s1, cache) := runFwd d (Cache.new d) (Input.new a)
    let (s2, cache) := runFwd d cache (Input.new a)
    let (s3, cache) := runFwd d cache (Input.new beta)
    let (s4, cache) := runFwd d (d.resetCache cache) (Input.new beta)
    let (s5, _) := runFwd d cache (Input.new a)
    checkEq "too_many_cache_resets_cause_quit: with a repeated ASCII search"
      ([s1, s2, s3, s4, s5].map show')
      ["error gave up searching at offset 24", "error gave up searching at offset 24",
       "error gave up searching at offset 2", "error gave up searching at offset 26",
       "error gave up searching at offset 13"]

/-- The reverse loop of the doc example of `try_search_rev`: every match found going back,
shrinking the span's end, as `(pattern, offset)` pairs. -/
def revAll (dfa : DFA) (hay : String) : TestM (List (Nat × Nat)) := do
  let mut cache := Cache.new dfa
  let mut input := ofStr hay
  let mut out : List (Nat × Nat) := []
  repeat
    let (r, c) := runRev dfa cache input
    cache := c
    match r with
    | .error e => fail "revAll" (toString e); break
    | .ok none => break
    | .ok (some hm) =>
      out := out ++ [(hm.pattern.asUsize, hm.offset)]
      if hm.offset == 0 || input.end == 0 then break
      else if hm.offset < input.end then input := input.setEnd hm.offset
      -- A zero-width match at the end: step back one byte.
      else input := input.setEnd (input.end - 1)
  return out

/-- The doc example of `LazyStateID` (`id.rs:59`): a leftmost-first search written with only
the DFA's primitives, as a search loop is written outside the crate. -/
def findLeftmostFirst (dfa : DFA) (hay : ByteArray) : LazyM MatchError (Option HalfMatch) := do
  let mut sid ← dfa.startStateForward (Input.new hay)
  let mut last : Option HalfMatch := none
  for i in [0:hay.size] do
    let b := hay[i]!
    sid ← ExceptT.adapt (fun _ => MatchError.gaveUp i) (dfa.nextState sid b)
    if sid.isTagged then
      if sid.isMatch then
        last := some (HalfMatch.new (dfa.matchPattern (← get) sid 0) i)
      else if sid.isDead then
        return last
      else if sid.isQuit then
        -- A quit state after a match: the match stands.
        if last.isSome then return last
        throw (MatchError.quit b i)
  -- Matches are delayed by one byte: the end-of-input transition.
  sid ← ExceptT.adapt (fun _ => MatchError.gaveUp hay.size) (dfa.nextEoiState sid)
  if sid.isMatch then
    last := some (HalfMatch.new (dfa.matchPattern (← get) sid 0) hay.size)
  return last

def idDocTest : TestM Unit := do
  let hand (d : DFA) (cache : Cache) (hay : ByteArray) := show' ((findLeftmostFirst d hay).runOn cache).1
  let hay := "123 foobar 4567".toUTF8
  if let some d ← mk "-" #["[a-z]+"] then
    checkEq "LazyStateID doc example: a greedy match goes on" (hand d (Cache.new d) hay) "match 0 10"
    checkEq "LazyStateID doc example: ... as the search does" (fwd d (Input.new hay)) "match 0 10"
  if let some d ← mk "-" #["[0-9]{4}"] then
    checkEq "LazyStateID doc example: the end-of-input transition" (hand d (Cache.new d) hay) "match 0 15"
  if let some d ← mk "-" #["[a-z]+", "[0-9]+"] then
    let cache := Cache.new d
    checkEq "LazyStateID doc example: a multi-DFA, the second pattern" (hand d cache hay) "match 1 3"
    checkEq "LazyStateID doc example: ... the first" (hand d cache (hay.extract 3 hay.size)) "match 0 7"
    checkEq "LazyStateID doc example: ... the second again" (hand d cache (hay.extract 10 hay.size)) "match 1 5"
    -- A quit state after a match keeps the match; before one it is the error.
  if let some d ← mk "quit=0x78" #["a+"] then
    checkEq "LazyStateID doc example: a quit state after a match" (hand d (Cache.new d) "aax".toUTF8) "match 0 1"
    checkEq "LazyStateID doc example: a quit state before any match" (hand d (Cache.new d) "xaa".toUTF8)
      "error quit search after observing byte x at offset 0"

/-- The doc examples of `dfa.rs`. -/
def docTests : TestM Unit := do
  -- `try_search_fwd`.
  if let some d ← mk "-" #["foo[0-9]+"] then
    checkEq "try_search_fwd: basic" (fwd d (ofStr "foo12345")) "match 0 8"
  if let some d ← mk "-" #["abc|a"] then
    checkEq "try_search_fwd: leftmost-first" (fwd d (ofStr "abc")) "match 0 3"
  if let some d ← mk "each" #["[a-z0-9]{6}", "[a-z][a-z0-9]{5}"] then
    checkEq "try_search_fwd: both patterns match, the first wins" (fwd d (ofStr "foo123")) "match 0 6"
    checkEq "try_search_fwd: a specific pattern"
      (fwd d ((ofStr "foo123").setAnchored (.pattern (PatternID.must 1)))) "match 1 6"
  if let some d ← mk "-" #["(?-u)\\b[0-9]{3}\\b"] then
    checkEq "try_search_fwd: a sub-slice knows no context" (fwd d (ofStr "123")) "match 0 3"
    checkEq "try_search_fwd: a span does" (fwd d ((ofStr "foo123bar").setRange 3 6)) "null"
  -- `try_search_rev`.
  if let some d ← mk "reverse" #["foo[0-9]+"] then
    checkEq "try_search_rev: basic" (rev d (ofStr "foo12345")) "match 0 0"
  if let some d ← mk "reverse" #["abc|c"] then
    checkEq "try_search_rev: leftmost-first" (rev d (ofStr "abc")) "match 0 0"
  if let some d ← mk "reverse" #[""] then
    checkEq "try_search_rev: UTF-8 mode, no match splits a code point" (← revAll d "☃") [(0, 3), (0, 0)]
  if let some d ← mk "reverse,utf8=false" #[""] then
    checkEq "try_search_rev: UTF-8 mode off" (← revAll d "☃") [(0, 3), (0, 2), (0, 1), (0, 0)]
  -- `unicode_word_boundary`.
  if let some d ← mk "uwb" #["\\b[0-9]+\\b"] then
    checkEq "unicode_word_boundary: the match comes before the snowman" (fwd d (ofStr "foo 123  ☃")) "match 0 7"
    checkEq "unicode_word_boundary: the byte after the match decides" (fwd d (ofStr "foo 123 ☃"))
      "error quit search after observing byte \\xE2 at offset 8"
    checkEq "unicode_word_boundary: a byte before the span" (fwd d ((ofStr "β123").setRange 2))
      "error quit search after observing byte \\xB2 at offset 1"
    checkEq "unicode_word_boundary: a byte after the span" (fwd d ((ofStr "123β").setRange 0 3))
      "error quit search after observing byte \\xCE at offset 3"
  -- `quit`.
  if let some d ← mk "quit=10" #["foo\\p{any}+bar"] then
    checkEq "quit: a newline" (fwd d (ofStr "foo\nbar")) "error quit search after observing byte \\n at offset 3"
  -- `cache_capacity`: `\p{L}{1000}` does not build by default, and hits with 100 MB.
  check "cache_capacity: the default capacity is too small" (DFA.new "\\p{L}{1000}").toOption.isNone
  if let some d ← mk "cap=104857600" #["\\p{L}{1000}"] then
    let hay := String.join (List.replicate 50 "ͰͲͶͿΆΈΉΊΌΎΏΑΒΓΔΕΖΗΘΙ")
    checkEq "cache_capacity: 100 MB" (fwd d (ofStr hay)) "match 0 2000"
  -- `minimum_cache_clear_count`: every search gives up.
  if let some d ← mk "cap=0,skipcheck,maxclears=0" #["[aβ]{100}"] then
    let a := (String.join (List.replicate 101 "a")).toUTF8
    let beta := (String.join (List.replicate 101 "β")).toUTF8
    let gaveUp (r : Except MatchError (Option HalfMatch)) : Bool :=
      match r with | .error e => (match e.kind with | .gaveUp _ => true | _ => false) | _ => false
    let (r1, c) := runFwd d (Cache.new d) (Input.new a)
    let (r2, c) := runFwd d c (Input.new beta)
    let (r3, c) := runFwd d (d.resetCache c) (Input.new beta)
    let (r4, _) := runFwd d c (Input.new a)
    checkEq "minimum_cache_clear_count" [gaveUp r1, gaveUp r2, gaveUp r3, gaveUp r4]
      [true, true, true, true]

/-! ### The dense DFA as an oracle -/

open Leangrep.RegexAutomata.Dfa (Automaton)
open Tests.AutomataDfa (denseBuilder)

/-- Haystacks of `dfa-search-corpus.py`, a few for patterns, and some of the line's own. -/
def baseHaystacks : Array ByteArray :=
  #["".toUTF8, "a".toUTF8, "abc".toUTF8, "foo bar_9!".toUTF8, "αβγ".toUTF8, "日本語".toUTF8,
    "😀x".toUTF8, "éx".toUTF8, "à́̂b".toUTF8, "🇺🇸🇫🇷".toUTF8, "🇺🇸🇫x".toUTF8, "a\r\nb".toUTF8,
    "\r\n\r\n".toUTF8, "\r\r\n".toUTF8, "한국어".toUTF8, "각x".toUTF8, "👨‍👩‍👧!".toUTF8, "δ_x1 é".toUTF8,
    ⟨#[0xff, 0x61, 0x62, 0x63]⟩, ⟨#[0x61, 0x62, 0xff, 0x63, 0x64]⟩,
    ⟨#[0x61, 0x62, 0x63, 0xe2, 0x82]⟩, ⟨#[0xe2, 0x82, 0xac, 0xe2, 0x82]⟩, ⟨#[0xf0, 0x9f, 0x98, 0x61, 0xcc, 0x81]⟩,
    "aab".toUTF8, "abab\nab".toUTF8, "a\nb\n".toUTF8, " a b ".toUTF8, "ab ab".toUTF8,
    "xyzzy".toUTF8, "0123456789".toUTF8, "aaaa".toUTF8, "\n\n".toUTF8, "x1 y_2 ".toUTF8]

/-- The haystacks for a line: the base ones, and each pattern's text with its
metacharacters turned into spaces, doubled, and in the middle of other bytes. -/
def haystacksFor (patterns : Array String) : Array ByteArray :=
  let own := patterns.flatMap fun p =>
    let lit := p.map fun c => if "()[]{}|*+?^$\\.".contains c then ' ' else c
    #[lit.toUTF8, (lit ++ lit).toUTF8, ("x" ++ lit ++ "é" ++ lit ++ "x").toUTF8]
  baseHaystacks ++ own

/-- The spans of an `n`-byte haystack: the whole of it, each start to the end, 0 to each end, and
1 to the end less one. -/
def spansOf (n : Nat) : Array (Nat × Nat) := Id.run do
  let mut out := #[(0, n)]
  for i in [1:n + 1] do out := out.push (i, n)
  for j in [0:n] do out := out.push (0, j)
  if n ≥ 2 then out := out.push (1, n - 1)
  return out

/-- One search to run on both engines. -/
structure Case where
  input : Input
  /-- Forward or reverse. -/
  fwd : Bool

/-- The window origins tried for a span starting at `s`: none, the start itself (no look-behind
byte) and halfway (strictly before the start, when `s ≥ 2`). -/
def origins (s : Nat) (windows : Bool) : List Nat :=
  if !windows || s == 0 then [0] else (if s ≥ 2 then [s, s / 2] else [s])

/-- What a dense DFA's start kind lets it search. -/
def supports (opts : List String) (each : Bool) : Anchored → Bool
  | .no => !opts.contains "anchored"
  | .yes => !opts.contains "unanchored"
  | .pattern _ => each && !opts.contains "unanchored"

/-- The options of a dense corpus line that mean something to the lazy DFA, in the corpus
language of `hybridBuilder`. -/
def sharedOptions (opts : List String) : String :=
  let keep := opts.filter fun o => !(["minimize", "accelerate", "anchored", "unanchored", "both", "-"].contains o
    || o.startsWith "dfa-size=" || o.startsWith "det-size=")
  if keep.isEmpty then "-" else String.intercalate "," keep

/-- The cases for a line: each haystack with its spans, unanchored and anchored (and, for the
whole haystack, the pattern modes), forward and reverse, earliest and not. -/
def casesFor (opts : List String) (patterns : Array String) (windows : Bool) : Array Case := Id.run do
  let each := opts.contains "each"
  let mut out : Array Case := #[]
  for hay in haystacksFor patterns do
    let base := Input.new hay
    for (s, e) in spansOf hay.size do
      for h in origins s windows do
        for anchored in [Anchored.no, .yes] do
          if supports opts each anchored then
            for earliest in [false, true] do
              for fwd in [true, false] do
                out := out.push { fwd, input := { base with span := ⟨s, e⟩, anchored, earliest, haystackStart := h } }
      if (s, e) == (0, hay.size) then
        for pid in [0, patterns.size] do
          let anchored := Anchored.pattern (PatternID.must pid)
          if supports opts each anchored then
            for earliest in [false, true] do
              for fwd in [true, false] do
                out := out.push { fwd, input := { base with anchored, earliest } }
  return out

/-- Run `cases` on the lazy DFA (one cache) and the dense DFA: the number that agreed, the first
few disagreements, and the cache. -/
def compareCases (lazy : DFA) (dense : Leangrep.RegexAutomata.Dfa.Dense.DFA) (cases : Array Case) (cache : Cache) :
    Nat × Array String × Cache × (Nat × Nat × Nat) := Id.run do
  let mut cache := cache
  let mut agreed := 0
  let mut bad : Array String := #[]
  let mut some_ := 0
  let mut none_ := 0
  let mut err := 0
  for c in cases do
    let (l, cache') := if c.fwd then runFwd lazy cache c.input else runRev lazy cache c.input
    cache := cache'
    let d := if c.fwd then Automaton.trySearchFwd dense c.input else Automaton.trySearchRev dense c.input
    if show' l == show' d then
      agreed := agreed + 1
      match l with
      | .ok (some _) => some_ := some_ + 1
      | .ok none => none_ := none_ + 1
      | .error _ => err := err + 1
    else if bad.size < 3 then
      bad := bad.push s!"{if c.fwd then "fwd" else "rev"} hay={repr (String.fromUTF8! (c.input.haystack.extract 0 0))}/{c.input.haystack.toList} span={repr c.input.span} anchored={repr c.input.anchored} earliest={c.input.earliest} origin={c.input.haystackStart}: lazy {show' l}, dense {show' d}"
  return (agreed, bad, cache, (some_, none_, err))

def denseDifferential : TestM Unit := do
  let text ← IO.FS.readFile "scripts/dfa-corpus.txt"
  let lines := (text.splitOn "\n").filter fun l => !l.isEmpty && !l.startsWith "#"
  check "dfa-corpus lines" (lines.length ≥ 400) s!"{lines.length}"
  let mut compared := 0
  let mut skipped : Array String := #[]
  let mut clears := 0
  let mut tinyRuns := 0
  let mut total := 0
  let mut nSome := 0
  let mut nNone := 0
  let mut nErr := 0
  let mut cover : Array String := #[]
  -- Without `minimize` and `accelerate` many lines are the same DFA: each is searched once.
  let mut seen : Std.HashSet String := {}
  let mut duplicates := 0
  for line in lines do
    let fields := line.splitOn "\t"
    let optStr := fields.head!
    let patterns := (fields.drop 1).toArray
    let opts := (optStr.splitOn ",")
    let name := s!"dense vs lazy [{optStr}] {patterns.toList.take 3}"
    let denseOpts := opts.filter fun o => o != "minimize" && o != "accelerate" && o != "-"
    let key := s!"{denseOpts}\t{patterns}"
    if seen.contains key then
      duplicates := duplicates + 1
      for o in opts do
        if o != "-" then cover := cover.push (o.splitOn "=")[0]!
      continue
    seen := seen.insert key
    let dense? := (denseBuilder (if denseOpts.isEmpty then "-" else String.intercalate "," denseOpts)).toOption.bind
      fun b => (b.buildMany patterns).toOption
    let lazyB := hybridBuilder (sharedOptions opts)
    match dense?, lazyB with
    | some dense, .ok (lb, _) =>
      let some lazy := (lb.buildMany patterns).toOption
        | skipped := skipped.push s!"{optStr} {patterns.toList.take 2}: lazy build"; continue
      compared := compared + 1
      for o in opts do
        if o != "-" then cover := cover.push (o.splitOn "=")[0]!
      -- Plain, with windows, and on the smallest cache.
      let mut cache := Cache.new lazy
      let (n1, bad1, c1, (a1, b1, e1)) := compareCases lazy dense (casesFor opts patterns false) cache
      cache := c1
      let (n2, bad2, _, (a2, b2, e2)) := compareCases lazy dense (casesFor opts patterns true) cache
      checkEq s!"{name}: lazy = dense" (bad1, bad2) (#[], #[])
      total := total + n1 + n2
      nSome := nSome + a1 + a2; nNone := nNone + b1 + b2; nErr := nErr + e1 + e2
      let shared := sharedOptions opts
      let tinyOpts := (if shared == "-" then "" else shared ++ ",") ++ "cap=0,skipcheck"
      match hybridBuilder tinyOpts with
      | .error e => fail s!"{name}: smallest cache" s!"options {tinyOpts}: {e}"
      | .ok (tb, _) =>
        match tb.buildMany patterns with
        | .error e => fail s!"{name}: smallest cache" s!"does not build: {e}"
        | .ok tiny =>
          let (n3, bad3, c3, _) := compareCases tiny dense (casesFor opts patterns true) (Cache.new tiny)
          checkEq s!"{name}: lazy = dense, cap=0 skipcheck" bad3 #[]
          tinyRuns := tinyRuns + 1
          total := total + n3
          if c3.clearCount > 0 then clears := clears + 1
    | some _, .error _ => skipped := skipped.push s!"{optStr} {patterns.toList.take 2}: options"
    | none, _ => skipped := skipped.push s!"{optStr} {patterns.toList.take 2}: dense build"
  IO.println s!"  [denseDifferential] lines compared {compared}, the same DFA as an earlier line {duplicates}, skipped {skipped.size}; searches agreeing {total} ({nSome} match, {nNone} no match, {nErr} error); lines whose small cache cleared: {clears}"
  for s in skipped do IO.println s!"    skipped: {s}"
  check s!"dense differential: lines compared ({compared}) or the same DFA as one compared ({duplicates})" (compared + duplicates ≥ 380)
  check s!"dense differential: distinct DFAs compared ({compared})" (compared ≥ 200)
  -- Every compared line ran on the smallest cache too: a pass that cannot be set up is a failure.
  checkEq "dense differential: lines run on the smallest cache" tinyRuns compared
  check s!"dense differential: hits seen ({nSome})" (nSome ≥ 100000)
  check s!"dense differential: misses seen ({nNone})" (nNone ≥ 100000)
  check s!"dense differential: quit errors seen ({nErr})" (nErr ≥ 1000)
  check s!"dense differential: lines whose smallest cache cleared ({clears})" (clears ≥ 40)
  for (o, floor) in [("reverse", 50), ("each", 5), ("uwb", 4), ("quit", 8), ("lineterm", 8), ("utf8", 8),
      ("specialize", 5), ("noclasses", 5), ("all", 10)] do
    let n := (cover.filter (· == o)).size
    check s!"dense differential: lines with {o} ({n})" (n ≥ floor)

/-! ### The prefilter branches -/

open Leangrep.RegexAutomata.Util (Prefilter)

/-- A lazy DFA with the prefilter for the patterns' prefix literals (and
`specialize_start_states`, which `Config.prefilter` turns on), and one without; `none` for the
first when no prefilter applies. -/
def prefilterPair (patterns : Array String) : TestM (Option (DFA × DFA × Prefilter)) := do
  let .ok hirs := Util.Syntax.parseMany patterns
    | fail s!"parse {patterns}" "does not parse"; return none
  let kind := MatchKind.leftmostFirst
  let seq := Prefilter.prefixes kind hirs
  let some pf := seq.literals.bind fun lits => Prefilter.new kind (Prefilter.needles lits)
    | return none
  let .ok plain := Builder.new.buildMany patterns
    | fail s!"build {patterns}" "plain build failed"; return none
  let .ok filtered := (Builder.new.configure (Hybrid.Config.new.prefilter (some pf))).buildMany patterns
    | fail s!"build {patterns}" "prefilter build failed"; return none
  return some (filtered, plain, pf)

/-- The number of transitions a cache has computed. -/
def knownTransitions (c : Cache) : Nat := c.trans.foldl (fun n id => if id.isUnknown then n else n + 1) 0

def prefilterHaystacks : Array ByteArray :=
  #["foo".toUTF8, "xfoo foo".toUTF8, "foo foo\nfoo".toUTF8, "xfoo foox".toUTF8, "foofoo".toUTF8,
    " foo".toUTF8, "a foo b foo".toUTF8, "\nfoo\n".toUTF8, "barfoo foo bar".toUTF8, "fo fo foo".toUTF8,
    "abcd xyz abd".toUTF8, "fn x let y if z".toUTF8, "TODO FIXME x".toUTF8, "x.rs y.rs".toUTF8,
    "aaa bbb ccc".toUTF8, "Foo FOO foo".toUTF8, "foo123 bar99".toUTF8, "".toUTF8, "zzzzzzzzzz".toUTF8]

def prefilterPatterns : Array String :=
  #["foo", "foo|bar", "a", "[ab]c", "foo[0-9]+", "bar\\w+", "(?i)foo", "(?-u)foo\\b", "foo|foobar",
    "fo+", "(foo)+", "fooo?", "abc|abd|xyz", "[fF]oo", "foo.*bar", "fn|let|if", "a|b|c|d", "a|b", "a|b|c",
    "abc", "ab|cd|ef|gh", "\\.rs", "TODO|FIXME", "Foo|FOO|foo", "xyz|abd", "foo\\d{2}", "(?s)foo.",
    "foo|", "fo|fa|fe|fi|fu", "zz+", "b+c", "(?-u)\\bfoo", "(?m)^foo", "(?-u)\\Bfoo", "(?m)^(foo|bar)",
    "(?-u)\\b(foo|bar)\\b", "(?m)^foo$", "(?-u)\\bfoo\\w*", "(?-u)\\b{start}foo", "(?m)^abc|^abd",
    "(?-u)\\b(fn|let|if)", "\\Afoo"]

def prefilterTests : TestM Unit := do
  let mut withPre := 0
  let mut withLook := 0
  let mut searches := 0
  let mut hits := 0
  let mut fewer := 0
  let mut pairs := 0
  for pat in prefilterPatterns do
    let some (filtered, plain, _) ← prefilterPair #[pat] | continue
    withPre := withPre + 1
    if !filtered.nfa.lookSetPrefixAny.isEmpty then withLook := withLook + 1
    let mut cf := Cache.new filtered
    let mut cp := Cache.new plain
    let mut bad : Array String := #[]
    for hay in prefilterHaystacks do
      -- The whole haystack on fresh caches: the prefilter skips bytes the plain search reads.
      let (_, f0) := runFwd filtered (Cache.new filtered) (Input.new hay)
      let (_, p0) := runFwd plain (Cache.new plain) (Input.new hay)
      pairs := pairs + 1
      if knownTransitions f0 < knownTransitions p0 then fewer := fewer + 1
      let mut k := 0
      for (st, e) in spansOf hay.size do
        k := k + 1
        for h in origins st true do
          for anchored in [Anchored.no, .yes] do
            let input := { Input.new hay with span := ⟨st, e⟩, anchored, earliest := k % 2 == 0, haystackStart := h }
            let (rf, cf') := runFwd filtered cf input
            let (rp, cp') := runFwd plain cp input
            cf := cf'; cp := cp'
            searches := searches + 1
            if let .ok (some _) := rp then hits := hits + 1
            if show' rf != show' rp && bad.size < 3 then
              bad := bad.push s!"{String.fromUTF8! hay} span {st}..{e} origin {h} {repr anchored} earliest {input.earliest}: prefilter {show' rf}, plain {show' rp}"
    checkEq s!"prefilter {pat}: with = without" bad #[]
  IO.println s!"  [prefilterTests] {withPre} patterns with a prefilter, {withLook} with look-around in the prefix; {searches} searches, {hits} hits; the prefilter left transitions unknown in {fewer} of {pairs} whole-haystack runs"
  check s!"prefilter: patterns with a prefilter ({withPre})" (withPre ≥ 30)
  check s!"prefilter: patterns with look-around in the prefix ({withLook})" (withLook ≥ 6)
  check s!"prefilter: hits seen ({hits})" (hits ≥ 3000)
  check s!"prefilter: the prefilter skipped work ({fewer})" (fewer ≥ 150)
  -- The restart: `\bfoo` after a candidate that follows a word byte.
  if let some (filtered, plain, _) ← prefilterPair #["(?-u)\\bfoo"] then
    checkEq "prefilter_restart: candidate after a word byte"
      (fwd filtered (ofStr "xfoo foo"), fwd plain (ofStr "xfoo foo")) ("match 0 8", "match 0 8")

/-- A DFA whose prefilter looks for `needle` and not for what the pattern needs: the search
shows exactly where the prefilter is consulted. -/
def lying (pattern needle : String) : TestM (Option DFA) := do
  let some pf := Prefilter.new .leftmostFirst #[needle.toUTF8] | fail "lying" "no prefilter"; return none
  match (Builder.new.configure (Hybrid.Config.new.prefilter (some pf))).build pattern with
  | .ok d => return some d
  | .error e => fail "lying" (toString e); return none

def prefilterBranchTests : TestM Unit := do
  -- The pattern is `foo` and the prefilter looks for `x`. Matches are delayed by a byte, so
  -- the search is at `at` with the state after the byte at `at`, and in a start state it asks
  -- the prefilter for a candidate from `at`.
  if let some d ← lying "foo" "x" then
    -- Before the loop: no candidate, so the search ends before it starts (no search progress).
    let (r, c) := runFwd d (Cache.new d) (ofStr "abfoo")
    checkEq "prefilter: no candidate before the loop" (show' r, c.progress.isNone) ("null", true)
    -- The initial candidate, at the current byte; the candidates it finds from the start state
    -- are the current byte, so the search goes on byte by byte and finds `foo`.
    checkEq "prefilter: a candidate at the current byte" (fwd d (ofStr "xxfoo")) "match 0 5"
    checkEq "prefilter: a match after a candidate" (fwd d (ofStr "xfoox")) "match 0 4"
    -- A candidate beyond the current byte: the search starts there, skipping `foo`.
    checkEq "prefilter: the initial candidate skips what is before it" (fwd d (ofStr "fooxfoo")) "match 0 7"
    -- In a start state with a candidate ahead (`x` at 8): jump to it, skipping the `foo` between.
    checkEq "prefilter: a candidate ahead in the loop" (fwd d (ofStr "xyyfooyyx")) "null"
    -- In a start state, once the prefilter finds nothing more: the search ends.
    checkEq "prefilter: no candidate in the loop" (fwd d (ofStr "xyyfoo")) "null"
    -- An anchored search has no prefilter.
    checkEq "prefilter: anchored searches do not use it" (fwd d ((ofStr "foo").setAnchored .yes)) "match 0 3"
    checkEq "prefilter: an empty span" (fwd d { ofStr "x" with span := ⟨1, 1⟩ }) "null"
  -- A prefilter that finds the current byte every time: the search must still advance.
  if let some d ← lying "a" "x" then
    checkEq "prefilter: a candidate at the current byte in the loop" (fwd d (ofStr "xxxa")) "match 0 4"
  -- `(?-u)\bfoo`: the look-behind byte before the span and the window origin.
  if let some d ← lying "(?-u)\\bfoo" "foo" then
    checkEq "prefilter: look-behind byte of the span" (fwd d { ofStr "xfoo" with span := ⟨1, 4⟩ }) "null"
    checkEq "prefilter: a window origin at the span's start" (fwd d { ofStr "xfoo" with span := ⟨1, 4⟩, haystackStart := 1 }) "match 0 4"

/-! ### Rust's answers: `hybrid-search.jsonl` -/

open Tests.AutomataHybrid (unhex)

/-- One search of a record (see the oracle's `hybrid_search`). -/
structure SearchSpec where
  rev : Bool := false
  anchored : Anchored := .no
  earliest : Bool := false
  span : Option (Nat × Nat) := none
  win : Nat := 0
  hay : Option ByteArray := none
  reset : Bool := false

def parseSpec (spec : String) : Except String SearchSpec := do
  let mut r : SearchSpec := {}
  for o in (spec.splitOn ",").filter (· != "-") do
    let (k, v) := match o.splitOn "=" with
      | [k, v] => (k, v)
      | _ => (o, "")
    match k with
    | "rev" => r := { r with rev := true }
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
    | _ => throw s!"unknown search option {o}"
  return r

/-- A search's outcome as a golden record states it. -/
def expectedOf (j : Json) : Except String String := do
  if let .ok e := j.getObjVal? "error" then
    match ← e.getObjValAs? String "kind" with
    | "quit" => return s!"quit {← e.getObjValAs? Nat "byte"} {← e.getObjValAs? Nat "offset"}"
    | "gave_up" => return s!"gave_up {← e.getObjValAs? Nat "offset"}"
    | "haystack_too_long" => return s!"too_long {← e.getObjValAs? Nat "len"}"
    | "unsupported_anchored" =>
      let m ← e.getObjVal? "mode"
      return s!"unsupported {m.compress.replace "\"" ""}"
    | k => throw s!"unknown error kind {k}"
  let m ← j.getObjVal? "match"
  if m.isNull then return "null"
  let #[p, o] ← m.getArr? | throw "bad match"
  return s!"match {← p.getNat?} {← o.getNat?}"

def modeStr : Anchored → String
  | .yes => "yes"
  | .no => "no"
  | .pattern p => toString p.asUsize

/-- The same from a search's result. -/
def actualOf : Except MatchError (Option HalfMatch) → String
  | .ok none => "null"
  | .ok (some hm) => s!"match {hm.pattern.asUsize} {hm.offset}"
  | .error e => match e.kind with
    | .quit b o => s!"quit {b.toNat} {o}"
    | .gaveUp o => s!"gave_up {o}"
    | .haystackTooLong n => s!"too_long {n}"
    | .unsupportedAnchored m => "unsupported " ++ modeStr m

/-- What one record's chain of searches does on `d`, against Rust's outcomes: the mismatches
(the first few), and the number of searches whose clear count differs from the record's. -/
def runChain (d : DFA) (opts : String) (patterns : Array String) (specs : List String)
    (results : List Json) : Array String × Nat := Id.run do
  let mut cache := Cache.new d
  let mut hay : ByteArray := ByteArray.empty
  let mut bad : Array String := #[]
  let mut clearsDiffer := 0
  for (spec, res) in specs.zip results do
    let .ok sp := parseSpec spec | return (#[s!"bad spec {spec}"], 0)
    if let some h := sp.hay then hay := h
    if sp.reset then cache := d.resetCache cache
    let (lo, hi) := sp.span.getD (sp.win, hay.size)
    let input : Input := { Input.new hay with span := ⟨lo, hi⟩, anchored := sp.anchored, earliest := sp.earliest, haystackStart := sp.win }
    let (got, cache') := if sp.rev then runRev d cache input else runFwd d cache input
    cache := cache'
    let some expected := (expectedOf res).toOption | return (#[s!"bad result {res.compress}"], 0)
    let actual := actualOf got
    if actual != expected && bad.size < 3 then
      bad := bad.push s!"[{spec}] {opts} {patterns}: expected {expected}, got {actual}"
    if let .ok c := res.getObjValAs? Nat "clears" then
      if c != cache.clearCount then clearsDiffer := clearsDiffer + 1
  return (bad, clearsDiffer)

/-- Bytes Rust's `Cache::memory_usage` adds for the `stack` Vec's capacity (D-031): a capacity of
4, 8, 16, ... four-byte IDs, which the port's cache does not count. Rust's cache can then hold
that many fewer bytes of states, so a search can give up earlier. -/
def stackTerms : List Nat := [16, 32, 64, 128, 256, 512]

/-- What a record covers, from its expected outcomes. -/
def coverRecord (specs : List String) (results : List Json) (cover : Std.HashMap String Nat) :
    Std.HashMap String Nat := Id.run do
  let mut cover := cover
  let mut hay : ByteArray := ByteArray.empty
  let bump (cover : Std.HashMap String Nat) (k : String) := cover.insert k (cover.getD k 0 + 1)
  for (spec, res) in specs.zip results do
    let .ok sp := parseSpec spec | continue
    if let some h := sp.hay then hay := h
    let (lo, hi) := sp.span.getD (sp.win, hay.size)
    let some expected := (expectedOf res).toOption | continue
    let dir := if sp.rev then "rev" else "fwd"
    cover := bump cover s!"{dir} {(expected.splitOn " ")[0]!}"
    if hi < hay.size && lo > 0 && sp.win < lo then cover := bump cover s!"{dir} interior span, window before it"
    if lo > 0 && hi < hay.size then cover := bump cover s!"{dir} interior span"
    if sp.win > 0 && sp.win < lo then cover := bump cover s!"{dir} window strictly before the span"
    if lo == hi && 0 < lo && lo < hay.size && (hay[lo]!.toNat &&& 0xC0) == 0x80 then
      cover := bump cover s!"{dir} empty span inside a multibyte character"
    match (expected.splitOn " ") with
    | ["quit", _, off] =>
      let off := off.toNat!
      if off + 1 == lo then cover := bump cover s!"{dir} quit at start - 1"
      else if off == hi then cover := bump cover s!"{dir} quit at the end"
      else cover := bump cover s!"{dir} quit inside"
    | ["gave_up", off] =>
      let off := off.toNat!
      if off == lo && lo > sp.win then cover := bump cover s!"{dir} give-up at an interior start"
      if off == hi && hi < hay.size then cover := bump cover s!"{dir} give-up at an interior end"
    | ["match", p, _] => if p != "0" then cover := bump cover s!"{dir} match of a later pattern"
    | _ => pure ()
  return cover

def searchGolden : TestM Unit := do
  let records ← Golden.load "hybrid-search"
  check s!"hybrid-search records ({records.size})" (records.size ≥ 3500)
  let mut searches := 0
  let mut exact := 0
  let mut explained : Array (String × Nat) := #[]
  let mut cover : Std.HashMap String Nat := {}
  for j in records do
    let r : Except String _ := do
      return (← j.getObjValAs? String "options", ← j.getObjValAs? String "searches",
        ← j.getObjValAs? (Array String) "patterns", ← j.getObjValAs? (Array Json) "results")
    let .ok (opts, specs, patterns, results) := r | fail "hybrid-search record" s!"{j.compress.take 200}"
    let some d ← mk opts patterns | continue
    let specList := specs.splitOn ";"
    checkEq s!"search record {opts} {patterns}: one result per search" results.size specList.length
    searches := searches + specList.length
    cover := coverRecord specList results.toList cover
    let name := s!"search record {opts} {patterns.toList.take 3}: the answers of Rust"
    -- The answers and the clear count after each search must be Rust's.
    let agrees (d : DFA) : Bool :=
      let (bad, cd) := runChain d opts patterns specList results.toList
      bad.isEmpty && cd == 0
    if agrees d then
      exact := exact + 1
      check name true
    else
      -- A record with a give-up policy may differ by the stack term (D-031): the port agrees
      -- once its capacity is lowered by that many bytes. Anything else is a bug.
      let policy := (opts.splitOn ",").any fun o => o.startsWith "maxclears=" || o.startsWith "bytesper="
      let fit := if policy then stackTerms.find? fun k => agrees { d with cacheCapacity := d.cacheCapacity - k }
        else none
      match fit with
      | some k => explained := explained.push (s!"{opts} {patterns.toList.take 3}", k); check name true
      | none =>
        let (bad, cd) := runChain d opts patterns specList results.toList
        checkEq name (bad, cd) (#[], 0)
  IO.println s!"  [searchGolden] {records.size} records, {searches} searches; {exact} records agree exactly, {explained.size} only with Rust's stack term (D-031)"
  for (r, k) in explained do IO.println s!"    stack term {k}: {r}"
  check s!"hybrid-search: records that agree exactly ({exact})" (exact ≥ 3500)
  check s!"hybrid-search: records explained by the stack term ({explained.size})" (explained.size ≤ 200)
  -- Rust's stack Vec at its smallest non-zero capacity: 4 IDs, 16 bytes. Every record needs that
  -- and no more, so the difference is that one term and not a different give-up rule.
  check "hybrid-search: every explained record needs a stack term of exactly 16 bytes"
    (explained.all (·.2 == 16))
  let floors : List (String × Nat) :=
    [("fwd null", 1000), ("rev null", 1000), ("fwd match", 500), ("rev match", 500),
     ("fwd quit", 100), ("rev quit", 100), ("fwd gave_up", 100), ("rev gave_up", 100),
     ("fwd unsupported", 1), ("rev unsupported", 1),
     ("fwd match of a later pattern", 10), ("rev match of a later pattern", 10),
     ("fwd interior span", 500), ("rev interior span", 500),
     ("fwd interior span, window before it", 100), ("rev interior span, window before it", 100),
     ("fwd window strictly before the span", 500), ("rev window strictly before the span", 500),
     ("fwd empty span inside a multibyte character", 20), ("rev empty span inside a multibyte character", 20),
     ("fwd quit at start - 1", 50), ("rev quit at start - 1", 50),
     ("fwd quit at the end", 50), ("rev quit at the end", 50),
     ("fwd quit inside", 50), ("rev quit inside", 50),
     ("fwd give-up at an interior end", 10), ("rev give-up at an interior start", 10)]
  for (k, floor) in floors do
    let n := cover.getD k 0
    check s!"hybrid-search covers {k}: {n}, at least {floor}" (n ≥ floor)

def run : TestM Unit := do
  rustTests
  docTests
  idDocTest
  denseDifferential
  prefilterTests
  prefilterBranchTests
  searchGolden

end Tests.AutomataHybridSearch
