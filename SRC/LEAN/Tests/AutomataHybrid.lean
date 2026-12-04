import Tests.Harness
import Tests.Golden
import CODE.Leangrep.RegexAutomata.Hybrid.Dfa
import CODE.Leangrep.RegexAutomata.Util.Determinize

/-!
Suite `automata-hybrid` (PLAN.md P17.1; P17.2 to P17.4 add to it).

P17.2 (the second half of this file, from "Walks"): the cache, start states, transitions and
clearing. The records of `testdata/golden/hybrid-walk.jsonl` (the oracle's `hybrid` walks,
`scripts/hybrid-walk-corpus.py`) give the start state's ID and the ID after each byte and after
the end of input, as Rust prints them, with `match_len` and the patterns of each match state;
every record agrees ID for ID, in its matches, its error and its clear count, including the
99 whose cache cleared or gave up (P17.2 compared those in the kind of each state only, while
the memory count lacked the determinizer's stack, D-031; PR-13, P17.3b models it). Every
default-capacity record is walked again on the smallest cache (`cap=0 skipcheck`) and must give
the same kinds, and after every walk
`cacheInvariants` checks the cache against the determinizer (every cached transition is the
one `next` computes; the sentinels, the map and the table agree). The clearing cases of PLAN.md
(a clear on an unknown edge and the saved source, a destination that exists under capacity
pressure, a reset onto another stride) and the doc examples are tested at the end.

P17.1: `LazyStateID` (each tag set and read back, `new` at `MAX` and `MAX + 1`, the error text),
the three error types' `Display` texts, the `Config` getters, `prefilter` and `overwrite`, and
the lazy DFAs built from the lines of `scripts/hybrid-corpus.txt` against
`testdata/golden/hybrid.jsonl`: `Config::get_minimum_cache_capacity`, then `stride2`,
`alphabet_len` and the class of each byte, or the build error's text. Three outcomes, as
PLAN.md says: the build succeeds; it fails after the minimum is known (the capacity); the
quit set stops the minimum from being computed (the Unicode word boundary error, twice).
Each line is run two ways, `build_from_nfa` on the NFA the minimum was asked for and
`build_many` from the patterns (which compiles without captures), and both must give the
record. The quit bytes are not in the records (Rust's field is private): the test checks the
port's quit set against the options, and that no quit byte shares a class with another byte.
`unicode_word_implicitly_works` of `tests/hybrid/api.rs` builds here (its search is P17.3's).
-/
namespace Tests.AutomataHybrid
open Leangrep.RegexAutomata
open Leangrep.RegexAutomata.Hybrid
open Leangrep.RegexAutomata.Util.Alphabet (ByteSet ByteClasses)
open Lean (Json)

/-! ### `LazyStateID` -/

def idTests : TestM Unit := do
  checkEq "MAX" LazyStateID.MAX 134217727
  checkEq "tag masks" [LazyStateID.MASK_UNKNOWN, LazyStateID.MASK_DEAD, LazyStateID.MASK_QUIT,
    LazyStateID.MASK_START, LazyStateID.MASK_MATCH]
    [2147483648, 1073741824, 536870912, 268435456, 134217728]
  let setters : List (LazyStateID → LazyStateID) :=
    [(·.toUnknown), (·.toDead), (·.toQuit), (·.toStart), (·.toMatch)]
  let preds : List (LazyStateID → Bool) :=
    [(·.isUnknown), (·.isDead), (·.isQuit), (·.isStart), (·.isMatch)]
  let names := ["unknown", "dead", "quit", "start", "match"]
  for base in [0, 96, LazyStateID.MAX] do
    let id := LazyStateID.newUnchecked base
    checkEq s!"untagged {base}" (preds.map (· id), id.isTagged, id.asUsizeUntagged)
      ([false, false, false, false, false], false, base)
    for (set, i) in setters.zipIdx do
      let tagged := set id
      checkEq s!"{names[i]!} {base}: only its own tag" (preds.map (· tagged))
        ((List.range 5).map (· == i))
      checkEq s!"{names[i]!} {base}: tagged, id kept" (tagged.isTagged, tagged.asUsizeUntagged)
        (true, base)
      checkEq s!"{names[i]!} {base}: raw value" tagged.asUsizeUnchecked
        (base + [LazyStateID.MASK_UNKNOWN, LazyStateID.MASK_DEAD, LazyStateID.MASK_QUIT,
          LazyStateID.MASK_START, LazyStateID.MASK_MATCH][i]!)
  -- Tags combine.
  let both := (LazyStateID.newUnchecked 5).toMatch.toStart
  checkEq "match and start" (both.isMatch, both.isStart, both.isDead, both.asUsizeUntagged)
    (true, true, false, 5)
  -- `new`.
  checkEq "new 0" ((LazyStateID.new 0).toOption.map (·.val)) (some 0)
  checkEq "new MAX" ((LazyStateID.new LazyStateID.MAX).toOption.map (·.val)) (some 134217727)
  check "new MAX is untagged" ((LazyStateID.new LazyStateID.MAX).toOption.any (!·.isTagged))
  match LazyStateID.new (LazyStateID.MAX + 1) with
  | .ok id => fail "new (MAX + 1)" s!"built {repr id}"
  | .error e =>
    checkEq "new (MAX + 1): attempted" e.attempted 134217728
    checkEq "new (MAX + 1): text" (toString e)
      "failed to create LazyStateID from 134217728, which exceeds 134217727"
  checkEq "new 2^32: text" (toString (LazyStateIDError.mk 4294967296))
    "failed to create LazyStateID from 4294967296, which exceeds 134217727"
  checkEq "new_unchecked wraps at 32 bits" (LazyStateID.newUnchecked (2 ^ 32 + 7)).val 7
  checkEq "default" (default : LazyStateID).val 0
  checkEq "Debug" (toString (repr (LazyStateID.newUnchecked 5)),
    toString (repr (LazyStateID.newUnchecked 5).toDead))
    ("LazyStateID(5)", "LazyStateID(1073741829)")
  checkEq "Ord" (compare (LazyStateID.newUnchecked 5) (LazyStateID.newUnchecked 9))
    Ordering.lt
  -- The smallest ID the build must fit: the last of `MIN_STATES` states.
  checkEq "minimum_lazy_state_id, one class" ((minimumLazyStateId ByteClasses.empty).toOption.map (·.val))
    (some 8)
  checkEq "minimum_lazy_state_id, singletons"
    ((minimumLazyStateId ByteClasses.singletons).toOption.map (·.val)) (some 2048)
  checkEq "SENTINEL_STATES, MIN_STATES" (SENTINEL_STATES, MIN_STATES) (3, 5)

/-! ### The error types -/

def errorTests : TestM Unit := do
  checkEq "BuildError: capacity" (toString (BuildError.insufficientCacheCapacity 619 618))
    "given cache capacity (618) is smaller than minimum required (619)"
  checkEq "BuildError: state ID space"
    (toString (BuildError.insufficientStateIdCapacity ⟨134217728⟩))
    "failed to create LazyStateID from 134217728, which exceeds 134217727"
  checkEq "BuildError: Unicode word boundary" (toString BuildError.unsupportedDfaWordBoundaryUnicode)
    ("unsupported regex feature for DFAs: cannot build lazy DFAs for regexes with Unicode word " ++
     "boundaries; switch to ASCII word boundaries, or heuristically enable Unicode word " ++
     "boundaries or use a different regex engine")
  match Builder.new.build "(" with
  | .error e@(.nfa _) => checkEq "BuildError: NFA" (toString e) "error building NFA"
  | _ => fail "BuildError: NFA" "an unclosed group did not give BuildError.nfa"
  checkEq "CacheError" (toString CacheError.tooManyCacheClears)
    "lazy DFA cache has been cleared too many times"
  checkEq "CacheError: the two constructors are one value"
    (CacheError.tooManyCacheClears == CacheError.badEfficiency) true
  checkEq "StartError: cache" (toString (StartError.cache CacheError.badEfficiency))
    "error computing start state because of cache inefficiency"
  checkEq "StartError: quit" (toString (StartError.quit 0))
    "error computing start state because the look-behind byte \\x00 triggered a quit state"
  checkEq "StartError: anchored" (toString (StartError.unsupportedAnchored .yes))
    "error computing start state because anchored searches are not supported or enabled"
  checkEq "StartError: unanchored" (toString (StartError.unsupportedAnchored .no))
    "error computing start state because unanchored searches are not supported or enabled"
  checkEq "StartError: pattern" (toString (StartError.unsupportedAnchored (.pattern (PatternID.must 3))))
    ("error computing start state because anchored searches for a specific pattern (3) " ++
     "are not supported or enabled")

/-! ### `Config` -/

def configTests : TestM Unit := do
  let c : Hybrid.Config := Hybrid.Config.new
  checkEq "Config defaults"
    (c.getMatchKind == .leftmostFirst, c.getPrefilter.isSome, c.getStartsForEachPattern,
     c.getByteClasses, c.getUnicodeWordBoundary, c.getQuit 0, c.getSpecializeStartStates,
     c.getCacheCapacity, c.getSkipCacheCapacityCheck, c.getMinimumCacheClearCount,
     c.getMinimumBytesPerState)
    (true, false, false, true, false, false, false, 2097152, false, none, none)
  let q : Hybrid.Config := { quitset := some (ByteSet.empty.add 7) }
  checkEq "getQuit" ((List.range 10).map (q.getQuit ·.toUInt8))
    ((List.range 10).map (· == 7))
  -- `prefilter` also decides `specialize_start_states`, when it was not set.
  let some pf := Util.Prefilter.new .leftmostFirst #["foo".toUTF8]
    | fail "Prefilter.new" "no prefilter for foo"
  let withPf := c.prefilter (some pf)
  checkEq "prefilter given, specialize unset" (withPf.getPrefilter.isSome, withPf.specializeStartStates)
    (true, some true)
  let withNone := c.prefilter none
  checkEq "prefilter none, specialize unset: set to false, not left unset"
    (withNone.getPrefilter.isSome, withNone.specializeStartStates, withNone.pre.isSome)
    (false, some false, true)
  let off : Hybrid.Config := { specializeStartStates := some false }
  checkEq "prefilter given, specialize set to false stays"
    ((off.prefilter (some pf)).specializeStartStates) (some false)
  let on : Hybrid.Config := { specializeStartStates := some true }
  checkEq "prefilter none, specialize set to true stays"
    ((on.prefilter none).specializeStartStates) (some true)
  -- `overwrite`: what `o` sets wins; the rest is kept.
  let a : Hybrid.Config :=
    { cacheCapacity := some 10, byteClasses := some false, minimumCacheClearCount := some (some 3) }
  let b : Hybrid.Config := { cacheCapacity := some 20, minimumCacheClearCount := some none }
  let ab := a.overwrite b
  checkEq "overwrite" (ab.getCacheCapacity, ab.getByteClasses, ab.getMinimumCacheClearCount)
    (20, false, none)
  let ba := b.overwrite a
  checkEq "overwrite, other way" (ba.getCacheCapacity, ba.getMinimumCacheClearCount) (10, some 3)
  let keep := (a.prefilter (some pf)).overwrite { cacheCapacity := some 1 }
  checkEq "overwrite keeps the prefilter" (keep.getPrefilter.isSome, keep.specializeStartStates)
    (true, some true)
  -- `Config::new().prefilter(None)` sets the prefilter to none and `specialize` to false, so
  -- overwriting with it drops both.
  let drop := (a.prefilter (some pf)).overwrite (Hybrid.Config.new.prefilter none)
  checkEq "overwrite with `prefilter none` drops the prefilter and specialize"
    (drop.getPrefilter.isSome, drop.specializeStartStates) (false, some false)
  let bld := (Builder.new.configure { cacheCapacity := some 7 }).configure
    { skipCacheCapacityCheck := some true }
  checkEq "Builder.configure keeps both" (bld.config.getCacheCapacity, bld.config.getSkipCacheCapacityCheck)
    (7, true)

/-! ### The corpus -/

/-- `0x` hex or decimal. -/
def corpusByte (s : String) : Except String Nat :=
  if s.startsWith "0x" then
    (s.drop 2).toString.toList.foldlM (init := 0) fun acc c =>
      if c.isDigit then pure (acc * 16 + (c.toNat - '0'.toNat))
      else if 'a' ≤ c && c ≤ 'f' then pure (acc * 16 + (c.toNat - 'a'.toNat + 10))
      else if 'A' ≤ c && c ≤ 'F' then pure (acc * 16 + (c.toNat - 'A'.toNat + 10))
      else throw s!"bad hex digit in {s}"
  else match s.toNat? with
    | some n => pure n
    | none => throw s!"bad byte {s}"

/-- The builder a corpus line's options describe, as the oracle's `hybrid_dfa` sets it up, and
the quit bytes the options name. -/
def hybridBuilder (opts : String) : Except String (Builder × ByteSet) := do
  let mut cfg : Hybrid.Config := {}
  let mut syn : SyntaxConfig := {}
  let mut th : Nfa.Thompson.Config := {}
  let mut quit := ByteSet.empty
  for o in (opts.splitOn ",").filter (· != "-") do
    let (k, v) := match o.splitOn "=" with
      | [k, v] => (k, v)
      | _ => (o, "")
    match k with
    | "all" => cfg := { cfg with matchKind := some .all }
    | "each" => cfg := { cfg with startsForEachPattern := some true }
    | "noclasses" => cfg := { cfg with byteClasses := some false }
    | "uwb" => cfg := { cfg with unicodeWordBoundary := some true }
    | "specialize" => cfg := { cfg with specializeStartStates := some true }
    | "quit" =>
      let (lo, hi) := match v.splitOn ".." with
        | [lo, hi] => (lo, hi)
        | _ => (v, v)
      for b in [(← corpusByte lo) : (← corpusByte hi) + 1] do
        quit := quit.add b.toUInt8
      cfg := { cfg with quitset := some quit }
    | "cap" => cfg := { cfg with cacheCapacity := some (← corpusByte v) }
    | "skipcheck" => cfg := { cfg with skipCacheCapacityCheck := some true }
    | "maxclears" => cfg := { cfg with minimumCacheClearCount := some (some (← corpusByte v)) }
    | "bytesper" => cfg := { cfg with minimumBytesPerState := some (some (← corpusByte v)) }
    | "reverse" => th := { th with reverse := some true }
    | "lineterm" =>
      let b := (← corpusByte v).toUInt8
      syn := { syn with lineTerminator := b }
      th := { th with lookMatcher := some (({} : Leangrep.RegexAutomata.Util.Look.LookMatcher).setLineTerminator b) }
    | "utf8" =>
      syn := { syn with utf8 := false }
      th := { th with utf8 := some false }
    | _ => throw s!"unknown option {o}"
  return (((Builder.new.configure cfg).syntax syn).thompson' th, quit)

/-- The three outcomes of a record. -/
inductive Outcome where
  /-- The build succeeds. -/
  | built (min patternLen stride2 alphabetLen : Nat) (classes : Array Nat)
  /-- The minimum is known and the build fails (the capacity). -/
  | buildFailed (min : Nat) (error : String)
  /-- The quit set stops the minimum from being computed. -/
  | noMinimum (minError error : String)
  deriving BEq, Repr

/-- What the port gives for one line: the minimum query and the build. -/
def outcomeOf (minR : Except BuildError Nat) (built : Except BuildError DFA) : Outcome :=
  match minR, built with
  | .ok m, .ok d =>
    .built m d.patternLen d.stride2 d.classes.alphabetLen
      ((Array.range 256).map fun b => (d.classes.get b.toUInt8).toNat)
  | .ok m, .error e => .buildFailed m (toString e)
  | .error m, .error e => .noMinimum (toString m) (toString e)
  | .error m, .ok _ => .buildFailed 0 s!"built although the minimum query failed: {m}"

/-- A record's outcome. -/
def expectedOutcome (j : Json) : Except String Outcome := do
  if let .ok classes := j.getObjValAs? (Array Nat) "classes" then
    return .built (← j.getObjValAs? Nat "min") (← j.getObjValAs? Nat "pattern_len")
      (← j.getObjValAs? Nat "stride2") (← j.getObjValAs? Nat "alphabet_len") classes
  else if let .ok minError := j.getObjValAs? String "min_error" then
    return .noMinimum minError (← j.getObjValAs? String "error")
  else
    return .buildFailed (← j.getObjValAs? Nat "min") (← j.getObjValAs? String "error")

/-- The NFA a line's builder compiles: captures off, as `build_many` does. -/
def compileNfa (b : Builder) (patterns : Array String) : Except BuildError Nfa.Thompson.NFA :=
  (b.thompson.configure { whichCaptures := some .none }).buildMany patterns |>.mapError .nfa

/-- Categories the corpus has to cover, each with the fewest agreeing lines. -/
def categories : List (String × Nat × (List String → Array String → Outcome → Bool)) :=
  let isBuilt : Outcome → Bool | .built .. => true | _ => false
  let hasWordBoundary (ps : Array String) := ps.any fun p => (p.splitOn "\\b").length > 1
  [("an empty pattern list", 2, fun _ ps _ => ps.isEmpty),
   ("one pattern", 4, fun _ ps o => ps.size == 1 && isBuilt o),
   ("three patterns", 2, fun _ ps o => ps.size == 3 && isBuilt o),
   ("100 patterns", 1, fun os ps o => ps.size == 100 && !os.contains "each" && isBuilt o),
   ("100 patterns, each", 1, fun os ps o => ps.size == 100 && os.contains "each" && isBuilt o),
   ("noclasses", 3, fun os _ o => os.contains "noclasses" && isBuilt o),
   ("reverse", 3, fun os _ o => os.contains "reverse" && isBuilt o),
   ("\\b with uwb", 2, fun os ps o => os.contains "uwb" && hasWordBoundary ps && isBuilt o),
   ("\\b with quit on every byte from 0x80", 2, fun os ps o =>
      os.contains "quit=0x80..0xFF" && hasWordBoundary ps && isBuilt o),
   ("a large Unicode class", 3, fun _ ps o =>
      ps.any (fun p => ["\\p{Greek}", "\\pL", "\\w", "\\p{Han}"].contains p) && isBuilt o),
   ("the capacity error", 4, fun _ _ o =>
      match o with
      | .buildFailed _ e => e.startsWith "given cache capacity ("
      | _ => false),
   ("the Unicode word boundary error", 2, fun _ _ o => match o with | .noMinimum .. => true | _ => false),
   ("cap=0 skipcheck", 2, fun os _ o => os.contains "cap=0" && os.contains "skipcheck" && isBuilt o),
   ("starts for each pattern", 3, fun os _ o => os.contains "each" && isBuilt o),
   ("a quit set", 5, fun os _ o => os.any (·.startsWith "quit=") && isBuilt o)]

def corpusGolden : TestM Unit := do
  let records ← Golden.load "hybrid"
  check "hybrid records" (records.size ≥ 80) s!"{records.size}"
  let mut agreed := 0
  let mut covered : Array Nat := Array.replicate categories.length 0
  let mut quartet : Array (Nat × Bool) := #[]  -- (2 if cap = min, + 1 if skipcheck; built)
  for j in records do
    let r : Except String _ := do
      let opts ← j.getObjValAs? String "options"
      let patterns ← j.getObjValAs? (Array String) "patterns"
      return (opts, patterns, ← expectedOutcome j, ← hybridBuilder opts)
    match r with
    | .error e => fail "hybrid record" s!"{e}: {j.compress}"
    | .ok (opts, patterns, expected, builder, parsedQuit) =>
      let name := s!"hybrid {opts} {patterns.size} patterns {patterns.toList.take 2}"
      match compileNfa builder patterns with
      | .error e => fail name s!"the NFA does not compile: {e}"
      | .ok nfa =>
        let minR := builder.config.getMinimumCacheCapacity nfa
        let viaNfa := outcomeOf minR (builder.buildFromNfa nfa)
        let viaMany := outcomeOf minR (builder.buildMany patterns)
        check s!"{name}: build_from_nfa" (viaNfa == expected)
          s!"got {repr viaNfa}\nexpected {repr expected}"
        check s!"{name}: build_many" (viaMany == expected)
          s!"got {repr viaMany}\nexpected {repr expected}"
        if viaNfa == expected && viaMany == expected then
          agreed := agreed + 1
          let os := opts.splitOn ","
          for ((_, _, p), i) in categories.zipIdx do
            if p os patterns expected then covered := covered.modify i (· + 1)
        -- The quit set: the options' bytes, and every byte from 0x80 when the heuristic is
        -- on and the NFA has a Unicode word boundary. No quit byte shares a class with a byte
        -- that is not one (the quit bytes may share classes with each other).
        if let .ok d := builder.buildFromNfa nfa then
          let mut want := parsedQuit
          if builder.config.getUnicodeWordBoundary && nfa.lookSetAny.containsWordUnicode then
            for b in [0x80:0x100] do want := want.add b.toUInt8
          checkEq s!"{name}: quit set" d.quitset.iter want.iter
          let quitClasses := d.quitset.iter.map (d.classes.get ·)
          let others := ((Array.range 256).map (·.toUInt8)).filter (!d.quitset.contains ·)
            |>.map (d.classes.get ·)
          check s!"{name}: no quit byte shares a class with another byte"
            (quitClasses.all fun c => !others.contains c)
          -- With nothing but a Unicode word boundary in the pattern, the NFA tells no byte from
          -- 0x80 apart from another, so the quit bytes share one class.
          if patterns == #["\\b"] && d.quitset.containsRange 0x80 0xFF && d.classes.alphabetLen < 257 then
            check s!"{name}: the quit bytes from 0x80 share a class"
              ((Array.range 128).all fun i => d.classes.get (0x80 + i).toUInt8 == d.classes.get 0x80)
          checkEq s!"{name}: stride" (d.stride, d.stride2) (1 <<< d.classes.stride2, d.classes.stride2)
        -- A capacity error carries the capacity given and the minimum.
        if let .buildFailed m e := expected then
          let cap := (opts.splitOn ",").filterMap fun o => o.dropPrefix? "cap=" |>.bind (·.toString.toNat?)
          checkEq s!"{name}: the capacity error's text" (some e)
            (cap[0]?.map fun c => s!"given cache capacity ({c}) is smaller than minimum required ({m})")
        -- The pair at the minimum: `cap=min` and `cap=min-1`, each with and without the check.
        if patterns == #["(?P<x>a)(b|c)+d"] then
          let min := match expected with
            | .built m .. | .buildFailed m _ => m
            | .noMinimum .. => 0
          let cap := (opts.splitOn ",").filterMap fun o => o.dropPrefix? "cap=" |>.bind (·.toString.toNat?)
          if let some c := cap[0]? then
            let skip := (opts.splitOn ",").contains "skipcheck"
            let ok := match expected with | .built .. => true | _ => false
            checkEq s!"{name}: fails iff below the minimum without the check" ok (c ≥ min || skip)
            if c == min || c + 1 == min then
              quartet := quartet.push ((if c == min then 2 else 0) + (if skip then 1 else 0), ok)
  check s!"hybrid: at least 60 lines agree ({agreed})" (agreed ≥ 60)
  for ((cat, floor, _), n) in categories.zip covered.toList do
    check s!"hybrid corpus covers {cat}: {n} lines, at least {floor}" (n ≥ floor)
  checkEq "hybrid: the four lines at the minimum and one byte below"
    (quartet.qsort (fun a b => a.1 < b.1) |>.toList)
    [(0, false), (1, true), (2, true), (3, true)]
  -- The corpus line has a group: with captures on the NFA has more states and a larger minimum,
  -- so the lines above show captures are off.
  let pattern := "(?P<x>a)(b|c)+d"
  match (Nfa.Thompson.Compiler.new.configure { whichCaptures := some .all }).buildMany #[pattern],
        (Nfa.Thompson.Compiler.new.configure { whichCaptures := some .none }).buildMany #[pattern] with
  | .ok withCaps, .ok noCaps =>
    checkEq "captures change the NFA's size"
      (decide (withCaps.states.size > noCaps.states.size)) true
    checkEq "captures change the minimum"
      (decide ((Hybrid.Config.new.getMinimumCacheCapacity withCaps).toOption.getD 0 >
               (Hybrid.Config.new.getMinimumCacheCapacity noCaps).toOption.getD 0)) true
  | _, _ => fail "captures" "the pattern does not compile"

/-! ### Other `dfa.rs` and `tests/hybrid/api.rs` checks of the build -/

def buildTests : TestM Unit := do
  -- `unicode_word_implicitly_works`: quit on every byte from 0x80 enables `\b` without the flag.
  let mut q := ByteSet.empty
  for b in [0x80:0x100] do q := q.add b.toUInt8
  let cfg : Hybrid.Config := { quitset := some q }
  check "unicode_word_implicitly_works builds" ((Builder.new.configure cfg).build "\\b").toBool
  -- The same quit set without a Unicode word boundary in the pattern changes nothing.
  checkEq "quit set kept when the NFA has no Unicode word boundary"
    (match (Builder.new.configure cfg).build "a" with | .ok d => d.quitset.iter.size | .error _ => 0) 128
  -- Accessors.
  match DFA.newMany #["foo", "bar"] with
  | .error e => fail "DFA.new_many" (toString e)
  | .ok d =>
    checkEq "accessors" (d.patternLen, d.stride, d.memoryUsage, d.getConfig.getCacheCapacity,
      d.getNfa.patternLen, d.byteClasses.alphabetLen == d.classes.alphabetLen)
      (2, 1 <<< d.stride2, 0, 2097152, 2, true)
    checkEq "cache capacity is the configured one when it is large enough" d.cacheCapacity 2097152
  -- With the check skipped, the capacity is the minimum, not the (too small) configured one.
  let small : Hybrid.Config := { cacheCapacity := some 0, skipCacheCapacityCheck := some true }
  match (Builder.new.configure small).build "a", DFA.new "a" with
  | .ok d, .ok d0 =>
    checkEq "skipcheck forces the minimum" (some d.cacheCapacity)
      ((Hybrid.Config.getMinimumCacheCapacity {} d0.nfa).toOption)
  | _, _ => fail "skipcheck forces the minimum" "build failed"
  check "DFA.new_many" (DFA.newMany #[]).toBool
  check "always_match builds" DFA.alwaysMatch.toBool
  check "never_match builds" DFA.neverMatch.toBool
  match DFA.new "(?-u)\\xFF" with
  | .error e => checkEq "a pattern that is not UTF-8 does not compile by default" (toString e) "error building NFA"
  | .ok _ => fail "(?-u)\\xFF" "compiled with the default syntax"


/-! ### Walks (P17.2) -/

open Leangrep.RegexAutomata.Util (SparseSets)
open Leangrep.RegexAutomata.Util.Determinize (State StateBuilderEmpty)
open Leangrep.RegexAutomata.Util.Start (Start)

def unhex (s : String) : ByteArray :=
  let d (c : Char) := if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10
  let cs := s.toList.toArray
  ⟨(Array.range (cs.size / 2)).map fun i => (d cs[2 * i]! * 16 + d cs[2 * i + 1]!).toUInt8⟩

/-- What a walk observed: the IDs, `(index, match_len, patterns)` of each match state, the
error's text, and the cache's clear count after it. -/
structure Walk where
  ids : Array LazyStateID := #[]
  found : Array (Nat × Nat × Array Nat) := #[]
  error : Option String := none
  clears : Nat := 0
  deriving Inhabited

/-- The oracle's `walk`: `start_state` (by the input's configuration), `next_state` on each byte
of the span (from its end when `rev`) and `next_eoi_state`; each match state is read at once. -/
def walkBytes (dfa : DFA) (rev : Bool) (input : Input) : StateM Cache Walk := do
  let config := if rev then Leangrep.RegexAutomata.Util.Start.Config.fromInputReverse input else Leangrep.RegexAutomata.Util.Start.Config.fromInputForward input
  let note (w : Walk) (sid : LazyStateID) : StateM Cache Walk := do
    let cache ← get
    if sid.isMatch then
      let n := dfa.matchLen cache sid
      let pids := (Array.range n).map fun k => (dfa.matchPattern cache sid k).asUsize
      return { w with ids := w.ids.push sid, found := w.found.push (w.ids.size, n, pids) }
    return { w with ids := w.ids.push sid }
  let sp := input.span
  let bytes : Array UInt8 := (Array.range (sp.end - sp.start)).map fun i =>
    if rev then input.haystack[sp.end - 1 - i]! else input.haystack[sp.start + i]!
  match ← (dfa.startState config).run with
  | .error e => return { error := some (toString e), clears := (← get).clearCount }
  | .ok sid0 =>
    let mut w ← note {} sid0
    let mut sid := sid0
    for b in bytes do
      match ← (dfa.nextState sid b).run with
      | .ok n =>
        sid := n
        w ← note w sid
      | .error e => return { w with error := some (toString e), clears := (← get).clearCount }
    match ← (dfa.nextEoiState sid).run with
    | .ok n => w ← note w n
    | .error e => w := { w with error := some (toString e) }
    return { w with clears := (← get).clearCount }

/-- A walk line's options (the oracle's `hybrid_walk`). -/
structure WalkSpec where
  rev : Bool := false
  anchored : Anchored := .no
  span : Option (Nat × Nat) := none
  win : Nat := 0
  hay : ByteArray := .empty
  thens : Array ByteArray := #[]
  reset : Bool := false

def parseWalkOpts (s : String) : Except String WalkSpec := do
  let mut w : WalkSpec := {}
  for o in (s.splitOn ",").filter (· != "-") do
    let (k, v) := match o.splitOn "=" with
      | [k, v] => (k, v)
      | _ => (o, "")
    match k with
    | "rev" => w := { w with rev := true }
    | "anch" =>
      if v == "yes" then w := { w with anchored := .yes }
      else w := { w with anchored := .pattern (PatternID.must (← corpusByte v)) }
    | "span" =>
      match v.splitOn ".." with
      | [lo, hi] => w := { w with span := some (← corpusByte lo, ← corpusByte hi) }
      | _ => throw s!"bad span {v}"
    | "win" => w := { w with win := ← corpusByte v }
    | "hay" => w := { w with hay := unhex v }
    | "then" => w := { w with thens := w.thens.push (unhex v) }
    | "reset" => w := { w with reset := true }
    | _ => throw s!"unknown walk option {o}"
  return w

/-- Run a spec on a cache: the first walk (the whole haystack with the window's start, over
the span), then each `then` haystack whole, after a `reset` if the spec has one. -/
def runSpec (dfa : DFA) (spec : WalkSpec) (cache : Cache) : Array Walk × Cache := Id.run do
  let mut cache := cache
  let sp := spec.span.getD (spec.win, spec.hay.size)
  let input : Input := { Input.new spec.hay with
    span := ⟨sp.1, sp.2⟩, anchored := spec.anchored, haystackStart := spec.win }
  let (w, c) := (walkBytes dfa spec.rev input).run cache
  cache := c
  let mut walks := #[w]
  for h in spec.thens do
    if spec.reset then cache := cache.reset dfa
    let input : Input := { Input.new h with anchored := spec.anchored }
    let (w, c) := (walkBytes dfa spec.rev input).run cache
    cache := c
    walks := walks.push w
  return (walks, cache)

def idStr (sid : LazyStateID) : String := toString (repr sid)

/-- What a state is, apart from its ID: the clearing changes IDs (D-031) but not this. -/
def kind (sid : LazyStateID) : Bool × Bool × Bool := (sid.isMatch, sid.isDead, sid.isQuit)

/-- The cache against the determinizer. The sentinels are the dead state and loop to
themselves; the map holds the dead state under the dead ID and every other state under its
ID, tags included; the table has a row per state; and every transition that is known is the one
`Util.Determinize.next` computes (a quit byte goes to the quit state, an empty state to the dead
one). `none` if all hold, else what failed. -/
def cacheInvariants (dfa : DFA) (cache : Cache) : Option String := Id.run do
  let stride := dfa.stride
  let n := cache.states.size
  if cache.trans.size != n * stride then return some s!"trans has {cache.trans.size}, {n} states"
  if n < 3 then return some "fewer than three states"
  for i in [0:3] do
    if !(cache.states[i]! == State.dead) then return some s!"sentinel {i} is not the dead state"
    let own := [dfa.unknownId, dfa.deadId, dfa.quitId][i]!
    for c in [0:dfa.classes.alphabetLen] do
      if cache.trans[i * stride + c]! != own then return some s!"sentinel {i} does not loop (class {c})"
  if cache.statesToId.get? State.dead != some dfa.deadId then return some "the dead state is not mapped to the dead ID"
  if cache.statesToId.size != n - 2 then return some s!"map has {cache.statesToId.size}, {n} states"
  for i in [3:n] do
    let st := cache.states[i]!
    match cache.statesToId.get? st with
    | none => return some s!"state {i} is not in the map"
    | some id =>
      if id.asUsizeUntagged != i * stride then return some s!"state {i} is mapped to {repr id}"
      if id.isMatch != st.isMatch then return some s!"state {i}: the ID's match tag is wrong"
  let mut sparses := SparseSets.new dfa.nfa.states.size
  for i in [3:n] do
    for unit in dfa.classes.representatives do
      let t := cache.trans[i * stride + dfa.classes.getByUnit unit]!
      if t.isUnknown then continue
      if let .u8 b := unit then
        if dfa.quitset.contains b then
          if t != dfa.quitId then return some s!"state {i}, byte {b}: a quit byte does not go to the quit state"
          continue
      let (builder, sp, _) := Leangrep.RegexAutomata.Util.Determinize.next dfa.nfa
        dfa.config.getMatchKind sparses {} cache.states[i]! unit StateBuilderEmpty.new
      sparses := sp
      let want := builder.toState
      if want == State.dead then
        if t != dfa.deadId then return some s!"state {i}, {repr unit}: expected the dead ID, got {repr t}"
      else
        let j := t.asUsizeUntagged / stride
        if j ≥ n then return some s!"state {i}, {repr unit}: {repr t} is beyond the table"
        if !(cache.states[j]! == want) then return some s!"state {i}, {repr unit}: wrong state {j}"
        if t.isMatch != want.isMatch then return some s!"state {i}, {repr unit}: wrong match tag"
  for s in cache.starts do
    if !s.isUnknown then
      if s.asUsizeUntagged / stride ≥ n || s.asUsizeUntagged % stride != 0 then
        return some s!"start {repr s} is not a valid ID"
  return none

/-- A record's walk, as the oracle wrote it. -/
structure RecWalk where
  ids : Array String
  found : Array (Nat × Nat × Array Nat)
  clears : Nat
  error : Option String

def parseFound (arr : Array Json) : Except String (Array (Nat × Nat × Array Nat)) :=
  arr.mapM fun m => do
    let a ← m.getArr?
    let i ← a[0]!.getNat?
    let len ← a[1]!.getNat?
    let pids ← (← a[2]!.getArr?).mapM (·.getNat?)
    return (i, len, pids)

def parseWalk (j : Json) : Except String RecWalk := do
  return { ids := ← j.getObjValAs? (Array String) "ids"
           found := ← parseFound (← j.getObjValAs? (Array Json) "matches")
           clears := ← j.getObjValAs? Nat "clears"
           error := (j.getObjValAs? String "error").toOption }

/-- The raw value of `LazyStateID(n)`. -/
def idOfStr (s : String) : Nat :=
  ((s.dropWhile (· != '(')).drop 1 |>.takeWhile (· != ')')).toString.toNat!

/-- The kind of the state a record's ID names (its tag bits). -/
def kindOfStr (s : String) : Bool × Bool × Bool :=
  kind (LazyStateID.newUnchecked (idOfStr s))

/-- A DFA with the smallest cache. -/
def tiny (b : Builder) : Builder :=
  b.configure { cacheCapacity := some 0, skipCacheCapacityCheck := some true }

def hasOpt (opts : String) (o : String) : Bool := (opts.splitOn ",").contains o
def hasOptPrefix (opts : String) (o : String) : Bool := (opts.splitOn ",").any (·.startsWith o)

def walkGolden : TestM Unit := do
  let records ← Golden.load "hybrid-walk"
  check "hybrid-walk records" (records.size ≥ 700) s!"{records.size}"
  let mut exact := 0          -- records that agree ID for ID
  let mut exactDefault := 0   -- ... at the default capacity (no `cap=`)
  let mut clearedTiny := 0    -- records on `cap=0 skipcheck` that clear, agreeing ID for ID
  let mut cleared := 0        -- records whose cache cleared or gave up, agreeing ID for ID
  let mut chained := 0
  let mut chainedExact := 0
  let mut resets := 0
  let mut buildErrors := 0
  let mut tinyAgain := 0      -- default-capacity records walked again on the smallest cache
  let mut cats : Std.HashMap String Nat := {}
  let bump (m : Std.HashMap String Nat) (k : String) := m.insert k (m.getD k 0 + 1)
  for j in records do
    let r : Except String _ := do
      let opts ← j.getObjValAs? String "options"
      let wopts ← j.getObjValAs? String "walk_options"
      let patterns ← j.getObjValAs? (Array String) "patterns"
      return (opts, wopts, patterns, ← hybridBuilder opts, ← parseWalkOpts wopts)
    match r with
    | .error e => fail "hybrid-walk record" s!"{e}: {j.compress}"
    | .ok (opts, wopts, patterns, (builder, _), spec) =>
      let name := s!"walk {opts} / {wopts} / {patterns.toList.take 2}"
      let built := builder.buildMany patterns
      if let .ok be := j.getObjValAs? String "build_error" then
        buildErrors := buildErrors + 1
        match built with
        | .ok _ => fail name "built although the oracle's build failed"
        | .error e => checkEq s!"{name}: build error" (toString e) be
        check s!"{name}: the build error is the Unicode word boundary one"
          (be == toString BuildError.unsupportedDfaWordBoundaryUnicode)
        continue
      let .ok dfa := built | fail name s!"the build failed: {built.toOption.isNone}"; continue
      let recWalks ← match (j.getObjValAs? (Array Json) "walks") >>= (·.mapM parseWalk) with
        | .ok w => pure w
        | .error e => fail name s!"bad record: {e}"; continue
      checkEq s!"{name}: memory usage of a new cache" (Cache.new dfa).memoryUsage
        (← match j.getObjValAs? Nat "mem0" with | .ok n => pure n | .error _ => pure 0)
      let (walks, cache) := runSpec dfa spec (Cache.new dfa)
      if let some msg := cacheInvariants dfa cache then fail s!"{name}: cache" msg
      checkEq s!"{name}: number of walks" walks.size recWalks.size
      let rustClears := recWalks.any (·.clears > 0)
      let giveUps := hasOptPrefix opts "maxclears"
      -- A cache that never cleared and one that did (or gave up): since the stack's capacity is
      -- modelled (PR-13) every record agrees with Rust ID for ID, and in the clear count.
      let plain := !rustClears && !giveUps
      let mut ok := true
      for (w, rw) in walks.zip recWalks do
        let got := w.ids.map idStr
        if got != rw.ids || w.found != rw.found || w.error != rw.error || w.clears != rw.clears then
          ok := false
          fail name s!"ID for ID: got {got.toList} {w.found.toList} {w.error} clears {w.clears}\nexpected {rw.ids.toList} {rw.found.toList} {rw.error} clears {rw.clears}"
      if ok then
        exact := exact + 1
        if !hasOptPrefix opts "cap=" then exactDefault := exactDefault + 1
        if !plain then
          cleared := cleared + 1
          if hasOpt opts "cap=0" && !giveUps then clearedTiny := clearedTiny + 1
        if walks.size > 1 then
          chained := chained + 1
          chainedExact := chainedExact + 1
          if spec.reset then
            resets := resets + 1
            -- The second walk is the one a new cache gives.
            let input : Input := { Input.new spec.thens[0]! with anchored := spec.anchored }
            let (fresh, _) := ((walkBytes dfa spec.rev input).run (Cache.new dfa))
            checkEq s!"{name}: after reset, a new cache's IDs" (walks[1]!.ids.map idStr) (fresh.ids.map idStr)
        -- The same walks on the smallest cache: the same kinds (the clears lose nothing).
        if plain && !hasOpt opts "cap=0" && !hasOptPrefix opts "cap=" then
          match (tiny builder).buildMany patterns with
          | .error e => fail s!"{name}: tiny build" (toString e)
          | .ok tdfa =>
            let (tw, tcache) := runSpec tdfa spec (Cache.new tdfa)
            if let some msg := cacheInvariants tdfa tcache then fail s!"{name}: tiny cache" msg
            let same := tw.size == walks.size && (tw.zip walks).all fun (a, b) =>
              a.ids.map kind == b.ids.map kind && a.found == b.found && a.error == b.error
            check s!"{name}: the smallest cache gives the same kinds and found" same
            tinyAgain := tinyAgain + 1
      -- Coverage of the corpus, counted from what the lines say.
      let each := hasOpt opts "each"
      if ok then
        cats := bump cats "exact"
        if hasOpt opts "specialize" then cats := bump cats "specialize"
        if each && hasOptPrefix wopts "anch=" then cats := bump cats "each anchored"
        if each && (wopts.splitOn ",").any (fun o => (o.dropPrefix? "anch=").any fun n =>
            (n.toString.toNat?).any (· ≥ patterns.size)) then cats := bump cats "pattern out of range"
        if hasOptPrefix opts "quit=" then cats := bump cats "quit"
        -- The look-behind byte of the first walk, and what the patterns assert.
        let sp := spec.span.getD (spec.win, spec.hay.size)
        let lb : Option UInt8 :=
          if spec.rev then spec.hay[sp.2]? else if sp.1 == spec.win then none else spec.hay[sp.1 - 1]?
        let word := patterns.any fun p => (p.splitOn "\\b").length > 1 || (p.splitOn "\\B").length > 1
        let line := patterns.any fun p => (p.splitOn "(?m)").length > 1 || (p.splitOn "(?Rm)").length > 1
          || (p.splitOn "(?mR)").length > 1
        match lb with
        | none => if word || line then cats := bump cats "no look-behind byte"
        | some b =>
          if word && Leangrep.RegexSyntax.isWordByte b then cats := bump cats "word look-behind, word assertion"
          if word && !Leangrep.RegexSyntax.isWordByte b && b != 10 && b != 13 && b != 0 then
            cats := bump cats "non-word look-behind, word assertion"
          if line && b == 10 then cats := bump cats "LF look-behind, line assertion"
          if line && b == 13 then cats := bump cats "CR look-behind, line assertion"
          if line && b == 0 && hasOptPrefix opts "lineterm=" then cats := bump cats "custom terminator look-behind"
        if hasOptPrefix wopts "win=" then cats := bump cats "window"
        if hasOpt wopts "rev" then cats := bump cats "reverse walk"
        if hasOpt opts "all" then cats := bump cats "match kind all"
        if hasOptPrefix wopts "span=" then cats := bump cats "span"
        if walks.any (·.found.size > 1) then cats := bump cats "several found"
        if walks.any (·.error.any (·.startsWith "error computing start state because the look-behind byte")) then
          cats := bump cats "quit start error"
        if walks.any (·.ids.any (·.isQuit)) then cats := bump cats "quit state reached"
        if walks.any (·.ids.any (·.isDead)) then cats := bump cats "dead state reached"
        if walks.any (·.ids.any (·.isStart)) then cats := bump cats "start state tagged"
  check s!"hybrid-walk: at least 150 default-capacity records agree ID for ID ({exactDefault} of {exact} exact)"
    (exactDefault ≥ 150)
  check s!"hybrid-walk: at least 20 `cap=0 skipcheck` records that clear agree ID for ID, and in the clear count ({clearedTiny}; {cleared} in all that cleared or gave up)"
    (clearedTiny ≥ 20 && cleared ≥ 90)
  check s!"hybrid-walk: at least 10 chained records agree ID for ID in both walks ({chainedExact})" (chainedExact ≥ 10)
  check s!"hybrid-walk: at least 4 reset records ({resets})" (resets ≥ 4)
  check s!"hybrid-walk: Unicode word boundary build errors recorded ({buildErrors})" (buildErrors ≥ 2)
  check s!"hybrid-walk: at least 150 records walked again on the smallest cache ({tinyAgain})" (tinyAgain ≥ 150)
  for (cat, floor) in [("specialize", 9), ("each anchored", 6), ("pattern out of range", 2), ("quit", 8),
      ("window", 8), ("reverse walk", 20), ("match kind all", 4), ("span", 20), ("several found", 2),
      ("quit start error", 2), ("quit state reached", 4), ("dead state reached", 20),
      ("start state tagged", 9), ("no look-behind byte", 6), ("word look-behind, word assertion", 6),
      ("non-word look-behind, word assertion", 6), ("LF look-behind, line assertion", 4),
      ("CR look-behind, line assertion", 2), ("custom terminator look-behind", 2)] do
    check s!"hybrid-walk covers {cat}: {cats.getD cat 0}, at least {floor}" (cats.getD cat 0 ≥ floor)

/-! ### Clearing, the saved source, reset, the give-up policies, search progress -/

/-- The patterns' DFA under options, which must build. -/
def mkDfa (opts : String) (patterns : Array String) : TestM (Option DFA) := do
  match hybridBuilder opts with
  | .error e => fail s!"mkDfa {opts}" e; return none
  | .ok (b, _) =>
    match b.buildMany patterns with
    | .ok d => return some d
    | .error e => fail s!"mkDfa {opts} {patterns}" (toString e); return none

def walkOn (dfa : DFA) (cache : Cache) (hay : String) (rev := false) (anchored := Anchored.no) :
    Walk × Cache :=
  (walkBytes dfa rev { Input.new hay.toUTF8 with anchored }).run cache

def kindsOf (w : Walk) : List (Bool × Bool × Bool) := (w.ids.map kind).toList

/-- `n` letters from `abcx`, from a fixed-seed linear congruential generator. -/
def lcgHay (n : Nat) : String := Id.run do
  let mut x := 12345
  let mut out := ""
  for _ in [0:n] do
    x := (x * 1103515245 + 12345) % 2147483648
    out := out.push ("abcx".toList[(x / 65536) % 4]!)
  return out

/-- A clear on an unknown edge, with the source saved across it, and the source's old offset
reused by another state. Over a range of capacities (the smallest cache holds five states of
the worst size, and these states are small, so the clear comes a few states later): walk `abcde`,
then walk `abcxe` from the start state again (a different outgoing edge from the saved
source), on the same cache. Each walk gives what an unbounded cache gives, in kinds, matches
and pattern, and the cache is consistent after each. At least one capacity clears in the
middle of a walk. -/
def clearTests : TestM Unit := do
  let pats := #["abcde", "abcx"]
  let some big ← mkDfa "all" pats | return
  let hays := ["zabcdez", "abcxabcde", "xabcxe", "abcdeabcx"]
  let baseline := hays.map fun h => kindsOf (walkOn big (Cache.new big) h).1
  let mut clearedMid := 0
  let mut caps := 0
  -- With start states tagged (`specialize`) as well: the saved source may be the start state,
  -- which has to be re-added with its tag.
  for opts in ["cap=0,skipcheck,all", "cap=0,skipcheck,all,specialize"] do
    let some t0 ← mkDfa opts pats | return
    for cap in [0:3000:7] do
      let dfa := { t0 with cacheCapacity := max cap t0.cacheCapacity }
      caps := caps + 1
      let mut cache := Cache.new dfa
      for (h, base) in hays.zip baseline do
        let (w, c) := walkOn dfa cache h
        cache := c
        checkEq s!"{opts} cap {cap}: {h}: kinds" (kindsOf w) base
        if hasOpt opts "specialize" then
          check s!"{opts} cap {cap}: {h}: the start state is tagged" (w.ids[0]!.isStart)
        if let some msg := cacheInvariants dfa cache then fail s!"cap {cap}: {h}: cache" msg
      if cache.clearCount > 0 then clearedMid := clearedMid + 1
  check s!"a clear in the middle of walks at some capacity ({clearedMid} of {caps})" (clearedMid ≥ 40)
  -- The saved source, white box. Five states fit (three sentinels, then the start state and
  -- one more), so adding the third non-sentinel state clears and re-adds the source.
  let some d ← mkDfa "cap=0,skipcheck" #["abcd"] | return
  let mut found := false
  for cap in [0:2000] do
    if found then break
    let dfa := { d with cacheCapacity := max cap d.cacheCapacity }
    let mut cache := Cache.new dfa
    let input := Input.new "abcd".toUTF8
    -- The start state, then `a`, `b`: stop at the first step that clears the cache.
    let (r0, c0) := (dfa.startState (Leangrep.RegexAutomata.Util.Start.Config.fromInputForward input)).runOn cache
    cache := c0
    let .ok s0 := r0 | continue
    let mut sid := s0
    for b in ["a".toUTF8[0]!, "b".toUTF8[0]!, "c".toUTF8[0]!] do
      if found then break
      let before := cache.clearCount
      let srcState := dfa.getCachedState cache sid
      let (r, c) := (dfa.nextState sid b).runOn cache
      cache := c
      let .ok n := r | break
      if cache.clearCount == before + 1 then
        -- The source is back in the table (under a new ID), the saver is empty, and its
        -- transition on `b` is the state returned.
        found := true
        check s!"cap {cap}: the saver is empty after a clear" (match cache.stateSaver with | .none => true | _ => false)
        let srcIds := (Array.range cache.states.size).filter fun i => cache.states[i]! == srcState
        check s!"cap {cap}: the source state is in the table once" (srcIds.size == 1)
        if let some i := srcIds[0]? then
          let row := cache.trans[i * dfa.stride + (dfa.classes.get b).toNat]!
          checkEq s!"cap {cap}: the source's transition is the state returned" (idStr row) (idStr n)
        if let some msg := cacheInvariants dfa cache then fail s!"cap {cap}: cache after the clear" msg
      sid := n
  check "the saved source: a capacity clears on an unknown edge" found
  -- The companion: a cache so full that a new state does not fit, and an unknown edge whose
  -- destination exists. Rust saves the source then (the state builder does not fit), finds the
  -- destination and clears nothing: the count stays, the saver is emptied, and the transition
  -- is written on the source's own row. Walk a long haystack on caches of many sizes and count
  -- the edges of that kind.
  let mut pressure := 0
  let hayP := lcgHay 120
  for pat in ["[a-c]{1,6}x", "(a|b|c)*c(a|b|c){3}x"] do
    let some e ← mkDfa "cap=0,skipcheck" #[pat] | return
    for cap in [0:2500:11] do
      let dfa := { e with cacheCapacity := max cap e.cacheCapacity }
      let input := Input.new hayP.toUTF8
      let mut cache := Cache.new dfa
      let (r0, c0) := (dfa.startStateForward input).runOn cache
      cache := c0
      let .ok s0 := r0 | continue
      let mut sid := s0
      for b in hayP.toUTF8 do
        let isUnknownEdge := (cache.trans[sid.asUsizeUntagged + (dfa.classes.get b).toNat]!).isUnknown
        let (r, c) := (dfa.nextState sid b).runOn cache
        let .ok n := r | break
        if isUnknownEdge && c.clearCount == cache.clearCount && c.states.size == cache.states.size then
          -- The destination existed. Did a new state of its size fit?
          if !dfa.stateFitsInCache cache (dfa.getCachedState cache n).memoryUsage then
            pressure := pressure + 1
            check s!"{pat} cap {cap}: destination exists under pressure: the saver is empty"
              (match c.stateSaver with | .none => true | _ => false)
            checkEq s!"{pat} cap {cap}: the transition is written on the source's row"
              (idStr (c.trans[sid.asUsizeUntagged + (dfa.classes.get b).toNat]!)) (idStr n)
        cache := c
        sid := n
      if let some msg := cacheInvariants dfa cache then fail s!"{pat} cap {cap}: cache" msg
  check s!"edges whose destination exists while a new state does not fit ({pressure})" (pressure ≥ 3)

/-- `reset_cache` onto a DFA with another stride and pattern count: a new cache's. -/
def resetTests : TestM Unit := do
  let some d1 ← mkDfa "noclasses" #["foo", "(?i)bar"] | return
  let some d2 ← mkDfa "each,specialize" #["a+b", "b+c", "x"] | return
  check "the two DFAs differ in stride and in pattern count"
    (d1.stride != d2.stride && d1.patternLen != d2.patternLen)
  let (_, populated) := walkOn d1 (Cache.new d1) "foo BAR foo"
  check "the first cache has more than the sentinels" (populated.states.size > 3)
  let reset := populated.reset d2
  let fresh := Cache.new d2
  checkEq "reset: transitions" (reset.trans.map idStr) (fresh.trans.map idStr)
  checkEq "reset: starts" (reset.starts.map idStr) (fresh.starts.map idStr)
  checkEq "reset: states" (reset.states.map (·.bytes.data)) (fresh.states.map (·.bytes.data))
  checkEq "reset: clear count, saver, progress"
    (reset.clearCount, reset.progress.isNone, match reset.stateSaver with | .none => true | _ => false) (0, true, true)
  checkEq "reset: the sparse sets fit the new NFA" reset.sparses.set1.capacity d2.nfa.states.size
  -- Rust's `reset` keeps the `stack` Vec, so its capacity (PR-13, A-23): the one term in which
  -- a reset cache differs from a new one.
  checkEq "reset: the stack's capacity is kept" reset.stackCapacity populated.stackCapacity
  checkEq "reset: memory usage" reset.memoryUsage (fresh.memoryUsage + populated.stackCapacity * ID_SIZE)
  checkEq "reset: no cache left over" (cacheInvariants d2 reset) none
  -- Walks on both give the same: IDs, matches, clears.
  for (h, anchored) in [("aab bbc x", Anchored.no), ("aab", .pattern (PatternID.must 1)),
      ("bbc", .pattern (PatternID.must 1)), ("xx", .yes)] do
    let (a, ca) := walkOn d2 reset h (anchored := anchored)
    let (b, cb) := walkOn d2 fresh h (anchored := anchored)
    checkEq s!"reset then walk {h}: IDs" (a.ids.map idStr) (b.ids.map idStr)
    checkEq s!"reset then walk {h}: matches" a.found b.found
    checkEq s!"reset then walk {h}: clears" (ca.clearCount) (cb.clearCount)
  -- Reset also clears a cache that has cleared before, and the progress.
  let some t ← mkDfa "cap=0,skipcheck" #["a+b", "foo"] | return
  let ((), c) := (Cache.searchStart 3 *> Cache.searchUpdate 9).run (walkOn t (Cache.new t) "aab aab foo foo ab ab").2 |>.run
  let c := c.reset t
  checkEq "reset after clears: count and progress" (c.clearCount, c.progress.isNone, c.bytesSearched) (0, true, 0)

/-- `try_clear_cache`'s decision, and what the search progress feeds it. -/
def policyTests : TestM Unit := do
  -- A haystack that visits many states of `[abc]*[ab][abc]{7}x` (up to 2^8): the smallest cache clears a
  -- few times on it.
  let pats := #["[abc]*[ab][abc]{7}x", "foo", "bar"]
  let hay := lcgHay 1500
  let some dn ← mkDfa "cap=0,skipcheck" pats | return
  let (wn, cn) := walkOn dn (Cache.new dn) hay
  check s!"policy: the haystack makes the smallest cache clear at least 4 times ({cn.clearCount})"
    (wn.error.isNone && cn.clearCount ≥ 4)
  -- `minimum_cache_clear_count` 0 and no `minimum_bytes_per_state`: the first clear fails.
  let some d0 ← mkDfa "cap=0,skipcheck,maxclears=0" pats | return
  let (w, c) := walkOn d0 (Cache.new d0) hay
  checkEq "maxclears=0: gives up" w.error (some "lazy DFA cache has been cleared too many times")
  checkEq "maxclears=0: the cache was not cleared" c.clearCount 0
  check "maxclears=0: the states built before the error are kept" (c.states.size > 3)
  checkEq "maxclears=0: the cache is consistent" (cacheInvariants d0 c) none
  -- The next call observes them: a known transition still works, an unknown one gives up again.
  let (w2, c2) := walkOn d0 c hay
  checkEq "maxclears=0: the second walk gives up too" w2.error w.error
  check "maxclears=0: the second walk reuses the states" (c2.states.size == c.states.size)
  -- A start state that cannot be cached (nothing more fits and the DFA may not clear): the
  -- error is `gave_up` at the span's start going forward and at its end going back.
  let tight := { d0 with cacheCapacity := c.memoryUsage }
  let (rf, _) := (tight.startStateForward { Input.new "ab".toUTF8 with anchored := .yes }).runOn c
  checkEq "start state that cannot be cached, forward: gave_up at the start"
    (match rf with | .error e => e.kind == .gaveUp 0 | .ok _ => false) true
  let (rr, _) := (tight.startStateReverse { Input.new "ab".toUTF8 with anchored := .yes, span := ⟨0, 1⟩ }).runOn c
  checkEq "start state that cannot be cached, reverse: gave_up at the end"
    (match rr with | .error e => e.kind == .gaveUp 1 | .ok _ => false) true
  -- A larger count: it clears that many times, then gives up.
  let some d2 ← mkDfa "cap=0,skipcheck,maxclears=2" pats | return
  let (w, c) := walkOn d2 (Cache.new d2) hay
  checkEq "maxclears=2: gives up" w.error (some "lazy DFA cache has been cleared too many times")
  checkEq "maxclears=2: after two clears" c.clearCount 2
  -- With `minimum_bytes_per_state`: it goes on while the bytes searched since the last clear are
  -- at least that many per state, and gives up when fewer.
  let some db ← mkDfa "cap=0,skipcheck,maxclears=1,bytesper=10" pats | return
  -- A search loop moves the progress on at each byte (P17.3 does this); `step` is how far.
  let runStep (step : Nat) : Walk × Cache :=
    let act : StateM Cache Walk := do
      Cache.searchStart 0
      let input := Input.new hay.toUTF8
      let .ok s0 ← (db.startStateForward input).run | return {}
      let mut sid := s0
      let mut i := 0
      let mut w : Walk := { ids := #[s0] }
      for b in hay.toUTF8 do
        i := i + 1
        Cache.searchUpdate (i * step)
        match ← (db.nextState sid b).run with
        | .ok n =>
          sid := n
          w := { w with ids := w.ids.push n }
        | .error e => return { w with error := some (toString e), clears := (← get).clearCount }
      return { w with clears := (← get).clearCount }
    act.run (Cache.new db)
  -- Far enough each byte: the bytes since the last clear pass ten per state, and it goes on.
  let (wMany, cMany) := runStep 1000
  checkEq "bytesper: plenty searched, no error" wMany.error none
  check s!"bytesper: plenty searched, the cache clears past the limit ({cMany.clearCount})" (cMany.clearCount ≥ 2)
  -- Not moving: no bytes since the clear, so it gives up at the second clear.
  let (wFew, cFew) := runStep 0
  checkEq "bytesper: little searched, gives up" wFew.error (some "lazy DFA cache has been cleared too many times")
  checkEq "bytesper: little searched, after one clear" cFew.clearCount 1
  checkEq "bytesper: the cache is consistent" (cacheInvariants db cFew) none
  -- `search_total_len` and `clear_cache`'s bookkeeping.
  let some t ← mkDfa "cap=0,skipcheck" #["a+b", "foo"] | return
  let c := Cache.new t
  let ((), c) := (Cache.searchStart 5).run c |>.run
  let ((), c) := (Cache.searchUpdate 12).run c |>.run
  checkEq "search_total_len, forward" c.searchTotalLen 7
  let ((), c) := (Cache.searchFinish 15).run c |>.run
  checkEq "search_finish: counted, no search in progress" (c.searchTotalLen, c.progress.isNone, c.bytesSearched) (10, true, 10)
  let ((), c) := (Cache.searchStart 30).run c |>.run
  let ((), c) := (Cache.searchUpdate 25).run c |>.run
  checkEq "search_total_len, reverse (start above position)" c.searchTotalLen (10 + 5)
  let ((), c) := (Cache.searchStart 2).run c |>.run
  checkEq "search_start finishes the previous search" (c.bytesSearched, c.progress.map (·.start)) (15, some 2)
  let ((), c) := (Cache.searchUpdate 8).run c |>.run
  let (r, c) := (Lazy.clearCache t).runOn c
  checkEq "clear_cache: ok" r.toOption.isSome true
  checkEq "clear_cache: bytes searched reset, the search restarts where it is, one clear"
    (c.bytesSearched, c.progress.map (·.start), c.progress.map (·.pos), c.clearCount, c.searchTotalLen)
    (0, some 8, some 8, 1, 0)

/-- A start state is computed once and stored in the start table, at the index of its `Start`
configuration and anchored mode. -/
def startTableTests : TestM Unit := do
  let some d ← mkDfa "each,specialize" #["a+b", "foo", "bar"] | return
  -- (look-behind byte, anchored mode, `Start` index, table index)
  let cases : List (Option UInt8 × Anchored × Nat × Nat) :=
    [(none, .no, 2, 2), (some 'x'.toUInt8, .no, 1, 1), (some ' '.toUInt8, .no, 0, 0),
     (some '\n'.toUInt8, .no, 3, 3), (some '\r'.toUInt8, .no, 4, 4),
     (none, .yes, 2, 6 + 2), (some 'x'.toUInt8, .yes, 1, 6 + 1),
     (none, .pattern (PatternID.must 0), 2, 12 + 2), (some 'x'.toUInt8, .pattern (PatternID.must 2), 1, 12 + 12 + 1)]
  let mut cache := Cache.new d
  for (lb, anchored, startIdx, tableIdx) in cases do
    let config : Leangrep.RegexAutomata.Util.Start.Config := { lookBehind := lb, anchored }
    let name := s!"start {repr lb} {repr anchored}"
    checkEq s!"{name}: the table entry is unknown before" (idStr cache.starts[tableIdx]!) (idStr d.unknownId)
    let (r, c) := (d.startState config).runOn cache
    let .ok sid := r | fail name "no start state"; continue
    checkEq s!"{name}: stored at index {tableIdx}" (idStr c.starts[tableIdx]!) (idStr sid)
    check s!"{name}: tagged as a start state" sid.isStart
    check s!"{name}: it is Start index {startIdx}" (startIdx < 6)
    -- A second call finds it: no new state.
    let (r2, c2) := (d.startState config).runOn c
    checkEq s!"{name}: the second call is the stored ID" (r2.toOption.map idStr) (some (idStr sid))
    checkEq s!"{name}: the second call adds no state" c2.states.size c.states.size
    if let some msg := cacheInvariants d c2 then fail s!"{name}: cache" msg
    cache := c2
  -- The look-behind byte picks different start states where the pattern looks at it: with a
  -- word assertion a word byte makes the state `is_from_word` and another byte does not, and
  -- with a line assertion `\n` and no byte differ from a word byte.
  let some dw ← mkDfa "uwb" #["\\bfoo"] | return
  let some dl ← mkDfa "-" #["(?m)^foo"] | return
  let startState (d : DFA) (lb : Option UInt8) : Option State :=
    let (r, c) := (d.startState { lookBehind := lb }).runOn (Cache.new d)
    r.toOption.map (d.getCachedState c ·)
  let some sWord := startState dw (some 'x'.toUInt8) | fail "word start" "none"
  let some sSpace := startState dw (some ' '.toUInt8) | fail "word start" "none"
  let some sNone := startState dw none | fail "word start" "none"
  checkEq "\\bfoo: a word byte before makes the start state from-word"
    (sWord.isFromWord, sSpace.isFromWord, sNone.isFromWord) (true, false, false)
  check "\\bfoo: the word and non-word start states differ" (!(sWord == sSpace))
  let some lLF := startState dl (some '\n'.toUInt8) | fail "line start" "none"
  let some lWord := startState dl (some 'x'.toUInt8) | fail "line start" "none"
  let some lNone := startState dl none | fail "line start" "none"
  check "(?m)^foo: after a line feed the start state differs from after a word byte" (!(lLF == lWord))
  check "(?m)^foo: no look-behind byte is a start of text, as after a line feed" (lNone == lLF || !(lNone == lWord))
  -- A DFA that does not ask for a start state per pattern keeps the table at twelve entries.
  let some d0 ← mkDfa "-" #["a"] | return
  checkEq "starts table, no each" (Cache.new d0).starts.size 12

/-- The doc examples of `next_state`, `next_eoi_state`, `match_len` and `match_pattern`,
`specialize_start_states`, and `next_state_untagged`'s contract. -/
def docTests : TestM Unit := do
  -- `next_state` and `next_eoi_state`: walk `bar` through `[a-z]+r`.
  let some dfa ← mkDfa "-" #["[a-z]+r"] | return
  let input := Input.new "bar".toUTF8
  let walk : StateM Cache (Except String LazyStateID) := do
    match ← (dfa.startStateForward input).run with
    | .error e => return .error (toString e)
    | .ok s =>
      let mut sid := s
      for b in "bar".toUTF8 do
        match ← (dfa.nextState sid b).run with
        | .ok n => sid := n
        | .error e => return .error (toString e)
      match ← (dfa.nextEoiState sid).run with
      | .ok n => return .ok n
      | .error e => return .error (toString e)
  let (r, cache) := walk.run (Cache.new dfa)
  match r with
  | .ok sid =>
    check "next_state, next_eoi_state: the end is a match state" sid.isMatch
    checkEq "match_len of it" (dfa.matchLen cache sid) 1
  | .error e => fail "next_state doc example" e
  -- Without the final transition, the DFA has not entered a match state yet.
  let noEoi : StateM Cache (Option Bool) := do
    let .ok s ← (dfa.startStateForward input).run | return none
    let mut sid := s
    for b in "bar".toUTF8 do
      let .ok n ← (dfa.nextState sid b).run | return none
      sid := n
    return some sid.isMatch
  checkEq "next_eoi_state: no match before it" (Id.run (noEoi.run' (Cache.new dfa))) (some false)
  -- `match_len`, `match_pattern`: four patterns on `@bar`, all matches, in this order.
  let some dfa4 ← mkDfa "all" #["\\w+", "[a-z]+", "[A-Z]+", "\\S+"] | return
  let hay := "@bar".toUTF8
  let w4 : StateM Cache (Except String (LazyStateID × Nat × Array Nat)) := do
    let .ok s ← (dfa4.startStateForward (Input.new hay)).run | return .error "start"
    let mut sid := s
    for b in hay do
      match ← (dfa4.nextState sid b).run with
      | .ok n => sid := n
      | .error e => return .error (toString e)
    match ← (dfa4.nextEoiState sid).run with
    | .error e => return .error (toString e)
    | .ok last =>
      let cache ← get
      let n := dfa4.matchLen cache last
      return .ok (last, n, (Array.range n).map fun k => (dfa4.matchPattern cache last k).asUsize)
  match Id.run (w4.run' (Cache.new dfa4)) with
  | .ok (sid, n, pids) =>
    checkEq "match_len, match_pattern doc example" (sid.isMatch, n, pids.toList) (true, 3, [3, 0, 1])
  | .error e => fail "match_len doc example" e
  -- `specialize_start_states`: the start state is tagged when on, not when off.
  let startOf (opts : String) : TestM (Option LazyStateID) := do
    let some d ← mkDfa opts #["[a-z]+"] | return none
    let (r, _) := (d.startStateForward (Input.new "123 foobar 4567".toUTF8)).runOn (Cache.new d)
    return r.toOption
  if let some sid ← startOf "specialize" then
    checkEq "specialize_start_states on: tagged, a start state" (sid.isTagged, sid.isStart) (true, true)
  else fail "specialize_start_states on" "no start state"
  if let some sid ← startOf "-" then
    checkEq "specialize_start_states off: not tagged" (sid.isTagged, sid.isStart) (false, false)
  else fail "specialize_start_states off" "no start state"
  -- `next_state_untagged`: the table's entry; unknown until `next_state` computes it.
  let some d ← mkDfa "-" #["a+b"] | return
  let (r0, c0) := (d.startState {}).runOn (Cache.new d)
  let .ok s0 := r0 | fail "next_state_untagged" "no start state"
  check "next_state_untagged: unknown before" (d.nextStateUntagged c0 s0 'a'.toUInt8).isUnknown
  let (r1, c1) := (d.nextState s0 'a'.toUInt8).runOn c0
  let .ok s1 := r1 | fail "next_state_untagged" "next_state failed"
  checkEq "next_state_untagged: the state next_state computed"
    (idStr (d.nextStateUntagged c1 s0 'a'.toUInt8)) (idStr s1)
  -- The sentinels' IDs and that a state with no NFA states is the dead ID.
  let cache := Cache.new d
  checkEq "sentinel IDs" ((idStr d.unknownId), (idStr d.deadId), (idStr d.quitId))
    (s!"LazyStateID({LazyStateID.MASK_UNKNOWN})",
     s!"LazyStateID({LazyStateID.MASK_DEAD + d.stride})",
     s!"LazyStateID({LazyStateID.MASK_QUIT + 2 * d.stride})")
  checkEq "a new cache has the three sentinels, and one dead entry in the map"
    (cache.states.size, cache.statesToId.size, cache.clearCount) (3, 1, 0)
  checkEq "a new cache: starts are unknown" (cache.starts.all (·.isUnknown)) true
  checkEq "a new cache with starts_for_each_pattern has room for them"
    (match hybridBuilder "each" with
     | .ok (b, _) => match b.buildMany #["a", "b", "c"] with
       | .ok d => (Cache.new d).starts.size
       | .error _ => 0
     | .error _ => 0) (2 * 6 + 6 * 3)
  -- The start state of an anchored pattern search without `each`: the error, and the dead ID
  -- for a pattern out of range with it.
  let (r, _) := (d.startState { anchored := .pattern (PatternID.must 0) }).runOn (Cache.new d)
  checkEq "anchored pattern without each" (match r with | .error e => some (toString e) | .ok _ => none)
    (some "error computing start state because anchored searches for a specific pattern (0) are not supported or enabled")
  -- A quit byte as the look-behind byte, forward and reverse, as the match error: the offset
  -- is `start - 1` going forward and `end` going back.
  let some dq ← mkDfa "quit=10" #["a"] | return
  let hq := "x\na".toUTF8
  let (rf, _) := (dq.startStateForward { Input.new hq with span := ⟨2, 3⟩ }).runOn (Cache.new dq)
  checkEq "quit forward: MatchError.quit byte (start - 1)" (match rf with | .error e => e.kind == .quit 10 1 | .ok _ => false) true
  let (rr, _) := (dq.startStateReverse { Input.new "xaa".toUTF8 with span := ⟨0, 1⟩ }).runOn (Cache.new dq)
  checkEq "quit reverse: the byte after the span is not a quit byte" (rr.toOption.isSome) true
  let hq2 := "xa\n".toUTF8
  let (rr, _) := (dq.startStateReverse { Input.new hq2 with span := ⟨0, 2⟩ }).runOn (Cache.new dq)
  checkEq "quit reverse: MatchError.quit byte end" (match rr with | .error e => e.kind == .quit 10 2 | .ok _ => false) true

/-! ### The stack's capacity in the cache (P17.3b, PR-13) -/

def stackTests : TestM Unit := do
  -- A new cache has no stack; the first closures give it `Vec`'s first capacity.
  let some d ← mkDfa "-" #["a|b+c"] | return
  let fresh := Cache.new d
  checkEq "stack: a new cache has capacity 0" fresh.stackCapacity 0
  let (_, c1) := walkOn d fresh "abc"
  checkEq "stack: the first closures give a capacity of 4" c1.stackCapacity 4
  -- `memory_usage` counts four bytes an element, on top of the rest.
  checkEq "stack: memory_usage counts each element of the capacity"
    ({ c1 with stackCapacity := c1.stackCapacity + 3 }.memoryUsage) (c1.memoryUsage + 3 * ID_SIZE)
  checkEq "stack: ... and the capacity's own bytes are in it"
    (c1.memoryUsage - { c1 with stackCapacity := 0 }.memoryUsage) (4 * ID_SIZE)
  -- A wide union reserves exactly what it extends with, then a push doubles: 13 is no power of 2.
  let some dw ← mkDfa "-" #["(?i)(foo|bar|baz|qux|quux|corge|grault|garply|waldo|fred|plugh|xyzzy|thud)+"] | return
  let (_, cw) := walkOn dw (Cache.new dw) "FOObarBAZ"
  checkEq "stack: a 13-way union gives a capacity of 13" cw.stackCapacity 13
  -- A clear keeps it: the smallest cache clears again and again on this pattern.
  let some dt ← mkDfa "cap=0,skipcheck" #["[abc]*[ab][abc]{7}x"] | return
  let (_, ct) := walkOn dt (Cache.new dt) (lcgHay 400)
  check s!"stack: the cache cleared ({ct.clearCount} times)" (ct.clearCount > 0)
  checkEq "stack: a clear keeps the capacity" ct.stackCapacity 4
  -- `reset` keeps it too (and `resetTests` checks the memory count that follows).
  checkEq "stack: reset keeps the capacity" ((ct.reset dt).stackCapacity) 4
  -- A start state computed on its own grows it as well.
  let (r, cs) := (dw.startState {}).runOn (Cache.new dw)
  check "stack: a start state" r.toOption.isSome
  check s!"stack: a start state's closure grows it too ({cs.stackCapacity})" (cs.stackCapacity ≥ 4)

def run : TestM Unit := do
  idTests
  errorTests
  configTests
  buildTests
  corpusGolden
  walkGolden
  clearTests
  resetTests
  stackTests
  policyTests
  startTableTests
  docTests

end Tests.AutomataHybrid
