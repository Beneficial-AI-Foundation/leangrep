import Tests.Harness
import Tests.Golden
import Leangrep.RegexAutomata.Hybrid.Dfa

/-!
Suite `automata-hybrid` (PLAN.md P17.1; P17.2 to P17.4 add to it).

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

def run : TestM Unit := do
  idTests
  errorTests
  configTests
  buildTests
  corpusGolden

end Tests.AutomataHybrid
