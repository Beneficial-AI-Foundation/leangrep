import Lean.Data.Json
import Tests.Harness
import Leangrep.Bstr.Escape
import Leangrep.RegexAutomata.Nfa.Thompson.PikeVM
import Leangrep.RegexAutomata.Meta.Regex
import Leangrep.RegexAutomata.Dfa.Regex

/-!
The regex-automata TOML test suite (TESTING.md section 2), read from the normalized JSON in
`testdata/regex/` that `scripts/gen-regex-testdata.py` writes.

Ports the runner of the `regex-test` crate (`reference/regex-test-0.1.1/lib.rs`: `RegexTest`,
`CompiledRegex`, `TestResult`, `TestRunner::test_iter` and `TestRunner::test`) and `suite` of
`reference/regex-automata-0.4.15/tests/lib.rs`. An engine is a value (`Engine`), so the PikeVM
(P3.9) and the `meta` facade (P3.11) run through the same code; `engines` lists them.

Deviations from regex-test:
- `CompiledRegex` holds a pure function; Rust's is an `FnMut` closure that owns a search cache.
  The engine `pikevm-reused` (P12.3) runs every search on a cache other searches used first.
- Rust compiles once per expanded test; here once per test, and every expansion uses it (the
  same result: compiling depends only on the test's options).
- An engine names its expansions (`Engine.expansions`: `is_match`, `find`, `captures` for
  the NFA engines, `is_match` and `find` for the DFA ones), applied to a test that
  compiles (`expand`); `TestRunner::expand` is not ported.
- Rust's `blacklist` is the engine's own skip (the DFA engines skip names containing
  `expensive`).
- A skip carries a reason, so the summary counts skips per reason.
- Not ported: `TestResult::which` and `RegexTest::which_matches` (only overlapping searches
  use them, and no engine runs those, TESTING.md); the `REGEX_TEST` filter and `blacklist`
  (an engine skips by name in its `compile`, as above); catching panics (`safe`): a reached panic aborts
  the driver (TESTING.md section 1).
-/
namespace Tests.RegexSuite
open Lean (Json fromJson?)
open Leangrep.Bstr.Escape (escapeBytes)

/-- A span of bytes, `start` inclusive, `end` exclusive. -/
structure Span where
  start : Nat
  «end» : Nat
  deriving BEq, Inhabited

instance : ToString Span := ⟨fun s => s!"{s.start}..{s.end}"⟩

/-- One match: the pattern that matched (its index) and the span of the whole match. -/
structure Match where
  id : Nat
  span : Span
  deriving BEq, Inhabited

instance : ToString Match := ⟨fun m => s!"Match({m.id}: {m.span})"⟩

/-- One match with the span of every capture group. Group 0, the whole match, is always
present; a group that did not participate is `none`. -/
structure Captures where
  id : Nat
  groups : Array (Option Span)
  deriving BEq

instance : ToString Captures where
  toString c :=
    let gs := c.groups.toList.map fun | some s => s!"Some({s})" | none => "None"
    s!"Captures \{ id: {c.id}, groups: {gs} }"

/-- `Captures::to_match`, the overall match. -/
def Captures.toMatch (c : Captures) : Match :=
  match c.groups[0]? with
  | some (some s) => ⟨c.id, s⟩
  | _ => panic! "captures without group 0" -- unreachable: `decodeCaptures` and the engines build group 0

inductive MatchKind where
  | all
  | leftmostFirst
  | leftmostLongest
  deriving BEq, Repr

inductive SearchKind where
  | earliest
  | leftmost
  | overlapping
  deriving BEq, Repr

/-- One test of the suite, with the regex-test crate's defaults already applied. -/
structure RegexTest where
  /-- `<group>/<name>`, followed by `/<additionalName>` once expanded. -/
  fullName : String
  /-- `is_match`, `find` or `captures` once expanded; empty before. -/
  additionalName : String := ""
  regexes : Array String
  haystack : ByteArray
  bounds : Span
  /-- The expected matches, in order. -/
  «matches» : Array Captures
  matchLimit : Option Nat
  compiles : Bool
  anchored : Bool
  caseInsensitive : Bool
  unicode : Bool
  utf8 : Bool
  lineTerminator : UInt8
  matchKind : MatchKind
  searchKind : SearchKind

/-- What an engine reports for one expanded test. -/
inductive TestResult where
  | matched (yes : Bool)
  | startEnd (ms : Array Match)
  | captures (caps : Array Captures)
  | skip (reason : String)
  | fail (why : String)
  deriving BEq

/-- What compiling a test's regexes gave: a search to run for each expansion of the test, or a
skip of all of them. -/
inductive CompiledRegex where
  | compiled (run : RegexTest → TestResult)
  | skip (reason : String)

/-- A regex engine under test: Rust's `compile` closure given to `test_iter`. An error means
the regexes failed to build. -/
structure Engine where
  name : String
  /-- The names a test that compiles is expanded into (`TestRunner::expand`). -/
  expansions : Array String := #["is_match", "find", "captures"]
  compile : RegexTest → Except String CompiledRegex

/-! ## Decoding the JSON (format in TESTING.md) -/

def ofHex (s : String) : Except String ByteArray := do
  let digit (c : Char) : Except String UInt8 :=
    if '0' ≤ c && c ≤ '9' then pure (c.toNat - '0'.toNat).toUInt8
    else if 'a' ≤ c && c ≤ 'f' then pure (c.toNat - 'a'.toNat + 10).toUInt8
    else throw s!"bad hex digit {c.quote}"
  let cs := s.toList.toArray
  if cs.size % 2 != 0 then throw s!"odd number of hex digits: {s}"
  let mut out := ByteArray.empty
  for i in [0:cs.size / 2] do
    out := out.push ((← digit cs[2 * i]!) * 16 + (← digit cs[2 * i + 1]!))
  return out

def decodeSpan (j : Json) : Except String Span := do
  match (← fromJson? j : Array Nat) with
  | #[s, e] => pure ⟨s, e⟩
  | _ => throw s!"not a span: {j}"

/-- A match record; group 0 must be present, as `Captures::new` requires. -/
def decodeCaptures (j : Json) : Except String Captures := do
  let groups ← (← j.getObjValAs? (Array Json) "spans").mapM fun
    | .null => pure none
    | s => some <$> decodeSpan s
  unless (groups[0]?.bind id).isSome do throw s!"a match must have group 0: {j}"
  return ⟨← j.getObjValAs? Nat "id", groups⟩

def decodeTest (j : Json) : Except String RegexTest := do
  let str k := j.getObjValAs? String k
  let bool k := j.getObjValAs? Bool k
  let matchKind ← match ← str "match_kind" with
    | "all" => pure MatchKind.all
    | "leftmost-first" => pure .leftmostFirst
    | "leftmost-longest" => pure .leftmostLongest
    | k => throw s!"unknown match kind {k}"
  let searchKind ← match ← str "search_kind" with
    | "earliest" => pure SearchKind.earliest
    | "leftmost" => pure .leftmost
    | "overlapping" => pure .overlapping
    | k => throw s!"unknown search kind {k}"
  let lineTerminator ← j.getObjValAs? Nat "line_terminator"
  unless lineTerminator < 256 do throw s!"line terminator is not a byte: {lineTerminator}"
  return {
    fullName := ← str "name"
    regexes := ← j.getObjValAs? (Array String) "regexes"
    haystack := ← ofHex (← str "haystack")
    bounds := ← decodeSpan (← j.getObjVal? "bounds")
    «matches» := ← (← j.getObjValAs? (Array Json) "matches").mapM decodeCaptures
    matchLimit := ← j.getObjValAs? (Option Nat) "match_limit"
    compiles := ← bool "compiles"
    anchored := ← bool "anchored"
    caseInsensitive := ← bool "case_insensitive"
    unicode := ← bool "unicode"
    utf8 := ← bool "utf8"
    lineTerminator := lineTerminator.toUInt8
    matchKind := matchKind
    searchKind := searchKind }

def dataDir : System.FilePath := "testdata/regex"

/-- The groups `suite` loads, in its order. -/
def groups : List String := [
  "anchored", "bytes", "crazy", "crlf", "earliest", "empty", "expensive", "flags", "iter",
  "leftmost-all", "line-terminator", "misc", "multiline", "no-unicode", "overlapping",
  "regression", "set", "substring", "unicode", "utf8", "word-boundary",
  "word-boundary-special", "fowler/basic", "fowler/nullsubexpr", "fowler/repetition"]

/-- `suite` of regex-automata's `tests/lib.rs`: every test, in its order. -/
def suite : IO (Array RegexTest) := do
  let mut out := #[]
  for g in groups do
    let file := dataDir / s!"{g.replace "/" "-"}.json"
    unless ← file.pathExists do
      throw <| IO.userError
        s!"{file} is missing; run `python3 -I scripts/gen-regex-testdata.py` from the repo root"
    match Json.parse (← IO.FS.readFile file) >>= (·.getArr?) >>= (·.mapM decodeTest) with
    | .ok tests => out := out ++ tests
    | .error e => throw <| IO.userError s!"{file}: {e}"
  return out

/-! ## Running a test -/

inductive Outcome where
  | pass
  | fail (why : String)
  | skip (reason : String)

/-- `TestRunner::test`: the outcome of one (expanded) test, given what compiling its regexes
gave. -/
def test (t : RegexTest) (compiled : Except String CompiledRegex) : Outcome :=
  match compiled with
  | .error err => if t.compiles then .fail s!"expected regex to compile, failed: {err}" else .pass
  | .ok (.skip reason) => .skip reason
  | .ok (.compiled run) =>
    if !t.compiles then .fail "expected regex to NOT compile, but it did" else
    match run t with
    | .matched yes =>
      let want := !t.matches.isEmpty
      if yes == want then .pass
      else .fail (if want then "expected match, but none found"
        else "expected no match, but found a match")
    | .startEnd got =>
      let want := t.matches.map (·.toMatch)
      if got == want then .pass
      else .fail s!"did not find expected matches\nexpected: {want}\n     got: {got}"
    | .captures got =>
      if got == t.matches then .pass
      else .fail s!"expected to find {t.matches} captures, but got {got}"
    | .skip reason => .skip reason
    | .fail why => .fail s!"failed by implementor because: {why}"

/-- The expander: a test that compiles runs once per name in `expansions`; one that does not
runs once. -/
def expand (expansions : Array String) (t : RegexTest) : Array RegexTest :=
  if t.compiles then
    expansions.map fun n =>
      { t with additionalName := n, fullName := s!"{t.fullName}/{n}" }
  else #[t]

/-- `TestRunner::test_iter` for one test, compiled once: each expansion and its outcome. -/
def testCompiled (e : Engine) (t : RegexTest) (compiled : Except String CompiledRegex) :
    Array (RegexTest × Outcome) :=
  (expand e.expansions t).map fun x => (x, test x compiled)

def testOne (e : Engine) (t : RegexTest) : Array (RegexTest × Outcome) :=
  testCompiled e t (e.compile t)

/-- The failure text of `RegexTestFailure`'s `Display`, after the test name. -/
def failure (t : RegexTest) (why : String) : String :=
  s!"{why}\npattern:     {repr t.regexes}\nhaystack:    \"{escapeBytes t.haystack}\""

/-! ## Checking the runner itself -/

/-- An engine that answers from a table of full test names and the matches it "finds", and
skips every other test. -/
def tableEngine (answers : List (String × Array Captures)) : Engine where
  name := "table"
  compile t := pure <| match answers.lookup t.fullName with
    | none => .skip "not in the table"
    | some caps => .compiled fun t => match t.additionalName with
      | "is_match" => .matched !caps.isEmpty
      | "find" => .startEnd (caps.map (·.toMatch))
      | "captures" => .captures caps
      | n => .fail s!"unrecognized test name: {n}"

def Outcome.kind : Outcome → String
  | .pass => "pass"
  | .fail _ => "fail"
  | .skip _ => "skip"

def outcomes (e : Engine) (t : RegexTest) : Array String := (testOne e t).map (·.2.kind)

def caps (id : Nat) (groups : List (Option (Nat × Nat))) : Captures :=
  ⟨id, groups.toArray.map (·.map fun (s, e) => ⟨s, e⟩)⟩

/-- The comparison catches wrong spans, pattern IDs, capture groups and match counts, and the
compile outcomes are judged as regex-test judges them. The right answers are written out from
the TOML files, so they also check the decoder. -/
def selfCheck (tests : Array RegexTest) : TestM Unit := do
  let get (name : String) : TestM RegexTest := do
    match tests.find? (·.fullName == name) with
    | some t => pure t
    | none => throw <| IO.userError s!"regex/self: no test {name}"
  let lit ← get "misc/ascii-literal"
  let grp ← get "fowler/basic/basic35"
  let iter ← get "iter/1"
  let bad ← get "regression/invalid-regex-no-crash-100"
  let litRight := #[caps 0 [some (0, 1)]]
  let grpRight := #[caps 0 [some (0, 3), none, none, some (1, 2)]]
  let iterRight := #[caps 0 [some (0, 1)], caps 0 [some (1, 2)], caps 0 [some (2, 3)]]
  let one (t : RegexTest) (answer : Array Captures) := outcomes (tableEngine [(t.fullName, answer)]) t
  let right := tableEngine [(lit.fullName, litRight), (grp.fullName, grpRight),
    (iter.fullName, iterRight)]
  for t in [lit, grp, iter] do
    checkEq s!"regex/self/right/{t.fullName}" (outcomes right t) #["pass", "pass", "pass"]
  checkEq "regex/self/expand" ((testOne right lit).map (·.1.fullName))
    #["misc/ascii-literal/is_match", "misc/ascii-literal/find", "misc/ascii-literal/captures"]
  checkEq "regex/self/wrong-span" (one lit #[caps 0 [some (0, 0)]]) #["pass", "fail", "fail"]
  checkEq "regex/self/wrong-id" (one lit #[caps 1 [some (0, 1)]]) #["pass", "fail", "fail"]
  checkEq "regex/self/wrong-group"
    (one grp #[caps 0 [some (0, 3), none, none, some (1, 3)]]) #["pass", "pass", "fail"]
  checkEq "regex/self/group-missing"
    (one grp #[caps 0 [some (0, 3), none, none, none]]) #["pass", "pass", "fail"]
  checkEq "regex/self/group-extra"
    (one grp #[caps 0 [some (0, 3), some (0, 1), none, some (1, 2)]]) #["pass", "pass", "fail"]
  checkEq "regex/self/too-few-groups" (one grp #[caps 0 [some (0, 3)]]) #["pass", "pass", "fail"]
  checkEq "regex/self/fewer-matches" (one iter iterRight.pop) #["pass", "fail", "fail"]
  checkEq "regex/self/more-matches"
    (one iter (iterRight.push (caps 0 [some (3, 3)]))) #["pass", "fail", "fail"]
  checkEq "regex/self/no-match" (one iter #[]) #["fail", "fail", "fail"]
  checkEq "regex/self/order" (one iter iterRight.reverse) #["pass", "fail", "fail"]
  let broken : Engine := { name := "broken", compile := fun _ => throw "no" }
  checkEq "regex/self/compile-error" (outcomes broken lit) #["fail", "fail", "fail"]
  checkEq "regex/self/expected-compile-error" (outcomes broken bad) #["pass"]
  -- `matched false` would agree with `bad`'s empty matches, so only the compile check fails it.
  let builds : Engine := { name := "builds", compile := fun _ => pure (.compiled fun _ => .matched false) }
  checkEq "regex/self/missing-compile-error" (outcomes builds bad) #["fail"]
  checkEq "regex/self/skip" (outcomes right bad) #["skip"]
  checkEq "regex/self/implementor-fail"
    (outcomes { name := "x", compile := fun _ => pure (.compiled fun _ => .fail "x") } lit)
    #["fail", "fail", "fail"]
  -- Decoded fields the answers above do not reach.
  let nul ← get "line-terminator/nul"
  checkEq "regex/decode/haystack" nul.haystack.toList [0x00, 0x61, 0x62, 0x63, 0x00]
  checkEq "regex/decode/line-terminator" (nul.lineTerminator, lit.lineTerminator) (0, 10)
  let bounded ← get "anchored/no-match-at-start-bounds"
  checkEq "regex/decode/bounds" (bounded.bounds.start, bounded.bounds.end, bounded.anchored)
    (1, 4, true)
  checkEq "regex/decode/match-limit" (grp.matchLimit, iter.matchLimit) (some 1, none)
  let count (p : RegexTest → Bool) := (tests.filter p).size
  -- The counts in TESTING.md section 2.
  checkEq "regex/decode/counts"
    [count (·.matchKind == .leftmostFirst), count (·.matchKind == .all),
      count (·.searchKind == .leftmost), count (·.searchKind == .earliest),
      count (·.searchKind == .overlapping), count (·.regexes.size != 1), count (!·.compiles),
      count (!·.utf8), count (!·.unicode), count (·.anchored)]
    [1102, 73, 1089, 9, 77, 53, 5, 133, 181, 328]

/-! ## The engines -/

section Engines
open Leangrep.RegexAutomata (Input Anchored)
open Leangrep.RegexAutomata.Nfa.Thompson (PikeVM)

/-- `testify_captures`: the groups of a match, in the suite's terms. -/
def testifyCaptures (caps : Leangrep.RegexAutomata.Util.Captures) : Option Captures := do
  let pid ← caps.pattern
  return ⟨pid.asUsize, caps.iter.map (·.map fun s => ⟨s.start, s.end⟩)⟩

/-- `create_input`: the haystack, the bounds, and the anchored mode. -/
def createInput (t : RegexTest) : Input :=
  (Input.new t.haystack).setRange t.bounds.start t.bounds.end
    |>.setAnchored (if t.anchored then .yes else .no)

/-- `untestify_kind`: the engine's match kind, or `none` for one it does not support. -/
def untestifyKind : MatchKind → Option Leangrep.RegexAutomata.MatchKind
  | .all => some .all
  | .leftmostFirst => some .leftmostFirst
  | .leftmostLongest => none

/-- The PikeVM, configured as `configure_pikevm_builder` of
`regex-automata/tests/nfa/thompson/pikevm/suite.rs` does (Rust's `syntax::Config` written as
the parser options it sets), and run as its `run_test` does. Overlapping searches are skipped
(Rust runs them with `which_overlapping_matches`, not ported: PLAN.md P3.10).

Each expansion runs on a new cache. With `reuse` (the engine `pikevm-reused`, not a Rust
engine: P12.3), it also runs on a cache that searches of every slot width have used first,
0, 2 and all on another haystack, then all, 2 and 0 on its own (Rust's closure owns one
cache for all its searches), and fails if the two results differ. -/
def pikevmEngine (name : String) (reuse : Bool) : Engine where
  name := name
  compile t := do
    let some matchKind := untestifyKind t.matchKind | return .skip "match kind not supported"
    if t.searchKind == .overlapping then return .skip "overlapping search not ported"
    let lookm := ({} : Leangrep.RegexAutomata.Util.Look.LookMatcher).setLineTerminator t.lineTerminator
    let hir : Leangrep.RegexSyntax.TranslatorConfig := {
      caseInsensitive := t.caseInsensitive, unicode := t.unicode, utf8 := t.utf8,
      lineTerminator := t.lineTerminator }
    let builder : PikeVM.Builder := {
      config := { matchKind := some matchKind }
      thompson := {
        parser := { hir := hir }
        config := { utf8 := some t.utf8, lookMatcher := some lookm } } }
    let re ← (builder.buildMany t.regexes).mapError toString
    return .compiled fun t =>
      let input := createInput t
      let input := if t.searchKind == .earliest then input.setEarliest true else input
      let search : StateM PikeVM.Cache TestResult := match t.additionalName with
        | "is_match" => .matched <$> re.isMatch input
        | "find" => (fun ms => .startEnd <| ms.map fun m => ⟨m.pattern.asUsize, ⟨m.start, m.end⟩⟩)
            <$> (re.findIter input).toArray t.matchLimit
        | "captures" => (fun cs => .captures <| cs.filterMap testifyCaptures)
            <$> (re.capturesIter input).toArray t.matchLimit
        | n => pure (.fail s!"unrecognized test name: {n}")
      let fresh : TestResult := search.run' re.createCache
      if !reuse then fresh else
      let other := Input.new "ab 12 \u2603_\r\nZz".toUTF8
      let used : StateM PikeVM.Cache Unit := do
        discard <| re.isMatch other
        discard <| re.find other
        discard <| re.captures (other.setAnchored .yes) re.createCaptures
        discard <| re.captures input re.createCaptures
        discard <| re.find input
        discard <| re.isMatch input
      let reused : TestResult := (used *> search).run' re.createCache
      if reused == fresh then reused else .fail "a used cache and a new one give different results"

def pikevm : Engine := pikevmEngine "pikevm" false

/-- The `meta` regex in its default configuration, configured as `configure_meta_builder` of
`regex-automata/tests/meta/suite.rs` does and run as its `run_test` does. Rust's suite also
runs it with the DFA, lazy DFA, one-pass and backtracker switched off one by one; those knobs
are ignored here (D-006), so the four runs would be this one. Rust blacklists the `earliest/`
group, whose expected offsets only the PikeVM is sure to give. The facade was the PikeVM, so they
ran and passed; since P12.11 `abc|a` and `aba|a` are `Pre` strategies (Rabin-Karp, as Teddy in
Rust), which ignore `earliest`, so the two `earliest/no-leftmost-first-*` tests are skipped as
in Rust (the `look-*` ones still run). Overlapping searches are skipped as for `pikevm`. -/
def «meta» : Engine where
  name := "meta"
  compile t := do
    let some matchKind := untestifyKind t.matchKind | return .skip "match kind not supported"
    if t.searchKind == .overlapping then return .skip "overlapping search not ported"
    if t.fullName.startsWith "earliest/no-leftmost-first-" then
      return .skip "blacklisted: earliest offsets of a literal strategy (meta/suite.rs)"
    let re ← (Leangrep.RegexAutomata.Meta.Regex.builder
      |>.configure { matchKind, utf8Empty := t.utf8, lineTerminator := t.lineTerminator }
      |>.syntax { caseInsensitive := t.caseInsensitive, unicode := t.unicode, utf8 := t.utf8,
                  lineTerminator := t.lineTerminator }
      |>.buildMany t.regexes).mapError toString
    return .compiled fun t =>
      let input := createInput t
      let input := if t.searchKind == .earliest then input.setEarliest true else input
      match t.additionalName with
      | "is_match" => .matched (re.isMatch input)
      | "find" => .startEnd <| (re.findIter input).toArray t.matchLimit |>.map
          fun m => ⟨m.pattern.asUsize, ⟨m.start, m.end⟩⟩
      | "captures" => .captures <| (re.capturesIter input).toArray t.matchLimit
          |>.filterMap testifyCaptures
      | n => .fail s!"unrecognized test name: {n}"

/-- `config_syntax` of `tests/dfa/suite.rs`. -/
def configSyntax (t : RegexTest) : Leangrep.RegexAutomata.SyntaxConfig :=
  { caseInsensitive := t.caseInsensitive, unicode := t.unicode, utf8 := t.utf8,
    lineTerminator := t.lineTerminator }

/-- A DFA regex (`dfa::regex::Regex`, dense, not minimised) built as `compiler` and
`configure_regex_builder` of `regex-automata/tests/dfa/suite.rs` build it, from `dense`
(the test function's options) and the test's own, and run as its `run_test` runs it.
Expansions `is_match` and `find`: Rust's third, `which`, is a skip for every search but an
overlapping one, and overlapping searches are skipped (as for `pikevm`), as are the names
Rust blacklists (`expensive`) and a Unicode word boundary in a non-ASCII haystack, as Rust
skips it. `convert` turns each built dense DFA into the one searched (the sparse engines:
`to_sparse`, and for `sparse_serialization_*` a round trip through bytes, done once at
compile time where Rust reads the bytes again for each test). -/
def dfaEngine [Leangrep.RegexAutomata.Dfa.Automaton A] (name : String)
    (dense : Leangrep.RegexAutomata.Dfa.Dense.Config)
    (convert : Leangrep.RegexAutomata.Dfa.Dense.DFA → Except String A) : Engine where
  name := name
  expansions := #["is_match", "find"]
  compile t := do
    if (t.fullName.splitOn "expensive").length > 1 then return .skip "blacklisted: expensive"
    let syn := configSyntax t
    let hirs ← t.regexes.mapM fun p =>
      (Leangrep.RegexAutomata.Util.Syntax.parseWith p syn).mapError toString
    let some matchKind := untestifyKind t.matchKind | return .skip "match kind not supported"
    if !t.haystack.data.all (· < 0x80) && hirs.any (·.properties.lookSet.containsWordUnicode) then
      return .skip "Unicode word boundary in a non-ASCII haystack"
    if t.searchKind == .overlapping then return .skip "overlapping search not ported"
    let lookm := ({} : Leangrep.RegexAutomata.Util.Look.LookMatcher).setLineTerminator t.lineTerminator
    let re ← (Leangrep.RegexAutomata.Dfa.Regex.builder
      |>.dense dense
      |>.syntax syn
      |>.thompson { utf8 := some t.utf8, lookMatcher := some lookm }
      |>.dense { startKind := some (if t.anchored then .anchored else .unanchored),
                 matchKind := some matchKind, unicodeWordBoundary := some true }
      |>.buildMany t.regexes).mapError toString
    let re : Leangrep.RegexAutomata.Dfa.Regex A :=
      { forward := ← convert re.forward, reverse := ← convert re.reverse }
    return .compiled fun t =>
      let input := createInput t
      match t.additionalName with
      | "is_match" => match re.isMatch (input.setEarliest true) with
        | .ok yes => .matched yes
        | .error e => .fail s!"search error: {repr e}"
      | "find" =>
        match (re.findIter (input.setEarliest (t.searchKind == .earliest))).toArray t.matchLimit with
        | .ok ms => .startEnd (ms.map fun m => ⟨m.pattern.asUsize, ⟨m.start, m.end⟩⟩)
        | .error e => .fail s!"search error: {repr e}"
      | n => .fail s!"unrecognized test name: {n}"

end Engines

/-! ## The suite -/

/-- The engines under test. The DFA engines are named after Rust's test functions. -/
def engines : List Engine :=
  let dense (d : Leangrep.RegexAutomata.Dfa.Dense.DFA) : Except String _ := pure d
  let sparse (d : Leangrep.RegexAutomata.Dfa.Dense.DFA) := d.toSparse.mapError toString
  let serialized (d : Leangrep.RegexAutomata.Dfa.Dense.DFA) := do
    let bytes := (← sparse d).toBytesLittleEndian
    (Leangrep.RegexAutomata.Dfa.Sparse.DFA.fromBytes bytes).map (·.1) |>.mapError toString
  [pikevm, pikevmEngine "pikevm-reused" true, «meta»,
  dfaEngine "dfa-unminimized_default" {} dense,
  dfaEngine "dfa-unminimized_specialized_start_states" { specializeStartStates := some true } dense,
  dfaEngine "dfa-unminimized_no_byte_class" { byteClasses := some false } dense,
  dfaEngine "dfa-minimized_default" { minimize := some true } dense,
  dfaEngine "dfa-minimized_no_byte_class" { minimize := some true, byteClasses := some false } dense,
  dfaEngine "dfa-sparse_unminimized_default" {} sparse,
  dfaEngine "dfa-sparse_serialization_unminimized_default" {} serialized]

def runTests (tests : Array RegexTest) : TestM Unit := do
  IO.println s!"regex: {tests.size} decoded"
  checkEq "regex/decoded" tests.size 1175
  selfCheck tests
  let mut skips : Array (String × Nat) := #[]
  if engines.isEmpty then
    skip tests.size
    skips := #[("no engine registered", tests.size)]
  for e in engines do
    let mut ran := 0
    for t in tests do
      let compiled := e.compile t
      if !(compiled matches .ok (.skip _)) then ran := ran + 1
      for (x, o) in testCompiled e t compiled do
        match o with
        | .pass => pass
        | .fail why => fail s!"{e.name}/{x.fullName}" (failure x why)
        | .skip reason =>
          skip
          let r := s!"{e.name}: {reason}"
          skips := match skips.findIdx? (·.1 == r) with
            | some i => skips.modify i fun (r, n) => (r, n + 1)
            | none => skips.push (r, 1)
    IO.println s!"regex: {e.name}: {ran} tests run"
  for (r, n) in skips do
    IO.println s!"regex: {n} skipped: {r}"

def run : TestM Unit := do
  match ← (suite.toBaseIO : BaseIO _) with
  | .ok tests => runTests tests
  | .error e => fail "regex/decode" (toString e)

end Tests.RegexSuite
