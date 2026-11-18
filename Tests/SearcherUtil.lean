import Leangrep.Searcher.Sink
import Leangrep.Memchr
import Leangrep.RegexAutomata
import Tests.Harness

/-!
Port of `ripgrep/crates/searcher/src/testutil.rs` (PLAN.md P5.2): the test `RegexMatcher`,
`KitchenSink`, which prints every sink event in the Rust tests' text format, and
`SearcherTester`, which runs one configuration through every search strategy and compares
with the expected text. Also suite `searcher-util`: the 6 tests of `testutil.rs` and checks
on the rig itself, through a fake searcher.

Deliberate differences from Rust:
- The search strategies do not exist yet, so `SearcherTester.test` takes them as a list of
  `Strategy` values (a label prefix such as `slice` or `reader`, which expected text it
  compares with, and the search function). Rust calls `search_reader` and `search_slice`
  directly. P5.3 adds the slice strategy, P5.7 the reader strategies.
- `KitchenSink`'s Rust `assert!`s become sink errors, so a broken searcher fails the check
  instead of aborting the test driver.
- Rust panics on a tester without expected text; here `results` returns that as an error,
  and `test` records it as a failure.
- `filter` and `print_labels` (debugging aids marked `dead_code` in Rust) are not ported.
- The test matcher is built on the `meta` facade, which is what `regex::bytes::Regex` runs on.
-/
namespace Tests.SearcherUtil
open Tests
open Leangrep
open Leangrep.Searcher
open Leangrep.Memchr (memchr)
open Leangrep.Matcher (Match LineTerminator LineMatchKind NoCaptures NoError)
open Leangrep.RegexAutomata (Input)
open Leangrep.RegexAutomata.Meta (Regex)

/-! ## `RegexMatcher` -/

/-- A simple regex matcher whose line terminator is set directly, so a test decides whether
the searcher's line terminator optimization is enabled. -/
structure RegexMatcher where
  regex : Regex
  lineTerm : Option LineTerminator := none
  everyLineIsCandidate : Bool := false
  deriving Inhabited

namespace RegexMatcher

/-- A matcher for `pattern`, with `^` and `$` matching at `\n` boundaries. -/
def new (pattern : String) : RegexMatcher :=
  match Regex.builder.syntax { multiLine := true } |>.build pattern with
  | .ok regex => { regex }
  | .error e => panic! s!"bad test pattern: {e}" -- unreachable: the test patterns are valid

def setLineTerm (self : RegexMatcher) (lineTerm : Option LineTerminator) : RegexMatcher :=
  { self with lineTerm }

/-- Report every line as a candidate, which forces searchers to handle false positives. -/
def setEveryLineIsCandidate (self : RegexMatcher) (yes : Bool) : RegexMatcher :=
  { self with everyLineIsCandidate := yes }

end RegexMatcher

private def RegexMatcher.findAt (m : RegexMatcher) (haystack : ByteArray) (pos : Nat) :
    Option Match :=
  (m.regex.find ((Input.new haystack).setRange pos)).map fun x => Match.new x.start x.end

instance : Matcher RegexMatcher NoCaptures NoError where
  findAt m haystack pos := .ok (m.findAt haystack pos)
  newCaptures _ := .ok NoCaptures.new
  lineTerminator m := m.lineTerm
  findCandidateLine m haystack :=
    match m.everyLineIsCandidate, m.lineTerm with
    | true, some lineTerm =>
      if haystack.isEmpty then .ok none
      else
        -- The last byte of the current line, to make it interesting.
        let i := (memchr lineTerm.asByte haystack).getD (haystack.size - 1)
        .ok (some (.candidate i))
    | true, none => panic! "every_line_is_candidate needs a line terminator" -- unreachable: the tester sets one first
    -- Rust's `shortest_match`, through grep-matcher's default `shortest_match_at`, which
    -- is the end of `find_at`'s match.
    | false, _ => .ok ((m.findAt haystack 0).map (.confirmed ·.end))

/-! ## `KitchenSink` -/

/-- A sink that prints all the information it receives. -/
structure KitchenSink where
  out : ByteArray := .empty

namespace KitchenSink

def new : KitchenSink := {}

def asBytes (self : KitchenSink) : ByteArray := self.out

/-- The output as text (tests use UTF-8 haystacks). -/
def asString (self : KitchenSink) : String := String.fromUTF8! self.out

def write (self : KitchenSink) (s : String) : KitchenSink := { out := self.out ++ s.toUTF8 }
def writeBytes (self : KitchenSink) (b : ByteArray) : KitchenSink := { out := self.out ++ b }

end KitchenSink

instance [Monad m] : Sink KitchenSink m where
  matched sink _ mat := pure do
    if mat.bytes.isEmpty then throw "KitchenSink: a match with no bytes"
    let lines := mat.lines.toArray
    if lines.isEmpty then throw "KitchenSink: a match with no lines"
    let mut sink := sink
    let mut lineNumber := mat.lineNumber
    let mut byteOffset := mat.absoluteByteOffset
    for line in lines do
      if let some n := lineNumber then
        sink := sink.write s!"{n}:"
        lineNumber := some (n + 1)
      sink := sink.write s!"{byteOffset}:"
      byteOffset := byteOffset + line.size
      sink := sink.writeBytes line
    return (true, sink)
  context sink _ ctx := pure do
    if ctx.bytes.isEmpty then throw "KitchenSink: a context line with no bytes"
    -- Rust's `SinkContext::lines` splits on `\n`, whatever the line terminator.
    if (LineIter.new '\n'.toUInt8 ctx.bytes).toArray.size != 1 then
      throw "KitchenSink: a context event that is not one line"
    let mut sink := sink
    if let some n := ctx.lineNumber then sink := sink.write s!"{n}-"
    sink := sink.write s!"{ctx.absoluteByteOffset}-"
    return (true, sink.writeBytes ctx.bytes)
  contextBreak sink _ := pure (.ok (true, sink.write "--\n"))
  finish sink _ fin := pure do
    let mut sink := sink.write "\n"
    sink := sink.write s!"byte count:{fin.byteCount}\n"
    if let some offset := fin.binaryByteOffset then
      sink := sink.write s!"binary offset:{offset}\n"
    return sink

/-! ## `SearcherTester` -/

/-- A way to run a search, which `SearcherTester.test` runs every configuration through.
`slice` says which expected text applies: the slice one or the reader one. -/
structure Strategy where
  /-- The label prefix, e.g. `slice` or `reader`. -/
  name : String
  slice : Bool
  search : Searcher → RegexMatcher → ByteArray → KitchenSink → Except SinkError KitchenSink
  /-- Whether this strategy runs the configuration; the others are counted as skipped (e.g.
  multi-line ones, until P11.6). -/
  handles : Searcher → RegexMatcher → Bool := fun _ _ => true

/-- One configuration to test. -/
structure TesterConfig where
  label : String
  expectedReader : String
  expectedSlice : String
  config : Config
  matcher : RegexMatcher

/-- A searcher test: a haystack, a pattern, the expected output and the options. Rust's
builder methods are field updates. -/
structure SearcherTester where
  haystack : String
  pattern : String
  expectedNoLineNumber : Option String := none
  expectedWithLineNumber : Option String := none
  expectedSliceNoLineNumber : Option String := none
  expectedSliceWithLineNumber : Option String := none
  byLine : Bool := true
  multiLine : Bool := true
  invertMatch : Bool := false
  lineNumber : Bool := true
  binary : BinaryDetection := .none
  autoHeapLimit : Bool := true
  afterContext : Nat := 0
  beforeContext : Nat := 0
  passthru : Bool := false

namespace SearcherTester

def new (haystack pattern : String) : SearcherTester := { haystack, pattern }

/-- Rust's `str::lines`: split at `\n`, drop a `\r` before it, no empty last line. -/
def strLines (s : String) : List String :=
  let parts := s.splitOn "\n"
  let parts := if s.endsWith "\n" || s.isEmpty then parts.dropLast else parts
  let n := parts.length
  parts.zipIdx.map fun (p, i) =>
    -- Only a line that a `\n` ends loses its `\r`.
    if i + 1 < n || s.endsWith "\n" then (if p.endsWith "\r" then p.dropEnd 1 |>.toString else p)
    else p

/-- The smallest heap limit with which a search succeeds: the longest line (with its
terminator), the sum of the longest lines that context needs, or the whole haystack for a
multi-line search. -/
def minimalHeapLimit (self : SearcherTester) (multiLine : Bool) : Nat :=
  let lens := (strLines self.haystack).map (·.utf8ByteSize)
  if multiLine then 1 + self.haystack.utf8ByteSize
  else if self.beforeContext == 0 && self.afterContext == 0 then 1 + lens.foldl max 0
  else
    let sorted := (lens.toArray.qsort (· > ·)).toList
    let contextCount :=
      if self.passthru then lens.length
      -- One more line to search, and one the implementation sometimes adds with context.
      else 2 + self.beforeContext + self.afterContext
    -- `str::lines` leaves out the terminator, hence the 1.
    (sorted.take contextCount).foldl (fun acc len => acc + len + 1) 0

/-- Every search configuration to test, from this tester's options. -/
def configs (self : SearcherTester) (expNo expWith : String) : Array TesterConfig := Id.run do
  let mut configs := #[]
  let matcher := RegexMatcher.new self.pattern
  let builder : Config := {
    lineNumber := false, invertMatch := self.invertMatch, binary := self.binary,
    afterContext := self.afterContext, beforeContext := self.beforeContext,
    passthru := self.passthru }
  let term := some (LineTerminator.byte '\n'.toUInt8)
  if self.byLine then
    let reader := expNo
    let slice := self.expectedSliceNoLineNumber.getD reader
    let mk label config matcher : TesterConfig :=
      { label, expectedReader := reader, expectedSlice := slice, config, matcher }
    configs := configs.push (mk "byline-noterm-nonumber" builder matcher)
    if self.autoHeapLimit then
      configs := configs.push (mk "byline-noterm-nonumber-heaplimit"
        { builder with heapLimit := some (self.minimalHeapLimit false) } matcher)
    let matcher := matcher.setLineTerm term
    configs := configs.push (mk "byline-term-nonumber" builder matcher)
    configs := configs.push (mk "byline-term-nonumber-candidates" builder
      (matcher.setEveryLineIsCandidate true))
  if self.byLine && self.lineNumber then
    let reader := expWith
    let slice := self.expectedSliceWithLineNumber.getD reader
    let mk label config matcher : TesterConfig :=
      { label, expectedReader := reader, expectedSlice := slice, config, matcher }
    let builder := { builder with lineNumber := true }
    configs := configs.push (mk "byline-noterm-number" builder matcher)
    let matcher := matcher.setLineTerm term
    configs := configs.push (mk "byline-term-number" builder matcher)
    configs := configs.push (mk "byline-term-number-candidates" builder
      (matcher.setEveryLineIsCandidate true))
  if self.multiLine then
    let slice := self.expectedSliceNoLineNumber.getD expNo
    let mk label config : TesterConfig :=
      { label, expectedReader := slice, expectedSlice := slice, config, matcher }
    let builder := { builder with multiLine := true }
    configs := configs.push (mk "multiline-nonumber" builder)
    if self.autoHeapLimit then
      configs := configs.push (mk "multiline-nonumber-heaplimit"
        { builder with heapLimit := some (self.minimalHeapLimit true) })
  if self.multiLine && self.lineNumber then
    let slice := self.expectedSliceWithLineNumber.getD expWith
    let mk label config : TesterConfig :=
      { label, expectedReader := slice, expectedSlice := slice, config, matcher }
    let builder := { builder with multiLine := true, lineNumber := true }
    configs := configs.push (mk "multiline-number" builder)
    -- Rust adds this one whatever `auto_heap_limit` says.
    configs := configs.push (mk "multiline-number-heaplimit"
      { builder with heapLimit := some (self.minimalHeapLimit true) })
  return configs

/-- Run every configuration through every strategy. Each result is a label (strategy name,
`-`, configuration label) and `none` if the output was as expected, else what went wrong.
An error is a tester without the expected text its options need. -/
def results (self : SearcherTester) (strategies : List Strategy) :
    Except String (Array (String × Option String)) := do
  let some expNo := self.expectedNoLineNumber
    | throw "an 'expected' string with NO line numbers must be given"
  let expWith ← match self.lineNumber, self.expectedWithLineNumber with
    | true, none => throw "an 'expected' string with line numbers must be given, \
        or disable testing with line numbers"
    | _, e => pure (e.getD "")
  let configs := self.configs expNo expWith
  if configs.isEmpty || strategies.isEmpty then
    throw "test configuration resulted in nothing being tested"
  let mut out := #[]
  for config in configs do
    for strat in strategies do
      if !strat.handles config.config.build config.matcher then continue
      let label := s!"{strat.name}-{config.label}"
      let expected := if strat.slice then config.expectedSlice else config.expectedReader
      let problem := match strat.search config.config.build config.matcher
          self.haystack.toUTF8 KitchenSink.new with
        | .error err => some s!"error running '{label}': {err}"
        | .ok sink =>
          if sink.asBytes == expected.toUTF8 then none
          else some s!"expected:\n{expected}\ngot:\n{sink.asString}"
      out := out.push (label, problem)
  return out

/-- The number of configuration and strategy pairs that `results` leaves out. -/
def skipped (self : SearcherTester) (strategies : List Strategy) : Nat :=
  let configs := self.configs (self.expectedNoLineNumber.getD "") (self.expectedWithLineNumber.getD "")
  (configs.toList.flatMap fun c => strategies.filter fun s => !s.handles c.config.build c.matcher).length

/-- Run the tester, one check per configuration and strategy, named `name/label`; pairs the
strategy does not handle are skips. -/
def test (self : SearcherTester) (name : String) (strategies : List Strategy) : TestM Unit := do
  match self.results strategies with
  | .error msg => fail name msg
  | .ok rs =>
    for (label, problem) in rs do check s!"{name}/{label}" problem.isNone (problem.getD "")
    skip (self.skipped strategies)

end SearcherTester

/-! ## Suite `searcher-util` -/

def SHERLOCK : String :=
  "For the Doctor Watsons of this world, as opposed to the Sherlock\n" ++
  "Holmeses, success in the province of detective work must always\n" ++
  "be, to a very large extent, the result of luck. Sherlock Holmes\n" ++
  "can extract a clew from a wisp of straw or a flake of cigar ash;\n" ++
  "but Doctor Watson has to have it taken out for him and dusted,\n" ++
  "and exhibited clearly, with a label attached."

/-- An event a fake searcher reports. -/
inductive Event where
  | matched (offset : Nat) (lineNumber : Option Nat) (bytes : String)
  | context (offset : Nat) (lineNumber : Option Nat) (bytes : String)
  | contextBreak
  | finish (byteCount : Nat) (binaryOffset : Option Nat)

/-- A searcher that ignores its input and reports `events` to the sink, as a real searcher
calls a sink: `begin`, the events until one says stop, then `finish`. -/
def fakeSearch (events : List Event) [Monad m] [Sink S m] (searcher : Searcher) (sink : S) :
    m (Except SinkError S) := do
  let step (r : Except SinkError (Bool × S)) := r
  let .ok (go, sink) := step (← Sink.begin sink searcher) | return .error "begin"
  let mut sink := sink
  let mut go := go
  let mut fin : SinkFinish := { byteCount := 0, binaryByteOffset := none }
  for e in events do
    if !go then break
    let r ← match e with
      | .matched offset lineNumber bytes =>
        let buffer := bytes.toUTF8
        Sink.matched sink searcher {
          lineTerm := searcher.lineTerminator, absoluteByteOffset := offset, lineNumber,
          buffer, bytesRangeInBuffer := Match.new 0 buffer.size }
      | .context offset lineNumber bytes =>
        Sink.context sink searcher {
          bytes := bytes.toUTF8, kind := .other, absoluteByteOffset := offset, lineNumber }
      | .contextBreak => Sink.contextBreak sink searcher
      | .finish byteCount binaryByteOffset =>
        fin := { byteCount, binaryByteOffset }
        pure (.ok (true, sink))
    match r with
    | .ok (g, s) => go := g; sink := s
    | .error e => return .error e
  Sink.finish sink searcher fin

def fakeStrategy (name : String) (slice : Bool) (events : List Event) : Strategy :=
  { name, slice, search := fun searcher _ _ sink => fakeSearch (m := Id) events searcher sink }

/-- The events of `basic1` in `glue.rs`. -/
def basic1Events : List Event := [
  .matched 0 none "For the Doctor Watsons of this world, as opposed to the Sherlock\n",
  .matched 129 none "be, to a very large extent, the result of luck. Sherlock Holmes\n",
  .finish 366 none ]

def basic1Exp : String :=
  "0:For the Doctor Watsons of this world, as opposed to the Sherlock\n" ++
  "129:be, to a very large extent, the result of luck. Sherlock Holmes\n" ++
  "\nbyte count:366\n"

def basic1Tester : SearcherTester :=
  { SearcherTester.new SHERLOCK "Sherlock" with
    lineNumber := false, expectedNoLineNumber := some basic1Exp }

def m (start «end» : Nat) : Match := Match.new start «end»

def findAt (pattern : String) (haystack : String) (pos : Nat) : Option Match :=
  match Matcher.findAt (RegexMatcher.new pattern) haystack.toUTF8 pos with
  | .ok r => r
  | .error e => nomatch e

def run : TestM Unit := do
  -- The tests of `testutil.rs`.
  checkEq "empty_line1" (findAt "^$" "" 0) (some (m 0 0))
  checkEq "empty_line2 0" (findAt "^$" "\n" 0) (some (m 0 0))
  checkEq "empty_line2 1" (findAt "^$" "\n" 1) (some (m 1 1))
  for i in [0:3] do checkEq s!"empty_line3 {i}" (findAt "^$" "\n\n" i) (some (m i i))
  for (i, e) in [(0, 2), (1, 2), (2, 2), (3, 5), (4, 5), (5, 5)] do
    checkEq s!"empty_line4 {i}" (findAt "^$" "a\n\nb\n" i) (some (m e e))
  for i in [0:7] do
    checkEq s!"empty_line5 {i}" (findAt "^$" "a\n\nb\nc" i) (if i < 3 then some (m 2 2) else none)
  for i in [0:3] do checkEq s!"empty_line6 {i}" (findAt "^$" "a\n" i) (some (m 2 2))

  -- `RegexMatcher.findCandidateLine`.
  let cand := (RegexMatcher.new "b").setLineTerm (some (.byte '\n'.toUInt8))
    |>.setEveryLineIsCandidate true
  let fcl (mt : RegexMatcher) (h : String) : Option LineMatchKind :=
    match Matcher.findCandidateLine mt h.toUTF8 with | .ok r => r | .error e => nomatch e
  checkEq "candidate: line terminator" (fcl cand "xx\nb\n") (some (.candidate 2))
  checkEq "candidate: last byte" (fcl cand "xyz") (some (.candidate 2))
  checkEq "candidate: empty" (fcl cand "") none
  -- The default `shortest_match_at` is the end of `find_at`'s match, not the earliest end.
  checkEq "confirmed: shortest match" (fcl (RegexMatcher.new "b+") "abbb") (some (.confirmed 4))
  checkEq "confirmed: none" (fcl (RegexMatcher.new "q") "abbb") none
  checkEq "line terminator unset" (Matcher.lineTerminator (RegexMatcher.new "a")) none

  -- `basic1` of `glue.rs` through a fake searcher that reports its events.
  basic1Tester.test "basic1" [fakeStrategy "slice" true basic1Events,
    fakeStrategy "reader" false basic1Events]
  checkEq "basic1 labels"
    ((basic1Tester.results [fakeStrategy "slice" true []]).toOption.map (·.map (·.1))) (some #[
      "slice-byline-noterm-nonumber", "slice-byline-noterm-nonumber-heaplimit",
      "slice-byline-term-nonumber", "slice-byline-term-nonumber-candidates",
      "slice-multiline-nonumber", "slice-multiline-nonumber-heaplimit"])
  -- A wrong event is reported, in every configuration.
  let wrong := [Event.matched 0 none "For the Doctor Watsons of this world, as opposed to the Sherlock\n",
    .matched 130 none "be, to a very large extent, the result of luck. Sherlock Holmes\n",
    .finish 366 none]
  let failures (events : List Event) : Nat :=
    match basic1Tester.results [fakeStrategy "slice" true events] with
    | .ok rs => (rs.filter (·.2.isSome)).size
    | .error _ => 0
  checkEq "wrong offset fails" (failures wrong) 6
  checkEq "missing match fails" (failures (basic1Events.drop 1)) 6
  checkEq "wrong byte count fails" (failures (basic1Events.take 2 ++ [.finish 365 none])) 6
  checkEq "extra binary offset fails" (failures (basic1Events.take 2 ++ [.finish 366 (some 1)])) 6
  -- A reader strategy compares with the reader text, except in multi-line configurations.
  let sliceDiffers : SearcherTester := { basic1Tester with expectedSliceNoLineNumber := some "x" }
  let failuresOf (strat : Strategy) : Nat :=
    match sliceDiffers.results [strat] with
    | .ok rs => (rs.filter (·.2.isSome)).size
    | .error _ => 0
  checkEq "reader text" (failuresOf (fakeStrategy "reader" false basic1Events)) 2
  checkEq "slice text" (failuresOf (fakeStrategy "slice" true basic1Events)) 6
  -- A sink error is a failure too: a match with no bytes.
  checkEq "empty match fails" (failures [.matched 0 none ""]) 6

  -- Configuration errors.
  check "no expected text" ((SearcherTester.new SHERLOCK "x").results [] |>.toOption).isNone
  check "line numbers without expected text"
    (({ SearcherTester.new SHERLOCK "x" with expectedNoLineNumber := some "" } : SearcherTester).results
      [fakeStrategy "slice" true []] |>.toOption).isNone
  check "no strategies" (basic1Tester.results [] |>.toOption).isNone

  -- Every configuration, with line numbers: the expected text that each one compares with.
  let full : SearcherTester := { SearcherTester.new SHERLOCK "x" with
    expectedNoLineNumber := some "no", expectedWithLineNumber := some "with",
    expectedSliceNoLineNumber := some "sno" }
  let cfgs := full.configs "no" "with"
  checkEq "all labels" (cfgs.map (·.label)) #[
    "byline-noterm-nonumber", "byline-noterm-nonumber-heaplimit", "byline-term-nonumber",
    "byline-term-nonumber-candidates", "byline-noterm-number", "byline-term-number",
    "byline-term-number-candidates", "multiline-nonumber", "multiline-nonumber-heaplimit",
    "multiline-number", "multiline-number-heaplimit"]
  checkEq "expected reader" (cfgs.map (·.expectedReader)) #[
    "no", "no", "no", "no", "with", "with", "with", "sno", "sno", "with", "with"]
  checkEq "expected slice" (cfgs.map (·.expectedSlice)) #[
    "sno", "sno", "sno", "sno", "with", "with", "with", "sno", "sno", "with", "with"]
  checkEq "line numbers" (cfgs.map (·.config.lineNumber)) #[
    false, false, false, false, true, true, true, false, false, true, true]
  checkEq "multi line" (cfgs.map (·.config.multiLine)) #[
    false, false, false, false, false, false, false, true, true, true, true]
  checkEq "line terminators" (cfgs.map (·.matcher.lineTerm.isSome)) #[
    false, false, true, true, false, true, true, false, false, false, false]
  checkEq "candidates" (cfgs.map (·.matcher.everyLineIsCandidate)) #[
    false, false, false, true, false, false, true, false, false, false, false]
  checkEq "heap limits" (cfgs.map (·.config.heapLimit)) #[
    none, some 65, none, none, none, none, none, none, some 367, none, some 367]
  let noAuto := ({ full with autoHeapLimit := false, multiLine := false } : SearcherTester).configs "no" "with"
  checkEq "no auto heap limit" (noAuto.map (·.label)) #[
    "byline-noterm-nonumber", "byline-term-nonumber", "byline-term-nonumber-candidates",
    "byline-noterm-number", "byline-term-number", "byline-term-number-candidates"]
  let optsT : SearcherTester := { full with
    invertMatch := true, binary := .quit 0, afterContext := 2, beforeContext := 1, passthru := true }
  let opts := optsT.configs "no" "with"
  check "options passed on" (opts.all fun c => c.config.invertMatch &&
    c.config.binary == .quit 0 && c.config.afterContext == 2 && c.config.beforeContext == 1 &&
    c.config.passthru)

  -- `minimal_heap_limit`.
  let t := SearcherTester.new "ab\ncde\r\nf\n\nlonger line\r" "x"
  checkEq "strLines" (SearcherTester.strLines t.haystack) ["ab", "cde", "f", "", "longer line\r"]
  checkEq "strLines empty" (SearcherTester.strLines "") []
  checkEq "strLines one" (SearcherTester.strLines "\n") [""]
  checkEq "heap limit multi line" (t.minimalHeapLimit true) 24
  checkEq "heap limit no context" (t.minimalHeapLimit false) 13
  checkEq "heap limit context" (({ t with afterContext := 1 } : SearcherTester).minimalHeapLimit false) (13 + 4 + 3)
  checkEq "heap limit passthru" (({ t with beforeContext := 1, passthru := true } : SearcherTester).minimalHeapLimit false)
    (13 + 4 + 3 + 2 + 1)
  checkEq "heap limit no lines" ((SearcherTester.new "" "x").minimalHeapLimit false) 1

  -- `KitchenSink` on every kind of event, with line numbers and a binary offset.
  let events := [Event.context 0 (some 1) "a\n", .matched 2 (some 2) "b\nc\n", .contextBreak,
    .context 9 none "d\n", .finish 11 (some 10)]
  let out := (fakeSearch (m := Id) events Searcher.new KitchenSink.new).toOption.map (·.asString)
  checkEq "kitchen sink" out (some "1-0-a\n2:2:b\n3:4:c\n--\n9-d\n\nbyte count:11\nbinary offset:10\n")
  check "context of two lines fails"
    (fakeSearch (m := Id) [.context 0 none "a\nb\n"] Searcher.new KitchenSink.new).toOption.isNone
  check "empty context fails"
    (fakeSearch (m := Id) [.context 0 none ""] Searcher.new KitchenSink.new).toOption.isNone

end Tests.SearcherUtil
