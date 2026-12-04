import CODE.Leangrep.RegexAutomata.Nfa.Thompson.PikeVM
import Tests.Harness
import Tests.Golden

/-!
Suite `automata-nfa` (PLAN.md P3.5 to P3.8): Thompson NFAs and their builder.

P3.5 (`nfa.rs`, `builder.rs`, `error.rs`). There is no PikeVM yet (P3.9), so the doc examples
of `builder.rs` and the `always_match` and `never_match` tests of `nfa.rs`, which search with
one, are checked through the NFA they build instead: its states as Rust's `Debug` prints them
and the facts the builder computes. The
searches themselves are ported with the PikeVM.

Every expected dump, byte count and error message below was printed by a throwaway Rust
program linking `reference/regex-automata-0.4.15` (features `std, syntax, nfa-thompson,
nfa-pikevm`) that ran the same builder calls (PROGRESS.md, session 24). Cases not from Rust's
examples: `extra` (sparse states of 0, 1 and 3 transitions, unions of 0, 1, 2 and 3
alternates both ways, chains of empty states, look states, escaped bytes), `gap` (a skipped
capture group, two patterns, a look state as a pattern's start), the error cases and the
size limit.
That program dropped the "transition equivalence classes" line. P15.6 (session 89) added it to
each dump, derived from Rust's `Inner::add` rules (every transition range and look state
splits the classes); the same rules are checked against Rust on every record of `nfa.jsonl`.

P3.6a (`compiler.rs`, `literal_trie.rs`): the Rust tests with their exact state lists, the
literal trie's `zap` and `maker`, the doc examples that need no search, and `compileOracle`,
whose dumps are golden data from the oracle's `nfa` subcommand (TESTING.md section 3).

P14.1 (the reverse compiler): `compile_non_binary_union` and the two reverse prefix tests in
`compileReverse`, with the `UnsupportedCaptures` error; the `reverse` lines of
`scripts/nfa-corpus.txt` (`compileOracle`); and `utf8Automata` runs on the reverse NFA of each
class too, fed each encoding back to front.

P3.7: `compile_repetition` (in `compileBasics`) and the repetition lines of
`scripts/nfa-corpus.txt` (`compileOracle`).

P3.8 (the `Utf8Compiler`, `map.rs`): `compile_class_unicode`, the `nfa_size_limit` doc example,
the Unicode class lines of `scripts/nfa-corpus.txt`, and `utf8Automata`, which runs each class
NFA on scalar encodings with a set simulation. `empty_class_unicode` is in `emptyClasses`.

P12.3 (not Rust tests): `pikevmAllocs`, a search on a used cache allocates as many objects
for a haystack as for one 16 times as long, and leaves the cache's arrays where they were.
-/
namespace Tests.AutomataNfa
open Leangrep.RegexAutomata (PatternID StateID SmallIndex)
open Leangrep.RegexAutomata.Nfa.Thompson
open Leangrep.RegexSyntax (Hir)
open Leangrep.RegexSyntax.Hir (Look LookSet)

/-- Run builder calls on a new builder. -/
def exec (m : BuilderM α) : Except BuildError α := m.run' Builder.new

/-- `builder.build(startAnchored, startUnanchored)` inside a run. -/
def build (startAnchored startUnanchored : StateID) : BuilderM NFA := fun b => do
  return (← b.build startAnchored startUnanchored, b)

def memoryUsage : BuilderM Nat := fun b => pure (b.memoryUsage, b)

def tr (start stop : UInt8) (next : Nat := 0) : Transition := ⟨start, stop, StateID.must next⟩
def sid (n : Nat) : StateID := StateID.must n
def looks (ls : List Look) : LookSet := ls.foldl LookSet.insert LookSet.empty

-- Expected dumps, from the Rust program (module header).
def dump0 : String := r#"thompson::NFA(
^000000: capture(pid=0, group=0, slot=0) => 1
 000001: capture(pid=0, group=0, slot=1) => 2
 000002: MATCH(0)

transition equivalence classes: ByteClasses(0 => [\x00-\xFF], 1 => [EOI])
)
"#

def dump1 : String := r#"thompson::NFA(
^000000: FAIL

transition equivalence classes: ByteClasses(0 => [\x00-\xFF], 1 => [EOI])
)
"#

def dump2 : String := r#"thompson::NFA(
^000000: capture(pid=0, group=0, slot=0) => 1
 000001: a-z => 2
 000002: binary-union(1, 3)
 000003: capture(pid=0, group=0, slot=1) => 4
 000004: MATCH(0)

transition equivalence classes: ByteClasses(0 => [\x00-`], 1 => [a-z], 2 => [{-\xFF], 3 => [EOI])
)
"#

def dump3 : String := r#"thompson::NFA(
>000000: binary-union(2, 1)
 000001: \x00-\xFF => 0
^000002: binary-union(3, 9)
 000003: capture(pid=0, group=0, slot=0) => 4
 000004: capture(pid=0, group=1, slot=4) => 5
 000005: a-z => 6
 000006: capture(pid=0, group=1, slot=5) => 7
 000007: capture(pid=0, group=0, slot=1) => 8
 000008: MATCH(0)
 000009: capture(pid=1, group=0, slot=2) => 10
 000010: capture(pid=1, group=1, slot=6) => 11
 000011: A-Z => 12
 000012: capture(pid=1, group=1, slot=7) => 13
 000013: capture(pid=1, group=0, slot=3) => 14
 000014: MATCH(1)

START(000000): 3
START(000001): 9

transition equivalence classes: ByteClasses(0 => [\x00-@], 1 => [A-Z], 2 => [[-`], 3 => [a-z], 4 => [{-\xFF], 5 => [EOI])
)
"#

def dump4 : String := r#"thompson::NFA(
^000000: union(1, 2, 3, 7, 5, 6, 8, 11)
 000001: FAIL
 000002: ' ' => 7
 000003: sparse(\n => 7, a-c => 7, \x80-\xFF => 7)
 000004: FAIL
 000005: binary-union(8, 4)
 000006: union(9, 7, 10)
 000007: MATCH(0)
 000008: WordStartAscii => 7
 000009: StartLF => 7
 000010: FAIL
 000011: \'-\\ => 7

transition equivalence classes: ByteClasses(0 => [\x00-\t], 1 => [\n], 2 => [\x0B-\x1F], 3 => [' '], 4 => [!-&], 5 => [\'-/], 6 => [0-9], 7 => [:-@], 8 => [A-Z], 9 => [[-\\], 10 => []-^], 11 => [_], 12 => [`], 13 => [a-c], 14 => [d-z], 15 => [{-\x7F], 16 => [\x80-\xFF], 17 => [EOI])
)
"#

def dump5 : String := r#"thompson::NFA(
 000000: capture(pid=0, group=0, slot=0) => 1
 000001: capture(pid=0, group=2, slot=6) => 2
 000002: capture(pid=0, group=2, slot=7) => 3
 000003: capture(pid=0, group=0, slot=1) => 4
 000004: MATCH(0)
^000005: End => 6
 000006: capture(pid=1, group=0, slot=2) => 7
 000007: capture(pid=1, group=0, slot=3) => 8
 000008: MATCH(1)

START(000000): 0
START(000001): 5

transition equivalence classes: ByteClasses(0 => [\x00-\xFF], 1 => [EOI])
)
"#

/-- Check a built NFA's dump and the facts Rust's oracle printed for it. -/
def checkNfa (name : String) (r : Except BuildError NFA) (dump : String)
    (patternLen : Nat) (hasCapture hasEmpty utf8 alwaysAnchored : Bool)
    (lookAny lookPrefixAny : LookSet := LookSet.empty) : TestM (Option NFA) := do
  match r with
  | .error e => fail name s!"build failed: {e}"; return none
  | .ok nfa =>
    checkEq s!"{name}: states" nfa.toDebug dump
    checkEq s!"{name}: pattern_len" nfa.patternLen patternLen
    checkEq s!"{name}: has_capture" nfa.hasCapture hasCapture
    checkEq s!"{name}: has_empty" nfa.hasEmpty hasEmpty
    checkEq s!"{name}: is_utf8" nfa.isUtf8 utf8
    checkEq s!"{name}: is_reverse" nfa.isReverse false
    checkEq s!"{name}: is_always_start_anchored" nfa.isAlwaysStartAnchored alwaysAnchored
    checkEq s!"{name}: look_set_any" nfa.lookSetAny lookAny
    checkEq s!"{name}: look_set_prefix_any" nfa.lookSetPrefixAny lookPrefixAny
    return some nfa

/-- `nfa.rs` tests `always_match` and `never_match`: their NFAs. -/
def alwaysNever : TestM Unit := do
  let _ ← checkNfa "always_match" (.ok NFA.alwaysMatch) dump0 1 true true false true
  let _ ← checkNfa "never_match" (.ok NFA.neverMatch) dump1 0 false false false true
  -- The `always_match` and `never_match` tests of `nfa.rs`, which search with a PikeVM.
  for (name, nfa, yes) in [("always_match", NFA.alwaysMatch, true), ("never_match", NFA.neverMatch, false)] do
    match PikeVM.newFromNfa nfa with
    | .error e => fail s!"automata-nfa/{name}/pikevm" (toString e)
    | .ok re =>
      for (hay, start, stop) in [("", 0, 0), ("a", 0, 1), ("a", 1, 1), ("ab", 0, 2), ("ab", 1, 2), ("ab", 2, 2)] do
        let input := (Leangrep.RegexAutomata.Input.new hay.toUTF8).setRange start stop
        let caps := (re.search input re.createCaptures).run' re.createCache
        checkEq s!"automata-nfa/{name}/{hay}/{start}..{stop}" (caps.getMatch.map (·.end))
          (if yes then some start else none)

/-- The doc examples of `pikevm.rs` that run one search (`is_match`, `find`, `captures`,
`search`, `search_slots`), and leftmost-first priority among more than two alternates. -/
def pikevmRun (re : PikeVM) (m : StateM PikeVM.Cache α) : α := m.run' re.createCache

open Leangrep.RegexAutomata (Input Match) in
/-- The doc examples of `pikevm.rs` that run one search. -/
def pikevmDocs : TestM Unit := do
  let pv (name : String) (r : Except BuildError PikeVM) (k : PikeVM → TestM Unit) : TestM Unit :=
    match r with
    | .ok re => k re
    | .error e => fail s!"automata-nfa/pikevm/{name}" (toString e)
  let run := @pikevmRun
  let snow := (Input.new "☃".toUTF8).setSpan ⟨1, 2⟩
  pv "is_match" (PikeVM.new "a*") fun re =>
    checkEq "automata-nfa/pikevm/is_match/utf8" (run re (re.isMatch snow)) false
  pv "is_match" (({ thompson := { config := { utf8 := some false } } } : PikeVM.Builder).build "a*") fun re =>
    checkEq "automata-nfa/pikevm/is_match/no-utf8" (run re (re.isMatch snow)) true
  pv "find" (PikeVM.new "foo[0-9]+") fun re =>
    checkEq "automata-nfa/pikevm/find" (run re (re.find (.new "foo12345".toUTF8))) (some (Match.must 0 ⟨0, 8⟩))
  pv "find" (PikeVM.new "abc|a") fun re =>
    checkEq "automata-nfa/pikevm/find/leftmost-first" (run re (re.find (.new "abc".toUTF8))) (some (Match.must 0 ⟨0, 3⟩))
  pv "captures" (PikeVM.new r"^([0-9]{4})-([0-9]{2})-([0-9]{2})$") fun re => do
    let caps := run re (re.captures (.new "2010-03-14".toUTF8) re.createCaptures)
    checkEq "automata-nfa/pikevm/captures"
      (caps.isMatch, caps.getGroup 1, caps.getGroup 2, caps.getGroup 3)
      (true, some ⟨0, 4⟩, some ⟨5, 7⟩, some ⟨8, 10⟩)
  pv "search" (PikeVM.newMany #["[a-z0-9]{6}", "[a-z][a-z0-9]{5}"]) fun re => do
    let hay := "foo123".toUTF8
    let caps := run re (re.search (.new hay) re.createCaptures)
    checkEq "automata-nfa/pikevm/search/any" caps.getMatch (some (Match.must 0 ⟨0, 6⟩))
    let input := (Input.new hay).setAnchored (.pattern (PatternID.must 1))
    let caps := run re (re.search input re.createCaptures)
    checkEq "automata-nfa/pikevm/search/pattern" caps.getMatch (some (Match.must 1 ⟨0, 6⟩))
  pv "search" (PikeVM.new r"\b[0-9]{3}\b") fun re => do
    let hay := "foo123bar".toUTF8
    let caps := run re (re.search (.new (hay.extract 3 6)) re.createCaptures)
    checkEq "automata-nfa/pikevm/search/sub-slice" caps.getMatch (some (Match.must 0 ⟨0, 3⟩))
    let caps := run re (re.search ((Input.new hay).setRange 3 6) re.createCaptures)
    checkEq "automata-nfa/pikevm/search/range" caps.getMatch none
  pv "search_slots" (PikeVM.newMany #[r"\pL+", r"\d+"]) fun re => do
    let (pid, slots) := run re (re.searchSlots (.new "!@#123".toUTF8) (Array.replicate 4 none))
    checkEq "automata-nfa/pikevm/search_slots" (pid, slots[2]!, slots[3]!)
      (some (PatternID.must 1), some 3, some 6)
  -- A union of three alternates: the earliest that matches wins, whatever its length.
  for (pat, stop) in [("[a-z]|[a-z]{2}|[a-z]{3}", 1), ("[a-z]{2}|[a-z]|[a-z]{3}", 2),
      ("[a-z]{3}|[a-z]|[a-z]{2}", 3), ("x|[a-z]|[a-z]{2}", 1), ("x|[a-z]{2}|[a-z]", 2),
      ("x|y|[a-z]{3}|[a-z]", 3)] do
    pv "union" (PikeVM.new pat) fun re =>
      checkEq s!"automata-nfa/pikevm/union/{pat}" (run re (re.find (.new "abc".toUTF8)))
        (some (Match.must 0 ⟨0, stop⟩))
  -- The doc examples of `find_iter` and `captures_iter`.
  let foos := Input.new "foo1 foo12 foo123".toUTF8
  pv "find_iter" (PikeVM.new "foo[0-9]+") fun re =>
    checkEq "automata-nfa/pikevm/find_iter" (run re ((re.findIter foos).toArray))
      #[Match.must 0 ⟨0, 4⟩, Match.must 0 ⟨5, 10⟩, Match.must 0 ⟨11, 17⟩]
  pv "captures_iter" (PikeVM.new "foo(?P<numbers>[0-9]+)") fun re =>
    checkEq "automata-nfa/pikevm/captures_iter"
      ((run re ((re.capturesIter foos).toArray)).map (·.getGroupByName "numbers"))
      #[some ⟨3, 4⟩, some ⟨8, 10⟩, some ⟨14, 17⟩]
  -- `iter::Searcher`: an empty match where the last match ended is skipped, for matches and
  -- half matches (which the PikeVM's iterators do not use).
  pv "iter" (PikeVM.new "a*") fun re =>
    checkEq "automata-nfa/iter/advance" (run re ((re.findIter (.new "aab".toUTF8)).toArray (some 10)))
      #[Match.must 0 ⟨0, 2⟩, Match.must 0 ⟨3, 3⟩]
  for (pat, hay, want) in [("a*", "aab", #[2, 3]), ("[a-z]", "ab", #[1, 2])] do
    pv "iter" (PikeVM.new pat) fun re => do
      let finder (input : Input) : ExceptT Leangrep.RegexAutomata.MatchError Id
          (Option Leangrep.RegexAutomata.HalfMatch) :=
        pure <| (run re (re.find input)).map fun m => .new m.pattern m.end
      let step := (Leangrep.RegexAutomata.Util.Iter.Searcher.tryAdvanceHalf finder).run
      -- At most 10 steps, so a broken rule fails instead of looping.
      let ends := Id.run do
        let mut it := Leangrep.RegexAutomata.Util.Iter.Searcher.new (.new hay.toUTF8)
        let mut ends := #[]
        for _ in [0:10] do
          match step it with
          | .ok (some m, it') => ends := ends.push m.offset; it := it'
          | _ => break
        return ends
      checkEq s!"automata-nfa/iter/advance_half/{pat}/{hay}" ends want

/-- The first doc example of `builder.rs`: `[a-z]+` by hand, with group 0. -/
def docPlus : TestM Unit := do
  let r := exec do
    let _ ← Builder.startPattern
    let start ← Builder.addCaptureStart (sid 0) 0 none
    let range ← Builder.addRange (tr 'a'.toUInt8 'z'.toUInt8)
    let alt ← Builder.addUnion #[]
    let stop ← Builder.addCaptureEnd (sid 0) 0
    let mat ← Builder.addMatch
    Builder.patch start range
    Builder.patch range alt
    Builder.patch alt range
    Builder.patch alt stop
    Builder.patch stop mat
    let _ ← Builder.finishPattern start
    return (← memoryUsage, ← build start start)
  match r with
  | .error e => fail "builder doc 1" s!"{e}"
  | .ok (mem, nfa) =>
    checkEq "builder doc 1: memory_usage" mem 168
    let some nfa ← checkNfa "builder doc 1" (.ok nfa) dump2 1 true false false true | return
    checkEq "builder doc 1: start_pattern(0)" (nfa.startPattern (PatternID.must 0)) (some (sid 0))
    checkEq "builder doc 1: start_pattern(1)" (nfa.startPattern (PatternID.must 1)) none
    checkEq "builder doc 1: patterns" nfa.patterns #[PatternID.must 0]

/-- The doc example of `add_capture_start`: a duplicate group name fails at `build`. -/
def docDuplicate : TestM Unit := do
  let r := exec do
    let _ ← Builder.startPattern
    let start ← Builder.addCaptureStart (sid 0) 0 none
    let _ ← Builder.addCaptureStart (sid 0) 1 (some "foo")
    let _ ← Builder.addCaptureStart (sid 0) 2 (some "foo")
    let _ ← Builder.finishPattern start
    build start start
  match r with
  | .ok _ => fail "add_capture_start doc" "build succeeded"
  | .error e =>
    checkEq "add_capture_start doc: kind" e.kind
      (.captures (.duplicate (PatternID.must 0) "foo"))
    checkEq "add_capture_start doc: message" e.toString "error with capture groups"

/-- The doc example of `add_capture_end`: two patterns and an unanchored prefix. -/
def docTwoPatterns : TestM Unit := do
  let r := exec do
    let up ← Builder.addUnionReverse #[]
    let any ← Builder.addRange (tr 0 255)
    Builder.patch up any
    Builder.patch any up
    let alt ← Builder.addUnion #[]
    Builder.patch up alt
    let mut starts := #[]
    for (lo, hi) in [('a'.toUInt8, 'z'.toUInt8), ('A'.toUInt8, 'Z'.toUInt8)] do
      let _ ← Builder.startPattern
      let s0 ← Builder.addCaptureStart (sid 0) 0 none
      let f0 ← Builder.addCaptureStart (sid 0) 1 (some "foo")
      let r ← Builder.addRange (tr lo hi)
      let fe ← Builder.addCaptureEnd (sid 0) 1
      let e0 ← Builder.addCaptureEnd (sid 0) 0
      let m0 ← Builder.addMatch
      Builder.patch s0 f0
      Builder.patch f0 r
      Builder.patch r fe
      Builder.patch fe e0
      Builder.patch e0 m0
      let _ ← Builder.finishPattern s0
      starts := starts.push s0
    for s in starts do Builder.patch alt s
    return (← memoryUsage, ← build alt up)
  match r with
  | .error e => fail "builder doc 2" s!"{e}"
  | .ok (mem, nfa) =>
    checkEq "builder doc 2: memory_usage" mem 496
    let some nfa ← checkNfa "builder doc 2" (.ok nfa) dump3 2 true false false false | return
    checkEq "builder doc 2: foo of pattern 0" (nfa.groupInfo.toIndex (PatternID.must 0) "foo")
      (some 1)
    checkEq "builder doc 2: foo of pattern 1" (nfa.groupInfo.toIndex (PatternID.must 1) "foo")
      (some 1)
    checkEq "builder doc 2: slot_len" nfa.groupInfo.slotLen 8

/-- Empty-state removal and the conversion of every builder state kind. -/
def extra : TestM Unit := do
  let r := exec do
    let _ ← Builder.startPattern
    let u ← Builder.addUnion #[]                                                  -- 0
    let sp0 ← Builder.addSparse #[]                                               -- 1
    let sp1 ← Builder.addSparse #[tr ' '.toUInt8 ' '.toUInt8 9]                   -- 2
    let sp3 ← Builder.addSparse
      #[tr '\n'.toUInt8 '\n'.toUInt8 9, tr 'a'.toUInt8 'c'.toUInt8 9, tr 0x80 0xFF 9] -- 3
    let u0 ← Builder.addUnion #[]                                                 -- 4
    let u1 ← Builder.addUnion #[]                                                 -- 5
    let ur2 ← Builder.addUnionReverse #[]                                         -- 6
    let ur3 ← Builder.addUnionReverse #[]                                         -- 7
    let e1 ← Builder.addEmpty                                                     -- 8
    let m ← Builder.addMatch                                                      -- 9
    let e2 ← Builder.addEmpty                                                     -- 10
    let lk ← Builder.addLook (sid 0) .wordStartAscii                              -- 11
    let lk2 ← Builder.addLook (sid 0) .startLF                                    -- 12
    let f ← Builder.addFail                                                       -- 13
    let rg ← Builder.addRange (tr '\''.toUInt8 '\\'.toUInt8)                      -- 14
    for x in [sp0, sp1, sp3, u1, ur2, ur3, lk, rg] do Builder.patch u x
    Builder.patch u1 e1
    Builder.patch e1 e2
    Builder.patch e2 m
    Builder.patch ur2 u0
    Builder.patch ur2 lk
    Builder.patch ur3 f
    Builder.patch ur3 e2
    Builder.patch ur3 lk2
    Builder.patch lk e1
    Builder.patch lk2 m
    Builder.patch rg m
    let _ ← Builder.finishPattern u
    return (← memoryUsage, ← build u u)
  match r with
  | .error e => fail "extra" s!"{e}"
  | .ok (mem, nfa) =>
    checkEq "extra: memory_usage" mem 568
    let some nfa ← checkNfa "extra" (.ok nfa) dump4 1 false true false true (looks [.startLF, .wordStartAscii])
      (looks [.startLF, .wordStartAscii]) | return
    -- The states' own queries.
    let sparse := nfa.state (sid 3)
    checkEq "extra: is_epsilon sparse" sparse.isEpsilon false
    checkEq "extra: is_epsilon union" (nfa.state (sid 0)).isEpsilon true
    checkEq "extra: is_epsilon binary-union" (nfa.state (sid 5)).isEpsilon true
    checkEq "extra: is_epsilon look" (nfa.state (sid 8)).isEpsilon true
    checkEq "extra: is_epsilon match" (nfa.state (sid 7)).isEpsilon false
    checkEq "extra: is_epsilon fail" (nfa.state (sid 1)).isEpsilon false
    match sparse with
    | .sparse s =>
      checkEq "extra: sparse \\n" (s.matchesByte '\n'.toUInt8) (some (sid 7))
      checkEq "extra: sparse b" (s.matchesByte 'b'.toUInt8) (some (sid 7))
      checkEq "extra: sparse d" (s.matchesByte 'd'.toUInt8) none
      checkEq "extra: sparse \\x00" (s.matchesByte 0) none
      checkEq "extra: sparse \\xFF" (s.matchesByte 0xFF) (some (sid 7))
      checkEq "extra: sparse matches past end" (s.matchesAt "a".toUTF8 1) none
      checkEq "extra: sparse matches at 1" (s.matchesAt "xc".toUTF8 1) (some (sid 7))
    | _ => fail "extra: state 3" "not sparse"
    let t := tr 'b'.toUInt8 'd'.toUInt8
    checkEq "transition: a" (t.matchesByte 'a'.toUInt8) false
    checkEq "transition: b" (t.matchesByte 'b'.toUInt8) true
    checkEq "transition: d" (t.matchesByte 'd'.toUInt8) true
    checkEq "transition: e" (t.matchesByte 'e'.toUInt8) false
    checkEq "transition: past end" (t.matchesAt "ab".toUTF8 2) false
    checkEq "transition: at 1" (t.matchesAt "ab".toUTF8 1) true

/-- A skipped group gets no name; a pattern may start with a look state. -/
def gap : TestM Unit := do
  let r := exec do
    modify (·.setUtf8 true)
    let _ ← Builder.startPattern
    let c0 ← Builder.addCaptureStart (sid 0) 0 none
    let c2 ← Builder.addCaptureStart (sid 0) 2 (some "x")
    let c2e ← Builder.addCaptureEnd (sid 0) 2
    let c0e ← Builder.addCaptureEnd (sid 0) 0
    let m ← Builder.addMatch
    Builder.patch c0 c2
    Builder.patch c2 c2e
    Builder.patch c2e c0e
    Builder.patch c0e m
    let _ ← Builder.finishPattern c0
    let _ ← Builder.startPattern
    let l ← Builder.addLook (sid 0) .end
    let d0 ← Builder.addCaptureStart (sid 0) 0 none
    let d0e ← Builder.addCaptureEnd (sid 0) 0
    let m2 ← Builder.addMatch
    Builder.patch l d0
    Builder.patch d0 d0e
    Builder.patch d0e m2
    let _ ← Builder.finishPattern l
    build l l
  let some nfa ← checkNfa "gap" r dump5 2 true true true true (looks [.end]) (looks [.end]) | return
  checkEq "gap: slot_len" nfa.groupInfo.slotLen 8
  checkEq "gap: all_names" nfa.groupInfo.allNames
    #[(PatternID.must 0, 0, none), (PatternID.must 0, 1, none), (PatternID.must 0, 2, some "x"),
      (PatternID.must 1, 0, none)]

/-- The error message of a failed run, `none` on success. -/
def msg (r : Except BuildError α) : Option String :=
  match r with | .error e => some e.toString | .ok _ => none

/-- Errors: capture indices, the size limit, and `clear`. -/
def errors : TestM Unit := do
  checkEq "invalid capture start"
    (msg (exec do let _ ← Builder.startPattern; Builder.addCaptureStart (sid 0) 0xFFFF_FFFF none))
    (some "capture group index 4294967295 is invalid (too big or discontinuous)")
  checkEq "invalid capture end"
    (msg (exec do let _ ← Builder.startPattern; Builder.addCaptureEnd (sid 0) 0x8000_0000))
    (some "capture group index 2147483648 is invalid (too big or discontinuous)")
  checkEq "largest capture index"
    (msg (exec do let _ ← Builder.startPattern; Builder.addCaptureEnd (sid 0) 0x7FFF_FFFE)) none
  -- 32 bytes a state: the fourth state passes a limit of 100.
  let adds : BuilderM (Array Nat) := do
    Builder.setSizeLimit (some 100)
    let mut ids := #[]
    for _ in [0:3] do ids := ids.push (← Builder.addFail).asUsize
    return ids
  checkEq "size limit: three states fit" (exec adds |>.toOption) (some #[0, 1, 2])
  match exec (do let _ ← adds; Builder.addFail) with
  | .ok _ => fail "size limit: fourth state" "no error"
  | .error e =>
    checkEq "size limit: fourth state" e.toString
      "heap usage during NFA compilation exceeded limit of 100"
    checkEq "size limit: size_limit" e.sizeLimit (some 100)
  -- A union grows by 4 bytes an alternate: 96 + 4 fits, 96 + 8 does not.
  let unionM : BuilderM StateID := do
    let u ← Builder.addUnion #[]
    let _ ← Builder.addFail
    let _ ← Builder.addFail
    Builder.setSizeLimit (some 100)
    Builder.patch u (sid 0)
    return u
  checkEq "size limit: one alternate fits" (msg (exec unionM)) none
  checkEq "size limit: two alternates do not"
    (msg (exec do let u ← unionM; Builder.patch u (sid 0)))
    (some "heap usage during NFA compilation exceeded limit of 100")
  checkEq "size limit: set below usage"
    (msg (exec do let _ ← Builder.addFail; let _ ← Builder.addFail; Builder.setSizeLimit (some 10)))
    (some "heap usage during NFA compilation exceeded limit of 10")
  let sparseUnion : BuilderM Nat := do
    let _ ← Builder.addSparse #[tr 1 2, tr 3 4, tr 5 6]
    let _ ← Builder.addUnion #[sid 0, sid 0]
    memoryUsage
  checkEq "memory_usage: sparse and union" (exec sparseUnion |>.toOption) (some 96)
  let cleared : BuilderM (Nat × Nat × Option PatternID) := do
    let _ ← Builder.startPattern
    let _ ← Builder.addFail
    modify (·.clear)
    fun b => pure ((b.patternLen, b.memoryUsage, b.patternId), b)
  checkEq "clear" (exec cleared |>.toOption) (some (0, 0, none))
  checkEq "too many states message" (BuildError.tooManyStates 5).toString
    "attempted to compile 5 NFA states, which exceeds the limit of 2147483647"
  checkEq "too many patterns message" (BuildError.tooManyPatterns 5).toString
    "attempted to compile 5 patterns, which exceeds the limit of 2147483647"

/-! ### P3.6: `compiler.rs` and `literal_trie.rs` -/

def sByte (byte : UInt8) (next : Nat) : State := .byteRange (tr byte byte next)
def sRange (start stop : UInt8) (next : Nat) : State := .byteRange (tr start stop next)
def sSparse (ts : List (UInt8 × UInt8 × Nat)) : State :=
  .sparse ⟨ts.toArray.map fun (start, stop, next) => tr start stop next⟩
def sLook (look : Look) (next : Nat) : State := .look look (sid next)
def sBinUnion (alt1 alt2 : Nat) : State := .binaryUnion (sid alt1) (sid alt2)
def sCap (next pattern index slot : Nat) : State :=
  .capture (sid next) (PatternID.must pattern) (SmallIndex.must index) (SmallIndex.must slot)
def sFail : State := .fail
def sMatch (id : Nat) : State := .match (PatternID.must id)
def b (c : Char) : UInt8 := c.toUInt8

/-- The Rust tests' `build`: no capture states, no unanchored prefix. -/
def buildPattern (pattern : String) : Except BuildError NFA :=
  NFA.compiler.configure { whichCaptures := some .none, unanchoredPrefix := some false }
    |>.build pattern

def checkStates (name : String) (r : Except BuildError NFA) (expected : Array State) :
    TestM (Option NFA) := do
  match r with
  | .error e => fail name s!"build failed: {e}"; return none
  | .ok nfa => checkEq name nfa.states expected; return some nfa

def noCaptures : Config := { whichCaptures := some .none }

/-- `compile_unanchored_prefix` and the two forward anchor tests. -/
def compileUnanchoredPrefix : TestM Unit := do
  let c := NFA.compiler.configure noCaptures
  let _ ← checkStates "compile_unanchored_prefix" (c.build "a")
    #[sBinUnion 2 1, sRange 0 255 0, sByte (b 'a') 3, sMatch 0]
  let _ ← checkStates "compile_no_unanchored_prefix_with_start_anchor" (c.build "^a")
    #[sLook .start 1, sByte (b 'a') 2, sMatch 0]
  let _ ← checkStates "compile_yes_unanchored_prefix_with_end_anchor" (c.build "a$")
    #[sBinUnion 2 1, sRange 0 255 0, sByte (b 'a') 3, sLook .end 4, sMatch 0]

def compileBasics : TestM Unit := do
  let _ ← checkStates "compile_empty" (buildPattern "") #[sMatch 0]
  let _ ← checkStates "compile_literal: a" (buildPattern "a") #[sByte (b 'a') 1, sMatch 0]
  let _ ← checkStates "compile_literal: ab" (buildPattern "ab")
    #[sByte (b 'a') 1, sByte (b 'b') 2, sMatch 0]
  let _ ← checkStates "compile_literal: ☃" (buildPattern "☃")
    #[sByte 0xE2 1, sByte 0x98 2, sByte 0x83 3, sMatch 0]
  let nonUtf8 : Compiler := { NFA.compiler with parser := { hir := { utf8 := false } } }
  let _ ← checkStates "compile_literal: (?-u)\\xFF"
    (nonUtf8.configure { noCaptures with unanchoredPrefix := some false } |>.build "(?-u)\\xFF")
    #[sByte 0xFF 1, sMatch 0]
  let _ ← checkStates "compile_class_ascii: [a-z]" (buildPattern "[a-z]")
    #[sRange (b 'a') (b 'z') 1, sMatch 0]
  let _ ← checkStates "compile_class_ascii: [x-za-c]" (buildPattern "[x-za-c]")
    #[sSparse [(b 'a', b 'c', 1), (b 'x', b 'z', 1)], sMatch 0]
  let _ ← checkStates "compile_repetition: a?" (buildPattern "a?")
    #[sBinUnion 1 2, sByte (b 'a') 2, sMatch 0]
  let _ ← checkStates "compile_repetition: a??" (buildPattern "a??")
    #[sBinUnion 2 1, sByte (b 'a') 2, sMatch 0]
  let _ ← checkStates "compile_group: ab+" (buildPattern "ab+")
    #[sByte (b 'a') 1, sByte (b 'b') 2, sBinUnion 1 3, sMatch 0]
  let _ ← checkStates "compile_group: (ab)" (buildPattern "(ab)")
    #[sByte (b 'a') 1, sByte (b 'b') 2, sMatch 0]
  let _ ← checkStates "compile_group: (ab)+" (buildPattern "(ab)+")
    #[sByte (b 'a') 1, sByte (b 'b') 2, sBinUnion 0 3, sMatch 0]
  let _ ← checkStates "compile_alternation: a|b" (buildPattern "a|b")
    #[sRange (b 'a') (b 'b') 1, sMatch 0]
  let _ ← checkStates "compile_alternation: ab|cd" (buildPattern "ab|cd")
    #[sByte (b 'b') 3, sByte (b 'd') 3, sSparse [(b 'a', b 'a', 0), (b 'c', b 'c', 1)], sMatch 0]
  let _ ← checkStates "compile_alternation: |b" (buildPattern "|b")
    #[sByte (b 'b') 2, sBinUnion 2 0, sMatch 0]
  let _ ← checkStates "compile_alternation: a|" (buildPattern "a|")
    #[sByte (b 'a') 2, sBinUnion 0 2, sMatch 0]

def compileManyStartPattern : TestM Unit := do
  let r := NFA.compiler.configure { noCaptures with unanchoredPrefix := some false }
    |>.buildMany #["a", "b"]
  let some nfa ← checkStates "compile_many_start_pattern" r
    #[sByte (b 'a') 1, sMatch 0, sByte (b 'b') 3, sMatch 1, sBinUnion 0 2] | return
  checkEq "compile_many_start_pattern: start_anchored" nfa.startAnchored.asUsize 4
  checkEq "compile_many_start_pattern: start_unanchored" nfa.startUnanchored.asUsize 4
  checkEq "compile_many_start_pattern: start_pattern(0)" (nfa.startPattern (PatternID.must 0))
    (some (sid 0))
  checkEq "compile_many_start_pattern: start_pattern(1)" (nfa.startPattern (PatternID.must 1))
    (some (sid 2))

/-- `empty_class_bytes` and `empty_class_unicode`: hand-written HIRs (the parser forbids an
empty class). -/
def emptyClasses : TestM Unit := do
  let c := NFA.compiler.configure { noCaptures with unanchoredPrefix := some false }
  let _ ← checkStates "empty_class_bytes"
    (c.buildFromHir (Hir.class (.bytes (Hir.ClassBytes.new #[])))) #[sFail, sMatch 0]
  let _ ← checkStates "empty_class_unicode"
    (c.buildFromHir (Hir.class (.unicode (Hir.ClassUnicode.new #[])))) #[sFail, sMatch 0]

def compileCaptures : TestM Unit := do
  let c (w : WhichCaptures) :=
    NFA.compiler.configure { unanchoredPrefix := some false, whichCaptures := some w }
  if let some nfa ← checkStates "compile_captures_all" ((c .all).build "a(b)c")
      #[sCap 1 0 0 0, sByte (b 'a') 2, sCap 3 0 1 2, sByte (b 'b') 4, sCap 5 0 1 3,
        sByte (b 'c') 6, sCap 7 0 0 1, sMatch 0] then
    checkEq "compile_captures_all: all_group_len" nfa.groupInfo.allGroupLen 2
  if let some nfa ← checkStates "compile_captures_implicit" ((c .implicit).build "a(b)c")
      #[sCap 1 0 0 0, sByte (b 'a') 2, sByte (b 'b') 3, sByte (b 'c') 4, sCap 5 0 0 1,
        sMatch 0] then
    checkEq "compile_captures_implicit: all_group_len" nfa.groupInfo.allGroupLen 1
  if let some nfa ← checkStates "compile_captures_none" ((c .none).build "a(b)c")
      #[sByte (b 'a') 1, sByte (b 'b') 2, sByte (b 'c') 3, sMatch 0] then
    checkEq "compile_captures_none: all_group_len" nfa.groupInfo.allGroupLen 0

/-- Rust's test-only `LiteralTrie::compile_to_hir`: the trie as an equivalent HIR. -/
partial def trieToHir (trie : LiteralTrie) (id : StateID := .ZERO) : Hir := Id.run do
  let st := trie.states[id.asUsize]!
  let mut alt := #[]
  for h : i in [0:st.allChunks.size] do
    if i > 0 then alt := alt.push Hir.empty
    let (start, stop) := st.allChunks[i]
    if start == stop then continue
    let chunkAlt := st.transitions[start:stop].toArray.map fun t =>
      Hir.concat #[Hir.literal ⟨#[t.byte]⟩, trieToHir trie t.next]
    alt := alt.push (Hir.alternation chunkAlt)
  return Hir.alternation alt

/-- `literal_trie.rs` tests `zap` and `maker`. -/
def literalTrie : TestM Unit := do
  let lit (s : String) := Hir.literal s.toUTF8
  let trie (lits : List String) := lits.foldlM (fun t s => t.add s.toUTF8) LiteralTrie.forward
  match trie ["zapper", "z", "zap"] with
  | .error e => fail "zap" s!"{e}"
  | .ok t =>
    checkEq "zap" (trieToHir t)
      (Hir.concat #[lit "z", Hir.alternation #[lit "apper", Hir.empty, lit "ap"]])
  match trie ["make", "maple", "maker"] with
  | .error e => fail "maker" s!"{e}"
  | .ok t =>
    checkEq "maker" (trieToHir t)
      (Hir.concat #[lit "ma", Hir.alternation #[
        Hir.concat #[lit "ke", Hir.alternation #[Hir.empty, lit "r"]], lit "ple"]])

/-- The doc examples of `configure` and `syntax` (the others search with a PikeVM, P3.9). -/
def compilerDocs : TestM Unit := do
  match NFA.compiler.configure { nfaSizeLimit := some (some 1000) } |>.build "(?-u)\\w" with
  | .error e => fail "configure doc" s!"{e}"
  | .ok nfa => checkEq "configure doc: pattern_len" nfa.patternLen 1
  match ({ NFA.compiler with parser := { hir := { unicode := false } } } : Compiler).build "\\w" with
  | .error e => fail "syntax doc" s!"{e}"
  | .ok nfa => check "syntax doc: fewer than 15 states" (nfa.states.size < 15)
  checkEq "size limit through the compiler"
    (msg (NFA.compiler.configure { nfaSizeLimit := some (some 100) } |>.build "abcdef"))
    (some "heap usage during NFA compilation exceeded limit of 100")
  -- Not from Rust (P10R.5): the copies of a repetition are compiled one at a time, so the
  -- size limit stops a count that could never be built.
  for p in ["a{4294967295}", "a{4294967295,}", "a{4294967294,4294967295}", "a{1,4294967295}"] do
    checkEq s!"size limit stops {p}"
      (msg (NFA.compiler.configure { nfaSizeLimit := some (some 10_000) } |>.build p))
      (some "heap usage during NFA compilation exceeded limit of 10000")
  checkEq "syntax error" (msg (NFA.new "(")) (some "error parsing regex")
  checkEq "NFA.new: pattern_len" ((NFA.new "a").toOption.map (·.patternLen)) (some 1)
  checkEq "NFA.newMany: no patterns" ((NFA.newMany #[]).toOption.map (·.toDebug))
    (some "thompson::NFA(\n^000000: FAIL\n\ntransition equivalence classes: ByteClasses(0 => [\\x00-\\xFF], 1 => [EOI])\n)\n")
  let c : Config := { utf8 := some false }
  checkEq "overwrite keeps unset options" ((c.overwrite { unanchoredPrefix := some false }).getUtf8)
    false
  checkEq "overwrite prefers the new options" ((c.overwrite { utf8 := some true }).getUtf8) true
  checkEq "defaults" (Config.new.getUtf8, Config.new.getWhichCaptures, Config.new.getNfaSizeLimit)
    (true, .all, none)

/-- Not from Rust: every NFA of `testdata/golden/nfa.jsonl` (corpus `scripts/nfa-corpus.txt`),
compiled with the default configuration apart from `which_captures`; its `toDebug` must be
Rust's `Debug` form, or the build must fail with the same message. Session 25's cases (literal
tries, alternations, captures, several patterns) and P3.7's repetitions, greedy and lazy, of
every bound. -/
def compileOracle : TestM Unit := do
  let records ← Golden.load "nfa"
  check "oracle records" (records.size ≥ 40) s!"{records.size}"
  for j in records do
    let r : Except String _ := do
      let reverse := (j.getObjValAs? Bool "reverse").toOption.getD false
      let w ← match ← j.getObjValAs? String "which_captures" with
        | "all" => pure WhichCaptures.all
        | "implicit" => pure .implicit
        | "none" => pure .none
        | w => throw s!"bad which_captures {w}"
      let patterns ← j.getObjValAs? (Array String) "patterns"
      let expected := match j.getObjValAs? String "debug" with
        | .ok d => d
        | .error _ => s!"error: {(j.getObjValAs? String "error").toOption.getD ""}"
      pure (w, reverse, patterns, expected)
    match r with
    | .error e => fail "oracle record" s!"{e}: {j.compress}"
    | .ok (w, reverse, patterns, expected) =>
      let config := { whichCaptures := some w, reverse := some reverse }
      let actual := match NFA.compiler.configure config |>.buildMany patterns with
        | .error e => s!"error: {e}"
        | .ok nfa => nfa.toDebug
      let kind := if reverse then "reverse" else j.getObjValD "which_captures" |>.compress
      checkEq s!"oracle {kind} {patterns}" actual expected
  let reverseLines := records.filter fun j => (j.getObjValAs? Bool "reverse").toOption == some true
  check "oracle: at least 30 reverse records" (reverseLines.size ≥ 30) s!"{reverseLines.size}"

/-! ### P3.8: Unicode classes -/

def compileClassUnicode : TestM Unit := do
  let _ ← checkStates "compile_class_unicode: [α-δ]" (buildPattern "[\\u03B1-\\u03B4]")
    #[sRange 0xB1 0xB4 2, sByte 0xCE 0, sMatch 0]
  let _ ← checkStates "compile_class_unicode: [α-δ🤙-🤞]"
    (buildPattern "[\\u03B1-\\u03B4\\u{1F919}-\\u{1F91E}]")
    #[sRange 0xB1 0xB4 5, sRange 0x99 0x9E 5, sByte 0xA4 1, sByte 0x9F 2,
      sSparse [(0xCE, 0xCE, 0), (0xF0, 0xF0, 3)], sMatch 0]
  let _ ← checkStates "compile_class_unicode: [a-z☃]" (buildPattern "[a-z☃]")
    #[sByte 0x83 3, sByte 0x98 0, sSparse [(b 'a', b 'z', 3), (0xE2, 0xE2, 1)], sMatch 0]
  -- The doc example of `nfa_size_limit`.
  let limited (n : Nat) := NFA.compiler.configure { nfaSizeLimit := some (some n) } |>.build "\\w{20}"
  checkEq "nfa_size_limit doc: 300KB fails" (msg (limited 300_000))
    (some "heap usage during NFA compilation exceeded limit of 300000")
  checkEq "nfa_size_limit doc: 500KB builds" ((limited 500_000).toOption.map (·.patternLen)) (some 1)

/-- The states reachable from `ids` through epsilon transitions, `ids` included. Look states
are not followed (a class NFA has none). -/
partial def epsilonClosure (nfa : NFA) (ids : Array StateID) : Array StateID := Id.run do
  let mut out := #[]
  let mut stack := ids
  while let some id := stack.back? do
    stack := stack.pop
    if out.contains id then continue
    out := out.push id
    match nfa.state id with
    | .union alts => stack := stack ++ alts
    | .binaryUnion a1 a2 => stack := stack.push a2 |>.push a1
    | .capture next .. => stack := stack.push next
    | _ => pure ()
  return out

/-- Does the NFA, from its anchored start, match exactly `bytes`? A plain set simulation. A
reverse NFA reads `bytes` back to front. -/
def accepts (nfa : NFA) (bytes : ByteArray) : Bool := Id.run do
  let mut cur := epsilonClosure nfa #[nfa.startAnchored]
  for byte in if nfa.isReverse then bytes.data.reverse else bytes.data do
    cur := epsilonClosure nfa <| cur.filterMap fun id => match nfa.state id with
      | .byteRange t => if t.matchesByte byte then some t.next else none
      | .sparse s => s.matchesByte byte
      | _ => none
  return cur.any fun id => match nfa.state id with | .match _ => true | _ => false

/-- A scalar value, picked from one UTF-8 encoding length (each length equally likely), then
uniformly within it; surrogates move to the next scalar. -/
def sampleScalar (g : Rng) : Nat × Rng :=
  let (len, g) := g.below 4
  let (lo, hi) := [(0, 0x7F), (0x80, 0x7FF), (0x800, 0xFFFF), (0x10000, 0x10FFFF)][len]!
  let (x, g) := g.below (hi - lo + 1)
  let n := lo + x
  (if 0xD800 ≤ n && n ≤ 0xDFFF then 0xE000 else n, g)

def isScalar (n : Nat) : Bool := n ≤ 0x10FFFF && !(0xD800 ≤ n && n ≤ 0xDFFF)

/-- The classes of `utf8Automata` given as patterns (each must translate to a class). -/
def classPatterns : Array String := #[
  "\\p{Greek}", "[α-ω]", "\\w", "[^a]", ".", "\\p{Any}", "(?s).", "\\W", "\\d", "\\D", "\\s",
  "\\S", "\\pL", "\\pN", "\\p{Lu}", "\\p{Ll}", "\\p{Mn}", "\\p{Cn}", "\\p{Co}", "\\p{Sc}",
  "\\p{Zs}", "\\p{Han}", "\\p{Cyrillic}", "\\p{Arabic}", "\\p{Hiragana}", "\\p{Thai}",
  "\\p{Emoji}", "(?i)k", "(?i)σ", "[☃-⛄]", "[\\x{80}-\\x{10FFFF}]",
  "[\\x{7FF}-\\x{800}\\x{FFFF}-\\x{10000}]", "[\\p{Greek}--[α-ω]]", "[^\\pL\\pN]", "[a-zé]"]

/-- Not from Rust (P3.8's "done when" line): for each class, the compiled NFA, run by
`accepts`, matches a scalar's UTF-8 encoding exactly when the class contains the scalar. Each
class is checked at every scalar next to a range boundary and at 2,000 sampled scalars. The
classes are `classPatterns` and 30 random ones (1 to 8 random ranges, fixed seed). P14.1:
each class also through its reverse NFA (`reverse` true), on the same scalars. -/
def utf8Automata (reverse : Bool) : TestM Unit := do
  let c := NFA.compiler.configure { noCaptures with unanchoredPrefix := some false,
                                                    reverse := some reverse }
  let tag := if reverse then "reverse utf8" else "utf8"
  let fail name msg := fail (name.replace "utf8" tag) msg
  let check name ok msg := check (name.replace "utf8" tag) ok msg
  let mut classes : Array (String × Hir.ClassUnicode) := #[]
  for p in classPatterns do
    match Leangrep.RegexSyntax.parse p with
    | .ok h => match h.kind with
      | .class (.unicode cls) => classes := classes.push (p, cls)
      | _ => fail s!"utf8 automaton {p}" "not a Unicode class"
    | .error e => fail s!"utf8 automaton {p}" s!"{repr e}"
  let mut g : Rng := {}
  for i in [0:30] do
    let (n, g1) := g.below 8
    g := g1
    let mut ranges := #[]
    for _ in [0:n + 1] do
      let (x, g1) := sampleScalar g
      let (y, g2) := sampleScalar g1
      g := g2
      ranges := ranges.push (Hir.ClassUnicodeRange.new (Char.ofNat x) (Char.ofNat y))
    classes := classes.push (s!"random {i}", Hir.ClassUnicode.new ranges)
  check "utf8 automata: at least 50 classes" (classes.size ≥ 50) s!"{classes.size}"
  let mut total := 0
  for (name, cls) in classes do
    let nfa ← match c.buildFromHir (Hir.class (.unicode cls)) with
      | .ok nfa => pure nfa
      | .error e => fail s!"utf8 automaton {name}" s!"build failed: {e}"; continue
    let mut scalars := #[]
    for r in cls.ranges do
      let (s, e) := (r.start.toNat, r.end.toNat)
      scalars := scalars ++ (#[s - 1, s, e, e + 1].filter fun n => isScalar n && (n != s - 1 || s > 0))
    for _ in [0:2000] do
      let (x, g1) := sampleScalar g
      g := g1
      scalars := scalars.push x
    let mut wrong := #[]
    for n in scalars do
      let inClass := cls.ranges.any fun r => r.start.toNat ≤ n && n ≤ r.end.toNat
      if accepts nfa (Char.ofNat n).toString.toUTF8 != inClass then wrong := wrong.push n
    total := total + scalars.size
    check s!"utf8 automaton {name}" wrong.isEmpty
      s!"{wrong.size} of {scalars.size} scalars wrong, first {wrong[0]?.map (Nat.toDigits 16)}"
  check "utf8 automata: scalars checked" (total ≥ 100_000) s!"{total}"

/-! ### P14.1: the reverse compiler -/

def sUnion (alts : List Nat) : State := .union (alts.toArray.map sid)

/-- The reverse-NFA tests of `compiler.rs`, and `UnsupportedCaptures`. -/
def compileReverse : TestM Unit := do
  let rev := NFA.compiler.configure { noCaptures with reverse := some true }
  let _ ← checkStates "compile_yes_reverse_unanchored_prefix_with_start_anchor" (rev.build "^a")
    #[sBinUnion 2 1, sRange 0 255 0, sByte (b 'a') 3, sLook .end 4, sMatch 0]
  let _ ← checkStates "compile_no_reverse_unanchored_prefix_with_end_anchor" (rev.build "a$")
    #[sLook .start 1, sByte (b 'a') 2, sMatch 0]
  if let some nfa ← checkStates "compile_non_binary_union"
      (rev.configure { unanchoredPrefix := some false } |>.build "[\u1000\u2000\u3000]")
      #[sUnion [3, 6, 9], sByte 0xE1 10, sByte 0x80 1, sByte 0x80 2, sByte 0xE2 10,
        sByte 0x80 4, sByte 0x80 5, sByte 0xE3 10, sByte 0x80 7, sByte 0x80 8, sMatch 0] then
    checkEq "compile_non_binary_union: is_reverse" nfa.isReverse true
  for w in [WhichCaptures.all, .implicit] do
    checkEq s!"reverse with captures {repr w}"
      (msg (NFA.compiler.configure { whichCaptures := some w, reverse := some true } |>.build "a"))
      (some "currently captures must be disabled when compiling a reverse NFA")
  -- Captures are on by default, so `reverse` alone fails too, as in Rust.
  checkEq "reverse with default captures"
    (msg (NFA.compiler.configure { reverse := some true } |>.build "a"))
    (some "currently captures must be disabled when compiling a reverse NFA")

/-- The heap objects Lean allocates while `f` runs on `a` (the runtime counts each allocation
as a heartbeat), and what `f` gave. `a` goes through a reference, taken out after the first
reading, and the result is stored before the second, so the work cannot move out of the
window; and `f` owns `a` (a value still held by the reference would be shared, and copied by
its first update). -/
def allocsOf [Inhabited α] (a : α) (f : α → β) : IO (Nat × β) := do
  let ref ← IO.mkRef a
  let h0 ← IO.getNumHeartbeats
  let a ← ref.swap default
  let out ← IO.mkRef (f a)
  let h1 ← IO.getNumHeartbeats
  return (h1 - h0, ← out.get)

unsafe def cacheArraysImpl (c : PikeVM.Cache) : Array USize :=
  #[ptrAddrUnsafe c.stack, ptrAddrUnsafe c.curr.set.dense, ptrAddrUnsafe c.curr.set.sparse,
    ptrAddrUnsafe c.curr.slotTable.table, ptrAddrUnsafe c.next.set.dense,
    ptrAddrUnsafe c.next.set.sparse, ptrAddrUnsafe c.next.slotTable.table].qsort (· < ·)

/-- The addresses of the arrays a PikeVM cache owns, sorted (a search may leave `curr` and
`next` swapped). -/
@[implemented_by cacheArraysImpl] def cacheArrays (_ : PikeVM.Cache) : Array USize := #[]

open Leangrep.RegexAutomata (Input Match) in
/-- Not a Rust test (P12.3): on a reused cache, the objects a search allocates do not grow with
the haystack, and the cache's arrays are updated where they stand. The first five patterns
keep threads alive at every position of a haystack they never match, through capture,
byte-range and sparse transitions; the last two match, and see a match at every position.
Each search runs on a cache that already ran it once, then on a haystack 16 times as long. The counter sees constructor cells (checked first: a list) but no array, so the
arrays are checked by address: a copy of one, once or at every byte, would change it. -/
def pikevmAllocs : TestM Unit := do
  let name := "automata-nfa/pikevm/allocs"
  let (d, _) ← allocsOf 100000 fun n => (List.replicate n ()).length
  check s!"{name}/counter" (d ≥ 100000) s!"{d} for 100000 list cells"
  let cases : List (String × String × String × Bool) := [
    ("find", "[a-z]+[0-9]", "abcdefghij", false),
    ("find", "(?:ab|cd|ef)+z", "abcdef", false),
    ("captures", "(a+)(b+)z", "aabbab", false),
    ("captures", "([a-c]+)([d-f]+)([0-9])", "abcdef", false),
    ("is_match", "(?:ab|cd|ef)+z", "abcdef", false),
    -- A match at every position, which `nexts` records each time.
    ("find", "[a-z]+", "abcdefghij", true),
    ("captures", "([a-z]+)([a-z])", "abcdefghij", true)]
  for (kind, pat, unit, wantMatch) in cases do
    match PikeVM.new pat with
    | .error e => fail s!"{name}/{pat}" (toString e)
    | .ok re =>
      if pat == "(?:ab|cd|ef)+z" then
        check s!"{name}/{pat}/has-sparse" (re.nfa.states.any (· matches .sparse _))
      let hay (n : Nat) := ByteArray.mk ((List.replicate n unit.toUTF8.toList).flatten.toArray)
      let search (cache : PikeVM.Cache) (hay : ByteArray) : Bool × PikeVM.Cache :=
        let input := Input.new hay
        match kind with
        | "find" => let (m, c) := (re.find input).run cache; (m.isSome, c)
        | "captures" => let (caps, c) := (re.captures input re.createCaptures).run cache; (caps.isMatch, c)
        | _ => (re.isMatch input).run cache
      let mut cache := re.createCache
      let mut counts := #[]
      for n in [100, 1600] do
        (_, cache) := search cache (hay n)
        let before ← IO.mkRef (cacheArrays cache)
        let (d, (found, c)) ← allocsOf (cache, hay n) fun (c, h) => search c h
        cache := c
        check s!"{name}/{kind}/{pat}/match" (found == wantMatch)
        checkEq s!"{name}/{kind}/{pat}/in-place/{n}" (cacheArrays cache) (← before.get)
        counts := counts.push d
      check s!"{name}/{kind}/{pat}" (counts[0]! == counts[1]!)
        s!"{counts[0]!} objects for {100 * unit.length} bytes, {counts[1]!} for {1600 * unit.length}"

def run : TestM Unit := do
  alwaysNever
  pikevmDocs
  pikevmAllocs
  docPlus
  docDuplicate
  docTwoPatterns
  extra
  gap
  errors
  compileUnanchoredPrefix
  compileBasics
  compileManyStartPattern
  emptyClasses
  compileCaptures
  literalTrie
  compilerDocs
  compileOracle
  compileClassUnicode
  utf8Automata false
  compileReverse
  utf8Automata true

end Tests.AutomataNfa
