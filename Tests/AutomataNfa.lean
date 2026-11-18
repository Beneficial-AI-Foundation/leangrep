import Leangrep.RegexAutomata.Nfa.Thompson.Compiler
import Tests.Harness

/-!
Suite `automata-nfa` (PLAN.md P3.5 to P3.8): Thompson NFAs and their builder.

P3.5 (`nfa.rs`, `builder.rs`, `error.rs`). There is no PikeVM yet (P3.9), so the doc examples
of `builder.rs` and the `always_match` and `never_match` tests of `nfa.rs`, which search with
one, are checked through the NFA they build instead: its states as Rust's `Debug` prints them
(without the byte classes line, `Nfa.lean` header) and the facts the builder computes. The
searches themselves are ported with the PikeVM.

Every expected dump, byte count and error message below was printed by a throwaway Rust
program linking `reference/regex-automata-0.4.15` (features `std, syntax, nfa-thompson,
nfa-pikevm`) that ran the same builder calls (PROGRESS.md, session 24). Cases not from Rust's
examples: `extra` (sparse states of 0, 1 and 3 transitions, unions of 0, 1, 2 and 3
alternates both ways, chains of empty states, look states, escaped bytes), `gap` (a skipped
capture group, two patterns, a look state as a pattern's start), the error cases and the
size limit.

P3.6a (`compiler.rs`, `literal_trie.rs`): the Rust tests with their exact state lists, the
literal trie's `zap` and `maker`, the doc examples that need no search, and `compileOracle`,
whose dumps were printed by a second throwaway Rust program (PROGRESS.md, session 25). Not
here: `compile_non_binary_union` and the two reverse prefix tests (reverse NFAs, D-006, PR-1),
`compile_class_unicode` (P3.8).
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

)
"#

def dump1 : String := r#"thompson::NFA(
^000000: FAIL

)
"#

def dump2 : String := r#"thompson::NFA(
^000000: capture(pid=0, group=0, slot=0) => 1
 000001: a-z => 2
 000002: binary-union(1, 3)
 000003: capture(pid=0, group=0, slot=1) => 4
 000004: MATCH(0)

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
  checkEq "syntax error" (msg (NFA.new "(")) (some "error parsing regex")
  checkEq "NFA.new: pattern_len" ((NFA.new "a").toOption.map (·.patternLen)) (some 1)
  checkEq "NFA.newMany: no patterns" ((NFA.newMany #[]).toOption.map (·.toDebug))
    (some "thompson::NFA(\n^000000: FAIL\n\n)\n")
  let c : Config := { utf8 := some false }
  checkEq "overwrite keeps unset options" ((c.overwrite { unanchoredPrefix := some false }).getUtf8)
    false
  checkEq "overwrite prefers the new options" ((c.overwrite { utf8 := some true }).getUtf8) true
  checkEq "defaults" (Config.new.getUtf8, Config.new.getWhichCaptures, Config.new.getNfaSizeLimit)
    (true, .all, none)

/-- Not from Rust: NFAs compiled with the default unanchored prefix, as Rust's `Debug` prints
them (oracle, module header): literal tries with matches inside (chunks), shared prefixes,
duplicates and multi-byte literals; an alternation with an empty branch (no trie); every
`WhichCaptures`; several patterns; lazy and bounded repetition. -/
def oracleCases : List (WhichCaptures × Array String × String) := [
  (.all, #["sam|samwise"], r#"thompson::NFA(
>000000: binary-union(2, 1)
 000001: \x00-\xFF => 0
^000002: capture(pid=0, group=0, slot=0) => 10
 000003: e => 11
 000004: s => 3
 000005: i => 4
 000006: w => 5
 000007: binary-union(11, 6)
 000008: m => 7
 000009: a => 8
 000010: s => 9
 000011: capture(pid=0, group=0, slot=1) => 12
 000012: MATCH(0)

)
"#),
  (.none, #["zapper|z|zap"], r#"thompson::NFA(
>000000: binary-union(10, 1)
 000001: \x00-\xFF => 0
 000002: r => 11
 000003: e => 2
 000004: p => 3
 000005: p => 4
 000006: a => 5
 000007: p => 11
 000008: a => 7
 000009: union(6, 11, 8)
^000010: z => 9
 000011: MATCH(0)

)
"#),
  (.none, #["bar|baz|foo"], r#"thompson::NFA(
>000000: binary-union(6, 1)
 000001: \x00-\xFF => 0
 000002: sparse(r => 7, z => 7)
 000003: a => 2
 000004: o => 7
 000005: o => 4
^000006: sparse(b => 3, f => 5)
 000007: MATCH(0)

)
"#),
  (.none, #["make|maple|maker"], r#"thompson::NFA(
>000000: binary-union(9, 1)
 000001: \x00-\xFF => 0
 000002: r => 10
 000003: binary-union(10, 2)
 000004: e => 3
 000005: e => 10
 000006: l => 5
 000007: sparse(k => 4, p => 6)
 000008: a => 7
^000009: m => 8
 000010: MATCH(0)

)
"#),
  (.all, #["\\b(sam|samwise)\\b"], r#"thompson::NFA(
>000000: binary-union(2, 1)
 000001: \x00-\xFF => 0
^000002: capture(pid=0, group=0, slot=0) => 3
 000003: WordUnicode => 4
 000004: capture(pid=0, group=1, slot=2) => 12
 000005: e => 13
 000006: s => 5
 000007: i => 6
 000008: w => 7
 000009: binary-union(13, 8)
 000010: m => 9
 000011: a => 10
 000012: s => 11
 000013: capture(pid=0, group=1, slot=3) => 14
 000014: WordUnicode => 15
 000015: capture(pid=0, group=0, slot=1) => 16
 000016: MATCH(0)

)
"#),
  (.implicit, #["abc|ab|a", "a|ab|abc"], r#"thompson::NFA(
>000000: binary-union(18, 1)
 000001: \x00-\xFF => 0
 000002: capture(pid=0, group=0, slot=0) => 7
 000003: c => 8
 000004: binary-union(3, 8)
 000005: b => 4
 000006: binary-union(5, 8)
 000007: a => 6
 000008: capture(pid=0, group=0, slot=1) => 9
 000009: MATCH(0)
 000010: capture(pid=1, group=0, slot=2) => 15
 000011: c => 16
 000012: binary-union(16, 11)
 000013: b => 12
 000014: binary-union(16, 13)
 000015: a => 14
 000016: capture(pid=1, group=0, slot=3) => 17
 000017: MATCH(1)
^000018: binary-union(2, 10)

START(000000): 2
START(000001): 10

)
"#),
  (.all, #["foo|foo|☃x|éy"], r#"thompson::NFA(
>000000: binary-union(2, 1)
 000001: \x00-\xFF => 0
^000002: capture(pid=0, group=0, slot=0) => 10
 000003: o => 11
 000004: o => 3
 000005: y => 11
 000006: \xA9 => 5
 000007: x => 11
 000008: \x83 => 7
 000009: \x98 => 8
 000010: sparse(f => 4, \xC3 => 6, \xE2 => 9)
 000011: capture(pid=0, group=0, slot=1) => 12
 000012: MATCH(0)

)
"#),
  (.none, #["ab|cd|"], r#"thompson::NFA(
>000000: binary-union(6, 1)
 000001: \x00-\xFF => 0
 000002: a => 3
 000003: b => 7
 000004: c => 5
 000005: d => 7
^000006: union(2, 4, 7)
 000007: MATCH(0)

)
"#),
  (.all, #["(?P<x>a)|b(c)", "(?i)b+", "^c$", "[a-c]x"], r#"thompson::NFA(
>000000: binary-union(18, 1)
 000001: \x00-\xFF => 0
 000002: capture(pid=0, group=0, slot=0) => 10
 000003: capture(pid=0, group=1, slot=8) => 4
 000004: a => 5
 000005: capture(pid=0, group=1, slot=9) => 11
 000006: b => 7
 000007: capture(pid=0, group=2, slot=10) => 8
 000008: c => 9
 000009: capture(pid=0, group=2, slot=11) => 11
 000010: binary-union(3, 6)
 000011: capture(pid=0, group=0, slot=1) => 12
 000012: MATCH(0)
 000013: capture(pid=1, group=0, slot=2) => 14
 000014: sparse(B => 15, b => 15)
 000015: binary-union(14, 16)
 000016: capture(pid=1, group=0, slot=3) => 17
 000017: MATCH(1)
^000018: union(2, 13, 19, 25)
 000019: capture(pid=2, group=0, slot=4) => 20
 000020: Start => 21
 000021: c => 22
 000022: End => 23
 000023: capture(pid=2, group=0, slot=5) => 24
 000024: MATCH(2)
 000025: capture(pid=3, group=0, slot=6) => 26
 000026: a-c => 27
 000027: x => 28
 000028: capture(pid=3, group=0, slot=7) => 29
 000029: MATCH(3)

START(000000): 2
START(000001): 13
START(000002): 19
START(000003): 25

)
"#),
  (.all, #["(a*)*?b"], r#"thompson::NFA(
>000000: binary-union(2, 1)
 000001: \x00-\xFF => 0
^000002: capture(pid=0, group=0, slot=0) => 8
 000003: capture(pid=0, group=1, slot=2) => 4
 000004: binary-union(5, 6)
 000005: a => 4
 000006: capture(pid=0, group=1, slot=3) => 7
 000007: binary-union(9, 3)
 000008: binary-union(9, 3)
 000009: b => 10
 000010: capture(pid=0, group=0, slot=1) => 11
 000011: MATCH(0)

)
"#),
  (.none, #["(?m)^a*?$|x{2,3}"], r#"thompson::NFA(
>000000: binary-union(10, 1)
 000001: \x00-\xFF => 0
 000002: StartLF => 3
 000003: binary-union(5, 4)
 000004: a => 3
 000005: EndLF => 11
 000006: x => 7
 000007: x => 8
 000008: binary-union(9, 11)
 000009: x => 11
^000010: binary-union(2, 6)
 000011: MATCH(0)

)
"#)
]

def compileOracle : TestM Unit := do
  for (w, patterns, dump) in oracleCases do
    let name := s!"oracle {w.isAny} {patterns}"
    match NFA.compiler.configure { whichCaptures := some w } |>.buildMany patterns with
    | .error e => fail name s!"{e}"
    | .ok nfa => checkEq name nfa.toDebug dump

def run : TestM Unit := do
  alwaysNever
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

end Tests.AutomataNfa
