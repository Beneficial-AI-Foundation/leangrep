import Leangrep.RegexAutomata.Nfa.Thompson.Builder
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
-/
namespace Tests.AutomataNfa
open Leangrep.RegexAutomata (PatternID StateID SmallIndex)
open Leangrep.RegexAutomata.Nfa.Thompson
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

def run : TestM Unit := do
  alwaysNever
  docPlus
  docDuplicate
  docTwoPatterns
  extra
  gap
  errors

end Tests.AutomataNfa
