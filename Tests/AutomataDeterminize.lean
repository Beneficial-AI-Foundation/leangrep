import Leangrep.RegexAutomata.Util.Determinize.State
import Tests.Harness

/-!
Suite `automata-determinize` (PLAN.md P15.7): the five property tests of
`regex-automata-0.4.15/src/util/determinize/state.rs` over `Rng` (500 inputs each; IDs drawn
as Rust's `SmallIndex::arbitrary` does, half of them small so lists repeat IDs and the
dedup matters), and exact bytes of the state format, worked out by hand from
`state.rs:333-385`.
-/
namespace Tests.AutomataDeterminize
open Leangrep.RegexAutomata (PatternID StateID)
open Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexSyntax.Hir (LookSet)

def bytes (l : List Nat) : ByteArray := ⟨l.toArray.map (·.toUInt8)⟩
instance : Repr ByteArray := ⟨fun b _ => repr b.toList⟩

def zeros (n : Nat) : List Nat := List.replicate n 0

/-- An ID as Rust's `SmallIndex::arbitrary`: an `i32`'s absolute value, capped at `MAX`. Half
the draws are below 64. -/
def drawId (g : Rng) : Nat × Rng :=
  let (small, g) := g.below 2
  if small == 0 then g.below 64
  else
    let (n, g) := g.below (2 ^ 31)
    (min n 0x7FFF_FFFE, g)

def drawIds (g : Rng) : Array Nat × Rng := Id.run do
  let (len, g) := g.below 20
  let mut g := g
  let mut out := #[]
  for _ in [0:len] do
    let (n, g') := drawId g
    g := g'
    out := out.push n
  return (out, g)

/-- `dedup_state_ids` and `dedup_pattern_ids`: first occurrences, in order. -/
def dedup (ns : Array Nat) : Array Nat :=
  ns.foldl (fun acc n => if acc.contains n then acc else acc.push n) #[]

def sids (ns : Array Nat) : Array StateID := ns.map StateID.newUnchecked
def pids (ns : Array Nat) : Array PatternID := ns.map PatternID.newUnchecked

def withPatterns (ps : Array Nat) : StateBuilderMatches :=
  ps.foldl (fun b p => b.addMatchPatternId (PatternID.newUnchecked p))
    StateBuilderEmpty.new.intoMatches

def withStates (b : StateBuilderNFA) (ss : Array Nat) : StateBuilderNFA :=
  ss.foldl (fun b s => b.addNfaStateId (StateID.newUnchecked s)) b

def properties : TestM Unit := do
  let mut g : Rng := ⟨1507⟩
  for i in [0:500] do
    let (ss, g1) := drawIds g
    let (ps, g2) := drawIds g1
    g := g2
    let ss := dedup ss
    let ps := dedup ps
    let s := (withStates StateBuilderEmpty.new.intoMatches.intoNfa ss).toState
    checkEq s!"prop_state_read_write_nfa_state_ids {i}" s.iterNfaStateIds (sids ss)
    let s := (withPatterns ps).intoNfa.toState
    checkEq s!"prop_state_read_write_pattern_ids {i}" s.iterMatchPatternIds (pids ps)
    let s := (withStates (withPatterns ps).intoNfa ss).toState
    checkEq s!"prop_state_read_write_nfa_state_and_pattern_ids {i}"
      (s.iterMatchPatternIds, s.iterNfaStateIds) (pids ps, sids ss)

def roundU (n : UInt32) : Bool :=
  let buf := writeVaru32 .empty n
  readVaru32 buf 0 == (n, buf.size)

def roundI (n : Int32) : Bool :=
  let buf := writeVari32 .empty n
  readVari32 buf 0 == (n, buf.size)

def varints : TestM Unit := do
  let mut g : Rng := ⟨2903⟩
  for i in [0:500] do
    let (x, g') := g.next
    g := g'
    let u := x.toUInt32
    check s!"prop_read_write_varu32 {i} ({u})" (roundU u)
    check s!"prop_read_write_vari32 {i} ({u.toInt32})" (roundI u.toInt32)
  for u in [0, 1, 127, 128, 0xFFFF_FFFF] do
    check s!"prop_read_write_varu32 {u}" (roundU u)
  for n in [(0 : Int32), 1, 127, 128, -1, -128, Int32.maxValue, Int32.minValue] do
    check s!"prop_read_write_vari32 {n}" (roundI n)
  -- Exact encodings.
  checkEq "varu32 0" (writeVaru32 .empty 0) (bytes [0])
  checkEq "varu32 127" (writeVaru32 .empty 127) (bytes [0x7F])
  checkEq "varu32 128" (writeVaru32 .empty 128) (bytes [0x80, 0x01])
  checkEq "varu32 max" (writeVaru32 .empty 0xFFFF_FFFF) (bytes [0xFF, 0xFF, 0xFF, 0xFF, 0x0F])
  checkEq "vari32 -1" (writeVari32 .empty (-1)) (bytes [0x01])
  checkEq "vari32 1" (writeVari32 .empty 1) (bytes [0x02])
  checkEq "vari32 max" (writeVari32 .empty Int32.maxValue) (bytes [0xFE, 0xFF, 0xFF, 0xFF, 0x0F])
  checkEq "vari32 min" (writeVari32 .empty Int32.minValue) (bytes [0xFF, 0xFF, 0xFF, 0xFF, 0x0F])
  checkEq "varu32 truncated" (readVaru32 (bytes [0x80]) 0) (0, 0)
  checkEq "varu32 at offset" (readVaru32 (bytes [9, 0x80, 0x01]) 1) (128, 2)

def exactBytes : TestM Unit := do
  -- The dead state.
  checkEq "dead bytes" State.dead.bytes (bytes (zeros 9))
  checkEq "dead memory_usage" State.dead.memoryUsage 9
  check "dead not match" (!State.dead.isMatch)
  checkEq "dead match_pattern_ids" State.dead.matchPatternIds none
  checkEq "dead nfa ids" State.dead.iterNfaStateIds #[]
  -- Pattern 0 alone: only the match bit.
  let s := (withPatterns #[0]).intoNfa.toState
  checkEq "pattern 0 bytes" s.bytes (bytes (1 :: zeros 8))
  checkEq "pattern 0 match_len" s.matchLen 1
  checkEq "pattern 0 match_pattern_ids" s.matchPatternIds (some (pids #[0]))
  -- Patterns 0 then 1: a count and both IDs.
  let s := (withPatterns #[0, 1]).intoNfa.toState
  checkEq "patterns 0,1 bytes" s.bytes (bytes (3 :: zeros 8 ++ [2, 0, 0, 0] ++ zeros 4 ++ [1, 0, 0, 0]))
  checkEq "patterns 0,1 match_len" s.matchLen 2
  checkEq "patterns 0,1 match_pattern 1" (s.matchPattern 1) (PatternID.newUnchecked 1)
  -- Pattern 1 then 0: 0 is written after 1.
  let s := (withPatterns #[1, 0]).intoNfa.toState
  checkEq "patterns 1,0 bytes" s.bytes (bytes (3 :: zeros 8 ++ [2, 0, 0, 0, 1, 0, 0, 0] ++ zeros 4))
  -- Before `into_nfa` the count slot is still zero.
  checkEq "patterns 1 open" (withPatterns #[1]).bytes (bytes (3 :: zeros 12 ++ [1, 0, 0, 0]))
  -- Flag setters.
  let b := StateBuilderEmpty.new.intoMatches
  checkEq "set_is_from_word" b.setIsFromWord.bytes (bytes (4 :: zeros 8))
  checkEq "set_is_half_crlf" b.setIsHalfCrlf.bytes (bytes (8 :: zeros 8))
  check "is_from_word" b.setIsFromWord.intoNfa.toState.isFromWord
  check "is_half_crlf" b.setIsHalfCrlf.intoNfa.toState.isHalfCrlf
  check "is_from_word alone" (!b.setIsHalfCrlf.intoNfa.toState.isFromWord)
  -- look_have and look_need.
  let lhave : LookSet := ⟨0x12345678⟩
  let need : LookSet := ⟨0x0003_8001⟩
  let m := b.setLookHave (fun _ => lhave)
  checkEq "set_look_have bytes" m.bytes (bytes ([0, 0x78, 0x56, 0x34, 0x12] ++ zeros 4))
  checkEq "look_have (matches)" m.lookHave lhave
  let n := m.intoNfa.setLookNeed (fun _ => need)
  checkEq "set_look_need bytes" n.asBytes (bytes [0, 0x78, 0x56, 0x34, 0x12, 1, 0x80, 3, 0])
  checkEq "look_need (nfa)" n.lookNeed need
  let s := (n.setLookHave (·.union ⟨0x8000_0000⟩)).toState
  checkEq "look_have round trip" s.lookHave ⟨0x9234_5678⟩
  checkEq "look_need round trip" s.lookNeed need
  -- NFA state IDs as zig-zag deltas: 5 (+5), 3 (-2), 300 (+297).
  let s := (withStates b.intoNfa #[5, 3, 300]).toState
  checkEq "nfa ids bytes" s.bytes (bytes (zeros 9 ++ [0x0A, 0x03, 0xD2, 0x04]))
  checkEq "nfa ids" s.iterNfaStateIds (sids #[5, 3, 300])
  -- After pattern IDs, the deltas start at the end of the list.
  let s := (withStates (withPatterns #[2]).intoNfa #[1]).toState
  checkEq "pattern and nfa id bytes" s.bytes (bytes (3 :: zeros 8 ++ [1, 0, 0, 0, 2, 0, 0, 0, 2]))
  -- Equal bytes are equal states with equal hashes; `clear` empties the builder.
  let a := (withStates b.intoNfa #[7]).toState
  let c := (withStates b.intoNfa #[7]).toState
  check "BEq of equal bytes" (a == c)
  check "hash of equal bytes" (hash a == hash c)
  check "BEq of other bytes" (!(a == State.dead))
  checkEq "clear" (withStates b.intoNfa #[7]).clear.bytes .empty

def run : TestM Unit := do
  properties
  varints
  exactBytes

end Tests.AutomataDeterminize
