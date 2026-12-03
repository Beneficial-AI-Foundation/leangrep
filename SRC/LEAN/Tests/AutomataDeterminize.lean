import CODE.Leangrep.RegexAutomata.Util.Determinize.State
import Tests.Harness
import Tests.Golden
import Tests.RegexSuite
import CODE.Leangrep.RegexAutomata.Util.Determinize
import CODE.Leangrep.RegexAutomata.Util.Empty
import CODE.Leangrep.RegexAutomata.Nfa.Thompson.Compiler

/-!
Suite `automata-determinize` (PLAN.md P15.7, P15.8; the walks are below): the five property tests of
`regex-automata-0.4.15/src/util/determinize/state.rs` over `Rng` (500 inputs each; IDs drawn
as Rust's `SmallIndex::arbitrary` does, half of them small so lists repeat IDs and the
dedup matters), and exact bytes of the state format, worked out by hand from
`state.rs:333-385`.

P17.3b: `Stack`, the determinizer's scratch stack with the capacity Rust's `Vec<StateID>` would
have (the lazy DFA adds it to its memory count, PR-13). `stackGolden` replays 430 sequences of
`push`, `extend` and `pop` against the capacities of a real `Vec` after each operation
(`testdata/golden/stack.jsonl`, the oracle's `stack` subcommand): from empty a push gives 4, an
extend gives exactly its length when that is more than the doubling, and a pop never shrinks.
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

/-! ## Walking DFA states over the regex suite (P15.8)

Rust tests `util/determinize/mod.rs` only through its DFAs. Until the dense DFA exists, the
walk below does what a lazy DFA does: the start state as `add_one_start` builds it
(`dfa/determinize.rs:462-492`), then one `next` per haystack byte and one for the end, read
as `find_fwd` and `find_rev` read a DFA (`dfa/search.rs`; `Dfa/Search.lean`): a match state
after the byte at `at` is a match ending at `at` (forward) or starting at `at + 1` (reverse);
the dead state stops the walk; `earliest` stops at the first match. The forward walk is
wrapped in `skip_splits_fwd` as `try_search_fwd` does, the reverse walk in `skip_splits_rev`.
The NFAs and the start configuration are built as `tests/dfa/suite.rs` builds its regexes
(`configure_regex_builder`, `dense::Builder::build_many`, `regex::Builder::build_many`). -/

section Walk
open Leangrep.RegexAutomata (Input HalfMatch MatchKind MatchError SyntaxConfig)
open Leangrep.RegexAutomata.Nfa.Thompson (NFA Compiler)
open Leangrep.RegexAutomata.Util (SparseSet SparseSets)
open Leangrep.RegexAutomata.Util.Start (Start StartByteMap)
open Tests.RegexSuite (RegexTest)

/-- One search's walk over DFA states. -/
def walk (nfa : NFA) (matchKind : MatchKind) (reverse : Bool) (input : Input) :
    Option HalfMatch := Id.run do
  if input.isDone then return none
  let hay := input.haystack
  let lookBehind := if reverse then hay[input.end]?
    else if input.start == 0 then none else hay[input.start - 1]?
  let start := match lookBehind with
    | none => Start.text
    | some b => (StartByteMap.new nfa.lookMatcher).get b
  let nfaStart := if input.getAnchored.isAnchored then nfa.startAnchored else nfa.startUnanchored
  let b := setLookbehindFromStart nfa start StateBuilderEmpty.new.intoMatches
  let (stack, set1) := epsilonClosure nfa nfaStart b.lookHave {} (SparseSet.new nfa.states.size)
  let mut sid := (addNfaStates nfa set1 b.intoNfa).toState
  let mut sparses := SparseSets.new nfa.states.size
  let mut stack := stack
  let mut mat : Option HalfMatch := none
  let step (sparses : SparseSets) (stack : Leangrep.RegexAutomata.Util.Determinize.Stack) (s : State) (u : Leangrep.RegexAutomata.Util.Alphabet.Unit) :=
    let (bn, sparses, stack) := Leangrep.RegexAutomata.Util.Determinize.next nfa matchKind sparses stack s u .new
    (bn.toState, sparses, stack)
  let n := input.end - input.start
  for k in [0:n] do
    let pos := if reverse then input.end - 1 - k else input.start + k
    (sid, sparses, stack) := step sparses stack sid (.u8 hay[pos]!)
    if sid.isMatch then
      mat := some (HalfMatch.new (sid.matchPattern 0) (if reverse then pos + 1 else pos))
      if input.getEarliest then return mat
    else if sid == State.dead then return mat
  -- `eoi_fwd` and `eoi_rev`: the byte just outside the span, or the end of input.
  let outside := if reverse then (if input.start == 0 then none else hay[input.start - 1]?)
    else hay[input.end]?
  let u : Leangrep.RegexAutomata.Util.Alphabet.Unit := match outside with | some byte => .u8 byte | none => .eoi 256
  (sid, sparses, stack) := step sparses stack sid u
  if sid.isMatch then
    mat := some (HalfMatch.new (sid.matchPattern 0) (if reverse then input.start else input.end))
  return mat

/-- `try_search_fwd` or `try_search_rev` over `walk`. -/
def search (nfa : NFA) (matchKind : MatchKind) (reverse : Bool) (input : Input) :
    Option HalfMatch :=
  let find (i : Input) : ExceptT MatchError Id (Option (HalfMatch × Nat)) :=
    pure ((walk nfa matchKind reverse i).map fun hm => (hm, hm.offset))
  match walk nfa matchKind reverse input with
  | none => none
  | some hm =>
    if !(nfa.hasEmpty && nfa.isUtf8) then some hm
    else
      match (Leangrep.RegexAutomata.Util.Empty.skipSplits (!reverse) input hm hm.offset find).run with
      | .ok r => r
      | .error _ => none

def syntaxOf (t : RegexTest) : SyntaxConfig :=
  { caseInsensitive := t.caseInsensitive, unicode := t.unicode, utf8 := t.utf8,
    lineTerminator := t.lineTerminator }

/-- The NFA `dense::Builder::build_many` compiles for the test: no captures. -/
def nfaFor (t : RegexTest) (reverse : Bool) : Except String NFA :=
  let lookm := ({} : Leangrep.RegexAutomata.Util.Look.LookMatcher).setLineTerminator t.lineTerminator
  (Compiler.new.syntax (syntaxOf t) |>.configure
    { utf8 := some t.utf8, lookMatcher := some lookm, whichCaptures := some .none,
      reverse := some reverse }
    |>.buildMany t.regexes).mapError toString

/-- Walks the regex suite does not pin: the order of a union's alternates (three, so the
stack's order matters), and the case of Rust's comment in `add_nfa_states` (`mod.rs:511-540`,
first match `0..0`, not `1..2`). Expected ends worked out by hand under leftmost-first. -/
def handWalks : TestM Unit := do
  for (pat, hay, want) in [("(?:x|[a-c]|ab)", "ab", some 1), ("(?:x|ab|[a-c])", "ab", some 2),
      ("(?:\\b|%)+", "z%", some 0), ("(?:\\b|%)+", "%", some 1), ("x(?:y|z)", "ab", none)] do
    match Compiler.new.configure { whichCaptures := some .none } |>.build pat with
    | .error e => fail s!"walk/hand/{pat}" (toString e)
    | .ok nfa =>
      checkEq s!"walk/hand/{pat} on {hay}"
        ((search nfa .leftmostFirst false (Input.new hay.toUTF8)).map (·.offset)) want

def walks : TestM Unit := do
  handWalks
  let tests ← match ← (Tests.RegexSuite.suite.toBaseIO : BaseIO _) with
    | .ok ts => pure ts
    | .error e => throw e
  let mut ran := 0
  let mut revRan := 0
  let mut skipped := 0
  for t in tests do
    if t.searchKind == .overlapping || t.fullName.startsWith "expensive/" then continue
    let some matchKind := Tests.RegexSuite.untestifyKind t.matchKind | continue
    let .ok fwd := nfaFor t false | continue
    -- `tests/dfa/suite.rs:285-291`: DFAs give up on a Unicode word boundary in non-ASCII text.
    let hirs := t.regexes.filterMap fun p => (Leangrep.RegexAutomata.Util.Syntax.parseWith p (syntaxOf t)).toOption
    if !t.haystack.data.all (· < 0x80)
        && hirs.any (·.properties.lookSet.containsWordUnicode) then
      skip
      skipped := skipped + 1
      continue
    ran := ran + 1
    let input := Tests.RegexSuite.createInput t |>.setEarliest (t.searchKind == .earliest)
    let expected := if t.matchLimit == some 0 then none else t.matches[0]?.map (·.toMatch)
    let got := search fwd matchKind false input
    checkEq s!"walk/fwd/{t.fullName}" (got.map fun hm => (hm.pattern.asUsize, hm.offset))
      (expected.map fun m => (m.id, m.span.end))
    let some m := expected | continue
    if m.span.start == m.span.end then continue
    -- `dfa/regex.rs:474-530`: anchored at the match's end, all matches, not earliest.
    let .ok rev := nfaFor t true
      | fail s!"walk/rev/{t.fullName}" "the reverse NFA does not compile"
    revRan := revRan + 1
    let revInput := input.setRange t.bounds.start m.span.end |>.setAnchored .yes |>.setEarliest false
    checkEq s!"walk/rev/{t.fullName}"
      ((search rev .all true revInput).map fun hm => (hm.pattern.asUsize, hm.offset))
      (some (m.id, m.span.start))
  IO.println s!"automata-determinize: forward walks {ran}, reverse walks {revRan}, skipped {skipped} (Unicode word boundary, non-ASCII haystack)"
  check "walk/forward count" (ran ≥ 1000) s!"only {ran} tests ran"

end Walk

/-! ### `Stack`: the capacity of Rust's `Vec` (P17.3b) -/

def stackGolden : TestM Unit := do
  let records ← Tests.Golden.load "stack"
  check s!"stack records ({records.size})" (records.size ≥ 400)
  let mut bad : Array String := #[]
  let mut longest := 0
  let mut max : Nat := 0
  let mut growths : Nat := 0
  for j in records do
    let .ok ops := j.getObjValAs? String "ops" | fail "stack record" j.compress; continue
    let .ok caps := j.getObjValAs? (Array Nat) "caps" | fail "stack record" j.compress; continue
    let mut st : Stack := {}
    let mut got : Array Nat := #[]
    for op in ops.splitOn "," do
      if op == "p" then st := st.push (StateID.newUnchecked 0)
      else if op == "x" then st := st.pop
      else
        -- `alternates[1..].iter().rev()` of `n` elements
        st := st.extend (Array.replicate (op.drop 1).toNat! (StateID.newUnchecked 0))
      got := got.push st.cap
    if got != caps then bad := bad.push s!"{ops}: got {got}, expected {caps}"
    longest := Nat.max longest got.size
    max := Nat.max max (got.foldl Nat.max 0)
    growths := growths + (got.zip (#[0] ++ got)).foldl (fun n (a, b) => if a != b then n + 1 else n) 0
  checkEq "Stack: the capacity of a Vec after every operation" bad.size 0
  for b in bad.toList.take 3 do fail "Stack" b
  check s!"Stack: the sequences are long and grow ({longest} operations, capacity up to {max}, {growths} growths)"
    (longest ≥ 40 && max ≥ 64 && growths ≥ 1500)
  -- The std rule on its own values: where a power of two is wrong.
  let ext (n : Nat) := ({} : Stack).extend (Array.replicate n (StateID.newUnchecked 0))
  checkEq "Stack: extend from empty reserves exactly its length" ((ext 5).cap, (ext 10).cap, (ext 3).cap, (ext 0).cap) (5, 10, 4, 0)
  checkEq "Stack: a push after that doubles" (((ext 10).push (StateID.newUnchecked 0)).cap) 20
  checkEq "Stack: a pop keeps the capacity" (((ext 10).pop.pop).cap, ((ext 10).pop.pop).items.size) (10, 8)

def run : TestM Unit := do
  properties
  varints
  exactBytes
  walks
  stackGolden

end Tests.AutomataDeterminize
