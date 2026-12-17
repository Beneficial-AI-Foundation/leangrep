import Std.Data.HashSet
import Tests.Harness
import Tests.RegexSuite
import CODE.Leangrep.GrepRegex.Strip
import CODE.Leangrep.GrepRegex.NonMatching
import CODE.Leangrep.GrepRegex.Literal
import CODE.Leangrep.GrepRegex.Matcher

/-!
Suite `regex-spec` (PLAN.md Phase 20): the runnable form of the HIR semantics the proof library
states (`matchEndsB`, the block below; `scripts/lint.sh` checks it is the same text as in
`LeangrepProofs/RegexSyntax/Hir.lean`), run against the engine and against each fixed statement of
Phase 20 in decidable form, on the regex suite's leftmost-first tests and on fixed-seed random
patterns and haystacks. Each check names the theorem it runs (`primary-spec` in the proof library).
Nothing here is a Rust test: a mismatch is a false statement or a bug, as Phase 13 rule 2 says.
-/

namespace Leangrep.RegexSyntax.Hir
open Leangrep.RegexAutomata.Util.Look (LookMatcher)

-- BEGIN matchEndsB
/-- The bytes `w` stand in `hay` from offset `s` on (all of them: a short haystack fails). -/
def BytesAt (hay : ByteArray) (s : Nat) (w : List UInt8) : Prop :=
  (hay.data.toList.drop s).take w.length = w

/-- `b` is in one of the class's ranges. -/
def ClassBytes.Has (cls : ClassBytes) (b : UInt8) : Prop :=
  ∃ r ∈ cls.ranges.toList, r.start ≤ b ∧ b ≤ r.end

/-- `c` is in one of the class's ranges. -/
def ClassUnicode.Has (cls : ClassUnicode) (c : Char) : Prop :=
  ∃ r ∈ cls.ranges.toList, r.start ≤ c ∧ c ≤ r.end

/-- The scalar value whose UTF-8 encoding is exactly `w` (one to four bytes), if there is one. The
value is computed from the bytes' payload bits and kept only if it encodes back to `w`. -/
def decodeOne (w : List UInt8) : Option Char :=
  let v : Nat := match w with
    | [b0] => b0.toNat
    | [b0, b1] => b0.toNat % 32 * 64 + b1.toNat % 64
    | [b0, b1, b2] => b0.toNat % 16 * 4096 + b1.toNat % 64 * 64 + b2.toNat % 64
    | [b0, b1, b2, b3] =>
      b0.toNat % 8 * 262144 + b1.toNat % 64 * 4096 + b2.toNat % 64 * 64 + b3.toNat % 64
    | _ => 0
  let c := Char.ofNat v
  if String.utf8EncodeChar c == w then some c else none

/-- The positions after exactly `n` more copies, from the positions `cur` (`f` gives the ends of
one copy from a start). -/
def iterEnds (f : Nat → List Nat) : Nat → List Nat → List Nat
  | 0, cur => cur
  | n + 1, cur => iterEnds f n (cur.flatMap f).eraseDups

/-- `acc` and the positions after one to `j` more copies from `cur`. -/
def moreEnds (f : Nat → List Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc
  | j + 1, cur, acc =>
    let nxt := (cur.flatMap f).eraseDups
    moreEnds f j nxt (acc ++ nxt).eraseDups

/-- The ends of `min` to `max` copies from `s` (none if `max < min`); with no `max`, `min + bound`
copies at most, which is enough when `bound` is at least the bytes left (a copy that matches the
empty string can be dropped above `min`). -/
def repEnds (f : Nat → List Nat) (min : Nat) (max : Option Nat) (bound s : Nat) : List Nat :=
  if max.any (· < min) then [] else
  let base := iterEnds f min [s]
  let extra := match max with
    | some m => Nat.min (m - min) bound
    | none => bound
  moreEnds f extra base base

/-- The runnable form of `Matches`: every `e` with `Matches lm hay hs h s e` (`matchEndsB_iff`),
possibly with repeats. -/
def matchEndsB (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (h : Hir) (s : Nat) : List Nat :=
  match h with
  | ⟨.empty, _⟩ => [s]
  | ⟨.literal lit, _⟩ =>
    if (hay.data.toList.drop s).take lit.bytes.size == lit.bytes.data.toList then [s + lit.bytes.size]
    else []
  | ⟨.class (.bytes cls), _⟩ =>
    match hay.data.toList.drop s with
    | b :: _ => if cls.ranges.toList.any (fun r => r.start ≤ b && b ≤ r.end) then [s + 1] else []
    | [] => []
  | ⟨.class (.unicode cls), _⟩ =>
    (List.range 4).filterMap fun k =>
      let w := (hay.data.toList.drop s).take (k + 1)
      match decodeOne w with
      | some c =>
        if w.length == k + 1 && cls.ranges.toList.any (fun r => r.start ≤ c && c ≤ r.end) then
          some (s + k + 1)
        else none
      | none => none
  | ⟨.look look, _⟩ => if lm.matches look hay s hs then [s] else []
  | ⟨.capture ⟨_, _, sub⟩, _⟩ => matchEndsB lm hay hs sub s
  | ⟨.repetition ⟨min, max, _, sub⟩, _⟩ =>
    repEnds (fun m => matchEndsB lm hay hs sub m) min.toNat (max.map UInt32.toNat)
      (hay.size - s + 1) s
  | ⟨.concat subs, _⟩ =>
    subs.foldl (fun acc x => (acc.flatMap fun m => matchEndsB lm hay hs x m).eraseDups) [s]
  | ⟨.alternation subs, _⟩ => subs.foldl (fun acc x => acc ++ matchEndsB lm hay hs x s) []
-- END matchEndsB

/-- `Hir.WF` as a program: properties as the constructors compute them, canonical classes, `min ≤ max`. -/
def wfB : Hir → Bool
  | ⟨.empty, p⟩ => p == Properties.empty
  | ⟨.literal lit, p⟩ => p == Properties.ofLiteral lit
  | ⟨.class (.bytes cls), p⟩ => p == Properties.class (.bytes cls) &&
      (cls.ranges.toList.all fun r => r.start ≤ r.end) &&
      (List.range cls.ranges.size).all fun k => k + 1 ≥ cls.ranges.size || cls.ranges[k]!.end.toNat + 1 < cls.ranges[k+1]!.start.toNat
  | ⟨.class (.unicode cls), p⟩ => p == Properties.class (.unicode cls) &&
      (cls.ranges.toList.all fun r => r.start ≤ r.end) &&
      (List.range cls.ranges.size).all fun k => k + 1 ≥ cls.ranges.size || cls.ranges[k]!.end.toNat + 1 < cls.ranges[k+1]!.start.toNat
  | ⟨.look l, p⟩ => p == Properties.look l
  | ⟨.repetition rep@⟨mn, mx, _, sub⟩, p⟩ => p == Properties.repetition rep && mx.all (mn ≤ ·) && wfB sub
  | ⟨.capture cap@⟨_, _, sub⟩, p⟩ => p == Properties.capture cap && wfB sub
  | ⟨.concat subs, p⟩ => p == Properties.concat subs && subs.attach.all fun ⟨x, _⟩ => wfB x
  | ⟨.alternation subs, p⟩ => p == Properties.alternation subs && subs.attach.all fun ⟨x, _⟩ => wfB x

/-- Every sub-expression, the expression first. -/
def subsAll : Hir → List Hir
  | h@⟨.repetition ⟨_, _, _, sub⟩, _⟩ => h :: subsAll sub
  | h@⟨.capture ⟨_, _, sub⟩, _⟩ => h :: subsAll sub
  | h@⟨.concat subs, _⟩ => h :: subs.attach.toList.flatMap fun ⟨x, _⟩ => subsAll x
  | h@⟨.alternation subs, _⟩ => h :: subs.attach.toList.flatMap fun ⟨x, _⟩ => subsAll x
  | h => [h]

/-- The UTF-8 bytes of the scalar values `lo` to `hi` (`lo ≤ hi`; the range may span the surrogates) all satisfy `p`,
for `hirBytesB`. One UTF-8 length at a time (`segOk`, for `k` bytes and scalar values `a` to `b` of that length, none a
surrogate): the lead byte, and each continuation byte, take the values `q`, `q` from `a >>> s` to `b >>> s`, as `a` to `b`
run, the lead `0xC0`, `0xE0` or `0xF0` plus `q`, a continuation `0x80` plus `q % 64`, and all 64 of them once there are 64
values of `q`; `low` is `p` on all of `0x80` to `0xBF`. -/
def scalarsOkB (p : UInt8 → Bool) (low : Bool) (lo hi : Nat) : Bool :=
  let segOk := fun (k a b : Nat) => a > b || (List.range k).all fun i =>
    let s := 6 * (k - 1 - i)
    let qlo := a >>> s
    let qhi := b >>> s
    if i == 0 then
      let base := if k == 1 then 0 else if k == 2 then 0xC0 else if k == 3 then 0xE0 else 0xF0
      (List.range (qhi + 1 - qlo)).all fun j => p (base + qlo + j).toUInt8
    else if qhi + 1 - qlo ≥ 64 then low
    else (List.range (qhi + 1 - qlo)).all fun j => p (0x80 + (qlo + j) % 64).toUInt8
  segOk 1 lo (Nat.min hi 0x7F) && segOk 2 (Nat.max lo 0x80) (Nat.min hi 0x7FF) &&
  segOk 3 (Nat.max lo 0x800) (Nat.min hi 0xD7FF) && segOk 3 (Nat.max lo 0xE000) (Nat.min hi 0xFFFF) &&
  segOk 4 (Nat.max lo 0x10000) (Nat.min hi 0x10FFFF)

/-- `scalarsOkB`, one scalar value at a time (for the check that the two agree). -/
def scalarsOkBrute (p : UInt8 → Bool) (lo hi : Nat) : Bool :=
  (List.range (hi + 1 - lo)).all fun k =>
    let c := lo + k
    (0xD800 ≤ c && c < 0xE000) || (String.utf8EncodeChar (Char.ofNat c)).all p

/-- `HirBytes p` as a program (PLAN.md P20.20d1): every byte a leaf can consume satisfies `p` (a literal's bytes, a byte
class's members, the UTF-8 bytes of the scalar values of a Unicode class's ranges; looks and `empty` consume none). -/
def hirBytesB (p : UInt8 → Bool) : Hir → Bool
  | ⟨.empty, _⟩ => true
  | ⟨.look _, _⟩ => true
  | ⟨.literal lit, _⟩ => lit.bytes.data.all p
  | ⟨.class (.bytes cls), _⟩ => cls.ranges.all fun r =>
      (List.range (r.end.toNat + 1 - r.start.toNat)).all fun k => p (r.start.toNat + k).toUInt8
  | ⟨.class (.unicode cls), _⟩ =>
      let low := (List.range 64).all fun d => p (0x80 + d).toUInt8
      cls.ranges.all fun r => scalarsOkB p low r.start.toNat r.end.toNat
  | ⟨.repetition ⟨_, _, _, sub⟩, _⟩ => hirBytesB p sub
  | ⟨.capture ⟨_, _, sub⟩, _⟩ => hirBytesB p sub
  | ⟨.concat subs, _⟩ => subs.attach.all fun ⟨x, _⟩ => hirBytesB p x
  | ⟨.alternation subs, _⟩ => subs.attach.all fun ⟨x, _⟩ => hirBytesB p x

/-- The ASCII bytes some leaf can consume (for the predicate "the bytes of the leaves themselves"). -/
def asciiLeaf : Hir → List Nat
  | ⟨.literal lit, _⟩ => lit.bytes.data.toList.filterMap fun b => if b.toNat < 128 then some b.toNat else none
  | ⟨.class (.bytes cls), _⟩ => cls.ranges.toList.flatMap fun r =>
      (List.range (Nat.min r.end.toNat 127 + 1 - r.start.toNat)).map (r.start.toNat + ·)
  | ⟨.class (.unicode cls), _⟩ => cls.ranges.toList.flatMap fun r =>
      (List.range (Nat.min r.end.toNat 127 + 1 - r.start.toNat)).map (r.start.toNat + ·)
  | ⟨.repetition ⟨_, _, _, sub⟩, _⟩ => asciiLeaf sub
  | ⟨.capture ⟨_, _, sub⟩, _⟩ => asciiLeaf sub
  | ⟨.concat subs, _⟩ => subs.attach.toList.flatMap fun ⟨x, _⟩ => asciiLeaf x
  | ⟨.alternation subs, _⟩ => subs.attach.toList.flatMap fun ⟨x, _⟩ => asciiLeaf x
  | _ => []

end Leangrep.RegexSyntax.Hir

namespace Tests.RegexSpec
open Leangrep Leangrep.RegexAutomata Leangrep.RegexSyntax Tests.RegexSuite
open Leangrep.RegexAutomata.Util.Look (LookMatcher)

/-- Do the bytes `w` stand in `hay` at `k`? -/
def occursAt (hay : ByteArray) (k : Nat) (w : ByteArray) : Bool :=
  (hay.data.toList.drop k).take w.size == w.data.toList

/-- Every match `(pid, s, e)` of the patterns inside the input, as `matchEndsB` says. -/
def specMatches (lm : LookMatcher) (hirs : Array Hir) (input : Input) : Array (Nat × Nat × Nat) := Id.run do
  let mut out := #[]
  if input.start > input.end then return out
  for h : pid in [0:hirs.size] do
    for s in [input.start:input.end + 1] do
      let ok := match input.anchored with
        | .no => true
        | .yes => s == input.start
        | .pattern p => s == input.start && pid == p.asUsize
      if !ok then continue
      for e in (Hir.matchEndsB lm input.haystack input.haystackStart hirs[pid] s).eraseDups do
        if e ≤ input.end then out := out.push (pid, s, e)
  return out

/-- The smallest of the starts, none for no start at all (session 452, the review's finding: the fold of `halfOk` and of the two
folds of `matcherTests` began at the sentinel `1000000000`, so a match that starts above it was refused). -/
def minStart (starts : Array Nat) : Option Nat :=
  starts.foldl (fun m s => some (match m with | none => s | some m => Nat.min m s)) none

/-- `HalfSpec` in decidable form: none when there is no match, else the end of a match that starts
where the leftmost ones start. -/
def halfOk (ms : Array (Nat × Nat × Nat)) (hm : Option HalfMatch) : Bool :=
  let s0 := minStart (ms.map (·.2.1))
  match hm with
  | none => ms.isEmpty
  | some hm => ms.any fun (pid, s, e) => pid == hm.pattern.asUsize && some s == s0 && e == hm.offset

/-- A small LCG: the next state and a value below `n`. -/
def rnd (st : Nat) (n : Nat) : Nat × Nat :=
  let st := (st * 6364136223846793005 + 1442695040888963407) % 18446744073709551616
  (st, (st / 65536) % n)

def atoms : Array String := #["a", "b", "ab", "é", "\\n", ".", "[ab]", "[^a]", "\\w", "\\W", "\\b", "\\B",
  "^", "$", "(?m:^)", "(?m:$)", "\\d", "[a-é]", "(?i:a)", "(?-u:\\xE9)", "\\A", "\\z", "(?s:.)", "_", " ",
  "\\b{start-half}", "\\b{end-half}", "(?R:$)", "(?-u:\\w)", "(?-u:\\b)"]

/-- A random pattern of nesting depth at most `depth`. -/
def genPat (st : Nat) : Nat → Nat × String
  | 0 => let (st, i) := rnd st atoms.size; (st, atoms[i]!)
  | d + 1 => Id.run do
    let (st, k) := rnd st 6
    match k with
    | 0 => let (st, i) := rnd st atoms.size; return (st, atoms[i]!)
    | 1 => let (st, a) := genPat st d; let (st, b) := genPat st d; return (st, a ++ b)
    | 2 => let (st, a) := genPat st d; let (st, b) := genPat st d; return (st, s!"(?:{a}|{b})")
    | 3 =>
      let (st, a) := genPat st d
      let (st, q) := rnd st 7
      let op := #["*", "+", "?", "*?", "{2}", "{0,2}", "{1,}?"][q]!
      return (st, s!"(?:{a}){op}")
    | 4 => let (st, a) := genPat st d; return (st, s!"({a})")
    | _ => let (st, a) := genPat st d; let (st, b) := genPat st d; return (st, a ++ "|" ++ b)

def hayBytes : Array (List UInt8) := #[[97], [98], [10], [13], [32], [95], [0xC3, 0xA9], [0xE9], [0xC3], [48]]

/-- A random haystack of up to 11 pieces. -/
def genHay (st : Nat) : Nat × ByteArray := Id.run do
  let (st0, n) := rnd st 12
  let mut st := st0
  let mut out : List UInt8 := []
  for _ in [0:n] do
    let (st', i) := rnd st hayBytes.size
    st := st'
    out := out ++ hayBytes[i]!
  return (st, ⟨out.toArray⟩)

/-- The regex suite's tests and 4,000 random ones (fixed seed). -/
def corpus : IO (Array RegexTest) := do
  let tests ← suite
  let some base := tests[0]? | return tests
  let mut extra : Array RegexTest := #[]
  let mut st := 20261127
  for i in [0:4000] do
    let (st1, pat) := genPat st 3
    let (st2, pat2) := genPat st1 2
    let (st3, hay) := genHay st2
    let (st4, two) := rnd st3 4
    let (st5, ci) := rnd st4 4
    let (st6, lo) := rnd st5 (hay.size + 1)
    st := st6
    let regexes : Array String := if two == 0 then #[pat, pat2] else #[pat]
    let bounds : Tests.RegexSuite.Span := ⟨if two == 1 then lo else 0, hay.size⟩
    let t : RegexTest := { base with fullName := s!"random/{i}", regexes := regexes, haystack := hay, bounds := bounds }
    let t : RegexTest := { t with anchored := (two == 2 && ci == 0), caseInsensitive := (ci == 1) }
    let t : RegexTest := { t with unicode := (ci != 2), utf8 := false, lineTerminator := 10 }
    let t : RegexTest := { t with matchKind := MatchKind.leftmostFirst, searchKind := SearchKind.leftmost }
    extra := extra.push t
  return tests ++ extra

open Nfa.Thompson in
/-- Every `(state, position)` a path reaches from `(sid, s)` (NFA.Step, breadth first). -/
def reach (nfa : NFA) (hay : ByteArray) (hs : Nat) (sid : StateID) (s : Nat) : Array (StateID × Nat) := Id.run do
  let mut seen : Std.HashSet (Nat × Nat) := {}
  let mut out : Array (StateID × Nat) := #[]
  let mut work : Array (StateID × Nat) := #[(sid, s)]
  let mut fuel := (nfa.states.size + 1) * (hay.size + 2) + 10
  while h : work.size > 0 do
    let (q, i) := work[work.size - 1]
    work := work.pop
    if seen.contains (q.asUsize, i) then continue
    if fuel == 0 then break
    fuel := fuel - 1
    seen := seen.insert (q.asUsize, i)
    out := out.push (q, i)
    let byteNext : List StateID := match hay.data.toList.drop i with
      | b :: _ => match nfa.state q with
        | .byteRange t => if t.start ≤ b && b ≤ t.end then [t.next] else []
        | .sparse st => (st.transitions.toList.filter fun t => t.start ≤ b && b ≤ t.end).map (·.next)
        | _ => []
      | [] => []
    for n in byteNext do work := work.push (n, i + 1)
    match nfa.state q with
    | .look l n => if nfa.lookMatcher.matches l hay i hs then work := work.push (n, i)
    | .union alts => for a in alts do work := work.push (a, i)
    | .binaryUnion a b => work := work.push (a, i); work := work.push (b, i)
    | .capture n .. => work := work.push (n, i)
    | _ => pure ()
  return out

open Nfa.Thompson in
/-- `NFA.WF` in decidable form. -/
def nfaWfB (nfa : NFA) : Bool :=
  let n := nfa.states.size
  let succs : State → List StateID := fun st => match st with
    | .byteRange t => [t.next] | .sparse s => s.transitions.toList.map (·.next) | .look _ x => [x]
    | .union a => a.toList | .binaryUnion a b => [a, b] | .capture x .. => [x] | .fail | .match _ => []
  nfa.states.all (fun st => (succs st).all (·.asUsize < n)) && nfa.startAnchored.asUsize < n &&
    nfa.startUnanchored.asUsize < n && nfa.startPatterns.all (·.asUsize < n) &&
    nfa.states.all fun st => match st with
      | .sparse s => (s.transitions.toList.all fun t => t.start ≤ t.end) &&
          (List.range (s.transitions.size)).all fun i => (List.range s.transitions.size).all fun j =>
            !(i < j) || s.transitions[i]!.end < s.transitions[j]!.start
      | _ => true


/-- The counts of one kind of check: run, and wrong. -/
structure Tally where
  n : Nat := 0
  bad : Nat := 0
  first : String := ""

def Tally.add (t : Tally) (ok : Bool) (what : String) : Tally :=
  { n := t.n + 1, bad := if ok then t.bad else t.bad + 1, first := if ok || t.first != "" then t.first else what }

/-- The tally passes: it ran at least `floor` checks, none wrong. A floor of 0 never passes (session 452, the review's finding:
a check with no floor, or an empty tally, used to be accepted). -/
def Tally.passes (t : Tally) (floor : Nat) : Bool := decide (0 < floor) && t.n ≥ floor && t.bad == 0

def report (name : String) (t : Tally) (floor : Nat) : TestM Unit :=
  check s!"regex-spec/{name}" (t.passes floor) s!"{t.n} checks (floor {floor}), {t.bad} wrong; first: {t.first}"

/-- The outcome of every check of a group, each name with its floor (`reportAll`); a check with no tally fails by name. -/
def reportOutcomes (checks : Array (String × Nat)) (ts : Array Tally) : Array (String × Bool × String) :=
  checks.zipIdx.map fun ((name, floor), i) =>
    match ts[i]? with
    | some t => (name, t.passes floor, s!"{t.n} checks (floor {floor}), {t.bad} wrong; first: {t.first}")
    | none => (name, false, "no tally for this check")

/-- Report a group of checks: each name is reported with its own floor, and a name with no tally fails (it was never exercised). -/
def reportAll (checks : Array (String × Nat)) (ts : Array Tally) : TestM Unit := do
  for (name, ok, msg) in reportOutcomes checks ts do
    check s!"regex-spec/{name}" ok msg

/-- P20.15: `searchHalfNofail`, now the PikeVM's half search, gives what it gave as the whole search's
end and pattern, on every leftmost-first test, with and without `earliest`. -/
def halfNofailTests (tests : Array RegexTest) : TestM Unit := do
  let mut eq : Tally := {}
  for t in tests do
    if t.matchKind != .leftmostFirst || t.searchKind == .overlapping then continue
    let .ok re := (Meta.Regex.builder.configure { utf8Empty := t.utf8, lineTerminator := t.lineTerminator }
      |>.syntax { caseInsensitive := t.caseInsensitive, unicode := t.unicode, utf8 := t.utf8,
                  lineTerminator := t.lineTerminator }
      |>.buildMany t.regexes) | continue
    let .core core := re.strat | continue
    for inp in [createInput t, (createInput t).setEarliest true] do
      let new := (core.searchHalfNofail inp).run' core.createCache
      let old := ((core.searchNofail inp).run' core.createCache).map fun m => HalfMatch.new m.pattern m.end
      eq := eq.add ((new.map fun h => (h.pattern.asUsize, h.offset)) == (old.map fun h => (h.pattern.asUsize, h.offset)))
        s!"{t.fullName} earliest={inp.earliest}"
  report "searchHalfNofail" eq 8900

/-- The engine's half search and `isMatch` against `matchEndsB` (`Regex.searchHalfWith_spec`,
`Regex.isMatchWith_spec`), with and without the lazy DFA, on a fresh cache and on one other searches
used (`Regex.CacheOf`), from the haystack's start and from the window's; `isImpossible`
(`RegexInfo.isImpossible_spec`); the properties (`props_sound`), `nonMatchingBytes`, the strip and the
literal extractors on every match of the whole haystack; the NFA (`compile_spec`); the PikeVM's half
search (`searchSlotsImp` with no slots, P20.15's `searchHalf`) and `isMatch` (`PikeVM.search_spec`);
the prefilter's skip (`PrefilterSkips`); the forward lazy DFA (`DFA.trySearchFwd_spec`). -/
def engineTests (tests : Array RegexTest) : TestM Unit := do
  let mut half : Tally := {}
  let mut isMatch : Tally := {}
  let mut reuse : Tally := {}
  let mut impossible : Tally := {}
  let mut props : Tally := {}
  let mut nonMatching : Tally := {}
  let mut strip : Tally := {}
  let mut prefixes : Tally := {}
  let mut exact : Tally := {}
  let mut inner : Tally := {}
  let mut wf : Tally := {}
  let mut cPattern : Tally := {}
  let mut cAnchored : Tally := {}
  let mut cUnanchored : Tally := {}
  let mut cStarts : Tally := {}
  let mut pikeHalf : Tally := {}
  let mut pikeIsMatch : Tally := {}
  let mut skips : Tally := {}
  let mut findMono : Tally := {}
  let mut dfaHalf : Tally := {}
  let mut dfaExists : Tally := {}
  for t in tests do
    if t.matchKind != .leftmostFirst || t.searchKind == .overlapping then continue
    if t.haystack.size > 300 then continue
    let lm := ({} : LookMatcher).setLineTerminator t.lineTerminator
    let hay := t.haystack
    for hybrid in [true, false] do
      let b := Meta.Regex.builder
        |>.configure { matchKind := .leftmostFirst, utf8Empty := false, lineTerminator := t.lineTerminator, hybrid }
        |>.syntax { caseInsensitive := t.caseInsensitive, unicode := t.unicode, utf8 := t.utf8,
                    lineTerminator := t.lineTerminator }
      let hirsE : Except String (Array Hir) := t.regexes.mapM fun p => do
        let ast ← (RegexSyntax.Ast.parse b.ast p).mapError (fun _ => "parse")
        (b.hir.build.translate p ast).mapError (fun _ => "translate")
      let .ok hirs := hirsE | continue
      let .ok re := b.buildManyFromHir hirs | continue
      let input0 := createInput t
      let inputs := if input0.start ≤ input0.end then #[input0, { input0 with haystackStart := input0.start }] else #[input0]
      for input in inputs do
        let ms := specMatches lm hirs input
        let what := s!"{t.fullName} {repr t.regexes} hybrid={hybrid} hs={input.haystackStart}"
        if input.anchored == .no then
          let hm := re.searchHalf input
          half := half.add (halfOk ms hm) what
          let used : StateM Meta.Cache (Option HalfMatch) := do
            discard <| re.searchWith input
            discard <| re.searchCapturesWith input re.createCaptures
            discard <| re.isMatchWith (Input.new "zz ☃ ab\n12".toUTF8)
            re.searchHalfWith input
          let hm2 := used.run' re.createCache
          reuse := reuse.add ((hm2.map fun h => (h.pattern.asUsize, h.offset)) == (hm.map fun h => (h.pattern.asUsize, h.offset))) what
          isMatch := isMatch.add (re.isMatch input == !ms.isEmpty) what
        impossible := impossible.add (!(re.info.isImpossible input && !ms.isEmpty)) what
        -- the PikeVM, the prefilter and the forward lazy DFA of the `Core` strategy
        if hybrid && input.anchored == .no then
          if let .core core := re.strat then
            let hm := ((core.pikevm.searchSlotsImp input #[]).run' core.pikevm.createCache).1
            pikeHalf := pikeHalf.add (halfOk ms hm) what
            let im : Bool := Id.run ((core.pikevm.isMatch input).run' core.pikevm.createCache)
            pikeIsMatch := pikeIsMatch.add (im == !ms.isEmpty) what
            if let some pre := core.pre then
              for pos in [input.start:input.end + 1] do
                let ok := match pre.find input.haystack ⟨pos, input.end⟩ with
                  | none => ms.all fun (_, s, _) => s < pos
                  | some sp => pos ≤ sp.start && ms.all fun (_, s, _) => s < pos || sp.start ≤ s
                skips := skips.add ok s!"{what} pos={pos}"
            if let some h := core.hybrid then
              for early in [false, true] do
                let input := input.setEarliest early
                match (h.forward.trySearchFwd input).run' (Hybrid.Cache.new h.forward) with
                | .ok m =>
                  if !early then dfaHalf := dfaHalf.add (halfOk ms m) what
                  dfaExists := dfaExists.add (m.isSome == !ms.isEmpty) what
                | .error _ => pure ()
      if hybrid then
        -- the NFA as `Core.new` compiles it
        let tc : Nfa.Thompson.Config := { utf8 := some false, whichCaptures := some .all, lookMatcher := some lm }
        if let .ok nfa := (Nfa.Thompson.Compiler.new.configure tc |>.buildManyFromHir hirs) then
          wf := wf.add (nfaWfB nfa) t.fullName
          for hs in [0, hay.size / 2] do
            for s in [hs:hay.size + 1] do
              let what := s!"{t.fullName} {repr t.regexes} hs={hs} s={s}"
              let matchesOf (r : Array (StateID × Nat)) (pid : Nat) : List Nat :=
                (r.filter fun (q, _) => nfa.state q == .match (PatternID.newUnchecked pid)).map (·.2) |>.toList.eraseDups
              let same (a b : List Nat) : Bool := a.all (b.contains ·) && b.all (a.contains ·)
              let rA := reach nfa hay hs nfa.startAnchored s
              let rU := reach nfa hay hs nfa.startUnanchored s
              for pid in [0:hirs.size] do
                let want := (Hir.matchEndsB lm hay hs hirs[pid]! s).eraseDups
                match nfa.startPattern (PatternID.newUnchecked pid) with
                | some sid => cPattern := cPattern.add (same (matchesOf (reach nfa hay hs sid s) pid) want) what
                | none => cPattern := cPattern.add false what
                cAnchored := cAnchored.add (same (matchesOf rA pid) want) what
                let wantU := ((List.range (hay.size + 1 - s)).flatMap fun k => Hir.matchEndsB lm hay hs hirs[pid]! (s + k)).eraseDups
                cUnanchored := cUnanchored.add (same (matchesOf rU pid) wantU) what
                if nfa.startAnchored == nfa.startUnanchored then
                  cStarts := cStarts.add (s == hs || (matchesOf rA pid).isEmpty) what
          -- compile_spec/unanchored, start positions past the end (A-47, PR-32): the corrected conjunct says
          -- `s' = s0 ∨ s' ≤ hay.size`, so from `s0 > hay.size` only `s0` itself is a start. The look-around of the port
          -- reads the byte at the position (a panic past the end), so only HIRs without look-around.
          if hirs.all (·.properties.lookSet.isEmpty) then
            for hs in [0, hay.size / 2] do
              for s in [hay.size + 1:hay.size + 3] do
                let what := s!"{t.fullName} {repr t.regexes} hs={hs} s0={s} (past the end)"
                let rU := reach nfa hay hs nfa.startUnanchored s
                for pid in [0:hirs.size] do
                  let ends := (rU.filter fun (q, _) => nfa.state q == .match (PatternID.newUnchecked pid)).map (·.2) |>.toList.eraseDups
                  let wantU := (Hir.matchEndsB lm hay hs hirs[pid]! s).eraseDups
                  cUnanchored := cUnanchored.add (ends.all (wantU.contains ·) && wantU.all (ends.contains ·)) what
        -- the whole haystack: properties, non-matching bytes, strip, literals
        let all := specMatches lm hirs (Input.new hay)
        for h : pid in [0:hirs.size] do
          let p := hirs[pid].properties
          let set := GrepRegex.nonMatchingBytes hirs[pid]
          for (q, s, e) in all do
            if q != pid then continue
            let what := s!"{t.fullName} {repr t.regexes} s={s} e={e}"
            let okMin := p.minimumLen.all (· ≤ e - s)
            let okMax := p.maximumLen.all (e - s ≤ ·)
            let okPre := Hir.Look.all.all fun l => !p.lookSetPrefix.contains l || lm.matches l hay s 0
            let okSuf := Hir.Look.all.all fun l => !p.lookSetSuffix.contains l || lm.matches l hay e 0
            props := props.add (okMin && okMax && okPre && okSuf) what
            nonMatching := nonMatching.add (!(List.range (e - s)).any fun i => set.contains hay[s + i]!) what
          for lt in [Matcher.LineTerminator.byte 10, Matcher.LineTerminator.crlf] do
            let .ok h' := GrepRegex.stripFromMatch hirs[pid] lt | continue
            for s in [0:hay.size + 1] do
              let banned := fun (b : UInt8) => b == 10 || (lt.isCrlf && b == 13)
              let a := (Hir.matchEndsB lm hay 0 h' s).eraseDups
              let bb := (Hir.matchEndsB lm hay 0 hirs[pid] s).eraseDups.filter fun e =>
                !(List.range (e - s)).any fun i => banned hay[s + i]!
              strip := strip.add (a.all (bb.contains ·) && bb.all (a.contains ·)) s!"{t.fullName} {repr t.regexes} s={s}"
          if let some lits := (GrepRegex.Extractor.new.extractUntagged hirs[pid]).literals then
            for (q, s, e) in all do
              if q != pid then continue
              inner := inner.add (lits.any fun l => (List.range (e + 1 - s)).any fun i =>
                s + i + l.bytes.size ≤ e && occursAt hay (s + i) l.bytes) s!"{t.fullName} {repr t.regexes} s={s} e={e}"
        let seq := Util.Prefilter.prefixes .leftmostFirst hirs
        if let some lits := seq.literals then
          for (_, s, e) in all do
            prefixes := prefixes.add (lits.any fun l => s + l.bytes.size ≤ e && occursAt hay s l.bytes)
              s!"{t.fullName} {repr t.regexes} s={s} e={e}"
          -- Prefilter.find_mono (A-47, PR-36): the prefilter `Core` builds from these literals never returns a start before
          -- the span's, on spans inside and around the haystack: start before, at and after the matches, empty and
          -- inverted spans, spans past the end
          if let some pre := Util.Prefilter.new .leftmostFirst (Util.Prefilter.needles lits) then
            for a in [0:hay.size + 3] do
              for b in [0, a, a + 1, hay.size, hay.size + 2] do
                findMono := findMono.add (match pre.find hay ⟨a, b⟩ with
                  | none => true
                  | some sp => a ≤ sp.start) s!"{t.fullName} {repr t.regexes} span=[{a},{b})"
          if seq.isExact && hirs.size == 1 && hirs[0]!.properties.lookSet.isEmpty then
            for l in lits do
              for k in [0:hay.size + 1] do
                if occursAt hay k l.bytes then
                  exact := exact.add ((Hir.matchEndsB lm hay 0 hirs[0]! k).contains (k + l.bytes.size))
                    s!"{t.fullName} {repr t.regexes} k={k}"
  report "Regex.searchHalfWith_spec" half 16800
  report "Regex.isMatchWith_spec" isMatch 16800
  report "Regex.CacheOf" reuse 16800
  report "RegexInfo.isImpossible_spec" impossible 18900
  report "props_sound" props 26400
  report "nonMatchingBytes_spec" nonMatching 26400
  report "stripFromMatchAscii_spec" strip 72500
  report "prefixes_sound" prefixes 840
  report "prefixes_exact" exact 280
  report "extractUntagged_sound" inner 920
  report "NFA.WF" wf 4700
  report "compile_spec/pattern" cPattern 63300
  report "compile_spec/anchored" cAnchored 63300
  report "compile_spec/unanchored" cUnanchored 63300
  report "compile_spec/startsAnchored" cStarts 1300
  report "PikeVM.search_spec/half" pikeHalf 7900
  report "PikeVM.search_spec/isMatch" pikeIsMatch 7900
  report "PrefilterSkips" skips 4600
  report "Prefilter.find_mono" findMono 35240
  report "DFA.trySearchFwd_spec/half" dfaHalf 6900
  report "DFA.trySearchFwd_spec/exists" dfaExists 14100

/-- `TranslatesWFOn` on the suite's patterns and the well-formedness the smart constructors keep: the translator's
output, the strip's, the matcher's HIR with `-w` and `-x`, and the alternation of its inner literals. And the pattern
that refutes the old global hypothesis `TranslatesWF` (A-88): a negated class whose ranges meet at the surrogate gap
translates, as in Rust, to a class that is not canonical, so the specs assume `TranslatesWFOn` of their own patterns. -/
def wfTests (tests : Array RegexTest) : TestM Unit := do
  let mut wf : Tally := {}
  let mut pats : Array (String × Bool × Bool) := #[]
  for t in tests do
    for p in t.regexes do pats := pats.push (p, t.caseInsensitive, t.unicode)
  for (p, ci, u) in pats do
    let b := Meta.Regex.builder.syntax { caseInsensitive := ci, unicode := u, utf8 := false }
    let .ok ast := RegexSyntax.Ast.parse b.ast p | continue
    let .ok h := b.hir.build.translate p ast | continue
    wf := wf.add h.wfB s!"translate {repr p}"
    for lt in [Matcher.LineTerminator.byte 10, Matcher.LineTerminator.crlf] do
      if let .ok h' := GrepRegex.stripFromMatch h lt then wf := wf.add h'.wfB s!"strip {repr p}"
    for k in [0:3] do
      let cfg : GrepRegex.Config := { lineTerminator := some (.byte 10) }
      let cfg : GrepRegex.Config := { cfg with word := (k == 1), wholeLine := (k == 2), caseInsensitive := ci, unicode := u }
      let .ok chir := cfg.buildMany #[p] | continue
      let chir := if chir.config.wholeLine then chir.intoWholeLine else if chir.config.word then chir.intoWord else chir
      wf := wf.add chir.hir.wfB s!"configured {repr p} {k}"
      if let some lits := (GrepRegex.Extractor.new.extractUntagged chir.hir).literals then
        wf := wf.add (Hir.alternation (lits.map (Hir.literal ·.bytes))).wfB s!"inner {repr p}"
  report "TranslatesWFOn" wf 35400
  let gap := "[^\\x{D7FF}\\x{E000}]"
  let notWF := match RegexSyntax.Ast.parse {} gap with
    | .ok ast => match ({} : RegexSyntax.TranslatorConfig).build.translate gap ast with
      | .ok h => !h.wfB
      | .error _ => false
    | .error _ => false
  check "regex-spec/TranslatesWF/counterexample" notWF
    s!"{gap} translates to a well-formed HIR: A-88's counterexample to the global hypothesis no longer holds"

/-- P20.6: `Hir.eqb` is the derived `==` it replaces in `liftCommonPrefixGo`, on every pair of
sub-expressions of a pattern, and of those against the last ones seen. -/
def eqbTests (tests : Array RegexTest) : TestM Unit := do
  let mut eqb : Tally := {}
  let mut pool : Array Hir := #[]
  for t in tests do
    for p in t.regexes do
      let b := Meta.Regex.builder.syntax { caseInsensitive := t.caseInsensitive, unicode := t.unicode, utf8 := false }
      let .ok ast := RegexSyntax.Ast.parse b.ast p | continue
      let .ok h := b.hir.build.translate p ast | continue
      let subs := h.subsAll
      let others := pool.extract (pool.size - Nat.min pool.size 40) pool.size
      for a in subs do
        for c in subs ++ others.toList do
          eqb := eqb.add (Hir.eqb a c == (a == c)) (repr p).pretty
      pool := pool ++ subs.toArray.extract 0 3
  report "Hir.eqb" eqb 1400000

/-- The `.candidate i` branch of `findCandidateLineWindow_spec` (PLAN.md P20.20; PR-61, A-58): the offset is inside the window
(`pos ≤ i ∧ i ≤ hay.size`), and no match that starts before it has the line terminator between its start and `i`. The bound is
outside `ms.all`, so a window with no match is checked too. -/
def candidateOk (hay : ByteArray) (pos i : Nat) (ms : Array (Nat × Nat)) : Bool :=
  pos ≤ i && i ≤ hay.size && ms.all fun (s, _) => !(s < i) || (List.range (i - s)).all fun j => hay[s + j]! != 10

/-- The matcher (`RegexMatcherBuilder.buildMany_built`, `findCandidateLineWindow_spec`,
`shortestMatchAt_spec`) on 3,000 random patterns, haystacks with a line terminator, `-w`, `-x` and
smart case, one cache threaded through every call (`RegexMatcher.CacheOf`). -/
def matcherTests : TestM Unit := do
  let mut lineTerm : Tally := {}
  let mut nonMatching : Tally := {}
  let mut innerBytes : Tally := {}
  let mut candidate : Tally := {}
  let mut candidateControl : Tally := {}
  let mut shortest : Tally := {}
  let mut wrapped : Tally := {}
  let mut wrappedControl : Tally := {}
  let mut st := 777
  for _ in [0:3000] do
    let (st1, pat) := genPat st 3
    let (st2, hay1) := genHay st1
    let (st3, hay2) := genHay st2
    let (st4, k) := rnd st3 12
    st := st4
    let hay := hay1 ++ "\n".toUTF8 ++ hay2
    let lt : Matcher.LineTerminator := if k % 2 == 0 then .byte 10 else .crlf
    let cfg : GrepRegex.Config := { lineTerminator := some lt, crlf := lt.isCrlf }
    let cfg : GrepRegex.Config := { cfg with word := (k / 2 % 3 == 1), wholeLine := (k / 2 % 3 == 2), caseSmart := (k == 5) }
    let bld : GrepRegex.RegexMatcherBuilder := { config := cfg }
    let .ok m := bld.buildMany #[pat] | continue
    let .ok chir := cfg.buildMany #[pat] | continue
    let chirW := if chir.config.wholeLine then chir.intoWholeLine else if chir.config.word then chir.intoWord else chir
    let hir := chirW.hir
    -- P20.20b: the wrapped HIRs (`intoWholeLine`, `intoWord`) are well formed; the negative control is the same wrapper built with
    -- the raw constructor and `Hir.Properties.empty`, which `wfB` must refuse where the properties differ
    for w in [chir.intoWholeLine, chir.intoWord] do
      wrapped := wrapped.add w.hir.wfB (repr pat).pretty
      if w.hir.properties != Hir.Properties.empty then
        wrappedControl := wrappedControl.add (!(Hir.mk w.hir.kind Hir.Properties.empty).wfB) (repr pat).pretty
    let lm : LookMatcher := {}
    let windowMs := fun (pos : Nat) => Id.run do
      let mut out : Array (Nat × Nat) := #[]
      for s in [pos:hay.size + 1] do
        for e in (Hir.matchEndsB lm hay pos hir s).eraseDups do out := out.push (s, e)
      return out
    let all0 := windowMs 0
    if let some lt' := m.config.lineTerminator then
      lineTerm := lineTerm.add (all0.all fun (s, e) => (List.range (e - s)).all fun j => hay[s + j]! != lt'.asByte) (repr pat).pretty
    nonMatching := nonMatching.add (all0.all fun (s, e) => (List.range (e - s)).all fun j => !m.nonMatchingBytes.contains hay[s + j]!) (repr pat).pretty
    if let some lits := (GrepRegex.InnerLiterals.new chirW m.regex).seq.literals then
      innerBytes := innerBytes.add (lits.all fun l => l.bytes.data.all fun x => !m.nonMatchingBytes.contains x &&
        (m.config.lineTerminator.all fun lt' => x != lt'.asByte)) (repr pat).pretty
    let mut cache := Matcher.newCache m
    for pos in [0:hay.size + 1] do
      let ms := windowMs pos
      let s0 := minStart (ms.map (·.1))
      let (cache', r) := Matcher.findCandidateLineWindow m hay pos cache
      cache := cache'
      if m.config.lineTerminator.isSome || m.nonMatchingBytes.contains 10 then
        let ok := match r with
          | .ok none => ms.isEmpty
          | .ok (some (.confirmed i)) => ms.any fun (s, e) => some s == s0 && e == i
          | .ok (some (.candidate i)) => candidateOk hay pos i ms
          | .error _ => false
        candidate := candidate.add ok s!"{repr pat} pos={pos}"
        -- negative control (PR-61): a matcher that always answered `.candidate 0` must not pass the oracle at a window that
        -- starts after the haystack's start (`s < 0` is never true, so only the bound can refuse it)
        if pos > 0 then
          candidateControl := candidateControl.add (!candidateOk hay pos 0 ms) s!"{repr pat} pos={pos}"
      let (cache', r) := Matcher.shortestMatchAt m hay pos cache
      cache := cache'
      let ms0 := all0.filter fun (s, _) => pos ≤ s
      let s00 := minStart (ms0.map (·.1))
      let ok := match r with
        | .ok none => ms0.isEmpty
        | .ok (some i) => i ≤ hay.size && ms0.any fun (s, e) => some s == s00 && e == i
        | .error _ => false
      shortest := shortest.add ok s!"{repr pat} pos={pos}"
      let (cache', _) := Matcher.findAt m hay pos cache
      cache := cache'
  -- `wrapped_wf` (P20.20b): the wrapped HIRs and its negative control, one check
  check "regex-spec/wrapped_wf" (wrapped.n ≥ 5124 && wrappedControl.n ≥ 5124 && wrapped.bad == 0 && wrappedControl.bad == 0)
    s!"{wrapped.n} checks (floor 5124), {wrapped.bad} wrong; control {wrappedControl.n} (floor 5124), {wrappedControl.bad} wrong; first: {wrapped.first} {wrappedControl.first}"
  report "buildMany_built/lineTerm" lineTerm 1550
  report "buildMany_built/nonMatching" nonMatching 2550
  report "buildMany_built/innerBytes" innerBytes 180
  report "findCandidateLineWindow_spec" candidate 22000
  report "findCandidateLineWindow_spec/control" candidateControl 20400
  report "shortestMatchAt_spec" shortest 36100

/-- P20.20d1 (`hirBytes_concat`, `hirBytes_alternation`, `hirBytes_class`, `hirBytes_repetition`): the smart constructors
keep `hirBytesB p` for the predicates "the ASCII bytes of the leaves themselves" (bytes from 0x80 on are free), `≠ 10` and a
random set of 16 excluded bytes, on groups of the sub-terms of the corpus's well formed HIRs (windows, pairs, and
alternations of two concatenations with a common first member), on their classes (as they are, one scalar or one byte, the
first range, empty) and on repetitions of them (with the `{0}`, `{1}`, `{0,1}`, `{2,}` bounds). Only the cases whose members
satisfy the predicate count. The negative control: a predicate a leaf does not satisfy (`≠ x` for an ASCII byte `x` a leaf
can consume) is refused by the constructor's result, which keeps every leaf. The scan of `hirBytesB`'s Unicode classes is
checked against one scalar value at a time. -/
def ctorTests (tests : Array RegexTest) : TestM Unit := do
  let mut concatT : Tally := {}
  let mut altT : Tally := {}
  let mut classT : Tally := {}
  let mut repT : Tally := {}
  let mut ctrl : Tally := {}
  let mut scan : Tally := {}
  let mut scanNeg : Nat := 0
  let mut altKinds : Array Nat := #[0, 0, 0]
  -- `Hir.scalarsOkB` against `Hir.scalarsOkBrute`: ranges around the UTF-8 length and surrogate boundaries, and four large ones
  let mut ranges : Array (Nat × Nat) := #[(0, 0x10FFFF), (0x80, 0x10FFFF), (0x800, 0xFFFF), (0x3000, 0x2FFFF)]
  for bd in [0x7F, 0x80, 0x7FF, 0x800, 0xD7FF, 0xE000, 0xFFFF, 0x10000, 0x10FFFF] do
    for off in [0, 1, 63, 64, 70] do
      for len in [0, 1, 63, 64, 65, 200] do
        let lo := bd - Nat.min bd off
        let hi := Nat.min (lo + len) 0x10FFFF
        if !(0xD800 ≤ lo && lo < 0xE000) && !(0xD800 ≤ hi && hi < 0xE000) then ranges := ranges.push (lo, hi)
  for (lo, hi) in ranges do
    let big := hi - lo > 5000
    for x in [10, 0x41, 0x7F, 0x80, 0x90, 0x9F, 0xA0, 0xA9, 0xBF, 0xC2, 0xC3, 0xDF, 0xE0, 0xED, 0xEE, 0xEF, 0xF0, 0xF3, 0xF4, 0xFF] do
      if big && x != 0xBF && x != 0xF4 && x != 0xED then continue
      let p : UInt8 → Bool := fun b => b != x.toUInt8
      let low := (List.range 64).all fun d => p (0x80 + d).toUInt8
      let want := Hir.scalarsOkBrute p lo hi
      if !want then scanNeg := scanNeg + 1
      scan := scan.add (Hir.scalarsOkB p low lo hi == want) s!"[{lo}, {hi}] x={x}"
  let mut st := 4242
  let mut idx := 0
  for t in tests do
    for pat in t.regexes do
      idx := idx + 1
      if idx % 2 != 0 then continue  -- every other pattern: all of them take about 30 s
      let b := Meta.Regex.builder.syntax { caseInsensitive := t.caseInsensitive, unicode := t.unicode, utf8 := false }
      let .ok ast := RegexSyntax.Ast.parse b.ast pat | continue
      let .ok h := b.hir.build.translate pat ast | continue
      let ss := (h.subsAll.filter (·.wfB)).toArray
      let predsOf := fun (g : Array Hir) (seed : Nat) => Id.run do
        let own := g.foldl (fun m x => (Hir.asciiLeaf x).foldl (fun m n => m.set! n true) m) (Array.replicate 128 false)
        let mut ex := Array.replicate 256 false
        let mut sd := seed
        for _ in [0:16] do
          let (sd', v) := rnd sd 256
          sd := sd'; ex := ex.set! v true
        let ps : Array (UInt8 → Bool) := #[fun x => x.toNat ≥ 128 || own[x.toNat]!, fun x => x != 10, fun x => !ex[x.toNat]!]
        return (ps, sd)
      -- the groups for `concat` and `alternation`
      let mut groups : Array (Array Hir) := #[]
      for i in [0:ss.size] do
        if i + 1 < ss.size then groups := groups.push #[ss[i]!, ss[i+1]!]
        if i + 2 < ss.size then
          groups := groups.push #[ss[i]!, ss[i+1]!, ss[i+2]!]
          let cat := fun (a b : Hir) => (⟨.concat #[a, b], Hir.Properties.concat #[a, b]⟩ : Hir)
          groups := groups.push #[cat ss[i]! ss[i+1]!, cat ss[i]! ss[i+2]!]
      for i in [0:Nat.min ss.size 6] do
        for j in [i+1:Nat.min ss.size 6] do groups := groups.push #[ss[i]!, ss[j]!]
      for g in groups do
        let (ps, st') := predsOf g (st + idx)
        st := st'
        let what := s!"{repr pat} group of {g.size}"
        for p in ps do
          if g.all (Hir.hirBytesB p) then
            concatT := concatT.add (Hir.hirBytesB p (Hir.concat g)) what
            let a := Hir.alternation g
            altT := altT.add (Hir.hirBytesB p a) what
            match a.kind with
            | .class _ => altKinds := altKinds.modify 0 (· + 1)
            | .concat _ => altKinds := altKinds.modify 1 (· + 1)
            | .alternation _ => altKinds := altKinds.modify 2 (· + 1)
            | _ => pure ()
        if let some x := (g.toList.flatMap Hir.asciiLeaf).head? then
          let q : UInt8 → Bool := fun b => b != x.toUInt8
          ctrl := ctrl.add (!Hir.hirBytesB q (Hir.concat g) && !Hir.hirBytesB q (Hir.alternation g)) s!"{what} x={x}"
      -- the classes
      for node in ss do
        let vs : List Hir.Class := match node.kind with
          | .class (.unicode c) =>
            [.unicode c, .unicode (.new #[]), .unicode (.new (c.ranges.extract 0 1))] ++
              (c.ranges[0]?.toList.flatMap fun r => [.unicode (.new #[.new r.start r.start]), .unicode (.new #[.new r.end r.end])])
          | .class (.bytes c) =>
            [.bytes c, .bytes (.new #[]), .bytes (.new (c.ranges.extract 0 1))] ++
              (c.ranges[0]?.toList.flatMap fun r => [.bytes (.new #[.new r.start r.start]), .bytes (.new #[.new r.end r.end])])
          | _ => []
        if vs.isEmpty then continue
        let (ps, st') := predsOf #[node] (st + idx)
        st := st'
        for v in vs do
          let raw : Hir := ⟨.class v, Hir.Properties.empty⟩
          for p in ps do
            if Hir.hirBytesB p raw then classT := classT.add (Hir.hirBytesB p (Hir.class v)) s!"{repr pat} {repr v}"
          if let some x := (Hir.asciiLeaf raw).head? then
            let q : UInt8 → Bool := fun b => b != x.toUInt8
            ctrl := ctrl.add (!Hir.hirBytesB q (Hir.class v)) s!"{repr pat} class {repr v} x={x}"
      -- the repetitions
      for node in ss do
        let (ps, st') := predsOf #[node] (st + idx)
        st := st'
        let reps : List Hir.Repetition := match node.kind with
          | .repetition r => [r, { r with min := 0, max := some 0 }, { r with min := 1, max := some 1 },
              { r with min := 0, max := some 1 }, { r with min := 2, max := none }]
          | _ => [⟨0, some 1, true, node⟩, ⟨2, none, false, node⟩, ⟨1, some 1, true, node⟩]
        for r in reps do
          for p in ps do
            if Hir.hirBytesB p r.sub then repT := repT.add (Hir.hirBytesB p (Hir.repetition r)) s!"{repr pat} {repr r.min} {repr r.max}"
          if r.max != some 0 then
            if let some x := (Hir.asciiLeaf r.sub).head? then
              let q : UInt8 → Bool := fun b => b != x.toUInt8
              ctrl := ctrl.add (!Hir.hirBytesB q (Hir.repetition r)) s!"{repr pat} rep {repr r.min} {repr r.max} x={x}"
  -- floors: about 95% of the counts (concat and alternation 125,461 each, of which 2,386 made a class and 21,196 lifted a
  -- prefix; class 39,400; repetition 121,244; control 93,107; scan 4,632, of which 1,175 refused)
  check "regex-spec/hirBytes_ctor"
    (concatT.n ≥ 119000 && altT.n ≥ 119000 && altKinds[0]! ≥ 2200 && altKinds[1]! ≥ 20000 && classT.n ≥ 37400 &&
      repT.n ≥ 115000 && ctrl.n ≥ 88000 && scan.n ≥ 4400 && scanNeg ≥ 1100 &&
      concatT.bad == 0 && altT.bad == 0 && classT.bad == 0 && repT.bad == 0 && ctrl.bad == 0 && scan.bad == 0)
    s!"concat {concatT.n}/{concatT.bad} alternation {altT.n}/{altT.bad} (class {altKinds[0]!}, lift {altKinds[1]!}, kept {altKinds[2]!}) class {classT.n}/{classT.bad} repetition {repT.n}/{repT.bad} control {ctrl.n}/{ctrl.bad} scan {scan.n}/{scan.bad} negative {scanNeg}; first: {concatT.first} {altT.first} {classT.first} {repT.first} {ctrl.first} {scan.first}"

/-! ### P20.13b to P20.13r: the compiler's fragments, the UTF-8 compiler, the literal trie, `Builder.build`

The decidable form of each statement of those tasks (PLAN.md): a fragment is run from a fresh builder,
a `fail` sink is patched after its `end`, and a breadth-first search over the builder's states
(`breach`, the mirror of `Builder.Step`) finds the positions at which the sink is reached (the paths
that first arrive at the exit): they are the ends `matchEndsB` gives. -/

section builderChecks
open Nfa.Thompson

def sameSet (a b : List Nat) : Bool := a.all (b.contains ·) && b.all (a.contains ·)

/-- Every `(state, position)` a path over a builder's states reaches from `(sid, s)` (`Builder.Step`,
breadth first). -/
def breach (lm : LookMatcher) (sts : Array Builder.State) (hay : ByteArray) (hs : Nat) (sid : StateID)
    (s : Nat) : Array (StateID × Nat) := Id.run do
  let mut seen : Std.HashSet (Nat × Nat) := {}
  let mut out : Array (StateID × Nat) := #[]
  let mut work : Array (StateID × Nat) := #[(sid, s)]
  let mut fuel := (sts.size + 1) * (hay.size + 2) + 10
  while h : work.size > 0 do
    let (q, i) := work[work.size - 1]
    work := work.pop
    if seen.contains (q.asUsize, i) then continue
    if fuel == 0 then break
    fuel := fuel - 1
    seen := seen.insert (q.asUsize, i)
    out := out.push (q, i)
    let byteOk (t : Transition) : Bool := match hay.data[i]? with
      | some b => t.start ≤ b && b ≤ t.end
      | none => false
    match sts[q.asUsize]? with
    | some (Builder.State.empty n) => work := work.push (n, i)
    | some (Builder.State.byteRange t) => if byteOk t then work := work.push (t.next, i + 1)
    | some (Builder.State.sparse ts) => for t in ts do if byteOk t then work := work.push (t.next, i + 1)
    | some (Builder.State.look l n) => if lm.matches l hay i hs then work := work.push (n, i)
    | some (Builder.State.captureStart _ _ n) => work := work.push (n, i)
    | some (Builder.State.captureEnd _ _ n) => work := work.push (n, i)
    | some (Builder.State.union alts) => for a in alts do work := work.push (a, i)
    | some (Builder.State.unionReverse alts) => for a in alts do work := work.push (a, i)
    | _ => pure ()
  return out

/-- Run a builder action from `s`. -/
def runB {α : Type} (m : BuilderM α) (s : Builder) : Option (α × Builder) :=
  match m s with
  | .ok p => some p
  | .error _ => none

/-- `Builder.SparseSorted` in decidable form. -/
def sparseSortedB (sts : Array Builder.State) : Bool :=
  sts.all fun st => match st with
    | Builder.State.sparse ts => (ts.toList.all fun t => t.start ≤ t.end) &&
        (List.range ts.size).all fun i => (List.range ts.size).all fun j => !(i < j) || ts[i]!.end < ts[j]!.start
    | _ => true

/-- A fragment run forward from a fresh builder with a pattern started: its states, its start and end,
and a `fail` sink its `end` is patched to. -/
def fragRun (m : BuilderM ThompsonRef) : Option (Array Builder.State × ThompsonRef × StateID) :=
  match runB (do
      let _ ← Builder.startPattern
      let r ← m
      let sink ← Builder.addFail
      Builder.patch r.end sink
      pure (r, sink) : BuilderM (ThompsonRef × StateID)) Builder.new with
  | some ((r, sink), b) => some (b.states, r, sink)
  | none => none

/-- The positions at which the sink is first reached from the fragment's start at `s`. -/
def fragEnds (lm : LookMatcher) (hay : ByteArray) (hs s : Nat)
    (f : Array Builder.State × ThompsonRef × StateID) : List Nat :=
  ((breach lm f.1 hay hs f.2.1.start s).filter (·.1.asUsize == f.2.2.asUsize)).map (·.2) |>.toList.eraseDups

/-- The fragment `m` against `want hs s` at the window starts `0` and `hay.size / 2` and every position,
one past the end of the haystack included if `pastEnd` (the look-around of the port reads the byte at the
position, so it is run only at positions up to `hay.size`), and that its sparse states are sorted
(`CompiledS`). -/
def fragTally (t : Tally) (lm : LookMatcher) (hay : ByteArray) (m : BuilderM ThompsonRef)
    (want : Nat → Nat → List Nat) (what : String) (pastEnd : Bool := false) : Tally := Id.run do
  let some f := fragRun m | return t.add false s!"{what}: the fragment failed"
  let mut t := t.add (sparseSortedB f.1) s!"{what}: a sparse state is not sorted"
  for hs in (if hay.size / 2 == 0 then [0] else [0, hay.size / 2]) do
    for s in [hs:hay.size + (if pastEnd then 2 else 1)] do
      t := t.add (sameSet (fragEnds lm hay hs s f) (want hs s)) s!"{what} hs={hs} s={s}"
  return t

/-- The names of the fragment checks with their floors, 95% of the counts (PLAN.md P20.13b to P20.13o, "Run first"); each check's
name stands with its floor, so that no name is without one (session 452, the review's finding). -/
def fragChecks : Array (String × Nat) := #[
  ("cFail_compiled", 55900), ("cByteClass_hir", 18200), ("cLiteral_hir", 57700), ("cAltIter_hir", 43900),
  ("cCap_hir", 138000), ("cZeroOrOne_hir", 14100), ("cExactly_hir", 4390), ("cBounded_hir", 22800),
  ("cAtLeast_zero_hir", 11100), ("cAtLeast_succ_hir", 14000), ("cRepetition_hir", 48000),
  ("unanchoredPrefix_compiled", 64600), ("cUnicodeClass_hir", 63700), ("LiteralTrie.compile_hir", 1210),
  ("cAltSlice_hir", 43900), ("c_hir", 390000)]
def fragNames : Array String := fragChecks.map (·.1)

/-- Run the compiler functions of every kind that applies to the node `h` against `h`. -/
def fragNode (ts : Array Tally) (lm : LookMatcher) (hay : ByteArray) (comp : Compiler) (h : Hir)
    (what : String) : Array Tally := Id.run do
  let mut ts := ts
  let want : Hir → Nat → Nat → List Nat := fun x hs s => Hir.matchEndsB lm hay hs x s
  let add (ts : Array Tally) (i : Nat) (m : BuilderM ThompsonRef) (x : Hir) : Array Tally :=
    ts.modify i fun t => fragTally t lm hay m (want x) s!"{fragNames[i]!} {what}" x.properties.lookSet.isEmpty
  if h.wfB then ts := add ts 15 (comp.c h) h
  match h.kind with
  | .literal lit => ts := add ts 2 (Compiler.cLiteral lit.bytes) h
  | .class (.bytes cls) => ts := add ts 1 (Compiler.cByteClass cls) h
  | .class (.unicode cls) => ts := add ts 12 (Compiler.cUnicodeClass cls) h
  | .capture ⟨i, n, sub⟩ =>
    for w in [WhichCaptures.none, .implicit, .all] do
      let c2 := comp.configure { whichCaptures := some w }
      ts := add ts 4 (c2.cCap i n sub) h
  | .alternation subs =>
    ts := add ts 3 (Compiler.cAltIter (subs.map comp.c)) h
    ts := add ts 14 (comp.cAltSlice subs) h
    let lits := subs.filterMap fun e => match e.kind with | .literal l => some l.bytes | _ => none
    if lits.size ≥ 2 && lits.size == subs.size then
      let t0 : Except BuildError LiteralTrie := lits.foldlM (fun t l => t.add l) LiteralTrie.forward
      if let .ok trie := t0 then ts := add ts 13 trie.compile h
  | .repetition rep =>
    let mx := rep.max
    if rep.min == 0 && mx == some 1 then ts := add ts 5 (comp.cZeroOrOne rep.sub rep.greedy) h
    if let some m := mx then
      if rep.min == m then ts := add ts 6 (comp.cExactly rep.sub rep.min) h
      if rep.min ≤ m then ts := add ts 7 (comp.cBounded rep.sub rep.greedy rep.min m) h
      if rep.min ≤ m then ts := add ts 10 (comp.cRepetition rep) h
    else
      ts := add ts 10 (comp.cRepetition rep) h
      if rep.min == 0 then ts := add ts 8 (comp.cAtLeast rep.sub rep.greedy 0) h
      else ts := add ts 9 (comp.cAtLeast rep.sub rep.greedy rep.min) h
  | _ => pure ()
  return ts

/-! The UTF-8 compiler (P20.13h to P20.13l) -/

/-- `Compiler.Utf8Compiler.Inv` in decidable form. -/
def u8InvB (sts : Array Builder.State) (u : Compiler.Utf8Compiler) : Bool :=
  let tg := u.target.asUsize
  let nextOk (t : Transition) (bound : Nat) : Bool :=
    t.next.asUsize == tg || (tg < t.next.asUsize && t.next.asUsize < bound)
  let sorted (ts : Array Transition) : Bool :=
    (ts.toList.all fun t => t.start ≤ t.end) &&
      (List.range ts.size).all fun i => (List.range ts.size).all fun j => !(i < j) || ts[i]!.end < ts[j]!.start
  tg < sts.size && (match sts[tg]? with | some (Builder.State.empty _) => true | _ => false) &&
  0 < u.uncompiled.size &&
  (List.range sts.size).all (fun id => !(tg < id) || (match sts[id]? with
    | some (Builder.State.sparse _) => true | _ => false)) &&
  u.compiled.map.all (fun e => match e with
    | some (key, id) => tg < id.asUsize && sts[id.asUsize]? == some (Builder.State.sparse key)
    | none => true) &&
  (List.range sts.size).all (fun id => if tg < id then
      match sts[id]? with
      | some (Builder.State.sparse ts) => sorted ts && ts.all (nextOk · id)
      | _ => true
    else true) &&
  u.uncompiled.all fun nd => sorted nd.trans && nd.trans.all (nextOk · sts.size) &&
    (match nd.last with
      | some l => l.start ≤ l.end && nd.trans.all (·.end < l.start)
      | none => true)

/-- `Utf8Compiler.OpenOn` in decidable form. -/
def u8OpenB (u : Compiler.Utf8Compiler) (p : Array Utf8.Utf8Range) : Bool :=
  u.uncompiled.size == Nat.max p.size 1 &&
    (List.range p.size).all (fun i => ((u.uncompiled[i]?.bind (·.last)).map
      fun l => l.start == p[i]!.start && l.end == p[i]!.end) == some true) &&
    (p.size != 0 || ((u.uncompiled[0]?.bind (·.last)).isNone && u.uncompiled[0]?.all (·.trans.isEmpty)))

/-- `Utf8Compiler.StepR` in decidable form. -/
def u8StepB (p t : Array Utf8.Utf8Range) : Bool :=
  (p.size == 0 && 0 < t.size) || (List.range (Nat.min p.size t.size)).any fun k =>
    (List.range k).all (fun j => p[j]!.start == t[j]!.start && p[j]!.end == t[j]!.end) &&
      p[k]!.end < t[k]!.start

/-- `Utf8Compiler.Reads` in decidable form. -/
def u8ReadsB (sts : Array Builder.State) (tgt : StateID) (id : StateID) : List UInt8 → Bool
  | [] => id.asUsize == tgt.asUsize
  | b :: rest => match sts[id.asUsize]? with
    | some (Builder.State.sparse ts) =>
      ts.any fun t => t.start ≤ b && b ≤ t.end && u8ReadsB sts tgt t.next rest
    | _ => false

/-- `Utf8Compiler.NodeReads` in decidable form. -/
def u8NodeB (sts : Array Builder.State) (tgt : StateID) (uc : Array Compiler.Utf8Node) (i : Nat) :
    List UInt8 → Bool
  | [] => false
  | b :: rest => match uc[i]? with
    | none => false
    | some nd =>
      nd.trans.any (fun t => t.start ≤ b && b ≤ t.end && u8ReadsB sts tgt t.next rest) ||
        (match nd.last with
         | some l => l.start ≤ b && b ≤ l.end &&
             (if i + 1 < uc.size then u8NodeB sts tgt uc (i + 1) rest else rest.isEmpty)
         | none => false)

def u8LangB (sts : Array Builder.State) (u : Compiler.Utf8Compiler) (w : List UInt8) : Bool :=
  u8NodeB sts u.target u.uncompiled 0 w

def u8ReadsSeqB (t : Array Utf8.Utf8Range) (w : List UInt8) : Bool :=
  w.length == t.size && (List.range t.size).all fun i =>
    match w[i]? with | some b => t[i]!.start ≤ b && b ≤ t[i]!.end | none => false

/-- Probe byte strings for a Unicode class: the encodings of the scalar values at and next to each
range's ends, and damaged copies (cut, extended, last byte changed). -/
def u8Probes (cls : Hir.ClassUnicode) : List (List UInt8) := Id.run do
  let mut out : List (List UInt8) := [[], [0x80], [0xFF]]
  for r in cls.ranges do
    for v in [r.start.toNat, r.end.toNat, (r.start.toNat + r.end.toNat) / 2, r.start.toNat - 1, r.end.toNat + 1] do
      if h : v.isValidChar then
        let w := String.utf8EncodeChar (Char.ofNatAux v h)
        out := w :: w.dropLast :: (w ++ [0x80]) :: (w.dropLast ++ [w.getLast!  ^^^ 1]) :: out
  return out

/-- The checks of the UTF-8 compiler on one class: `new`, `compile`, `compileFrom`, `add` one sequence at a
time (each on the probes), `finish`. -/
def u8Class (ts : Array Tally) (cls : Hir.ClassUnicode) (what : String) : Array Tally := Id.run do
  -- 0 new_spec, 1 compile_ok, 2 compileFrom_spec, 3 add_spec, 4 finish_compiled
  let mut ts := ts
  let probes := u8Probes cls
  let seqs : Array Utf8.Utf8Sequence := cls.ranges.foldl (init := #[]) fun acc r =>
    acc ++ (Utf8.Utf8Sequences.new r.start r.end).toArrayFast
  let s0 : Builder := Builder.new
  let some (u0, s1) := runB Compiler.Utf8Compiler.new s0 | return ts.modify 0 (·.add false what)
  ts := ts.modify 0 fun t => t.add (u8InvB s1.states u0 && s1.states == s0.states.push (Builder.State.empty .ZERO) &&
    u0.target.asUsize == s0.states.size && u8OpenB u0 #[] && probes.all (!u8LangB s1.states u0 ·)) what
  let mut u := u0
  let mut s := s1
  let mut p : Array Utf8.Utf8Range := #[]
  for seq in seqs do
    let t := seq.asSlice
    let stepOk := u8StepB p t
    -- compile_ok: the deepest node's transitions, twice (the second is a cache hit)
    let node := ((u.uncompiled.back!.setLastTransition u.target).trans)
    if let some ((id, u2), s2) := runB (u.compile node) s then
      let hit := runB (u2.compile node) s2
      ts := ts.modify 1 fun t => t.add (u8InvB s2.states u2 && u2.uncompiled.map (·.trans) == u.uncompiled.map (·.trans) && u2.uncompiled.map (fun nd => nd.last.map fun l => (l.start, l.end)) == u.uncompiled.map (fun nd => nd.last.map fun l => (l.start, l.end)) && u2.target.asUsize == u.target.asUsize &&
        u.target.asUsize < id.asUsize && s2.states[id.asUsize]? == some (Builder.State.sparse node) &&
        (List.range s.states.size).all (fun i => s2.states[i]? == s.states[i]?) &&
        (match hit with | some ((id3, _), s3) => id3.asUsize == id.asUsize && s3.states.size == s2.states.size | none => false)) what
    else ts := ts.modify 1 (·.add false what)
    -- compileFrom_spec at the prefix `add` uses
    let prefixLen := ((t.zip u.uncompiled).takeWhile fun (range, node) =>
      node.last.any fun l => l.start == range.start && l.end == range.end).size
    if let some (u2, s2) := runB (u.compileFrom prefixLen) s then
      ts := ts.modify 2 fun t => t.add (u8InvB s2.states u2 && u2.target.asUsize == u.target.asUsize &&
        u2.uncompiled.size == prefixLen + 1 &&
        (List.range prefixLen).all (fun i => (u2.uncompiled[i]?.map (·.trans)) == (u.uncompiled[i]?.map (·.trans)) &&
          (u2.uncompiled[i]?.bind (·.last)).map (fun l => (l.start, l.end)) == (u.uncompiled[i]?.bind (·.last)).map (fun l => (l.start, l.end))) &&
        (u2.uncompiled[prefixLen]?.bind (·.last)).isNone &&
        probes.all (fun w => u8LangB s2.states u2 w == u8LangB s.states u w) &&
        (List.range s.states.size).all (fun i => s2.states[i]? == s.states[i]?)) what
    else ts := ts.modify 2 (·.add false what)
    -- add_spec
    match runB (u.add t) s with
    | some (u2, s2) =>
      ts := ts.modify 3 fun tl => tl.add (stepOk && u8InvB s2.states u2 && u2.target.asUsize == u.target.asUsize &&
        u8OpenB u2 t &&
        probes.all (fun w => u8LangB s2.states u2 w == (u8LangB s.states u w || u8ReadsSeqB t w)) &&
        (List.range s.states.size).all (fun i => s2.states[i]? == s.states[i]?)) what
      u := u2; s := s2; p := t
    | none => ts := ts.modify 3 (·.add false what); break
  -- finish_compiled: the root's state reads what the compiler accepted
  match runB u.finish s with
  | some (r, s2) =>
    ts := ts.modify 4 fun t => t.add (r.end.asUsize == u.target.asUsize && sparseSortedB s2.states &&
      probes.all (fun w => u8ReadsB s2.states u.target r.start w == u8LangB s.states u w)) what
  | none => ts := ts.modify 4 (·.add false what)
  return ts

/-- Each check's name with its floor, so that no name is without one (session 452, the review's finding). -/
def u8Checks : Array (String × Nat) := #[
  ("Utf8Compiler.new_spec", 63), ("Utf8Compiler.compile_ok", 630), ("Utf8Compiler.compileFrom_spec", 630),
  ("Utf8Compiler.add_spec", 630), ("Utf8Compiler.finish_compiled", 63)]
def u8Names : Array String := u8Checks.map (·.1)

/-! The literal trie (P20.13m) -/

/-- `LiteralTrie.Accepts` in decidable form. -/
def trieAcceptsB (t : LiteralTrie) (v : Nat) : List UInt8 → Bool
  | [] => match t.states[v]? with | some st => !st.chunks.isEmpty | none => false
  | b :: rest => match t.states[v]? with
    | some st => st.transitions.any fun tr => tr.byte == b && trieAcceptsB t tr.next.asUsize rest
    | none => false

/-- `LiteralTrie.WF`'s field `parent_unique` in decidable form: no two transitions (of the same or of two
states) lead to the same state. -/
def trieParentUniqueB (t : LiteralTrie) : Bool :=
  let edges : List (Nat × Nat × Nat) := (List.range t.states.size).flatMap fun v =>
    (List.range t.states[v]!.transitions.size).map fun i => (v, i, t.states[v]!.transitions[i]!.next.asUsize)
  edges.all fun (v1, i1, n1) => edges.all fun (v2, i2, n2) => n1 != n2 || (v1 == v2 && i1 == i2)

/-- `LiteralTrie.WF` in decidable form. -/
def trieWfB (t : LiteralTrie) : Bool :=
  0 < t.states.size && trieParentUniqueB t && (List.range t.states.size).all fun v =>
    let st := t.states[v]!
    st.transitions.all (fun tr => v < tr.next.asUsize && tr.next.asUsize < t.states.size) &&
    (List.range st.chunks.size).all (fun j =>
      let c := st.chunks[j]!
      c.1 ≤ c.2 && c.2 ≤ st.transitions.size && c.1 == (if j == 0 then 0 else st.chunks[j - 1]!.2)) &&
    st.activeChunkStart ≤ st.transitions.size &&
    st.allChunks.all (fun c => (List.range c.2).all fun i => (List.range c.2).all fun j =>
      !(c.1 ≤ i && i < j) || st.transitions[i]!.byte < st.transitions[j]!.byte) &&
    (v == 0 || !st.transitions.isEmpty || !st.chunks.isEmpty)

/-- `LiteralTrie.add_spec` on the literals, added in order: the probes are each literal, its prefixes and
one byte more. -/
def trieAdds (t : Tally) (lits : Array ByteArray) (what : String) : Tally := Id.run do
  let mut t := t
  let mut trie := LiteralTrie.forward
  t := t.add (trieWfB trie && !trie.rev && !trieAcceptsB trie 0 [] && !trieAcceptsB trie 0 [97]) what
  let probes : List (List UInt8) := lits.toList.flatMap fun l =>
    let w := l.data.toList
    (List.range (w.length + 1)).map (fun k => w.take k) ++ [w ++ [97], w ++ [0x80]]
  for l in lits do
    match trie.add l with
    | .ok t' =>
      t := t.add (trieWfB t' && !t'.rev &&
        probes.all fun w => trieAcceptsB t' 0 w == (trieAcceptsB trie 0 w || w == l.data.toList)) what
      trie := t'
    | .error _ => t := t.add false what
  return t

/-! `Builder.build` and `compile` (P20.13o to P20.13r) -/

/-- `Compiler.compilePattern` and `Compiler.compileStarts` as the tasks print them. -/
def compilePatternT (self : Compiler) (e : Hir) : BuilderM ThompsonRef := do
  let _ ← Builder.startPattern
  let one ← self.cCap 0 none e
  let matchStateId ← Builder.addMatch
  Builder.patch one.end matchStateId
  let _ ← Builder.finishPattern one.start
  return { start := one.start, «end» := matchStateId }

def compileStartsT (self : Compiler) (exprs : Array Hir) : BuilderM (StateID × StateID) := do
  Builder.setSizeLimit self.config.getNfaSizeLimit
  let reverse := self.config.getReverse
  let allAnchored := exprs.all fun e =>
    if reverse then e.properties.lookSetSuffix.contains .end
    else e.properties.lookSetPrefix.contains .start
  let anchored := !self.config.getUnanchoredPrefix || allAnchored
  let unanchoredPrefix ← if anchored then Compiler.cEmpty
    else self.cAtLeast (Hir.dot .anyByte) false 0
  let compiled ← Compiler.cAltIter (exprs.map (compilePatternT self))
  Builder.patch unanchoredPrefix.end compiled.start
  return (compiled.start, unanchoredPrefix.start)

/-- The builder `compile` starts from. -/
def compileInit (self : Compiler) : Builder :=
  Builder.new.clear.setUtf8 self.config.getUtf8 |>.setReverse self.config.getReverse
    |>.setLookMatcher self.config.getLookMatcher

/-- `Builder.State.Corr` in decidable form (the capture slot is not compared). -/
def corrB (rm : Array StateID) (st : Builder.State) (st' : State) : Bool :=
  let r (x : StateID) : StateID := rm[x.asUsize]!
  match st with
  | Builder.State.empty _ => false
  | Builder.State.byteRange tr => st' == .byteRange { tr with next := r tr.next }
  | Builder.State.sparse ts =>
      if ts.size == 0 then st' == .fail
      else if ts.size == 1 then st' == .byteRange { ts[0]! with next := r ts[0]!.next }
      else st' == .sparse ⟨ts.map fun t => { t with next := r t.next }⟩
  | Builder.State.look l n => st' == .look l (r n)
  | Builder.State.captureStart pid g n => match st' with | .capture n' pid' g' _ => n' == r n && pid' == pid && g' == g | _ => false
  | Builder.State.captureEnd pid g n => match st' with | .capture n' pid' g' _ => n' == r n && pid' == pid && g' == g | _ => false
  | Builder.State.union alts =>
      if alts.size == 0 then st' == .fail
      else if alts.size == 2 then st' == .binaryUnion (r alts[0]!) (r alts[1]!)
      else if 3 ≤ alts.size then st' == .union (alts.map r) else false
  | Builder.State.unionReverse alts =>
      if alts.size == 0 then st' == .fail
      else if alts.size == 2 then st' == .binaryUnion (r alts[1]!) (r alts[0]!)
      else if 3 ≤ alts.size then st' == .union (alts.reverse.map r) else false
  | Builder.State.fail => st' == .fail
  | Builder.State.match pid => st' == .match pid

/-- The renumbering `build_shape` describes, computed independently of `build`: kept states in order,
and a `goto` state takes the number of the first state its chain of `goto`s reaches. -/
def rmModel (sts : Array Builder.State) : Array StateID := Id.run do
  let mut idx : Array Nat := #[]
  let mut n := 0
  for st in sts do
    idx := idx.push n
    if st.goto.isNone then n := n + 1
  let mut rm : Array StateID := #[]
  for sid in [0:sts.size] do
    let mut z := sid
    let mut fuel := sts.size + 1
    while fuel > 0 do
      match sts[z]!.goto with
      | some nx => z := nx.asUsize; fuel := fuel - 1
      | none => break
    rm := rm.push (StateID.must idx[z]!)
  return rm

/-- `Builder.Closed` in decidable form. -/
def closedB (sts : Array Builder.State) : Bool :=
  sts.all fun st =>
    let succs : List StateID := match st with
      | Builder.State.empty n => [n] | Builder.State.byteRange t => [t.next]
      | Builder.State.sparse ts => ts.toList.map (·.next) | Builder.State.look _ n => [n]
      | Builder.State.captureStart _ _ n => [n] | Builder.State.captureEnd _ _ n => [n]
      | Builder.State.union a => a.toList | Builder.State.unionReverse a => a.toList
      | _ => []
    succs.all (·.asUsize < sts.size)

/-- The match positions of pattern `pid` among builder reach results. -/
def bMatches (sts : Array Builder.State) (r : Array (StateID × Nat)) (pid : Nat) : List Nat :=
  (r.filter fun (q, _) => sts[q.asUsize]? == some (Builder.State.match (PatternID.newUnchecked pid))).map (·.2) |>.toList.eraseDups

/-- Each check's name with its floor, so that no name is without one (session 452, the review's finding). -/
def buildFloored : Array (String × Nat) := #[
  ("compile_eq", 4730), ("compileStarts_spec/closed", 4730), ("compileStarts_spec/anchored", 64500),
  ("compileStarts_spec/unanchored", 64500), ("compileStarts_spec/patterns", 64500),
  ("compileStarts_spec/starts", 54000), ("Builder.build_shape", 4730), ("Builder.build_spec/wf", 4730),
  ("Builder.build_spec/anchored", 64500), ("Builder.build_spec/unanchored", 64500),
  ("Builder.build_spec/patterns", 64500), ("Compiler.compilePattern_accepting", 70200),
  ("Compiler.cAltIter_accepting", 69300), ("compileStarts_size", 4730), ("compileStarts_patterns", 4730),
  ("Compiler.cCap_pre", 5600), ("Compiler.c_goto", 50046), ("Compiler.compileStarts_utf8", 9400)]
def buildNames : Array String := buildFloored.map (·.1)

/-- `Builder.GotoEnds` in decidable form. -/
def gotoEndsB (sts : Array Builder.State) : Bool :=
  (List.range sts.size).all fun x => Id.run do
    let mut z := x
    for _ in [0:sts.size + 1] do
      match (sts[z]?).bind Builder.State.goto with
      | some n => z := n.asUsize
      | none => return true
    return false

/-- `Builder.GotoEndsIn` in decidable form: from every state of `lo ≤ u < hi` the chain of `goto` steps inside the
range reaches a state with no `goto`, or one whose `goto` leaves the range (P20.13t2). -/
def gotoEndsInB (sts : Array Builder.State) (lo hi : Nat) : Bool :=
  (List.range (hi - lo)).all fun k => Id.run do
    let mut z := lo + k
    for _ in [0:hi - lo + 1] do
      match (sts[z]?).bind Builder.State.goto with
      | none => return true
      | some n => if lo ≤ n.asUsize && n.asUsize < hi then z := n.asUsize else return true
    return false

/-- Is `z` reached from `a` by `goto` steps? -/
def gotoReach (sts : Array Builder.State) (a z : StateID) : Bool := Id.run do
  let mut x := a
  for _ in [0:sts.size + 1] do
    if x.asUsize == z.asUsize then return true
    match (sts[x.asUsize]?).bind Builder.State.goto with
    | some nx => x := nx
    | none => return false
  return false

/-- The checks of `compile` on one set of HIRs: `compile_eq`, `compileStarts_spec`, `build_shape`,
`build_spec`. -/
def buildChecks (ts : Array Tally) (comp : Compiler) (lm : LookMatcher) (hay : ByteArray) (hirs : Array Hir)
    (what : String) : Array Tally := Id.run do
  let mut ts := ts
  let init := compileInit comp
  let top := if hirs.all (·.properties.lookSet.isEmpty) then hay.size + 2 else hay.size + 1
  let some ((a, u), b) := runB (compileStartsT comp hirs) init | return ts
  let some nfa := (b.build a u).toOption | return ts
  -- compile_eq
  match comp.compile hirs with
  | .ok n2 => ts := ts.modify 0 fun t => t.add (n2.states == nfa.states && n2.startAnchored.asUsize == nfa.startAnchored.asUsize &&
      n2.startUnanchored.asUsize == nfa.startUnanchored.asUsize && n2.startPatterns == nfa.startPatterns) what
  | .error _ => ts := ts.modify 0 (·.add false what)
  -- compileStarts_spec, the structural conjuncts
  ts := ts.modify 1 fun t => t.add (closedB b.states && gotoEndsB b.states && sparseSortedB b.states && a.asUsize < b.states.size &&
    u.asUsize < b.states.size && b.startPatterns.size == hirs.size && b.patternId.isNone &&
    b.startPatterns.all (·.asUsize < b.states.size)) what
  -- compileStarts_size (A-47, PR-35): the builder `compile` hands to `build` is within `StateID.LIMIT`, and so is the
  -- index of its last state (`Builder.add` checked `StateID.new` before each push)
  ts := ts.modify 13 fun t => t.add (b.states.size ≤ StateID.LIMIT &&
    (b.states.size == 0 || (StateID.new (b.states.size - 1)).isOk)) what
  -- compileStarts_patterns (A-48, PR-41): the same for the start patterns: `Builder.startPattern` checked `PatternID.new`
  -- before each push, so the count is within `PatternID.LIMIT` and so is the index of the last one
  ts := ts.modify 14 fun t => t.add (b.startPatterns.size ≤ PatternID.LIMIT &&
    (b.startPatterns.size == 0 || (PatternID.new (b.startPatterns.size - 1)).isOk)) what
  -- compileStarts_utf8 (P20.13t3b): `compileStarts` leaves the builder's `utf8` as it found it, for either value
  for v in [false, true] do
    ts := ts.modify 17 fun t => t.add (match runB (compileStartsT comp hirs) { init with utf8 := v } with
      | some (_, b') => b'.utf8 == v
      | none => false) what
  -- build_shape
  let rm := rmModel b.states
  ts := ts.modify 6 fun t => t.add (rm.size == b.states.size && nfa.startAnchored.asUsize == rm[a.asUsize]!.asUsize &&
    nfa.startUnanchored.asUsize == rm[u.asUsize]!.asUsize &&
    nfa.startPatterns.map (·.asUsize) == b.startPatterns.map (fun x => rm[x.asUsize]!.asUsize) &&
    nfa.utf8 == b.utf8 && nfa.reverse == b.reverse &&
    nfa.states.size == (b.states.toList.filter fun st => st.goto.isNone).length &&
    (List.range b.states.size).all fun sid =>
      let st := b.states[sid]!
      match st.goto with
      | some n => rm[sid]!.asUsize == rm[n.asUsize]!.asUsize
      | none => match nfa.states[rm[sid]!.asUsize]? with
        | some st' => corrB rm st st'
        | none => false) what
  -- build_spec: well-formed, and the paths
  ts := ts.modify 7 fun t => t.add (nfaWfB nfa) what
  for hs in (if hay.size / 2 == 0 then [0] else [0, hay.size / 2]) do
    for s in [hs:top] do
      let w := s!"{what} hs={hs} s={s}"
      let ra := breach lm b.states hay hs a s
      let ru := breach lm b.states hay hs u s
      let na := reach nfa hay hs nfa.startAnchored s
      let nu := reach nfa hay hs nfa.startUnanchored s
      let matchesOf (r : Array (StateID × Nat)) (pid : Nat) : List Nat :=
        (r.filter fun (q, _) => nfa.state q == .match (PatternID.newUnchecked pid)).map (·.2) |>.toList.eraseDups
      for pid in [0:hirs.size] do
        let want := (Hir.matchEndsB lm hay hs hirs[pid]! s).eraseDups
        let cands := if s ≤ hay.size then List.range' s (hay.size + 1 - s) else [s]
        let wantU := (cands.flatMap fun st => Hir.matchEndsB lm hay hs hirs[pid]! st).eraseDups
        ts := ts.modify 2 fun t => t.add (sameSet (bMatches b.states ra pid) want) w
        ts := ts.modify 3 fun t => t.add (sameSet (bMatches b.states ru pid) wantU) w
        ts := ts.modify 8 fun t => t.add (sameSet (matchesOf na pid) (bMatches b.states ra pid)) w
        ts := ts.modify 9 fun t => t.add (sameSet (matchesOf nu pid) (bMatches b.states ru pid)) w
        let rk := breach lm b.states hay hs b.startPatterns[pid]! s
        ts := ts.modify 4 fun t => t.add (sameSet (bMatches b.states rk pid) want &&
          (List.range hirs.size).all fun q => q == pid || (bMatches b.states rk q).isEmpty) w
        match nfa.startPattern (PatternID.newUnchecked pid) with
        | some sid => ts := ts.modify 10 fun t => t.add (sameSet (matchesOf (reach nfa hay hs sid s) pid) (bMatches b.states rk pid)) w
        | none => ts := ts.modify 10 (·.add false w)
      -- the starts: anchored (`u` is an `empty` to `a`, every match starts at `hs`) or a two-way union `a` never reaches
      let anch := (b.states[u.asUsize]? == some (Builder.State.empty a)) &&
        (List.range hirs.size).all fun pid => s == hs || (bMatches b.states ra pid).isEmpty
      let unanch := (match b.states[u.asUsize]? with | some (Builder.State.unionReverse alts) => alts.size == 2 | _ => false) &&
        !(gotoReach b.states a u)
      ts := ts.modify 5 fun t => t.add (anch || unanch) w
  -- compilePattern_accepting: the patterns one after the other from the cleared builder
  let closedIn (sts : Array Builder.State) (lo hi : Nat) : Bool :=
    (List.range (hi - lo)).all fun k =>
      let succs : List StateID := match sts[lo + k]! with
        | Builder.State.empty n => [n] | Builder.State.byteRange t => [t.next]
        | Builder.State.sparse ts => ts.toList.map (·.next) | Builder.State.look _ n => [n]
        | Builder.State.captureStart _ _ n => [n] | Builder.State.captureEnd _ _ n => [n]
        | Builder.State.union a => a.toList | Builder.State.unionReverse a => a.toList
        | _ => []
      succs.all fun n => (lo ≤ n.asUsize && n.asUsize < hi) || n.asUsize == 0
  let mut cur := init
  for k in [0:hirs.size] do
    let some (r, b2) := runB (compilePatternT comp hirs[k]!) cur | ts := ts.modify 11 (·.add false what); break
    let lo := cur.states.size
    let hi := b2.states.size
    let hdr := b2.patternId.isNone && b2.startPatterns == cur.startPatterns.push r.start && lo ≤ hi &&
      (List.range lo).all (fun i => b2.states[i]? == cur.states[i]?) &&
      b2.states[r.end.asUsize]? == some (Builder.State.match (PatternID.newUnchecked k)) &&
      closedIn b2.states lo hi && hi ≤ b2.states.size && lo ≤ r.start.asUsize && r.start.asUsize < hi &&
      sparseSortedB b2.states
    ts := ts.modify 11 fun t => t.add hdr what
    -- cCap_pre: `cCap 0 none e` from the builder `startPattern` leaves keeps the frame and adds no `match` state
    if let some (_, b1) := runB Builder.startPattern cur then
      match runB (comp.cCap 0 none hirs[k]!) b1 with
      | some (_, b3) =>
        ts := ts.modify 15 fun t => t.add (b3.patternId == b1.patternId && b3.startPatterns == b1.startPatterns &&
          (List.range b3.states.size).all fun u => match b3.states[u]? with
            | some (Builder.State.match pid) => b1.states[u]? == some (Builder.State.match pid)
            | _ => true) what
      | none => ts := ts.modify 15 (·.add false what)
    else ts := ts.modify 15 (·.add false what)
    for hs in (if hay.size / 2 == 0 then [0] else [0, hay.size / 2]) do
      for s in [hs:top] do
        let rr := breach lm b2.states hay hs r.start s
        ts := ts.modify 11 fun t => t.add (sameSet (bMatches b2.states rr k) (Hir.matchEndsB lm hay hs hirs[k]! s) &&
          (List.range (hirs.size + 1)).all fun q => q == k || (bMatches b2.states rr q).isEmpty) s!"{what} k={k} hs={hs} s={s}"
    cur := b2
  -- cAltIter_accepting: the alternation of the patterns
  if let some (r, b2) := runB (Compiler.cAltIter (hirs.map (compilePatternT comp))) init then
    ts := ts.modify 12 fun t => t.add (closedIn b2.states 0 b2.states.size && r.start.asUsize < b2.states.size) what
    for hs in (if hay.size / 2 == 0 then [0] else [0, hay.size / 2]) do
      for s in [hs:top] do
        let rr := breach lm b2.states hay hs r.start s
        for pid in [0:hirs.size] do
          ts := ts.modify 12 fun t => t.add (sameSet (bMatches b2.states rr pid) (Hir.matchEndsB lm hay hs hirs[pid]! s)) s!"{what} pid={pid} hs={hs} s={s}"
  else ts := ts.modify 12 (·.add false what)
  -- Compiler.c_goto and its siblings (P20.13t2): `GotoFrag`, the chains of `goto` states of a fragment end inside it
  -- or leave it (a fragment run from a fresh builder, its `end` patched to a `fail` sink after the range)
  let gotoFrag (m : BuilderM ThompsonRef) : Bool :=
    match fragRun m with
    | some (sts, _, _) => gotoEndsInB sts 0 (sts.size - 1)
    | none => false
  for h in hirs do
    for node in h.subsAll do
      if node.wfB then ts := ts.modify 16 fun t => t.add (gotoFrag (comp.c node)) s!"{what} c {repr node.kind}"
    if h.wfB then ts := ts.modify 16 fun t => t.add (gotoFrag (comp.cCap 0 none h)) s!"{what} cCap"
  ts := ts.modify 16 fun t => t.add (gotoFrag (comp.cAtLeast (Hir.dot .anyByte) false 0)) s!"{what} prefix"
  -- compilePattern_goto: each pattern's range, and cAltIter_goto: the alternation's range after a one-state prefix
  let mut curG := init
  for k in [0:hirs.size] do
    let some (_, b2) := runB (compilePatternT comp hirs[k]!) curG | break
    ts := ts.modify 16 fun t => t.add (gotoEndsInB b2.states curG.states.size b2.states.size) s!"{what} pattern {k}"
    curG := b2
  if let some (_, b3) := runB (do let _ ← Builder.addFail
                                  Compiler.cAltIter (hirs.map (compilePatternT comp)) : BuilderM ThompsonRef) init then
    ts := ts.modify 16 fun t => t.add (gotoEndsInB b3.states 1 b3.states.size) s!"{what} cAltIter"
  return ts

/-- The HIRs of a test's patterns, as the engine tests translate them. -/
def hirsOf (t : RegexTest) : Option (Array Hir) :=
  let b := Meta.Regex.builder
    |>.configure { matchKind := .leftmostFirst, utf8Empty := false, lineTerminator := t.lineTerminator, hybrid := true }
    |>.syntax { caseInsensitive := t.caseInsensitive, unicode := t.unicode, utf8 := t.utf8,
                lineTerminator := t.lineTerminator }
  let r : Except String (Array Hir) := t.regexes.mapM fun p => do
    let ast ← (RegexSyntax.Ast.parse b.ast p).mapError (fun _ => "parse")
    (b.hir.build.translate p ast).mapError (fun _ => "translate")
  r.toOption

open Nfa.Thompson in
/-- P20.13b to P20.13r: the compiler's fragment lemmas, the UTF-8 compiler, the literal trie, `Builder.build`
and `compile` in decidable form (the block above), on the regex suite's tests and the random ones, with
haystacks of at most 30 bytes. Every compiled node of every pattern is run through each compiler
function that applies to its kind. -/
def fragTests (tests : Array RegexTest) : TestM Unit := do
  let mut ts : Array Tally := Array.replicate fragNames.size {}
  let mut u8 : Array Tally := Array.replicate u8Names.size {}
  let mut trieT : Tally := {}
  let mut bt : Array Tally := Array.replicate buildNames.size {}
  let mut seenCls : Std.HashSet String := {}
  let mut seenTrie : Std.HashSet String := {}
  for t in tests do
    if t.matchKind != .leftmostFirst || t.searchKind == .overlapping then continue
    if t.haystack.size > 30 then continue
    let lm := ({} : LookMatcher).setLineTerminator t.lineTerminator
    let some hirs := hirsOf t | continue
    let tc : Nfa.Thompson.Config := { utf8 := some false, whichCaptures := some .all, lookMatcher := some lm }
    let comp := Nfa.Thompson.Compiler.new.configure tc
    let hay := t.haystack
    ts := ts.modify 0 fun x => fragTally x lm hay Compiler.cFail (fun _ _ => []) t.fullName
    ts := ts.modify 11 fun x => fragTally x lm hay (comp.cAtLeast (Hir.dot .anyByte) false 0)
      (fun _ s => if s ≤ hay.size then List.range' s (hay.size + 1 - s) else [s]) t.fullName true
    for h in hirs do
      for node in h.subsAll do
        let what := s!"{t.fullName} {repr t.regexes}"
        ts := fragNode ts lm hay comp node what
        match node.kind with
        | .class (.unicode cls) =>
          let key := (repr (cls.ranges.map fun r => (r.start.toNat, r.end.toNat))).pretty
          let n := cls.ranges.foldl (fun n r => n + (Utf8.Utf8Sequences.new r.start r.end).toArrayFast.size) 0
          if !cls.isAscii && n ≤ 60 && !seenCls.contains key then
            seenCls := seenCls.insert key
            u8 := u8Class u8 cls key
        | .alternation subs =>
          let lits := subs.filterMap fun e => match e.kind with | .literal l => some l.bytes | _ => none
          let key := (repr (lits.map (·.data.toList))).pretty
          if lits.size ≥ 2 && lits.size == subs.size && !seenTrie.contains key then
            seenTrie := seenTrie.insert key
            trieT := trieAdds trieT lits key
        | _ => pure ()
    bt := buildChecks bt comp lm hay hirs s!"{t.fullName} {repr t.regexes}"
  reportAll fragChecks ts
  reportAll u8Checks u8
  report "LiteralTrie.add_spec" trieT 194
  reportAll buildFloored bt

end builderChecks

/-! ### P20.15's checks: the PikeVM's invariants (`PikeVM.LoopInv` and the statements P20.15a to P20.15g) -/

section pikeInv
open Nfa.Thompson

/-- Whether `q` is a match state. -/
def isMatchSt (nfa : NFA) (q : StateID) : Bool :=
  match nfa.state q with
  | .match _ => true
  | _ => false

/-- `SparseSet.Wf` in decidable form. -/
def setWfB (s : Util.SparseSet) (cap : Nat) : Bool :=
  s.dense.size == cap && s.sparse.size == cap && decide (s.len ≤ cap) &&
    (List.range s.len).all fun i =>
      (s.dense[i]!).asUsize < cap && (s.sparse[(s.dense[i]!).asUsize]!).asUsize == i

/-- `SparseSet.members`. -/
def membersB (s : Util.SparseSet) : List StateID := (List.range s.len).map fun i => s.dense[i]!

/-- The states one epsilon step from `q` at `pos` (`NFA.EpsStep`). -/
def epsSuccsB (nfa : NFA) (hay : ByteArray) (hs pos : Nat) (q : StateID) : List StateID :=
  match nfa.state q with
  | .look l n => if nfa.lookMatcher.matches l hay pos hs then [n] else []
  | .union a => a.toList
  | .binaryUnion a b => [a, b]
  | .capture n .. => [n]
  | _ => []

/-- The states one byte move from `q` at `pos` reaches (`NFA.Step` with a byte). -/
def byteSuccsB (nfa : NFA) (hay : ByteArray) (pos : Nat) (q : StateID) : List StateID :=
  match hay.data.toList.drop pos with
  | b :: _ => match nfa.state q with
    | .byteRange t => if t.start ≤ b && b ≤ t.end then [t.next] else []
    | .sparse st => (st.transitions.toList.filter fun t => t.start ≤ b && b ≤ t.end).map (·.next)
    | _ => []
  | [] => []

/-- `EpsReach` in decidable form: the states a chain of epsilon steps from `a` reaches, none in `avoid`. -/
def epsReachB (nfa : NFA) (hay : ByteArray) (hs pos : Nat) (avoid : List StateID) (a : StateID) : List StateID :=
  Id.run do
    if avoid.contains a then return []
    let mut seen : List StateID := [a]
    let mut work : List StateID := [a]
    let mut fuel := (nfa.states.size + 1) * (nfa.states.size + 1) + 10
    while fuel > 0 do
      fuel := fuel - 1
      match work with
      | [] => break
      | q :: rest =>
        work := rest
        for y in epsSuccsB nfa hay hs pos q do
          if !seen.contains y && !avoid.contains y then
            seen := y :: seen
            work := y :: work
    return seen.reverse

/-- The ghost of a search: the paths from the anchored start state at each start. -/
structure PGhost where
  nfa : NFA
  input : Input
  from_ : Array (Array (StateID × Nat))
  ms : Array (Nat × Nat × Nat)

/-- Every match `(pid, s, e)` the NFA's paths give inside the input. -/
def PGhost.matchesOf (nfa : NFA) (input : Input) (from_ : Array (Array (StateID × Nat))) :
    Array (Nat × Nat × Nat) :=
  ((List.range' input.start (input.end + 1 - input.start)).flatMap fun s =>
    (from_[s - input.start]!).toList.filterMap fun (q, e) =>
      if e ≤ input.end then match nfa.state q with
        | .match pid => some (pid.asUsize, s, e)
        | _ => none
      else none).toArray

def PGhost.new (nfa : NFA) (input : Input) : PGhost :=
  let from_ := (Array.range (input.end + 1 - input.start)).map fun k =>
    reach nfa input.haystack input.haystackStart nfa.startAnchored (input.start + k)
  { nfa, input, from_, ms := PGhost.matchesOf nfa input from_ }

def PGhost.path (g : PGhost) (s : Nat) (q : StateID) (pos : Nat) : Bool :=
  g.input.start ≤ s && s ≤ g.input.end && (g.from_[s - g.input.start]!).contains (q, pos)

/-- The smallest start with a path to `(q, pos)`. -/
def PGhost.minStart (g : PGhost) (q : StateID) (pos : Nat) : Option Nat :=
  (List.range' g.input.start (min pos g.input.end + 1 - g.input.start)).find? fun s => g.path s q pos

def PGhost.useful (g : PGhost) (q : StateID) (pos : Nat) : Bool :=
  (reach g.nfa g.input.haystack g.input.haystackStart q pos).any fun (m, e) =>
    e ≤ g.input.end && isMatchSt g.nfa m

/-- `PikeVM.LoopInv`, field by field; the name of the first field that fails, or `""`. -/
def loopInvB (g : PGhost) (anch : Bool) (pos bound : Nat) (st : PikeVM.SearchState) (hmPid hmAt : Nat)
    (rs : Option Nat) : String :=
  let nfa := g.nfa
  let input := g.input
  let cap := nfa.states.size
  let cur := membersB st.currSet
  let th := cur.map fun q => (q, g.minStart q pos)
  let thS := th.filterMap fun (q, s) => s.map (q, ·)
  if !(input.start ≤ pos && pos ≤ input.end + 1) then "pos_range" else
  if !setWfB st.currSet cap then "wf_curr" else
  if !setWfB st.nextSet cap then "wf_next" else
  if st.nextSet.len != 0 then "next_empty" else
  if st.stack.size != 0 then "stack_empty" else
  if thS.length != th.length then "threads:path" else
  if !((thS.zip (thS.drop 1)).all fun (a, b) => a.2 ≤ b.2) then "threads:order" else
  if !(cur.all fun x => (epsSuccsB nfa input.haystack input.haystackStart pos x).all cur.contains) then "closed" else
  if !(if hmPid == 0 then rs.isNone else
      match rs with
      | none => false
      | some r => hmAt < pos && thS.all (·.2 ≤ r) &&
          ((g.from_[r - input.start]!).any fun (m, e) => e == hmAt && nfa.state m == .match (PatternID.newUnchecked (hmPid - 1))))
    then "record" else
  if !((List.range' input.start (bound - input.start)).all fun s =>
      (anch && s != input.start) ||
      (g.from_[s - input.start]!).all fun (q, p) =>
        p != pos || !g.useful q pos || (thS.any fun (q', s') => q' == q && s' ≤ s) || rs.any (· ≤ s))
    then "covers" else
  if !(g.ms.all fun (_, s, e) => !(e < pos) || rs.any (· ≤ s)) then "accounted" else ""

/-- The cache's invariant, in decidable form. -/
def cacheWfB (nfa : NFA) (c : PikeVM.Cache) : Bool :=
  setWfB c.curr.set nfa.states.size && setWfB c.next.set nfa.states.size

/-- A set holding `l` (which must be below `cap`), in order. -/
def setOf (cap : Nat) (l : List StateID) : Util.SparseSet :=
  l.foldl (fun s x => if s.contains x then s else s.add x) (Util.SparseSet.new cap)

/-- What the PikeVM's loop does, written out with the real `epsilonClosure` and `nexts`, with the checks of
P20.15's statements between its steps; `allmatches` is false. -/
def pikeTrace (vm : PikeVM) (input : Input) (tl : Array Tally) (what : String) : Array Tally := Id.run do
  let mut tl := tl
  let nfa := vm.nfa
  let g := PGhost.new nfa input
  let cache := vm.createCache.setupSearch 0
  let anch := nfa.isAlwaysStartAnchored
  let pre := if anch then none else vm.config.getPrefilter
  let mut st : PikeVM.SearchState :=
    { stack := cache.stack, currSet := cache.curr.set, currTable := cache.curr.slotTable.table,
      nextSet := cache.next.set, nextTable := cache.next.slotTable.table, pid := 0, matchSlots := #[] }
  let sps := cache.curr.slotTable.slotsPerState
  let absent := st.currTable.size
  let mut pos := input.start
  let mut hmPid := 0
  let mut hmAt := 0
  let mut rs : Option Nat := none
  let mut result : Option HalfMatch := none
  let mut fin := false
  let e0 := loopInvB g anch pos pos st hmPid hmAt rs
  tl := tl.modify 0 (·.add (e0 == "") s!"{what} initial {e0}")
  let mut fuel := input.end + 3 - input.start
  while !fin && fuel > 0 do
    fuel := fuel - 1
    let done : Option HalfMatch :=
      if hmPid == 0 then none else some (HalfMatch.new (PatternID.newUnchecked (hmPid - 1)) hmAt)
    if pos > input.end then result := done; fin := true; continue
    if st.currIsEmpty && (hmPid != 0 || (anch && pos > input.start)) then result := done; fin := true; continue
    let pos' := match pre with
      | some p => if st.currIsEmpty then
          (match p.find input.haystack ⟨pos, input.end⟩ with | some sp => sp.start | none => input.end + 1)
          else pos
      | none => pos
    if pos' != pos then
      let e := loopInvB g anch pos' pos' st hmPid hmAt rs
      tl := tl.modify 0 (·.add (e == "") s!"{what} jump {pos}->{pos'} {e}")
    if pos' > input.end then result := done; fin := true; continue
    let cond := hmPid == 0 && (!anch || pos' == input.start)
    st := if cond then (vm.epsilonClosure input pos' absent 0 sps st.swap nfa.startAnchored).swap else st
    let e1 := loopInvB g anch pos' (pos' + 1) st hmPid hmAt rs
    tl := tl.modify 1 (·.add (e1 == "") s!"{what} pos={pos'} {e1}")
    -- the threads, and `nexts`
    let cur := membersB st.currSet
    let th := cur.map fun q => (q, (g.minStart q pos').getD 0)
    let before := th.takeWhile fun t => !isMatchSt nfa t.1
    let st2 := vm.nexts input pos' 0 sps st
    let firstMatch := th.find? fun t => isMatchSt nfa t.1
    let okPid := match firstMatch with
      | none => st2.pid == 0
      | some (m, _) => match nfa.state m with
        | .match p => st2.pid == p.asUsize + 1
        | _ => false
    let th2 := (membersB st2.nextSet).map fun q => (q, (g.minStart q (pos' + 1)).getD 0)
    let okNext := setWfB st2.nextSet nfa.states.size && st2.stack.size == 0 &&
      membersB st2.currSet == cur && st2.currTable.size == st.currTable.size &&
      st2.nextTable.size == st.nextTable.size &&
      ((th2.zip (th2.drop 1)).all fun (a, b) => a.2 ≤ b.2) &&
      (th2.all fun (x, s') => before.any fun t => t.2 == s' &&
        ((reach nfa input.haystack input.haystackStart t.1 pos').contains (x, pos' + 1))) &&
      (before.all fun t => (byteSuccsB nfa input.haystack pos' t.1).all fun y =>
        (epsReachB nfa input.haystack input.haystackStart (pos' + 1) [] y).all fun x =>
          th2.any fun (x', s') => x' == x && s' ≤ t.2) &&
      (membersB st2.nextSet).all fun x =>
        (epsSuccsB nfa input.haystack input.haystackStart (pos' + 1) x).all (membersB st2.nextSet).contains
    tl := tl.modify 3 (·.add (okPid && okNext) s!"{what} pos={pos'} pid={okPid} next={okNext}")
    -- `next` on each thread, from an empty `next` and from a seeded one
    for (q, _) in th do
      for seed in [([] : List StateID), (List.range nfa.states.size).filterMap fun i =>
          if i % 2 == 0 then some (StateID.newUnchecked i) else none] do
        let stS := { st with nextSet := setOf nfa.states.size seed }
        let (r, st3) := vm.next input pos' 0 sps stS q
        let v0 := membersB stS.nextSet
        let newL := (membersB st3.nextSet).drop v0.length
        let want := (byteSuccsB nfa input.haystack pos' q).flatMap fun t =>
          epsReachB nfa input.haystack input.haystackStart (pos' + 1) v0 t
        let ok := setWfB st3.nextSet nfa.states.size && st3.stack.size == 0 &&
          (membersB st3.nextSet).take v0.length == v0 &&
          (match nfa.state q with | .match p => r == some p | _ => r.isNone) &&
          (newL.all want.contains) && (want.all newL.contains) &&
          (newL.all fun x => (epsSuccsB nfa input.haystack input.haystackStart (pos' + 1) x).all
            (membersB st3.nextSet).contains)
        tl := tl.modify 5 (·.add ok s!"{what} pos={pos'} q={q.asUsize} seed={seed.length}")
    -- the record
    let pid := st2.pid
    if pid != 0 then
      rs := (firstMatch.map (·.2))
      hmAt := pos'
      hmPid := pid
    if input.earliest && hmPid != 0 then
      result := some (HalfMatch.new (PatternID.newUnchecked (hmPid - 1)) hmAt); fin := true; continue
    let sw := st2.swap
    st := { sw with nextSet := sw.nextSet.clear }
    pos := pos' + 1
    let e2 := loopInvB g anch pos pos st hmPid hmAt rs
    tl := tl.modify 2 (·.add (e2 == "") s!"{what} pos={pos} {e2}")
  -- the end
  let ms := g.ms
  let ok := if input.earliest then result.isSome == !ms.isEmpty else halfOk ms result
  tl := tl.modify 4 (·.add ok s!"{what} earliest={input.earliest}")
  return tl

end pikeInv

section pikeInvDrv
open Nfa.Thompson

/-- A fingerprint of a cache, to compare two runs. -/
def cacheFp (c : PikeVM.Cache) :=
  (membersB c.curr.set, membersB c.next.set, c.stack.toList, c.curr.slotTable.table.toList,
    c.next.slotTable.table.toList)

/-- Each check's name with its floor, so that no name is without one (session 452, the review's finding). -/
def pikeChecks : Array (String × Nat) := #[
  ("PikeVM.LoopInv", 12200), ("PikeVM.startClosure_spec", 22100), ("PikeVM.round_spec", 17500),
  ("PikeVM.nexts_spec", 22100), ("PikeVM.searchLoop_spec", 11300), ("PikeVM.next_spec", 284000),
  ("PikeVM.epsilonClosure_spec", 1230000), ("PikeVM.searchLoop_wf", 6410), ("PikeVM.searchImp_inv", 77000),
  ("PikeVM.searchImp_half", 22700), ("PikeVM.searchSlots_eq", 77000), ("PikeVM.searchHalf_eq", 22700),
  ("PikeVM.isMatch_eq", 22700), ("NFA.Path.pos_le", 121000), ("NFA.Path.trans", 121000),
  ("NFA.EpsReach.toPath", 121000), ("NFA.Path.eps", 121000), ("NFA.Path.last_byte", 121000),
  ("NFA.Path.split_at", 121000), ("SparseSet.clear_wf", 12800), ("SparseSet.resize_wf", 9620),
  ("PikeVM.createCache_wf", 3200), ("PikeVM.Cache.setupSearch_wf", 3200)]
def pikeNames : Array String := pikeChecks.map (·.1)

/-- The checks of P20.15's statements (a to g): the PikeVM's loop traced with its own `epsilonClosure` and
`nexts`, the closure from seeded `next` sets, the loop from junk sets, the cache, and the path lemmas. -/
def pikeInvTests (tests : Array RegexTest) : TestM Unit := do
  let mut tl : Array Tally := Array.replicate pikeNames.size {}
  for t in tests do
    if t.matchKind != .leftmostFirst || t.searchKind == .overlapping || t.haystack.size > 8 then continue
    let b := Meta.Regex.builder
      |>.configure { matchKind := .leftmostFirst, utf8Empty := false, lineTerminator := t.lineTerminator, hybrid := true }
      |>.syntax { caseInsensitive := t.caseInsensitive, unicode := t.unicode, utf8 := t.utf8, lineTerminator := t.lineTerminator }
    let .ok re := b.buildMany t.regexes | continue
    let .core core := re.strat | continue
    let vm := core.pikevm
    let nfa := vm.nfa
    let cap := nfa.states.size
    let hay := t.haystack
    let what0 := s!"{t.fullName} {repr t.regexes}"
    let ids := (List.range cap).map StateID.newUnchecked
    -- the sparse sets and the cache
    for c in [0, 1, cap] do
      let r := (Util.SparseSet.new 3).resize c
      tl := tl.modify 20 (·.add (setWfB r c && (membersB r).isEmpty) s!"{what0} resize {c}")
    for k in [0, 1, 2, cap] do
      let s := setOf cap (ids.take k)
      let r := s.clear
      tl := tl.modify 19 (·.add (setWfB s cap && setWfB r cap && (membersB r).isEmpty) s!"{what0} clear {k}")
    tl := tl.modify 21 (·.add (cacheWfB nfa vm.createCache) what0)
    let dcurr : PikeVM.ActiveStates := { vm.createCache.curr with set := setOf cap ids }
    let dnext : PikeVM.ActiveStates := { vm.createCache.next with set := setOf cap (ids.take 1) }
    let dirty : PikeVM.Cache := { stack := #[7, 8, 9], curr := dcurr, next := dnext }
    let cs := dirty.setupSearch 0
    tl := tl.modify 22 (·.add (cacheWfB nfa cs && (membersB cs.curr.set).isEmpty && (membersB cs.next.set).isEmpty &&
      cs.stack.isEmpty) what0)
    -- the paths
    for hs in [0] do
      for a in ids.take 8 do
        for i in [0:hay.size + 1] do
          let r := reach nfa hay hs a i
          let rp := r.toList
          let eps := epsReachB nfa hay hs i [] a
          let what := s!"{what0} hs={hs} a={a.asUsize} i={i}"
          tl := tl.modify 13 (·.add (rp.all (·.2 ≥ i)) what)
          tl := tl.modify 15 (·.add (eps.all fun x => r.contains (x, i)) what)
          tl := tl.modify 16 (·.add ((eps.all fun x => r.contains (x, i)) &&
            (rp.all fun (b, j) => j != i || eps.contains b)) what)
          tl := tl.modify 17 (·.add (rp.all fun (b, j) => j != i + 1 || eps.any fun q => (byteSuccsB nfa hay i q).any fun y =>
            (epsReachB nfa hay hs (i + 1) [] y).contains b) what)
          tl := tl.modify 18 (·.add ((List.range 3).all fun d => let k := i + d
            rp.all fun (b, j) => j < k || (r.toList.any fun (q, p) => p == k && (reach nfa hay hs q k).contains (b, j))) what)
          tl := tl.modify 14 (·.add ((rp.take 4).all fun (y, j) => (reach nfa hay hs y j).all r.contains) what)
    -- the closure, from seeded `next` sets
    let input0 := createInput t
    if input0.start ≤ input0.end && input0.end ≤ hay.size then
      let sl := nfa.groupInfo.slotLen
      let positions := [input0.start, (input0.start + input0.end) / 2, input0.end]
      for nSlots in [0, sl] do
        let cache0 := vm.createCache.setupSearch nSlots
        let sps := cache0.curr.slotTable.slotsPerState
        for pos in positions do
          for sid in ids.take 12 do
            for seed in [([] : List StateID), ids.filter (·.asUsize % 2 == 0), ids.filter (·.asUsize % 2 == 1), ids,
                [sid], epsSuccsB nfa hay input0.haystackStart pos sid] do
              let st : PikeVM.SearchState :=
                { stack := #[], currSet := cache0.curr.set, currTable := cache0.curr.slotTable.table,
                  nextSet := setOf cap seed, nextTable := cache0.next.slotTable.table, pid := 0, matchSlots := #[] }
              let st' := vm.epsilonClosure input0 pos 0 nSlots sps st sid
              let v0 := membersB st.nextSet
              let v1 := membersB st'.nextSet
              let newL := v1.drop v0.length
              let want := epsReachB nfa hay input0.haystackStart pos v0 sid
              let succsIn (l : List StateID) := l.all fun x => (epsSuccsB nfa hay input0.haystackStart pos x).all l.contains
              let ok := setWfB st'.nextSet cap && st'.stack.isEmpty && membersB st'.currSet == membersB st.currSet &&
                st'.currTable.size == st.currTable.size && st'.nextTable.size == st.nextTable.size &&
                st'.pid == st.pid && v1.take v0.length == v0 && newL.all want.contains && want.all newL.contains &&
                newL.all (fun x => (epsSuccsB nfa hay input0.haystackStart pos x).all v1.contains) &&
                (!succsIn v0 || (succsIn v1 && v1.contains sid))
              tl := tl.modify 6 (·.add ok s!"{what0} pos={pos} sid={sid.asUsize} seed={seed.length} n={nSlots}")
      -- the loop from sets no search left
      let sps := (vm.createCache.setupSearch 0).curr.slotTable.slotsPerState
      let anch := nfa.isAlwaysStartAnchored
      let pre := if anch then none else vm.config.getPrefilter
      for hm in [0, 1] do
        let c0 := vm.createCache.setupSearch 0
        let st : PikeVM.SearchState :=
          { stack := #[], currSet := setOf cap (ids.filter (·.asUsize % 3 == 0)), currTable := c0.curr.slotTable.table,
            nextSet := c0.next.set, nextTable := c0.next.slotTable.table, pid := 0,
            matchSlots := #[] }
        let (_, st') := vm.searchLoop input0 anch false pre nfa.startAnchored 0 sps c0.curr.slotTable.table.size
          input0.start hm 0 st
        tl := tl.modify 7 (·.add (setWfB st'.currSet cap && setWfB st'.nextSet cap) s!"{what0} hm={hm}")
      -- the cache, `searchImp` and its wrappers
      let used := ((vm.searchHalf input0).run vm.createCache).2
      for inp in [input0, { input0 with haystackStart := input0.start }] do
        for anc in [Anchored.no, Anchored.yes, Anchored.pattern (PatternID.newUnchecked 0)] do
          for c in [vm.createCache, used] do
            for slots in [(#[] : Array (Option Nat)), Array.replicate nfa.groupInfo.slotLen none] do
              let inp' := { inp with anchored := anc }
              let r := (vm.searchImp inp' slots).run c
              tl := tl.modify 8 (·.add (cacheWfB nfa r.2)
                s!"{what0} anchored={repr anc} slots={slots.size}")
              if nfa.utf8 == false then
                let a := (vm.searchSlots inp' slots).run c
                tl := tl.modify 10 (·.add (a.1.1 == r.1.1.map (·.pattern) && a.1.2 == r.1.2 && cacheFp a.2 == cacheFp r.2)
                  s!"{what0} slots={slots.size}")
        if input0.anchored == .no && nfa.utf8 == false then
          let g := PGhost.new nfa inp
          let ms := g.ms
          for early in [false, true] do
            let inp' := inp.setEarliest early
            for c in [vm.createCache, used] do
              let r := (vm.searchImp inp' #[]).run c
              let ok := if early then r.1.1.isSome == !ms.isEmpty else halfOk ms r.1.1
              tl := tl.modify 9 (·.add ok s!"{what0} earliest={early} hs={inp.haystackStart}")
              let h := (vm.searchHalf inp').run c
              tl := tl.modify 11 (·.add ((h.1.map fun h => (h.pattern.asUsize, h.offset)) ==
                  (r.1.1.map fun h => (h.pattern.asUsize, h.offset)) && cacheFp h.2 == cacheFp r.2) s!"{what0}")
              let m := (vm.isMatch inp').run c
              let r2 := (vm.searchImp (inp'.setEarliest true) #[]).run c
              tl := tl.modify 12 (·.add (m.1 == r2.1.1.isSome && cacheFp m.2 == cacheFp r2.2) s!"{what0}")
            -- the trace
            tl := pikeTrace vm inp' tl s!"{what0} hs={inp.haystackStart}"
  reportAll pikeChecks tl

end pikeInvDrv

/-! ### P20.17's checks: the lazy DFA's states as thread lists (`Rep` and the statements of P20.17a and after) -/

section dfaRep
open Nfa.Thompson

/-- `Util.Determinize.unitAt` of `LeangrepProofs/RegexAutomata/Util/Determinize.lean`: the same text. -/
def unitAtT (hay : ByteArray) (k : Nat) : Util.Alphabet.Unit :=
  if h : k < hay.size then .u8 hay[k] else .eoi 0

/-- `Util.Determinize.lookAfter` of `LeangrepProofs/RegexAutomata/Util/Determinize.lean`: the same text. -/
def lookAfterT (nfa : NFA) (state : Util.Determinize.State) (unit : Util.Alphabet.Unit) : Hir.LookSet := Id.run do
  let rev := nfa.isReverse
  let lookm := nfa.lookMatcher
  let mut lookHave := state.lookHave
  if unit.isByte '\r'.toUInt8 then
    if !rev || !state.isHalfCrlf then lookHave := lookHave.insert .endCRLF
  else if unit.isByte '\n'.toUInt8 then
    if rev || !state.isHalfCrlf then lookHave := lookHave.insert .endCRLF
  else if unit.isEoi then
    lookHave := lookHave.insert .end |>.insert .endLF |>.insert .endCRLF
  if unit.isByte lookm.getLineTerminator then
    lookHave := lookHave.insert .endLF
  if state.isHalfCrlf
      && ((rev && !unit.isByte '\r'.toUInt8) || (!rev && !unit.isByte '\n'.toUInt8)) then
    lookHave := lookHave.insert .startCRLF
  if state.isFromWord == unit.isWordByte then
    lookHave := lookHave.insert .wordAsciiNegate |>.insert .wordUnicodeNegate
  else
    lookHave := lookHave.insert .wordAscii |>.insert .wordUnicode
  if !unit.isWordByte then
    lookHave := lookHave.insert .wordEndHalfAscii |>.insert .wordEndHalfUnicode
  if state.isFromWord && !unit.isWordByte then
    lookHave := lookHave.insert .wordEndAscii |>.insert .wordEndUnicode
  else if !state.isFromWord && unit.isWordByte then
    lookHave := lookHave.insert .wordStartAscii |>.insert .wordStartUnicode
  return lookHave

/-- `Util.Determinize.recomp` of `LeangrepProofs/RegexAutomata/Util/Determinize.lean`: the same text. -/
def recompT (nfa : NFA) (state : Util.Determinize.State) (unit : Util.Alphabet.Unit) : List StateID :=
  let cap := nfa.states.size
  let set1 := state.iterNfaStateIds.foldl (fun s x => (s.insert x).1) (Util.SparseSet.new cap)
  if state.lookNeed.isEmpty then membersB set1 else
  let lookHave := lookAfterT nfa state unit
  if (lookHave.subtract state.lookHave |>.intersect state.lookNeed).isEmpty then membersB set1
  else membersB
    (set1.iter.foldl (fun (p : Util.Determinize.Stack × Util.SparseSet) id =>
      Util.Determinize.epsilonClosure nfa id lookHave p.1 p.2) ({}, Util.SparseSet.new cap)).2

def isCapSt (nfa : NFA) (q : StateID) : Bool :=
  match nfa.state q with
  | .capture .. => true
  | _ => false

/-- `NFA.prefixState` of `LeangrepProofs/RegexAutomata/Util/Determinize.lean`. -/
def prefixStateT (nfa : NFA) : StateID :=
  match nfa.state nfa.startUnanchored with
  | .binaryUnion _ p => p
  | _ => nfa.startUnanchored

def isPrefixT (nfa : NFA) (q : StateID) : Bool :=
  nfa.startAnchored != nfa.startUnanchored && (q == nfa.startUnanchored || q == prefixStateT nfa)

/-- The states an `NcStep` from `x` reaches. -/
def ncSuccsB (nfa : NFA) (hay : ByteArray) (hs pos : Nat) : Nat → StateID → List StateID
  | 0, _ => []
  | f + 1, x => (epsSuccsB nfa hay hs pos x).flatMap fun y =>
      if isCapSt nfa y then ncSuccsB nfa hay hs pos f y else [y]

/-- `Util.Determinize.behindLook` of `LeangrepProofs/RegexAutomata/Util/Determinize.lean`: the same text. -/
def behindLookT (nfa : NFA) (b : UInt8) : Hir.LookSet :=
  let lookSetAny := nfa.lookSetAny
  let rev := nfa.isReverse
  let h := Hir.LookSet.empty
  let h := if lookSetAny.containsAnchorLine && b == nfa.lookMatcher.getLineTerminator
    then h.insert .startLF else h
  let h := if lookSetAny.containsAnchorCrlf && ((rev && b == '\r'.toUInt8) || (!rev && b == '\n'.toUInt8))
    then h.insert .startCRLF else h
  if lookSetAny.containsWord && !RegexSyntax.isWordByte b
    then h.insert .wordStartHalfAscii |>.insert .wordStartHalfUnicode else h

/-- `NFA.LookSummary` in decidable form. -/
def lookSummaryB (nfa : NFA) : Bool :=
  (List.range nfa.states.size).all fun i => match nfa.states[i]! with
    | .look l _ => nfa.lookSetAny.contains l
    | _ => true

/-- `State.succs` of `LeangrepProofs/RegexAutomata/Nfa/Thompson/Nfa.lean`: the states a state moves to. -/
def succsT : Nfa.Thompson.State → List StateID
  | .byteRange t => [t.next]
  | .sparse s => s.transitions.toList.map (·.next)
  | .look _ next => [next]
  | .union alts => alts.toList
  | .binaryUnion a b => [a, b]
  | .capture next .. => [next]
  | .fail | .match _ => []

/-- `NFA.PrefixShape` in decidable form. -/
def prefixShapeB (nfa : NFA) : Bool :=
  nfa.startAnchored == nfa.startUnanchored ||
    (nfa.state nfa.startUnanchored == .binaryUnion nfa.startAnchored (prefixStateT nfa) &&
     nfa.state (prefixStateT nfa) == .byteRange ⟨0, 255, nfa.startUnanchored⟩ &&
     nfa.startAnchored != prefixStateT nfa && prefixStateT nfa != nfa.startUnanchored &&
     (List.range nfa.states.size).all fun i =>
       let q := StateID.newUnchecked i
       q == nfa.startUnanchored || q == prefixStateT nfa ||
         (succsT (nfa.state q)).all fun n => n != nfa.startUnanchored && n != prefixStateT nfa)

/-- `StateBuilderMatches.Wf` in decidable form. -/
def bmWfB (b : Util.Determinize.StateBuilderMatches) : Bool :=
  let has := Util.Determinize.ReprSlice.hasPatternIds b.bytes
  decide (9 ≤ b.bytes.size) && (has || b.bytes.size == 9) &&
    (!has || (decide (17 ≤ b.bytes.size) && (b.bytes.size - 13) % 4 == 0))

/-- `StateBuilderNFA.Closed` in decidable form. -/
def hdrClosedB (b : Util.Determinize.StateBuilderNFA) : Bool :=
  Util.Determinize.ReprSlice.patternOffsetEnd b.repr == b.repr.size && decide (9 ≤ b.repr.size) &&
    (!Util.Determinize.ReprSlice.hasPatternIds b.repr || decide (13 ≤ b.repr.size))

/-- `State.Ok` in decidable form (the builder is the state's header, re-encoded). -/
def stOkB (nfa : NFA) (S : Util.Determinize.State) : Bool :=
  let ids := S.iterNfaStateIds.toList
  let b0 : Util.Determinize.StateBuilderNFA :=
    { repr := S.bytes.extract 0 (Util.Determinize.ReprSlice.patternOffsetEnd S.bytes), prevNfaStateId := StateID.ZERO }
  hdrClosedB b0 && (ids.foldl Util.Determinize.StateBuilderNFA.addNfaStateId b0).repr.data == S.bytes.data &&
    ids.all (·.asUsize < nfa.states.size) && (let sorted := (ids.map (·.asUsize)).toArray.qsort (· < ·); (List.range (sorted.size - 1)).all fun i => sorted[i]! != sorted[i + 1]!) &&
    ids.all (!isCapSt nfa ·) &&
    Hir.Look.all.all fun l => S.lookNeed.contains l == ids.any fun x => match nfa.state x with
      | .look l' _ => l' == l
      | _ => false

/-- `LookOk` in decidable form. -/
def lookOkB (nfa : NFA) (hay : ByteArray) (hs k : Nat) (S : Util.Determinize.State) : Bool :=
  S.lookNeed.isEmpty ||
    Hir.Look.all.all fun l =>
      !nfa.lookSetAny.contains l ||
        ((lookAfterT nfa S (unitAtT hay k)).contains l == nfa.lookMatcher.matches l hay k hs)

/-- Whether the lazy DFA reads no byte it quits on at `k` (the NFA has a Unicode word look: bytes from 0x80). -/
def asciiAtB (nfa : NFA) (hay : ByteArray) (hs k : Nat) : Bool :=
  !nfa.lookSetAny.containsWordUnicode ||
    ((!(decide (k < hay.size)) || hay[k]! < 0x80) && (!(decide (hs < k)) || hay[k - 1]! < 0x80))

/-- `Rep` field by field, with the ghost of P20.15 (`PGhost`) for the paths: the name of the first field that
fails, or `""`. `th` is the state's thread list, each state with the smallest start that has a path to it. -/
def repB (g : PGhost) (anch : Bool) (k : Nat) (S : Util.Determinize.State) (mat : Option HalfMatch)
    (rs : Option Nat) : String :=
  let nfa := g.nfa
  let input := g.input
  let hay := input.haystack
  let hs := input.haystackStart
  let ids := (recompT nfa S (unitAtT hay k)).filter fun q => !isPrefixT nfa q && !isCapSt nfa q
  let th := ids.map fun q => (q, g.minStart q k)
  let thS := th.filterMap fun (q, s) => s.map (q, ·)
  if !(input.start ≤ k && k ≤ input.end) then "pos_range" else
  if !stOkB nfa S then "ok" else
  if !(anch || mat.isSome || S.iterNfaStateIds.toList.contains (prefixStateT nfa)) then "alive" else
  if thS.length != th.length then "threads:path" else
  if !((thS.zip (thS.drop 1)).all fun (a, b) => a.2 ≤ b.2) then "threads:order" else
  if !(ids.all fun x => (ncSuccsB nfa hay hs k (nfa.states.size + 1) x).all ids.contains) then "closed" else
  if !(match mat with
      | none => rs.isNone
      | some hm => match rs with
        | none => false
        | some r => decide (hm.offset < k) && thS.all (·.2 ≤ r) &&
            ((g.from_[r - input.start]!).any fun (m, e) => e == hm.offset && nfa.state m == .match hm.pattern))
    then "record" else
  if !((List.range' input.start (k + 1 - input.start)).all fun s =>
      (anch && s != input.start) ||
      (g.from_[s - input.start]!).all fun (q, p) =>
        p != k || isCapSt nfa q || !g.useful q k || (thS.any fun (q', s') => q' == q && s' ≤ s) || rs.any (· ≤ s))
    then "covers" else
  if !lookOkB nfa hay hs k S then "look" else
  if !(g.ms.all fun (_, s, e) => !(e < k) || rs.any (· ≤ s)) then "accounted" else
  let L := recompT nfa S (unitAtT hay k)
  if !(nfa.startAnchored == nfa.startUnanchored || !L.contains (prefixStateT nfa) ||
      L.getLast? == some (prefixStateT nfa)) then "prefix_last" else
  if !(nfa.startAnchored == nfa.startUnanchored || !mat.isSome || !L.contains (prefixStateT nfa)) then "noprefix" else ""

/-- The look-arounds that hold at `pos` (the look matcher's own answer). -/
def lookTrueB (nfa : NFA) (hay : ByteArray) (hs pos : Nat) : Hir.LookSet :=
  Hir.Look.all.foldl (fun acc l => if nfa.lookMatcher.matches l hay pos hs then acc.insert l else acc) Hir.LookSet.empty

/-- The states one epsilon step from `q` when the look-arounds `lh` hold (`NFA.EpsStepL`). -/
def epsSuccsL (nfa : NFA) (lh : Hir.LookSet) (q : StateID) : List StateID :=
  match nfa.state q with
  | .look l n => if lh.contains l then [n] else []
  | .union a => a.toList
  | .binaryUnion a b => [a, b]
  | .capture n .. => [n]
  | _ => []

/-- `NFA.EpsReachL` in decidable form: the states a chain of `EpsStepL` steps from `a` reaches, none in `avoid`. -/
def epsReachLB (nfa : NFA) (lh : Hir.LookSet) (avoid : List StateID) (a : StateID) : List StateID :=
  Id.run do
    if avoid.contains a then return []
    let mut seen : List StateID := [a]
    let mut work : List StateID := [a]
    let mut fuel := (nfa.states.size + 1) * (nfa.states.size + 1) + 10
    while fuel > 0 do
      fuel := fuel - 1
      match work with
      | [] => break
      | q :: rest =>
        work := rest
        for y in epsSuccsL nfa lh q do
          if !seen.contains y && !avoid.contains y then
            seen := y :: seen
            work := y :: work
    return seen.reverse

/-! P20.17c3 to P20.17c8 (session 315): the pieces of `next_rep`. Copies of the new definitions of
`LeangrepProofs/RegexAutomata/Util/Determinize.lean` (`headOf`, `tailBuilder`, `nextLoop`, `stepTargets`, `Blocks`)
and of `nextTail`, then the checks. -/

/-- `Util.Determinize.nextTail` of the proof module: the same text. -/
def nextTailT (nfa : NFA) (matchKind : Leangrep.RegexAutomata.MatchKind) (unit : Util.Alphabet.Unit)
    (emptyBuilder : Util.Determinize.StateBuilderEmpty) (set1 set2 : Util.SparseSet) (stack : Util.Determinize.Stack) :
    Util.Determinize.StateBuilderNFA × Util.SparseSets × Util.Determinize.Stack := Id.run do
  let mut set2 := set2
  let mut stack := stack
  let rev := nfa.isReverse
  let lookm := nfa.lookMatcher
  let lookSetAny := nfa.lookSetAny
  let mut builder := emptyBuilder.intoMatches
  if lookSetAny.containsAnchorLine && unit.isByte lookm.getLineTerminator then
    builder := builder.setLookHave (·.insert .startLF)
  if lookSetAny.containsAnchorCrlf
      && ((rev && unit.isByte '\r'.toUInt8) || (!rev && unit.isByte '\n'.toUInt8)) then
    builder := builder.setLookHave (·.insert .startCRLF)
  if lookSetAny.containsWord && !unit.isWordByte then
    builder := builder.setLookHave (·.insert .wordStartHalfAscii |>.insert .wordStartHalfUnicode)
  for nfaId in set1.iter do
    match nfa.state nfaId with
    | .union .. | .binaryUnion .. | .fail | .look .. | .capture .. => pure ()
    | .match pid =>
      builder := builder.addMatchPatternId pid
      if !matchKind.continuePastFirstMatch then break
    | .byteRange trans =>
      if trans.matchesUnit unit then
        let (st, s2) := Util.Determinize.epsilonClosure nfa trans.next builder.lookHave stack set2
        stack := st
        set2 := s2
    | .sparse sparse =>
      if let some nxt := sparse.matchesUnit unit then
        let (st, s2) := Util.Determinize.epsilonClosure nfa nxt builder.lookHave stack set2
        stack := st
        set2 := s2
  if !set2.isEmpty then
    if lookSetAny.containsWord && unit.isWordByte then
      builder := builder.setIsFromWord
    if lookSetAny.containsAnchorCrlf
        && ((rev && unit.isByte '\n'.toUInt8) || (!rev && unit.isByte '\r'.toUInt8)) then
      builder := builder.setIsHalfCrlf
  let builderNfa := Util.Determinize.addNfaStates nfa set2 builder.intoNfa
  return (builderNfa, ⟨set1, set2⟩, stack)

/-- `Util.Determinize.headOf`: the same text. -/
def headOfT (nfa : NFA) (S : Util.Determinize.State) (u : Util.Alphabet.Unit) (A1 A2 : Util.SparseSet) (stack : Util.Determinize.Stack) :
    Util.SparseSet × Util.SparseSet × Util.Determinize.Stack :=
  let set1 := S.iterNfaStateIds.foldl (fun s x => (s.insert x).1) A1
  if S.lookNeed.isEmpty then (set1, A2, stack) else
  let lookHave := lookAfterT nfa S u
  if (lookHave.subtract S.lookHave |>.intersect S.lookNeed).isEmpty then (set1, A2, stack)
  else
    let r := set1.iter.foldl (fun (p : Util.Determinize.Stack × Util.SparseSet) id =>
      Util.Determinize.epsilonClosure nfa id lookHave p.1 p.2) (stack, A2)
    (r.2, set1.clear, r.1)

/-- `Util.Determinize.tailBuilder`: the same text. -/
def tailBuilderT (nfa : NFA) (unit : Util.Alphabet.Unit) (emptyBuilder : Util.Determinize.StateBuilderEmpty) :
    Util.Determinize.StateBuilderMatches := Id.run do
  let rev := nfa.isReverse
  let lookm := nfa.lookMatcher
  let lookSetAny := nfa.lookSetAny
  let mut builder := emptyBuilder.intoMatches
  if lookSetAny.containsAnchorLine && unit.isByte lookm.getLineTerminator then
    builder := builder.setLookHave (·.insert .startLF)
  if lookSetAny.containsAnchorCrlf
      && ((rev && unit.isByte '\r'.toUInt8) || (!rev && unit.isByte '\n'.toUInt8)) then
    builder := builder.setLookHave (·.insert .startCRLF)
  if lookSetAny.containsWord && !unit.isWordByte then
    builder := builder.setLookHave (·.insert .wordStartHalfAscii |>.insert .wordStartHalfUnicode)
  return builder

/-- `Util.Determinize.nextLoop`: the same text. -/
def nextLoopT (nfa : NFA) (matchKind : Leangrep.RegexAutomata.MatchKind) (unit : Util.Alphabet.Unit)
    (set1 : Util.SparseSet) (builder : Util.Determinize.StateBuilderMatches) (stack : Util.Determinize.Stack)
    (set2 : Util.SparseSet) :
    Util.Determinize.StateBuilderMatches × Util.Determinize.Stack × Util.SparseSet := Id.run do
  let mut set2 := set2
  let mut stack := stack
  let mut builder := builder
  for nfaId in set1.iter do
    match nfa.state nfaId with
    | .union .. | .binaryUnion .. | .fail | .look .. | .capture .. => pure ()
    | .match pid =>
      builder := builder.addMatchPatternId pid
      if !matchKind.continuePastFirstMatch then break
    | .byteRange trans =>
      if trans.matchesUnit unit then
        let (st, s2) := Util.Determinize.epsilonClosure nfa trans.next builder.lookHave stack set2
        stack := st
        set2 := s2
    | .sparse sparse =>
      if let some nxt := sparse.matchesUnit unit then
        let (st, s2) := Util.Determinize.epsilonClosure nfa nxt builder.lookHave stack set2
        stack := st
        set2 := s2
  return (builder, stack, set2)

/-- `Util.Determinize.stepTargets`: the same text. -/
def stepTargetsT (nfa : NFA) (unit : Util.Alphabet.Unit) (q : StateID) : List StateID :=
  match nfa.state q with
  | .byteRange trans => if trans.matchesUnit unit then [trans.next] else []
  | .sparse sparse => (sparse.matchesUnit unit).toList
  | _ => []

/-- `Util.Determinize.Blocks` in decidable form: `V` is `V0` followed by one block per root, each the `EpsReachL`
states from the root avoiding the members so far (as a set), the new members' successors being members. -/
def blocksB (nfa : NFA) (lh : Hir.LookSet) (roots : List StateID) (V0 V : List StateID) : Bool := Id.run do
  if V.take V0.length != V0 then return false
  let mut cur := V0
  let mut rest := V.drop V0.length
  for r in roots do
    let want := epsReachLB nfa lh cur r
    let blk := rest.take want.length
    if !(blk.length == want.length && blk.all want.contains && want.all blk.contains) then return false
    let cur' := cur ++ blk
    if !(blk.all fun x => (epsSuccsL nfa lh x).all cur'.contains) then return false
    cur := cur'
    rest := rest.drop want.length
  return rest.isEmpty

def setEqB (a b : Util.SparseSet) : Bool := a.len == b.len && a.dense == b.dense && a.sparse == b.sparse

/-- A set with the members `seed` and junk elsewhere: filled with every state, cleared, then the seed inserted. -/
def dirtyOf (cap : Nat) (seed : List StateID) : Util.SparseSet :=
  seed.foldl (fun s x => (s.insert x).1)
    (setOf cap ((List.range cap).reverse.map StateID.newUnchecked)).clear

/-- A stack with spare capacity and no items. -/
def roomyStack : Util.Determinize.Stack := Util.Determinize.Stack.reserve {} 16

/-! P20.17c9 to P20.17c15 (session 336): the checks of the statements that do not mention `Rep`. -/

/-- `blocks_tag`'s witness: `V` cut into the blocks `blocksB` checks, each new member tagged with its root's tag. -/
def tagBlocksT (nfa : NFA) (lh : Hir.LookSet) (rt : List (StateID × Nat)) (V : List StateID) :
    List (StateID × Nat) := Id.run do
  let mut cur : List StateID := []
  let mut rest := V
  let mut out : List (StateID × Nat) := []
  for (r, τ) in rt do
    let want := epsReachLB nfa lh cur r
    let blk := rest.take want.length
    out := out ++ blk.map (·, τ)
    cur := cur ++ blk
    rest := rest.drop want.length
  return out

/-- `blocks_tag`'s conclusion for the witness `tagBlocksT`, in decidable form. -/
def blocksTagB (nfa : NFA) (lh : Hir.LookSet) (rt : List (StateID × Nat)) (V : List StateID) : Bool :=
  let Vt := tagBlocksT nfa lh rt V
  let reachOf := rt.map fun (r, τ) => (τ, epsReachLB nfa lh [] r)
  Vt.map (·.1) == V && (Vt.zip (Vt.drop 1)).all (fun (a, b) => a.2 ≤ b.2) &&
    Vt.all (fun t => reachOf.any fun (τ, R) => τ == t.2 && R.contains t.1) &&
    V.all (fun x => (epsSuccsL nfa lh x).all V.contains) &&
    (rt.zip reachOf).all (fun (ρ, (_, R)) => R.all fun x => Vt.any fun t => t.1 == x && t.2 ≤ ρ.2)

/-- `recomp_blocks`'s conclusion for the state `S` read with the unit `u`, in decidable form. -/
def recompBlocksB (nfa : NFA) (S : Util.Determinize.State) (u : Util.Alphabet.Unit) : Bool :=
  let R := recompT nfa S u
  let ids := S.iterNfaStateIds.toList
  let la := lookAfterT nfa S u
  let noGrow := (la.subtract S.lookHave |>.intersect S.lookNeed).isEmpty
  R.eraseDups.length == R.length && R.all (·.asUsize < nfa.states.size) && ids.all R.contains &&
    ((R == ids && (S.lookNeed.isEmpty || noGrow)) ||
      (!S.lookNeed.isEmpty && !noGrow && blocksB nfa la ids [] R))

/-- The look-arounds of the NFA's look states. -/
def lookStateLooks (nfa : NFA) : List Hir.Look :=
  (List.range nfa.states.size).filterMap fun i => match nfa.states[i]! with
    | .look l _ => some l
    | _ => none

/-- The binary unions `(sid, a, p)` of the NFA whose second alternative is not an epsilon state. -/
def leafUnions (nfa : NFA) : List (StateID × StateID × StateID) :=
  (List.range nfa.states.size).filterMap fun i =>
    match nfa.states[i]! with
    | .binaryUnion a p => if (nfa.states[p.asUsize]!).isEpsilon then none else some (StateID.newUnchecked i, a, p)
    | _ => none

/-- `nextTail_last`'s conclusion on the new set `W` for the byte `b`: if the loop state is in it, `startUnanchored` is in it and
the members after it end with the loop state and are reached from `startUnanchored` under `behindLook`. -/
def tailLastB (nfa : NFA) (b : UInt8) (W : List StateID) : Bool :=
  let p := prefixStateT nfa
  if !W.contains p then true else
    let X := (W.dropWhile (· != nfa.startUnanchored)).drop 1
    let R := epsReachLB nfa (behindLookT nfa b) [] nfa.startUnanchored
    W.contains nfa.startUnanchored && X.getLast? == some p && X.all R.contains

/-- `epsilonClosure_last`, `prefix_closure`, `epsReachL_sound`, `closureFold_blocks`, `nextTail_last` on one NFA
and one position: the closure of every binary union with a leaf as second alternative from several seed sets and
look sets, and the prefix facts. Tally slots 28, 31, 32, 34, 35, 37. -/
def orderChecks (nfa : NFA) (hay : ByteArray) (hs pos : Nat) (tl : Array Tally) (what : String) : Array Tally := Id.run do
  let mut tl := tl
  let cap := nfa.states.size
  let ids := (List.range cap).map StateID.newUnchecked
  let evens := ids.filter (·.asUsize % 2 == 0)
  let lhM := lookTrueB nfa hay hs pos
  let lhHalf := (Hir.Look.all.zip (Array.range 64)).foldl
    (fun acc (l, i) => if lhM.contains l && i % 2 == 0 then acc.insert l else acc) Hir.LookSet.empty
  let looks := [("none", Hir.LookSet.empty), ("all", Hir.LookSet.full), ("matches", lhM)]
  for (sid, a, p) in (leafUnions nfa).take 6 do
    for seed in [([] : List StateID), evens, ids.take 3] do
      for (nm, lh) in looks do
        let w := s!"{what} sid={sid.asUsize} seed={seed.length} look={nm}"
        -- prefix_closure
        let reach := epsReachLB nfa lh seed sid
        let reachA := epsReachLB nfa lh seed a
        tl := tl.modify 34 (·.add (reach.all fun x => x == sid || x == p || reachA.contains x) w)
        -- epsilonClosure_last: its hypotheses, then its conclusion
        if !seed.contains sid && !seed.contains p && !(epsReachLB nfa lh (seed ++ [sid]) a).contains p then
          let r := Util.Determinize.epsilonClosure nfa sid lh {} (setOf cap seed)
          let M := membersB r.2
          let X := (M.drop (seed.length + 1)).dropLast
          tl := tl.modify 31 (·.add (M.take seed.length == seed && M[seed.length]? == some sid &&
            M.getLast? == some p && M.length ≥ seed.length + 2 &&
            X.all reach.contains) w)
  -- epsReachL_sound: a look set that holds (the look matcher's own, and half of it), from several states
  for lh in [lhM, lhHalf] do
    for avoid in [([] : List StateID), evens] do
      for a in ids.take 3 do
        tl := tl.modify 37 (·.add ((epsReachLB nfa lh avoid a).all (epsReachB nfa hay hs pos avoid a).contains)
          s!"{what} a={a.asUsize} avoid={avoid.length}")
  -- prefix_avoid
  if prefixShapeB nfa && nfa.startAnchored != nfa.startUnanchored then
    for (_, lh) in looks do
      for avoid in [([] : List StateID), evens] do
        for a in ids.take 12 do
          if !isPrefixT nfa a then
            tl := tl.modify 35 (·.add ((epsReachLB nfa lh avoid a).all fun x => !isPrefixT nfa x)
              s!"{what} a={a.asUsize} avoid={avoid.length}")
  -- closureFold_blocks: short arrays of states
  for arr in [ids.take 4, evens.take 4, (ids.reverse.take 4)] do
    for seed in [([] : List StateID)] do
      for (nm, lh) in looks do
        let r := arr.toArray.foldl (fun (p : Util.Determinize.Stack × Util.SparseSet) id =>
          Util.Determinize.epsilonClosure nfa id lh p.1 p.2) ({}, setOf cap seed)
        tl := tl.modify 28 (·.add (blocksB nfa lh arr seed (membersB r.2)) s!"{what} arr={arr.length} seed={seed.length} look={nm}")
  -- nextTail_last: first sets with the prefix loop state last (and a match state earlier), byte units
  if prefixShapeB nfa && nfa.startAnchored != nfa.startUnanchored && !nfa.isReverse then
    let p := prefixStateT nfa
    let rest := ids.filter (· != p)
    let mst := rest.filter (isMatchSt nfa)
    let nomst := rest.filter (!isMatchSt nfa ·)
    for s1l in [nomst ++ [p], nomst.reverse ++ [p], [p], mst ++ rest.take 3 ++ [p], rest.take 3 ++ mst ++ [p]] do
      for b in [97, 10] do
        for s2 in [Util.SparseSet.new cap] do
          let r := nextTailT nfa .leftmostFirst (.u8 b.toUInt8) Util.Determinize.StateBuilderEmpty.new (setOf cap s1l) s2 roomyStack
          tl := tl.modify 32 (·.add (tailLastB nfa b.toUInt8 (membersB r.2.1.set2)) s!"{what} s1={s1l.length} b={b}")
  return tl

/-- `path_not_prefix` on the ghost of a search: no state with a path from the anchored start is a prefix state. -/
def pathChecks (g : PGhost) (tl : Array Tally) (what : String) : Array Tally := Id.run do
  let mut tl := tl
  let nfa := g.nfa
  if prefixShapeB nfa && nfa.startAnchored != nfa.startUnanchored then
    for row in g.from_ do
      tl := tl.modify 36 (·.add (row.all fun (q, _) => !isPrefixT nfa q) what)
  return tl

/-- The transition checks of the new tasks at the state `S` read at `k`: `recomp_blocks` for the unit read and the end of
input, `recomp_last`, and `behindLook_sound` for the byte read. Slots 29, 33, 38. -/
def recompChecks (nfa : NFA) (S : Util.Determinize.State) (hay : ByteArray) (hs k : Nat) (tl : Array Tally)
    (what : String) : Array Tally := Id.run do
  let mut tl := tl
  for u in [unitAtT hay k, Util.Alphabet.Unit.eoi 0] do
    tl := tl.modify 29 (·.add (recompBlocksB nfa S u) what)
    if prefixShapeB nfa && nfa.startAnchored != nfa.startUnanchored then
      let ids := S.iterNfaStateIds.toList
      let p := prefixStateT nfa
      let X := (ids.dropWhile (· != nfa.startUnanchored)).drop 1
      if ids.contains nfa.startUnanchored && X.getLast? == some p &&
          X.all (epsReachLB nfa S.lookHave [] nfa.startUnanchored).contains then
        tl := tl.modify 33 (·.add ((recompT nfa S u).getLast? == some p) what)
  -- `epsStep_agree`: a state with `LookOk` at `k` whose look-arounds do not grow with the unit: the DFA's steps (its own
  -- look facts) are the true ones, for every state it stores. Slot 39.
  if lookSummaryB nfa && lookOkB nfa hay hs k S && S.lookNeed.isEmpty == false &&
      (lookAfterT nfa S (unitAtT hay k) |>.subtract S.lookHave |>.intersect S.lookNeed).isEmpty then
    tl := tl.modify 39 (·.add (S.iterNfaStateIds.toList.all fun x =>
      let a := epsSuccsL nfa S.lookHave x
      let b := epsSuccsB nfa hay hs k x
      a.all b.contains && b.all a.contains) what)
  if k < hay.size && hs ≤ k && (!nfa.lookSetAny.containsWordUnicode || hay[k]! < 0x80) then
    tl := tl.modify 38 (·.add ((lookStateLooks nfa).all fun l => !(behindLookT nfa hay[k]!).contains l ||
      nfa.lookMatcher.matches l hay (k + 1) hs) what)
  return tl

/-- What `nextTail` and `nextLoop` must give on the sets `s1` (any valid one) and `s2` for the unit `u`: checks of
`nextLoop_spec`, `nextTail_state` and `nextTail_blocks`. `b0s` are the builders `nextLoop` starts from (valid
headers), `blocks` says whether `behindLook` applies (a byte, forward NFA). -/
def tailChecks (nfa : NFA) (u : Util.Alphabet.Unit) (b0s : List Util.Determinize.StateBuilderMatches)
    (s1 s2 : Util.SparseSet) (tl : Array Tally) (what : String) : Array Tally := Id.run do
  let mut tl := tl
  let cap := nfa.states.size
  let kind := Leangrep.RegexAutomata.MatchKind.leftmostFirst
  let roots := ((membersB s1).takeWhile fun q => !isMatchSt nfa q).flatMap (stepTargetsT nfa u)
  for b0 in b0s do
    let r := nextLoopT nfa kind u s1 b0 roomyStack s2
    let want := match (membersB s1).find? (isMatchSt nfa) with
      | some m => match nfa.state m with
        | .match pid => b0.addMatchPatternId pid
        | _ => b0
      | none => b0
    tl := tl.modify 24 (·.add (setWfB r.2.2 cap && r.2.1.items.isEmpty && r.1.bytes.data == want.bytes.data &&
      blocksB nfa b0.lookHave roots (membersB s2) (membersB r.2.2)) what)
  let r := nextTailT nfa kind u Util.Determinize.StateBuilderEmpty.new s1 s2 roomyStack
  let st := r.1.toState
  let fm := (membersB s1).find? (isMatchSt nfa)
  tl := tl.modify 25 (·.add (stOkB nfa st && setEqB r.2.1.set1 s1 && setWfB r.2.1.set2 cap && r.2.2.items.isEmpty &&
    st.iterNfaStateIds.toList == (membersB r.2.1.set2).filter (fun q => !isCapSt nfa q) &&
    st.isMatch == fm.isSome &&
    (match fm with
      | some m => match nfa.state m with
        | .match pid => st.matchPattern 0 == pid
        | _ => true
      | none => true)) what)
  if let .u8 b := u then
    if !nfa.isReverse then
      tl := tl.modify 26 (·.add (blocksB nfa (behindLookT nfa b) roots (membersB s2) (membersB r.2.1.set2)) what)
      -- `nextTail_last`: when the first set has the loop state last (or not at all) and the second set is empty
      if prefixShapeB nfa && nfa.startAnchored != nfa.startUnanchored && (membersB s2).isEmpty &&
          (!(membersB s1).contains (prefixStateT nfa) || (membersB s1).getLast? == some (prefixStateT nfa)) then
        tl := tl.modify 32 (·.add (tailLastB nfa b (membersB r.2.1.set2)) what)
      -- `blocks_tag`: tags that do not decrease (one per root pair, and all equal), when the second set was empty
      if (membersB s2).isEmpty && blocksB nfa (behindLookT nfa b) roots [] (membersB r.2.1.set2) then
        for rt in [(roots.zip (List.range roots.length)).map fun (r, i) => (r, i / 2), roots.map (·, 0)] do
          tl := tl.modify 30 (·.add (blocksTagB nfa (behindLookT nfa b) rt (membersB r.2.1.set2)) what)
  return tl

/-- The checks of the new tasks at one transition `S` --`hay[k]`--> `S'` (`S'` is `next`'s result): the head, the
equation `next = nextTail ∘ headOf`, the loop, the tail and the look-around facts at `k + 1`. -/
def transChecks (nfa : NFA) (cache : Hybrid.Cache) (S _S' : Util.Determinize.State) (hay : ByteArray) (hs k : Nat) (tl : Array Tally)
    (what : String) : Array Tally := Id.run do
  let mut tl := tl
  let cap := nfa.states.size
  let kind := Leangrep.RegexAutomata.MatchKind.leftmostFirst
  let E := Util.Determinize.StateBuilderEmpty.new
  tl := recompChecks nfa S hay hs k tl what
  for u in [unitAtT hay k, Util.Alphabet.Unit.eoi 0] do
    let want := recompT nfa S u
    for (A1, A2) in [(cache.sparses.set1.clear, cache.sparses.set2.clear)] do
      let hd := headOfT nfa S u A1 A2 roomyStack
      tl := tl.modify 22 (·.add (setWfB hd.1 cap && setWfB hd.2.1 cap && hd.2.1.len == 0 && hd.2.2.items.isEmpty &&
        membersB hd.1 == want) what)
    let hd := headOfT nfa S u cache.sparses.clear.set1 cache.sparses.clear.set2 {}
    let a := Util.Determinize.next nfa kind cache.sparses {} S u E
    let b := nextTailT nfa kind u E hd.1 hd.2.1 hd.2.2
    tl := tl.modify 23 (·.add (a.1.repr.data == b.1.repr.data && setEqB a.2.1.set1 b.2.1.set1 &&
      setEqB a.2.1.set2 b.2.1.set2 && a.2.2.items == b.2.2.items) what)
    tl := tailChecks nfa u [tailBuilderT nfa u E] hd.1 hd.2.1 tl what
  -- `next_look`: the look-around facts of the state `next` makes, at `k + 1`
  if !nfa.isReverse && asciiAtB nfa hay hs (k + 1) then
    let bS := (Util.Determinize.next nfa kind cache.sparses {} S (unitAtT hay k) E).1.toState
    tl := tl.modify 27 (·.add (lookOkB nfa hay hs (k + 1) bS) what)
  return tl

/-- The per-DFA checks of the new tasks: the congruence of the closure and of the folds, and the loop and the tail on
every builder header and several sets. -/
def partChecks2 (dfa : Hybrid.DFA) (input : Input) (tl : Array Tally) (what : String) : Array Tally := Id.run do
  let mut tl := tl
  let nfa := dfa.nfa
  let cap := nfa.states.size
  let hay := input.haystack
  let hs := input.haystackStart
  let ids := (List.range cap).map StateID.newUnchecked
  let evens := ids.filter (·.asUsize % 2 == 0)
  let idArrs : List (Array StateID) := [#[], ids.toArray, evens.toArray, (ids.reverse.take 20).toArray, (ids ++ ids).toArray]
  tl := orderChecks nfa hay hs input.start tl s!"{what} pos={input.start}"
  for pos in [input.start, input.end] do
    let lhM := lookTrueB nfa hay hs pos
    for sid in ids.take 2 do
      for seed in [([] : List StateID), evens, [sid]] do
        for (nm, lh) in [("none", Hir.LookSet.empty), ("all", Hir.LookSet.full), ("matches", lhM)] do
          let r1 := Util.Determinize.epsilonClosure nfa sid lh {} (setOf cap seed)
          let r2 := Util.Determinize.epsilonClosure nfa sid lh roomyStack (dirtyOf cap seed)
          tl := tl.modify 19 (·.add (membersB r1.2 == membersB r2.2 && setWfB r2.2 cap && r2.1.items.isEmpty)
            s!"{what} pos={pos} sid={sid.asUsize} seed={seed.length} look={nm}")
  for arr in idArrs do
    for seed in [([] : List StateID), ids.take 1] do
      let f := fun (s : Util.SparseSet) => arr.foldl (fun s x => (s.insert x).1) s
      let a := f (setOf cap seed)
      let b := f (dirtyOf cap seed)
      tl := tl.modify 20 (·.add (setWfB a cap && setWfB b cap && membersB a == membersB b) s!"{what} arr={arr.size} seed={seed.length}")
      for (nm, lh) in [("none", Hir.LookSet.empty), ("all", Hir.LookSet.full),
          ("matches", lookTrueB nfa hay hs input.start)] do
        let g := fun (p : Util.Determinize.Stack × Util.SparseSet) =>
          arr.foldl (fun (p : Util.Determinize.Stack × Util.SparseSet) id =>
            Util.Determinize.epsilonClosure nfa id lh p.1 p.2) p
        let r1 := g ({}, setOf cap seed)
        let r2 := g (roomyStack, dirtyOf cap seed)
        tl := tl.modify 21 (·.add (setWfB r1.2 cap && r1.1.items.isEmpty && setWfB r2.2 cap && membersB r1.2 == membersB r2.2)
          s!"{what} arr={arr.size} seed={seed.length} look={nm}")
  -- the loop and the tail on every header and on sets that are not `recomp`
  let e := Util.Determinize.StateBuilderEmpty.new.intoMatches
  let p1 := PatternID.newUnchecked 1
  let b0s : List Util.Determinize.StateBuilderMatches :=
    [e, e.setLookHave (·.insert .startLF), (e.addMatchPatternId p1).setIsFromWord.setLookHave (·.insert .wordStartHalfAscii)]
  let s1v := [setOf cap ids, setOf cap ids.reverse, setOf cap (ids.drop 1 ++ ids.take 1)]
  for u in [Util.Alphabet.Unit.u8 97, .eoi 0] do
    for s1 in s1v do
      for s2 in [(Util.SparseSet.new cap), dirtyOf cap (ids.take 2)] do
        tl := tailChecks nfa u (b0s ++ [tailBuilderT nfa u Util.Determinize.StateBuilderEmpty.new]) s1 s2 tl what
  return tl

/-! P20.17c16 to P20.17c23 (session 371): the checks of the tasks that state `Rep`. The witness `th'` is built the way the
proofs will build it: the tagged roots of the step loop (a stepped thread's targets with its start, the loop state's with
`k + 1`), `tagBlocksT` under `behindLook` (stage 1: `next_stage1`), the same under `lookAfter` from the stage-1 list
without capture states when `recomp` re-closes the state (stage 2: `next_th_grow`), then the filter. -/

/-- `LoopStepped`: an unanchored prefix and its loop state among the states before the first match state. -/
def loopSteppedB (nfa : NFA) (R : List StateID) : Bool :=
  nfa.startAnchored != nfa.startUnanchored && (R.takeWhile fun q => !isMatchSt nfa q).contains (prefixStateT nfa)

/-- The tagged roots of the step loop. -/
def stepRootsT (nfa : NFA) (th : List (StateID × Nat)) (R : List StateID) (b : UInt8) (k1 : Nat) :
    List (StateID × Nat) :=
  (R.takeWhile fun q => !isMatchSt nfa q).flatMap fun q =>
    (stepTargetsT nfa (.u8 b) q).map fun r => (r, ((th.find? (·.1 == q)).map (·.2)).getD k1)

/-- `rsAfter`: the start of the first match thread, else the old one. -/
def rsAfterT (nfa : NFA) (th : List (StateID × Nat)) (rs : Option Nat) : Option Nat :=
  match th.find? (fun t => isMatchSt nfa t.1) with
  | some t => some t.2
  | none => rs

/-- The checks of the tasks P20.17c16 to P20.17c22 at one transition: the state `S` (with `Rep` at `k`: `th`, `mat`, `rs`)
read with the byte `hay[k]`, `nextTail` run on `recomp` as `next` would. The result: (slot, ok) pairs; the slots 40 to 47 are
the checks of `dfaNames`, the slots from 100 count the branches (for the vacuity tallies of `AdvC2p3.lean`). -/
def stepChecks (g : PGhost) (anch : Bool) (k : Nat) (S : Util.Determinize.State) (mat : Option HalfMatch)
    (rs : Option Nat) (th : List (StateID × Nat)) : Array (Nat × Bool) := Id.run do
  let nfa := g.nfa
  let input := g.input
  let hay := input.haystack
  let hs := input.haystackStart
  let cap := nfa.states.size
  let k1 := k + 1
  let mut out : Array (Nat × Bool) := #[]
  if !(k < input.end && k < hay.size) then return out
  let hqB := !nfa.lookSetAny.containsWordUnicode || (hay[k]! < 0x80 && (!(decide (k + 1 < hay.size)) || hay[k + 1]! < 0x80))
  if !hqB then return out
  let b := hay[k]!
  let R := recompT nfa S (unitAtT hay k)
  let ls := loopSteppedB nfa R
  let thB := th.takeWhile fun t => !isMatchSt nfa t.1
  let bl := behindLookT nfa b
  let su := nfa.startUnanchored
  let r := nextTailT nfa .leftmostFirst (.u8 b) Util.Determinize.StateBuilderEmpty.new (setOf cap R)
    (Util.SparseSet.new cap) roomyStack
  let W := membersB r.2.1.set2
  let S2 := r.1.toState
  -- c16: `stepTargets_iff`, for every state
  out := out.push (40, ((List.range cap).all fun i =>
    let q := StateID.newUnchecked i
    let a := stepTargetsT nfa (.u8 b) q
    let c := byteSuccsB nfa hay k q
    a.all c.contains && c.all a.contains))
  -- c17: `next_stage1`
  let rt := stepRootsT nfa th R b k1
  let Wt := tagBlocksT nfa bl rt W
  let ys := (thB.flatMap fun t => byteSuccsB nfa hay k t.1).eraseDups
  let rbl := ys.map fun y => (y, epsReachLB nfa bl [] y)
  let rblOf := fun (y : StateID) => ((rbl.find? (·.1 == y)).map (·.2)).getD (epsReachLB nfa bl [] y)
  let rsu := epsReachLB nfa bl [] su
  let st1 := Wt.map (·.1) == W && (Wt.zip (Wt.drop 1)).all (fun (a, c) => a.2 ≤ c.2) &&
    Wt.all (fun t =>
      (thB.any fun (q, s) => s == t.2 && (byteSuccsB nfa hay k q).any fun y => (rblOf y).contains t.1) ||
      (t.2 == k1 && ls && rsu.contains t.1)) &&
    thB.all (fun (q, s) => (byteSuccsB nfa hay k q).all fun y =>
      (rblOf y).all fun x => Wt.any fun (x', τ) => x' == x && τ ≤ s) &&
    (!ls || rsu.all fun x => Wt.any fun (x', τ) => x' == x && τ ≤ k1)
  out := out.push (41, st1)
  -- the threads of the new state
  let u1 := unitAtT hay k1
  let R1 := recompT nfa S2 u1
  let ids1 := S2.iterNfaStateIds.toList
  let la := lookAfterT nfa S2 u1
  let noGrow := S2.lookNeed.isEmpty || (la.subtract S2.lookHave |>.intersect S2.lookNeed).isEmpty
  let Wnc := Wt.filter fun t => !isCapSt nfa t.1
  let Vt := if noGrow then Wnc else tagBlocksT nfa la Wnc R1
  let th' := Vt.filter fun t => !isPrefixT nfa t.1 && !isCapSt nfa t.1
  let ids' := th'.map (·.1)
  let ys1 := (thB.flatMap fun t => byteSuccsB nfa hay k t.1).eraseDups
  let rtr := ys1.map fun y => (y, epsReachB nfa hay hs k1 [] y)
  let rtrOf := fun (y : StateID) => ((rtr.find? (·.1 == y)).map (·.2)).getD []
  let rsa := epsReachB nfa hay hs k1 [] nfa.startAnchored
  let thOk := (R1.filter fun q => !isPrefixT nfa q && !isCapSt nfa q) == ids' &&
    (!noGrow || R1 == ids1) &&
    ((th'.zip (th'.drop 1)).all fun (a, c) => a.2 ≤ c.2) &&
    th'.all (fun t => input.start ≤ t.2 && t.2 ≤ k1 && g.path t.2 t.1 k1) &&
    ids'.all (fun x => (ncSuccsB nfa hay hs k1 (cap + 1) x).all ids'.contains)
  let stepOk :=
    th'.all (fun t => (thB.any (·.2 == t.2)) || (t.2 == k1 && ls)) &&
    thB.all (fun (q, s) => (byteSuccsB nfa hay k q).all fun y => (rtrOf y).all fun x =>
      isCapSt nfa x || th'.any fun (x', τ) => x' == x && τ ≤ s) &&
    (!ls || rsa.all fun x => isCapSt nfa x || th'.any fun (x', τ) => x' == x && τ ≤ k1)
  out := out.push (if noGrow then 42 else 43, thOk && stepOk)
  -- c20: `next_prefix`
  let mat' := if S2.isMatch then some (HalfMatch.new (S2.matchPattern 0) k) else mat
  let p := prefixStateT nfa
  out := out.push (44, (!(anch == false) || mat'.isSome || ids1.contains p) &&
    (nfa.startAnchored == nfa.startUnanchored || !R1.contains p || R1.getLast? == some p) &&
    (nfa.startAnchored == nfa.startUnanchored || !mat'.isSome || !R1.contains p))
  -- c21: `rsAfter_spec`
  let rs' := rsAfterT nfa th rs
  let sorted := (th.zip (th.drop 1)).all fun (a, c) => a.2 ≤ c.2
  if sorted && (rs.all fun r => th.all (·.2 ≤ r)) then
    out := out.push (45, (rs.all fun r => rs'.any (· ≤ r)) &&
      (th.all fun t => thB.contains t || rs'.any (· ≤ t.2)) &&
      (match (th.find? fun t => isMatchSt nfa t.1).map (·.2) with
        | some r' => thB.all (·.2 ≤ r')
        | none => true))
  -- c21: `next_covers`, c22: `next_record`
  if stepOk then
    out := out.push (46, (List.range' input.start (k1 + 1 - input.start)).all fun s =>
      (anch && s != input.start) ||
      (g.from_[s - input.start]!).all fun (q, p) =>
        p != k1 || isCapSt nfa q || !g.useful q k1 || (th'.any fun (q', s') => q' == q && s' ≤ s) || rs'.any (· ≤ s))
    out := out.push (47, (match mat', rs' with
      | none, none => true
      | some hm, some r => decide (hm.offset < k1) && th'.all (·.2 ≤ r) && input.start ≤ r && hm.offset ≤ input.end &&
          ((g.from_[r - input.start]!).any fun (m, e) => e == hm.offset && nfa.state m == .match hm.pattern)
      | _, _ => false) &&
      (g.ms.all fun (_, s, e) => !(e < k1) || rs'.any (· ≤ s)))
  -- branch counters
  out := out.push (100, !noGrow)
  out := out.push (101, ls)
  out := out.push (102, S2.isMatch && mat.isSome)
  out := out.push (103, anch)
  out := out.push (104, S2.isMatch && nfa.startAnchored != nfa.startUnanchored && R.contains p)
  out := out.push (105, noGrow && !S2.lookNeed.isEmpty)
  out := out.push (106, !th'.isEmpty)
  return out

/-- Add the results of `stepChecks` to the tallies (the slots from 100 on are not tallied here). -/
def addStepRes (tl : Array Tally) (res : Array (Nat × Bool)) (what : String) : Array Tally :=
  res.foldl (fun tl (i, ok) => if i < 100 then tl.modify i (·.add ok what) else tl) tl

/-- One transition in this many of the traced searches runs the checks of P20.17c16 to P20.17c22 (the time of the suite). -/
def stepSample : Nat := 2

/-- Names and floors of the checks of this section.
Each check's name with its floor, so that no name is without one (session 452, the review's finding). -/
def dfaChecks : Array (String × Nat) := #[
  ("Determinize.Rep", 41900), ("Determinize.next_rep", 32300), ("Determinize.epsilonClosure_spec", 408000),
  ("Determinize.epsReachL_iff", 136000), ("Determinize.addNfaStates_spec", 136000),
  ("StateBuilderMatches.intoNfa_closed", 45400), ("Determinize.look_step", 281000),
  ("Determinize.next_flags", 32300), ("compile_lookSummary", 5670), ("compile_prefixShape", 5670),
  ("compile_size", 5670), ("StateBuilderEmpty.new_intoMatches_wf", 5670),
  ("StateBuilderMatches.setIsFromWord_wf", 45400), ("StateBuilderMatches.setIsHalfCrlf_wf", 45400),
  ("StateBuilderMatches.setLookHave_wf", 45400), ("StateBuilderMatches.addMatchPatternId_wf", 136000),
  ("StateBuilderNFA.setLookNeed_closed", 45400), ("StateBuilderNFA.setLookHave_closed", 45400),
  ("hand-built NFAs", 68), ("Determinize.epsilonClosure_congr", 204379), ("Determinize.insertFold_congr", 56791),
  ("Determinize.closureFold_congr", 170373), ("Determinize.headOf_spec", 64603), ("Determinize.next_head", 64603),
  ("Determinize.nextLoop_spec", 337200), ("Determinize.nextTail_state", 132753),
  ("Determinize.nextTail_blocks", 66376), ("Determinize.next_look", 31429),
  ("Determinize.closureFold_blocks", 51111), ("Determinize.recomp_blocks", 64603), ("Determinize.blocks_tag", 98678),
  ("Determinize.epsilonClosure_last", 28178), ("Determinize.nextTail_last", 86440),
  ("Determinize.recomp_last", 33048), ("Determinize.prefix_closure", 66365), ("Determinize.prefix_avoid", 289126),
  ("Determinize.path_not_prefix", 49105), ("Determinize.epsReachL_sound", 68118),
  ("Determinize.behindLook_sound", 41057), ("Determinize.epsStep_agree", 7777),
  ("Determinize.stepTargets_iff", 13341), ("Determinize.next_stage1", 13341), ("Determinize.next_th_same", 12771),
  ("Determinize.next_th_grow", 570), ("Determinize.next_prefix", 13341), ("Determinize.rsAfter_spec", 13341),
  ("Determinize.next_covers", 13341), ("Determinize.next_record", 13341)]
def dfaNames : Array String := dfaChecks.map (·.1)

/-- The forward lazy DFA run by hand (no prefilter, one transition at a time with the real `nextState`), a
`Rep` check at every position, and the transition checked against `Determinize.next` run directly. -/
def dfaRepTrace (dfa : Hybrid.DFA) (input : Input) (tl : Array Tally) (what : String) : Array Tally := Id.run do
  let mut tl := tl
  let nfa := dfa.nfa
  let g := PGhost.new nfa input
  let anch := nfa.isAlwaysStartAnchored
  let hay := input.haystack
  tl := pathChecks g tl what
  let cache0 := Hybrid.Cache.new dfa
  let (r0, c0) := (dfa.startStateForward input).runOn cache0
  let mut cache := c0
  let .ok sid0 := r0 | return tl
  let mut sid := sid0
  let mut mat : Option HalfMatch := none
  let mut rs : Option Nat := none
  let mut k := input.start
  let mut fin := false
  let mut tcount := 0
  while !fin do
    if !asciiAtB nfa hay input.haystackStart k then fin := true; continue
    let S := dfa.getCachedState cache sid
    let e := repB g anch k S mat rs
    tl := tl.modify 0 (·.add (e == "") s!"{what} k={k} {e}")
    tcount := tcount + 1
    if tcount % stepSample == 0 && e == "" && prefixShapeB nfa then
      let thk := ((recompT nfa S (unitAtT hay k)).filter fun q => !isPrefixT nfa q && !isCapSt nfa q).map
        fun q => (q, (g.minStart q k).getD 0)
      tl := addStepRes tl (stepChecks g anch k S mat rs thk) s!"{what} k={k}"
    if k ≥ input.end then fin := true; continue
    let b := hay[k]!
    let (r, c1) := (dfa.nextState sid b).runOn cache
    cache := c1
    let .ok sid' := r | fin := true; continue
    if sid'.isQuit then fin := true; continue
    let S' := dfa.getCachedState cache sid'
    -- the cache's state is what `next` computes
    let (bld, sps, stk) := Util.Determinize.next nfa dfa.config.getMatchKind (Util.SparseSets.new nfa.states.size) {} S
      (unitAtT hay k) Util.Determinize.StateBuilderEmpty.new
    let cap := nfa.states.size
    let bS := bld.toState
    let flagsOk := bS.lookNeed.isEmpty ||
      (bS.isFromWord == (nfa.lookSetAny.containsWord && RegexSyntax.isWordByte b) &&
       bS.isHalfCrlf == (nfa.lookSetAny.containsAnchorCrlf && b == '\r'.toUInt8) &&
       bS.lookHave.bits == (behindLookT nfa b).bits)
    tl := tl.modify 7 (·.add flagsOk s!"{what} k={k}")
    tl := transChecks nfa cache S S' hay input.haystackStart k tl s!"{what} k={k}"
    let same := bld.toState.bytes.data == S'.bytes.data && setWfB sps.set1 cap && setWfB sps.set2 cap && stk.items.isEmpty
    let th := ((recompT nfa S (unitAtT hay k)).filter fun q => !isPrefixT nfa q && !isCapSt nfa q).map fun q => (q, (g.minStart q k).getD 0)
    if sid'.isMatch then
      mat := some (HalfMatch.new (dfa.matchPattern cache sid' 0) k)
      rs := (th.find? fun t => isMatchSt nfa t.1).map (·.2)
    sid := sid'
    k := k + 1
    let e' := if asciiAtB nfa hay input.haystackStart k then repB g anch k S' mat rs else ""
    tl := tl.modify 1 (·.add (same && e' == "") s!"{what} k={k} same={same} {e'}")
  return tl

/-- The checks of P20.17's statements on one lazy DFA: the closure with each look-around set, `addNfaStates`
on each builder. -/
def dfaPartChecks (dfa : Hybrid.DFA) (input : Input) (tl : Array Tally) (what : String) : Array Tally := Id.run do
  let mut tl := tl
  let nfa := dfa.nfa
  let cap := nfa.states.size
  let hay := input.haystack
  let hs := input.haystackStart
  let ids := (List.range cap).map StateID.newUnchecked
  tl := tl.modify 8 (·.add (lookSummaryB nfa) what)
  tl := tl.modify 9 (·.add (prefixShapeB nfa) what)
  tl := tl.modify 10 (·.add (decide (nfa.states.size ≤ StateID.LIMIT)) what)
  for pos in [input.start, input.end] do
    let lhM := lookTrueB nfa hay hs pos
    for sid in ids.take 4 do
      for seed in [([] : List StateID), ids.filter (·.asUsize % 2 == 0), [sid]] do
        for (nm, lh) in [("none", Hir.LookSet.empty), ("all", Hir.LookSet.full), ("matches", lhM)] do
          let s0 := setOf cap seed
          let (stk, s1) := Util.Determinize.epsilonClosure nfa sid lh {} s0
          let v0 := membersB s0
          let v1 := membersB s1
          let newL := v1.drop v0.length
          let want := epsReachLB nfa lh v0 sid
          let ok := setWfB s1 cap && stk.items.isEmpty && v1.take v0.length == v0 &&
            newL.all want.contains && want.all newL.contains &&
            newL.all fun x => (epsSuccsL nfa lh x).all v1.contains
          tl := tl.modify 2 (·.add ok s!"{what} pos={pos} sid={sid.asUsize} seed={seed.length} look={nm}")
          if nm == "matches" then
            tl := tl.modify 3 (·.add (want == epsReachB nfa hay hs pos v0 sid) s!"{what} pos={pos} sid={sid.asUsize} seed={seed.length}")
  -- the builders, then `addNfaStates`
  let e := Util.Determinize.StateBuilderEmpty.new.intoMatches
  let p1 := PatternID.newUnchecked 1
  let builders : List (String × Util.Determinize.StateBuilderMatches) :=
    [("e", e), ("w", e.setIsFromWord), ("h", e.setIsHalfCrlf), ("l", e.setLookHave (·.insert .start)),
     ("p0", e.addMatchPatternId PatternID.ZERO),
     ("p01", (e.addMatchPatternId PatternID.ZERO).addMatchPatternId p1),
     ("p10", (e.addMatchPatternId p1).addMatchPatternId PatternID.ZERO),
     ("p1w", (e.addMatchPatternId p1).setIsFromWord.setLookHave (·.insert .startLF))]
  tl := tl.modify 11 (·.add (bmWfB e) s!"{what}")
  for (nm, b) in builders do
    let bn := b.intoNfa
    let w := s!"{what} builder {nm}"
    tl := tl.modify 12 (·.add (bmWfB b.setIsFromWord) w)
    tl := tl.modify 13 (·.add (bmWfB b.setIsHalfCrlf) w)
    tl := tl.modify 14 (·.add (bmWfB (b.setLookHave (·.insert .start))) w)
    for pid in [0, 1, 2] do
      tl := tl.modify 15 (·.add (bmWfB (b.addMatchPatternId (PatternID.newUnchecked pid))) s!"{w} pid={pid}")
    tl := tl.modify 5 (·.add (bmWfB b && hdrClosedB bn && bn.prevNfaStateId == StateID.ZERO) w)
    let bl := bn.setLookNeed (·.insert .start)
    tl := tl.modify 16 (·.add (hdrClosedB bl && bl.prevNfaStateId == bn.prevNfaStateId) w)
    let bh := bn.setLookHave (·.insert .startLF)
    tl := tl.modify 17 (·.add (hdrClosedB bh && bh.prevNfaStateId == bn.prevNfaStateId) w)
    for seed in [([] : List StateID), ids.filter (·.asUsize % 2 == 0), ids.reverse.take 20] do
      let set := setOf cap seed
      let r := (Util.Determinize.addNfaStates nfa set bn).toState
      let want := (membersB set).filter fun q => !isCapSt nfa q
      let ok := stOkB nfa r && r.iterNfaStateIds.toList == want &&
        r.isMatch == Util.Determinize.ReprSlice.isMatch bn.repr &&
        r.isFromWord == Util.Determinize.ReprSlice.isFromWord bn.repr &&
        r.isHalfCrlf == Util.Determinize.ReprSlice.isHalfCrlf bn.repr &&
        r.matchPatternIds == bn.toState.matchPatternIds &&
        r.lookHave.bits == (if r.lookNeed.isEmpty then (0 : UInt32) else bn.toState.lookHave.bits)
      tl := tl.modify 4 (·.add ok s!"{what} builder {nm} seed={seed.length}")
  return tl

/-- `look_step`, exhaustively: an NFA with every look-around (`pats`), a lazy DFA for it, and every pair of
adjacent bytes: the state reached on the first (and the start states) has `LookOk` at the second. -/
def lookStepChecks (pats : Array String) (ascii : Bool) (lt : UInt8) (tl : Array Tally) : Array Tally := Id.run do
  let mut tl := tl
  let .ok dfa := ((Hybrid.Builder.new.configure { unicodeWordBoundary := some true }).«syntax» { lineTerminator := lt }
      |>.thompson' { lookMatcher := some (({} : LookMatcher).setLineTerminator lt) }).buildMany pats | return tl.modify 6 (·.add false "build")
  let nfa := dfa.nfa
  let top := if ascii then 128 else 256
  for b0 in [0:top] do
    let cache := Hybrid.Cache.new dfa
    let inp1 := Input.new (ByteArray.mk #[b0.toUInt8, 0])
    -- the start state, and the state after `b0`
    let (r0, c0) := (dfa.startStateForward inp1).runOn cache
    let .ok sid0 := r0 | continue
    let S0 := dfa.getCachedState c0 sid0
    let (r1, c1) := (dfa.nextState sid0 b0.toUInt8).runOn c0
    let .ok sid1 := r1 | continue
    if sid1.isQuit then continue
    let B := dfa.getCachedState c1 sid1
    -- a start state with `b0` as the byte before (start 1)
    let inpS := { inp1 with span := ⟨1, 2⟩ }
    let (r2, c2) := (dfa.startStateForward inpS).runOn c1
    let SS := match r2 with | .ok s => some (dfa.getCachedState c2 s) | .error _ => none
    for b1 in [0:top] do
      let hay := ByteArray.mk #[b0.toUInt8, b1.toUInt8]
      tl := tl.modify 6 (·.add (lookOkB nfa hay 0 1 B) s!"next b0={b0} b1={b1}")
      if b1 % 16 == 0 then
        tl := tl.modify 38 (·.add ((lookStateLooks nfa).all fun l => !(behindLookT nfa b0.toUInt8).contains l ||
          nfa.lookMatcher.matches l hay 1 0) s!"behind b0={b0} b1={b1}")
      if let some SS := SS then
        tl := tl.modify 6 (·.add (lookOkB nfa hay 0 1 SS) s!"start-after b0={b0} b1={b1}")
    tl := tl.modify 6 (·.add (lookOkB nfa (ByteArray.mk #[b0.toUInt8]) 0 1 B) s!"eoi b0={b0}")
    tl := tl.modify 6 (·.add (lookOkB nfa (ByteArray.mk #[b0.toUInt8]) 0 0 S0) s!"start b0={b0}")
  return tl

end dfaRep

section dfaDrv
open Nfa.Thompson

/-- A hand-built NFA: the states in order, with the anchored and unanchored starts (the summary fields are those
`NFA.add` keeps). None of them is a compiler's output. -/
def handNfa (sts : List Nfa.Thompson.State) (a u : Nat) : NFA :=
  ((sts.foldl (fun n st => (n.add st).1) (default : NFA)).setStarts (StateID.newUnchecked a)
    (StateID.newUnchecked u) #[StateID.newUnchecked a]).intoNfa

/-- The hand-built NFAs `Rep` is traced on (`NFA.WF`, the summaries and `StartsAnchored` hold, the ones with one start state begin with `\\A`): a loop through a
union, a union that leads to itself, a look state in a cycle, a capture chain, a match that is not last, the prefix
of the compiler written by hand, and a prefix with a look and a capture. -/
def handNfas : List (String × NFA) :=
  let sid := StateID.newUnchecked
  let a := Nfa.Thompson.Transition.mk 97 97
  let st := Nfa.Thompson.State.look .start
  [("union-loop", handNfa [st (sid 1), .binaryUnion (sid 2) (sid 3), .byteRange (a (sid 1)), .match (PatternID.newUnchecked 0)] 0 0),
   ("union-self", handNfa [st (sid 1), .union #[sid 1, sid 2], .match (PatternID.newUnchecked 0)] 0 0),
   ("look-cycle", handNfa [st (sid 1), .look .wordAscii (sid 2), .binaryUnion (sid 1) (sid 3), .byteRange (a (sid 4)),
      .match (PatternID.newUnchecked 0)] 0 0),
   ("capture-chain", handNfa [st (sid 1), .capture (sid 2) (PatternID.newUnchecked 0) ⟨0⟩ ⟨0⟩,
      .capture (sid 3) (PatternID.newUnchecked 0) ⟨1⟩ ⟨1⟩, .byteRange (a (sid 4)), .match (PatternID.newUnchecked 0)] 0 0),
   ("match-first", handNfa [st (sid 1), .binaryUnion (sid 2) (sid 3), .match (PatternID.newUnchecked 0), .byteRange (a (sid 2))] 0 0),
   ("prefix-by-hand", handNfa [.binaryUnion (sid 2) (sid 1), .byteRange ⟨0, 255, sid 0⟩, .byteRange (a (sid 3)),
      .match (PatternID.newUnchecked 0)] 2 0),
   ("match-first", handNfa [.binaryUnion (sid 1) (sid 2), .match (PatternID.newUnchecked 0), .byteRange (a (sid 1))] 0 0),
   ("prefix-look-capture", handNfa [.binaryUnion (sid 2) (sid 1), .byteRange ⟨0, 255, sid 0⟩,
      .capture (sid 3) (PatternID.newUnchecked 0) ⟨0⟩ ⟨0⟩, .look .startLF (sid 4), .union #[sid 5, sid 6],
      .byteRange (a (sid 7)), .look .wordAscii (sid 5), .match (PatternID.newUnchecked 0)] 2 0)]

/-- `Rep` and the transition checks on the hand-built NFAs, on short haystacks over `a`, `b`, `\n` and a space. -/
def handChecks (tl : Array Tally) : Array Tally := Id.run do
  let mut tl := tl
  for (nm, nfa) in handNfas do
    let .ok dfa := Hybrid.Builder.new.buildFromNfa nfa | continue
    for hay in ["", "a", "aa", "ab", "ba", "a a", "\na", "aab", "ba\n"] do
      let inp := Input.new hay.toUTF8
      tl := tl.modify 18 (·.add (nfaWfB nfa) s!"{nm}")
      tl := dfaRepTrace dfa inp tl s!"hand {nm} {repr hay}"
  return tl

/-- The checks of P20.17's statements: the corpus's forward lazy DFAs (the Core strategy's own, which have no
capture states, and one built with `buildFromNfa` from the Core's NFA, which has) traced on every test. -/
def dfaTests (tests : Array RegexTest) : TestM Unit := do
  let mut tl : Array Tally := Array.replicate dfaNames.size {}
  for t in tests do
    if t.matchKind != .leftmostFirst || t.searchKind == .overlapping || t.haystack.size > 8 then continue
    let b := Meta.Regex.builder
      |>.configure { matchKind := .leftmostFirst, utf8Empty := false, lineTerminator := t.lineTerminator, hybrid := true }
      |>.syntax { caseInsensitive := t.caseInsensitive, unicode := t.unicode, utf8 := t.utf8, lineTerminator := t.lineTerminator }
    let .ok re := b.buildMany t.regexes | continue
    let .core core := re.strat | continue
    let input0 := createInput t
    if input0.anchored != .no || !(input0.start ≤ input0.end && input0.end ≤ t.haystack.size) then continue
    let what0 := s!"{t.fullName} {repr t.regexes}"
    let mut dfas : Array (String × Hybrid.DFA) := #[]
    if let some h := core.hybrid then
      dfas := dfas.push ("fwd", h.forward)
      if let .ok d := (Hybrid.Builder.new.configure h.forward.config).buildFromNfa core.nfa then
        dfas := dfas.push ("caps", d)
    for (nm, dfa) in dfas do
      for inp in [input0, { input0 with haystackStart := input0.start }] do
        tl := dfaRepTrace dfa inp tl s!"{what0} {nm} hs={inp.haystackStart}"
      tl := dfaPartChecks dfa input0 tl s!"{what0} {nm}"
      tl := partChecks2 dfa input0 tl s!"{what0} {nm}"
  tl := lookStepChecks #["\\ba|\\B b|\\b{start}c|\\b{end}d|\\b{start-half}e|\\b{end-half}f|(?-u:\\b)g|(?-u:\\B)h|(?-u:\\b{start})i|(?-u:\\b{end})j|(?-u:\\b{start-half})k|(?-u:\\b{end-half})l|(?m:^)m|(?m:$)n|(?mR:^)o|(?mR:$)p|^q|$r|\\Az|\\zy"] true 10 tl
  tl := lookStepChecks #["(?-u:\\b)g|(?-u:\\B)h|(?-u:\\b{start})i|(?-u:\\b{end})j|(?-u:\\b{start-half})k|(?-u:\\b{end-half})l|(?m:^)m|(?m:$)n|(?mR:^)o|(?mR:$)p|^q|$r|\\Az|\\zy"] false 10 tl
  tl := lookStepChecks #["(?-u:\\b)g|(?-u:\\B)h|(?-u:\\b{start})i|(?-u:\\b{end})j|(?-u:\\b{start-half})k|(?-u:\\b{end-half})l|(?m:^)m|(?m:$)n|(?mR:^)o|(?mR:$)p|^q|$r|\\Az|\\zy"] false 13 tl
  tl := handChecks tl
  reportAll dfaChecks tl

end dfaDrv

section dfaCache
open Nfa.Thompson

/-! P20.17e to P20.17g, session 310: the checks of start states, byte classes and the cache, in decidable form. -/

abbrev DSt := Util.Determinize.State

def stEq (a b : DSt) : Bool := a.bytes.data == b.bytes.data

/-- `succState` of `LeangrepProofs/RegexAutomata/Util/Determinize.lean`: the same text. -/
def succStateT (nfa : NFA) (kind : Leangrep.RegexAutomata.MatchKind) (S : DSt) (u : Util.Alphabet.Unit) : DSt :=
  (Util.Determinize.next nfa kind (Util.SparseSets.new nfa.states.size) {} S u
    Util.Determinize.StateBuilderEmpty.new).1.toState

/-- `startOfLB`: the same text. -/
def startOfLBT (nfa : NFA) (lb : Option UInt8) : Util.Start.Start :=
  match lb with
  | none => Util.Start.Start.text
  | some b => (Util.Start.StartByteMap.new nfa.lookMatcher).get b

/-- `startBuilder`: the same text. -/
def startBuilderT (nfa : NFA) (nfaStartId : StateID) (start : Util.Start.Start) (stack : Util.Determinize.Stack)
    (set : Util.SparseSet) :
    Util.Determinize.StateBuilderNFA × Util.Determinize.Stack × Util.SparseSet :=
  let builderMatches := Util.Determinize.setLookbehindFromStart nfa start
    Util.Determinize.StateBuilderEmpty.new.intoMatches
  let (stack, set1) := Util.Determinize.epsilonClosure nfa nfaStartId builderMatches.lookHave stack set.clear
  (Util.Determinize.addNfaStates nfa set1 builderMatches.intoNfa, stack, set1)

/-- `startState0`: the same text. -/
def startState0T (nfa : NFA) (nfaStartId : StateID) (start : Util.Start.Start) : DSt :=
  (startBuilderT nfa nfaStartId start {} (Util.SparseSet.new nfa.states.size)).1.toState

/-- `State.Equiv` in decidable form. -/
def equivB (nfa : NFA) (S T : DSt) : Bool :=
  S.iterNfaStateIds.toList == T.iterNfaStateIds.toList && S.isMatch == T.isMatch &&
    S.matchPatternIds == T.matchPatternIds && S.lookNeed.bits == T.lookNeed.bits &&
    (S.lookNeed.isEmpty ||
      (S.isFromWord == T.isFromWord && S.isHalfCrlf == T.isHalfCrlf &&
        Hir.Look.all.all fun l => !nfa.lookSetAny.contains l || S.lookHave.contains l == T.lookHave.contains l))

/-- `NFA.ByteEquiv` in decidable form. -/
def byteEquivB (nfa : NFA) (a b : UInt8) : Bool :=
  (List.range nfa.states.size).all (fun i => match nfa.states[i]! with
    | .byteRange t => t.matchesByte a == t.matchesByte b
    | .sparse s => s.matchesByte a == s.matchesByte b
    | _ => true) &&
  (!nfa.lookSetAny.containsAnchorLf ||
    (a == nfa.lookMatcher.getLineTerminator) == (b == nfa.lookMatcher.getLineTerminator)) &&
  (!nfa.lookSetAny.containsAnchorCrlf ||
    ((a == '\r'.toUInt8) == (b == '\r'.toUInt8) && (a == '\n'.toUInt8) == (b == '\n'.toUInt8))) &&
  (!nfa.lookSetAny.containsWord || RegexSyntax.isWordByte a == RegexSyntax.isWordByte b)

/-- `NFA.ByteSummary` in decidable form: classes are intervals, so adjacent bytes of one class suffice. -/
def byteSummaryB (nfa : NFA) : Bool :=
  let cl := nfa.byteClassSet.byteClasses
  (List.range 255).all fun a => cl.get a.toUInt8 != cl.get (a + 1).toUInt8 || byteEquivB nfa a.toUInt8 (a + 1).toUInt8

/-- `NFA.PrefixLooks` in decidable form: every look state reached from the unanchored start passing every look. -/
def prefixLooksB (nfa : NFA) : Bool :=
  (epsReachLB nfa Hir.LookSet.full [] nfa.startUnanchored).all fun q => match nfa.state q with
    | .look l _ => nfa.lookSetPrefixAny.contains l
    | _ => true

/-- `Cache.IdOk` in decidable form. -/
def idOkB (dfa : Hybrid.DFA) (c : Hybrid.Cache) (j : Hybrid.LazyStateID) : Bool :=
  decide (j.asUsizeUntagged % dfa.stride = 0) && decide (j.asUsizeUntagged / dfa.stride < c.states.size) &&
  (j.isMatch == (dfa.getCachedState c j).isMatch) &&
  (!j.isUnknown || j == dfa.unknownId) && (!j.isDead || j == dfa.deadId) && (!j.isQuit || j == dfa.quitId) &&
  (!decide (j.asUsizeUntagged / dfa.stride < 3) || j.isUnknown || j.isDead || j.isQuit)

/-- The name of the first clause of `Cache.Ok` that fails, or `""`. -/
def cacheOkB (dfa : Hybrid.DFA) (c : Hybrid.Cache) : String := Id.run do
  let nfa := dfa.nfa
  let n := nfa.states.size
  let stride := dfa.stride
  let alen := dfa.classes.alphabetLen
  let kind := dfa.config.getMatchKind
  let startsLen := Util.Start.Start.len * 2 +
    (if dfa.config.getStartsForEachPattern then Util.Start.Start.len * dfa.patternLen else 0)
  if !(c.trans.size == c.states.size * stride && decide (3 ≤ c.states.size) && decide (alen ≤ stride) &&
      c.starts.size == startsLen) then return "shape"
  let dead := Util.Determinize.State.dead
  if !(stEq c.states[0]! dead && stEq c.states[1]! dead && stEq c.states[2]! dead &&
      (List.range alen).all fun cls => c.trans[cls]! == dfa.unknownId && c.trans[stride + cls]! == dfa.deadId &&
        c.trans[2 * stride + cls]! == dfa.quitId) then return "sentinels"
  if !((List.range c.states.size).all fun i => stOkB nfa c.states[i]!) then return "states_ok"
  if !(c.statesToId.toList.all fun (s, j) => idOkB dfa c j && stEq (dfa.getCachedState c j) s) then return "map_sound"
  if c.statesToId.get? dead != some dfa.deadId then return "dead_mapped"
  for i in [3:c.states.size] do
    for cls in [0:alen] do
      let t := c.trans[i * stride + cls]!
      let ok := t == dfa.unknownId ||
        (t == dfa.quitId && (List.range 256).any fun b => dfa.quitset.contains b.toUInt8 && (dfa.classes.get b.toUInt8).toNat == cls) ||
        (!t.isQuit && idOkB dfa c t && ((List.range 256).any fun b => (dfa.classes.get b.toUInt8).toNat == cls && !dfa.quitset.contains b.toUInt8 &&
            stEq (dfa.getCachedState c t) (succStateT nfa kind c.states[i]! (.u8 b.toUInt8))) ||
          (cls == alen - 1 && stEq (dfa.getCachedState c t) (succStateT nfa kind c.states[i]! (.eoi cls.toUInt16))))
      if !ok then return s!"trans_ok i={i} cls={cls}"
  for i in [3:c.states.size] do
    for b in dfa.quitset.iter do
      if c.trans[i * stride + (dfa.classes.get b).toNat]! != dfa.quitId then return s!"quit_ok i={i} b={b}"
  if !(c.starts.toList.all fun j => j == dfa.unknownId || idOkB dfa c j) then return "starts_ok:valid"
  for i in [0:Util.Start.Start.len] do
    let some st := Util.Start.Start.fromUsize i | return "starts_ok:fromUsize"
    let j := c.starts[i]!
    if !(j == dfa.unknownId || stEq (dfa.getCachedState c j) (startState0T nfa nfa.startUnanchored st)) then return s!"starts_ok:no {i}"
    let j := c.starts[Util.Start.Start.len + i]!
    if !(j == dfa.unknownId || stEq (dfa.getCachedState c j) (startState0T nfa nfa.startAnchored st)) then return s!"starts_ok:yes {i}"
  if !(setWfB c.sparses.set1 n && setWfB c.sparses.set2 n) then return "sparses_ok"
  match c.stateSaver with
  | .toSave _ st => if !stOkB nfa st || stEq st dead then return "saver_ok"
  | _ => pure ()
  if (List.range c.states.size).any fun i => 3 ≤ i && stEq c.states[i]! dead then return "rows_ne_dead"
  for i in [0:c.states.size] do
    for cls in [alen:stride] do
      if c.trans[i * stride + cls]! != dfa.unknownId then return "pad"
  return ""

/-- `Cache.StartTagged` in decidable form, for a decidable `P`. -/
def startTaggedB (dfa : Hybrid.DFA) (c : Hybrid.Cache) (P : DSt → Bool) : Bool :=
  (c.trans.toList.all fun j => !j.isStart || P (dfa.getCachedState c j)) &&
  (c.starts.toList.all fun j => !j.isStart || P (dfa.getCachedState c j)) &&
  (c.statesToId.toList.all fun (s, j) => !j.isStart || P s) &&
  (match c.stateSaver with | .toSave id st => !id.isStart || P st | _ => true)

/-- `P` for the start-tag checks: the state is a start state of some mode and configuration. -/
def isStartStB (dfa : Hybrid.DFA) (S : DSt) : Bool :=
  (List.range Util.Start.Start.len).any fun i => match Util.Start.Start.fromUsize i with
    | some st => stEq S (startState0T dfa.nfa dfa.nfa.startUnanchored st) || stEq S (startState0T dfa.nfa dfa.nfa.startAnchored st)
    | none => false

/-- `Cache.Keeps` for three `P` (none, the start states of both modes, one start state), between a cache and
the one after. -/
def keepsB (dfa : Hybrid.DFA) (c c' : Hybrid.Cache) : Bool :=
  let ps : List (DSt → Bool) := [fun _ => false, isStartStB dfa,
    fun S => stEq S (startState0T dfa.nfa dfa.nfa.startUnanchored Util.Start.Start.text)]
  ps.all fun P => !startTaggedB dfa c P || startTaggedB dfa c' P

/-- `Cache.Pres` and `Cache.Keeps` between a cache and the one after: the name of the first that fails, or `""`. -/
def presB (dfa : Hybrid.DFA) (c c' : Hybrid.Cache) : String :=
  let e := cacheOkB dfa c'
  if e != "" then s!"Ok:{e}"
  else if c'.progress.isSome != c.progress.isSome then "progress"
  else if !keepsB dfa c c' then "keeps"
  else ""

/-- `Cache.Pres` alone: `Cache.Ok` after, and a search in progress exactly when there was one. -/
def presOkB (dfa : Hybrid.DFA) (c c' : Hybrid.Cache) : String :=
  let e := cacheOkB dfa c'
  if e != "" then s!"Ok:{e}"
  else if c'.progress.isSome != c.progress.isSome then "progress"
  else ""

/-- Names of the checks of this section, in the order of the tallies.
Each check's name with its floor, so that no name is without one (session 452, the review's finding). -/
def cacheChecks : Array (String × Nat) := #[
  ("compile_prefixLooks", 5690), ("compile_byteSummary", 5690), ("Determinize.setLookbehindFromStart_wf", 675000),
  ("Determinize.startBuilder_spec", 337000), ("Determinize.start_look", 52300),
  ("Determinize.startBuilder_rep", 26100), ("Determinize.startBuilder_universal", 156000),
  ("Determinize.next_scratch", 38600), ("Determinize.next_eoi", 38600), ("Determinize.next_ok", 38600),
  ("Determinize.next_class", 91700), ("Determinize.rep_equiv", 89500), ("byteClassesFromNfa_refines", 5690),
  ("byteClassesFromNfa_quit", 5690), ("buildFromNfa_quit", 5690), ("buildFromNfa_wf", 5690), ("Cache.new_ok", 14000),
  ("Lazy.tryClearCache_spec", 34700), ("Lazy.addBuilderState_spec", 34700), ("Lazy.cacheNextState_spec", 16300),
  ("DFA.nextState_spec", 29000), ("DFA.nextEoiState_spec", 13900), ("DFA.startState_spec", 28100),
  ("Cache.search_ok", 14000), ("Cache.Ok", 42100)]
def cacheNames : Array String := cacheChecks.map (·.1)

/-- `DFA.Wf` in decidable form. -/
def dfaWfB (dfa : Hybrid.DFA) : Bool :=
  dfa.stride2 == dfa.classes.stride2 && dfa.startMap == Util.Start.StartByteMap.new dfa.nfa.lookMatcher &&
  (match dfa.config.quitSetFromNfa dfa.nfa with | .ok q => q == dfa.quitset | .error _ => false) &&
  dfa.classes.classes.data == (dfa.config.byteClassesFromNfa dfa.nfa dfa.quitset).classes.data &&
  (match Hybrid.minimumLazyStateId dfa.classes with | .ok _ => true | .error _ => false)

/-- Two `Config`s agree on every option (a prefilter only as set or not: it has no equality). -/
def cfgEqB (a b : Hybrid.Config) : Bool :=
  a.matchKind == b.matchKind && a.startsForEachPattern == b.startsForEachPattern && a.byteClasses == b.byteClasses &&
  a.unicodeWordBoundary == b.unicodeWordBoundary && a.quitset == b.quitset &&
  a.specializeStartStates == b.specializeStartStates && a.cacheCapacity == b.cacheCapacity &&
  a.skipCacheCapacityCheck == b.skipCacheCapacityCheck && a.minimumCacheClearCount == b.minimumCacheClearCount &&
  a.minimumBytesPerState == b.minimumBytesPerState && a.pre.isSome == b.pre.isSome &&
  (a.pre.bind id).isSome == (b.pre.bind id).isSome

/-- The builders of `dfaPartChecks`, again: a header with each flag, a look set, and pattern IDs. -/
def matchBuilders : List (String × Util.Determinize.StateBuilderMatches) :=
  let e := Util.Determinize.StateBuilderEmpty.new.intoMatches
  let p1 := PatternID.newUnchecked 1
  [("e", e), ("w", e.setIsFromWord), ("h", e.setIsHalfCrlf), ("l", e.setLookHave (·.insert .start)),
   ("p0", e.addMatchPatternId PatternID.ZERO), ("p01", (e.addMatchPatternId PatternID.ZERO).addMatchPatternId p1),
   ("p10", (e.addMatchPatternId p1).addMatchPatternId PatternID.ZERO),
   ("p1w", (e.addMatchPatternId p1).setIsFromWord.setLookHave (·.insert .startLF))]

/-- Checks 0, 1, 12 to 15: what depends on the DFA (and its NFA) alone. -/
def dfaStaticChecks (dfa : Hybrid.DFA) (tl : Array Tally) (what : String) : Array Tally := Id.run do
  let mut tl := tl
  let nfa := dfa.nfa
  tl := tl.modify 0 (·.add (prefixLooksB nfa) what)
  tl := tl.modify 1 (·.add (byteSummaryB nfa) what)
  let nfaCl := nfa.byteClassSet.byteClasses
  tl := tl.modify 12 (·.add ((List.range 255).all fun a => dfa.classes.get a.toUInt8 != dfa.classes.get (a + 1).toUInt8 ||
    nfaCl.get a.toUInt8 == nfaCl.get (a + 1).toUInt8) what)
  tl := tl.modify 13 (·.add ((List.range 255).all fun a => dfa.classes.get a.toUInt8 != dfa.classes.get (a + 1).toUInt8 ||
    dfa.quitset.contains a.toUInt8 == dfa.quitset.contains (a + 1).toUInt8) what)
  tl := tl.modify 14 (·.add (!nfa.lookSetAny.containsWordUnicode || (List.range' 128 128).all fun b => dfa.quitset.contains b.toUInt8) what)
  let rebuilt := match (Hybrid.Builder.new.configure dfa.config).buildFromNfa nfa with
    | .ok d => d.nfa.states.size == nfa.states.size && cfgEqB d.config dfa.config && dfaWfB d
    | .error _ => false
  tl := tl.modify 15 (·.add (rebuilt && dfaWfB dfa) what)
  return tl

/-- Checks 2 to 6: the start states of `dfa`'s NFA, in both modes, and `Rep` at the start of `input`. -/
def dfaStartChecks (dfa : Hybrid.DFA) (input : Input) (tl : Array Tally) (what : String) : Array Tally := Id.run do
  let mut tl := tl
  let nfa := dfa.nfa
  let cap := nfa.states.size
  let ids := (List.range cap).map StateID.newUnchecked
  let sts := (List.range Util.Start.Start.len).filterMap Util.Start.Start.fromUsize
  for (nm, b) in matchBuilders do
    for st in sts do
      tl := tl.modify 2 (·.add (bmWfB (Util.Determinize.setLookbehindFromStart nfa st b)) s!"{what} {nm} {repr st}")
  for st in sts do
    for nid in [nfa.startUnanchored, nfa.startAnchored] do
      for seed in [([] : List StateID), ids.filter (·.asUsize % 2 == 0)] do
        let (bld, stk, set1) := startBuilderT nfa nid st {} (setOf cap seed)
        tl := tl.modify 3 (·.add (setWfB set1 cap && stk.items.isEmpty && stOkB nfa bld.toState && !bld.toState.isMatch &&
          stEq bld.toState (startState0T nfa nid st)) s!"{what} {repr st} start={nid.asUsize} seed={seed.length}")
  for inp in [input, { input with haystackStart := input.start }] do
    let hay := inp.haystack
    let lb := (Util.Start.Config.fromInputForward inp).lookBehind
    let st := startOfLBT nfa lb
    if asciiAtB nfa hay inp.haystackStart inp.start then
      for nid in [nfa.startUnanchored, nfa.startAnchored] do
        let (bld, _, _) := startBuilderT nfa nid st {} (setOf cap [])
        tl := tl.modify 4 (·.add (lookOkB nfa hay inp.haystackStart inp.start bld.toState) s!"{what} hs={inp.haystackStart} start={nid.asUsize}")
      if inp.anchored == .no then
        let g := PGhost.new nfa inp
        let (bld, _, _) := startBuilderT nfa nfa.startUnanchored st {} (setOf cap [])
        let e := repB g nfa.isAlwaysStartAnchored inp.start bld.toState none none
        tl := tl.modify 5 (·.add (e == "") s!"{what} hs={inp.haystackStart} {e}")
  if nfa.lookSetPrefixAny.isEmpty then
    for st1 in sts do
      for st2 in sts do
        let S1 := startState0T nfa nfa.startUnanchored st1
        tl := tl.modify 6 (·.add (S1.lookNeed.isEmpty && equivB nfa S1 (startState0T nfa nfa.startUnanchored st2))
          s!"{what} {repr st1} {repr st2}")
  return tl

/-- The bytes of the DFA's class of `b` worth trying besides `b`: the neighbours and the class's two ends. -/
def classMates (dfa : Hybrid.DFA) (b : UInt8) : List UInt8 :=
  let cl := dfa.classes.get b
  let inCl (x : Nat) : Bool := x < 256 && dfa.classes.get x.toUInt8 == cl && x.toUInt8 != b
  let lo := (List.range 256).find? fun x => dfa.classes.get x.toUInt8 == cl
  let hi := (List.range 256).reverse.find? fun x => dfa.classes.get x.toUInt8 == cl
  ([b.toNat + 1, b.toNat - 1] ++ lo.toList ++ hi.toList).eraseDups.filter inCl |>.map (·.toUInt8)

/-- Checks 7 to 11: the forward search run by hand (as `dfaRepTrace`), the successor of each state computed with
dirty scratch space, on the end of input, on units of every class, and on the other bytes of the byte's class
(`State.Equiv`, and `Rep` with the equivalent state). -/
def dfaClassTrace (dfa : Hybrid.DFA) (input : Input) (tl : Array Tally) (what : String) : Array Tally := Id.run do
  let mut tl := tl
  let nfa := dfa.nfa
  let kind := dfa.config.getMatchKind
  let g := PGhost.new nfa input
  let anch := nfa.isAlwaysStartAnchored
  let hay := input.haystack
  let cap := nfa.states.size
  let (r0, c0) := (dfa.startStateForward input).runOn (Hybrid.Cache.new dfa)
  let mut cache := c0
  let .ok sid0 := r0 | return tl
  let mut sid := sid0
  let mut mat : Option HalfMatch := none
  let mut rs : Option Nat := none
  let mut k := input.start
  let mut fin := false
  while !fin do
    if k ≥ input.end then fin := true; continue
    if !asciiAtB nfa hay input.haystackStart k then fin := true; continue
    let b := hay[k]!
    let S := dfa.getCachedState cache sid
    let (r, c1) := (dfa.nextState sid b).runOn cache
    cache := c1
    let .ok sid' := r | fin := true; continue
    if sid'.isQuit then fin := true; continue
    let S' := dfa.getCachedState cache sid'
    let u := Util.Alphabet.Unit.u8 b
    let want := succStateT nfa kind S u
    -- `next_scratch`: dirty sets (members left over from another call), the cache's own, and fresh ones
    let (_, dirty, _) := Util.Determinize.next nfa kind (Util.SparseSets.new cap) {} S (.u8 (b + 1))
      Util.Determinize.StateBuilderEmpty.new
    let viaDirty := (Util.Determinize.next nfa kind dirty {} S u Util.Determinize.StateBuilderEmpty.new).1.toState
    let viaCache := (Util.Determinize.next nfa kind cache.sparses {} S u Util.Determinize.StateBuilderEmpty.new).1.toState
    tl := tl.modify 7 (·.add (setWfB dirty.set1 cap && setWfB dirty.set2 cap && stEq viaDirty want && stEq viaCache want) s!"{what} k={k}")
    -- `next_eoi`
    tl := tl.modify 8 (·.add ([1, 7, dfa.classes.eoi.asEoi.getD 0].all fun n => stEq (succStateT nfa kind S (.eoi n)) (succStateT nfa kind S (.eoi 0))) s!"{what} k={k}")
    -- `next_ok`: the byte, the end of input, and (at the first position) a unit of every class
    let units := [u, dfa.classes.eoi] ++ (if k == input.start then (dfa.classes.representatives.toList) else [])
    tl := tl.modify 9 (·.add (units.all fun v => stOkB nfa (succStateT nfa kind S v)) s!"{what} k={k}")
    -- the cache's state is `next` on a unit of the class, equivalent to `next` on the byte
    let th := ((recompT nfa S (unitAtT hay k)).filter fun q => !isPrefixT nfa q && !isCapSt nfa q).map fun q => (q, (g.minStart q k).getD 0)
    let mut mat' := mat
    let mut rs' := rs
    if sid'.isMatch then
      mat' := some (HalfMatch.new (dfa.matchPattern cache sid' 0) k)
      rs' := (th.find? fun t => isMatchSt nfa t.1).map (·.2)
    for b' in classMates dfa b do
      let T := succStateT nfa kind S (.u8 b')
      tl := tl.modify 10 (·.add (byteEquivB nfa b b' && equivB nfa want T) s!"{what} k={k} b={b} b'={b'}")
      if asciiAtB nfa hay input.haystackStart (k + 1) then
        let e := repB g anch (k + 1) T mat' rs'
        tl := tl.modify 11 (·.add (equivB nfa S' T && e == "") s!"{what} k={k} b={b} b'={b'} {e}")
    mat := mat'
    rs := rs'
    sid := sid'
    k := k + 1
  return tl

/-- `DFA.startIdOf`: the same text. -/
def startIdOfT (dfa : Hybrid.DFA) (anchored : Anchored) : StateID :=
  match anchored with
  | .yes => dfa.nfa.startAnchored
  | _ => dfa.nfa.startUnanchored

/-- The state of an ID, when it is a row of the cache. -/
def stOf (dfa : Hybrid.DFA) (c : Hybrid.Cache) (j : Hybrid.LazyStateID) : DSt := dfa.getCachedState c j

/-- The checks 16 to 24, on a cache `c` before an operation and `c'` after, are `presB`; this runs the operations
of `Hybrid/Dfa.lean` by hand on a search of `input`: the start states in both modes, `cacheNextState` on the byte
and `nextState`, `addBuilderState` and `tryClearCache` (with and without a state to save) at every position,
`nextEoiState` at the end, and the search bookkeeping. -/
def dfaCacheTrace (dfa : Hybrid.DFA) (input : Input) (tl : Array Tally) (what : String) : Array Tally := Id.run do
  let mut tl := tl
  let nfa := dfa.nfa
  let kind := dfa.config.getMatchKind
  let hay := input.haystack
  let cache0 := Hybrid.Cache.new dfa
  tl := tl.modify 16 (·.add (cacheOkB dfa cache0 == "" && cache0.progress.isNone && startTaggedB dfa cache0 (fun _ => false)) what)
  -- the bookkeeping
  let cS := ((Hybrid.Cache.searchStart input.start).run cache0).2
  let cU := ((Hybrid.Cache.searchUpdate input.start).run cS).2
  let cF := ((Hybrid.Cache.searchFinish input.start).run cU).2
  tl := tl.modify 23 (·.add (cacheOkB dfa cS == "" && cS.progress.isSome && keepsB dfa cache0 cS &&
    cacheOkB dfa cU == "" && cU.progress.isSome && keepsB dfa cS cU &&
    cacheOkB dfa cF == "" && keepsB dfa cU cF) what)
  -- the start states: unanchored first, then anchored, on one cache
  let mut cache := cache0
  let cfg0 := Util.Start.Config.fromInputForward input
  let mut sid0 : Option Hybrid.LazyStateID := none
  for anchored in [Anchored.no, Anchored.yes] do
    let cfg := cfg0.setAnchored anchored
    let nid := startIdOfT dfa anchored
    let (r, c1) := (dfa.startState cfg).runOn cache
    let Pm : DSt → Bool := fun S => (List.range Util.Start.Start.len).any fun i => match Util.Start.Start.fromUsize i with
      | some st => stEq S (startState0T nfa nid st)
      | none => false
    let okR := match r with
      | .ok j => idOkB dfa c1 j && stEq (stOf dfa c1 j) (startState0T nfa nid (startOfLBT nfa cfg.lookBehind))
      | .error _ => true
    let pres := presOkB dfa cache c1
    tl := tl.modify 22 (·.add (pres == "" && okR && (!startTaggedB dfa cache Pm || startTaggedB dfa c1 Pm)) s!"{what} {repr anchored} {pres}")
    if let .ok j := r then
      if anchored == .no then sid0 := some j
    cache := c1
  -- an anchored search then an unanchored search on one cache (`Cache.Ok` has no start-tag meaning)
  let (_, cA) := (dfa.trySearchFwd { input with anchored := .yes }).runOn cache0
  tl := tl.modify 24 (·.add (cacheOkB dfa cA == "") s!"{what} anchored-primed {cacheOkB dfa cA}")
  let (_, cB) := (dfa.trySearchFwd input).runOn cA
  tl := tl.modify 24 (·.add (cacheOkB dfa cB == "") s!"{what} anchored-primed, then unanchored {cacheOkB dfa cB}")
  let (_, cC) := (dfa.trySearchFwd input).runOn cache0
  tl := tl.modify 24 (·.add (cacheOkB dfa cC == "") s!"{what} unanchored {cacheOkB dfa cC}")
  -- walk the search
  let some sidStart := sid0 | return tl
  cache := (dfa.startState cfg0).runOn cache0 |>.2
  let mut sid := sidStart
  let mut k := input.start
  let mut fin := false
  while !fin do
    if k ≥ input.end then fin := true; continue
    let b := hay[k]!
    let S := stOf dfa cache sid
    let hsid := idOkB dfa cache sid && decide (3 ≤ sid.asUsizeUntagged / dfa.stride)
    if !hsid then
      tl := tl.modify 20 (·.add false s!"{what} k={k} the state ID is not a non-sentinel row")
      fin := true; continue
    let quitB := dfa.quitset.contains b
    -- the three operations that clear or add, at every other position (the cost of `cacheOkB`)
    if (k - input.start) % 2 == 0 then
      -- `tryClearCache_spec`, with a state to save and without
      for withSaver in [false, true] do
        let cS := if withSaver then { cache with stateSaver := .toSave sid S } else cache
        let (r, c2) := (Hybrid.Lazy.tryClearCache dfa).runOn cS
        let pres := presB dfa cS c2
        let saved := match r with
          | .ok _ => match c2.stateSaver with
            | .saved new => !withSaver || (idOkB dfa c2 new && stEq (stOf dfa c2 new) S && new.isStart == sid.isStart)
            | _ => !withSaver
          | .error _ => true
        tl := tl.modify 17 (·.add (pres == "" && saved) s!"{what} k={k} saver={withSaver} {pres}")
      -- `addBuilderState_spec`: the builder `next` makes on the byte, with and without the start tag
      let (bld, _, _) := Util.Determinize.next nfa kind cache.sparses {} S (.u8 b) Util.Determinize.StateBuilderEmpty.new
      for tagStart in [false, true] do
        let idmap : Hybrid.LazyStateID → Hybrid.LazyStateID := if tagStart then (·.toStart) else id
        let (r, c2) := (Hybrid.Lazy.addBuilderState dfa bld idmap).runOn cache
        let bs := bld.toState
        let pres := presB dfa cache c2
        let Pb : DSt → Bool := fun T => stEq T bs
        let okR := match r with
          | .ok j => idOkB dfa c2 j && stEq (stOf dfa c2 j) bs && c2.statesToId.get? bs == some j
          | .error _ => true
        let keeps := tagStart || pres != "keeps"
        let withP := !startTaggedB dfa cache (fun T => Pb T || isStartStB dfa T) || startTaggedB dfa c2 (fun T => Pb T || isStartStB dfa T)
        tl := tl.modify 18 (·.add ((if tagStart then (cacheOkB dfa c2 == "" && c2.progress.isSome == cache.progress.isSome) else pres == "") &&
          okR && keeps && withP && stOkB nfa bs) s!"{what} k={k} tag={tagStart} {pres}")
      -- `cacheNextState_spec`
      if !quitB then
        let (r, c2) := (Hybrid.Lazy.cacheNextState dfa sid (.u8 b)).runOn cache
        let pres := presB dfa cache c2
        let okR := match r with
          | .ok j => idOkB dfa c2 j && stEq (stOf dfa c2 j) (succStateT nfa kind S (.u8 b))
          | .error _ => true
        tl := tl.modify 19 (·.add (pres == "" && okR) s!"{what} k={k} {pres}")
    -- `nextState_spec`
    let (r, c1) := (dfa.nextState sid b).runOn cache
    let pres := presB dfa cache c1
    let okR := match r with
      | .ok j =>
        idOkB dfa c1 j &&
        (!quitB || j.isQuit) &&
        (quitB || (!j.isQuit && !j.isUnknown && (List.range 256).any fun b' =>
          dfa.classes.get b'.toUInt8 == dfa.classes.get b && !dfa.quitset.contains b'.toUInt8 &&
            stEq (stOf dfa c1 j) (succStateT nfa kind S (.u8 b'.toUInt8))))
      | .error _ => true
    tl := tl.modify 20 (·.add (pres == "" && okR) s!"{what} k={k} {pres}")
    cache := c1
    let .ok sid' := r | fin := true; continue
    if sid'.isQuit || sid'.isDead then fin := true; continue
    sid := sid'
    k := k + 1
  -- `nextEoiState_spec`, from the state the walk ended in
  let S := stOf dfa cache sid
  if idOkB dfa cache sid && decide (3 ≤ sid.asUsizeUntagged / dfa.stride) then
    let (r, c1) := (dfa.nextEoiState sid).runOn cache
    let pres := presB dfa cache c1
    let okR := match r with
      | .ok j => idOkB dfa c1 j && stEq (stOf dfa c1 j) (succStateT nfa kind S (.eoi 0))
      | .error _ => true
    tl := tl.modify 21 (·.add (pres == "" && okR) s!"{what} eoi {pres}")
  return tl

end dfaCache

section dfaCacheDrv
open Nfa.Thompson

/-- A lazy DFA with the line terminator `lt` for the patterns (Unicode word boundary heuristic on). -/
def mkDfa (pats : Array String) (lt : UInt8) (cfg : Hybrid.Config := {}) : Option Hybrid.DFA :=
  match ((Hybrid.Builder.new.configure { cfg with unicodeWordBoundary := some true }).«syntax» { lineTerminator := lt }
      |>.thompson' { lookMatcher := some (({} : LookMatcher).setLineTerminator lt) }).buildMany pats with
  | .ok d => some d
  | .error _ => none

/-- Hand-picked patterns (custom line terminators with CRLF looks only, word looks, no looks) with haystacks that
meet the bytes the classes merge. -/
def classCases : List (String × Array String × UInt8 × Hybrid.Config × List String) :=
  let xs := ["xab", "yab", "ab", "xxab", "yyab", "xyab", "yxab", "ax", "ay", "bxab", "x", "yx", "xy"]
  let ls := ["a\na", "a\r\na", "\na\n", "a", "\r\n", "\ra", "a\n", "ab\nb"]
  [("crlf-start-x", #["(?mR:^)ab"], 'x'.toUInt8, {}, xs),
   ("crlf-end-x", #["(?mR:$)a|b"], 'x'.toUInt8, {}, xs),
   ("crlf-both-x", #["(?mR:^)a(?mR:$)|b"], 'x'.toUInt8, {}, xs),
   ("lf-x", #["(?m:^)a(?m:$)"], 'x'.toUInt8, {}, xs),
   ("lf", #["(?m:^)a(?m:$)"], 10, {}, ls),
   ("crlf", #["(?mR:^)a(?mR:$)"], 10, {}, ls),
   ("lf-cr", #["(?m:^)a|b(?m:$)"], 13, {}, ls),
   ("word", #["\\bfoo\\b|(?-u:\\B)x"], 10, {}, ["foo", " foo ", "xfoo", "foox", "x x", "a foo"]),
   ("word-ascii", #["(?-u:\\b{start})a(?-u:\\b{end})|(?-u:\\b{start-half})b"], 10, {}, ["a", " a ", "aa", "b", " b"]),
   ("anchors", #["^a|b$"], 10, {}, ["a", "b", "ab", "ba", "\na"]),
   ("plain", #["a|b|[c-z]+"], 10, {}, ["a", "ab", "xyz", "zz"]),
   ("noclass", #["(?mR:^)ab"], 'x'.toUInt8, { byteClasses := some false }, xs),
   ("multi", #["(?m:^)a", "b(?m:$)", "\\bc"], 10, {}, ls ++ ["c", "bc"])]

def runCacheOne (dfa : Hybrid.DFA) (hay : String) (tl : Array Tally) (what : String) : Array Tally := Id.run do
  let mut tl := tl
  let input0 := Input.new hay.toUTF8
  for inp in [input0, { input0 with haystackStart := 0, span := ⟨input0.haystack.size / 2, input0.haystack.size⟩ }] do
    tl := dfaStartChecks dfa inp tl what
    tl := dfaClassTrace dfa inp tl what
    tl := dfaCacheTrace dfa inp tl what
  return tl

/-- The checks of P20.17e to P20.17g: on the corpus's forward lazy DFAs (the Core strategy's own, and one built with
`buildFromNfa` from the Core's NFA, which has capture states), with a cache that clears at every state and one whose
clear fails (every third test), on the hand-picked patterns of `classCases` and on the hand-built NFAs. -/
def cacheTests (tests : Array RegexTest) : TestM Unit := do
  let mut tl : Array Tally := Array.replicate cacheNames.size {}
  let mut idx := 0
  for t in tests do
    if t.matchKind != .leftmostFirst || t.searchKind == .overlapping || t.haystack.size > 8 then continue
    let b := Meta.Regex.builder
      |>.configure { matchKind := .leftmostFirst, utf8Empty := false, lineTerminator := t.lineTerminator, hybrid := true }
      |>.syntax { caseInsensitive := t.caseInsensitive, unicode := t.unicode, utf8 := t.utf8, lineTerminator := t.lineTerminator }
    let .ok re := b.buildMany t.regexes | continue
    let .core core := re.strat | continue
    let input0 := createInput t
    if input0.anchored != .no || !(input0.start ≤ input0.end && input0.end ≤ t.haystack.size) then continue
    let what0 := s!"{t.fullName} {repr t.regexes}"
    let mut dfas : Array (String × Hybrid.DFA) := #[]
    if let some h := core.hybrid then
      dfas := dfas.push ("fwd", h.forward)
      if let .ok d := (Hybrid.Builder.new.configure h.forward.config).buildFromNfa core.nfa then
        dfas := dfas.push ("caps", d)
      idx := idx + 1
      if idx % 3 == 0 then
        let cfgT := { h.forward.config with cacheCapacity := some 0, skipCacheCapacityCheck := some true }
        if let .ok d := (Hybrid.Builder.new.configure cfgT).buildFromNfa h.forward.nfa then
          dfas := dfas.push ("tiny", d)
        if let .ok d := (Hybrid.Builder.new.configure { cfgT with minimumCacheClearCount := some (some 0) }).buildFromNfa h.forward.nfa then
          dfas := dfas.push ("tinyErr", d)
    for (nm, dfa) in dfas do
      if nm == "fwd" || nm == "caps" then tl := dfaStaticChecks dfa tl s!"{what0} {nm}"
      for inp in (if nm == "tiny" || nm == "tinyErr" then [input0] else [input0, { input0 with haystackStart := input0.start }]) do
        let what := s!"{what0} {nm} hs={inp.haystackStart}"
        tl := dfaStartChecks dfa inp tl what
        tl := dfaClassTrace dfa inp tl what
        tl := dfaCacheTrace dfa inp tl what
  for (nm, pats, lt, cfg, hays) in classCases do
    let some dfa := mkDfa pats lt cfg | tl := tl.modify 0 (·.add false s!"build {nm}"); continue
    tl := dfaStaticChecks dfa tl nm
    let cfgT := { dfa.config with cacheCapacity := some 0, skipCacheCapacityCheck := some true }
    let mut dfas : List (String × Hybrid.DFA) := [("", dfa)]
    if let .ok d := (Hybrid.Builder.new.configure cfgT).buildFromNfa dfa.nfa then dfas := dfas ++ [("tiny", d)]
    if let .ok d := (Hybrid.Builder.new.configure { cfgT with minimumCacheClearCount := some (some 0) }).buildFromNfa dfa.nfa then
      dfas := dfas ++ [("tinyErr", d)]
    for (dn, d) in dfas do
      for hay in hays do
        tl := runCacheOne d hay tl s!"{nm} {dn} {repr hay}"
  for (nm, nfa) in handNfas do
    let .ok dfa := Hybrid.Builder.new.buildFromNfa nfa | continue
    tl := dfaStaticChecks dfa tl nm
    for hay in ["", "a", "aa", "ab", "ba", "a a", "\na", "aab", "ba\n"] do
      tl := runCacheOne dfa hay tl s!"hand {nm} {repr hay}"
  reportAll cacheChecks tl

end dfaCacheDrv

section dfaLoop
open Nfa.Thompson

/-- `DFA.UStart` in decidable form: the state is the start state of the unanchored NFA start in some configuration. -/
def uStartB (dfa : Hybrid.DFA) (S : DSt) : Bool :=
  (List.range Util.Start.Start.len).any fun i => match Util.Start.Start.fromUsize i with
    | some st => stEq S (startState0T dfa.nfa dfa.nfa.startUnanchored st)
    | none => false

/-- `FwdPost` in decidable form against the matches `ms` of the spec. -/
def postB (input : Input) (ms : Array (Nat × Nat × Nat)) (m : Option HalfMatch) : Bool :=
  (input.earliest || halfOk ms m) && (m.isSome == !ms.isEmpty)

/-- `FwdOut`: `Cache.Ok` and every start tag naming an unanchored start state. -/
def outB (dfa : Hybrid.DFA) (c : Hybrid.Cache) : Bool :=
  cacheOkB dfa c == "" && startTaggedB dfa c (uStartB dfa)

/-- `NextRes` in decidable form. -/
def nextResB (dfa : Hybrid.DFA) (c : Hybrid.Cache) (S : DSt) (b : UInt8) (j : Hybrid.LazyStateID) : Bool :=
  let quitB := dfa.quitset.contains b
  idOkB dfa c j && (!quitB || j.isQuit) &&
    (quitB || (!j.isQuit && !j.isUnknown && (List.range 256).any fun b' =>
      dfa.classes.get b'.toUInt8 == dfa.classes.get b && !dfa.quitset.contains b'.toUInt8 &&
        stEq (stOf dfa c j) (succStateT dfa.nfa dfa.config.getMatchKind S (.u8 b'.toUInt8))))

/-- `PrefilterSkips` in decidable form (the first), and whether `find` stays inside the span (the second). -/
def skipsOkB (pre : Util.Prefilter) (input : Input) (starts : List Nat) : Bool × Bool := Id.run do
  let mut ok := true
  let mut inside := true
  for pos in [input.start:input.end + 1] do
    match pre.find input.haystack ⟨pos, input.end⟩ with
    | none => if starts.any (pos ≤ ·) then ok := false
    | some sp =>
      if !(pos ≤ sp.start) then ok := false
      if starts.any fun p => pos ≤ p && p < sp.start then ok := false
      if sp.start > input.end then inside := false
  return (ok, inside)

/-- The floor of `hapre`: 95% of its count, rounded down (session 396). -/
def hapreFloor : Nat := 89

/-- Each check's name with its floor, so that no name is without one (session 452, the review's finding). -/
def loopChecks : Array (String × Nat) := #[
  ("rep_post_dead", 2009), ("rep_post_some", 2868), ("nextState_dead", 1495), ("trans_res", 3198),
  ("step_rep", 4275), ("step_nostart", 4275), ("compile_matchPids", 1501), ("scanFwd_spec", 2177),
  ("prefilter_find_le", 193), ("ustart_fresh", 287), ("jump_none", 169), ("jump_rep", 104), ("final_flag", 5684),
  ("eoiFwd_spec", 1281), ("fwdAfter_spec", 5323), ("fwdLoop_spec", 6807), ("fwd_spec", 2990), ("fwdOut_new", 1501),
  ("findFwdImp_spec", 4503), ("trySearchFwd_inv", 4503), ("ustart_prefix", 2240), ("fwdLoop_spec/dead", 1255),
  ("FwdInv.dead/review", 2), ("step_dead_post", 2281), ("step_match_some", 953), ("step_start_none", 166),
  ("step_start_jump", 67), ("jump_rep_univ", 298), ("entry_jump_rep", 234), ("start_dead_post", 277),
  ("eoiFwd_dead", 8637), ("eoiFwd_spec_tagged", 802)]
def loopNames : Array String := loopChecks.map (·.1)
/-- A-56 (PR-58): the checks 23 to 31 are the lemmas of P20.17n1 to P20.17n4, P20.17o1 and the end of the span; each also counts
its points of the case PR-58 is about (`quit`: the byte at `k + 1` is a quit byte; `start`: the byte at `input.start` is; `end`: the
byte after the span is; `univ`: `jump_rep_univ` where `jump_rep`'s `hq` is false), in the tally `loopNames.size + (i - 23)`, with the
floor `loopQFloors[i - 23]`. -/
def loopQFloors : Array Nat := #[101, 85, 16, 7, 13, 28, 49, 127, 9]
/-- One more point of the case PR-58 is about, for the check `i` of 23 to 31. -/
def addQ (tl : Array Tally) (i : Nat) (q : Bool) : Array Tally :=
  if q then tl.modify (loopNames.size + (i - 23)) (·.add true "") else tl

/-- `FwdInv` without its field `dead`, in decidable form, at `(sid, k, mat)` of the cache `cache` (`repE` is `repB`'s answer, or
`""` at a quit byte; `full`: also `outB`, which `loopTrace` asks at every other position). -/
def invCoreB (dfa : Hybrid.DFA) (anch : Bool) (cache : Hybrid.Cache) (sid : Hybrid.LazyStateID) (mat : Option HalfMatch)
    (repE : String) (full : Bool) : Bool :=
  let S := stOf dfa cache sid
  repE == "" && idOkB dfa cache sid &&
    (decide (3 ≤ sid.asUsizeUntagged / dfa.stride) || sid == dfa.deadId) &&
    (!mat.isSome || !uStartB dfa S) && cache.progress.isSome && (!full || outB dfa cache) &&
    (anch || !mat.isSome || !(S.iterNfaStateIds.toList.contains (prefixStateT dfa.nfa)))

/-- `FwdInv`'s field `dead` (A-56, PR-58): the dead ID means `mat` is already the answer. -/
def invDeadB (dfa : Hybrid.DFA) (input : Input) (ms : Array (Nat × Nat × Nat)) (sid : Hybrid.LazyStateID)
    (mat : Option HalfMatch) : Bool :=
  sid != dfa.deadId || postB input ms mat

/-- `FwdInv` in decidable form (`invCoreB` and `dead`). -/
def invOkB (dfa : Hybrid.DFA) (input : Input) (ms : Array (Nat × Nat × Nat)) (anch : Bool) (cache : Hybrid.Cache)
    (sid : Hybrid.LazyStateID) (mat : Option HalfMatch) (repE : String) (full : Bool) : Bool :=
  invCoreB dfa anch cache sid mat repE full && invDeadB dfa input ms sid mat

/-- `fwdLoop_spec/dead` (A-56, PR-58): the regression check for the review's finding. At every position of the span whose
byte is a quit byte (`input.end` included, when the byte after the span is one), the real `fwdLoop` from the dead ID, with
`mat = none` and with a match recorded, with and without `earliest`, on `cache` (the walk's): when the decidable `FwdInv` holds
(with `dead`, for that input), the cache must be `FwdOut` and the answer `ok m` with `postB`. The review's example makes `FwdInv` false for both records, so a state counts
only if its record is already the answer. -/
def deadChecks (dfa : Hybrid.DFA) (ms : Array (Nat × Nat × Nat)) (input : Input) (cache : Hybrid.Cache)
    (tl : Array Tally) (what : String) : Array Tally := Id.run do
  let mut tl := tl
  let hay := input.haystack
  let anch := dfa.nfa.isAlwaysStartAnchored
  let univ := dfa.nfa.lookSetPrefixAny.isEmpty
  for k in [input.start:input.end + 1] do
    if !(decide (k < hay.size) && dfa.quitset.contains hay[k]!) then continue
    for early in [false, true] do
      let inp := input.setEarliest early
      for mat in [none, some (HalfMatch.new PatternID.ZERO 0)] do
        if !invOkB dfa inp ms anch cache dfa.deadId mat "" true then continue
        let (rl, cl) := (Hybrid.Search.fwdLoop dfa inp dfa.config.getPrefilter early univ k dfa.deadId mat).runOn cache
        tl := tl.modify 21 (·.add (outB dfa cl && (match rl with
          | .ok m => postB inp ms m
          | .error _ => false)) s!"{what} k={k} early={early} mat={repr mat.isSome}")
  return tl

/-- The thread list of a state at `k`, each with its smallest start (as `repB` builds it). -/
def thOf (g : PGhost) (S : DSt) (k : Nat) : List (StateID × Nat) :=
  ((recompT g.nfa S (unitAtT g.input.haystack k)).filter fun q => !isPrefixT g.nfa q && !isCapSt g.nfa q).map
    fun q => (q, (g.minStart q k).getD 0)

/-- The prefilter's jump at a start-tagged state at `k` (`p0 ≤ k ≤ p0 + 1`: `p0` is where `find` starts), as
`fwdAfter` and `findFwdImp` take it: `ustart_fresh`, `jump_none`, `jump_rep` (the new state is the same one when no
look-around can come before the first byte, else the one `prefilterRestart` makes). -/
def jumpChecks (dfa : Hybrid.DFA) (g : PGhost) (ms : Array (Nat × Nat × Nat)) (pre : Util.Prefilter) (p0 k : Nat)
    (S : DSt) (tl : Array Tally) (what : String) : Array Tally := Id.run do
  let mut tl := tl
  let nfa := dfa.nfa
  let input := g.input
  let hay := input.haystack
  let anch := nfa.isAlwaysStartAnchored
  -- A-56, PR-58: the byte at `k` may be a quit byte (`Rep` then says nothing at `k`), and the candidate is checked all the same
  let quitAt := decide (k < hay.size) && dfa.quitset.contains hay[k]!
  let repOk := repB g anch k S none none == ""
  if !repOk && !quitAt then return tl
  if repOk then
    let th := thOf g S k
    tl := tl.modify 9 (·.add (th.all fun t => g.path k t.1 k) s!"{what} k={k}")
  match pre.find hay ⟨p0, input.end⟩ with
  | none => tl := tl.modify 10 (·.add (postB input ms none) s!"{what} p0={p0} k={k}")
  | some span =>
    if k ≤ span.start && span.start ≤ input.end && asciiAtB nfa hay input.haystackStart span.start then
      let st2 := startOfLBT nfa (Util.Start.Config.fromInputForward (input.setStart span.start)).lookBehind
      let S2r := startState0T nfa nfa.startUnanchored st2
      let okSame := !nfa.lookSetPrefixAny.isEmpty || repB g anch span.start S none none == ""
      let okRestart := repB g anch span.start S2r none none == ""
      tl := tl.modify 11 (·.add (okSame && okRestart) s!"{what} p0={p0} k={k} span.start={span.start} {repB g anch span.start S2r none none}")
  return tl

/-- `jump_rep`'s `hq` with its second conjunct asked only when `lookSetPrefixAny` is not empty (the `hq` of `jump_rep_univ`,
`step_start_jump` and `entry_jump_rep`: A-56, PR-58). -/
def asciiUnivB (nfa : NFA) (hay : ByteArray) (hs k : Nat) : Bool :=
  !nfa.lookSetAny.containsWordUnicode ||
    ((!(decide (k < hay.size)) || hay[k]! < 0x80) &&
      (nfa.lookSetPrefixAny.isEmpty || !(decide (hs < k)) || hay[k - 1]! < 0x80))

/-- The conclusion of `jump_rep_univ` (check 27), `step_start_jump` (26) and `entry_jump_rep` (28), at the prefilter's candidate
from `p0` (A-56, PR-58): when it lies in `[lo, input.end]` and meets the weak `hq` (`asciiUnivB`), `Rep` at `span.start` with no
record for each state the loop can go on with (`S` when no look-around can come before the first byte, else the restart
state). `qOfSpan`: the quit count is `jump_rep_univ`'s (the candidate fails `jump_rep`'s `hq`: `asciiAtB`), else `qcond`. -/
def jumpConcl (dfa : Hybrid.DFA) (g : PGhost) (pre : Util.Prefilter) (p0 lo : Nat) (S : DSt) (slot : Nat) (qOfSpan : Bool)
    (qcond : Bool) (tl : Array Tally) (what : String) : Array Tally :=
  let nfa := dfa.nfa
  let input := g.input
  let hay := input.haystack
  let anch := nfa.isAlwaysStartAnchored
  match pre.find hay ⟨p0, input.end⟩ with
  | none => tl
  | some span =>
    if lo ≤ span.start && span.start ≤ input.end && asciiUnivB nfa hay input.haystackStart span.start then
      let st2 := startOfLBT nfa (Util.Start.Config.fromInputForward (input.setStart span.start)).lookBehind
      let S2r := startState0T nfa nfa.startUnanchored st2
      let okSame := !nfa.lookSetPrefixAny.isEmpty || repB g anch span.start S none none == ""
      let okRestart := repB g anch span.start S2r none none == ""
      let tl := tl.modify slot (·.add (okSame && okRestart)
        s!"{what} p0={p0} span.start={span.start} {repB g anch span.start S none none} {repB g anch span.start S2r none none}")
      addQ tl slot (if qOfSpan then !asciiAtB nfa hay input.haystackStart span.start else qcond)
    else tl

/-- `final_flag`'s whole assertion on a successor state `T` (session 452, the review's finding: the check of the byte's class
asked the match bit only): `T` is a match state exactly when the first thread that is a match state exists, and then its first
pattern is that state's pattern. -/
def flagOk (nfa : NFA) (first? : Option (StateID × Nat)) (T : DSt) : Bool :=
  T.isMatch == first?.isSome && (match first? with
    | some t => match nfa.state t.1 with
      | .match pid => (T.matchPattern 0).asUsize == pid.asUsize
      | _ => false
    | none => true)

/-- The sparse sets `a` and `b` hold the same data. -/
def sameSparse (a b : Util.SparseSet) : Bool :=
  a.len == b.len && a.dense.map (·.asUsize) == b.dense.map (·.asUsize) &&
    a.sparse.map (·.asUsize) == b.sparse.map (·.asUsize)

/-- The caches `a` and `b` are the same cache: every field of `Hybrid.Cache` (session 452, the review's finding: `nextState_dead`
promises the whole cache back, and the check compared the table and the number of states). The map `statesToId` is compared by
its size and by the ID of every key of `a`. -/
def sameCache (a b : Hybrid.Cache) : Bool :=
  a.trans == b.trans && a.starts == b.starts && (a.states.map (·.bytes.data)) == (b.states.map (·.bytes.data)) &&
    a.statesToId.size == b.statesToId.size && a.statesToId.toList.all (fun (k, v) => b.statesToId[k]? == some v) &&
    sameSparse a.sparses.set1 b.sparses.set1 && sameSparse a.sparses.set2 b.sparses.set2 &&
    (match a.stateSaver, b.stateSaver with
      | .none, .none => true
      | .toSave i x, .toSave j y => i == j && x.bytes.data == y.bytes.data
      | .saved i, .saved j => i == j
      | _, _ => false) &&
    a.memoryUsageState == b.memoryUsageState && a.clearCount == b.clearCount &&
    a.bytesSearched == b.bytesSearched &&
    (match a.progress, b.progress with
      | none, none => true
      | some p, some q => p.start == q.start && p.pos == q.pos
      | _, _ => false) &&
    a.stackCapacity == b.stackCapacity && a.misses == b.misses

/-- The loop's statements on one search, run by hand a transition at a time (as `dfaRepTrace`), with the real
`fwdLoop`, `fwdAfter`, `eoiFwd`, `scanFwd`, `findFwdImp` and `trySearchFwd` run at every other position from the
state the walk is in. -/
def loopTrace (dfa : Hybrid.DFA) (ms : Array (Nat × Nat × Nat)) (input : Input) (tl : Array Tally) (what : String) :
    Array Tally := Id.run do
  let mut tl := tl
  let nfa := dfa.nfa
  let kind := dfa.config.getMatchKind
  let hay := input.haystack
  let pre := dfa.config.getPrefilter
  let g := PGhost.new nfa input
  let anch := nfa.isAlwaysStartAnchored
  let univ := nfa.lookSetPrefixAny.isEmpty
  let starts := ms.toList.map (·.2.1)
  let (skOk, inside) := match pre with
    | none => (true, true)
    | some p => skipsOkB p input starts
  let claim := skOk && inside
  let cache0 := Hybrid.Cache.new dfa
  tl := tl.modify 17 (·.add (outB dfa cache0) what)
  tl := tl.modify 6 (·.add (g.ms.all fun (pid, _, _) => decide (pid < dfa.patternLen)) what)
  if let some p := pre then
    tl := tl.modify 8 (·.add ((List.range' input.start (input.end + 1 - input.start)).all fun pos =>
      match p.find hay ⟨pos, input.end⟩ with
      | some sp => decide (sp.start ≤ input.end)
      | none => true) what)
  -- the entry points, on a new cache and on one an earlier search used
  if input.start ≤ input.end then
    let cUsed := ((dfa.trySearchFwd (Input.new "ab a\nb".toUTF8)).runOn cache0).2
    for (cn, c) in [("new", cache0), ("used", cUsed)] do
      for early in [false, true] do
        if cn == "used" && early then continue
        let inp := input.setEarliest early
        let (r1, c1) := (Hybrid.Search.findFwdImp dfa input pre early).runOn c
        tl := tl.modify 18 (·.add (outB dfa c1 && (match r1 with
          | .ok m => !claim || postB inp ms m
          | .error _ => true)) s!"{what} {cn} early={early}")
        let (r2, c2) := (dfa.trySearchFwd inp).runOn c
        tl := tl.modify 19 (·.add (outB dfa c2 && (match r2 with
          | .ok m => !claim || postB inp ms m
          | .error _ => true)) s!"{what} {cn} early={early}")
  -- A-56 (PR-58), the entry: the start state of the search is `startState0 …` of the configuration (`startState_spec`), whatever
  -- the byte at `input.start` is (`start_dead_post`, check 29; `entry_jump_rep`, check 28)
  let S0 := startState0T nfa nfa.startUnanchored (startOfLBT nfa (Util.Start.Config.fromInputForward input).lookBehind)
  let qStart := decide (input.start < hay.size) && dfa.quitset.contains hay[input.start]!
  if input.start ≤ input.end then
    if nfaWfB nfa && prefixShapeB nfa && stEq S0 Util.Determinize.State.dead then
      tl := tl.modify 29 (·.add (postB input ms none) what)
      tl := addQ tl 29 qStart
    if let some p := pre then
      if skOk && !anch then
        tl := jumpConcl dfa g p input.start input.start S0 28 false qStart tl s!"{what} entry"
  -- the walk
  let (r0, c0) := (dfa.startStateForward input).runOn cache0
  let .ok sid0 := r0 | return tl
  let mut cache := ((Hybrid.Cache.searchStart input.start).run c0).2
  let mut sid := sid0
  let mut mat : Option HalfMatch := none
  let mut rs : Option Nat := none
  let mut k := input.start
  let mut fin := false
  let (rd, cd) := (dfa.nextState dfa.deadId (hay[input.start]?.getD 0)).runOn cache
  tl := tl.modify 2 (·.add ((match rd with | .ok j => j == dfa.deadId | .error _ => false) && sameCache cd cache) what)
  if let some p := pre then
    if skOk && uStartB dfa (stOf dfa cache sid) then
      tl := jumpChecks dfa g ms p input.start input.start (stOf dfa cache sid) tl s!"{what} first"
      -- `jump_rep_univ` (check 27) at the entry: `Rep` at `input.start` (`hrep`), the weak `hq`
      if repB g anch input.start (stOf dfa cache sid) none none == "" then
        tl := jumpConcl dfa g p input.start input.start (stOf dfa cache sid) 27 true false tl s!"{what} first"
  while !fin do
    let S := stOf dfa cache sid
    let quitHere := decide (k < hay.size) && dfa.quitset.contains hay[k]!
    let heavy := (k - input.start) % 2 == 0
    let repE := if quitHere then "" else repB g anch k S mat rs
    let invOk := invOkB dfa input ms anch cache sid mat repE heavy
    if !invOk then
      tl := tl.modify 4 (·.add false s!"{what} k={k} the invariant is not met: {repE}")
      fin := true; continue
    -- ustart_prefix: an unanchored start state holds the prefix's loop state
    if !anch && uStartB dfa S then
      tl := tl.modify 20 (·.add (S.iterNfaStateIds.toList.contains (prefixStateT nfa)) s!"{what} k={k}")
    -- the exits that need no transition
    if stEq S Util.Determinize.State.dead && repE == "" && !quitHere then
      tl := tl.modify 0 (·.add (postB input ms mat) s!"{what} k={k}")
    if mat.isSome && repE == "" then
      tl := tl.modify 1 (·.add (!ms.isEmpty) s!"{what} k={k}")
    -- final_flag
    if !quitHere && repE == "" then
      let first? := (thOf g S k).find? fun t => isMatchSt nfa t.1
      let T := succStateT nfa kind S (unitAtT hay k)
      let okF := flagOk nfa first? T
      let mates := if k < hay.size then (classMates dfa hay[k]!).filter (fun b' => byteEquivB nfa b' hay[k]!) else []
      let okM := mates.all fun b' => flagOk nfa first? (succStateT nfa kind S (.u8 b'))
      tl := tl.modify 12 (·.add (okF && okM) s!"{what} k={k}")
    -- fwdLoop_spec (and fwd_spec at the start): the real loop from here
    if heavy then
      for early in [false, true] do
        let inp := input.setEarliest early
        let (rl, cl) := (Hybrid.Search.fwdLoop dfa input pre early univ k sid mat).runOn cache
        let okL := outB dfa cl && (match rl with
          | .ok m => !claim || postB inp ms m
          | .error _ => true)
        tl := tl.modify 15 (·.add okL s!"{what} k={k} early={early}")
        if k == input.start then tl := tl.modify 16 (·.add okL s!"{what} early={early}")
    -- `eoiFwd_dead` (check 30, A-56, PR-58): from the dead ID `eoiFwd` leaves the cache and the record as they are (`Cache.Ok`
    -- holds at the heavy positions: `invOk` asked `outB`), for the record of the walk and for another one
    if heavy then
      for m in [mat, if mat.isSome then none else some (HalfMatch.new PatternID.ZERO 0)] do
        let (rdd, cdd) := (Hybrid.Search.eoiFwd dfa input dfa.deadId m).runOn cache
        tl := tl.modify 30 (·.add (sameCache cdd cache && (match rdd with
          | .ok (s, m') => s == dfa.deadId && m'.map (fun h => (h.pattern.asUsize, h.offset)) == m.map (fun h => (h.pattern.asUsize, h.offset))
          | .error _ => false)) s!"{what} k={k}")
        tl := addQ tl 30 (decide (input.end < hay.size) && dfa.quitset.contains hay[input.end]!)
    if k ≥ input.end then
      let (re, ce) := (Hybrid.Search.eoiFwd dfa input sid mat).runOn cache
      let okE := presOkB dfa cache ce == "" && keepsB dfa cache ce && (match re with
        | .ok x => postB input ms x.2
        | .error _ => true)
      tl := tl.modify 13 (·.add okE s!"{what} eoi")
      -- `eoiFwd_spec_tagged` (check 31): the same claim for every ID but the dead one, tagged or not
      if sid != dfa.deadId then
        tl := tl.modify 31 (·.add okE s!"{what} eoi")
        tl := addQ tl 31 (decide (input.end < hay.size) && dfa.quitset.contains hay[input.end]!)
      fin := true; continue
    -- scanFwd_spec
    if !sid.isTagged then
      let r := Hybrid.Search.scanFwd dfa cache hay input.end k sid
      let S1 := stOf dfa cache r.prev
      let q1 := decide (r.pos < hay.size) && dfa.quitset.contains hay[r.pos]!
      let repS := if q1 then "" else repB g anch r.pos S1 mat rs
      let okS := decide (k ≤ r.pos) && decide (r.pos ≤ input.end) && repS == "" &&
        (if !r.stopped then r.pos == input.end && r.next == r.prev
         else decide (r.pos < input.end) && !r.prev.isTagged && r.next.isTagged &&
           (decide (3 ≤ r.prev.asUsizeUntagged / dfa.stride) && idOkB dfa cache r.prev) &&
           (r.next.isUnknown || nextResB dfa cache S1 hay[r.pos]! r.next))
      tl := tl.modify 7 (·.add okS s!"{what} k={k} {repS}")
    let b := hay[k]!
    let (r, c1) := (dfa.nextState sid b).runOn cache
    let .ok j := r | fin := true; continue
    if decide (3 ≤ sid.asUsizeUntagged / dfa.stride) then
      let ent := c1.trans[sid.asUsizeUntagged + (dfa.classes.get b).toNat]!
      tl := tl.modify 3 (·.add (ent.isUnknown || nextResB dfa c1 S b ent) s!"{what} k={k}")
    let nr := nextResB dfa c1 S b j
    let mut mat' := mat
    let mut rs' := rs
    if j.isMatch then
      mat' := some (HalfMatch.new (dfa.matchPattern c1 j 0) k)
      rs' := ((thOf g S k).find? fun t => isMatchSt nfa t.1).map (·.2)
    let S' := stOf dfa c1 j
    let q1 := decide (k + 1 < hay.size) && dfa.quitset.contains hay[k + 1]!
    -- `FwdMid.rep` skips the dead ID (A-56, PR-58)
    let repE' := if quitHere || q1 || j.isQuit || j == dfa.deadId then "" else repB g anch (k + 1) S' mat' rs'
    if !quitHere && !q1 then
      tl := tl.modify 4 (·.add (nr && repE' == "") s!"{what} k={k} {repE'}")
      tl := tl.modify 5 (·.add ((!(j.isMatch || mat.isSome) || !uStartB dfa S') &&
        (anch || !(j.isMatch || mat.isSome) || !(S'.iterNfaStateIds.toList.contains (prefixStateT nfa)))) s!"{what} k={k}")
    -- fwdAfter_spec: the real `fwdAfter` from the state the transition gave
    -- `FwdMid.exits` (A-56, PR-58) before the jump's, which `jumpChecks` checks: the dead exit, the `earliest` match exit and
    -- the start-tagged exit whose prefilter finds no candidate (a prefilter that meets `PrefilterSkips`)
    let exitsOk := j.isQuit ||
      ((j != dfa.deadId || postB input ms mat) && (!j.isMatch || !ms.isEmpty) &&
       (anch || !j.isStart || mat.isSome || !skOk || (match pre with
         | some p => (p.find hay ⟨k, input.end⟩).isSome
         | none => true) || postB input ms none))
    let midOk := nr && idOkB dfa c1 j && !j.isUnknown && repE' == "" && exitsOk &&
      (decide (3 ≤ j.asUsizeUntagged / dfa.stride) || j == dfa.deadId || j == dfa.quitId) &&
      (!(j.isMatch || mat.isSome) || j.isQuit || !uStartB dfa S') && (!heavy || outB dfa c1) &&
      (anch || !(j.isMatch || mat.isSome) || j.isQuit || !(S'.iterNfaStateIds.toList.contains (prefixStateT nfa)))
    if heavy && midOk then
      if h : k < input.end then
        for early in [false, true] do
          let inp := input.setEarliest early
          let (ra, ca) := (Hybrid.Search.fwdAfter dfa input pre early univ k j mat h).runOn c1
          tl := tl.modify 14 (·.add (outB dfa ca && (match ra with
            | .ok m => !claim || postB inp ms m
            | .error _ => true)) s!"{what} k={k} early={early}")
    -- the jump, at a start-tagged state
    if let some p := pre then
      if skOk && j.isStart && mat.isNone && !j.isQuit && repE' == "" then
        tl := jumpChecks dfa g ms p k (k + 1) S' tl s!"{what} k={k}"
    -- A-56 (PR-58): `jump_rep_univ` (check 27) with `Rep` at `k + 1`, a quit byte there included
    if let some p := pre then
      if skOk && j.isStart && mat.isNone && !j.isQuit && uStartB dfa S' && repB g anch (k + 1) S' none none == "" then
        tl := jumpConcl dfa g p k (k + 1) S' 27 true false tl s!"{what} k={k}"
    -- A-56 (PR-58): the step lemmas of P20.17n1 to P20.17n4, from `FwdInv` at `k` (`invOk`) and the transition (`nr`) with no
    -- `Rep` at `k + 1`: the byte at `k + 1` may be a quit byte (`q1`)
    if nr && !quitHere then
      if j == dfa.deadId then
        tl := tl.modify 23 (·.add (postB input ms mat) s!"{what} k={k}")
        tl := addQ tl 23 q1
      if j.isMatch then
        tl := tl.modify 24 (·.add (!ms.isEmpty) s!"{what} k={k}")
        tl := addQ tl 24 q1
      if let some p := pre then
        if skOk && !anch && j.isStart && mat.isNone && uStartB dfa S' then
          match p.find hay ⟨k, input.end⟩ with
          | none =>
            tl := tl.modify 25 (·.add (postB input ms none) s!"{what} k={k}")
            tl := addQ tl 25 q1
          | some _ => tl := jumpConcl dfa g p k (k + 1) S' 26 false q1 tl s!"{what} k={k}"
    if j.isQuit then fin := true; continue
    mat := mat'; rs := rs'
    cache := c1; sid := j; k := k + 1
  return deadChecks dfa ms input cache tl what

/-- The byte-set prefilter that finds the bytes of `bs`. -/
def bytePre (bs : List UInt8) : Util.Prefilter :=
  { pre := .byteSet (ByteArray.mk ((List.range 256).map fun i =>
      if bs.contains i.toUInt8 then (1 : UInt8) else 0).toArray), isFast := true, maxNeedleLen := 1 }

/-- The lazy DFA of `pat` under `cfg` (no UTF-8 mode) and its HIR, for the spec's matches. -/
def loopBuildMany (pats : Array String) (cfg : Hybrid.Config) : Option (Hybrid.DFA × Array Hir) := Id.run do
  let .ok dfa := ((Hybrid.Builder.new.configure cfg).syntax { utf8 := false }
      |>.thompson' { utf8 := some false }).buildMany pats | return none
  let b := Meta.Regex.builder |>.configure { matchKind := .leftmostFirst, utf8Empty := false, hybrid := true }
    |>.syntax { utf8 := false }
  let hirsE : Except String (Array Hir) := pats.mapM fun p => do
    let ast ← (RegexSyntax.Ast.parse b.ast p).mapError (fun _ => "parse")
    (b.hir.build.translate p ast).mapError (fun _ => "translate")
  match hirsE with
  | .ok hirs => return some (dfa, hirs)
  | .error _ => return none

/-- `loopBuildMany` of one pattern. -/
def loopBuild (pat : String) (cfg : Hybrid.Config) : Option (Hybrid.DFA × Array Hir) := loopBuildMany #[pat] cfg

/-- `loopTrace` of one pattern, configuration and input. -/
def loopCase (pat : String) (cfg : Hybrid.Config) (input : Input) (tl : Array Tally) (what : String) : Array Tally :=
  match loopBuild pat cfg with
  | some (dfa, hirs) => loopTrace dfa (specMatches {} hirs input) input tl what
  | none => tl

/-- Session 452, the review's finding on `final_flag`: competing patterns, so that a wrong pattern ID can fail while the match bit
stays true (the winner is the second pattern, or one of two that start together; the corpus has few of these). Every haystack
and every span of it, with and without `earliest`. -/
def loopCompeting (tl : Array Tally) : Array Tally := Id.run do
  let mut tl := tl
  let sets : List (Array String) := [#["b", "a"], #["a", "ab", "b"], #["ab", "a"], #["a|b", "b", "a"], #["\\bz", "z", "a"],
    #["x", "a+", "a"], #["(?i:a)", "b", "a"]]
  for pats in sets do
    let some (dfa, hirs) := loopBuildMany pats {} | continue
    for hay in ["", "a", "b", "ab", "ba", "zab", "aab", "xaa"] do
      let bs := hay.toUTF8
      for (s, e) in [(0, bs.size), (1, bs.size)] do
        if e < s then continue
        for early in [false, true] do
          let input := ((Input.new bs).setSpan ⟨s, e⟩).setEarliest early
          tl := loopTrace dfa (specMatches {} hirs input) input tl s!"competing {repr pats} {repr hay} [{s},{e}) early={early}"
  return tl

/-- Random cases: a pattern (half of them behind `\A`), a haystack and a byte-set prefilter, with every start state
tagged (`specializeStartStates`), so that the prefilter's jump is taken. -/
def loopRandom (n : Nat) (tl : Array Tally) : Array Tally := Id.run do
  let mut tl := tl
  let mut st := 12345
  for _ in [0:n] do
    let (st1, pat0) := genPat st 3
    let (st2, h) := genHay st1
    let (st3, a) := rnd st2 3
    let (st4, m) := rnd st3 64
    st := st4
    let pat := if a == 0 then "\\A(?:" ++ pat0 ++ ")" else pat0
    let bs := [97, 98, 10, 32, 95, 0xC3].zip (List.range 6) |>.filter (fun (_, i) => (m / (2 ^ i)) % 2 == 1) |>.map (·.1)
    let cfg : Hybrid.Config := { pre := some (some (bytePre bs)), specializeStartStates := some true }
    tl := loopCase pat cfg (Input.new h) tl s!"random {repr pat} {repr h.toList} pre={bs}"
  return tl

/-- A-56 (PR-58): random cases with quit bytes. The pattern is `(?:pat)|\bz`, so that the DFA has a Unicode word look and quits
on every byte from 0x80 (the corpus and `loopRandom` have quit bytes nowhere else); haystack and prefilter as `loopRandom`'s. -/
def loopRandomQ (n : Nat) (tl : Array Tally) : Array Tally := Id.run do
  let mut tl := tl
  let mut st := 54321
  for _ in [0:n] do
    let (st1, pat0) := genPat st 3
    let (st2, h) := genHay st1
    let (st3, m) := rnd st2 64
    st := st3
    let pat := s!"(?:{pat0})|\\bz"
    let bs := [97, 98, 10, 32, 95, 0xC3].zip (List.range 6) |>.filter (fun (_, i) => (m / (2 ^ i)) % 2 == 1) |>.map (·.1)
    let cfg : Hybrid.Config := { unicodeWordBoundary := some true, pre := some (some (bytePre bs)), specializeStartStates := some true }
    tl := loopCase pat cfg (Input.new h) tl s!"randomQ {repr pat} {repr h.toList} pre={bs}"
  return tl

/-- A-56 (PR-58): the seeds of `Contract.out` (session 424), each on the whole haystack, without its last byte and without
its first, with and without `earliest`: `a|\bz` on `61 78 79 C3`, on `61 78 C3` (the `earliest` match exit) and on `61 C3` (the
review's example); `\bzz` with the byte-set prefilter `z` on `78 7A 79 C3` (the start-tagged exit), on `78 7A 79 C3 20 7A 7A`
(`jump-loop`) and on `C3 20 7A 7A` (`jump-entry`); `zz\b` on `20 C3 A9 7A 7A` (`jump-univ`). -/
def loopQuitCases (tl : Array Tally) : Array Tally := Id.run do
  let mut tl := tl
  let cfgU : Hybrid.Config := { unicodeWordBoundary := some true }
  let cfgP : Hybrid.Config := { unicodeWordBoundary := some true, pre := some (some (bytePre [0x7A])), specializeStartStates := some true }
  let seeds : List (String × Hybrid.Config × List UInt8) := [
    ("a|\\bz", cfgU, [0x61, 0x78, 0x79, 0xC3]), ("a|\\bz", cfgU, [0x61, 0x78, 0xC3]), ("a|\\bz", cfgU, [0x61, 0xC3]),
    ("\\bzz", cfgP, [0x78, 0x7A, 0x79, 0xC3]), ("\\bzz", cfgP, [0x78, 0x7A, 0x79, 0xC3, 0x20, 0x7A, 0x7A]),
    ("\\bzz", cfgP, [0xC3, 0x20, 0x7A, 0x7A]), ("zz\\b", cfgP, [0x20, 0xC3, 0xA9, 0x7A, 0x7A])]
  for (pat, cfg, bs) in seeds do
    let n := bs.length
    for (s, e) in [(0, n), (0, n - 1), (1, n)] do
      for early in [false, true] do
        let input := ((Input.new ⟨bs.toArray⟩).setSpan ⟨s, e⟩).setEarliest early
        tl := loopCase pat cfg input tl s!"quit {repr pat} {repr bs} [{s},{e}) early={early}"
  return tl

/-- A-56 (PR-58): hand-built always-anchored NFAs with no match state whose start state is the dead ID (`start_dead_post`, check
29). None of the corpus's NFAs has one: a start closure holds a union, look, byte-move, match or `fail` state, which
`startState0` keeps (Rust's `add_nfa_states` records union states too), and leaves out only capture states; so the hand-built
NFAs are cycles of capture states: one that leads to itself, two in a cycle, and each with a
Unicode word look no state reaches (the DFA quits on 0x80 to 0xFF, and the start state is empty when the byte before the span
is no word byte). Every span of five short haystacks with a quit byte (0xC3) in each place, with and without `earliest`; the
spec has no match. -/
def loopDeadHand (tl : Array Tally) : Array Tally := Id.run do
  let mut tl := tl
  let sid := StateID.newUnchecked
  let p0 := PatternID.newUnchecked 0
  let nfas : List (String × NFA) :=
    [("capture-self", handNfa [.capture (sid 0) p0 ⟨0⟩ ⟨0⟩] 0 0),
     ("capture-cycle", handNfa [.capture (sid 1) p0 ⟨0⟩ ⟨0⟩, .capture (sid 0) p0 ⟨1⟩ ⟨1⟩] 0 0),
     ("self-uword", handNfa [.capture (sid 0) p0 ⟨0⟩ ⟨0⟩, .look .wordUnicode (sid 1)] 0 0),
     ("cycle-uword", handNfa [.capture (sid 1) p0 ⟨0⟩ ⟨0⟩, .capture (sid 0) p0 ⟨1⟩ ⟨1⟩, .look .wordUnicode (sid 2)] 0 0)]
  let hays : List (List UInt8) := [[], [0xC3], [0x20, 0xC3, 0x61], [0xC3, 0x20, 0xC3], [0x61, 0xC3, 0x20, 0xC3]]
  for (nm, nfa) in nfas do
    let .ok dfa := (Hybrid.Builder.new.configure { unicodeWordBoundary := some true }).buildFromNfa nfa
      | tl := tl.modify 29 (·.add false s!"build {nm}"); continue
    for bs in hays do
      let n := bs.length
      for s in [0:n + 1] do
        for e in [s:n + 1] do
          for early in [false, true] do
            let input := ((Input.new ⟨bs.toArray⟩).setSpan ⟨s, e⟩).setEarliest early
            tl := loopTrace dfa #[] input tl s!"deadHand {nm} {repr bs} [{s},{e}) early={early}"
  return tl

/-- A-56 (PR-58): random cases for the prefilter's jump over a quit byte: a pattern with a word look and the literal `z`, the
byte-set prefilter `z` with every start state tagged, a haystack over `z`, `x`, a space and the quit bytes 0xC3 and 0xA9, whole
and without its first byte. -/
def loopRandomJ (n : Nat) (tl : Array Tally) : Array Tally := Id.run do
  let mut tl := tl
  let mut st := 98765
  let pats := ["\\bzz", "\\bz", "zz\\b", "\\Bz", "\\bzx"]
  let alpha : Array UInt8 := #[0x7A, 0x7A, 0x78, 0x20, 0xC3, 0xA9]
  let cfgP : Hybrid.Config := { unicodeWordBoundary := some true, pre := some (some (bytePre [0x7A])), specializeStartStates := some true }
  for _ in [0:n] do
    let (st1, pi) := rnd st pats.length
    let (st2, len) := rnd st1 9
    let mut stt := st2
    let mut h : Array UInt8 := #[]
    for _ in [0:len] do
      let (st', i) := rnd stt alpha.size
      stt := st'
      h := h.push alpha[i]!
    st := stt
    for s0 in [0, 1] do
      if s0 ≤ h.size then
        let input := (Input.new ⟨h⟩).setSpan ⟨s0, h.size⟩
        tl := loopCase pats[pi]! cfgP input tl s!"randomJ {repr pats[pi]!} {repr h.toList} start={s0}"
  return tl

/-- `FwdInv.dead/review` (A-56, PR-58): the user's review example, `a|\bz` on `61 C3`, span `[0,1)`, a new cache after
`searchStart 0`: the dead ID at `k = 1` (a quit byte) with `mat = none`, and with a wrong record, meets everything of `FwdInv`
but `dead`, so the decidable `FwdInv` must be false for both (two cases). -/
def deadReview (tl : Array Tally) : Array Tally := Id.run do
  let some (dfa, hirs) := loopBuild "a|\\bz" { unicodeWordBoundary := some true }
    | return tl.modify 22 (·.add false "build")
  let input := (Input.new ⟨#[0x61, 0xC3]⟩).setSpan ⟨0, 1⟩
  let ms := specMatches {} hirs input
  let cache := ((Hybrid.Cache.searchStart 0).run (Hybrid.Cache.new dfa)).2
  let anch := dfa.nfa.isAlwaysStartAnchored
  let mut tl := tl
  for mat in [none, some (HalfMatch.new PatternID.ZERO 0)] do
    tl := tl.modify 22 (·.add (invCoreB dfa anch cache dfa.deadId mat "" true &&
      !invOkB dfa input ms anch cache dfa.deadId mat "" true) s!"mat={repr mat.isSome}")
  return tl

/-- The checks of P20.17h to P20.17o. -/
def loopTests (tests : Array RegexTest) : TestM Unit := do
  let mut tl : Array Tally := Array.replicate (loopNames.size + 9) {}
  let mut idx := 0
  for t in tests do
    if t.matchKind != .leftmostFirst || t.searchKind == .overlapping || t.haystack.size > 8 then continue
    idx := idx + 1
    if idx % 4 != 0 then continue
    let some hirs := hirsOf t | continue
    let b := Meta.Regex.builder
      |>.configure { matchKind := .leftmostFirst, utf8Empty := false, lineTerminator := t.lineTerminator, hybrid := true }
      |>.syntax { caseInsensitive := t.caseInsensitive, unicode := t.unicode, utf8 := t.utf8, lineTerminator := t.lineTerminator }
    let .ok re := b.buildMany t.regexes | continue
    let .core core := re.strat | continue
    let some h := core.hybrid | continue
    let input0 := createInput t
    if input0.anchored != .no || !(input0.start ≤ input0.end && input0.end ≤ t.haystack.size) then continue
    let lm := ({} : LookMatcher).setLineTerminator t.lineTerminator
    for inp in [input0, { input0 with haystackStart := input0.start }] do
      tl := loopTrace h.forward (specMatches lm hirs inp) inp tl s!"{t.fullName} {repr t.regexes} hs={inp.haystackStart}"
  tl := loopRandom 120 tl
  tl := loopCompeting tl
  tl := loopQuitCases tl
  tl := loopRandomQ 80 tl
  tl := loopRandomJ 150 tl
  tl := loopDeadHand tl
  tl := deadReview tl
  reportAll (loopChecks.extract 0 23) tl
  for h : i in [23:loopChecks.size] do
    let (name, floor) := loopChecks[i]
    match tl[i]?, tl[loopNames.size + (i - 23)]?, loopQFloors[i - 23]? with
    | some t, some q, some qf =>
      check s!"regex-spec/{name}" (t.passes floor && q.n ≥ qf)
        s!"{t.n} checks (floor {floor}), {t.bad} wrong, {q.n} at the quit byte (floor {qf}); first: {t.first}"
    | _, _, _ => check s!"regex-spec/{name}" false "no tally or no floor at the quit byte"

/-- Session 396 (A-50, PR-53 option A), `FwdIn.hapre`: on the corpus's Core regexes (as `dfaTests` builds them), every
one whose forward lazy DFA has an always-anchored NFA (`startAnchored = startUnanchored`) has no prefilter in that DFA's
config, as Rust's Core builds none for an always-anchored regex. Only the always-anchored ones are counted. -/
def hapreTests (tests : Array RegexTest) : TestM Unit := do
  let mut t : Tally := {}
  for test in tests do
    if test.matchKind != .leftmostFirst || test.searchKind == .overlapping || test.haystack.size > 8 then continue
    let b := Meta.Regex.builder
      |>.configure { matchKind := .leftmostFirst, utf8Empty := false, lineTerminator := test.lineTerminator, hybrid := true }
      |>.syntax { caseInsensitive := test.caseInsensitive, unicode := test.unicode, utf8 := test.utf8, lineTerminator := test.lineTerminator }
    let .ok re := b.buildMany test.regexes | continue
    let .core core := re.strat | continue
    let input0 := createInput test
    if input0.anchored != .no || !(input0.start ≤ input0.end && input0.end ≤ test.haystack.size) then continue
    let some h := core.hybrid | continue
    if h.forward.nfa.isAlwaysStartAnchored then
      t := t.add h.forward.config.getPrefilter.isNone s!"{test.fullName} {repr test.regexes}"
  report "hapre" t hapreFloor

end dfaLoop

/-- A random string of `len` bytes over `a` to `d`. -/
def randBytes (st : Nat) (len : Nat) : Nat × ByteArray := Id.run do
  let mut st := st
  let mut out := ByteArray.empty
  for _ in [0:len] do
    let (st', c) := rnd st 4
    st := st'
    out := out.push (97 + c.toUInt8)
  return (st, out)

/-- A concatenation of literals built by hand (the smart constructor `Hir.concat` fuses them). -/
def concatRaw (parts : Array ByteArray) : Hir :=
  let subs := parts.map Hir.literal
  ⟨.concat subs, Hir.Properties.concat subs⟩

/-- An alternation built by hand (`Hir.alternation` may make a class of it or lift a common prefix). -/
def altRaw (subs : Array Hir) : Hir := ⟨.alternation subs, Hir.Properties.alternation subs⟩

/-- The 3,000 alternates of a plain alternation (P20.19b): `front`, then `z100000`, `z100001`, ... when `sparse`, else
random literals of 2 to 7 bytes over `a` to `d` (and, when `concats`, a third of them concatenations of two or three
literals of 1 to 3 bytes), so that many are prefixes of others, in both orders, and some are equal. -/
def altSet (seed : Nat) (concats sparse : Bool) (front : Array Hir) : Array Hir := Id.run do
  let mut st := seed
  let mut out := front
  for i in [0:3000 - front.size] do
    if sparse then
      out := out.push (Hir.literal s!"z{i + 100000}".toUTF8)
    else
      let (st1, k) := rnd st 3
      st := st1
      if concats && k == 0 then
        let (st2, np) := rnd st 2
        st := st2
        let mut parts : Array ByteArray := #[]
        for _ in [0:np + 2] do
          let (st3, l) := rnd st 3
          let (st4, bs) := randBytes st3 (l + 1)
          st := st4
          parts := parts.push bs
        out := out.push (concatRaw parts)
      else
        let (st2, l) := rnd st 6
        let (st3, bs) := randBytes st2 (l + 2)
        st := st3
        out := out.push (Hir.literal bs)
  return out

/-- The negative controls' damage: a literal one byte shorter. -/
def shortenAlt (h : Hir) : Hir :=
  match h with
  | ⟨.literal l, _⟩ => Hir.literal (l.bytes.extract 0 (l.bytes.size - 1))
  | _ => h

/-- The windows of a haystack the half searches run on: the whole haystack, from a third of it, and a third of it
cut at both ends; each also with the logical start of the haystack at the window's. -/
def altInputs (hay : ByteArray) : Array Input := Id.run do
  let n := hay.size
  let mut out := #[]
  for (a, b) in [(0, n), (n / 3, n), (n / 3, n - n / 3)] do
    let i := (Input.new hay).setRange a b
    out := out.push i
    if a > 0 then out := out.push { i with haystackStart := a }
  return out

/-- P20.19b: the two statements about a plain alternation of 3,000 alternates or more, which the corpus has none of
(`Pre.fromAlternationLiterals` needs 3,000): `AltDenotes.matches_iff` (an alternate matches exactly the occurrences of
the literal `alternationLiterals` reads from it) and `Pre.fromAlternationLiterals_half` (the `Pre` the meta regex builds
for the alternation, aho-corasick, answers an unanchored half search as `halfOk` says of every match `matchEndsB` gives).
With `control`, the checks run on damaged data and must fail: the regex is built from alternates one byte shorter
(half), and the literal is one byte shorter (`matches_iff`). -/
def altTests (control : Bool := false) : TestM Unit := do
  let lm : LookMatcher := {}
  let lit (s : String) := Hir.literal s.toUTF8
  let plain := #["", "x", "ab", "abcd", "xxabcdxx", "dcbadcba", "zxzx", "aabbccdd", "abcabcab"]
  let sparse := #["", "xabc", "abc", "ab", "zabcab", "abab", "z100000", "xz100001abc", "qqqq", "xab", "abz100002"]
  let sets : Array (Array Hir × Array String) := #[
    (altSet 11 false false #[], plain), (altSet 12 true false #[], plain),
    (altSet 0 false true #[lit "abc", lit "ab", concatRaw #["x".toUTF8, "ab".toUTF8]], sparse),
    (altSet 0 false true #[lit "ab", lit "abc", concatRaw #["x".toUTF8, "ab".toUTF8]], sparse)]
  let mut half : Tally := {}
  let mut iff : Tally := {}
  for (alts, hays0) in sets do
    let hirs := #[altRaw alts]
    let damaged := if control then #[altRaw (alts.mapIdx fun i h => if i < 50 then shortenAlt h else h)] else hirs
    let mut hays := hays0.map String.toUTF8
    let mut st := 77 + alts.size
    for _ in [0:3] do
      let (st1, l) := rnd st 9
      let (st2, bs) := randBytes st1 (l + 6)
      st := st2
      hays := hays.push bs
    let .ok re := (Meta.Regex.builder.configure { matchKind := .leftmostFirst }).buildManyFromHir damaged
      | half := half.add false "does not build"; continue
    let isAho := match re.strat with
      | .pre p => match p.pre with | .ahoCorasick .. => true | _ => false
      | .core _ => false
    let some lits := Meta.alternationLiterals (Meta.RegexInfo.new {} hirs) hirs
      | iff := iff.add false "alternationLiterals is none"; continue
    for hay in hays do
      for input in altInputs hay do
        let ms := specMatches lm hirs input
        let ok := isAho && halfOk ms (re.searchHalf input)
        half := half.add ok (if ok then "" else s!"aho={isAho} hay={repr hay.toList} window=[{input.start},{input.end}) hs={input.haystackStart}")
      for hs in [0, hay.size / 2] do
        for i in [0:alts.size] do
          let bs := if control then lits[i]!.extract 0 (lits[i]!.size - 1) else lits[i]!
          for s in [0:hay.size + 2] do
            let ok := (Hir.matchEndsB lm hay hs alts[i]! s).eraseDups ==
              (if occursAt hay s bs then [s + bs.size] else [])
            iff := iff.add ok (if ok then "" else s!"alt {i} hay={repr hay.toList} hs={hs} s={s}")
  report "Pre.fromAlternationLiterals_half" half 228
  report "AltDenotes.matches_iff" iff 2410000

/-- Session 452, the review's four findings on the oracles of this suite, each with its negative control run on the damaged
function (`halfOk` with a sentinel for the least start; `final_flag` that asks the match bit only; `sameCache` of the table and
the number of states; `report` that takes a missing tally or floor for zero). -/
def oracleUnits : TestM Unit := do
  -- `halfOk`: empty, one match at a large offset, competing starts
  let hm (pid o : Nat) : Option HalfMatch := some (HalfMatch.new (PatternID.newUnchecked pid) o)
  let big : Array (Nat × Nat × Nat) := #[(0, 1000000001, 1000000002)]
  let comp : Array (Nat × Nat × Nat) := #[(0, 5, 7), (1, 3, 9), (0, 3, 4)]
  check "regex-spec/oracle/halfOk"
    (halfOk #[] none && !halfOk #[] (hm 0 0) && halfOk big (hm 0 1000000002) && !halfOk big none && !halfOk big (hm 0 1000000001) &&
     halfOk comp (hm 1 9) && halfOk comp (hm 0 4) && !halfOk comp (hm 0 7) && !halfOk comp (hm 2 9) && !halfOk comp none &&
     minStart #[] == none && minStart #[4, 2, 9] == some 2 && minStart #[1000000001] == some 1000000001) "halfOk or minStart"
  -- `final_flag`: the whole assertion (the match bit and the pattern ID) on a hand-picked pair of competing patterns
  match loopBuildMany #["b", "a"] {} with
  | none => check "regex-spec/oracle/final_flag" false "no DFA"
  | some (dfa, _) =>
    let nfa := dfa.nfa
    let kind := dfa.config.getMatchKind
    let S := startState0T nfa nfa.startUnanchored (startOfLBT nfa none)
    let matchStateOf (pid : Nat) : Option (StateID × Nat) :=
      (List.range nfa.states.size).findSome? fun i =>
        match nfa.state (StateID.newUnchecked i) with
        | .match p => if p.asUsize == pid then some (StateID.newUnchecked i, 0) else none
        | _ => none
    -- the match is seen one byte late: after `a` the state holds the match state of the second pattern, and the next byte makes
    -- the match state
    let T := succStateT nfa kind (succStateT nfa kind S (.u8 97)) (.u8 120)
    check "regex-spec/oracle/final_flag"
      (T.isMatch && (T.matchPattern 0).asUsize == 1 && (matchStateOf 0).isSome && (matchStateOf 1).isSome &&
       flagOk nfa (matchStateOf 1) T && !flagOk nfa (matchStateOf 0) T && !flagOk nfa none T)
      "flagOk on a match state of the wrong pattern must fail while the match bit is true"
  -- `nextState_dead`: every field of a cache, one at a time, is seen by `sameCache`
  match loopBuild "a" {} with
  | none => check "regex-spec/oracle/nextState_dead" false "no DFA"
  | some (dfa, _) =>
    let c := Hybrid.Cache.new dfa
    let flip (s : Util.Determinize.State) : Util.Determinize.State := { s with bytes := ⟨s.bytes.data.modify 0 (· ^^^ 1)⟩ }
    let bump (i : Hybrid.LazyStateID) : Hybrid.LazyStateID := ⟨i.val + 1⟩
    let damaged : List (String × Hybrid.Cache) := [
      ("trans", { c with trans := c.trans.modify 0 bump }), ("starts", { c with starts := c.starts.modify 0 bump }),
      ("states (same length)", { c with states := c.states.modify 0 flip }),
      ("statesToId", { c with statesToId := c.statesToId.insert c.states[0]! ⟨12345⟩ }),
      ("sparses.set1", { c with sparses := { c.sparses with set1 := { c.sparses.set1 with len := c.sparses.set1.len + 1 } } }),
      ("sparses.set2", { c with sparses := { c.sparses with set2 := { c.sparses.set2 with len := c.sparses.set2.len + 1 } } }),
      ("stateSaver", { c with stateSaver := .saved ⟨4⟩ }), ("memoryUsageState", { c with memoryUsageState := c.memoryUsageState + 1 }),
      ("clearCount", { c with clearCount := c.clearCount + 1 }), ("bytesSearched", { c with bytesSearched := c.bytesSearched + 1 }),
      ("progress", { c with progress := some ⟨1, 2⟩ }),
      ("stackCapacity", { c with stackCapacity := c.stackCapacity + 1 }), ("misses", { c with misses := c.misses + 1 })]
    let c2 : Hybrid.Cache := { c with progress := some ⟨1, 2⟩ }
    let missed := (damaged.filter fun (_, d) => sameCache c d).map (·.1)
    check "regex-spec/oracle/nextState_dead"
      (sameCache c c && c.states.size > 0 && c.trans.size > 0 && c.starts.size > 0 && missed.isEmpty &&
       sameCache c2 c2 && !sameCache c2 { c with progress := some ⟨1, 3⟩ })
      s!"sameCache missed {missed}"
  -- `report`: a missing tally, a tally that never ran and a floor of 0 fail
  let ok := reportOutcomes #[("a", 5), ("b", 5), ("c", 5), ("d", 0)] #[{ n := 9 }, {}, { n := 9, bad := 1 }, { n := 9 }]
  check "regex-spec/oracle/report"
    (ok.map (·.2.1) == #[true, false, false, false] &&
     (reportOutcomes #[("a", 5), ("b", 5)] #[{ n := 9 }]).map (·.2.1) == #[true, false] &&
     (reportOutcomes #[("a", 5)] #[]).map (·.2.1) == #[false] && loopQFloors.size + 23 == loopChecks.size)
    "report or reportOutcomes"

def run : TestM Unit := do
  oracleUnits
  let tests ← corpus
  halfNofailTests tests
  pikeInvTests tests
  dfaTests tests
  cacheTests tests
  loopTests tests
  hapreTests tests
  engineTests tests
  wfTests tests
  matcherTests
  ctorTests tests
  eqbTests tests
  fragTests tests
  altTests

end Tests.RegexSpec
