import Std.Data.HashSet
import Tests.Harness
import Tests.RegexSuite
import Leangrep.GrepRegex.Strip
import Leangrep.GrepRegex.NonMatching
import Leangrep.GrepRegex.Literal
import Leangrep.GrepRegex.Matcher

/-!
Suite `regex-spec` (PLAN.md Phase 20): the runnable form of the HIR semantics the proof library
states (`matchEndsB`, the block below; `scripts/lint.sh` checks it is the same text as in
`LeangrepProofs/RegexSyntax/Hir.lean`), run against the engine and against each fixed statement of
Phase 20 in decidable form, on the regex suite's leftmost-first tests and on fixed-seed random
patterns and haystacks. Each check names the theorem it runs (`PRIMARY_SPEC` in the proof library).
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

/-- `HalfSpec` in decidable form: none when there is no match, else the end of a match that starts
where the leftmost ones start. -/
def halfOk (ms : Array (Nat × Nat × Nat)) (hm : Option HalfMatch) : Bool :=
  let s0 := ms.foldl (fun m (_, s, _) => Nat.min m s) 1000000000
  match hm with
  | none => ms.isEmpty
  | some hm => ms.any fun (pid, s, e) => pid == hm.pattern.asUsize && s == s0 && e == hm.offset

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

def report (name : String) (t : Tally) (floor : Nat) : TestM Unit :=
  check s!"regex-spec/{name}" (t.n ≥ floor && t.bad == 0) s!"{t.n} checks (floor {floor}), {t.bad} wrong; first: {t.first}"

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
  report "DFA.trySearchFwd_spec/half" dfaHalf 6900
  report "DFA.trySearchFwd_spec/exists" dfaExists 14100

/-- `TranslatesWF` and the well-formedness the smart constructors keep: the translator's output, the
strip's, the matcher's HIR with `-w` and `-x`, and the alternation of its inner literals. -/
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
  report "TranslatesWF" wf 35400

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

/-- The matcher (`RegexMatcherBuilder.buildMany_built`, `findCandidateLineWindow_spec`,
`shortestMatchAt_spec`) on 3,000 random patterns, haystacks with a line terminator, `-w`, `-x` and
smart case, one cache threaded through every call (`RegexMatcher.CacheOf`). -/
def matcherTests : TestM Unit := do
  let mut lineTerm : Tally := {}
  let mut nonMatching : Tally := {}
  let mut innerBytes : Tally := {}
  let mut candidate : Tally := {}
  let mut shortest : Tally := {}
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
      let s0 := ms.foldl (fun a (s, _) => Nat.min a s) 1000000000
      let (cache', r) := Matcher.findCandidateLineWindow m hay pos cache
      cache := cache'
      if m.config.lineTerminator.isSome || m.nonMatchingBytes.contains 10 then
        let ok := match r with
          | .ok none => ms.isEmpty
          | .ok (some (.confirmed i)) => ms.any fun (s, e) => s == s0 && e == i
          | .ok (some (.candidate i)) => ms.all fun (s, _) => !(s < i) || (List.range (i - s)).all fun j => hay[s + j]! != 10
          | .error _ => false
        candidate := candidate.add ok s!"{repr pat} pos={pos}"
      let (cache', r) := Matcher.shortestMatchAt m hay pos cache
      cache := cache'
      let ms0 := all0.filter fun (s, _) => pos ≤ s
      let s00 := ms0.foldl (fun a (s, _) => Nat.min a s) 1000000000
      let ok := match r with
        | .ok none => ms0.isEmpty
        | .ok (some i) => ms0.any fun (s, e) => s == s00 && e == i
        | .error _ => false
      shortest := shortest.add ok s!"{repr pat} pos={pos}"
      let (cache', _) := Matcher.findAt m hay pos cache
      cache := cache'
  report "buildMany_built/lineTerm" lineTerm 1550
  report "buildMany_built/nonMatching" nonMatching 2550
  report "buildMany_built/innerBytes" innerBytes 180
  report "findCandidateLineWindow_spec" candidate 22000
  report "shortestMatchAt_spec" shortest 36100

def run : TestM Unit := do
  let tests ← corpus
  engineTests tests
  wfTests tests
  matcherTests
  eqbTests tests

end Tests.RegexSpec
