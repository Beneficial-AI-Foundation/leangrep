import Tests.RegexSpec
import CODE.Leangrep.GrepRegex.Matcher

/-!
PLAN.md P21.4: the read-only forward search with its resume (`Search.findFwdImpFast`) against `findFwdImp`, call
by call, the answer and every field of the cache compared; and the counters of finished searches as one
`Search.addSearched` (`LeangrepProofs/RegexAutomata/Hybrid/SearchRO.lean` proves both). The stops of each kind
and the clears are counted, and floors keep the suite from passing vacuously.
-/
namespace Tests.HybridFwdRO
open Leangrep.RegexAutomata
open Leangrep.RegexAutomata.Hybrid
open Tests.RegexSuite

def spEq (a b : Option SearchProgress) : Bool := match a, b with
  | none, none => true
  | some x, some y => x.start == y.start && x.pos == y.pos
  | _, _ => false

def ssEq (a b : Util.SparseSet) : Bool := a.len == b.len && a.dense == b.dense && a.sparse == b.sparse

def saverEq : StateSaver → StateSaver → Bool
  | .none, .none => true
  | .toSave i s, .toSave j t => i == j && s == t
  | .saved i, .saved j => i == j
  | _, _ => false

/-- Every field of the cache. -/
def cacheEq (a b : Cache) : Bool :=
  a.trans == b.trans && a.starts == b.starts && a.states == b.states &&
  a.statesToId.size == b.statesToId.size && a.statesToId.toList == b.statesToId.toList &&
  ssEq a.sparses.set1 b.sparses.set1 && ssEq a.sparses.set2 b.sparses.set2 &&
  saverEq a.stateSaver b.stateSaver && a.memoryUsageState == b.memoryUsageState &&
  a.clearCount == b.clearCount && a.bytesSearched == b.bytesSearched && spEq a.progress b.progress &&
  a.stackCapacity == b.stackCapacity && a.misses == b.misses

def errEq (a b : MatchError) : Bool := toString a == toString b

def resEq (a b : Except MatchError (Option HalfMatch)) : Bool := match a, b with
  | .ok x, .ok y => x == y
  | .error x, .error y => errEq x y
  | _, _ => false

structure Tally where
  decided : Nat := 0
  undecided : Nat := 0
  fastBad : Nat := 0
  errors : Nat := 0
  clears : Nat := 0
  kinds : Std.HashMap String Nat := {}
  /-- Probe 3: runs of finished searches whose cache is not one `addSearched` of their lengths. -/
  flushBad : Nat := 0
  flushChecked : Nat := 0
  firstBad : Array String := #[]

def Tally.note (tl : Tally) (msg : String) : Tally :=
  if tl.firstBad.size < 10 then { tl with firstBad := tl.firstBad.push msg } else tl

/-- How the read-only loops end on `c` for this search, as `findFwdImpFast` runs them. -/
def kindOf (dfa : DFA) (c : Cache) (input : Input) (pre : Option Util.Prefilter) (earliest : Bool) : String :=
  let univ := dfa.nfa.lookSetPrefixAny.isEmpty
  let sid := Search.startStateRO dfa c (Util.Start.Config.fromInputForward input)
  if sid.isUnknown then "entry" else
  let go («at» : Nat) (sid : LazyStateID) : String :=
    match Search.fwdLoopRO dfa c input pre earliest univ «at» sid Search.unknownRO 0 «at» with
    | .done .. => "done"
    | .loop .. => "loop"
    | .after .. => "after"
    | .restart .. => "restart"
  match pre with
  | none => go input.start sid
  | some p =>
    match p.find input.haystack ⟨input.start, input.end⟩ with
    | none => "none"
    | some span =>
      if !univ then
        let sid := Search.startStateRO dfa c (Util.Start.Config.fromInputForward (input.setStart span.start))
        if sid.isUnknown then "restart0" else go span.start sid
      else go span.start sid

/-- `(at0, fin)` of a search the read-only loops finish on `c`: where `searchStart` and `searchFinish` are. -/
def doneSpan (dfa : DFA) (c : Cache) (input : Input) (pre : Option Util.Prefilter) (earliest : Bool) :
    Option (Nat × Nat) :=
  let univ := dfa.nfa.lookSetPrefixAny.isEmpty
  let sid := Search.startStateRO dfa c (Util.Start.Config.fromInputForward input)
  if sid.isUnknown then none else
  let go («at» : Nat) (sid : LazyStateID) : Option (Nat × Nat) :=
    match Search.fwdLoopRO dfa c input pre earliest univ «at» sid Search.unknownRO 0 «at» with
    | .done fin _ _ => some («at», fin)
    | _ => none
  match pre with
  | none => go input.start sid
  | some p =>
    match p.find input.haystack ⟨input.start, input.end⟩ with
    | none => none
    | some span =>
      if !univ then
        let sid := Search.startStateRO dfa c (Util.Start.Config.fromInputForward (input.setStart span.start))
        if sid.isUnknown then none else go span.start sid
      else go span.start sid

/-- One search on `c`: `findFwdImpFast` against `findFwdImp`, the answer and every field of the cache;
the cache `findFwdImp` leaves is returned. -/
def stepOne (dfa : DFA) (input : Input) (c : Cache) (tl : Tally) (what : String) : Cache × Tally :=
  let pre := if input.getAnchored.isAnchored then none else dfa.config.getPrefilter
  let earliest := input.getEarliest
  let (r, c') := Id.run ((Search.findFwdImp dfa input pre earliest).run.run c)
  let (rf, cf) := Id.run ((Search.findFwdImpFast dfa input pre earliest).run.run c)
  let k := kindOf dfa c input pre earliest
  let tl := { tl with kinds := tl.kinds.insert k (tl.kinds.getD k 0 + 1),
                      errors := tl.errors + (if r matches .error _ then 1 else 0),
                      clears := tl.clears + (c'.clearCount - c.clearCount) }
  let tl := if k == "done" then { tl with decided := tl.decided + 1 } else
    if k == "none" then tl else { tl with undecided := tl.undecided + 1 }
  if resEq r rf && cacheEq c' cf then (c', tl)
  else (c', ({ tl with fastBad := tl.fastBad + 1 }).note
    s!"{what} kind={k} span={input.start}..{input.end} hs={input.haystackStart} e={earliest} r={repr r.toOption} rf={repr rf.toOption} bytes {c'.bytesSearched} {cf.bytesSearched}")

/-- The inputs of one test: its own, then every start of its span unanchored, with the window's
origin at 0 and at the start, earliest off and on; twice over, so that the second round finds
the cache warm. -/
def inputsOf (input0 : Input) : List Input := Id.run do
  let mut xs := [input0]
  for s in [input0.start:input0.end + 1] do
    for e in [false, true] do
      let i := ({ input0 with span := ⟨s, input0.end⟩, anchored := .no } : Input).setEarliest e
      xs := xs ++ [i, { i with haystackStart := s }]
  return xs

def runDfa (dfa : DFA) (input0 : Input) (tl : Tally) (what : String) : Tally := Id.run do
  let mut c := Cache.new dfa
  let mut tl := tl
  for i in inputsOf input0 do
    if i.start ≤ i.end && i.end ≤ i.haystack.size then
      let (c', tl') := stepOne dfa i c tl what
      c := c'; tl := tl'
  return tl

def corpusTally (tests : Array RegexTest) : Tally := Id.run do
  let mut tl : Tally := {}
  let mut idx := 0
  for t in tests do
    if t.matchKind != .leftmostFirst || t.searchKind == .overlapping || t.haystack.size > 40 then continue
    for autoPre in [true, false] do
      let b := Meta.Regex.builder
        |>.configure { matchKind := .leftmostFirst, utf8Empty := false, lineTerminator := t.lineTerminator,
                       hybrid := true, autoPrefilter := autoPre }
        |>.syntax { caseInsensitive := t.caseInsensitive, unicode := t.unicode, utf8 := t.utf8,
                    lineTerminator := t.lineTerminator }
      let .ok re := b.buildMany t.regexes | continue
      let .core core := re.strat | continue
      let some h := core.hybrid | continue
      let input0 := createInput t
      let what := s!"{t.fullName} pre={autoPre}"
      tl := runDfa h.forward input0 tl what
      idx := idx + 1
      if idx % 5 == 0 then
        let cfgT := { h.forward.config with cacheCapacity := some 0, skipCacheCapacityCheck := some true }
        if let .ok d := (Hybrid.Builder.new.configure cfgT).buildFromNfa h.forward.nfa then
          tl := runDfa d input0 tl (what ++ " tiny")
        if let .ok d := (Hybrid.Builder.new.configure { cfgT with minimumCacheClearCount := some (some 0) }).buildFromNfa h.forward.nfa then
          tl := runDfa d input0 tl (what ++ " tinyErr")
        -- Clears that read the search's progress: the efficiency test of `tryClearCache`.
        for mb in [2, 8] do
          let cfgB := { cfgT with minimumCacheClearCount := some (some 1), minimumBytesPerState := some (some mb) }
          if let .ok d := (Hybrid.Builder.new.configure cfgB).buildFromNfa h.forward.nfa then
            tl := runDfa d input0 tl (what ++ s!" bytes{mb}")
  return tl

/-- Grep's own matchers (`\n` line terminator) on a text, searched as `findByLineFast` does: a
window from each line's start. -/
def grepTally (hay : ByteArray) (pats : List String) : Tally := Id.run do
  let mut tl : Tally := {}
  for pat in pats do
    let b : Leangrep.GrepRegex.RegexMatcherBuilder := { config := { lineTerminator := some (.byte 10) } }
    let .ok m := b.build pat | continue
    let regexes := [m.regex] ++ m.fastLineRegex.toList
    for re in regexes do
      let .core core := re.strat | continue
      let some h := core.hybrid | continue
      let cfgT := { h.forward.config with cacheCapacity := some 0, skipCacheCapacityCheck := some true }
      let cfgT := { cfgT with minimumCacheClearCount := some (some 3), minimumBytesPerState := some (some 10) }
      let dfas := [h.forward] ++ (match (Hybrid.Builder.new.configure cfgT).buildFromNfa h.forward.nfa with
        | .ok d => [d] | .error _ => [])
      for dfa in dfas do
        let mut c := Cache.new dfa
        let mut pos := 0
        let mut n := 0
        -- Probe 3: the cache before the run of finished searches, their summed lengths, whether any.
        let mut c0 := c
        let mut acc := 0
        let mut counted := false
        while pos < hay.size && n < 3000 do
          n := n + 1
          let input : Input := { (Input.new hay).setRange pos with haystackStart := pos }
          let pre := dfa.config.getPrefilter
          let k := kindOf dfa c input pre false
          let ds := doneSpan dfa c input pre false
          let (c', tl') := stepOne dfa input c tl s!"grep {pat}"
          c := c'; tl := tl'
          if k == "done" || k == "none" then
            if let some (a, f) := ds then
              acc := acc + (f - a); counted := true
            let expect := if counted then Search.addSearched c0 acc else c0
            tl := { tl with flushChecked := tl.flushChecked + 1 }
            if !cacheEq expect c then
              tl := ({ tl with flushBad := tl.flushBad + 1 }).note s!"flush grep {pat} at {pos}"
          else
            c0 := c; acc := 0; counted := false
          let next := match Leangrep.Memchr.memchr 10 hay pos hay.size with
            | some j => j + 1
            | none => hay.size
          pos := next
  return tl

/-- `flushFloor` is the number of runs probe 3 must have checked; 0 where it does not run (the corpus
part: only `grepTally` runs it), and then there is no check of it. -/
def report (name : String) (tl : Tally) (floor : Nat) (flushFloor : Nat := 0) : TestM Unit := do
  let ks := tl.kinds.toList.toArray.qsort (fun a b => a.1 < b.1)
  IO.println s!"{name}: decided {tl.decided}, stopped {tl.undecided}, kinds {ks.toList}, errors {tl.errors}, clears {tl.clears}, fast differs {tl.fastBad}"
  IO.println s!"{name}: probe 3, finished searches checked {tl.flushChecked}, differ {tl.flushBad}"
  for m in tl.firstBad do IO.println s!"  {m}"
  check s!"{name} fast" (tl.fastBad == 0)
  if flushFloor > 0 then check s!"{name} flush" (tl.flushBad == 0 && tl.flushChecked ≥ flushFloor)
  check s!"{name} floor" (tl.decided + tl.undecided ≥ floor && tl.kinds.size ≥ 5)

def run : TestM Unit := do
  let tests ← Tests.RegexSpec.corpus
  report "corpus" (corpusTally tests) 300000
  -- First, lines where a candidate fails on its look-behind and the next one needs a start state
  -- not yet computed: the prefilter's restart in the middle of a search (`FwdRO.restart`).
  let hay := "needle\nneedlex /needle\nxneedle /needle\nxtest (test)\nxhello Hello\nxone two\n".toUTF8 ++
    (← IO.FS.readBinFile "testdata/golden/glob.jsonl")
  report "grep" (grepTally hay ["", ".", "e", "[A-Z]\\w+", "\\p{Greek}", "\\w+\\s+Error\\s+\\w+", "(?i)sherlock",
    "Sherlock|Holmes|Watson", "\\bP[0-9]+\\b", "^#", "^$", "(?m)^\\s*$", "\\w+$", "[a-z]+_[a-z]+\\(", "\\b\\w{5}\\b",
    "(?i)\\bphase\\b", "x*", "(a|b)*c", "^\\s+-\\s", "é|ü|ß|→|…", "\\bneedle\\b", "\\btest\\b",
    "(?i)\\bhello\\b", "\\b(?:one|two|path)\\b"]) 20000 25000

end Tests.HybridFwdRO
