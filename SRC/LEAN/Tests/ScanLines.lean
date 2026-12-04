import Tests.HybridFwdRO
import CODE.Leangrep.GrepRegex.Matcher
import CODE.Leangrep.Searcher.Lines

/-!
PLAN.md P21.5: `RegexMatcher`'s `scanCandidateLines` against the default body (`Matcher.scanLines` over
`findCandidateLineWindow`), call by call: the state, the candidate and the whole `RegexCache` compared
(`LeangrepProofs/GrepRegex/ScanLines.lean` proves them equal). The steps go forward line by line, as the
searcher's does, and also jump to positions that are not the start of a line or lie before the call's
start: the override must answer as the default for every `step`. Calls are counted by the branch of the
override they take, and floors keep the suite from passing vacuously.
-/
namespace Tests.ScanLines
open Leangrep Leangrep.RegexAutomata Leangrep.GrepRegex
open Tests.HybridFwdRO (cacheEq ssEq)

def activeEq (a b : Nfa.Thompson.PikeVM.ActiveStates) : Bool :=
  ssEq a.set b.set && a.slotTable.table == b.slotTable.table &&
    a.slotTable.slotsPerState == b.slotTable.slotsPerState &&
    a.slotTable.slotsForCaptures == b.slotTable.slotsForCaptures

def metaEq (a b : Meta.Cache) : Bool :=
  a.capmatches.pid == b.capmatches.pid && a.capmatches.slots == b.capmatches.slots &&
  a.pikevm.stack == b.pikevm.stack && activeEq a.pikevm.curr b.pikevm.curr &&
  activeEq a.pikevm.next b.pikevm.next && a.nofail == b.nofail &&
  (match a.hybrid, b.hybrid with
    | none, none => true
    | some x, some y => cacheEq x.forward y.forward && cacheEq x.reverse y.reverse
    | _, _ => false)

/-- Every field of the matcher's cache. -/
def rcEq (a b : RegexCache) : Bool :=
  metaEq a.regex b.regex &&
  (match a.fastLine, b.fastLine with
    | none, none => true
    | some x, some y => metaEq x y
    | _, _ => false)

/-- The searcher's kind of step: every confirmed line is seen and the scan goes on from its end,
stopping after `k` lines (`k = 0`: never) or at a match beyond the end. -/
def stepK (buf : ByteArray) (k : Nat) (acc : Array Nat) (i : Nat) : Array Nat × Option Nat :=
  let line := Searcher.Lines.locate buf 10 (Matcher.Match.zero i)
  let acc := acc.push i
  if line.start == buf.size then (acc, none)
  else if k != 0 && acc.size ≥ k then (acc, none)
  else (acc, some line.end)

/-- A step no searcher has: after each of the first `k` lines the scan jumps to a position computed
from the match's end and `salt`, anywhere in the buffer, before the call's start included. -/
def stepJump (buf : ByteArray) (k salt : Nat) (acc : Array Nat) (i : Nat) : Array Nat × Option Nat :=
  let acc := acc.push i
  if acc.size > k then (acc, none) else (acc, some ((i * 31 + salt * 7919 + acc.size * 104729) % (buf.size + 1)))

/-- The branch of `scanCandidateLinesImpl` a matcher takes with a cache of its own. -/
def branch (m : RegexMatcher) : String :=
  match m.fastLineRegex, m.regex.strat with
  | some _, _ => "fast-line"
  | none, .pre _ => "pre"
  | none, .core c =>
    match c.hybrid with
    | none => "core, no lazy DFA"
    | some h =>
      if h.forward.nfa.hasEmpty && h.forward.nfa.isUtf8 then "lazy DFA, empty UTF-8"
      else if h.forward.config.getPrefilter.isSome then "lazy DFA, prefilter" else "lazy DFA"

structure Tally where
  calls : Nat := 0
  lines : Nat := 0
  jumps : Nat := 0
  fallbacks : Nat := 0
  bad : Nat := 0
  byBranch : Std.HashMap String Nat := {}
  firstBad : Array String := #[]

/-- One call of both, compared; the default's cache and answer go back. -/
def call (m : RegexMatcher) (buf : ByteArray) (pos : Nat) (cache : RegexCache)
    (step : Array Nat → Nat → Array Nat × Option Nat) (tl : Tally) (what : String) :
    Tally × RegexCache × Except Matcher.NoError (Array Nat × Option Nat) :=
  let (c1, r1) := Matcher.scanCandidateLines m buf pos cache (#[] : Array Nat) step
  let (c2, r2) := Matcher.scanLines (Matcher.findCandidateLineWindow m buf) buf.size step (buf.size + 1) pos cache
    (#[] : Array Nat)
  let ok := match r1, r2 with
    | .ok (a, x), .ok (b, y) => a == b && x == y
    | _, _ => false
  let b := branch m
  let tl := { tl with calls := tl.calls + 1, byBranch := tl.byBranch.insert b (tl.byBranch.getD b 0 + 1),
                      fallbacks := tl.fallbacks + (c2.regex.nofail - cache.regex.nofail) }
  let tl := if ok && rcEq c1 c2 then tl else
    { tl with bad := tl.bad + 1,
              firstBad := if tl.firstBad.size < 10 then tl.firstBad.push s!"{what} pos={pos} answer equal={ok}" else tl.firstBad }
  (tl, c2, r2)

/-- The whole buffer, call after call as the searcher makes them, each stopping after `k` lines. -/
def forward (m : RegexMatcher) (buf : ByteArray) (k : Nat) (tl : Tally) (what : String) : Tally := Id.run do
  let mut tl := tl
  let mut cache := Matcher.newCache m
  let mut pos := 0
  let mut n := 0
  while pos < buf.size && n < 100000 do
    n := n + 1
    let (tl', c, r) := call m buf pos cache (stepK buf k) tl s!"{what} forward k={k}"
    tl := tl'
    cache := c
    match r with
    | .ok (acc, cand) =>
      tl := { tl with lines := tl.lines + acc.size }
      -- Go on after the last line seen, or after the candidate's line.
      let last := match cand with
        | some i => some i
        | none => acc.back?
      match last with
      | none => pos := buf.size
      | some i =>
        let line := Searcher.Lines.locate buf 10 (Matcher.Match.zero i)
        pos := if line.end > pos then line.end else buf.size
    | .error _ => pos := buf.size
  return tl

/-- Calls whose step jumps, from starts spread over the buffer, on one cache. -/
def jumping (m : RegexMatcher) (buf : ByteArray) (tl : Tally) (what : String) : Tally := Id.run do
  let mut tl := tl
  let mut cache := Matcher.newCache m
  for n in [0:60] do
    let pos := (n * 6151 + 13) % (buf.size + 1)
    let (tl', c, r) := call m buf pos cache (stepJump buf (1 + n % 4) n) tl s!"{what} jumping n={n}"
    tl := tl'
    cache := c
    if let .ok (acc, _) := r then tl := { tl with jumps := tl.jumps + (acc.size - 1) }
  return tl

def run : TestM Unit := do
  let glob ← IO.FS.readBinFile "testdata/golden/glob.jsonl"
  let sherlock ← IO.FS.readBinFile "testdata/rgtest-data/sherlock-nul.txt"
  -- Lines where a candidate fails on its look-behind, so that a search restarts at a later one.
  let small := "xfoo afoo foo\nneedle\nneedlex /needle\nxneedle /needle\nfoo xfoo\n\nétude über → fin\nfoo".toUTF8
  let bufs : List (String × ByteArray) :=
    [("glob", glob.extract 0 120000), ("sherlock", sherlock.extract 0 60000), ("small", small)]
  -- The words of the text, as fixed strings: a few, and enough for the Aho-Corasick strategy.
  let mut words : Array String := #[]
  let mut seen : Std.HashSet String := {}
  let mut cur := ""
  for byte in sherlock.extract 0 60000 do
    let c := Char.ofNat byte.toNat
    if byte < 128 && c.isAlpha then cur := cur.push c
    else
      if cur.length ≥ 3 && !seen.contains cur then
        seen := seen.insert cur
        words := words.push cur
      cur := ""
  let b : RegexMatcherBuilder := { config := { lineTerminator := some (.byte 10) } }
  let bF : RegexMatcherBuilder := { config := { lineTerminator := some (.byte 10), fixedStrings := true } }
  let bW : RegexMatcherBuilder := { config := { lineTerminator := some (.byte 10), fixedStrings := true, word := true } }
  let mut ms : Array (String × RegexMatcher) := #[]
  for p in ["", ".", "e", "[A-Z]\\w+", "\\p{Greek}", "\\w+\\s+the\\s+\\w+", "(?i)sherlock", "Sherlock|Holmes|Watson",
      "\\b[0-9]+\\b", "^\\{", "^$", "\\w+$", "\\b\\w{5}\\b", "(?i)\\bholmes\\b", "x*", "é|ü|ß|→|…", "(?-u:\\b)foo",
      "\\bneedle\\b", "\\w{5}\\s+\\w{5}\\s+\\w{5}", "(?i)glob|true|false|sherlock", "[a-z]+_[a-z]+", "foo"] do
    match b.build p with
    | .ok m => ms := ms.push (p, m)
    | .error e => fail "scan-lines" s!"{p}: {e}"
  for (name, bld, ws) in [("-F 40 words", bF, words.extract 0 40), ("-F -w 40 words", bW, words.extract 0 40),
      ("-F all words", bF, words)] do
    match bld.buildMany ws with
    | .ok m => ms := ms.push (name, m)
    | .error e => fail "scan-lines" s!"{name}: {e}"
  let mut tl : Tally := {}
  for (name, m) in ms do
    for (bn, buf) in bufs do
      for k in [0, 1, 3] do
        tl := forward m buf k tl s!"{name} {bn}"
      tl := jumping m buf tl s!"{name} {bn}"
  let bs := tl.byBranch.toList.toArray.qsort (fun a b => a.1 < b.1)
  IO.println s!"scan-lines: words {words.size}, calls {tl.calls}, lines {tl.lines}, jumps {tl.jumps}, PikeVM fallbacks {tl.fallbacks}, differ {tl.bad}"
  IO.println s!"scan-lines: by branch {bs.toList}"
  for x in tl.firstBad do IO.println s!"  {x}"
  check "scan-lines differ" (tl.bad == 0)
  check "scan-lines floor" (tl.calls ≥ 25000 && tl.lines ≥ 35000 && tl.jumps ≥ 4000 && tl.fallbacks ≥ 100)
  -- No pattern here takes the override's fifth branch (a lazy DFA that skips empty matches in UTF-8
  -- mode): the matcher's builder makes none. The proof covers it.
  for (br, floor) in [("fast-line", 5000), ("pre", 2000), ("lazy DFA", 10000), ("lazy DFA, prefilter", 3000)] do
    check s!"scan-lines branch {br}" (tl.byBranch.getD br 0 ≥ floor)

end Tests.ScanLines
