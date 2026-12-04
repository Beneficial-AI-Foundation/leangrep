import CODE.Leangrep.Core.Main
import Tests.Harness
import Tests.SearchWorker
import Tests.AutomataMetaHybrid
import Tests.HiArgs

/-!
The lazy DFA's tables in a real worker (PLAN.md P17.5, "profile a real worker"), part of suite
`search-worker`: the real `SearchWorker` and `RegexMatcher` search many short files, each
introducing new transitions, with the standard printer set to `--column` so that its sink does
match searches of its own.

- A copy check. A lazy DFA cache is written in place when it has one owner, and copied, whole, on
  its first write when another reference exists (P12.3's lesson). Nothing in the type system says
  so, and a copy gives the same answers, so the check looks at the arrays themselves, by object
  identity (`ptrAddrUnsafe`): for each of the cache's forward and reverse transition tables (the
  searcher's and the sink's, the main regex's and the candidate regex's), a file that took new
  transitions without adding a state or clearing the cache (so nothing was pushed to the table
  and nothing rebuilt) must leave the same array in place. A write to a shared array would have
  copied it. The caches the searcher and the sink hold have one owner at the start of each file.
  After a clear the same holds for the next file.
- A growth profile: per file and per active cache (searcher or sink, forward or reverse, main or
  candidate regex), the states, the transitions (entries of the table that are not the unknown
  ID), the clear count and `memoryUsage`, with a small `--dfa-size-limit` that makes clears
  happen and a large one that does not. `memoryUsage` is Rust's count and controls eviction
  (the test checks it never exceeds the capacity); the process's memory also holds Lean's
  storage and the tables the caches retain, and is a different number (`scripts/rss-growth.sh`
  measures peak RSS of the real binary).
- Output: each file's output with the caches kept equals what a worker of its own gives, and
  what a matcher without a lazy DFA (a capacity of 0) gives.

The candidate (fast-line) regex of every pattern that has one is a literal strategy (`Pre`):
its cache has no lazy DFA, and its rows show that.
-/
namespace Tests.SearchWorkerLazy
open Tests
open Tests.SearchWorker
open Leangrep
open Leangrep.Core
open Leangrep.GrepRegex
open Leangrep.RegexAutomata

/-- A pattern whose lazy DFA keeps growing (the last seven bytes of a run of `a` and `b`: up to
128 states, with a few transitions each), a second branch, and an inner literal (`Error`), so the
matcher has a candidate regex. -/
def pattern : String := r"(?:[ab]+a[ab]{6}|[cd]+c[cd]{4})\s+Error"

def mkMatcherWith (limit : Nat) : IO PatternMatcher := do
  let b : RegexMatcherBuilder :=
    { config := { lineTerminator := some (.byte '\n'.toUInt8), dfaSizeLimit := limit } }
  match b.build pattern with
  | .ok m => pure m
  | .error e => throw (IO.userError s!"the test pattern: {e}")

/-- Occupancy of one lazy DFA cache. -/
structure HOcc where
  states : Nat
  trans : Nat
  clears : Nat
  mem : Nat
  misses : Nat
  deriving BEq, Repr, Inhabited

def hocc (c : Hybrid.Cache) : HOcc :=
  { states := c.states.size, trans := (c.trans.filter (!·.isUnknown)).size, clears := c.clearCount,
    mem := c.memoryUsage, misses := c.misses }

/-- The eight lazy DFA caches of a worker, in order: for each of the searcher's and the sink's
`RegexCache`, the main regex's forward and reverse, then the candidate regex's. `none` where there
is no lazy DFA (no candidate regex, a literal strategy, a capacity too small). -/
def slotNames : Array String :=
  #["searcher main fwd", "searcher main rev", "searcher candidate fwd", "searcher candidate rev",
    "sink main fwd", "sink main rev", "sink candidate fwd", "sink candidate rev"]

def halves (c : Meta.Cache) : Array (Option Hybrid.Cache) :=
  match c.hybrid with
  | some h => #[some h.forward, some h.reverse]
  | none => #[none, none]

def occs (searcher sink : PatternCache) : Array (Option HOcc) :=
  let one (c : PatternCache) : Array (Option Hybrid.Cache) :=
    halves c.regex ++ (match c.fastLine with | some m => halves m | none => #[none, none])
  ((one searcher ++ one sink).map (·.map hocc))

@[noinline] unsafe def transAddrsImpl (searcher sink : @& PatternCache) : BaseIO (Array USize) := do
  let one (c : PatternCache) : Array USize :=
    let h (m : Meta.Cache) : Array USize :=
      match m.hybrid with
      | some h => #[ptrAddrUnsafe h.forward.trans, ptrAddrUnsafe h.reverse.trans]
      | none => #[0, 0]
    h c.regex ++ (match c.fastLine with | some m => h m | none => #[0, 0])
  pure (one searcher ++ one sink)

/-- The addresses of the eight transition tables (0 where there is no lazy DFA). -/
@[implemented_by transAddrsImpl] opaque transAddrs (searcher sink : @& PatternCache) : BaseIO (Array USize)

/-- The capacity of each of the eight caches' DFAs (0 where none). -/
def capacities (m : PatternMatcher) : Array Nat :=
  let one (re : Meta.Regex) : Array Nat :=
    match re.strat with
    | .core c => match c.hybrid with
      | some h => #[h.forward.cacheCapacity, h.reverse.cacheCapacity]
      | none => #[0, 0]
    | .pre _ => #[0, 0]
  let both := one m.regex ++ (match m.fastLineRegex with | some r => one r | none => #[0, 0])
  both ++ both

/-- A file of a few lines, each a run of two letters of one alphabet, then ` Error` and a word:
the runs make the lazy DFA take new transitions and new states, file after file. -/
def genFile (g : Rng) : String × Rng := Id.run do
  let mut g := g
  let mut out := ""
  let (nl, g1) := g.below 3
  g := g1
  for _ in [0:nl + 2] do
    let (kind, g1) := g.below 4
    let (len, g2) := g1.below 14
    g := g2
    let alpha := if kind == 3 then #['c', 'd'] else #['a', 'b']
    let mut line := ""
    for _ in [0:len + 6] do
      let (i, g3) := g.below 2
      g := g3
      line := line.push alpha[i]!
    let (w, g4) := g.below 3
    g := g4
    out := out ++ line ++ (if w == 0 then " Error x\n" else if w == 1 then "  Error  yy zz\n" else " no here\n")
  return (out, g)

/-- What one run saw, file by file. -/
structure Row where
  file : Nat
  /-- The eight caches before and after. -/
  before : Array (Option HOcc)
  after : Array (Option HOcc)
  addrBefore : Array USize
  addrAfter : Array USize
  own : Own
  out : String

def runFiles (matcher : PatternMatcher) (files : Array String) : TestM (Array Row) := do
  let td ← IO.FS.createTempDir
  try
    let mut w := mkWorker matcher .standard
    let mut rows : Array Row := #[]
    for h : i in [0:files.size] do
      let path := (td / s!"f{i}.txt").toString
      IO.FS.writeFile path files[i]
      let before := occs w.searcherCache w.sinkCache
      let addrBefore ← transAddrs w.searcherCache w.sinkCache
      let own ← IO.mkRef (#[] : Array Own)
      let searcher := w.searcher
      let m := w.matcher
      let ((w', outcome), out, _) ← capture (w.searchWith path (owning .standard own searcher m path))
      w := w'
      match outcome with
      | .ok (.ok _) => pure ()
      | _ => fail s!"lazy worker file {i}" "the search failed"
      let after := occs w.searcherCache w.sinkCache
      let addrAfter ← transAddrs w.searcherCache w.sinkCache
      let o := (← own.get)[0]?.getD ⟨false, false, false⟩
      rows := rows.push { file := i, before, after, addrBefore, addrAfter, own := o,
                          out := out.replace (td.toString ++ "/") "" }
    return rows
  finally IO.FS.removeDirAll td

/-- A fresh worker's output of each file, one worker each. -/
def aloneOutputs (matcher : PatternMatcher) (files : Array String) : TestM (Array String) := do
  let td ← IO.FS.createTempDir
  try
    let mut outs := #[]
    for h : i in [0:files.size] do
      let path := (td / s!"f{i}.txt").toString
      IO.FS.writeFile path files[i]
      outs := outs.push ((← aloneOutput matcher path).replace (td.toString ++ "/") "")
    return outs
  finally IO.FS.removeDirAll td

def fmt (o : Option HOcc) : String :=
  match o with
  | none => "-"
  | some o => s!"{o.states}/{o.trans}/{o.clears}/{o.mem}"

def profile (name : String) (limit : Nat) (files : Array String) (tableEvery : Nat) : TestM (Nat × Nat × Nat × Array Nat) := do
  let matcher ← mkMatcherWith limit
  let caps := capacities matcher
  IO.println s!"  [lazy worker {name}] --dfa-size-limit {limit}: capacities (searcher main fwd/rev, candidate, sink ...) {caps}, candidate regex: {if matcher.fastLineRegex.isSome then "present" else "absent"}"
  IO.println s!"  [lazy worker {name}] per file: states/transitions/clears/memoryUsage per cache; order: {slotNames}"
  let rows ← runFiles matcher files
  let alone ← aloneOutputs matcher files
  let noLazy ← aloneOutputs (← mkMatcherWith 0) files
  checkEq s!"lazy worker {name}: files searched" rows.size files.size
  let mut checked := 0
  let mut postClear := 0
  let mut growthFiles := 0
  let mut totalClears : Array Nat := Array.replicate 8 0
  let mut prevCleared : Array Bool := Array.replicate 8 false
  let mut peakMem : Array Nat := Array.replicate 8 0
  for r in rows do
    let tag := s!"lazy worker {name} file {r.file}"
    checkEq s!"{tag}: output equals a worker of its own" (normalize r.out) (alone[r.file]!)
    checkEq s!"{tag}: output equals a matcher with no lazy DFA" (normalize r.out) (noLazy[r.file]!)
    check s!"{tag}: the searcher's cache has one owner at the call" r.own.searcherCache
    check s!"{tag}: the sink's cache has one owner at the call" r.own.sinkCache
    check s!"{tag}: the sink has one owner at the call" r.own.sink
    for k in [0:8] do
      match r.before[k]!, r.after[k]! with
      | some b, some a =>
        let kn := slotNames[k]!
        if a.states != b.states then growthFiles := growthFiles + 1
        -- New transitions, no state added and no clear: nothing was pushed or rebuilt, so the
        -- table must be the same array: written in place.
        if a.misses > b.misses && a.states == b.states && a.clears == b.clears then
          checked := checked + 1
          if prevCleared[k]! then postClear := postClear + 1
          check s!"{tag}: {kn} table written in place (not copied) by {a.misses - b.misses} new transition(s)"
            (r.addrBefore[k]! == r.addrAfter[k]!)
        prevCleared := prevCleared.set! k (a.clears > b.clears)
        totalClears := totalClears.set! k a.clears
        peakMem := peakMem.set! k (max peakMem[k]! a.mem)
        -- Rust's accounting: the cache never holds more than its capacity.
        check s!"{tag}: {kn} memoryUsage {a.mem} within the capacity {caps[k]!}" (a.mem ≤ caps[k]!)
      | _, _ => pure ()
    if r.file % tableEvery == 0 || r.file == rows.size - 1 then
      IO.println s!"  [lazy worker {name}] file {r.file}: {" | ".intercalate (r.after.toList.map fmt)}"
  let last := rows.back?.map (·.after) |>.getD #[]
  IO.println s!"  [lazy worker {name}] after {rows.size} files: clears {totalClears}, peak memoryUsage {peakMem}; {checked} table writes checked in place ({postClear} in the file after a clear); last row: {" | ".intercalate (last.toList.map fmt)}"
  let _ := growthFiles
  return (checked, postClear, growthFiles, totalClears)

/-- A limit that builds the lazy DFA and makes its caches clear: three times the larger of the
two halves' minimum capacities (the minimum itself gives up for good after the third clear: the
cache then stands at 7 states, and no file is left to take a new transition). -/
def smallLimit : TestM Nat := do
  let m ← mkMatcherWith (1000 * (1 <<< 20))
  match Tests.AutomataMetaHybrid.hybridOf m.regex with
  | some h =>
    let (a, b) := Tests.AutomataMetaHybrid.minima h
    return 3 * max a b
  | none => fail "lazy worker: the pattern" "no lazy DFA"; return 0

def run : TestM Unit := do
  let mut g : Rng := { state := 0x1A2B3C4D5E }
  let mut files := #[]
  for _ in [0:60] do
    let (f, g') := genFile g
    files := files.push f
    g := g'
  -- A large limit: no clear.
  let (checkedBig, _, _, clearsBig) ← profile "large limit" (1000 * (1 <<< 20)) files 6
  checkEq "lazy worker large limit: no cache was cleared" (clearsBig.foldl (· + ·) 0) 0
  check s!"lazy worker large limit: table writes checked in place: {checkedBig}, at least 20" (checkedBig ≥ 20)
  -- A small limit: clears happen.
  let small ← smallLimit
  let (checkedSmall, postClear, _, clearsSmall) ← profile "small limit" small files 6
  check s!"lazy worker small limit: caches were cleared ({clearsSmall})" (clearsSmall.any (· > 0))
  check s!"lazy worker small limit: table writes checked in place: {checkedSmall}, at least 10" (checkedSmall ≥ 10)
  check s!"lazy worker small limit: writes checked in the file after a clear: {postClear}, at least 1" (postClear ≥ 1)

/-! ### The CLI cases of `testdata/diff/later-dfa.sh`

`--dfa-size-limit` reaches the lazy DFA as `hybridCacheCapacity` through `HiArgs`, the matcher
builder and grep-regex's `to_regex`. The limits the case file uses are derived here from that
chain (not guessed): the boundary is the larger of the forward and the reverse NFA's minimum
capacity, from the configuration the CLI really builds (`-w` and all), and the file is searched
by the real worker to see what the limits do. The case file's lines are checked to hold the
numbers. -/

def dfaDir : String := "testdata/fixtures/dfa/"

def cliMatcher (args : List String) : TestM (Option PatternMatcher) := do
  match ← Tests.HiArgs.hi args with
  | .error e => fail s!"cli {args}" e; return none
  | .ok h =>
    match h.matcher with
    | .ok m => return some m
    | .error e => fail s!"cli {args}" e; return none

/-- The boundary: the larger of the minima, for the matcher the CLI builds for `args`. -/
def boundary (args : List String) : TestM (Option Nat) := do
  let some m ← cliMatcher args | return none
  match Tests.AutomataMetaHybrid.hybridOf m.regex with
  | some h => let (a, b) := Tests.AutomataMetaHybrid.minima h; return some (max a b)
  | none => fail s!"cli {args}" "no lazy DFA"; return none

/-- Search one file with a worker of the matcher: the output, the worker. -/
def searchOne (m : PatternMatcher) (path : String) : IO (String × SearchWorker) := do
  let ((w, _), out, _) ← capture ((mkWorker m .standard).search (hayOf path))
  return (out, w)

/-- What the lazy DFA caches of a worker hold after a file: clears (searcher forward, sink forward),
searches run on the PikeVM (searcher, sink), and whether the caches have a lazy DFA. -/
def outcome (w : SearchWorker) : Nat × Nat × Nat × Nat × Bool :=
  let fc (c : PatternCache) : Nat := match c.regex.hybrid with | some h => h.forward.clearCount | none => 0
  (fc w.searcherCache, fc w.sinkCache, w.searcherCache.regex.nofail, w.sinkCache.regex.nofail,
   w.searcherCache.regex.hybrid.isSome)

def cliBoundaryTests : TestM Unit := do
  let caseFile ← IO.FS.readFile "testdata/diff/later-dfa.sh"
  let inCases (line : String) : TestM Unit :=
    check s!"cli cases: later-dfa.sh has the line `{line}`" ((caseFile.splitOn "\n").contains line)
  -- The pattern of the growth workload: a lazy DFA of up to 128 states, and a haystack of 400 lines.
  let ab := dfaDir ++ "ab.txt"
  let pat := pattern
  if let some b ← boundary ["--dfa-size-limit", "1000M", pat, ab] then
    IO.println s!"  [cli dfa limit] boundary for {pat}: {b} (the larger of the forward and reverse minima)"
    -- Below the minimum: no lazy DFA, from the CLI's own matcher; at it: one.
    if let some m ← cliMatcher ["--dfa-size-limit", toString (b - 1), pat, ab] then
      check "cli below the minimum: no lazy DFA" (Tests.AutomataMetaHybrid.hybridOf m.regex).isNone
      let (out, w) ← searchOne m ab
      let (_, _, nf, nfs, hy) := outcome w
      check "cli below the minimum: searched on the PikeVM" (nf > 0 && nfs > 0 && !hy)
      let (out0, _) ← searchOne (← cliMatcher ["--dfa-size-limit", "0", pat, ab]).get! ab
      checkEq "cli below the minimum: the output is the no-lazy-DFA output" out out0
    if let some m ← cliMatcher ["--dfa-size-limit", toString b, pat, ab] then
      check "cli at the minimum: a lazy DFA" (Tests.AutomataMetaHybrid.hybridOf m.regex).isSome
    -- A little above the minimum, on this haystack: the caches are cleared, and the output is as
    -- with no lazy DFA at all.
    let l := b + b / 4
    if let some m ← cliMatcher ["--dfa-size-limit", toString l, pat, ab] then
      check "cli a little above the minimum: a lazy DFA" (Tests.AutomataMetaHybrid.hybridOf m.regex).isSome
      let (out, w) ← searchOne m ab
      let (cs, ck, nf, nfs, _) := outcome w
      IO.println s!"  [cli dfa limit] limit {l}: searcher forward cache cleared {cs} times, sink's {ck}; PikeVM searches (searcher {nf}, sink {nfs})"
      check "cli a little above the minimum: the searcher's cache was cleared" (cs > 0)
      check "cli a little above the minimum: the sink's cache was cleared" (ck > 0)
      let (out0, _) ← searchOne (← cliMatcher ["--dfa-size-limit", "0", pat, ab]).get! ab
      checkEq "cli a little above the minimum: the output is the no-lazy-DFA output" out out0
    inCases s!"t --dfa-size-limit {b - 1} -c '{pat}' ab.txt"
    inCases s!"t --dfa-size-limit {b - 1} -n '{pat}' ab.txt"
    inCases s!"t --dfa-size-limit {b + b / 4} -c '{pat}' ab.txt"
    inCases s!"t --dfa-size-limit {b + b / 4} -n '{pat}' ab.txt"
  -- `-w` on a file that is not ASCII: the Unicode word boundary makes the lazy DFA quit.
  let uni := dfaDir ++ "uni.txt"
  if let some m ← cliMatcher ["-w", "foo", uni] then
    check "cli -w: a lazy DFA is built" (Tests.AutomataMetaHybrid.hybridOf m.regex).isSome
    let (out, w) ← searchOne m uni
    let (_, _, nf, nfs, _) := outcome w
    IO.println s!"  [cli dfa limit] -w on uni.txt: PikeVM searches (searcher {nf}, sink {nfs})"
    check "cli -w on non-ASCII: the lazy DFA quit and the PikeVM answered (searcher)" (nf > 0)
    check "cli -w on non-ASCII: the lazy DFA quit and the PikeVM answered (sink)" (nfs > 0)
    let (out0, _) ← searchOne (← cliMatcher ["--dfa-size-limit", "0", "-w", "foo", uni]).get! uni
    checkEq "cli -w on non-ASCII: the output is the no-lazy-DFA output" out out0
    -- ASCII only: no quit.
    let (_, wa) ← searchOne m (dfaDir ++ "ab.txt")
    let (_, _, nfa, _, _) := outcome wa
    checkEq "cli -w on ASCII: no quit, the lazy DFA answers" nfa 0
  inCases "t -w foo uni.txt"
  inCases "t -w -o foo uni.txt"


def runAll : TestM Unit := do
  run
  cliBoundaryTests

end Tests.SearchWorkerLazy
