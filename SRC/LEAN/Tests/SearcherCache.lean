import CODE.Leangrep.Searcher
import CODE.Leangrep.Printer
import Tests.Harness
import Tests.Matcher
import Tests.SearcherUtil
import Tests.SearcherFresh
import CODE.Leangrep.Core.Search

/-!
Suite `searcher-cache` (PLAN.md P17.6b, PR-12, A-22): the searcher and the printers keep the
matcher's cache. Each test uses the counting matcher of P17.6a (`Tests/Matcher.lean`: its cache
is the number of searches made on it) and checks that the cache handed back counts every search
of the run, on the fast path, the slow path, the multi-line path, and in the three printer sinks.
Each count is worked out by hand in the comment above it.

The haystack is five lines, `a`, `foo`, `b`, `foo bar` and `c`, for the pattern `foo`.
-/
namespace Tests.SearcherCache
open Tests
open Leangrep
open Leangrep.Searcher
open Leangrep.Matcher (LineTerminator)
open Leangrep.Printer
open Tests.Matcher (Counting CountErr)
open Tests.SearcherUtil (KitchenSink)

instance : ToString CountErr := ⟨fun _ => "count error"⟩

def hay : String := "a\nfoo\nb\nfoo bar\nc\n"

/-- The counting matcher for `foo`. -/
def mk (lineTerm : Option LineTerminator := none) (candidates := false) : Counting :=
  { re := Tests.Matcher.regex "foo", lineTerm, candidates }

/-- The same pattern on the searcher tests' matcher, whose cache is `Unit`: the reference output. -/
def plain (lineTerm : Option LineTerminator := none) : Tests.SearcherUtil.RegexMatcher :=
  (Tests.SearcherUtil.RegexMatcher.new "foo").setLineTerm lineTerm

def lf : Option LineTerminator := some (.byte '\n'.toUInt8)

/-- `searchSlice` of `hay` on the cache `c0`: the sink's text and the cache handed back. -/
def sliceRun (cfg : Config) (m : Counting) (c0 : Nat) : String × Nat :=
  match Id.run (cfg.build.searchSlice m c0 hay.toUTF8 KitchenSink.new) with
  | .ok (sink, c) => (sink.asString, c)
  | .error e => (s!"error: {e}", 0)

/-- `searchReader` of `hay` on the cache `c0`. -/
def readerRun (cfg : Config) (m : Counting) (c0 : Nat) : String × Nat :=
  match Id.run (cfg.build.searchReader m c0 ({ bytes := hay.toUTF8 } : SliceReader)
      KitchenSink.new) with
  | .ok (sink, c) => (sink.asString, c)
  | .error e => (s!"error: {e}", 0)

/-- The reference text: the same search on a matcher without a cache. -/
def reference (cfg : Config) (m : Tests.SearcherUtil.RegexMatcher) : String :=
  match Id.run (cfg.build.searchSliceFresh m hay.toUTF8 KitchenSink.new) with
  | .ok sink => sink.asString
  | .error e => s!"error: {e}"

/-- Both entry points, on a new cache and on one that already counts 10: the same text as the
reference (which must hold the lines `lines`, so that the check cannot pass on an empty result),
and the number of searches added to the count. The two entry points can differ: the reader's
decoder hands the first 3 bytes to the line buffer on their own (`a`, `\n` and the `f` of `foo`),
so the searcher sees the first line in a buffer of its own. -/
def path (name : String) (cfg : Config) (m : Counting) (ref : Tests.SearcherUtil.RegexMatcher)
    (lines : List String) (slice reader : Nat) : TestM Unit := do
  let expected := reference cfg ref
  for l in lines do
    check s!"{name}: the reference holds `{l}`" (expected.splitOn "\n" |>.contains l) expected
  for (entry, run, searches) in [("searchSlice", sliceRun cfg m, slice),
      ("searchReader", readerRun cfg m, reader)] do
    let (text, c) := run 0
    checkEq s!"{name} {entry}: text" text expected
    checkEq s!"{name} {entry}: cache counts every search" c searches
    let (text, c) := run 10
    checkEq s!"{name} {entry}: text, cache passed in" text expected
    checkEq s!"{name} {entry}: a cache passed in is continued" c (10 + searches)

def matchLines : List String := ["2:2:foo", "4:8:foo bar"]
def invertLines : List String := ["1:0:a", "3:6:b", "5:16:c"]

/-- The slow path: no line terminator, so every line is searched with `shortestMatch`, one search
each: `a`, `foo`, `b`, `foo bar`, `c`. The reader's first buffer holds `a` and the rest of the
lines come with the second, but each line is still searched once. -/
def slowPath : TestM Unit :=
  path "slow path" {} (mk) (plain) matchLines 5 5

/-- The fast path: `findCandidateLineWindow` finds a matching line, one search each, and the
last one finds none. From 0 it finds `foo` (1), from the end of that line `foo bar` (2), and from
the end of that one `c` has none (3). The reader's first buffer is `a` alone: one search that
finds none, then the three of the rest (4). -/
def fastPath : TestM Unit :=
  path "fast path" {} (mk lf) (plain lf) matchLines 3 4

/-- The fast path with candidates: the two lines found are candidates, and each is confirmed with
`isMatch`, one more search apiece: 3 + 2, and 4 + 2 for the reader. -/
def fastPathCandidates : TestM Unit :=
  path "fast path, candidates" {} (mk lf (candidates := true)) (plain lf) matchLines 5 6

/-- The multi-line path: `find` is one search from the position, the match's end for the next.
From 0 it finds `foo` (1), from its end `foo bar` (2), from the end of that `c` has none (3). The
reader reads everything first, so it is the same. -/
def multiLinePath : TestM Unit :=
  path "multi-line path" ({ multiLine := true } : Config) (mk) (plain) matchLines 3 3

/-- The same with `-v`: the slow path searches every line once (5), the fast path (inverted) makes
one search per match found and one that finds none, as above (3, and 4 for the reader), and the
multi-line path the same three. -/
def invertedPaths : TestM Unit := do
  path "slow path, invert" ({ invertMatch := true } : Config) (mk) (plain) invertLines 5 5
  path "fast path, invert" ({ invertMatch := true } : Config) (mk lf) (plain lf) invertLines 3 4
  path "multi-line path, invert" ({ multiLine := true, invertMatch := true } : Config) (mk) (plain)
    invertLines 3 3

/-! ## The printers' sinks -/

/-- A sink's searches, in a slow-path search (the searcher makes 5 of its own): the sink searches
each matching line (`foo`, `foo bar`) as `findIterAt` does, one search finds the match and one the
end, so 4 in all, on a cache that starts at 100. -/
def sinkCounts : TestM Unit := do
  let m := mk
  let cfg : Config := {}
  -- Standard, with `--column`: the matches of a line are needed.
  let standard := ({ column := true } : StandardConfig).build {}
  let run (sink : StandardSink Counting Nat) (c0 : Nat) :=
    Id.run (cfg.build.searchSlice m c0 hay.toUTF8 sink)
  let .ok (sink1, c1) := run (standard.sink m 100) 10
    | fail "standard sink" "the search failed"
  checkEq "standard sink: the searcher's cache" c1 15
  checkEq "standard sink: the sink's cache counts its searches" sink1.cache (some 104)
  -- Another search on the sink and on the caches handed back: both go on counting.
  let .ok (sink2, c2) := run sink1 c1
    | fail "standard sink" "the second search failed"
  checkEq "standard sink, second search: the searcher's cache" c2 20
  checkEq "standard sink, second search: the sink's cache" sink2.cache (some 108)
  -- Without `--column` and the rest, the matches are not needed: the sink searches nothing.
  let plainStd := (({} : StandardConfig).build {}).sink m 100
  let .ok (sink, c) := run plainStd 10 | fail "standard sink, no granularity" "failed"
  checkEq "standard sink, no granularity: the sink's cache" sink.cache (some 100)
  checkEq "standard sink, no granularity: the searcher's cache" c 15
  -- `--replace`: the matches (4) and then the replacement of each matching line, a capture
  -- search that finds the match and one that finds the end (4 more).
  let replacing := ({ replacement := some "X".toUTF8 } : StandardConfig).build {}
  let .ok (sink, _) := run (replacing.sink m 100) 10 | fail "standard sink, replace" "failed"
  checkEq "standard sink, replace: the sink's cache" sink.cache (some 108)
  -- Summary with statistics: the sink searches each matching line; without, it searches nothing.
  let summary := ({ stats := true } : SummaryConfig).build {}
  let .ok (sink, c) := Id.run (cfg.build.searchSlice m 10 hay.toUTF8 (summary.sink m 100))
    | fail "summary sink" "failed"
  checkEq "summary sink, stats: the sink's cache" sink.cache (some 104)
  checkEq "summary sink, stats: the searcher's cache" c 15
  let summary := ({} : SummaryConfig).build {}
  let .ok (sink, _) := Id.run (cfg.build.searchSlice m 10 hay.toUTF8 (summary.sink m 100))
    | fail "summary sink, no stats" "failed"
  checkEq "summary sink, no stats: the sink's cache" sink.cache (some 100)
  -- JSON always records the matches.
  let json := ({} : JSONConfig).build {}
  let .ok (sink, c) := Id.run (cfg.build.searchSlice m 10 hay.toUTF8 (json.sink m 100))
    | fail "json sink" "failed"
  checkEq "json sink: the sink's cache" sink.cache (some 104)
  checkEq "json sink: the searcher's cache" c 15
  -- The sink on the fast path: the searcher's count is the fast path's (3), the sink's the same 4.
  let m := mk lf
  let .ok (sink, c) := Id.run (cfg.build.searchSlice m 10 hay.toUTF8 (standard.sink m 100))
    | fail "standard sink, fast path" "failed"
  checkEq "standard sink, fast path: the searcher's cache" c 13
  checkEq "standard sink, fast path: the sink's cache" sink.cache (some 104)

/-! ## One owner during every search

The cache is copied at its first write when anyone else holds it, and a search that is handed one
that is shared pays for it (P12.3). This matcher's cache is an object whose count of shared
searches goes up each time a search finds the cache it was given held by someone else
(`isExclusiveUnsafe`). Every path and sink must leave it at 0: the core, the sinks and
`DrainSink` take the cache out of what holds it before they search. -/

@[noinline] unsafe def exclImpl {α : Type} (a : @& α) : Bool := isExclusiveUnsafe a
/-- Is this the only reference to the object? -/
@[implemented_by exclImpl, never_extract] opaque excl {α : Type} (a : @& α) : Bool

/-- The cache of `ExclM`: the searches made, and how many of them found it shared. -/
structure ExclCache where
  n : Nat
  shared : Nat
  deriving Repr

/-- `Counting` over a cache that watches who holds it. Its searches update the cache they are given
(`{ c with .. }`), as `RegexMatcher`'s do: a parameter that is only read would be borrowed, and a
borrowed cache is never copied, whoever holds it. -/
structure ExclM where
  base : Counting
  /-- The first search's number is `zero + 1`: a value of the matcher, so that a new cache is an
  object of its own, not a constant (a constant is shared and never exclusive). -/
  zero : Nat := 0

/-- A new cache. Every call makes an object of its own (`never_extract`: two calls are not
merged into one, which two searches would then share). -/
@[never_extract, noinline] def freshExcl (m : ExclM) : ExclCache := { n := m.zero, shared := 0 }

instance : Leangrep.Matcher ExclM Tests.Matcher.RegexCaptures CountErr ExclCache where
  newCache m := freshExcl m
  findAt m haystack pos c :=
    let shared := if excl c then c.shared else c.shared + 1
    ({ c with n := c.n + 1, shared }, (Tests.Matcher.countingFindAt m.base haystack pos 0).2)
  newCaptures m := .ok ⟨m.base.re.createCaptures⟩
  capturesAt m haystack pos caps c :=
    let shared := if excl c then c.shared else c.shared + 1
    let r := m.base.re.searchCaptures ((Leangrep.RegexAutomata.Input.new haystack).setRange pos)
      caps.caps
    ({ c with n := c.n + 1, shared }, .ok (⟨r⟩, r.isMatch))
  lineTerminator m := m.base.lineTerm
  findCandidateLine m haystack c :=
    let shared := if excl c then c.shared else c.shared + 1
    let r := (Tests.Matcher.countingFindAt m.base haystack 0 0).2
    ({ c with n := c.n + 1, shared }, r.map (·.map fun mat =>
      if m.base.candidates then .candidate mat.end else .confirmed mat.end))

def exclM (lineTerm : Option LineTerminator := none) (candidates := false) : ExclM :=
  { base := mk lineTerm candidates }

/-- `searchSlice` and `searchReader` on a new cache: how many searches were made, how many of
them found the cache shared. -/
def ownerRuns (cfg : Config) (m : ExclM) : List (String × Nat × Nat) :=
  let sl := match Id.run (cfg.build.searchSlice m (freshExcl m) hay.toUTF8 KitchenSink.new) with
    | .ok (_, c) => (c.n, c.shared)
    | .error _ => (0, 1)
  let rd := match Id.run (cfg.build.searchReader m (freshExcl m) ({ bytes := hay.toUTF8 } : SliceReader)
      KitchenSink.new) with
    | .ok (_, c) => (c.n, c.shared)
    | .error _ => (0, 1)
  [("searchSlice", sl), ("searchReader", rd)].map fun (e, n, s) => (e, n, s)

-- The probes keep the object (return it), so that the parameter is owned: a borrowed one is not
-- a reference, and would read as one holder less.
@[noinline] def probeLone (c : ExclCache) : Bool × ExclCache := (excl c, c)
@[noinline] def probeShared (c : ExclCache) (held : Array ExclCache) : Bool × Nat × ExclCache :=
  (excl c, held.size, c)

def owners : TestM Unit := do
  -- The probe itself: an object held by two is shared (the array holds it besides the argument).
  check "probe: a lone object is exclusive" (probeLone (freshExcl exclM)).1
  let c := freshExcl exclM
  let (shared, size, _) := probeShared c #[c]
  check "probe: an object another holds is not exclusive" (!shared && size == 1)
  for (name, cfg, m) in [
      ("slow path", ({} : Config), exclM),
      ("fast path", ({} : Config), exclM lf),
      ("fast path, candidates", ({} : Config), exclM lf (candidates := true)),
      ("multi-line path", ({ multiLine := true } : Config), exclM),
      ("slow path, invert", ({ invertMatch := true } : Config), exclM),
      ("fast path, invert", ({ invertMatch := true } : Config), exclM lf),
      ("multi-line path, invert", ({ multiLine := true, invertMatch := true } : Config), exclM),
      ("fast path, context", ({ afterContext := 1, beforeContext := 1 } : Config), exclM lf),
      ("slow path, max count", ({ maxMatches := some 1 } : Config), exclM)] do
    for (entry, n, shared) in ownerRuns cfg m do
      check s!"owner {name} {entry}: searched" (n > 0)
      checkEq s!"owner {name} {entry}: the cache is never shared during a search" shared 0

/-- The sinks and `DrainSink` (the one the worker uses): the sink's cache and the searcher's are
never shared during a search. -/
def sinkOwners : TestM Unit := do
  let m := exclM
  let cfg : Config := {}
  -- A sink alone, for each printer.
  let std := ({ column := true, replacement := some "X".toUTF8 } : StandardConfig).build {}
  let .ok (sink, c) := Id.run (cfg.build.searchSlice m (freshExcl m) hay.toUTF8 (std.sink m (freshExcl m)))
    | fail "owner standard sink" "failed"
  checkEq "owner standard sink: searcher's cache" c.shared 0
  checkEq "owner standard sink: sink's cache" (sink.cache.map (·.shared)) (some 0)
  check "owner standard sink: the sink searched" ((sink.cache.map (·.n)).getD 0 > 0)
  let sum := ({ stats := true } : SummaryConfig).build {}
  let .ok (sink, _) := Id.run (cfg.build.searchSlice m (freshExcl m) hay.toUTF8 (sum.sink m (freshExcl m)))
    | fail "owner summary sink" "failed"
  checkEq "owner summary sink: sink's cache" (sink.cache.map (·.shared)) (some 0)
  check "owner summary sink: the sink searched" ((sink.cache.map (·.n)).getD 0 > 0)
  let json := ({ replacement := some "X".toUTF8 } : JSONConfig).build {}
  let .ok (sink, _) := Id.run (cfg.build.searchSlice m (freshExcl m) hay.toUTF8 (json.sink m (freshExcl m)))
    | fail "owner json sink" "failed"
  checkEq "owner json sink: sink's cache" (sink.cache.map (·.shared)) (some 0)
  check "owner json sink: the sink searched" ((sink.cache.map (·.n)).getD 0 > 0)
  -- `DrainSink` over the standard sink, in `IO`, as the worker builds it.
  let take := fun sink : StandardSink ExclM ExclCache =>
    let (bytes, s) := sink.standard.takeOutput
    (bytes, { sink with standard := s })
  let drain := Leangrep.Core.SearchWorker.DrainSink.mk (std.sink m (freshExcl m)) take (fun _ => pure ())
  match ← cfg.build.searchSlice (m := IO) m (freshExcl m) hay.toUTF8 drain with
  | .error e => fail "owner drain sink" e
  | .ok (drain, c) =>
    checkEq "owner drain sink: searcher's cache" c.shared 0
    checkEq "owner drain sink: sink's cache" (drain.inner.cache.map (·.shared)) (some 0)
    check "owner drain sink: the sink searched" ((drain.inner.cache.map (·.n)).getD 0 > 0)

def run : TestM Unit := do
  slowPath
  fastPath
  fastPathCandidates
  multiLinePath
  invertedPaths
  sinkCounts
  owners
  sinkOwners

end Tests.SearcherCache
