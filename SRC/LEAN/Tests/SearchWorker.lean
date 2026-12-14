import CODE.Leangrep.Core.Main
import Tests.Harness

/-!
Suite `search-worker` (PLAN.md P17.6b, PR-12, A-22): the search worker keeps the matcher's caches
from file to file. The worker is the concrete one, with its real `RegexMatcher` (a pattern with
an inner literal, so that it has a `fastLineRegex` and a cache for it), searching real files.

- `successiveFiles`: three files through `SearchWorker.search`; each file's output is what a
  worker of its own gives for that file.
- `cachesPassThrough`: the caches each search starts with are the ones the worker kept from the
  one before (the searcher's, and the sink's, which is read back out of the sink), by object
  identity, and the worker returned holds the ones the search returned.
- `cachesHaveOneOwner`: at the start of each search the searcher's cache and the sink are held
  by no one else (`isExclusiveUnsafe`), which is what keeps a cache from being copied on its first
  write (P12.3).
- `recoverableError`: a read error between two good files, after the first file's output was
  written and some of the failing file's too, through `Core.main`: the order of the output, the
  message on stderr, the exit status, and the next file's matches.

The first four tests run the standard printer. `Other printer kinds` below repeats the first
three and the recovery test for the summary and the JSON printers, whose `searchWith` branches
repeat the same plumbing by hand (`Kind`, and `tag` in the check names; the standard printer's
names are as they were).

The probes (`addr`, `excl`) use `ptrAddrUnsafe` and `isExclusiveUnsafe`: test code is outside the
pure core.
-/
namespace Tests.SearchWorker
open Tests
open Leangrep
open Leangrep.Core
open Leangrep.Core.SearchWorker (SearchOutcome)
open Leangrep.Searcher
open Leangrep.Printer
open Leangrep.GrepRegex

/-! ## Probes -/

-- The probes are actions, so that the compiler cannot merge two of them (they are pure otherwise,
-- and `excl c` twice is one call).
@[noinline] unsafe def addrImpl {α : Type} (a : @& α) : BaseIO USize := pure (ptrAddrUnsafe a)
/-- The address of an object. -/
@[implemented_by addrImpl] opaque addr {α : Type} (a : @& α) : BaseIO USize

@[noinline] unsafe def exclImpl {α : Type} (a : @& α) : BaseIO Bool :=
  pure (isExclusiveUnsafe a)
/-- Is this the only reference to the object? -/
@[implemented_by exclImpl] opaque excl {α : Type} (a : @& α) : BaseIO Bool

/-- The printer kind of a worker under test. -/
inductive Kind where
  | standard | summary | json
  deriving BEq, Repr

/-- A prefix for the check names of the printers other than the standard one. -/
def Kind.tag : Kind → String
  | .standard => ""
  | .summary => "summary: "
  | .json => "json: "

/-- The sinks the worker's search is given: a `DrainSink` over the printer's sink. -/
abbrev DrainStd := SearchWorker.DrainSink (StandardSink PatternMatcher PatternCache)
abbrev DrainSum := SearchWorker.DrainSink (SummarySink PatternMatcher PatternCache)
abbrev DrainJson := SearchWorker.DrainSink (JSONSink PatternMatcher PatternCache)

@[noinline] unsafe def sinkCacheInfoImpl (k : Kind) {S : Type} (sink : @& S) :
    BaseIO (Option (USize × Bool × PatternCache)) :=
  -- `S` is `searchWith`'s type for the sink, which a closure cannot name: it is the `Drain...`
  -- type of the kind.
  let cache : Option PatternCache := match k with
    | .standard => (unsafeCast sink : DrainStd).inner.cache
    | .summary => (unsafeCast sink : DrainSum).inner.cache
    | .json => (unsafeCast sink : DrainJson).inner.cache
  match cache with
  | some c => pure (some (ptrAddrUnsafe c, isExclusiveUnsafe c, c))
  | none => pure none

/-- The address and exclusivity of the cache the sink of kind `k` holds, and the cache itself. -/
@[implemented_by sinkCacheInfoImpl] opaque sinkCacheInfo (k : Kind) {S : Type} (sink : @& S) :
    BaseIO (Option (USize × Bool × PatternCache))

/-! ## Fixtures -/

/-- A pattern with an inner literal (`Error`): the matcher has a `fastLineRegex`. -/
def pattern : String := r"\w+\s+Error\s+\w+"

def mkMatcher : IO PatternMatcher := do
  let b : RegexMatcherBuilder := { config := { lineTerminator := some (.byte '\n'.toUInt8) } }
  match b.build pattern with
  | .ok m => pure m
  | .error e => throw (IO.userError s!"the test pattern: {e}")

def a1 : String := "x Error y\nnone here\nfoo Error z\n"
def b1 : String := "Errors are\nq Error r\nzzz\n"
def c1 : String := "nothing\nlast Error line\n"

/-- The printer of a kind, set so that its sink searches too: `--column` for the standard one,
statistics for the summary (a count, whose sink then counts the matches of each matching line), and
the JSON printer always does. -/
def mkPrinter : Kind → Core.Printer
  | .standard => .standard (({ column := true } : StandardConfig).build {})
  | .summary => .summary (({ stats := true } : SummaryConfig).build {})
  | .json => .json (({} : JSONConfig).build {})

/-- A worker for the printer of the kind (the standard one by default). -/
def mkWorker (matcher : PatternMatcher) (kind : Kind := .standard) : SearchWorker :=
  ({} : SearchWorkerBuilder).build matcher Searcher.new (mkPrinter kind)
    { lineBuffered := true, ansi := false }

/-- `has_written` of the worker's printer. -/
def hasWritten (w : SearchWorker) : Bool :=
  match w.printer with
  | .standard s => s.hasWritten
  | .summary s => s.hasWritten
  | .json s => s.hasWritten

/-- The text without the `"elapsed":{...}` objects of the JSON printer, which differ from run to
run. -/
def normalize (out : String) : String :=
  match out.splitOn "\"elapsed\":{" with
  | [] => out
  | first :: rest =>
    first ++ String.join (rest.map fun part =>
      "\"elapsed\":{}" ++ String.ofList ((part.toList.dropWhile (· ≠ '}')).drop 1))

def hayOf (path : String) : Haystack :=
  { dent := { path, fileType := some .file, depth := 1 }, stripDotPrefix := false }

/-- Run `act` with stdout and stderr captured: its result, stdout, stderr. -/
def capture {α : Type} (act : IO α) : IO (α × String × String) := do
  let out ← IO.mkRef ({} : IO.FS.Stream.Buffer)
  let err ← IO.mkRef ({} : IO.FS.Stream.Buffer)
  let oldOut ← IO.setStdout (IO.FS.Stream.ofBuffer out)
  let oldErr ← IO.setStderr (IO.FS.Stream.ofBuffer err)
  let r ← try act finally
    discard <| IO.setStdout oldOut
    discard <| IO.setStderr oldErr
  let text (r : IO.Ref IO.FS.Stream.Buffer) : IO String :=
    return String.fromUTF8! (← r.get).data
  return (r, ← text out, ← text err)

/-- Three files in a fresh directory: `a.txt`, `b.txt`, `c.txt`. -/
def withFiles (act : System.FilePath → TestM Unit) : TestM Unit := do
  let td ← IO.FS.createTempDir
  IO.FS.writeFile (td / "a.txt") a1
  IO.FS.writeFile (td / "b.txt") b1
  IO.FS.writeFile (td / "c.txt") c1
  try act td finally IO.FS.removeDirAll td

/-- The output of one file searched by a worker that has searched nothing else. -/
def aloneOutput (matcher : PatternMatcher) (path : String) (kind : Kind := .standard) :
    IO String := do
  let (r, out, _) ← capture ((mkWorker matcher kind).search (hayOf path))
  let (_, outcome) := r
  match outcome with
  | .ok (.ok _) => pure (normalize out)
  | _ => pure "<failed>"

/-- The path as it is printed. -/
def lines (out : String) : List String := (out.splitOn "\n").filter (· ≠ "")

/-! ## Successive files -/

def successiveFilesOf (kind : Kind) : TestM Unit := do
  let t := kind.tag
  let matcher ← mkMatcher
  check s!"{t}worker fixture: the matcher has a fast-line regex" matcher.fastLineRegex.isSome
  withFiles fun td => do
    let paths := ["a.txt", "b.txt", "c.txt"].map fun (n : String) => td.toString ++ "/" ++ n
    let alone ← paths.mapM fun p => (monadLift (aloneOutput matcher p kind) : TestM String)
    -- The matches the patterns must find: two in `a`, one in `b`, one in `c`. The standard
    -- printer writes a line for each; the summary's count is one line a file; JSON writes a
    -- begin, the matches and an end.
    let expected : List Nat := match kind with
      | .standard => [2, 1, 1]
      | .summary => [1, 1, 1]
      | .json => [4, 3, 3]
    checkEq s!"{t}alone: number of lines" (alone.map (lines · |>.length)) expected
    let mut w := mkWorker matcher kind
    for (path, expected) in paths.zip alone do
      let ((w', outcome), out, err) ← capture (w.search (hayOf path))
      w := w'
      checkEq s!"{t}successive {path}: output is what a worker of its own gives"
        (normalize out) expected
      checkEq s!"{t}successive {path}: nothing on stderr" err ""
      match outcome with
      | .ok (.ok r) => check s!"{t}successive {path}: has_match" r.hasMatch
      | _ => fail s!"{t}successive {path}" "the search failed"
    -- The worker went on to search them again on the same caches.
    for (path, expected) in paths.zip alone do
      let ((w', _), out, _) ← capture (w.search (hayOf path))
      w := w'
      checkEq s!"{t}successive again {path}: output" (normalize out) expected

def successiveFiles : TestM Unit := successiveFilesOf .standard

/-! ## Caches pass from file to file -/

/-- What one search saw: the searcher's cache and the sink's cache it started with and ended
with. -/
structure Pass where
  searcherIn : USize
  searcherOut : USize
  sinkIn : Option USize
  sinkOut : Option USize

/-- The closure `searchWith` runs: it records addresses, and holds every cache it saw, so that no
address is reused by a new one. -/
def recording (kind : Kind) (held : IO.Ref (Array PatternCache)) (passes : IO.Ref (Array Pass))
    (searcher : Searcher) (matcher : PatternMatcher) (path : String) :
    {S : Type} → [Sink S IO] → S → PatternCache → LineBuffer →
      IO (Except SinkError (S × LineBuffer × PatternCache)) :=
  fun {S} [Sink S IO] sink cache lineBuffer => do
    let sinkIn ← sinkCacheInfo kind sink
    held.modify (·.push cache)
    if let some (_, _, c) := sinkIn then held.modify (·.push c)
    let searcherIn ← addr cache
    let r ← searcher.searchPath matcher cache path sink lineBuffer
    match r with
    | .error e => return .error e
    | .ok (sink, lineBuffer, cache) =>
      held.modify (·.push cache)
      let sinkOut ← sinkCacheInfo kind sink
      if let some (_, _, c) := sinkOut then held.modify (·.push c)
      let pass : Pass := ⟨searcherIn, ← addr cache, sinkIn.map (·.1), sinkOut.map (·.1)⟩
      passes.modify fun ps => ps.push pass
      return .ok (sink, lineBuffer, cache)

def cachesPassThroughOf (kind : Kind) : TestM Unit := do
  let t := kind.tag
  let matcher ← mkMatcher
  withFiles fun td => do
    let held ← IO.mkRef (#[] : Array PatternCache)
    let passes ← IO.mkRef (#[] : Array Pass)
    let mut w := mkWorker matcher kind
    -- What the worker holds before the first search.
    let mut searcherHeld ← addr w.searcherCache
    let mut sinkHeld ← addr w.sinkCache
    held.modify (·.push w.searcherCache |>.push w.sinkCache)
    let mut n := 0
    for name in ["a.txt", "b.txt", "c.txt", "a.txt"] do
      let path := (td / name).toString
      let searcher := w.searcher
      let m := w.matcher
      let ((w', outcome), _, _) ← capture
        (w.searchWith path (recording kind held passes searcher m path))
      w := w'
      match outcome with
      | .ok (.ok _) => pure ()
      | _ => fail s!"{t}passes {name}" "the search failed"
      let ps ← passes.get
      let some p := ps[n]? | fail s!"{t}passes {name}" "no pass recorded"; return
      checkEq s!"{t}passes {name}: the searcher starts with the cache the worker kept"
        p.searcherIn searcherHeld
      checkEq s!"{t}passes {name}: the sink starts with the cache the worker kept"
        p.sinkIn (some sinkHeld)
      checkEq s!"{t}passes {name}: the worker keeps the searcher's cache the search returned"
        (← addr w.searcherCache) p.searcherOut
      checkEq s!"{t}passes {name}: the worker keeps the sink's cache read back from the sink"
        (some (← addr w.sinkCache)) p.sinkOut
      searcherHeld ← addr w.searcherCache
      sinkHeld ← addr w.sinkCache
      n := n + 1

def cachesPassThrough : TestM Unit := cachesPassThroughOf .standard

/-! ## One owner -/

structure Own where
  searcherCache : Bool
  sinkCache : Bool
  sink : Bool

/-- The closure `searchWith` runs, noting at the start of each search whether the caches and the
sink have one owner. It keeps no reference to them (only booleans), so that it does not change
what it looks at. -/
def owning (kind : Kind) (own : IO.Ref (Array Own)) (searcher : Searcher) (matcher : PatternMatcher)
    (path : String) :
    {S : Type} → [Sink S IO] → S → PatternCache → LineBuffer →
      IO (Except SinkError (S × LineBuffer × PatternCache)) :=
  fun {S} [Sink S IO] sink cache lineBuffer => do
    let sinkExcl := match ← sinkCacheInfo kind sink with | some (_, e, _) => e | none => false
    let o : Own := { searcherCache := ← excl cache, sinkCache := sinkExcl, sink := ← excl sink }
    own.modify fun os => os.push o
    searcher.searchPath matcher cache path sink lineBuffer

/-- A reference to a cache that someone else holds is not exclusive; a lone one is. This checks
the probe itself. -/
def probeSanity (matcher : PatternMatcher) : TestM Unit := do
  let c := Matcher.newCache matcher
  check "probe: a lone cache is exclusive" (← excl c)
  let held := #[c]
  check "probe: a cache that another holds is not exclusive" (!(← excl c))
  check "probe: the holder is exclusive" (← excl held)

def cachesHaveOneOwnerOf (kind : Kind) : TestM Unit := do
  let t := kind.tag
  let matcher ← mkMatcher
  if kind == .standard then probeSanity matcher
  withFiles fun td => do
    let own ← IO.mkRef (#[] : Array Own)
    let mut w := mkWorker matcher kind
    for name in ["a.txt", "b.txt", "c.txt", "a.txt"] do
      let path := (td / name).toString
      let searcher := w.searcher
      let m := w.matcher
      let ((w', _), _, _) ← capture (w.searchWith path (owning kind own searcher m path))
      w := w'
    for (o, i) in (← own.get).toList.zipIdx do
      check s!"{t}owner {i}: the searcher's cache has one owner" o.searcherCache
      check s!"{t}owner {i}: the sink's cache has one owner" o.sinkCache
      check s!"{t}owner {i}: the sink has one owner" o.sink

def cachesHaveOneOwner : TestM Unit := cachesHaveOneOwnerOf .standard

/-! ## A read error between two files -/

/-- A reader that gives its first chunk, then fails: the search has written the first chunk's
matches by then. -/
structure FailingReader where
  first : ByteArray
  gave : Bool := false

instance : Reader FailingReader IO where
  read r _ :=
    if r.gave then pure (.error "injected read error")
    else pure (.ok (r.first, { r with gave := true }))

/-- What the driver handed the step: whether the worker and each of its caches had one owner. -/
structure Handed where
  worker : Bool
  searcherCache : Bool
  sinkCache : Bool

/-- The step of `Core.search` for the tests: `b.txt` is read through a reader that fails after
its first lines (the matching line among them, which is written), every other file as usual. It
notes whether the driver kept a reference to the worker it handed over (`seen`). -/
def failingStep (seen : IO.Ref (Array Handed)) (w : SearchWorker) (haystack : Haystack) :
    IO (SearchWorker × SearchOutcome) := do
  let h : Handed := { worker := ← excl w, searcherCache := ← excl w.searcherCache,
                      sinkCache := ← excl w.sinkCache }
  seen.modify fun hs => hs.push h
  if haystack.path.endsWith "b.txt" then
    let searcher := w.searcher
    let m := w.matcher
    w.searchWith haystack.path fun sink cache lineBuffer =>
      searcher.searchReaderWith m cache
        ({ first := "Errors are\nq Error r\n".toUTF8 } : FailingReader) sink lineBuffer
  else w.search haystack

/-- `Core.main` on `argv` with the step, its streams captured: exit code, stdout, stderr. -/
def mainWith (argv : List String) (step : SearchWorker → Haystack → IO (SearchWorker × SearchOutcome)) :
    IO (UInt32 × String × String) := do
  -- The flag is the process's: a failure here must not make a later suite's run exit with 2.
  Messages.erroredRef.set false
  let (code, out, err) ← try capture (Core.main argv step) finally Messages.erroredRef.set false
  return (code, out, err)

def recoverableError : TestM Unit := do
  withFiles fun td => do
    let p (name : String) := (td / name).toString
    let seen ← IO.mkRef (#[] : Array Handed)
    let base := ["--no-config", "--no-ignore", "--column", r"\w+\s+Error\s+\w+"]
    -- The same run with no failure: the output of `a.txt` then `c.txt`.
    let (code0, out0, err0) ← mainWith (base ++ [p "a.txt", p "c.txt"]) SearchWorker.search
    checkEq "no error: exit code" code0 0
    checkEq "no error: stderr" err0 ""
    let alone ← ["a.txt", "b.txt", "c.txt"].mapM fun n => do
      let ((_, _), out, _) ← capture ((mkWorker (← mkMatcher)).search (hayOf (p n)))
      pure out
    checkEq "no error: the output is a.txt's then c.txt's" out0 (alone[0]! ++ alone[2]!)
    -- With the failure on b.txt: a's output, the part of b's already written, c's output.
    let (code, out, err) ← mainWith (base ++ [p "a.txt", p "b.txt", p "c.txt"]) (failingStep seen)
    let partialB := (alone[1]!.splitOn "\n").filter (· ≠ "") |>.take 1
    check "failure: b.txt's first match is in the output" (partialB.length == 1) alone[1]!
    checkEq "failure: the output is a's, then b's first match, then c's"
      out (alone[0]! ++ (partialB.map (· ++ "\n") |> String.join) ++ alone[2]!)
    checkEq "failure: stderr is the message, with the path" err
      s!"leangrep: {p "b.txt"}: injected read error\n"
    checkEq "failure: the exit code is 2" code 2
    -- The driver handed over its worker without keeping it, before the failing file and after.
    let hs ← seen.get
    checkEq "failure: the step ran for each file" hs.size 3
    for (h, i) in hs.toList.zipIdx do
      check s!"failure: file {i}: the worker has one owner" h.worker
      check s!"failure: file {i}: the searcher's cache has one owner" h.searcherCache
      check s!"failure: file {i}: the sink's cache has one owner" h.sinkCache
    -- Each line of output once: nothing drained before the failure was written again.
    let ls := lines out
    checkEq "failure: no line is written twice" ls.eraseDups.length ls.length
    -- A failure on the first file and then good ones: the worker is as usable.
    let (code, out, err) ← mainWith (base ++ [p "b.txt", p "a.txt", p "c.txt"]) (failingStep seen)
    checkEq "failure first: the output" out
      ((partialB.map (· ++ "\n") |> String.join) ++ alone[0]! ++ alone[2]!)
    checkEq "failure first: stderr" err s!"leangrep: {p "b.txt"}: injected read error\n"
    checkEq "failure first: exit code" code 2

/-- The worker `searchWith` gives back after a failure: usable, with caches that work on the next
file, and the printer as it was before the failed file. What the failing file had written by then
depends on the printer: the standard one its first match, JSON its begin message and that match
(both drained after each event), the summary nothing (its count is written at the end). -/
def recoveredWorkerOf (kind : Kind) : TestM Unit := do
  let t := kind.tag
  let matcher ← mkMatcher
  withFiles fun td => do
    let p (name : String) := (td / name).toString
    let ((w1, o1), _, _) ← capture ((mkWorker matcher kind).search (hayOf (p "a.txt")))
    check s!"{t}recovered: the first file searched" (match o1 with | .ok (.ok _) => true | _ => false)
    check s!"{t}recovered: the printer has written after the first file" (hasWritten w1)
    let ((w2, o2), out2, _) ← capture (failingStep (← IO.mkRef #[]) w1 (hayOf (p "b.txt")))
    check s!"{t}recovered: the failing file gives its message"
      (match o2 with | .ok (.error "injected read error") => true | _ => false)
    match kind with
    | .standard =>
      check s!"{t}recovered: the failing file's first match was written"
        ((lines out2).length == 1 && out2.endsWith ":2:1:q Error r\n")
    | .json =>
      let ls := lines out2
      check s!"{t}recovered: the failing file's begin and first match were written"
        (ls.length == 2 && (ls[0]!.splitOn "\"type\":\"begin\"").length > 1
          && (ls[1]!.splitOn "\"type\":\"match\"").length > 1
          && (ls[1]!.splitOn "q Error r").length > 1) out2
    | .summary =>
      checkEq s!"{t}recovered: the failing file wrote nothing (its count comes at the end)" out2 ""
    check s!"{t}recovered: the printer is as it was before the failed file" (hasWritten w2)
    let ((_, o3), out3, _) ← capture (w2.search (hayOf (p "c.txt")))
    check s!"{t}recovered: the next file searched" (match o3 with | .ok (.ok r) => r.hasMatch | _ => false)
    checkEq s!"{t}recovered: the next file's output" (normalize out3)
      (← aloneOutput matcher (p "c.txt") kind)
    -- A failed first file: the printer reverts to what it was (nothing written), as when the
    -- driver kept the old worker.
    let w0 := mkWorker matcher kind
    let ((w, _), _, _) ← capture (failingStep (← IO.mkRef #[]) w0 (hayOf (p "b.txt")))
    check s!"{t}recovered: a failed first file leaves the printer as it was" (!hasWritten w)
    let ((_, o), out, _) ← capture (w.search (hayOf (p "a.txt")))
    check s!"{t}recovered: the file after a failed first file searched"
      (match o with | .ok (.ok r) => r.hasMatch | _ => false)
    checkEq s!"{t}recovered: and its output" (normalize out) (← aloneOutput matcher (p "a.txt") kind)

def recoveredWorker : TestM Unit := recoveredWorkerOf .standard

/-! ## Other printer kinds

`searchWith` repeats its plumbing for each printer (caches out of the worker, the sink's cache read
back, `recover ()`): the summary and the JSON branches get the tests of the standard one. -/

def otherKinds : TestM Unit := do
  for kind in [Kind.summary, Kind.json] do
    successiveFilesOf kind
    cachesPassThroughOf kind
    cachesHaveOneOwnerOf kind
    recoveredWorkerOf kind

def run : TestM Unit := do
  successiveFiles
  cachesPassThrough
  cachesHaveOneOwner
  recoverableError
  recoveredWorker
  otherKinds

end Tests.SearchWorker
