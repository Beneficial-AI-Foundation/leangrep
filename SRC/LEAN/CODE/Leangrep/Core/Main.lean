import CODE.Leangrep.Core.Flags.Parse
import CODE.Leangrep.Core.Flags.HiArgs
import CODE.Leangrep.Core.Flags.Doc.Help
import CODE.Leangrep.Core.Messages

/-!
Port of `ripgrep/crates/core/main.rs`: parse the arguments, then search, list files or list
types, and choose the exit code.

Deliberate differences from the Rust:

- Single-threaded only (D-009): `search_parallel` and `files_parallel` are not ported.
- `run` and the modes are in `ExceptT String IO`; an error is printed with `leangrep: ` and exits 2.
  A write error on stdout is an `IO.Error` thrown by `Cli.StandardStream.write`; `search`
  and `files` catch it where Rust matches on `BrokenPipe`, and `main` catches the rest, as
  `main.rs` does. Lean reports `EPIPE` as `resourceVanished` with code 32
  (`Cli.isBrokenPipe`).
- The walk's haystacks are a `Haystacks` value that `next` steps, where Rust has an iterator
  (`filter_map` over the walk, then `args.sort(...)`): `Haystacks.new` collects and sorts the
  walk first when `HiArgs.sortCollects` says so, as `sort` does, and otherwise streams it.
- The search worker (`Core/Search.lean`) comes back from `search` with the outcome, and the loop
  below passes it in without keeping it: the worker's caches and sink must have one owner
  while a file is searched (P17.6b). A failed file leaves the loop a usable worker.
- Times come from `IO.monoNanosNow` as nanoseconds (`started_at` is one), and the statistics go to
  the stream the printer writes to (Rust's `searcher.printer().get_mut()`); an error writing
  them is ignored, as Rust's `let _ =` does.
- `generate` (`--generate`, skip tier) is rejected by `checkSupported` before it is reached.
-/
namespace Leangrep.Core

open Leangrep.Core.Flags

/-- `eprint_nothing_searched`. -/
def eprintNothingSearched : IO Unit :=
  Messages.errMessage "No files were searched, which means leangrep probably applied a filter \
    you didn't expect.\nRunning with --debug will show why files are being skipped."

/-- The walker of `walk_builder()?.build()`, printing the `add_ignore` errors as
`ignore_message!` does. -/
def buildWalk (args : HiArgs) : IO Ignore.Walk := do
  let (walk, errs) ← args.walkBuilder.build args.globs args.types
  for err in errs do Messages.ignoreMessage (toString err)
  return walk

/-- `print_stats`: the statistics as text, or, for `--json`, as one more JSON message. `started`
is when ripgrep began working, on the monotonic clock. Errors are the caller's to ignore. -/
def printStats (mode : SearchMode) (stats : Printer.Stats) (started : Nat)
    (wtr : Cli.StandardStream) : IO Unit := do
  let elapsed : Printer.NiceDuration := ⟨(← IO.monoNanosNow) - started⟩
  if mode == .json then
    -- `serde_json::json!` builds a map with sorted keys at every level (`Jsont.lean`).
    wtr.write (s!"\{\"data\":\{\"elapsed_total\":".toUTF8 ++ elapsed.toJsonSorted
      ++ ",\"stats\":".toUTF8 ++ stats.toJsonSorted ++ "},\"type\":\"summary\"}\n".toUTF8)
  else
    wtr.write s!"
{stats.«matches»} matches
{stats.matchedLines} matched lines
{stats.searchesWithMatch} files contained matches
{stats.searches} files searched
{stats.bytesPrinted} bytes printed
{stats.bytesSearched} bytes searched
{stats.elapsed.fractionalSeconds} seconds spent searching
{elapsed.fractionalSeconds} seconds total
".toUTF8

/-- What `args.walk_builder()?.build().filter_map(build_from_result)` and then `args.sort(..)`
give: the haystacks to search, in order. The walk's errors are printed as they are met, so
for a sorted walk, all of them before the first haystack. -/
inductive Haystacks where
  | walk (walk : Ignore.Walk) (builder : HaystackBuilder)
  | sorted (rest : List Haystack)

namespace Haystacks

/-- `Iterator::next`. -/
partial def next : Haystacks → IO (Option Haystack × Haystacks)
  | .sorted [] => return (none, .sorted [])
  | .sorted (h :: rest) => return (some h, .sorted rest)
  | .walk w builder => do
    let (result, w) ← w.next
    let some result := result | return (none, .walk w builder)
    match ← builder.buildFromResult result with
    | some h => return (some h, .walk w builder)
    | none => next (.walk w builder)

/-- The walk, collected and sorted if `sort` reorders it. -/
def new (args : HiArgs) : IO Haystacks := do
  let builder := args.haystackBuilder
  let mut haystacks := Haystacks.walk (← buildWalk args) builder
  unless args.sortCollects do return haystacks
  let mut all := #[]
  repeat
    let (next, rest) ← haystacks.next
    haystacks := rest
    let some h := next | break
    all := all.push h
  return .sorted (← args.sortHaystacks all).toList

end Haystacks

/-- `search`: search every haystack the walk yields, in order. `step` searches one of them with
the worker; the default is `SearchWorker.search`, and a test passes one that fails on cue. -/
def search (args : HiArgs) (mode : SearchMode)
    (step : SearchWorker → Haystack → IO (SearchWorker × SearchWorker.SearchOutcome) := SearchWorker.search) :
    ExceptT String IO Bool := do
  let startedAt ← IO.monoNanosNow
  let mut haystacks ← Haystacks.new args
  let mut matched := false
  let mut searched := false
  let mut stats := args.stats
  let matcher ← ExceptT.mk (pure args.matcher)
  -- Not rg's: a benchmarking switch that turns off grep-regex's inner literals (TESTING.md
  -- section 6). Candidates are confirmed, so the output is the same either way. The spec
  -- `matcher_built_from_patterns` names it: the matcher without them is still `Built` (A-95).
  let matcher := if (← IO.getEnv "LEANGREP_NO_INNER_LITERALS").isSome
    then { matcher with fastLineRegex := none } else matcher
  let wtr ← args.stdout
  let printer ← ExceptT.mk (pure (args.printer mode { ansi := wtr.ansi }))
  let mut searcher := args.searchWorker matcher args.searcher printer wtr
  repeat
    let (next, haystacks') ← haystacks.next
    haystacks := haystacks'
    let some haystack := next | break
    searched := true
    -- `searcher` is passed in and replaced, not kept: the search owns the worker meanwhile.
    let (searcher', result) ← ExceptT.lift (step searcher haystack)
    searcher := searcher'
    match result with
    -- A broken pipe means graceful termination.
    | .error e =>
      if Cli.isBrokenPipe e then break
      Messages.errMessage s!"{haystack.path}: {e}"
      continue
    | .ok (.error err) =>
      Messages.errMessage s!"{haystack.path}: {err}"
      continue
    | .ok (.ok searchResult) =>
      matched := matched || searchResult.hasMatch
      if let some total := stats then
        let some one := searchResult.stats | unreachable! -- unreachable: a printer keeps statistics whenever `args.stats` is set
        stats := some (total + one)
    if matched && args.quitAfterMatch then break
  if args.hasImplicitPath && !searched then eprintNothingSearched
  if let some total := stats then
    try printStats mode total startedAt wtr catch _ => pure ()
  return matched

/-- `files`: print every haystack the walk yields. -/
def files (args : HiArgs) : ExceptT String IO Bool := do
  let mut haystacks ← Haystacks.new args
  let mut matched := false
  let wtr ← args.stdout
  let pathPrinter := args.pathPrinterBuilder.build { ansi := wtr.ansi }
  repeat
    let (next, haystacks') ← haystacks.next
    haystacks := haystacks'
    let some haystack := next | break
    matched := true
    if args.quitAfterMatch then break
    try wtr.write (pathPrinter.write haystack.path).wtr.bytes
    catch e =>
      -- A broken pipe means graceful termination. Any other error writing to stdout is
      -- bubbled up.
      if Cli.isBrokenPipe e then break
      throw (toString e)
  return matched

/-- `types`: print each file type definition; exit 1 if there are none. -/
def types (args : HiArgs) : IO UInt32 := do
  let mut count := 0
  let wtr ← args.stdout
  for def_ in args.types.definitions do
    count := count + 1
    wtr.write s!"{def_.name}: {", ".intercalate def_.globs.toList}\n".toUTF8
  return if count == 0 then 1 else 0

/-- `special`: help and version, printed to stdout with the trailing whitespace trimmed. -/
def special (mode : SpecialMode) : IO UInt32 := do
  let (output, exit) : String × UInt32 := match mode with
    | .helpShort => (Doc.Help.generateShort, 0)
    | .helpLong => (Doc.Help.generateLong, 0)
    | .versionShort => (Doc.Version.generateShort, 0)
    | .versionLong => (Doc.Version.generateLong, 0)
    -- --pcre2-version exits 1 when this build has no PCRE2 (always here).
    | .versionPCRE2 =>
      let (output, available) := Doc.Version.generatePcre2
      (output, if available then 0 else 1)
  -- Rust writes through `io::stdout()`, which is line buffered: a write error is seen here.
  let out ← IO.getStdout
  out.putStrLn output.trimAsciiEnd.toString
  out.flush
  return exit

/-- `run`: the exit code, from the parsed arguments. -/
def run (result : ParseResult HiArgs)
    (step : SearchWorker → Haystack → IO (SearchWorker × SearchWorker.SearchOutcome) := SearchWorker.search) :
    ExceptT String IO UInt32 := do
  let args ← match result with
    | .err err => throw err
    | .special mode => return ← special mode
    | .ok args => pure args
  let matched ← match args.mode with
    | .search m => if !args.matchesPossible then pure false else search args m step
    | .files => files args
    | .types => return ← types args
    | .generate _ => throw "--generate: flag is not supported"
  let errored ← Messages.errored
  return if matched && (args.quiet || !errored) then 0 else if errored then 2 else 1

/-- `main`: first what Rust's runtime does before `main` (`Cli.sanitizeStandardFds`). Then,
on a broken pipe, exit 0; on any other error, print it and exit 2. Then flush what is left
of stdout, ignoring errors, as Rust does when the program ends. -/
def main (argv : List String)
    (step : SearchWorker → Haystack → IO (SearchWorker × SearchWorker.SearchOutcome) := SearchWorker.search) :
    IO UInt32 := do
  Cli.sanitizeStandardFds
  let code ← try
      match ← (run (← parse argv) step).run with
      | .ok code => pure code
      | .error err =>
        Messages.eprintlnLocked err
        pure 2
    catch e =>
      if Cli.isBrokenPipe e then pure 0
      else
        Messages.eprintlnLocked (toString e)
        pure 2
  Cli.finish
  return code

end Leangrep.Core
