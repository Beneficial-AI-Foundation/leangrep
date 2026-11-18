import Leangrep

/-!
STUB (listed in PROGRESS.md; PLAN.md P6.5, replaced by P9.5): a thin end-to-end slice.
Accepts exactly `leangrep [-n] [-c] [-i] PATTERN FILE...` (short flags may be clustered and
may come after the pattern), plus the harness flags `-j1 --no-mmap`, which are ignored
(D-009). It wires matcher, searcher and printer with rg's defaults for explicit files and a
stdout that is not a terminal (`ripgrep/crates/core/flags/hiargs.rs`): no heading, no colour,
paths printed when there is more than one file, binary detection `convert` on NUL. The exit
code follows `main.rs`: 0 on a match without errors, 2 on any error, 1 otherwise.
-/
open Leangrep
open Leangrep.Printer
open Leangrep.GrepRegex (RegexMatcher RegexMatcherBuilder)

structure SliceArgs where
  lineNumber : Bool := false
  count : Bool := false
  ignoreCase : Bool := false
  positional : Array String := #[]

def parseArgs : List String → SliceArgs → Except String SliceArgs
  | [], a => .ok a
  | "-j1" :: rest, a | "--no-mmap" :: rest, a => parseArgs rest a
  | arg :: rest, a =>
    if arg.startsWith "-" && arg.length > 1 then
      arg.toList.tail.foldlM (init := a) (fun a c => match c with
        | 'n' => .ok { a with lineNumber := true }
        | 'c' => .ok { a with count := true }
        | 'i' => .ok { a with ignoreCase := true }
        | _ => .error s!"unsupported flag in the P6.5 slice: {arg}") >>= parseArgs rest
    else parseArgs rest { a with positional := a.positional.push arg }

def writeOut (bytes : ByteArray) : IO Unit := do
  let out ← IO.getStdout
  out.write bytes
  out.flush

/-- Search each path in turn; returns (any match, any error). -/
def runSearches (args : SliceArgs) (matcher : RegexMatcher) (paths : Array String) :
    IO (Bool × Bool) := do
  let searcher : Searcher := ({ lineNumber := args.lineNumber, binary := .convert 0 } :
    Searcher.Config).build
  let withPath := paths.size > 1
  let mut matched := false
  let mut errored := false
  if args.count then
    let mut printer := ({ kind := .count, path := withPath } : SummaryConfig).build {}
    for p in paths do
      match ← searcher.searchPath matcher p (printer.sinkWithPath matcher p) with
      | .ok sink =>
        matched := matched || sink.hasMatch
        let (bytes, pr) := sink.summary.takeOutput
        printer := pr
        writeOut bytes
      | .error e => IO.eprintln s!"rg: {p}: {e}"; errored := true
  else
    let mut printer := ({ path := withPath } : StandardConfig).build {}
    for p in paths do
      match ← searcher.searchPath matcher p (printer.sinkWithPath matcher p) with
      | .ok sink =>
        matched := matched || sink.hasMatch
        let (bytes, pr) := sink.standard.takeOutput
        printer := pr
        writeOut bytes
      | .error e => IO.eprintln s!"rg: {p}: {e}"; errored := true
  return (matched, errored)

def main (argv : List String) : IO UInt32 := do
  let args ← match parseArgs argv {} with
    | .ok a => pure a
    | .error e => IO.eprintln s!"rg: {e}"; return 2
  if args.positional.size < 2 then
    IO.eprintln "usage (P6.5 slice): leangrep [-n] [-c] [-i] PATTERN FILE..."
    return 2
  let builder : RegexMatcherBuilder := RegexMatcherBuilder.new.lineTerminator (some 10)
  let builder := { builder with
    config.multiLine := true, config.octal := false,
    config.caseInsensitive := args.ignoreCase, config.ban := some 0 }
  let matcher ← match builder.build args.positional[0]! with
    | .ok m => pure m
    | .error e => IO.eprintln s!"rg: {e}"; return 2
  let (matched, errored) ← runSearches args matcher (args.positional.extract 1)
  return if matched && !errored then 0 else if errored then 2 else 1
