import CODE.Leangrep.GrepRegex
import CODE.Leangrep.Printer
import Tests.Harness
import Tests.PrinterStandard

/-!
Suite `printer-summary`: the tests of `ripgrep/crates/printer/src/summary.rs` (PLAN.md P6.4),
with Rust's names and expected texts. Each runs
`search_reader` over `SHERLOCK`, as the Rust tests do. Rust has no summary test with colour;
the checks named `color ...` are ours and expect what `rg --color always` printed (P11.2).
-/
namespace Tests.PrinterSummary
open Tests
open Leangrep
open Leangrep.Printer
open Leangrep.Searcher (SliceReader SinkError)
open Leangrep.GrepRegex (RegexMatcher RegexMatcherBuilder)
open Tests.PrinterStandard (SHERLOCK)

/-- Search `SHERLOCK` for `pattern` with a sink of a summary printer built from `config`
(with `path`, if given), and return the sink after the search. -/
def searchSink (config : SummaryConfig) (pattern : String) (path : Option String := none)
    (searcher : Searcher.Config := {}) (haystack : String := SHERLOCK) (ansi := false) :
    Except SinkError (SummarySink RegexMatcher GrepRegex.RegexCache) := do
  let matcher ← (RegexMatcherBuilder.new.build pattern).mapError toString
  let printer := config.build { ansi }
  let sink := match path with
    | some p => printer.sinkWithPath matcher (Matcher.newCache matcher) p
    | none => printer.sink matcher (Matcher.newCache matcher)
  Id.run (searcher.build.searchReaderFresh matcher ({ bytes := haystack.toUTF8 } : SliceReader) sink)

/-- `printer_contents` after the search, or the error with `error: ` in front. -/
def contents (config : SummaryConfig) (pattern : String) (path : Option String := none)
    (searcher : Searcher.Config := {}) (haystack : String := SHERLOCK) (ansi := false) : String :=
  match searchSink config pattern path searcher haystack ansi with
  | .ok s => String.fromUTF8! s.summary.wtr.wtr.bytes
  | .error e => s!"error: {e}"

def isErr : Except ε α → Bool
  | .error _ => true
  | .ok _ => false

def run : TestM Unit := do
  check "path_with_match_error" (isErr (searchSink { kind := .pathWithMatch } "Watson"))
  check "path_without_match_error" (isErr (searchSink { kind := .pathWithoutMatch } "Watson"))
  checkEq "path_with_match_error: message"
    (contents { kind := .pathWithMatch } "Watson")
    "error: output kind PathWithMatch requires a file path"
  checkEq "count_no_path" (contents { kind := .count } "Watson") "2\n"
  checkEq "count_no_path_even_with_path"
    (contents { kind := .count, path := false } "Watson" "sherlock") "2\n"
  checkEq "count_path" (contents { kind := .count } "Watson" "sherlock") "sherlock:2\n"
  checkEq "count_path_with_zero"
    (contents { kind := .count, excludeZero := false } "NO MATCH" "sherlock") "sherlock:0\n"
  checkEq "count_path_without_zero"
    (contents { kind := .count, excludeZero := true } "NO MATCH" "sherlock") ""
  checkEq "count_path_field_separator"
    (contents { kind := .count, separatorField := "ZZ".toUTF8 } "Watson" "sherlock")
    "sherlockZZ2\n"
  checkEq "count_path_terminator"
    (contents { kind := .count, pathTerminator := some 0 } "Watson" "sherlock")
    "sherlock\x002\n"
  checkEq "count_path_separator"
    (contents { kind := .count, separatorPath := some '\\'.toUInt8 } "Watson"
      "/home/andrew/sherlock")
    "\\home\\andrew\\sherlock:2\n"
  checkEq "count_max_matches"
    (contents { kind := .count } "Watson" none { maxMatches := some 1 }) "1\n"
  checkEq "count_matches"
    (contents { kind := .countMatches } "Watson|Sherlock" "sherlock") "sherlock:4\n"
  checkEq "path_with_match_found"
    (contents { kind := .pathWithMatch } "Watson" "sherlock") "sherlock\n"
  checkEq "path_with_match_not_found"
    (contents { kind := .pathWithMatch } "ZZZZZZZZ" "sherlock") ""
  checkEq "path_without_match_found"
    (contents { kind := .pathWithoutMatch } "ZZZZZZZZZ" "sherlock") "sherlock\n"
  checkEq "path_without_match_not_found"
    (contents { kind := .pathWithoutMatch } "Watson" "sherlock") ""
  -- quiet: there are 3 matching lines, but Quiet quits after the first.
  let quiet := searchSink { kind := .quietWithMatch } "Watson|Sherlock" "sherlock"
  checkEq "quiet" (quiet.toOption.map fun s => String.fromUTF8! s.summary.wtr.wtr.bytes)
    (some "")
  checkEq "quiet: match_count" (quiet.toOption.map (·.matchCount)) (some 1)
  -- quiet_with_stats: there are 3 matching lines, and Quiet quits after the first unless
  -- statistics are asked for
  let quietStats := searchSink { kind := .quietWithMatch, stats := true } "Watson|Sherlock"
    "sherlock"
  checkEq "quiet_with_stats" (quietStats.toOption.map fun s =>
    (String.fromUTF8! s.summary.wtr.wtr.bytes, s.matchCount)) (some ("", 3))
  -- ours: the statistics of that search (Id's clock reads 0, so `elapsed` is 0)
  checkEq "quiet_with_stats: stats" (quietStats.toOption.bind (·.stats))
    (some { searches := 1, searchesWithMatch := 1, bytesSearched := SHERLOCK.utf8ByteSize,
            bytesPrinted := 0, matchedLines := 3, «matches» := 4 })
  checkEq "stats off, quiet" ((searchSink { kind := .quietWithMatch } "Watson|Sherlock"
    "sherlock").toOption.map (·.stats)) (some none)
  -- `count` does not need statistics; `count_matches` does and always has them
  checkEq "stats off, count" ((searchSink { kind := .count } "Watson") |>.toOption.map (·.stats))
    (some none)
  -- Rust's `finish` counts the bytes printed before it prints: `-c --stats` says 0
  let counted := searchSink { kind := .count, stats := true } "Watson|Sherlock" "sherlock"
  checkEq "count with stats: bytes_printed is taken before the count is written"
    (counted.toOption.bind (·.stats) |>.map (·.bytesPrinted)) (some 0)
  checkEq "count with stats: output" (counted.toOption.map fun s =>
    String.fromUTF8! s.summary.wtr.wtr.bytes) (some "sherlock:3\n")
  -- a multi-line match: `matched_lines` counts every line of it, `matches` the match
  let ml := searchSink { kind := .count, stats := true } "Sherlock\nHolmeses" none
    { multiLine := true }
  checkEq "count with stats, multi-line" (ml.toOption.bind (·.stats) |>.map fun st =>
    (st.matchedLines, st.«matches»)) (some (2, 1))
  -- a file squashed by binary detection still counts in the statistics
  let squashed := searchSink { kind := .count, stats := true } "a" none
    { binary := .quit 0 } "a\nb\x00a\n"
  checkEq "count with stats and binary quit: output" (squashed.toOption.map fun s =>
    String.fromUTF8! s.summary.wtr.wtr.bytes) (some "")
  checkEq "count with stats and binary quit: searches_with_match"
    (squashed.toOption.bind (·.stats) |>.map (·.searchesWithMatch)) (some 1)

  -- Colour, ours. rg --color always -c -H Sherlock sherlock
  checkEq "color count_path"
    (contents { kind := .count, colors := .defaultWithColor } "Sherlock" "sherlock"
      (ansi := true))
    "\x1B[0m\x1B[35msherlock\x1B[0m:2\n"
  -- rg --color always -l Sherlock sherlock
  checkEq "color path_with_match"
    (contents { kind := .pathWithMatch, colors := .defaultWithColor } "Sherlock" "sherlock"
      (ansi := true))
    "\x1B[0m\x1B[35msherlock\x1B[0m\n"
  -- A writer that takes no colour ignores the specifications.
  checkEq "color specs, no colour writer"
    (contents { kind := .count, colors := .defaultWithColor } "Sherlock" "sherlock")
    "sherlock:2\n"

  -- Not in Rust: has_match, binary data, the API value.
  checkEq "has_match: path_without_match"
    ((searchSink { kind := .pathWithoutMatch } "ZZZ" "x").toOption.map (·.hasMatch)) (some true)
  checkEq "has_match: count"
    ((searchSink { kind := .count } "ZZZ" "x").toOption.map (·.hasMatch)) (some false)
  checkEq "count_matches: two on one line"
    (contents { kind := .countMatches } "o" none) "28\n"
  -- The NUL lies past the first buffer fill, so the match is counted before it is seen.
  -- Expected: real rg 15.2.0 (`rg -j1 --no-mmap -c abc .` quits, `... abc f` converts).
  let big := "abc\n" ++ "".pushn 'a' 70000 ++ "\n\x00\n"
  checkEq "binary quit squashes the count"
    (contents { kind := .count } "abc" none { binary := .quit 0 } big) ""
  checkEq "binary convert keeps the count"
    (contents { kind := .count } "abc" none { binary := .convert 0 } big) "1\n"
  let p := api.summary.build { kind := .count } {}
  check "api: has_written before" (!api.summary.hasWritten p)

end Tests.PrinterSummary
