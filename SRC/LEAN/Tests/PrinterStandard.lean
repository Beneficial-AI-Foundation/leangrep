import CODE.Leangrep.GrepRegex
import CODE.Leangrep.Printer.Standard
import CODE.Leangrep.Printer.IO
import Tests.Harness
import Tests.SearcherFresh

/-!
Suite `printer-standard`: the tests of `ripgrep/crates/printer/src/standard.rs` (PLAN.md P6.2,
P6.3), with Rust's names and expected texts. Each runs `search_reader` over `SHERLOCK`, as the
Rust tests do.

Colour (P11.2): Rust has one test with an ANSI writer, `regression_search_empty_with_crlf`.
The checks named `color ...` are ours; each expects what `rg --color always` printed for the
same search of a file `sherlock` holding `SHERLOCK` (the command is in the check's comment).
-/
namespace Tests.PrinterStandard
open Tests
open Leangrep
open Leangrep.Printer
open Leangrep.Searcher (SliceReader SinkError)
open Leangrep.GrepRegex (RegexMatcher RegexMatcherBuilder)

def SHERLOCK : String :=
  "For the Doctor Watsons of this world, as opposed to the Sherlock
Holmeses, success in the province of detective work must always
be, to a very large extent, the result of luck. Sherlock Holmes
can extract a clew from a wisp of straw or a flake of cigar ash;
but Doctor Watson has to have it taken out for him and dusted,
and exhibited clearly, with a label attached."

/-- Search `SHERLOCK` for `pattern` with a sink of `printer` (with `path`, if given), and
return the sink after the search. -/
def searchSink (searcher : Searcher.Config) (pattern : String) (printer : Standard)
    (path : Option String := none) (haystack : String := SHERLOCK)
    (mb : RegexMatcherBuilder := .new) : Except SinkError (StandardSink RegexMatcher GrepRegex.RegexCache) := do
  let matcher ← (mb.build pattern).mapError toString
  let sink := match path with
    | some p => printer.sinkWithPath matcher (Matcher.newCache matcher) p
    | none => printer.sink matcher (Matcher.newCache matcher)
  Id.run (searcher.build.searchReaderFresh matcher ({ bytes := haystack.toUTF8 } : SliceReader) sink)

/-- `searchSink`, then the printer back. -/
def search (searcher : Searcher.Config) (pattern : String) (printer : Standard)
    (path : Option String := none) (haystack : String := SHERLOCK)
    (mb : RegexMatcherBuilder := .new) : Except SinkError Standard :=
  (·.standard) <$> searchSink searcher pattern printer path haystack mb

/-- `printer_contents`, or the error with `error: ` in front. -/
def contents (r : Except SinkError Standard) : String :=
  match r with
  | .ok p => String.fromUTF8! p.wtr.wtr.bytes
  | .error e => s!"error: {e}"

def build (config : StandardConfig) : Standard := config.build {}

/-- A printer on termcolor's `Ansi` writer, with rg's default colours unless given. -/
def buildAnsi (config : StandardConfig) (colors : ColorSpecs := .defaultWithColor) : Standard :=
  { config with colors }.build { ansi := true }

/-- rg's `ColorSpecs` for these `--colors` values: after the defaults. -/
def userColors (specs : List String) : ColorSpecs :=
  .new (defaultColorSpecs ++ (specs.filterMap fun s => (UserColorSpec.fromStr s).toOption))

def noLineNumber : Searcher.Config := { lineNumber := false }

/-- Ours: colour, against rg's output. -/
def colorChecks : TestM Unit := do
  -- rg --color always -n -I Sherlock sherlock
  checkEq "color match"
    (contents (search {} "Sherlock" (buildAnsi {})))
    ("\x1B[0m\x1B[32m1\x1B[0m:For the Doctor Watsons of this world, as opposed to the " ++
      "\x1B[0m\x1B[1m\x1B[31mSherlock\x1B[0m\n" ++
      "\x1B[0m\x1B[32m3\x1B[0m:be, to a very large extent, the result of luck. " ++
      "\x1B[0m\x1B[1m\x1B[31mSherlock\x1B[0m Holmes\n")
  -- rg --color always -n --column -H Watson sherlock
  checkEq "color prelude"
    (contents (search {} "Watson" (buildAnsi { column := true }) "sherlock"))
    ("\x1B[0m\x1B[35msherlock\x1B[0m:\x1B[0m\x1B[32m1\x1B[0m:\x1B[0m16\x1B[0m:For the Doctor " ++
      "\x1B[0m\x1B[1m\x1B[31mWatson\x1B[0ms of this world, as opposed to the Sherlock\n" ++
      "\x1B[0m\x1B[35msherlock\x1B[0m:\x1B[0m\x1B[32m5\x1B[0m:\x1B[0m12\x1B[0m:but Doctor " ++
      "\x1B[0m\x1B[1m\x1B[31mWatson\x1B[0m has to have it taken out for him and dusted,\n")
  -- rg --color always --heading -H -n Sherlock sherlock
  checkEq "color heading"
    (contents (search {} "Sherlock" (buildAnsi { heading := true }) "sherlock"))
    ("\x1B[0m\x1B[35msherlock\x1B[0m\n" ++
      "\x1B[0m\x1B[32m1\x1B[0m:For the Doctor Watsons of this world, as opposed to the " ++
      "\x1B[0m\x1B[1m\x1B[31mSherlock\x1B[0m\n" ++
      "\x1B[0m\x1B[32m3\x1B[0m:be, to a very large extent, the result of luck. " ++
      "\x1B[0m\x1B[1m\x1B[31mSherlock\x1B[0m Holmes\n")
  -- rg --color always -N -I -C1 --colors highlight:bg:blue 'Holmeses|success' sherlock
  -- The matching line is highlighted between its matches; context lines are not.
  checkEq "color highlight"
    (contents (search { lineNumber := false, beforeContext := 1, afterContext := 1 }
      "Holmeses|success" (buildAnsi {} (userColors ["highlight:bg:blue"]))))
    ("For the Doctor Watsons of this world, as opposed to the Sherlock\n" ++
      "\x1B[0m\x1B[44m\x1B[0m\x1B[1m\x1B[31mHolmeses\x1B[0m\x1B[44m, " ++
      "\x1B[0m\x1B[1m\x1B[31msuccess\x1B[0m\x1B[44m in the province of detective work must " ++
      "always\x1B[0m\n" ++
      "be, to a very large extent, the result of luck. Sherlock Holmes\n")
  -- rg --color always -N -I -o 'Sherlock\s\w+|Doctor' sherlock
  checkEq "color only matching"
    (contents (search noLineNumber "Sherlock\\s\\w+|Doctor" (buildAnsi { onlyMatching := true })))
    ("\x1B[0m\x1B[1m\x1B[31mDoctor\x1B[0m\n" ++
      "\x1B[0m\x1B[1m\x1B[31mSherlock Holmes\x1B[0m\n" ++
      "\x1B[0m\x1B[1m\x1B[31mDoctor\x1B[0m\n")
  -- rg --color always -n -H --colors match:none Sherlock sherlock
  -- Without a match colour the line is written whole, as without colour.
  checkEq "color match none"
    (contents (search {} "Sherlock" (buildAnsi {} (userColors ["match:none"])) "sherlock"))
    ("\x1B[0m\x1B[35msherlock\x1B[0m:\x1B[0m\x1B[32m1\x1B[0m:For the Doctor Watsons of this " ++
      "world, as opposed to the Sherlock\n" ++
      "\x1B[0m\x1B[35msherlock\x1B[0m:\x1B[0m\x1B[32m3\x1B[0m:be, to a very large extent, the " ++
      "result of luck. Sherlock Holmes\n")
  -- rg --color always -N -I 'attached\.$' sherlock: the last line has no terminator.
  checkEq "color last line"
    (contents (search noLineNumber "attached\\.$" (buildAnsi {})))
    "and exhibited clearly, with a label \x1B[0m\x1B[1m\x1B[31mattached.\x1B[0m\n"
  -- The path of a binary message is coloured: rg --color always abc ./ on the file `f` of
  -- "binary message: quit, after a match" below.
  let big := "abc\n" ++ "".pushn 'a' 70000 ++ "\n\x00\n"
  checkEq "color binary message"
    (contents (search { noLineNumber with binary := .quit 0 } "abc" (buildAnsi {}) "./f"
      (haystack := big)))
    ("\x1B[0m\x1B[35m./f\x1B[0m:\x1B[0m\x1B[1m\x1B[31mabc\x1B[0m\n" ++
      "\x1B[0m\x1B[35m./f\x1B[0m: WARNING: stopped searching binary file after match " ++
      "(found \"\\0\" byte around offset 70005)\n")
  -- A writer that takes no colour ignores the specifications (termcolor's `NoColor`).
  checkEq "color specs, no colour writer"
    (contents (search {} "Watson" (build { column := true, colors := .defaultWithColor })
      "sherlock"))
    (contents (search {} "Watson" (build { column := true }) "sherlock"))
  -- Escape sequences are not counted: nothing but a colour setting is "nothing written".
  let p := buildAnsi {}
  let wtr := Termcolor.WriteColor.reset (Termcolor.WriteColor.setColor p.wtr p.config.colors.path)
  checkEq "color bytes are not counted" (wtr.count, wtr.wtr.bytes.size) (0, 13)
  -- Taking the output keeps the writer's kind.
  check "takeOutput keeps ansi" (p.takeOutput.2.wtr.wtr.ansi && !(build {}).takeOutput.2.wtr.wtr.ansi)
  -- Colour makes the printer ask for each match.
  checkEq "needs_match_granularity"
    [(buildAnsi {}).needsMatchGranularity, (build {}).needsMatchGranularity,
      (buildAnsi {} (userColors ["match:none"])).needsMatchGranularity,
      (build { colors := .defaultWithColor }).needsMatchGranularity]
    [true, false, false, false]

/-- The 28 multi-line tests of `standard.rs` (P11.7), under Rust's names. -/
def multiLineChecks : TestM Unit := do
  let ml : Searcher.Config := { multiLine := true }
  let mlNoNum : Searcher.Config := { multiLine := true, lineNumber := false }
  let dotZero := "(?s:.{0})"
  checkEq "trim_ascii_multi_line"
    (contents (search mlNoNum (dotZero ++ "Watson") (build { trimAscii := true, stats := true })
      (haystack := "   Watson")))
    "Watson\n"
  checkEq "line_number_multi_line"
    (contents (search ml "(?s)Watson.+Watson" (build {})))
    "1:For the Doctor Watsons of this world, as opposed to the Sherlock
2:Holmeses, success in the province of detective work must always
3:be, to a very large extent, the result of luck. Sherlock Holmes
4:can extract a clew from a wisp of straw or a flake of cigar ash;
5:but Doctor Watson has to have it taken out for him and dusted,
"
  checkEq "column_number_multi_line"
    (contents (search mlNoNum "(?s)Watson.+Watson" (build { column := true })))
    "16:For the Doctor Watsons of this world, as opposed to the Sherlock
16:Holmeses, success in the province of detective work must always
16:be, to a very large extent, the result of luck. Sherlock Holmes
16:can extract a clew from a wisp of straw or a flake of cigar ash;
16:but Doctor Watson has to have it taken out for him and dusted,
"
  checkEq "byte_offset_multi_line"
    (contents (search mlNoNum "(?s)Watson.+Watson" (build { byteOffset := true })))
    "0:For the Doctor Watsons of this world, as opposed to the Sherlock
65:Holmeses, success in the province of detective work must always
129:be, to a very large extent, the result of luck. Sherlock Holmes
193:can extract a clew from a wisp of straw or a flake of cigar ash;
258:but Doctor Watson has to have it taken out for him and dusted,
"
  checkEq "max_columns_multi_line"
    (contents (search mlNoNum "(?s)ash.+dusted" (build { maxColumns := some 63 })))
    "[Omitted long matching line]
but Doctor Watson has to have it taken out for him and dusted,
"
  checkEq "max_columns_multi_line_preview"
    (contents (search mlNoNum "(?s)clew|cigar ash.+have it|exhibited"
      (build { stats := true, maxColumns := some 46, maxColumnsPreview := true })))
    "can extract a clew from a wisp of straw or a f [... 1 more match]
but Doctor Watson has to have it taken out for [... 0 more matches]
and exhibited clearly, with a label attached.
"
  checkEq "max_matches_multi_line1"
    (contents (search { mlNoNum with maxMatches := some 1 } (dotZero ++ "Sherlock") (build {})))
    "For the Doctor Watsons of this world, as opposed to the Sherlock\n"
  checkEq "max_matches_multi_line2"
    (contents (search { mlNoNum with maxMatches := some 1 } "(?s)Watson.+?(Holmeses|clearly)"
      (build {})))
    "For the Doctor Watsons of this world, as opposed to the Sherlock
Holmeses, success in the province of detective work must always
"
  checkEq "max_matches_multi_line3"
    (contents (search { mlNoNum with maxMatches := some 1 } "line 2\\nline 3" (build {})
      (haystack := "line 2\nline 3 x\nline 2\nline 3\n")))
    "line 2\nline 3 x\n"
  checkEq "max_matches_multi_line4"
    (contents (search { mlNoNum with maxMatches := some 1 } "line 2\\nline 3|x\\nline 2\\n"
      (build {}) (haystack := "line 2\nline 3 x\nline 2\nline 3 x\n")))
    "line 2\nline 3 x\n"
  checkEq "only_matching_multi_line1"
    (contents (search ml (dotZero ++ "(Doctor Watsons|Sherlock)")
      (build { onlyMatching := true, column := true })))
    "1:9:Doctor Watsons\n1:57:Sherlock\n3:49:Sherlock\n"
  checkEq "only_matching_multi_line2"
    (contents (search ml "(?s)Watson.+?(Holmeses|clearly)"
      (build { onlyMatching := true, column := true })))
    "1:16:Watsons of this world, as opposed to the Sherlock
2:16:Holmeses
5:12:Watson has to have it taken out for him and dusted,
6:12:and exhibited clearly
"
  checkEq "only_matching_max_columns_multi_line1"
    (contents (search ml (dotZero ++ "(Doctor Watsons|Sherlock)")
      (build { onlyMatching := true, maxColumns := some 10, column := true })))
    "1:9:[Omitted long matching line]\n1:57:Sherlock\n3:49:Sherlock\n"
  checkEq "only_matching_max_columns_preview_multi_line1"
    (contents (search ml (dotZero ++ "(Doctor Watsons|Sherlock)")
      (build { onlyMatching := true, maxColumns := some 10, maxColumnsPreview := true,
               column := true })))
    "1:9:Doctor Wat [... 0 more matches]\n1:57:Sherlock\n3:49:Sherlock\n"
  checkEq "only_matching_max_columns_multi_line2"
    (contents (search ml "(?s)Watson.+?(Holmeses|clearly)"
      (build { onlyMatching := true, maxColumns := some 50, column := true })))
    "1:16:Watsons of this world, as opposed to the Sherlock
2:16:Holmeses
5:12:[Omitted long matching line]
6:12:and exhibited clearly
"
  checkEq "only_matching_max_columns_preview_multi_line2"
    (contents (search ml "(?s)Watson.+?(Holmeses|clearly)"
      (build { onlyMatching := true, maxColumns := some 50, maxColumnsPreview := true,
               column := true })))
    "1:16:Watsons of this world, as opposed to the Sherlock
2:16:Holmeses
5:12:Watson has to have it taken out for him and dusted [... 0 more matches]
6:12:and exhibited clearly
"
  let perMatch1 := "1:9:For the Doctor Watsons of this world, as opposed to the Sherlock
1:57:For the Doctor Watsons of this world, as opposed to the Sherlock
3:49:be, to a very large extent, the result of luck. Sherlock Holmes
"
  let perMatch2 := "1:16:For the Doctor Watsons of this world, as opposed to the Sherlock
2:1:Holmeses, success in the province of detective work must always
5:12:but Doctor Watson has to have it taken out for him and dusted,
6:1:and exhibited clearly, with a label attached.
"
  let perMatch3 := "1:16:For the Doctor Watsons of this world, as opposed to the Sherlock
2:1:Holmeses, success in the province of detective work must always
2:58:Holmeses, success in the province of detective work must always
3:1:be, to a very large extent, the result of luck. Sherlock Holmes
"
  let pm := build { perMatch := true, column := true }
  checkEq "per_match_multi_line1"
    (contents (search ml (dotZero ++ "(Doctor Watsons|Sherlock)") pm)) perMatch1
  checkEq "per_match_multi_line2"
    (contents (search ml "(?s)Watson.+?(Holmeses|clearly)" pm)) perMatch2
  checkEq "per_match_multi_line3"
    (contents (search ml "(?s)Watson.+?Holmeses|always.+?be" pm)) perMatch3
  let pm1 := build { perMatch := true, perMatchOneLine := true, column := true }
  checkEq "per_match_multi_line1_only_first_line"
    (contents (search ml (dotZero ++ "(Doctor Watsons|Sherlock)") pm1)) perMatch1
  checkEq "per_match_multi_line2_only_first_line"
    (contents (search ml "(?s)Watson.+?(Holmeses|clearly)" pm1))
    "1:16:For the Doctor Watsons of this world, as opposed to the Sherlock
5:12:but Doctor Watson has to have it taken out for him and dusted,
"
  checkEq "per_match_multi_line3_only_first_line"
    (contents (search ml "(?s)Watson.+?Holmeses|always.+?be" pm1))
    "1:16:For the Doctor Watsons of this world, as opposed to the Sherlock
2:58:Holmeses, success in the province of detective work must always
"
  let repl (r : String) : Standard := build { replacement := some r.toUTF8 }
  checkEq "replacement_multi_line"
    (contents (search ml "\\n" (repl "?") (haystack := "hello\nworld\n")))
    "1:hello?world?\n"
  checkEq "replacement_multi_line_diff_line_term"
    (contents (search { ml with lineTerm := .byte 0 } "\\n" (repl "?")
      (haystack := "hello\nworld\n") (mb := RegexMatcherBuilder.new.lineTerminator (some 0))))
    "1:hello?world?\x00"
  checkEq "replacement_multi_line_combine_lines"
    (contents (search ml "\\n(.)?" (repl "?$1") (haystack := "hello\nworld\n")))
    "1:hello?world?\n"
  let inv : Searcher.Config := { ml with invertMatch := true }
  let invCtx : Searcher.Config := { inv with beforeContext := 1, afterContext := 1 }
  checkEq "invert_multi_line"
    (contents (search inv (dotZero ++ "Sherlock") (build {})))
    "2:Holmeses, success in the province of detective work must always
4:can extract a clew from a wisp of straw or a flake of cigar ash;
5:but Doctor Watson has to have it taken out for him and dusted,
6:and exhibited clearly, with a label attached.
"
  checkEq "invert_context_multi_line"
    (contents (search invCtx (dotZero ++ "Sherlock") (build {})))
    "1-For the Doctor Watsons of this world, as opposed to the Sherlock
2:Holmeses, success in the province of detective work must always
3-be, to a very large extent, the result of luck. Sherlock Holmes
4:can extract a clew from a wisp of straw or a flake of cigar ash;
5:but Doctor Watson has to have it taken out for him and dusted,
6:and exhibited clearly, with a label attached.
"
  checkEq "invert_context_only_matching_multi_line"
    (contents (search invCtx (dotZero ++ "Sherlock") (build { onlyMatching := true })))
    "1-Sherlock
2:Holmeses, success in the province of detective work must always
3-Sherlock
4:can extract a clew from a wisp of straw or a flake of cigar ash;
5:but Doctor Watson has to have it taken out for him and dusted,
6:and exhibited clearly, with a label attached.
"

/-- `reports_stats` and `reports_stats_multiple`. They run in `IO`, since they check that the
elapsed time is above zero: in `Id` the clock reads 0. -/
def statsChecks : TestM Unit := do
  let some matcher := (RegexMatcher.new "Sherlock|opposed").toOption
    | fail "reports_stats" "the pattern does not compile"
  let searcher := ({ lineNumber := false } : Searcher.Config).build
  let sherlock : SliceReader := { bytes := SHERLOCK.toUTF8 }
  -- reports_stats
  let r ← searcher.searchReaderFresh (m := IO) matcher sherlock ((build { stats := true }).sink matcher (Matcher.newCache matcher))
  match r with
  | .error e => fail "reports_stats" e
  | .ok sink =>
    let some stats := sink.stats | fail "reports_stats" "no statistics"
    check "reports_stats: elapsed" (stats.elapsed.nanos > 0)
    checkEq "reports_stats: searches" stats.searches 1
    checkEq "reports_stats: searches_with_match" stats.searchesWithMatch 1
    checkEq "reports_stats: bytes_searched" stats.bytesSearched SHERLOCK.utf8ByteSize
    checkEq "reports_stats: bytes_printed" stats.bytesPrinted sink.standard.wtr.wtr.bytes.size
    checkEq "reports_stats: matched_lines" stats.matchedLines 2
    checkEq "reports_stats: matches" stats.«matches» 3
  -- reports_stats_multiple: three searches on one sink
  let zs : SliceReader := { bytes := "zzzzzzzzzz".toUTF8 }
  let mut sink := (build { stats := true }).sink matcher (Matcher.newCache matcher)
  for rdr in [sherlock, zs, sherlock] do
    match ← searcher.searchReaderFresh (m := IO) matcher rdr sink with
    | .error e => fail "reports_stats_multiple" e; return
    | .ok s => sink := s
  let some stats := sink.stats | fail "reports_stats_multiple" "no statistics"
  check "reports_stats_multiple: elapsed" (stats.elapsed.nanos > 0)
  checkEq "reports_stats_multiple: searches" stats.searches 3
  checkEq "reports_stats_multiple: searches_with_match" stats.searchesWithMatch 2
  checkEq "reports_stats_multiple: bytes_searched" stats.bytesSearched
    (10 + 2 * SHERLOCK.utf8ByteSize)
  checkEq "reports_stats_multiple: bytes_printed" stats.bytesPrinted
    sink.standard.wtr.wtr.bytes.size
  checkEq "reports_stats_multiple: matched_lines" stats.matchedLines 4
  checkEq "reports_stats_multiple: matches" stats.«matches» 6
  -- ours: no statistics unless asked for
  checkEq "stats off" ((searchSink noLineNumber "Sherlock" (build {})).toOption.map (·.stats))
    (some none)
  -- ours: a sink with a path counts the same; with several matches on a line, `matches` is more
  -- than `matched_lines`; with context, context lines are not matched lines
  let ctx : Searcher.Config := { lineNumber := false, afterContext := 1 }
  let some st := (searchSink ctx "Sherlock" (build { stats := true }) "sherlock").toOption
    | fail "stats with context" "the search failed"
  checkEq "stats with context: matched_lines" (st.stats.map (·.matchedLines)) (some 2)
  checkEq "stats with context: bytes_printed" (st.stats.map (·.bytesPrinted))
    (some st.standard.wtr.wtr.bytes.size)
  -- a multi-line match: `matched_lines` counts every line of it, `matches` the match
  let mlSearcher : Searcher.Config := { lineNumber := false, multiLine := true }
  let some st := (searchSink mlSearcher "Sherlock\nHolmeses" (build { stats := true })).toOption
    | fail "stats multi-line" "the search failed"
  checkEq "stats multi-line: matched_lines" (st.stats.map (·.matchedLines)) (some 2)
  checkEq "stats multi-line: matches" (st.stats.map (·.«matches»)) (some 1)
  -- a binary file with `quit`: the bytes searched stop before the line with the NUL byte.
  -- rg --stats a, in a directory holding `a\nb\0a\n`, says `2 bytes searched`.
  let some st := (searchSink { noLineNumber with binary := .quit 0 } "a" (build { stats := true })
    none "a\nb\x00a\n").toOption | fail "stats binary" "the search failed"
  checkEq "stats binary quit: bytes_searched" (st.stats.map (·.bytesSearched)) (some 2)

def run : TestM Unit := do
  multiLineChecks
  statsChecks
  -- reports_match
  checkEq "reports_match"
    ((searchSink noLineNumber "Sherlock" (build {})).toOption.map (·.hasMatch)) (some true)
  checkEq "reports_match: no match"
    ((searchSink noLineNumber "zzzzz" (build {})).toOption.map (·.hasMatch)) (some false)

  -- path
  checkEq "path" (contents (search { lineNumber := true } "Watson" (build { path := false })
    "sherlock"))
    "1:For the Doctor Watsons of this world, as opposed to the Sherlock
5:but Doctor Watson has to have it taken out for him and dusted,
"

  -- separator_field
  checkEq "separator_field"
    (contents (search { lineNumber := false, beforeContext := 1, afterContext := 1 } "Watson"
      (build { separatorFieldMatch := "!!".toUTF8, separatorFieldContext := "^^".toUTF8 })
      "sherlock"))
    "sherlock!!For the Doctor Watsons of this world, as opposed to the Sherlock
sherlock^^Holmeses, success in the province of detective work must always
--
sherlock^^can extract a clew from a wisp of straw or a flake of cigar ash;
sherlock!!but Doctor Watson has to have it taken out for him and dusted,
sherlock^^and exhibited clearly, with a label attached.
"

  -- separator_path
  checkEq "separator_path"
    (contents (search noLineNumber "Watson" (build { separatorPath := some 'Z'.toUInt8 })
      "books/sherlock"))
    "booksZsherlock:For the Doctor Watsons of this world, as opposed to the Sherlock
booksZsherlock:but Doctor Watson has to have it taken out for him and dusted,
"

  -- path_terminator
  checkEq "path_terminator"
    (contents (search noLineNumber "Watson" (build { pathTerminator := some 'Z'.toUInt8 })
      "books/sherlock"))
    "books/sherlockZFor the Doctor Watsons of this world, as opposed to the Sherlock
books/sherlockZbut Doctor Watson has to have it taken out for him and dusted,
"

  -- heading
  checkEq "heading"
    (contents (search noLineNumber "Watson" (build { heading := true }) "sherlock"))
    "sherlock
For the Doctor Watsons of this world, as opposed to the Sherlock
but Doctor Watson has to have it taken out for him and dusted,
"

  -- no_heading
  checkEq "no_heading"
    (contents (search noLineNumber "Watson" (build { heading := false }) "sherlock"))
    "sherlock:For the Doctor Watsons of this world, as opposed to the Sherlock
sherlock:but Doctor Watson has to have it taken out for him and dusted,
"

  -- no_heading_multiple
  checkEq "no_heading_multiple"
    (contents do
      let p ← search noLineNumber "Watson" (build { heading := false }) "sherlock"
      search noLineNumber "Sherlock" p "sherlock")
    "sherlock:For the Doctor Watsons of this world, as opposed to the Sherlock
sherlock:but Doctor Watson has to have it taken out for him and dusted,
sherlock:For the Doctor Watsons of this world, as opposed to the Sherlock
sherlock:be, to a very large extent, the result of luck. Sherlock Holmes
"

  -- heading_multiple
  checkEq "heading_multiple"
    (contents do
      let p ← search noLineNumber "Watson" (build { heading := true }) "sherlock"
      search noLineNumber "Sherlock" p "sherlock")
    "sherlock
For the Doctor Watsons of this world, as opposed to the Sherlock
but Doctor Watson has to have it taken out for him and dusted,
sherlock
For the Doctor Watsons of this world, as opposed to the Sherlock
be, to a very large extent, the result of luck. Sherlock Holmes
"

  -- trim_ascii
  checkEq "trim_ascii"
    (contents (search noLineNumber "Watson" (build { trimAscii := true }) (haystack := "   Watson")))
    "Watson
"

  -- trim_ascii_with_line_term
  checkEq "trim_ascii_with_line_term"
    (contents (search { lineNumber := true, beforeContext := 1 } "Watson"
      (build { trimAscii := true }) (haystack := "\n   Watson")))
    "1-
2:Watson
"

  -- line_number
  checkEq "line_number" (contents (search { lineNumber := true } "Watson" (build {})))
    "1:For the Doctor Watsons of this world, as opposed to the Sherlock
5:but Doctor Watson has to have it taken out for him and dusted,
"

  -- column_number
  checkEq "column_number" (contents (search noLineNumber "Watson" (build { column := true })))
    "16:For the Doctor Watsons of this world, as opposed to the Sherlock
12:but Doctor Watson has to have it taken out for him and dusted,
"

  -- byte_offset
  checkEq "byte_offset"
    (contents (search noLineNumber "Watson" (build { byteOffset := true })))
    "0:For the Doctor Watsons of this world, as opposed to the Sherlock
258:but Doctor Watson has to have it taken out for him and dusted,
"

  -- max_columns
  checkEq "max_columns"
    (contents (search noLineNumber "ash|dusted" (build { maxColumns := some 63 })))
    "[Omitted long matching line]
but Doctor Watson has to have it taken out for him and dusted,
"

  -- max_columns_with_count
  checkEq "max_columns_with_count"
    (contents (search noLineNumber "cigar|ash|dusted"
      (build { stats := true, maxColumns := some 63 })))
    "[Omitted long line with 2 matches]
but Doctor Watson has to have it taken out for him and dusted,
"

  -- max_columns_preview
  checkEq "max_columns_preview"
    (contents (search noLineNumber "exhibited|dusted"
      (build { maxColumns := some 46, maxColumnsPreview := true })))
    "but Doctor Watson has to have it taken out for [... omitted end of long line]
and exhibited clearly, with a label attached.
"

  -- max_columns_with_count_preview_no_match
  checkEq "max_columns_with_count_preview_no_match"
    (contents (search noLineNumber "exhibited|has to have it"
      (build { stats := true, maxColumns := some 46, maxColumnsPreview := true })))
    "but Doctor Watson has to have it taken out for [... 0 more matches]
and exhibited clearly, with a label attached.
"

  -- max_columns_with_count_preview_one_match
  checkEq "max_columns_with_count_preview_one_match"
    (contents (search noLineNumber "exhibited|dusted"
      (build { stats := true, maxColumns := some 46, maxColumnsPreview := true })))
    "but Doctor Watson has to have it taken out for [... 1 more match]
and exhibited clearly, with a label attached.
"

  -- max_columns_with_count_preview_two_matches
  checkEq "max_columns_with_count_preview_two_matches"
    (contents (search noLineNumber "exhibited|dusted|has to have it"
      (build { stats := true, maxColumns := some 46, maxColumnsPreview := true })))
    "but Doctor Watson has to have it taken out for [... 1 more match]
and exhibited clearly, with a label attached.
"

  -- reports_binary
  checkEq "reports_binary: none"
    ((searchSink noLineNumber "Sherlock" (build {})).toOption.map (·.binaryByteOffset))
    (some none)
  checkEq "reports_binary: quit"
    ((searchSink { noLineNumber with binary := .quit 0 } ".+" (build {}) (haystack := "abc\x00")
      ).toOption.map (·.binaryByteOffset))
    (some (some 3))

  -- context_break
  let ctx11 : Searcher.Config := { lineNumber := false, beforeContext := 1, afterContext := 1 }
  checkEq "context_break"
    (contents (search ctx11 "Watson" (build { separatorContext := some "--abc--".toUTF8 })))
    "For the Doctor Watsons of this world, as opposed to the Sherlock
Holmeses, success in the province of detective work must always
--abc--
can extract a clew from a wisp of straw or a flake of cigar ash;
but Doctor Watson has to have it taken out for him and dusted,
and exhibited clearly, with a label attached.
"

  -- context_break_multiple_no_heading, context_break_multiple_heading
  let twice := "For the Doctor Watsons of this world, as opposed to the Sherlock
Holmeses, success in the province of detective work must always
--abc--
can extract a clew from a wisp of straw or a flake of cigar ash;
but Doctor Watson has to have it taken out for him and dusted,
and exhibited clearly, with a label attached.
--xyz--
For the Doctor Watsons of this world, as opposed to the Sherlock
Holmeses, success in the province of detective work must always
--abc--
can extract a clew from a wisp of straw or a flake of cigar ash;
but Doctor Watson has to have it taken out for him and dusted,
and exhibited clearly, with a label attached.
"
  for (name, heading) in [("context_break_multiple_no_heading", false),
      ("context_break_multiple_heading", true)] do
    let printer := build { heading := heading, separatorSearch := some "--xyz--".toUTF8,
                           separatorContext := some "--abc--".toUTF8 }
    checkEq name
      (contents do
        let p ← search ctx11 "Watson" printer
        search ctx11 "Watson" p)
      twice

  -- max_matches
  checkEq "max_matches"
    (contents (search { noLineNumber with maxMatches := some 1 } "Sherlock" (build {})))
    "For the Doctor Watsons of this world, as opposed to the Sherlock
"

  -- max_matches_context, max_matches_context_invert: the same four expected texts.
  let after1 := "For the Doctor Watsons of this world, as opposed to the Sherlock
Holmeses, success in the province of detective work must always
"
  let after4 := "For the Doctor Watsons of this world, as opposed to the Sherlock
Holmeses, success in the province of detective work must always
be, to a very large extent, the result of luck. Sherlock Holmes
can extract a clew from a wisp of straw or a flake of cigar ash;
but Doctor Watson has to have it taken out for him and dusted,
"
  let after1max2 := "For the Doctor Watsons of this world, as opposed to the Sherlock
Holmeses, success in the province of detective work must always
--
but Doctor Watson has to have it taken out for him and dusted,
and exhibited clearly, with a label attached.
"
  let after4max2 := after4 ++ "and exhibited clearly, with a label attached.\n"
  for (name, invert, p1, p2) in [
      ("max_matches_context", false, "Doctor Watsons", "Doctor Watsons|but Doctor"),
      ("max_matches_context_invert", true, "success|extent|clew|dusted|exhibited",
        "success|extent|clew|exhibited")] do
    let cfg (m a : Nat) : Searcher.Config :=
      { invertMatch := invert, maxMatches := some m, lineNumber := false, afterContext := a }
    checkEq s!"{name}: after 1" (contents (search (cfg 1 1) p1 (build {}))) after1
    checkEq s!"{name}: after 4" (contents (search (cfg 1 4) p1 (build {}))) after4
    checkEq s!"{name}: after 1, max 2" (contents (search (cfg 2 1) p2 (build {}))) after1max2
    checkEq s!"{name}: after 4, max 2" (contents (search (cfg 2 4) p2 (build {}))) after4max2

  -- only_matching
  checkEq "only_matching"
    (contents (search { lineNumber := true } "Doctor Watsons|Sherlock"
      (build { onlyMatching := true, column := true })))
    "1:9:Doctor Watsons
1:57:Sherlock
3:49:Sherlock
"

  -- only_matching_max_columns
  checkEq "only_matching_max_columns"
    (contents (search { lineNumber := true } "Doctor Watsons|Sherlock"
      (build { onlyMatching := true, maxColumns := some 10, column := true })))
    "1:9:[Omitted long matching line]
1:57:Sherlock
3:49:Sherlock
"

  -- only_matching_max_columns_preview
  checkEq "only_matching_max_columns_preview"
    (contents (search { lineNumber := true } "Doctor Watsons|Sherlock"
      (build { onlyMatching := true, maxColumns := some 10, maxColumnsPreview := true,
               column := true })))
    "1:9:Doctor Wat [... 0 more matches]
1:57:Sherlock
3:49:Sherlock
"

  -- per_match
  checkEq "per_match"
    (contents (search { lineNumber := true } "Doctor Watsons|Sherlock"
      (build { perMatch := true, column := true })))
    "1:9:For the Doctor Watsons of this world, as opposed to the Sherlock
1:57:For the Doctor Watsons of this world, as opposed to the Sherlock
3:49:be, to a very large extent, the result of luck. Sherlock Holmes
"

  -- replacement_passthru, replacement, replacement_max_columns, replacement_only_matching,
  -- replacement_per_match, replacement_max_columns_preview1/2. The three
  -- replacement_multi_line* are in `multiLineChecks`.
  let doctah : Option ByteArray := some "doctah $1 MD".toUTF8
  let pat := "Sherlock|Doctor (\\w+)"
  checkEq "replacement_passthru"
    (contents (search { lineNumber := true, passthru := true } pat
      (build { replacement := doctah })))
    "1:For the doctah Watsons MD of this world, as opposed to the doctah  MD
2-Holmeses, success in the province of detective work must always
3:be, to a very large extent, the result of luck. doctah  MD Holmes
4-can extract a clew from a wisp of straw or a flake of cigar ash;
5:but doctah Watson MD has to have it taken out for him and dusted,
6-and exhibited clearly, with a label attached.
"
  checkEq "replacement"
    (contents (search { lineNumber := true } pat (build { replacement := doctah })))
    "1:For the doctah Watsons MD of this world, as opposed to the doctah  MD
3:be, to a very large extent, the result of luck. doctah  MD Holmes
5:but doctah Watson MD has to have it taken out for him and dusted,
"
  checkEq "replacement_max_columns"
    (contents (search { lineNumber := true } pat
      (build { maxColumns := some 67, replacement := doctah })))
    "1:[Omitted long line with 2 matches]
3:be, to a very large extent, the result of luck. doctah  MD Holmes
5:but doctah Watson MD has to have it taken out for him and dusted,
"
  checkEq "replacement_max_columns_preview1"
    (contents (search { lineNumber := true } pat
      (build { maxColumns := some 67, maxColumnsPreview := true, replacement := doctah })))
    "1:For the doctah Watsons MD of this world, as opposed to the doctah   [... 0 more matches]
3:be, to a very large extent, the result of luck. doctah  MD Holmes
5:but doctah Watson MD has to have it taken out for him and dusted,
"
  checkEq "replacement_max_columns_preview2"
    (contents (search noLineNumber "exhibited|dusted|has to have it"
      (build { maxColumns := some 43, maxColumnsPreview := true,
               replacement := some "xxx".toUTF8 })))
    "but Doctor Watson xxx taken out for him and [... 1 more match]
and xxx clearly, with a label attached.
"
  checkEq "replacement_only_matching"
    (contents (search { lineNumber := true } pat
      (build { onlyMatching := true, replacement := doctah })))
    "1:doctah Watsons MD
1:doctah  MD
3:doctah  MD
5:doctah Watson MD
"
  checkEq "replacement_per_match"
    (contents (search { lineNumber := true } pat
      (build { perMatch := true, replacement := doctah })))
    "1:For the doctah Watsons MD of this world, as opposed to the doctah  MD
1:For the doctah Watsons MD of this world, as opposed to the doctah  MD
3:be, to a very large extent, the result of luck. doctah  MD Holmes
5:but doctah Watson MD has to have it taken out for him and dusted,
"

  -- invert
  checkEq "invert"
    (contents (search { lineNumber := true, invertMatch := true } "Sherlock" (build {})))
    "2:Holmeses, success in the province of detective work must always
4:can extract a clew from a wisp of straw or a flake of cigar ash;
5:but Doctor Watson has to have it taken out for him and dusted,
6:and exhibited clearly, with a label attached.
"

  -- invert_context
  let invCtx : Searcher.Config :=
    { lineNumber := true, invertMatch := true, beforeContext := 1, afterContext := 1 }
  checkEq "invert_context"
    (contents (search invCtx "Sherlock" (build {})))
    "1-For the Doctor Watsons of this world, as opposed to the Sherlock
2:Holmeses, success in the province of detective work must always
3-be, to a very large extent, the result of luck. Sherlock Holmes
4:can extract a clew from a wisp of straw or a flake of cigar ash;
5:but Doctor Watson has to have it taken out for him and dusted,
6:and exhibited clearly, with a label attached.
"

  -- invert_context_only_matching
  checkEq "invert_context_only_matching"
    (contents (search invCtx "Sherlock" (build { onlyMatching := true })))
    "1-Sherlock
2:Holmeses, success in the province of detective work must always
3-Sherlock
4:can extract a clew from a wisp of straw or a flake of cigar ash;
5:but Doctor Watson has to have it taken out for him and dusted,
6:and exhibited clearly, with a label attached.
"

  -- regression_search_empty_with_crlf
  check "regression_search_empty_with_crlf"
    (contents (search { lineTerm := .crlf } "x?" (buildAnsi {}) (haystack := "\n")
      (mb := RegexMatcherBuilder.new.crlf true)) != "")

  -- regression_after_context_with_match
  checkEq "regression_after_context_with_match"
    (contents (search { maxMatches := some 1, lineNumber := true, afterContext := 2 } "d"
      (build {}) (haystack := "a\nb\nc\nd\ne\nd\ne\nd\ne\nd\ne\n")))
    "4:d\n5-e\n6:d\n"

  -- regression_crlf_preserve: the same search without and with the replacement `$0`.
  for (name, replacement) in [("regression_crlf_preserve", none),
      ("regression_crlf_preserve $0", some "$0".toUTF8)] do
    checkEq name
      (contents (search { lineNumber := false, lineTerm := .crlf } "." (build { replacement })
        (haystack := "hello\nworld\r\n") (mb := RegexMatcherBuilder.new.crlf true)))
      "hello\nworld\r\n"

  -- Extra checks, not in Rust: the binary messages written when a search finishes.
  -- The NUL lies past the first buffer fill, so a match is printed before it is seen. The
  -- expected texts are real rg's output on this file (`rg -j1 --no-mmap abc .`, which quits,
  -- and `rg -j1 --no-mmap abc f`, which converts).
  let big := "abc\n" ++ "".pushn 'a' 70000 ++ "\n\x00\n"
  checkEq "binary message: quit, after a match"
    (contents (search { noLineNumber with binary := .quit 0 } "abc" (build {}) "./f"
      (haystack := big)))
    "./f:abc
./f: WARNING: stopped searching binary file after match (found \"\\0\" byte around offset 70005)
"
  checkEq "binary message: convert, after a match"
    (contents (search { noLineNumber with binary := .convert 0 } "abc" (build {})
      (haystack := big)))
    "abc
binary file matches (found \"\\0\" byte around offset 70005)
"
  -- Binary data seen before any match: convert stops printing at once (as rg does).
  checkEq "binary message: convert, before a match"
    (contents (search { noLineNumber with binary := .convert 0 } "abc" (build {}) "f"
      (haystack := "abc\nx\x00yz\nabc\n")))
    "f: binary file matches (found \"\\0\" byte around offset 5)\n"
  checkEq "binary message: quit, before a match"
    (contents (search { noLineNumber with binary := .quit 0 } "abc" (build {}) "f"
      (haystack := "abc\nx\x00yz\nabc\n")))
    ""
  checkEq "binary message: none without a match"
    (contents (search { noLineNumber with binary := .quit 0 } "zzz" (build {}) "f"
      (haystack := "abc\nx\x00yz\n")))
    ""
  colorChecks

  checkEq "debugByte" ([0, 9, 10, 13, 0x27, 0x22, 0x5C, 0x61, 0x7F, 0xFF].map debugByte)
    ["\"\\0\"", "\"\\t\"", "\"\\n\"", "\"\\r\"", "\"\\'\"", "\"\\\"\"", "\"\\\\\"", "\"a\"",
      "\"\\x7f\"", "\"\\xff\""]
  -- A search separator between two searches, and none before the first.
  checkEq "separator_search"
    (contents do
      let p ← search noLineNumber "Watson" (build { separatorSearch := some "##".toUTF8 })
      search noLineNumber "Holmes" p)
    "For the Doctor Watsons of this world, as opposed to the Sherlock
but Doctor Watson has to have it taken out for him and dusted,
##
Holmeses, success in the province of detective work must always
be, to a very large extent, the result of luck. Sherlock Holmes
"

end Tests.PrinterStandard
