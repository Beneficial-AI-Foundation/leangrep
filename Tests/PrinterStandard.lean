import Leangrep.GrepRegex
import Leangrep.Printer.Standard
import Tests.Harness

/-!
Suite `printer-standard`: the tests of `ripgrep/crates/printer/src/standard.rs` (PLAN.md P6.2,
P6.3), with Rust's names and expected texts. Each runs `search_reader` over `SHERLOCK`, as the
Rust tests do.
-/
namespace Tests.PrinterStandard
open Tests
open Leangrep
open Leangrep.Printer
open Leangrep.Searcher (SliceReader SinkError)
open Leangrep.GrepRegex (RegexMatcher)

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
    (path : Option String := none) : Except SinkError (StandardSink RegexMatcher) := do
  let matcher ← (RegexMatcher.new pattern).mapError toString
  let sink := match path with
    | some p => printer.sinkWithPath matcher p
    | none => printer.sink matcher
  Id.run (searcher.build.searchReader matcher ({ bytes := SHERLOCK.toUTF8 } : SliceReader) sink)

/-- `searchSink`, then the printer back. -/
def search (searcher : Searcher.Config) (pattern : String) (printer : Standard)
    (path : Option String := none) : Except SinkError Standard :=
  (·.standard) <$> searchSink searcher pattern printer path

/-- `printer_contents`, or the error with `error: ` in front. -/
def contents (r : Except SinkError Standard) : String :=
  match r with
  | .ok p => String.fromUTF8! p.wtr.wtr.bytes
  | .error e => s!"error: {e}"

def build (config : StandardConfig) : Standard := config.build {}

def noLineNumber : Searcher.Config := { lineNumber := false }

def run : TestM Unit := do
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

  -- Extra checks, not in Rust: the stubs report an error instead of printing.
  check "stub: replacement"
    ((search noLineNumber "Watson" (build { replacement := some "x".toUTF8 })) matches .error _)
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
