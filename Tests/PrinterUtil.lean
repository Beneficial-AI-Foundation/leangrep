import Leangrep.GrepRegex
import Leangrep.Printer.Counter
import Leangrep.Printer.Path
import Tests.Harness

/-!
Suite `printer-util` (PLAN.md P6.1): `custom_decimal_format` of `util.rs` (its only test),
and checks on `find_iter_at_in_context`, the trimming functions, `PrinterPath`, `PathPrinter`,
`CounterWriter` and `Sunk`, which Rust tests only through the printers.
-/
namespace Tests.PrinterUtil
open Tests
open Leangrep
open Leangrep.Printer
open Leangrep.Searcher (SinkMatch SinkContext)
open Leangrep.Matcher (Match LineTerminator)
open Leangrep.GrepRegex (RegexMatcher)

def b (s : String) : ByteArray := s.toUTF8

local instance : Repr ByteArray := ⟨fun a _ => repr a.toList⟩

/-- The matches `findIterAtInContext` reports, or `none` on an error. -/
def found (searcher : Searcher) (pattern : String) (bytes : String) (range : Match) :
    Option (List (Nat × Nat)) := Except.toOption do
  let matcher ← (RegexMatcher.new pattern).mapError toString
  let (r, ms) := (findIterAtInContext (m := StateM (Array (Nat × Nat))) searcher matcher
    (b bytes) range fun m => do modify (·.push (m.start, m.end)); pure true).run #[] |>.run
  r.map fun () => ms.toList

def singleLine : Searcher := Searcher.new
def crlfLine : Searcher := ({ lineTerm := .crlf } : Searcher.Config).build
def multiLine : Searcher := ({ multiLine := true } : Searcher.Config).build

def run : TestM Unit := do
  -- custom_decimal_format
  for n in [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 20, 100, 123, 18446744073709551615] do
    checkEq s!"custom_decimal_format {n}" (String.fromUTF8! (DecimalFormatter.new n)) (toString n)

  -- find_iter_at_in_context: `$` is the end of the text, so it matches before the line
  -- terminator only because a single-line search trims it.
  checkEq "find in context: $ with terminator" (found singleLine "foo$" "foo\n" (.new 0 4))
    (some [(0, 3)])
  checkEq "find in context: $ without terminator" (found singleLine "foo$" "foo" (.new 0 3))
    (some [(0, 3)])
  checkEq "find in context: $ with crlf" (found crlfLine "foo$" "foo\r\n" (.new 0 5))
    (some [(0, 3)])
  checkEq "find in context: $ with lone \\r, lf terminator"
    (found singleLine "foo$" "foo\r\n" (.new 0 5)) (some [])
  checkEq "find in context: \\b at line end" (found singleLine r"o\b" "foo\n" (.new 0 4))
    (some [(2, 3)])
  -- a line in the middle of a buffer: the search starts at the range and ends at its line
  checkEq "find in context: middle line" (found singleLine "o$|a" "foo\nbar\nbaz\n" (.new 4 8))
    (some [(5, 6)])
  checkEq "find in context: several matches" (found singleLine "o" "foo foo\n" (.new 0 8))
    (some [(1, 2), (2, 3), (5, 6), (6, 7)])
  -- multi-line: the terminator is not trimmed, matches past the range are dropped, and the
  -- search sees at most MAX_LOOK_AHEAD bytes past the range
  checkEq "find in context: multi-line keeps terminator"
    (found multiLine "foo$" "foo\n" (.new 0 4)) (some [])
  checkEq "find in context: multi-line drops matches past the range"
    (found multiLine "(?s:foo.)" "foo\nfoo\n" (.new 0 4)) (some [(0, 4)])
  let long (n : Nat) := "foo" ++ String.ofList (List.replicate n 'x') ++ "!"
  checkEq "find in context: look-ahead within the cap"
    (found multiLine "(?s:foo.+!)" (long 127) (.new 0 3)) (some [(0, 131)])
  checkEq "find in context: look-ahead past the cap"
    (found multiLine "(?s:foo.+!)" (long 128) (.new 0 3)) (some [])
  checkEq "find in context: callback stops"
    (let matcher := (RegexMatcher.new "o").toOption.get!
     let (r, n) := (findIterAtInContext (m := StateM Nat) singleLine matcher (b "ooo")
       (.new 0 3) fun _ => do
       modify (· + 1); pure false).run 0 |>.run
     (r.isOk, n)) (true, 1)

  -- trim_ascii_prefix
  let lf : LineTerminator := .byte '\n'.toUInt8
  checkEq "trim_ascii_prefix spaces" (trimAsciiPrefix lf (b " \t\x0B\x0C\rfoo") (.new 0 8))
    (Match.new 5 8)
  checkEq "trim_ascii_prefix stops at terminator" (trimAsciiPrefix lf (b " \n foo") (.new 0 6))
    (Match.new 1 6)
  checkEq "trim_ascii_prefix crlf stops at \\r" (trimAsciiPrefix .crlf (b " \r\nfoo") (.new 0 6))
    (Match.new 1 6)
  checkEq "trim_ascii_prefix nul terminator trims \\n"
    (trimAsciiPrefix (.byte 0) (b " \n foo") (.new 0 6)) (Match.new 3 6)
  checkEq "trim_ascii_prefix within range" (trimAsciiPrefix lf (b "x   y") (.new 1 3))
    (Match.new 3 3)
  checkEq "trim_ascii_prefix nothing" (trimAsciiPrefix lf (b "foo ") (.new 0 4)) (Match.new 0 4)

  -- trim_line_terminator
  let tlt (s : Searcher) (buf : String) (m : Match) :=
    let (t, m) := trimLineTerminator s (b buf) m
    (String.fromUTF8! t, m)
  checkEq "trim_line_terminator lf" (tlt singleLine "foo\n" (.new 0 4)) ("\n", Match.new 0 3)
  checkEq "trim_line_terminator none" (tlt singleLine "foo" (.new 0 3)) ("", Match.new 0 3)
  checkEq "trim_line_terminator lf keeps \\r" (tlt singleLine "foo\r\n" (.new 0 5))
    ("\n", Match.new 0 4)
  checkEq "trim_line_terminator crlf" (tlt crlfLine "foo\r\n" (.new 0 5)) ("\r\n", Match.new 0 3)
  checkEq "trim_line_terminator crlf lone \\n" (tlt crlfLine "foo\n" (.new 0 4))
    ("\n", Match.new 0 3)
  checkEq "trim_line_terminator crlf only \\r\\n" (tlt crlfLine "\r\n" (.new 0 2))
    ("\r\n", Match.new 0 0)
  checkEq "trim_line_terminator middle line" (tlt singleLine "foo\nbar\n" (.new 4 8))
    ("\n", Match.new 4 7)

  -- PrinterPath and PathPrinter
  checkEq "path no separator" ((PrinterPath.new "a/b/c").withSeparator none).asBytes (b "a/b/c")
  checkEq "path custom separator"
    ((PrinterPath.new "a/b\\c").withSeparator (some '\\'.toUInt8)).asBytes (b "a\\b\\c")
  let pp := ({} : PathPrinterConfig).build {}
  checkEq "path printer default" ((pp.write "a/b").write "c").wtr.bytes (b "a/b\nc\n")
  let pp := ({ separator := some '+'.toUInt8, terminator := 0 } : PathPrinterConfig).build {}
  checkEq "path printer separator and terminator" (pp.write "./a/b").wtr.bytes (b ".+a+b\x00")
  -- With colour (P11.2): `rg --color always --files` prints the first; with no path colour
  -- the resets are still written.
  let pp := ({ colors := .defaultWithColor } : PathPrinterConfig).build { ansi := true }
  checkEq "path printer colour" (pp.write "sherlock").wtr.bytes
    (b "\x1B[0m\x1B[35msherlock\x1B[0m\n")
  let pp := ({} : PathPrinterConfig).build { ansi := true }
  checkEq "path printer colour, no specs" (pp.write "a").wtr.bytes (b "\x1B[0ma\x1B[0m\n")
  let pp := ({ colors := .defaultWithColor } : PathPrinterConfig).build {}
  checkEq "path printer colour specs, no colour writer" (pp.write "a").wtr.bytes (b "a\n")

  -- CounterWriter
  let w := (CounterWriter.new {}).write (b "abc")
  checkEq "counter count" (w.count, w.totalCount) (3, 3)
  let w := (w.resetCount.write (b "de"))
  checkEq "counter after reset" (w.count, w.totalCount, w.wtr.bytes) (2, 5, b "abcde")
  checkEq "counter reset twice" (w.resetCount.resetCount.count, w.resetCount.totalCount) (0, 5)

  -- Sunk
  let sm : SinkMatch := { lineTerm := lf, absoluteByteOffset := 10, lineNumber := some 2
                          buffer := b "foo\nbar\n", bytesRangeInBuffer := .new 4 8 }
  let s := Sunk.fromSinkMatch sm #[.new 0 1] none
  checkEq "sunk from match" (s.bytes, s.absoluteByteOffset, s.lineNumber, s.contextKind,
    s.«matches», s.originalMatches) (b "bar\n", 10, some 2, none, #[.new 0 1], #[.new 0 1])
  let s := Sunk.fromSinkMatch sm #[.new 0 1] (some (b "XYar\n", #[.new 0 2]))
  checkEq "sunk from match, replaced" (s.bytes, s.«matches», s.originalMatches)
    (b "XYar\n", #[.new 0 2], #[.new 0 1])
  let sc : SinkContext := { bytes := b "baz\nqux\n", kind := .after, absoluteByteOffset := 3
                            lineNumber := none }
  let s := Sunk.fromSinkContext sc #[] none
  checkEq "sunk from context" (s.bytes, s.contextKind, s.lineNumber, s.lines '\n'.toUInt8 |>.toArray)
    (b "baz\nqux\n", some .after, none, #[b "baz\n", b "qux\n"])
  checkEq "sunk empty" (Sunk.empty.bytes.size, Sunk.empty.«matches».size) (0, 0)

end Tests.PrinterUtil
