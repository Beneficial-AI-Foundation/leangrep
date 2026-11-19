import Leangrep.Printer.Color
import Tests.Harness

/-!
Suite `printer-color` (PLAN.md P11.1): termcolor's colours, specifications and ANSI writer,
and the printer's `--colors` specifications.

- The tests of `termcolor-1.4.1/src/lib.rs` with Rust's names and in Rust's order. `test_is_none`
  and `test_clear` loop over 256 specifications in Rust; each is one check here. Not ported:
  `standard_stream_is_send` (`Send` means nothing in Lean) and `test_ansi_hyperlink`
  (hyperlinks are skipped, SCOPE.md).
- `color.rs` has no unit tests in ripgrep 15.2.0. `UserColorSpec doc` is its doc example.
- The other checks are ours. Those named `rg ...` expect what rg 15.2.0 printed for the same
  `--colors` values: the message of `rg --colors SPEC`, or the escape sequences before the
  path, the line number and the match in `rg --color always -n -H --colors SPEC...`.
-/
namespace Tests.PrinterColor
open Tests
open Leangrep.Termcolor
open Leangrep.Printer

deriving instance BEq for Except

/-- What an `Ansi` writer holds, as text. -/
def out (w : Ansi) : String := String.fromUTF8! w.wtr

def ansi : Ansi := Ansi.new .empty

/-- `all_attributes` -/
def allAttributes : Array ColorSpec := Id.run do
  let mut result := #[]
  for fg in [none, some Color.red] do
    for bg in [none, some Color.red] do
      for bold in [false, true] do
        for underline in [false, true] do
          for intense in [false, true] do
            for italic in [false, true] do
              for strikethrough in [false, true] do
                for dimmed in [false, true] do
                  result := result.push
                    { fg, bg, bold, underline, intense, italic, dimmed, strikethrough }
  return result

def parseError (kind : ParseColorErrorKind) (s : String) : Except ParseColorError Color :=
  .error { kind, given := s }

def termcolorTests : TestM Unit := do
  checkEq "test_simple_parse_ok" (Color.fromStr "green") (.ok .green)

  checkEq "test_256_parse_ok" (Color.fromStr "7") (.ok (.ansi256 7))
  checkEq "test_256_parse_ok" (Color.fromStr "32") (.ok (.ansi256 32))
  checkEq "test_256_parse_ok" (Color.fromStr "0xFF") (.ok (.ansi256 0xFF))

  checkEq "test_256_parse_err_out_of_range" (Color.fromStr "256")
    (parseError .invalidAnsi256 "256")

  checkEq "test_rgb_parse_ok" (Color.fromStr "0,0,0") (.ok (.rgb 0 0 0))
  checkEq "test_rgb_parse_ok" (Color.fromStr "0,128,255") (.ok (.rgb 0 128 255))
  checkEq "test_rgb_parse_ok" (Color.fromStr "0x0,0x0,0x0") (.ok (.rgb 0 0 0))
  checkEq "test_rgb_parse_ok" (Color.fromStr "0x33,0x66,0xFF") (.ok (.rgb 0x33 0x66 0xFF))

  checkEq "test_rgb_parse_err_out_of_range" (Color.fromStr "0,0,256")
    (parseError .invalidRgb "0,0,256")

  checkEq "test_rgb_parse_err_bad_format" (Color.fromStr "0,0") (parseError .invalidRgb "0,0")
  checkEq "test_rgb_parse_err_bad_format" (Color.fromStr "not_a_color")
    (parseError .invalidName "not_a_color")

  checkEq "test_var_ansi_write_rgb" (out (ansi.writeColor true (.rgb 254 253 255) false))
    "\x1B[38;2;254;253;255m"

  checkEq "test_reset" (out (WriteColor.setColor ansi {})) "\x1B[0m"

  checkEq "test_no_reset" (out (WriteColor.setColor ansi { reset := false })) ""

  checkEq "test_var_ansi_write_256" (out (ansi.writeColor false (.ansi256 7) false))
    "\x1B[48;5;7m"
  checkEq "test_var_ansi_write_256" (out (ansi.writeColor false (.ansi256 208) false))
    "\x1B[48;5;208m"

  check "test_is_none" (allAttributes.size == 256 &&
    (List.range allAttributes.size).all fun i => (i == 0) == allAttributes[i]!.isNone)

  check "test_clear" (allAttributes.all (·.clear.isNone))

/-- Ours: the parts of termcolor its tests leave out. -/
def termcolorExtras : TestM Unit := do
  -- Names in any case; U+212A KELVIN SIGN lowercases to `k`.
  checkEq "color names" (["black", "Blue", "GREEN", "rEd", "cyan", "Magenta", "YELLOW", "white",
      "blacK"].map Color.fromStr)
    ([.black, .blue, .green, .red, .cyan, .magenta, .yellow, .white, .black].map .ok)
  -- Numbers as `u8::from_str_radix` reads them.
  checkEq "rg number 0x+ff" (Color.fromStr "0x+ff") (.ok (.ansi256 255))
  checkEq "rg number 0000255" (Color.fromStr "0000255") (.ok (.ansi256 255))
  checkEq "rg number +7,0x0,007" (Color.fromStr "+7,0x0,007") (.ok (.rgb 7 0 7))
  for (s, kind) in [("", ParseColorErrorKind.invalidAnsi256), ("fff", .invalidAnsi256),
      ("0X1F", .invalidName), ("-1", .invalidName), ("0x", .invalidName), ("+", .invalidName),
      ("1_0", .invalidName), ("fg", .invalidName), ("0x100", .invalidName),
      ("1,2,3,4", .invalidRgb), ("1,,3", .invalidRgb), ("0x,1,2", .invalidRgb)] do
    checkEq s!"rg number error '{s}'" (Color.fromStr s) (parseError kind s)
  checkEq "rg message invalid name" (toString (⟨.invalidName, "brown"⟩ : ParseColorError))
    "unrecognized color name 'brown'. Choose from: black, blue, green, red, cyan, magenta, yellow, white"
  checkEq "rg message invalid ansi256" (toString (⟨.invalidAnsi256, "256"⟩ : ParseColorError))
    "unrecognized ansi256 color number, should be '[0-255]' (or a hex number), but is '256'"
  checkEq "rg message invalid rgb" (toString (⟨.invalidRgb, "0,0,256"⟩ : ParseColorError))
    "unrecognized RGB color triple, should be '[0-255],[0-255],[0-255]' (or a hex triple), but is '0,0,256'"

  -- `ColorSpec`
  check "ColorSpec default" (({} : ColorSpec).reset && ({} : ColorSpec).isNone)
  checkEq "ColorSpec clear keeps reset"
    ({ reset := false, bold := true, fg := some .red } : ColorSpec).clear { reset := false }

  -- The escape sequence of each named colour: `write_normal!` and `write_intense!`.
  for (c, normal, intense) in [(Color.black, "0", "8"), (.blue, "4", "12"), (.green, "2", "10"),
      (.red, "1", "9"), (.cyan, "6", "14"), (.magenta, "5", "13"), (.yellow, "3", "11"),
      (.white, "7", "15")] do
    checkEq s!"write_color {repr c}"
      [out (ansi.writeColor true c false), out (ansi.writeColor false c false),
        out (ansi.writeColor true c true), out (ansi.writeColor false c true)]
      [s!"\x1B[3{normal}m", s!"\x1B[4{normal}m", s!"\x1B[38;5;{intense}m",
        s!"\x1B[48;5;{intense}m"]
  -- `intense` does not change a numeric colour; a zero is still printed.
  checkEq "write_color intense ansi256" (out (ansi.writeColor true (.ansi256 0) true))
    "\x1B[38;5;0m"
  checkEq "write_color intense rgb" (out (ansi.writeColor false (.rgb 0 10 100) true))
    "\x1B[48;2;0;10;100m"
  -- `set_color` writes the reset, then the styles in its fixed order, then fg and bg.
  let every : ColorSpec := {
    bold := true, dimmed := true, italic := true, underline := true, strikethrough := true,
    fg := some .green, bg := some .blue }
  checkEq "set_color every attribute" (out (ansi.setColor every))
    "\x1B[0m\x1B[1m\x1B[2m\x1B[3m\x1B[4m\x1B[9m\x1B[32m\x1B[44m"
  checkEq "Ansi reset" (out (WriteColor.reset (ansi.writeStr "a"))) "a\x1B[0m"
  check "Ansi supports_color" (WriteColor.supportsColor ansi)

  -- `NoColor` and `Buffer`: the same calls on each writer.
  let spec : ColorSpec := { fg := some .red, bold := true }
  let calls {W : Type} [WriteColor W] (w : W) : W :=
    WriteColor.reset (WriteColor.write (WriteColor.setColor (WriteColor.write w "a".toUTF8) spec)
      "b".toUTF8)
  let colored := "a\x1B[0m\x1B[1m\x1B[31mb\x1B[0m"
  checkEq "NoColor" (String.fromUTF8! (calls (NoColor.new .empty)).wtr) "ab"
  check "NoColor supports_color" (!WriteColor.supportsColor (NoColor.new .empty))
  checkEq "Ansi calls" (out (calls ansi)) colored
  checkEq "Buffer no_color" (String.fromUTF8! (calls (Buffer.noColor {})).intoInner) "ab"
  checkEq "Buffer ansi" (String.fromUTF8! (calls (Buffer.ansi {})).intoInner) colored
  check "Buffer supports_color" (WriteColor.supportsColor (Buffer.ansi {}) &&
    !WriteColor.supportsColor (Buffer.noColor {}))
  let cleared := (calls (Buffer.ansi {})).clear
  check "Buffer clear" (cleared.intoInner.isEmpty && WriteColor.supportsColor cleared &&
    !WriteColor.supportsColor (calls (Buffer.noColor {})).clear)

  -- `ColorChoice::should_attempt_color` on the values of `TERM` and `NO_COLOR`.
  let attempt (choice : ColorChoice) :=
    [choice.shouldAttemptColor none none, choice.shouldAttemptColor (some "dumb") none,
      choice.shouldAttemptColor (some "xterm") none,
      choice.shouldAttemptColor (some "xterm") (some ""),
      choice.shouldAttemptColor (some "") none]
  checkEq "should_attempt_color always" (attempt .always) [true, true, true, true, true]
  checkEq "should_attempt_color always-ansi" (attempt .alwaysAnsi) [true, true, true, true, true]
  checkEq "should_attempt_color never" (attempt .never) [false, false, false, false, false]
  checkEq "should_attempt_color auto" (attempt .auto) [false, false, true, false, true]
  checkEq "ColorChoice default" (default : ColorChoice) .auto

/-- The escape sequences an ANSI writer writes for the path, the line number and the match,
with these `--colors` values after the default specifications (`take_color_specs` of
`hiargs.rs`). -/
def escapes (colors : List String) : Except ColorError (List String) := do
  let user ← colors.mapM UserColorSpec.fromStr
  let specs := ColorSpecs.new (defaultColorSpecs ++ user.toArray)
  return [specs.path, specs.line, specs.matched].map fun spec => out (ansi.setColor spec)

def colorTests : TestM Unit := do
  -- The doc example of `UserColorSpec`.
  checkEq "UserColorSpec doc" ((UserColorSpec.fromStr "path:fg:blue").map (·.toColorSpec.fg))
    (.ok (some .blue))
  checkEq "UserColorSpec doc"
    ((UserColorSpec.fromStr "match:bg:0xff,0x7f,0x00").map (·.toColorSpec.bg))
    (.ok (some (.rgb 0xFF 0x7F 0x00)))

  -- Ours: every output type, attribute and style.
  for (s, ty) in [("path", OutType.path), ("line", .line), ("column", .column),
      ("match", .match), ("highlight", .highlight)] do
    checkEq s!"out type {s}" (UserColorSpec.fromStr s!"{s}:none") (.ok ⟨ty, .none⟩)
  checkEq "spec fg" (UserColorSpec.fromStr "path:fg:blue") (.ok ⟨.path, .fg .blue⟩)
  checkEq "spec bg" (UserColorSpec.fromStr "column:bg:12") (.ok ⟨.column, .bg (.ansi256 12)⟩)
  for (s, style) in [("bold", Style.bold), ("nobold", .noBold), ("intense", .intense),
      ("nointense", .noIntense), ("underline", .underline), ("nounderline", .noUnderline),
      ("italic", .italic), ("noitalic", .noItalic)] do
    checkEq s!"style {s}" (UserColorSpec.fromStr s!"match:style:{s}") (.ok ⟨.match, .style style⟩)
  checkEq "spec in upper case" (UserColorSpec.fromStr "HIGHLIGHT:Style:NoBold")
    (.ok ⟨.highlight, .style .noBold⟩)
  checkEq "rg none ignores a value" (UserColorSpec.fromStr "match:none:whatever")
    (.ok ⟨.match, .none⟩)

  -- Errors, each with the message rg prints after "error parsing flag --colors: ".
  let format (s : String) := s!"invalid color spec format: '{s}'. Valid format is \
    '(path|line|column|match|highlight):(fg|bg|style):(value)'."
  let outType := "unrecognized output type 'foo'. Choose from: path, line, column, match, highlight."
  let specType := "unrecognized spec type 'nonee'. Choose from: fg, bg, style, none."
  for (s, err, msg) in [
      ("foo:fg:red", ColorError.unrecognizedOutType "foo", outType),
      -- The output type is read first, then the attribute, and only then is a value missed.
      ("foo:nonee", .unrecognizedOutType "foo", outType),
      ("path:nonee:red", .unrecognizedSpecType "nonee", specType),
      ("path:nonee", .unrecognizedSpecType "nonee", specType),
      ("line:style:italix", .unrecognizedStyle "italix",
        "unrecognized style attribute 'italix'. Choose from: nobold, bold, nointense, intense, \
         nounderline, underline, noitalic, italic."),
      ("", .invalidFormat "", format ""),
      ("foo", .invalidFormat "foo", format "foo"),
      ("a:b:c:d", .invalidFormat "a:b:c:d", format "a:b:c:d"),
      ("path:fg", .invalidFormat "path:fg", format "path:fg"),
      ("path:bg", .invalidFormat "path:bg", format "path:bg"),
      ("path:style", .invalidFormat "path:style", format "path:style")] do
    checkEq s!"rg error '{s}'" (UserColorSpec.fromStr s) (.error err)
    checkEq s!"rg message '{s}'" (toString err) msg
  for (s, name, msg) in [
      ("path:fg:brown", "brown", "unrecognized color name 'brown'. Choose from: black, blue, \
        green, red, cyan, magenta, yellow, white"),
      ("path:bg:256", "256", "unrecognized ansi256 color number, should be '[0-255]' (or a hex \
        number), but is '256'"),
      ("path:fg:", "", "unrecognized ansi256 color number, should be '[0-255]' (or a hex \
        number), but is ''"),
      ("path:fg:0,0", "0,0", "unrecognized RGB color triple, should be \
        '[0-255],[0-255],[0-255]' (or a hex triple), but is '0,0'")] do
    checkEq s!"rg error '{s}'" (UserColorSpec.fromStr s) (.error (.unrecognizedColor name msg))
    checkEq s!"rg message '{s}'" (toString (ColorError.unrecognizedColor name msg)) msg

  -- Merging.
  checkEq "default_color_specs"
    (["path:fg:magenta", "line:fg:green", "match:fg:red", "match:style:bold"].mapM
      UserColorSpec.fromStr)
    (.ok defaultColorSpecs.toList)
  checkEq "default_with_color" ColorSpecs.defaultWithColor
    { path := { fg := some .magenta }, line := { fg := some .green },
      matched := { fg := some .red, bold := true } }
  let none := ({} : ColorSpecs)
  check "ColorSpecs default has no colour" (none.path.isNone && none.line.isNone &&
    none.column.isNone && none.matched.isNone && none.highlight.isNone)
  checkEq "merge none clears, later wins"
    ((["match:fg:blue", "match:none", "match:style:bold", "column:fg:red", "column:fg:green",
      "highlight:bg:1", "highlight:style:intense", "highlight:style:nointense"].mapM
      UserColorSpec.fromStr).map fun specs => ColorSpecs.new specs.toArray)
    (.ok {
      matched := { bold := true }, column := { fg := some .green },
      highlight := { bg := some (.ansi256 1) } })

  -- From the specifications to the escape sequences, as rg printed them.
  checkEq "rg escapes default" (escapes [])
    (.ok ["\x1B[0m\x1B[35m", "\x1B[0m\x1B[32m", "\x1B[0m\x1B[1m\x1B[31m"])
  checkEq "rg escapes rgb, nobold" (escapes ["match:fg:254,253,255", "match:style:nobold"])
    (.ok ["\x1B[0m\x1B[35m", "\x1B[0m\x1B[32m", "\x1B[0m\x1B[38;2;254;253;255m"])
  checkEq "rg escapes styles, intense, bg"
    (escapes ["match:bg:0x10", "match:style:intense", "match:style:underline",
      "match:style:italic"])
    (.ok ["\x1B[0m\x1B[35m", "\x1B[0m\x1B[32m",
      "\x1B[0m\x1B[1m\x1B[3m\x1B[4m\x1B[38;5;9m\x1B[48;5;16m"])
  checkEq "rg escapes none"
    (escapes ["match:fg:blue", "match:none", "match:style:bold", "path:none", "line:none"])
    (.ok ["\x1B[0m", "\x1B[0m", "\x1B[0m\x1B[1m"])
  checkEq "rg escapes upper case, bg number"
    (escapes ["PATH:FG:Cyan", "line:bg:7"])
    (.ok ["\x1B[0m\x1B[36m", "\x1B[0m\x1B[32m\x1B[48;5;7m", "\x1B[0m\x1B[1m\x1B[31m"])
  checkEq "rg escapes plus signs" (escapes ["match:fg:0x+ff", "match:bg:+7,0x0,007"])
    (.ok ["\x1B[0m\x1B[35m", "\x1B[0m\x1B[32m",
      "\x1B[0m\x1B[1m\x1B[38;5;255m\x1B[48;2;7;0;7m"])
  checkEq "rg escapes intense names"
    (escapes ["match:style:intense", "path:style:intense", "path:bg:yellow",
      "line:style:intense", "line:fg:black"])
    (.ok ["\x1B[0m\x1B[38;5;13m\x1B[48;5;11m", "\x1B[0m\x1B[38;5;8m",
      "\x1B[0m\x1B[1m\x1B[38;5;9m"])
  checkEq "rg escapes kelvin sign" (escapes ["match:fg:BLACK"])
    (.ok ["\x1B[0m\x1B[35m", "\x1B[0m\x1B[32m", "\x1B[0m\x1B[1m\x1B[30m"])

def run : TestM Unit := do
  termcolorTests
  termcolorExtras
  colorTests

end Tests.PrinterColor
