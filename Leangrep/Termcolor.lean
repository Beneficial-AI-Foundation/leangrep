/-!
Port of `termcolor-1.4.1/src/lib.rs`: `Color`, `ColorSpec`, `ColorChoice`, the `WriteColor`
trait, and the in-memory writers `NoColor`, `Ansi` and `Buffer`.

Deliberate differences from the Rust:

- Order: Lean needs a definition before its use. Rust has `WriteColor`, `ColorChoice`,
  `Buffer`, `NoColor`, `Ansi`, `ColorSpec`, `Color`; here `Color` and `ColorSpec` come first
  (the trait mentions `ColorSpec`), and `Buffer`, made of the other two writers, last.
- A writer holds its bytes (Rust's `W` is always `Vec<u8>` here: a printer writes to a byte
  buffer, D-005). So a write cannot fail, nothing is flushed, and a `&mut self` method returns
  the new writer. `into_inner`, `get_ref` and `get_mut` are the field `wtr`.
- `WriteColor` has `write` as a member (Rust: its supertrait `io::Write`).
- `ColorSpec`'s getters are its fields (`fg`, `bg` for Rust's private `fg_color`, `bg_color`)
  and its setters are structure updates (`{ spec with bold := true }`).
- `ColorChoice::should_attempt_color` reads `TERM` and `NO_COLOR` from the environment; here
  the caller reads them and passes the values, which keeps this module in the pure core.
- `Buffer` is the inductive itself, not a struct around `BufferInner`: Rust's
  `Buffer::no_color()` is `Buffer.noColor {}` and `Buffer::ansi()` is `Buffer.ansi {}`.
  `as_slice` is `intoInner`; `len` and `is_empty` are its `size` and `isEmpty`.
- Not ported: the Windows console (`WindowsBuffer`, `should_ansi`, `to_windows`,
  `write_console`, `is_synchronous`, which is true only there); the standard streams
  (`StandardStream`, `BufferedStandardStream`, `BufferWriter`, with the private `Buffer::new`
  and `WriterInner`: stdout is `Cli/Wtr.lean`); hyperlinks (`HyperlinkSpec`, `set_hyperlink`,
  `supports_hyperlinks`; SCOPE.md: skip); `FromStr for ColorChoice` (ripgrep parses `--color`
  itself); the `WriteColor` impls for `&mut T`, `Box<T>` and `io::Sink`.
-/
namespace Leangrep.Termcolor

/-- Rust's `str::to_lowercase`, exact for a comparison with an ASCII word: the one non-ASCII
character whose lowercase is an ASCII character is U+212A KELVIN SIGN (`k`). So
`blacK` is `black`, in rg too. -/
def toLowercase (s : String) : String :=
  s.map fun c => if c == 'K' then 'k' else c.toLower

/-- The colours of a terminal's foreground and background. -/
inductive Color where
  | black | blue | green | red | cyan | magenta | yellow | white
  | ansi256 (c : UInt8)
  | rgb (r g b : UInt8)
  deriving Repr, BEq, Inhabited

inductive ParseColorErrorKind where
  | invalidName | invalidAnsi256 | invalidRgb
  deriving Repr, BEq

/-- An error from parsing an invalid colour. -/
structure ParseColorError where
  kind : ParseColorErrorKind
  given : String
  deriving Repr, BEq

namespace ParseColorError

/-- The string that is not a colour. -/
def invalid (self : ParseColorError) : String := self.given

protected def toString (self : ParseColorError) : String :=
  match self.kind with
  | .invalidName =>
    s!"unrecognized color name '{self.given}'. Choose from: \
       black, blue, green, red, cyan, magenta, yellow, white"
  | .invalidAnsi256 =>
    s!"unrecognized ansi256 color number, \
       should be '[0-255]' (or a hex number), but is '{self.given}'"
  | .invalidRgb =>
    s!"unrecognized RGB color triple, \
       should be '[0-255],[0-255],[0-255]' (or a hex triple), but is '{self.given}'"

instance : ToString ParseColorError := ⟨ParseColorError.toString⟩

end ParseColorError

namespace Color

/-- `u8::from_str_radix`: an optional `+`, then one or more digits of the radix (letters in
either case), at most 255. -/
private def u8FromStrRadix (s : List Char) (radix : Nat) : Option UInt8 := do
  let ds := match s with
    | '+' :: ds => ds
    | ds => ds
  guard !ds.isEmpty
  let n ← ds.foldlM (init := 0) fun n c => do
    let d := if c.isDigit then c.toNat - '0'.toNat
      else if c.isAlpha then c.toLower.toNat - 'a'.toNat + 10 else radix
    guard (d < radix)
    pure (n * radix + d)
  guard (n ≤ 255)
  pure n.toUInt8

private def parseNumber (s : String) : Option UInt8 :=
  match s.toList with
  | '0' :: 'x' :: hex => u8FromStrRadix hex 16
  | dec => u8FromStrRadix dec 10

/-- A numeric colour: one number (ANSI 256) or three separated by commas (RGB), each decimal
or hexadecimal with `0x`. -/
def fromStrNumeric (s : String) : Except ParseColorError Color :=
  let err (kind : ParseColorErrorKind) : Except ParseColorError Color :=
    .error { kind, given := s }
  match (s.splitOn ",").map parseNumber with
  | [some n] => .ok (.ansi256 n)
  | [none] =>
    -- `char::is_digit(16)`
    let isHex (c : Char) := c.isDigit || (c.isAlpha && c.toLower ≤ 'f')
    if s.toList.all isHex then err .invalidAnsi256 else err .invalidName
  | [some r, some g, some b] => .ok (.rgb r g b)
  | [_, _, _] => err .invalidRgb
  | _ => if s.contains ',' then err .invalidRgb else err .invalidName

/-- `FromStr for Color`: a colour's English name in any case, or a numeric colour. -/
def fromStr (s : String) : Except ParseColorError Color :=
  match toLowercase s with
  | "black" => .ok .black
  | "blue" => .ok .blue
  | "green" => .ok .green
  | "red" => .ok .red
  | "cyan" => .ok .cyan
  | "magenta" => .ok .magenta
  | "yellow" => .ok .yellow
  | "white" => .ok .white
  | _ => fromStrNumeric s

end Color

/-- A colour specification. The default (`ColorSpec::new`) has no colours or styles, and
`reset` set. -/
structure ColorSpec where
  fg : Option Color := none
  bg : Option Color := none
  bold : Bool := false
  intense : Bool := false
  underline : Bool := false
  dimmed : Bool := false
  italic : Bool := false
  /-- Emit a reset code before these settings are applied. -/
  reset : Bool := true
  strikethrough : Bool := false
  deriving Repr, BEq, Inhabited

namespace ColorSpec

/-- Does this specification have no colours or styles? -/
def isNone (self : ColorSpec) : Bool :=
  self.fg.isNone && self.bg.isNone && !self.bold && !self.underline && !self.dimmed
    && !self.italic && !self.intense && !self.strikethrough

/-- Remove every colour and style; `reset` is kept. -/
def clear (self : ColorSpec) : ColorSpec := { reset := self.reset }

end ColorSpec

/-- Writers that support coloured output. -/
class WriteColor (W : Type) where
  write : W → ByteArray → W
  supportsColor : W → Bool
  /-- Later writes use these settings, until `reset` or the next `setColor`. -/
  setColor : W → ColorSpec → W
  reset : W → W

/-- The colour preference of a user. -/
inductive ColorChoice where
  | always
  /-- Like `always`; differs only on Windows. -/
  | alwaysAnsi
  /-- Colours unless `TERM` is unset or `dumb`, or `NO_COLOR` is set. -/
  | auto
  | never
  deriving Repr, BEq

instance : Inhabited ColorChoice := ⟨.auto⟩

namespace ColorChoice

/-- `env_allows_color` (not Windows), on the values of `TERM` and `NO_COLOR`. -/
def envAllowsColor (_self : ColorChoice) (term noColor : Option String) : Bool :=
  term.isSome && term != some "dumb" && noColor.isNone

/-- Should coloured output be attempted? `term` and `noColor` are the values of the
environment variables `TERM` and `NO_COLOR`, `none` when unset. -/
def shouldAttemptColor (self : ColorChoice) (term noColor : Option String) : Bool :=
  match self with
  | .always => true
  | .alwaysAnsi => true
  | .never => false
  | .auto => self.envAllowsColor term noColor

end ColorChoice

/-- A writer that ignores all colour settings. -/
structure NoColor where
  wtr : ByteArray := .empty
  deriving Inhabited

namespace NoColor

def new (wtr : ByteArray) : NoColor := { wtr }

def write (self : NoColor) (buf : ByteArray) : NoColor := { wtr := self.wtr ++ buf }

instance : WriteColor NoColor where
  write := write
  supportsColor _ := false
  setColor self _ := self
  reset self := self

end NoColor

/-- A writer that sets colours with ANSI escape sequences. -/
structure Ansi where
  wtr : ByteArray := .empty
  deriving Inhabited

namespace Ansi

def new (wtr : ByteArray) : Ansi := { wtr }

def write (self : Ansi) (buf : ByteArray) : Ansi := { wtr := self.wtr ++ buf }

def writeStr (self : Ansi) (s : String) : Ansi := self.write s.toUTF8

def reset (self : Ansi) : Ansi := self.writeStr "\x1B[0m"

def writeColor (self : Ansi) (fg : Bool) (c : Color) (intense : Bool) : Ansi :=
  let layer := if fg then "3" else "4"
  let writeIntense (clr : String) := self.writeStr s!"\x1B[{layer}8;5;{clr}m"
  let writeNormal (clr : String) := self.writeStr s!"\x1B[{layer}{clr}m"
  -- `write_var_ansi_code!` prints each code in decimal without leading zeros.
  let writeCustom (kind : String) (codes : List UInt8) :=
    self.writeStr (s!"\x1B[{layer}8;{kind};" ++ ";".intercalate (codes.map toString) ++ "m")
  if intense then
    match c with
    | .black => writeIntense "8"
    | .blue => writeIntense "12"
    | .green => writeIntense "10"
    | .red => writeIntense "9"
    | .cyan => writeIntense "14"
    | .magenta => writeIntense "13"
    | .yellow => writeIntense "11"
    | .white => writeIntense "15"
    | .ansi256 c => writeCustom "5" [c]
    | .rgb r g b => writeCustom "2" [r, g, b]
  else
    match c with
    | .black => writeNormal "0"
    | .blue => writeNormal "4"
    | .green => writeNormal "2"
    | .red => writeNormal "1"
    | .cyan => writeNormal "6"
    | .magenta => writeNormal "5"
    | .yellow => writeNormal "3"
    | .white => writeNormal "7"
    | .ansi256 c => writeCustom "5" [c]
    | .rgb r g b => writeCustom "2" [r, g, b]

def setColor (self : Ansi) (spec : ColorSpec) : Ansi := Id.run do
  let mut w := self
  if spec.reset then w := w.reset
  if spec.bold then w := w.writeStr "\x1B[1m"
  if spec.dimmed then w := w.writeStr "\x1B[2m"
  if spec.italic then w := w.writeStr "\x1B[3m"
  if spec.underline then w := w.writeStr "\x1B[4m"
  if spec.strikethrough then w := w.writeStr "\x1B[9m"
  if let some c := spec.fg then w := w.writeColor true c spec.intense
  if let some c := spec.bg then w := w.writeColor false c spec.intense
  return w

instance : WriteColor Ansi where
  write := write
  supportsColor _ := true
  setColor := setColor
  reset := reset

end Ansi

/-- An in-memory buffer that either drops colour settings or writes them as ANSI escape
sequences. -/
inductive Buffer where
  | noColor (w : NoColor)
  | ansi (w : Ansi)
  deriving Inhabited

namespace Buffer

/-- The bytes written so far. -/
def intoInner : Buffer → ByteArray
  | .noColor w => w.wtr
  | .ansi w => w.wtr

/-- Remove the bytes written so far. -/
def clear : Buffer → Buffer
  | .noColor _ => .noColor {}
  | .ansi _ => .ansi {}

instance : WriteColor Buffer where
  write
    | .noColor w, buf => .noColor (w.write buf)
    | .ansi w, buf => .ansi (w.write buf)
  supportsColor
    | .noColor _ => false
    | .ansi _ => true
  setColor
    | .noColor w, spec => .noColor (WriteColor.setColor w spec)
    | .ansi w, spec => .ansi (w.setColor spec)
  reset
    | .noColor w => .noColor (WriteColor.reset w)
    | .ansi w => .ansi w.reset

end Buffer

end Leangrep.Termcolor
