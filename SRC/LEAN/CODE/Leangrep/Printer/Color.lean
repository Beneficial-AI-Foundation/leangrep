import CODE.Leangrep.Termcolor

/-!
Port of `ripgrep/crates/printer/src/color.rs`: `UserColorSpec` (one `--colors` value),
`ColorSpecs` (the merged specifications a printer colours with), `ColorError` and
`default_color_specs`.

Deliberate differences from the Rust:

- Order: Lean needs a definition before its use. `default_color_specs`, first in Rust, comes
  after the types it builds; `OutType`, `SpecType` and `Style` come before `SpecValue` and
  `UserColorSpec`, which hold them; the `FromStr` impls of the three come before
  `UserColorSpec`'s, which calls them; `ColorSpecs::new` and `default_with_color` come last.
- `default_color_specs` writes the four values out instead of parsing four strings and
  unwrapping (suite `printer-color` checks that they are the parsed strings). The path is
  magenta, and cyan on Windows, as in rg.
- `ColorSpecs`' getters are its fields. `merge_into` returns the new `ColorSpec`.
- `OutType::Match` is `OutType.«match»` (D-021).
-/
namespace Leangrep.Printer

open Leangrep.Termcolor (Color ColorSpec ParseColorError toLowercase)

/-- An error from parsing a colour specification. -/
inductive ColorError where
  | unrecognizedOutType (name : String)
  | unrecognizedSpecType (name : String)
  /-- The name, and termcolor's message for it. -/
  | unrecognizedColor (name msg : String)
  | unrecognizedStyle (name : String)
  | invalidFormat (original : String)
  deriving Repr, BEq

namespace ColorError

def fromParseError (err : ParseColorError) : ColorError :=
  .unrecognizedColor err.invalid (toString err)

protected def toString : ColorError → String
  | .unrecognizedOutType name =>
    s!"unrecognized output type '{name}'. Choose from: \
       path, line, column, match, highlight."
  | .unrecognizedSpecType name =>
    s!"unrecognized spec type '{name}'. Choose from: \
       fg, bg, style, none."
  | .unrecognizedColor _ msg => msg
  | .unrecognizedStyle name =>
    s!"unrecognized style attribute '{name}'. Choose from: \
       nobold, bold, nointense, intense, nounderline, \
       underline, noitalic, italic."
  | .invalidFormat original =>
    s!"invalid color spec format: '{original}'. Valid format is \
       '(path|line|column|match|highlight):(fg|bg|style):(value)'."

instance : ToString ColorError := ⟨ColorError.toString⟩

end ColorError

/-- A merged set of colour specifications, one for each part of the output that the printers
colour. The default has no colours. -/
structure ColorSpecs where
  path : ColorSpec := {}
  line : ColorSpec := {}
  column : ColorSpec := {}
  matched : ColorSpec := {}
  /-- For a whole line that has a match. -/
  highlight : ColorSpec := {}
  deriving Repr, BEq, Inhabited

/-- The parts of the output that can be coloured. -/
inductive OutType where
  | path | line | column | «match» | highlight
  deriving Repr, BEq

/-- The specification type. -/
inductive SpecType where
  | fg | bg | style | none
  deriving Repr, BEq

/-- The styles of a terminal. -/
inductive Style where
  | bold | noBold | intense | noIntense | underline | noUnderline | italic | noItalic
  deriving Repr, BEq

/-- The value a specification gives. -/
inductive SpecValue where
  | none
  | fg (color : Color)
  | bg (color : Color)
  | style (style : Style)
  deriving Repr, BEq

/-- One colour specification given by the user, `{type}:{attribute}:{value}`: the type is
`path`, `line`, `column`, `match` or `highlight`; the attribute `fg`, `bg`, `style`, or `none`
(no value; clears the type's settings); the value a colour or a style instruction. -/
structure UserColorSpec where
  ty : OutType
  value : SpecValue
  deriving Repr, BEq

/-- Merge this value into the given colour specification. -/
def SpecValue.mergeInto (self : SpecValue) (cspec : ColorSpec) : ColorSpec :=
  match self with
  | .none => cspec.clear
  | .fg c => { cspec with fg := some c }
  | .bg c => { cspec with bg := some c }
  | .style s =>
    match s with
    | .bold => { cspec with bold := true }
    | .noBold => { cspec with bold := false }
    | .intense => { cspec with intense := true }
    | .noIntense => { cspec with intense := false }
    | .underline => { cspec with underline := true }
    | .noUnderline => { cspec with underline := false }
    | .italic => { cspec with italic := true }
    | .noItalic => { cspec with italic := false }

namespace UserColorSpec

/-- Merge this specification into the given colour specification. -/
def mergeInto (self : UserColorSpec) (cspec : ColorSpec) : ColorSpec :=
  self.value.mergeInto cspec

/-- This specification as a termcolor `ColorSpec`, without its type. -/
def toColorSpec (self : UserColorSpec) : ColorSpec := self.mergeInto {}

end UserColorSpec

def OutType.fromStr (s : String) : Except ColorError OutType :=
  match toLowercase s with
  | "path" => .ok .path
  | "line" => .ok .line
  | "column" => .ok .column
  | "match" => .ok .match
  | "highlight" => .ok .highlight
  | _ => .error (.unrecognizedOutType s)

def SpecType.fromStr (s : String) : Except ColorError SpecType :=
  match toLowercase s with
  | "fg" => .ok .fg
  | "bg" => .ok .bg
  | "style" => .ok .style
  | "none" => .ok .none
  | _ => .error (.unrecognizedSpecType s)

def Style.fromStr (s : String) : Except ColorError Style :=
  match toLowercase s with
  | "bold" => .ok .bold
  | "nobold" => .ok .noBold
  | "intense" => .ok .intense
  | "nointense" => .ok .noIntense
  | "underline" => .ok .underline
  | "nounderline" => .ok .noUnderline
  | "italic" => .ok .italic
  | "noitalic" => .ok .noItalic
  | _ => .error (.unrecognizedStyle s)

/-- `FromStr for UserColorSpec`. -/
def UserColorSpec.fromStr (s : String) : Except ColorError UserColorSpec := do
  let (ty, spec, value?) ← match s.splitOn ":" with
    | [ty, spec] => pure (ty, spec, none)
    | [ty, spec, value] => pure (ty, spec, some value)
    | _ => throw (ColorError.invalidFormat s)
  let otype ← OutType.fromStr ty
  -- Rust's `pieces.len() < 3` check, made by each attribute that needs a value.
  let value : Except ColorError String := value?.elim (throw (.invalidFormat s)) pure
  let color : Except ColorError Color := do
    (Color.fromStr (← value)).mapError ColorError.fromParseError
  match ← SpecType.fromStr spec with
  | .none => return { ty := otype, value := .none }
  | .style => return { ty := otype, value := .style (← Style.fromStr (← value)) }
  | .fg => return { ty := otype, value := .fg (← color) }
  | .bg => return { ty := otype, value := .bg (← color) }

/-- The default colour specifications. Specifications added after these override them. -/
def defaultColorSpecs : Array UserColorSpec := #[
  { ty := .path, value := .fg (if System.Platform.isWindows then .cyan else .magenta) },
  { ty := .line, value := .fg .green },
  { ty := .match, value := .fg .red },
  { ty := .match, value := .style .bold }]

namespace ColorSpecs

/-- Merge the user's specifications, later ones over earlier ones. -/
def new (specs : Array UserColorSpec) : ColorSpecs :=
  specs.foldl (init := {}) fun merged spec =>
    match spec.ty with
    | .path => { merged with path := spec.mergeInto merged.path }
    | .line => { merged with line := spec.mergeInto merged.line }
    | .column => { merged with column := spec.mergeInto merged.column }
    | .match => { merged with matched := spec.mergeInto merged.matched }
    | .highlight => { merged with highlight := spec.mergeInto merged.highlight }

/-- The default specifications with colour; `ColorSpecs`' own default has none. -/
def defaultWithColor : ColorSpecs := new defaultColorSpecs

end ColorSpecs

end Leangrep.Printer
