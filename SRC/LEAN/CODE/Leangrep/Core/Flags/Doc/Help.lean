import CODE.Leangrep.Core.Flags.Defs
import CODE.Leangrep.Core.Flags.Doc.Version

/-!
Port of `ripgrep/crates/core/flags/doc/help.rs`: the `-h` and `--help` text.

Deliberate differences from the Rust (D-015, A-3: our own help text):

- Only supported (core-tier) flags are listed, so the help never offers a flag that
  `checkSupported` rejects. A category with no supported flag is left out. A paragraph of the
  template names the refused ones instead (`refusedText`, A-94).
- `doc_long` is not ported (Flags.lean), so `generate_long` is `generate_short`, and
  `generate_long_flag`, `remove_roff` and `render_custom_markup` (`doc/mod.rs`) are not ported.
- The template is our own, built in code (`templateShort`), instead of `template.short.help`.
  The column layout (`generate_short_flag`, `format_short_columns`) is Rust's.
-/
namespace Leangrep.Core.Flags.Doc.Help
open Leangrep.Core.Flags

/-- Rust's `BTreeMap<Category, _>` order: the declaration order of `Category`. -/
def categories : List (Category × String) :=
  [(.input, "INPUT OPTIONS"), (.search, "SEARCH OPTIONS"), (.filter, "FILTER OPTIONS"),
   (.output, "OUTPUT OPTIONS"), (.outputModes, "OUTPUT MODES"),
   (.logging, "LOGGING OPTIONS"), (.otherBehaviors, "OTHER BEHAVIORS")]

/-- `text` wrapped at 80 columns, at spaces. -/
def wrap (text : String) : String := Id.run do
  let mut lines : Array String := #[]
  let mut cur := ""
  for w in text.splitOn " " do
    if cur.isEmpty then cur := w
    else if cur.length + 1 + w.length > 80 then
      lines := lines.push cur
      cur := w
    else cur := cur ++ " " ++ w
  return "\n".intercalate (lines.push cur).toList

/-- The flags leangrep recognises and refuses with an error (`supported := false` in `Defs`), in
`Defs.FLAGS` order, each as its short name, a slash and its long name, or the long name alone
(A-94, so users read it here rather than find it out). -/
def refusedText : String :=
  let names := (Defs.FLAGS.filter (!·.supported)).toList.map fun f =>
    (f.nameShort.map (s!"-{·}/")).getD "" ++ s!"--{f.nameLong}"
  wrap s!"Recognised and refused with an error: {", ".intercalate names}, \
    --hyperlink-format with a value other than an empty one or none, and --sort or \
    --sortr created."

/-- Our replacement for `template.short.help`, up to the first category. -/
def templateShort : String :=
  s!"leangrep {Version.generateDigits}
A port of ripgrep 15.2.0 to Lean 4.

leangrep recursively searches the current directory for lines matching a regex
pattern. By default, it respects gitignore rules and automatically skips hidden
files/directories and binary files. Only the flags listed below are supported.
{refusedText}

USAGE:
  leangrep [OPTIONS] PATTERN [PATH ...]

POSITIONAL ARGUMENTS:
  <PATTERN>   A regular expression used for searching.
  <PATH>...   A file or directory to search.
"

/-- `generate_short_flag`: the flag's name column and its description column. -/
def generateShortFlag (flag : Flag) : String × String :=
  let var := flag.docVariable.map fun s =>
    ((s.replace "SEPARATOR" "SEP").replace "REPLACEMENT" "TEXT").replace "NUM+SUFFIX?" "NUM"
  let col1 := match flag.nameShort with
    | some c => s!"-{c}, "
    | none => ""
  let col1 := col1 ++ s!"--{flag.nameLong}"
  let col1 := match var with
    | some v => col1 ++ s!"={v}"
    | none => col1
  (col1, flag.docShort)

/-- `format_short_columns`. -/
def formatShortColumns (cols : Array (String × String)) (maxcol1 : Nat) : String :=
  let pad := 2
  "\n".intercalate (cols.toList.map fun (c1, c2) =>
    "  " ++ c1 ++ "".pushn ' ' (maxcol1 - c1.length + pad) ++ c2)

/-- `generate_short`: the `-h` text. -/
def generateShort : String := Id.run do
  let flags := Defs.FLAGS.filter (·.supported)
  let maxcol1 := flags.foldl (fun m f => max m (generateShortFlag f).1.length) 0
  let mut out := templateShort
  for (cat, heading) in categories do
    let cols := (flags.filter (·.docCategory == cat)).map generateShortFlag
    if cols.isEmpty then continue
    out := out ++ s!"\n{heading}:\n{formatShortColumns cols maxcol1}\n"
  return out

/-- `generate_long`: the `--help` text. Without `doc_long`, the same as `-h`. -/
def generateLong : String := generateShort

end Leangrep.Core.Flags.Doc.Help
