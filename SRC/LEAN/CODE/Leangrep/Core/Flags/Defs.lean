import CODE.Leangrep.Core.Flags
import CODE.Leangrep.Cli.Human
import CODE.Leangrep.Os

/-!
Port of `ripgrep/crates/core/flags/defs.rs`: every flag, as a `Flag` value, and `FLAGS`.

Deliberate differences from the Rust:

- Each Rust unit struct and its `impl Flag` is one `def` of type `Flag`, named after the
  struct in lowerCamelCase (`IgnoreCase` is `ignoreCase`, `Type` is `type`), in Rust's file
  order.
- `doc_long` is not ported (D-015). The `#[test]` functions are in `Tests/Flags.lean`.
- Rust asserts `v.unwrap_switch()` in the `update` of a switch with no negation; the parser
  never gives such a flag `switch false`, so here the value is ignored.
- A flag value is an OS string (`Leangrep.Os`: D-008 as amended by A-18), as Rust's is an
  `OsString`. `convert.str` and `convert.string` are `OsStr::to_str` and `into_string`: they
  return the text (`Os.toStr?`), not the value, or Rust's error `value is not valid UTF-8`.
  Both are one function here (Rust's takes ownership). Every flag calls them where Rust does,
  and `convert.u64`, `convert.usize` and the two size converters call `convert.str` first.
  `--file` and `--ignore-file` take paths in Rust (`PathBuf`) and keep the OS string. Four
  skip-tier flags that convert in Rust (`--encoding`, `--engine`, `--generate`, `--pre-glob`)
  have an `update` that does nothing, so a value that is not UTF-8 is rejected with the others,
  after parsing, whatever its text. `--hyperlink-format` converts as Rust does (A-20, below). `convert` comes first
  (Lean needs it declared before use; Rust has it at the end of the file).
- The 13 skip-tier flags (SCOPE.md) are all here too, so the parser recognises every name.
  Twelve have `supported := false`: the parser records them in `LowArgs.unsupported` and
  `checkSupported` (Parse.lean) rejects them after parsing. Eleven of those have an `update`
  that does nothing; `--no-pcre2-unicode` sets `no_unicode` as Rust does, because `defs.rs`'s
  tests of `--no-unicode` use it. The thirteenth, `--hyperlink-format`, accepts the values that
  turn hyperlinks off and records any other in `unsupported` itself (A-20, PLAN.md P11.17). None is a stub: SCOPE.md says they are not planned. The other 91 flags (40
  core, 51 later; P11.12 ported the last of them) are `supported` and their `update`s are Rust's;
  no marker for unfinished work is left in this file, and PROGRESS.md "Stubs" has no row for it.
  `--hyperlink-format`'s choices (computed from the printer's aliases in Rust) are left empty: the
  port has only `none`.
-/
namespace Leangrep.Core.Flags.Defs
open Leangrep.Core.Flags

namespace convert

/-- `convert::str`: the text of the OS string `v`, or an error when its bytes are not UTF-8. -/
def str (v : String) : Except String String :=
  match Os.toStr? v with
  | some s => .ok s
  | none => .error "value is not valid UTF-8"

/-- `convert::string`: `convert::str` where Rust takes the value by ownership. -/
def string (v : String) : Except String String := str v

/-- Rust's `str::parse::<u64>` of `str(v)`: an optional `+`, then at least one ASCII digit, at
most `u64::MAX`. -/
def u64 (v : String) : Except String Nat := do
  let v ← str v
  let ds := if v.startsWith "+" then v.drop 1 else v
  -- `toNat?` alone also takes `1_000`, which Rust rejects.
  let some n := (if ds.all Char.isDigit then ds.toNat? else none)
    | throw "value is not a valid number"
  unless n < 2 ^ 64 do throw "value is not a valid number"
  return n

/-- Rust's `str::parse::<usize>` on a 64-bit target (D-014: Linux), the same as `u64`. -/
def usize (v : String) : Except String Nat := u64 v

/-- `parse_human_readable_size` of `str(v)`, with anyhow's context "invalid size". -/
def humanReadableU64 (v : String) : Except String Nat := do
  let v ← str v
  (Cli.parseHumanReadableSize v).mapError (s!"invalid size: {·}")

/-- `human_readable_u64`, then a check that the size fits a `usize`. It always does: `usize`
is 64 bits here (D-014), as in Rust on the same target. -/
def humanReadableUsize (v : String) : Except String Nat := do
  let size ← humanReadableU64 v
  unless size < 2 ^ 64 do throw "size is too big"
  return size

end convert

/-- `--after-context` -/
def afterContext : Flag where
  isSwitch := false
  nameShort := some 'A'
  nameLong := "after-context"
  docVariable := some "NUM"
  docCategory := .output
  docShort := "Show NUM lines after each match."
  update v args := do return { args with context := args.context.setAfter (← convert.usize v.unwrapValue) }

/-- `--auto-hybrid-regex` (skip tier: rejected after parsing) -/
def autoHybridRegex : Flag where
  isSwitch := true
  nameLong := "auto-hybrid-regex"
  nameNegated := some "no-auto-hybrid-regex"
  docCategory := .search
  docShort := "(DEPRECATED) Use PCRE2 if appropriate."
  supported := false
  update _ args := .ok args -- skip tier (SCOPE.md): never ported

/-- `--before-context` -/
def beforeContext : Flag where
  isSwitch := false
  nameShort := some 'B'
  nameLong := "before-context"
  docVariable := some "NUM"
  docCategory := .output
  docShort := "Show NUM lines before each match."
  update v args := do return { args with context := args.context.setBefore (← convert.usize v.unwrapValue) }

/-- `--binary` -/
def binary : Flag where
  isSwitch := true
  nameLong := "binary"
  nameNegated := some "no-binary"
  docCategory := .filter
  docShort := "Search binary files."
  update v args := .ok { args with binary := if v.unwrapSwitch then .searchAndSuppress else .auto }

/-- `--block-buffered` -/
def blockBuffered : Flag where
  isSwitch := true
  nameLong := "block-buffered"
  nameNegated := some "no-block-buffered"
  docCategory := .output
  docShort := "Force block buffering."
  update v args := .ok { args with buffer := if v.unwrapSwitch then .block else .auto }

/-- `--byte-offset` -/
def byteOffset : Flag where
  isSwitch := true
  nameShort := some 'b'
  nameLong := "byte-offset"
  nameNegated := some "no-byte-offset"
  docCategory := .output
  docShort := "Print the byte offset for each matching line."
  update v args := .ok { args with byteOffset := v.unwrapSwitch }

/-- `--case-sensitive` -/
def caseSensitive : Flag where
  isSwitch := true
  nameShort := some 's'
  nameLong := "case-sensitive"
  docCategory := .search
  docShort := "Search case sensitively (default)."
  update _ args := .ok { args with case := .sensitive }

/-- `--color` -/
def color : Flag where
  isSwitch := false
  nameLong := "color"
  docVariable := some "WHEN"
  docCategory := .output
  docShort := "When to use color."
  docChoices := #["never", "auto", "always", "ansi"]
  update v args := do
    let color ← match ← convert.str v.unwrapValue with
      | "never" => pure ColorChoice.never
      | "auto" => pure .auto
      | "always" => pure .always
      | "ansi" => pure .ansi
      | unk => throw s!"choice '{unk}' is unrecognized"
    return { args with color }

/-- `--colors` -/
def colors : Flag where
  isSwitch := false
  nameLong := "colors"
  docVariable := some "COLOR_SPEC"
  docCategory := .output
  docShort := "Configure color settings and styles."
  update v args := do
    let spec ← (Printer.UserColorSpec.fromStr (← convert.str v.unwrapValue)).mapError toString
    return { args with colors := args.colors.push spec }

/-- `--column` -/
def column : Flag where
  isSwitch := true
  nameLong := "column"
  nameNegated := some "no-column"
  docCategory := .output
  docShort := "Show column numbers."
  update v args := .ok { args with column := some v.unwrapSwitch }

/-- `--context` -/
def context : Flag where
  isSwitch := false
  nameShort := some 'C'
  nameLong := "context"
  docVariable := some "NUM"
  docCategory := .output
  docShort := "Show NUM lines before and after each match."
  update v args := do return { args with context := args.context.setBoth (← convert.usize v.unwrapValue) }

/-- `--context-separator` -/
def contextSeparator : Flag where
  isSwitch := false
  nameLong := "context-separator"
  nameNegated := some "no-context-separator"
  docVariable := some "SEPARATOR"
  docCategory := .output
  docShort := "Set the separator for contextual chunks."
  update v args := do
    let contextSeparator ← match v with
      | .switch true => panic! "flag can only be disabled" -- unreachable: the parser gives a value flag only `switch false`, from its negation
      | .switch false => pure .disabled
      | .value s => ContextSeparator.new s
    return { args with contextSeparator }

/-- `--count` -/
def count : Flag where
  isSwitch := true
  nameShort := some 'c'
  nameLong := "count"
  docCategory := .outputModes
  docShort := "Show count of matching lines for each file."
  update _ args := .ok { args with mode := args.mode.update (.search .count) }

/-- `--count-matches` -/
def countMatches : Flag where
  isSwitch := true
  nameLong := "count-matches"
  docCategory := .outputModes
  docShort := "Show count of every match for each file."
  update _ args := .ok { args with mode := args.mode.update (.search .countMatches) }

/-- `--crlf` -/
def crlf : Flag where
  isSwitch := true
  nameLong := "crlf"
  nameNegated := some "no-crlf"
  docCategory := .search
  docShort := "Use CRLF line terminators (nice for Windows)."
  update v args := .ok { args with crlf := v.unwrapSwitch, nullData := !v.unwrapSwitch && args.nullData }

/-- `--debug` -/
def debug : Flag where
  isSwitch := true
  nameLong := "debug"
  docCategory := .logging
  docShort := "Show debug messages."
  update _ args := .ok { args with logging := some .debug }

/-- `--dfa-size-limit` -/
def dfaSizeLimit : Flag where
  isSwitch := false
  nameLong := "dfa-size-limit"
  docVariable := some "NUM+SUFFIX?"
  docCategory := .search
  docShort := "The upper size limit of the regex DFA."
  update v args := do return { args with dfaSizeLimit := some (← convert.humanReadableUsize v.unwrapValue) }

/-- `--encoding` (skip tier: rejected after parsing) -/
def encoding : Flag where
  isSwitch := false
  nameShort := some 'E'
  nameLong := "encoding"
  nameNegated := some "no-encoding"
  docVariable := some "ENCODING"
  docCategory := .search
  docShort := "Specify the text encoding of files to search."
  supported := false
  update _ args := .ok args -- skip tier (SCOPE.md): never ported

/-- `--engine` (skip tier: rejected after parsing) -/
def engine : Flag where
  isSwitch := false
  nameLong := "engine"
  docVariable := some "ENGINE"
  docCategory := .search
  docShort := "Specify which regex engine to use."
  docChoices := #["default", "pcre2", "auto"]
  supported := false
  update _ args := .ok args -- skip tier (SCOPE.md): never ported

/-- `--field-context-separator` -/
def fieldContextSeparator : Flag where
  isSwitch := false
  nameLong := "field-context-separator"
  docVariable := some "SEPARATOR"
  docCategory := .output
  docShort := "Set the field context separator."
  update v args := do return { args with fieldContextSeparator := ← FieldContextSeparator.new v.unwrapValue }

/-- `--field-match-separator` -/
def fieldMatchSeparator : Flag where
  isSwitch := false
  nameLong := "field-match-separator"
  docVariable := some "SEPARATOR"
  docCategory := .output
  docShort := "Set the field match separator."
  update v args := do return { args with fieldMatchSeparator := ← FieldMatchSeparator.new v.unwrapValue }

/-- `--file` -/
def file : Flag where
  isSwitch := false
  nameShort := some 'f'
  nameLong := "file"
  docVariable := some "PATTERNFILE"
  docCategory := .input
  docShort := "Search for patterns from the given file."
  update v args := .ok { args with patterns := args.patterns.push (.file v.unwrapValue) }

/-- `--files` -/
def files : Flag where
  isSwitch := true
  nameLong := "files"
  docCategory := .otherBehaviors
  docShort := "Print each file that would be searched."
  update _ args := .ok { args with mode := args.mode.update .files }

/-- `--files-with-matches` -/
def filesWithMatches : Flag where
  isSwitch := true
  nameShort := some 'l'
  nameLong := "files-with-matches"
  docCategory := .outputModes
  docShort := "Print the paths with at least one match."
  update _ args := .ok { args with mode := args.mode.update (.search .filesWithMatches) }

/-- `--files-without-match` -/
def filesWithoutMatch : Flag where
  isSwitch := true
  nameLong := "files-without-match"
  docCategory := .outputModes
  docShort := "Print the paths that contain zero matches."
  update _ args := .ok { args with mode := args.mode.update (.search .filesWithoutMatch) }

/-- `--fixed-strings` -/
def fixedStrings : Flag where
  isSwitch := true
  nameShort := some 'F'
  nameLong := "fixed-strings"
  nameNegated := some "no-fixed-strings"
  docCategory := .search
  docShort := "Treat all patterns as literals."
  update v args := .ok { args with fixedStrings := v.unwrapSwitch }

/-- `--follow` -/
def follow : Flag where
  isSwitch := true
  nameShort := some 'L'
  nameLong := "follow"
  nameNegated := some "no-follow"
  docCategory := .filter
  docShort := "Follow symbolic links."
  update v args := .ok { args with follow := v.unwrapSwitch }

/-- `--generate` (skip tier: rejected after parsing) -/
def generate : Flag where
  isSwitch := false
  nameLong := "generate"
  docVariable := some "KIND"
  docCategory := .otherBehaviors
  docShort := "Generate man pages and completion scripts."
  docChoices := #["man", "complete-bash", "complete-zsh", "complete-fish", "complete-powershell"]
  supported := false
  update _ args := .ok args -- skip tier (SCOPE.md): never ported

/-- `--glob` -/
def glob : Flag where
  isSwitch := false
  nameShort := some 'g'
  nameLong := "glob"
  docVariable := some "GLOB"
  docCategory := .filter
  docShort := "Include or exclude file paths."
  update v args := do return { args with globs := args.globs.push (← convert.string v.unwrapValue) }

/-- `--glob-case-insensitive` -/
def globCaseInsensitive : Flag where
  isSwitch := true
  nameLong := "glob-case-insensitive"
  nameNegated := some "no-glob-case-insensitive"
  docCategory := .filter
  docShort := "Process all glob patterns case insensitively."
  update v args := .ok { args with globCaseInsensitive := v.unwrapSwitch }

/-- `--heading` -/
def heading : Flag where
  isSwitch := true
  nameLong := "heading"
  nameNegated := some "no-heading"
  docCategory := .output
  docShort := "Print matches grouped by each file."
  update v args := .ok { args with heading := some v.unwrapSwitch }

/-- `--help` -/
def help : Flag where
  isSwitch := true
  nameShort := some 'h'
  nameLong := "help"
  docCategory := .output
  docShort := "Show help output."
  update _ args := .ok args -- -h and --help are special cases in the parser

/-- `--hidden` -/
def hidden : Flag where
  isSwitch := true
  nameShort := some '.'
  nameLong := "hidden"
  nameNegated := some "no-hidden"
  docCategory := .filter
  docShort := "Search hidden files and directories."
  update v args := .ok { args with hidden := v.unwrapSwitch }

/-- `--hostname-bin` (skip tier: rejected after parsing) -/
def hostnameBin : Flag where
  isSwitch := false
  nameLong := "hostname-bin"
  docVariable := some "COMMAND"
  docCategory := .output
  docShort := "Run a program to get this system's hostname."
  supported := false
  update _ args := .ok args -- skip tier (SCOPE.md): never ported

/-- `--hyperlink-format` (skip tier, A-20): the empty format and the alias `none` (Rust's
`HyperlinkFormat::from_str`: an alias first, `none`'s format is empty) turn hyperlinks off, the
only state the port has, and are accepted. Any other value is recorded in `unsupported` and
rejected after parsing, as the other skip-tier flags are. The last occurrence wins, as Rust's
`args.hyperlink_format = format` does. -/
def hyperlinkFormat : Flag where
  isSwitch := false
  nameLong := "hyperlink-format"
  docVariable := some "FORMAT"
  docCategory := .output
  docShort := "Set the format of hyperlinks."
  update v args := do
    let s ← convert.str v.unwrapValue
    let rest := args.unsupported.filter (· != "--hyperlink-format")
    return { args with
      unsupported := if s.isEmpty || s == "none" then rest else rest.push "--hyperlink-format" }

/-- `--iglob` -/
def iglob : Flag where
  isSwitch := false
  nameLong := "iglob"
  docVariable := some "GLOB"
  docCategory := .filter
  docShort := "Include/exclude paths case insensitively."
  update v args := do return { args with iglobs := args.iglobs.push (← convert.string v.unwrapValue) }

/-- `--ignore-case` -/
def ignoreCase : Flag where
  isSwitch := true
  nameShort := some 'i'
  nameLong := "ignore-case"
  docCategory := .search
  docShort := "Case insensitive search."
  update _ args := .ok { args with case := .insensitive }

/-- `--ignore-file` -/
def ignoreFile : Flag where
  isSwitch := false
  nameLong := "ignore-file"
  docVariable := some "PATH"
  docCategory := .filter
  docShort := "Specify additional ignore files."
  update v args := .ok { args with ignoreFile := args.ignoreFile.push v.unwrapValue }

/-- `--ignore-file-case-insensitive` -/
def ignoreFileCaseInsensitive : Flag where
  isSwitch := true
  nameLong := "ignore-file-case-insensitive"
  nameNegated := some "no-ignore-file-case-insensitive"
  docCategory := .filter
  docShort := "Process ignore files case insensitively."
  update v args := .ok { args with ignoreFileCaseInsensitive := v.unwrapSwitch }

/-- `--include-zero` -/
def includeZero : Flag where
  isSwitch := true
  nameLong := "include-zero"
  nameNegated := some "no-include-zero"
  docCategory := .output
  docShort := "Include zero matches in summary output."
  update v args := .ok { args with includeZero := v.unwrapSwitch }

/-- `--invert-match` -/
def invertMatch : Flag where
  isSwitch := true
  nameShort := some 'v'
  nameLong := "invert-match"
  nameNegated := some "no-invert-match"
  docCategory := .search
  docShort := "Invert matching."
  update v args := .ok { args with invertMatch := v.unwrapSwitch }

/-- `--json` -/
def json : Flag where
  isSwitch := true
  nameLong := "json"
  nameNegated := some "no-json"
  docCategory := .outputModes
  docShort := "Show search results in a JSON Lines format."
  update v args :=
    if v.unwrapSwitch then .ok { args with mode := args.mode.update (.search .json) }
    -- --no-json only reverts to the default mode if the mode is JSON.
    else if args.mode == .search .json then .ok { args with mode := args.mode.update (.search .standard) }
    else .ok args

/-- `--line-buffered` -/
def lineBuffered : Flag where
  isSwitch := true
  nameLong := "line-buffered"
  nameNegated := some "no-line-buffered"
  docCategory := .output
  docShort := "Force line buffering."
  update v args := .ok { args with buffer := if v.unwrapSwitch then .line else .auto }

/-- `--line-number` -/
def lineNumber : Flag where
  isSwitch := true
  nameShort := some 'n'
  nameLong := "line-number"
  docCategory := .output
  docShort := "Show line numbers."
  update _ args := .ok { args with lineNumber := some true }

/-- `--no-line-number` -/
def lineNumberNo : Flag where
  isSwitch := true
  nameShort := some 'N'
  nameLong := "no-line-number"
  docCategory := .output
  docShort := "Suppress line numbers."
  update _ args := .ok { args with lineNumber := some false }

/-- `--line-regexp` -/
def lineRegexp : Flag where
  isSwitch := true
  nameShort := some 'x'
  nameLong := "line-regexp"
  docCategory := .search
  docShort := "Show matches surrounded by line boundaries."
  update _ args := .ok { args with boundary := some .line }

/-- `--max-columns` -/
def maxColumns : Flag where
  isSwitch := false
  nameShort := some 'M'
  nameLong := "max-columns"
  docVariable := some "NUM"
  docCategory := .output
  docShort := "Omit lines longer than this limit."
  update v args := do
    let max ← convert.u64 v.unwrapValue
    return { args with maxColumns := if max == 0 then none else some max }

/-- `--max-columns-preview` -/
def maxColumnsPreview : Flag where
  isSwitch := true
  nameLong := "max-columns-preview"
  nameNegated := some "no-max-columns-preview"
  docCategory := .output
  docShort := "Show preview for lines exceeding the limit."
  update v args := .ok { args with maxColumnsPreview := v.unwrapSwitch }

/-- `--max-count` -/
def maxCount : Flag where
  isSwitch := false
  nameShort := some 'm'
  nameLong := "max-count"
  docVariable := some "NUM"
  docCategory := .search
  docShort := "Limit the number of matching lines."
  update v args := do return { args with maxCount := some (← convert.u64 v.unwrapValue) }

/-- `--max-depth` -/
def maxDepth : Flag where
  isSwitch := false
  nameShort := some 'd'
  nameLong := "max-depth"
  aliases := #["maxdepth"]
  docVariable := some "NUM"
  docCategory := .filter
  docShort := "Descend at most NUM directories."
  update v args := do return { args with maxDepth := some (← convert.usize v.unwrapValue) }

/-- `--max-filesize` -/
def maxFilesize : Flag where
  isSwitch := false
  nameLong := "max-filesize"
  docVariable := some "NUM+SUFFIX?"
  docCategory := .filter
  docShort := "Ignore files larger than NUM in size."
  update v args := do return { args with maxFilesize := some (← convert.humanReadableU64 v.unwrapValue) }

/-- `--mmap` -/
def mmap : Flag where
  isSwitch := true
  nameLong := "mmap"
  nameNegated := some "no-mmap"
  docCategory := .search
  docShort := "Search with memory maps when possible."
  update v args := .ok { args with mmap := if v.unwrapSwitch then .alwaysTryMmap else .never }

/-- `--multiline` -/
def multiline : Flag where
  isSwitch := true
  nameShort := some 'U'
  nameLong := "multiline"
  nameNegated := some "no-multiline"
  docCategory := .search
  docShort := "Enable searching across multiple lines."
  update v args := .ok { args with
    multiline := v.unwrapSwitch, stopOnNonmatch := !v.unwrapSwitch && args.stopOnNonmatch }

/-- `--multiline-dotall` -/
def multilineDotall : Flag where
  isSwitch := true
  nameLong := "multiline-dotall"
  nameNegated := some "no-multiline-dotall"
  docCategory := .search
  docShort := "Make '.' match line terminators."
  update v args := .ok { args with multilineDotall := v.unwrapSwitch }

/-- `--no-config` -/
def noConfig : Flag where
  isSwitch := true
  nameLong := "no-config"
  docCategory := .otherBehaviors
  docShort := "Never read configuration files."
  update _ args := .ok { args with noConfig := true }

/-- `--no-ignore` -/
def noIgnore : Flag where
  isSwitch := true
  nameLong := "no-ignore"
  nameNegated := some "ignore"
  docCategory := .filter
  docShort := "Don't use ignore files."
  update v args :=
    let yes := v.unwrapSwitch
    .ok { args with noIgnoreDot := yes, noIgnoreExclude := yes, noIgnoreGlobal := yes,
                    noIgnoreParent := yes, noIgnoreVcs := yes }

/-- `--no-ignore-dot` -/
def noIgnoreDot : Flag where
  isSwitch := true
  nameLong := "no-ignore-dot"
  nameNegated := some "ignore-dot"
  docCategory := .filter
  docShort := "Don't use .ignore or .rgignore files."
  update v args := .ok { args with noIgnoreDot := v.unwrapSwitch }

/-- `--no-ignore-exclude` -/
def noIgnoreExclude : Flag where
  isSwitch := true
  nameLong := "no-ignore-exclude"
  nameNegated := some "ignore-exclude"
  docCategory := .filter
  docShort := "Don't use local exclusion files."
  update v args := .ok { args with noIgnoreExclude := v.unwrapSwitch }

/-- `--no-ignore-files` -/
def noIgnoreFiles : Flag where
  isSwitch := true
  nameLong := "no-ignore-files"
  nameNegated := some "ignore-files"
  docCategory := .filter
  docShort := "Don't use --ignore-file arguments."
  update v args := .ok { args with noIgnoreFiles := v.unwrapSwitch }

/-- `--no-ignore-global` -/
def noIgnoreGlobal : Flag where
  isSwitch := true
  nameLong := "no-ignore-global"
  nameNegated := some "ignore-global"
  docCategory := .filter
  docShort := "Don't use global ignore files."
  update v args := .ok { args with noIgnoreGlobal := v.unwrapSwitch }

/-- `--no-ignore-messages` -/
def noIgnoreMessages : Flag where
  isSwitch := true
  nameLong := "no-ignore-messages"
  nameNegated := some "ignore-messages"
  docCategory := .logging
  docShort := "Suppress gitignore parse error messages."
  update v args := .ok { args with noIgnoreMessages := v.unwrapSwitch }

/-- `--no-ignore-parent` -/
def noIgnoreParent : Flag where
  isSwitch := true
  nameLong := "no-ignore-parent"
  nameNegated := some "ignore-parent"
  docCategory := .filter
  docShort := "Don't use ignore files in parent directories."
  update v args := .ok { args with noIgnoreParent := v.unwrapSwitch }

/-- `--no-ignore-vcs` -/
def noIgnoreVcs : Flag where
  isSwitch := true
  nameLong := "no-ignore-vcs"
  nameNegated := some "ignore-vcs"
  docCategory := .filter
  docShort := "Don't use ignore files from source control."
  update v args := .ok { args with noIgnoreVcs := v.unwrapSwitch }

/-- `--no-messages` -/
def noMessages : Flag where
  isSwitch := true
  nameLong := "no-messages"
  nameNegated := some "messages"
  docCategory := .logging
  docShort := "Suppress some error messages."
  update v args := .ok { args with noMessages := v.unwrapSwitch }

/-- `--no-pcre2-unicode` (skip tier: rejected after parsing) -/
def noPcre2Unicode : Flag where
  isSwitch := true
  nameLong := "no-pcre2-unicode"
  nameNegated := some "pcre2-unicode"
  docCategory := .search
  docShort := "(DEPRECATED) Disable Unicode mode for PCRE2."
  supported := false
  update v args := .ok { args with noUnicode := v.unwrapSwitch } -- skip tier (SCOPE.md)

/-- `--no-require-git` -/
def noRequireGit : Flag where
  isSwitch := true
  nameLong := "no-require-git"
  nameNegated := some "require-git"
  docCategory := .filter
  docShort := "Use .gitignore outside of git repositories."
  update v args := .ok { args with noRequireGit := v.unwrapSwitch }

/-- `--no-unicode` -/
def noUnicode : Flag where
  isSwitch := true
  nameLong := "no-unicode"
  nameNegated := some "unicode"
  docCategory := .search
  docShort := "Disable Unicode mode."
  update v args := .ok { args with noUnicode := v.unwrapSwitch }

/-- `--null` -/
def null : Flag where
  isSwitch := true
  nameShort := some '0'
  nameLong := "null"
  docCategory := .output
  docShort := "Print a NUL byte after file paths."
  update _ args := .ok { args with null := true }

/-- `--null-data` -/
def nullData : Flag where
  isSwitch := true
  nameLong := "null-data"
  docCategory := .search
  docShort := "Use NUL as a line terminator."
  update _ args := .ok { args with crlf := false, nullData := true }

/-- `--one-file-system` (skip tier: rejected after parsing) -/
def oneFileSystem : Flag where
  isSwitch := true
  nameLong := "one-file-system"
  nameNegated := some "no-one-file-system"
  docCategory := .filter
  docShort := "Skip directories on other file systems."
  supported := false
  update _ args := .ok args -- skip tier (SCOPE.md): never ported

/-- `--only-matching` -/
def onlyMatching : Flag where
  isSwitch := true
  nameShort := some 'o'
  nameLong := "only-matching"
  docCategory := .output
  docShort := "Print only matched parts of a line."
  update _ args := .ok { args with onlyMatching := true }

/-- `--path-separator` -/
def pathSeparator : Flag where
  isSwitch := false
  nameLong := "path-separator"
  docVariable := some "SEPARATOR"
  docCategory := .output
  docShort := "Set the path separator for printing paths."
  update v args := do
    let s ← convert.string v.unwrapValue
    let raw := Cli.unescape s
    let sep ← if raw.isEmpty then pure none
      else if raw.size == 1 then pure (some raw[0]!)
      else throw s!"A path separator must be exactly one byte, but the given separator is \
        {raw.size} bytes: {s}\nIn some shells on Windows '/' is automatically expanded. \
        Use '//' instead."
    return { args with pathSeparator := sep }

/-- `--passthru` -/
def passthru : Flag where
  isSwitch := true
  nameLong := "passthru"
  aliases := #["passthrough"]
  docCategory := .output
  docShort := "Print both matching and non-matching lines."
  update _ args := .ok { args with context := .passthru }

/-- `--pcre2` (skip tier: rejected after parsing) -/
def pcre2 : Flag where
  isSwitch := true
  nameShort := some 'P'
  nameLong := "pcre2"
  nameNegated := some "no-pcre2"
  docCategory := .search
  docShort := "Enable PCRE2 matching."
  supported := false
  update _ args := .ok args -- skip tier (SCOPE.md): never ported

/-- `--pcre2-version` (skip tier: rejected after parsing) -/
def pcre2Version : Flag where
  isSwitch := true
  nameLong := "pcre2-version"
  docCategory := .otherBehaviors
  docShort := "Print the version of PCRE2 that leangrep uses."
  supported := false
  update _ args := .ok args -- skip tier (SCOPE.md): never ported

/-- `--pre` (skip tier: rejected after parsing) -/
def pre : Flag where
  isSwitch := false
  nameLong := "pre"
  nameNegated := some "no-pre"
  docVariable := some "COMMAND"
  docCategory := .input
  docShort := "Search output of COMMAND for each PATH."
  supported := false
  update _ args := .ok args -- skip tier (SCOPE.md): never ported

/-- `--pre-glob` (skip tier: rejected after parsing) -/
def preGlob : Flag where
  isSwitch := false
  nameLong := "pre-glob"
  docVariable := some "GLOB"
  docCategory := .input
  docShort := "Include or exclude files from a preprocessor."
  supported := false
  update _ args := .ok args -- skip tier (SCOPE.md): never ported

/-- `--pretty` -/
def pretty : Flag where
  isSwitch := true
  nameShort := some 'p'
  nameLong := "pretty"
  docCategory := .output
  docShort := "Alias for colors, headings and line numbers."
  update _ args :=
    .ok { args with color := .always, heading := some true, lineNumber := some true }

/-- `--quiet` -/
def quiet : Flag where
  isSwitch := true
  nameShort := some 'q'
  nameLong := "quiet"
  docCategory := .output
  docShort := "Do not print anything to stdout."
  update _ args := .ok { args with quiet := true }

/-- `--regex-size-limit` -/
def regexSizeLimit : Flag where
  isSwitch := false
  nameLong := "regex-size-limit"
  docVariable := some "NUM+SUFFIX?"
  docCategory := .search
  docShort := "The size limit of the compiled regex."
  update v args := do return { args with regexSizeLimit := some (← convert.humanReadableUsize v.unwrapValue) }

/-- `--regexp` -/
def regexp : Flag where
  isSwitch := false
  nameShort := some 'e'
  nameLong := "regexp"
  docVariable := some "PATTERN"
  docCategory := .input
  docShort := "A pattern to search for."
  update v args := do return { args with patterns := args.patterns.push (.regexp (← convert.string v.unwrapValue)) }

/-- `--replace` -/
def replace : Flag where
  isSwitch := false
  nameShort := some 'r'
  nameLong := "replace"
  docVariable := some "REPLACEMENT"
  docCategory := .output
  docShort := "Replace matches with the given text."
  update v args := do return { args with replace := some (← convert.string v.unwrapValue).toUTF8 }

/-- `--search-zip` (skip tier: rejected after parsing) -/
def searchZip : Flag where
  isSwitch := true
  nameShort := some 'z'
  nameLong := "search-zip"
  nameNegated := some "no-search-zip"
  docCategory := .input
  docShort := "Search in compressed files."
  supported := false
  update _ args := .ok args -- skip tier (SCOPE.md): never ported

/-- `--smart-case` -/
def smartCase : Flag where
  isSwitch := true
  nameShort := some 'S'
  nameLong := "smart-case"
  docCategory := .search
  docShort := "Smart case search."
  update _ args := .ok { args with case := .smart }

/-- `--sort-files` -/
def sortFiles : Flag where
  isSwitch := true
  nameLong := "sort-files"
  nameNegated := some "no-sort-files"
  docCategory := .output
  docShort := "(DEPRECATED) Sort results by file path."
  update v args :=
    .ok { args with sort := if v.unwrapSwitch then some { reverse := false, kind := .path } else none }

/-- The `match` that `Sort::update` and `Sortr::update` each write out: `none` for the choice
`none` (it clears the sort), else the kind. Rust has it twice; here it is one function. -/
def sortModeKind (choice : String) : Except String (Option SortModeKind) :=
  match choice with
  | "none" => .ok none
  | "path" => .ok (some .path)
  | "modified" => .ok (some .lastModified)
  | "accessed" => .ok (some .lastAccessed)
  | "created" => .ok (some .created)
  | unk => .error s!"choice '{unk}' is unrecognized"

/-- `--sort` -/
def sort : Flag where
  isSwitch := false
  nameLong := "sort"
  docVariable := some "SORTBY"
  docCategory := .output
  docShort := "Sort results in ascending order."
  docChoices := #["none", "path", "modified", "accessed", "created"]
  update v args := do
    let kind ← sortModeKind (← convert.str v.unwrapValue)
    return { args with sort := kind.map fun kind => { reverse := false, kind } }

/-- `--sortr` -/
def sortr : Flag where
  isSwitch := false
  nameLong := "sortr"
  docVariable := some "SORTBY"
  docCategory := .output
  docShort := "Sort results in descending order."
  docChoices := #["none", "path", "modified", "accessed", "created"]
  update v args := do
    let kind ← sortModeKind (← convert.str v.unwrapValue)
    return { args with sort := kind.map fun kind => { reverse := true, kind } }

/-- `--stats` -/
def stats : Flag where
  isSwitch := true
  nameLong := "stats"
  nameNegated := some "no-stats"
  docCategory := .logging
  docShort := "Print statistics about the search."
  update v args := .ok { args with stats := v.unwrapSwitch }

/-- `--stop-on-nonmatch` -/
def stopOnNonmatch : Flag where
  isSwitch := true
  nameLong := "stop-on-nonmatch"
  docCategory := .search
  docShort := "Stop searching after a non-match."
  update _ args := .ok { args with stopOnNonmatch := true, multiline := false }

/-- `--text` -/
def text : Flag where
  isSwitch := true
  nameShort := some 'a'
  nameLong := "text"
  nameNegated := some "no-text"
  docCategory := .search
  docShort := "Search binary files as if they were text."
  update v args := .ok { args with binary := if v.unwrapSwitch then .asText else .auto }

/-- `--threads` -/
def threads : Flag where
  isSwitch := false
  nameShort := some 'j'
  nameLong := "threads"
  docVariable := some "NUM"
  docCategory := .search
  docShort := "Set the approximate number of threads to use."
  update v args :=
    do
    let threads ← convert.usize v.unwrapValue
    return { args with threads := if threads == 0 then none else some threads }

/-- `--trace` -/
def trace : Flag where
  isSwitch := true
  nameLong := "trace"
  docCategory := .logging
  docShort := "Show trace messages."
  update _ args := .ok { args with logging := some .trace }

/-- `--trim` -/
def trim : Flag where
  isSwitch := true
  nameLong := "trim"
  nameNegated := some "no-trim"
  docCategory := .output
  docShort := "Trim prefix whitespace from matches."
  update v args := .ok { args with trim := v.unwrapSwitch }

/-- `--type` -/
def type : Flag where
  isSwitch := false
  nameShort := some 't'
  nameLong := "type"
  docVariable := some "TYPE"
  docCategory := .filter
  docShort := "Only search files matching TYPE."
  update v args := do return { args with typeChanges := args.typeChanges.push (.select (← convert.string v.unwrapValue)) }

/-- `--type-add` -/
def typeAdd : Flag where
  isSwitch := false
  nameLong := "type-add"
  docVariable := some "TYPESPEC"
  docCategory := .filter
  docShort := "Add a new glob for a file type."
  update v args := do return { args with typeChanges := args.typeChanges.push (.add (← convert.string v.unwrapValue)) }

/-- `--type-clear` -/
def typeClear : Flag where
  isSwitch := false
  nameLong := "type-clear"
  docVariable := some "TYPE"
  docCategory := .filter
  docShort := "Clear globs for a file type."
  update v args := do return { args with typeChanges := args.typeChanges.push (.clear (← convert.string v.unwrapValue)) }

/-- `--type-not` -/
def typeNot : Flag where
  isSwitch := false
  nameShort := some 'T'
  nameLong := "type-not"
  docVariable := some "TYPE"
  docCategory := .filter
  docShort := "Do not search files matching TYPE."
  update v args := do return { args with typeChanges := args.typeChanges.push (.negate (← convert.string v.unwrapValue)) }

/-- `--type-list` -/
def typeList : Flag where
  isSwitch := true
  nameLong := "type-list"
  docCategory := .otherBehaviors
  docShort := "Show all supported file types."
  update _ args := .ok { args with mode := args.mode.update .types }

/-- `--unrestricted` -/
def unrestricted : Flag where
  isSwitch := true
  nameShort := some 'u'
  nameLong := "unrestricted"
  docCategory := .filter
  docShort := "Reduce the level of \"smart\" filtering."
  update _ args :=
    do
    let args := { args with unrestricted := args.unrestricted + 1 }
    unless args.unrestricted ≤ 3 do throw "flag can only be repeated up to 3 times"
    if args.unrestricted == 1 then noIgnore.update (.switch true) args
    else if args.unrestricted == 2 then hidden.update (.switch true) args
    else binary.update (.switch true) args

/-- `--version` -/
def version : Flag where
  isSwitch := true
  nameShort := some 'V'
  nameLong := "version"
  docCategory := .otherBehaviors
  docShort := "Print leangrep's version."
  update _ args := .ok args -- -V and --version are special cases in the parser

/-- `--vimgrep` -/
def vimgrep : Flag where
  isSwitch := true
  nameLong := "vimgrep"
  docCategory := .output
  docShort := "Print results in a vim compatible format."
  update _ args := .ok { args with vimgrep := true }

/-- `--with-filename` -/
def withFilename : Flag where
  isSwitch := true
  nameShort := some 'H'
  nameLong := "with-filename"
  docCategory := .output
  docShort := "Print the file path with each matching line."
  update _ args := .ok { args with withFilename := some true }

/-- `--no-filename` -/
def withFilenameNo : Flag where
  isSwitch := true
  nameShort := some 'I'
  nameLong := "no-filename"
  docCategory := .output
  docShort := "Never print the path with each matching line."
  update _ args := .ok { args with withFilename := some false }

/-- `--word-regexp` -/
def wordRegexp : Flag where
  isSwitch := true
  nameShort := some 'w'
  nameLong := "word-regexp"
  docCategory := .search
  docShort := "Show matches surrounded by word boundaries."
  update _ args := .ok { args with boundary := some .word }

/-- `FLAGS`, in Rust's order: `-e` and `-f` first, then by struct name, deprecated last. -/
def FLAGS : Array Flag := #[
  regexp,
  file,
  afterContext,
  beforeContext,
  binary,
  blockBuffered,
  byteOffset,
  caseSensitive,
  color,
  colors,
  column,
  context,
  contextSeparator,
  count,
  countMatches,
  crlf,
  debug,
  dfaSizeLimit,
  encoding,
  engine,
  fieldContextSeparator,
  fieldMatchSeparator,
  files,
  filesWithMatches,
  filesWithoutMatch,
  fixedStrings,
  follow,
  generate,
  glob,
  globCaseInsensitive,
  heading,
  help,
  hidden,
  hostnameBin,
  hyperlinkFormat,
  iglob,
  ignoreCase,
  ignoreFile,
  ignoreFileCaseInsensitive,
  includeZero,
  invertMatch,
  json,
  lineBuffered,
  lineNumber,
  lineNumberNo,
  lineRegexp,
  maxColumns,
  maxColumnsPreview,
  maxCount,
  maxDepth,
  maxFilesize,
  mmap,
  multiline,
  multilineDotall,
  noConfig,
  noIgnore,
  noIgnoreDot,
  noIgnoreExclude,
  noIgnoreFiles,
  noIgnoreGlobal,
  noIgnoreMessages,
  noIgnoreParent,
  noIgnoreVcs,
  noMessages,
  noRequireGit,
  noUnicode,
  null,
  nullData,
  oneFileSystem,
  onlyMatching,
  pathSeparator,
  passthru,
  pcre2,
  pcre2Version,
  pre,
  preGlob,
  pretty,
  quiet,
  regexSizeLimit,
  replace,
  searchZip,
  smartCase,
  sort,
  sortr,
  stats,
  stopOnNonmatch,
  text,
  threads,
  trace,
  trim,
  type,
  typeNot,
  typeAdd,
  typeClear,
  typeList,
  unrestricted,
  version,
  vimgrep,
  withFilename,
  withFilenameNo,
  wordRegexp,
  autoHybridRegex,
  noPcre2Unicode,
  sortFiles
]

end Leangrep.Core.Flags.Defs
