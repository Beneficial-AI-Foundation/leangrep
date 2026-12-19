import CODE.Leangrep.Core.Flags.Parse
import CODE.Leangrep.Core.Main
import CODE.Leangrep.Os
import Tests.Harness

/-!
Suite `flags` (PLAN.md P9.2, P9.3): the `#[test]` functions of `ripgrep/crates/core/flags/defs.rs`
for the flags ported so far, with Rust's names, and the checks of its `mod tests` over
`FLAGS`. Not ported: `available_shorts` (it only prints). `test_regexp`'s invalid-UTF-8 block
is ported (P11.15a): an argument is an OS string, `Os.decode` of its bytes (A-18). `test_convert`
and `test_not_utf8` are not Rust's; they check `convert::str` and `convert::string` and each
flag that calls them.
-/
namespace Tests.Flags
open Leangrep Leangrep.Core.Flags

/-- `parse_low_raw(args).unwrap()`, then check one field. -/
def parsesTo [BEq α] [Repr α] (n : String) (args : List String) (field : LowArgs → α)
    (expected : α) : TestM Unit :=
  match parseLowRaw args with
  | .ok low => checkEq s!"{n} {args}" (field low) expected
  | .error e => fail s!"{n} {args}" s!"unexpected error: {e}"

def parseErr (n : String) (args : List String) : TestM Unit :=
  match parseLowRaw args with
  | .ok _ => fail s!"{n} {args}" "expected an error"
  | .error _ => pass

def test_case_sensitive : TestM Unit := do
  let n := "test_case_sensitive"
  parsesTo n [] (·.case) .sensitive
  parsesTo n ["--case-sensitive"] (·.case) .sensitive
  parsesTo n ["-s"] (·.case) .sensitive

def test_fixed_strings : TestM Unit := do
  let n := "test_fixed_strings"
  parsesTo n [] (·.fixedStrings) false
  parsesTo n ["--fixed-strings"] (·.fixedStrings) true
  parsesTo n ["-F"] (·.fixedStrings) true
  parsesTo n ["-F", "--no-fixed-strings"] (·.fixedStrings) false
  parsesTo n ["--no-fixed-strings", "-F"] (·.fixedStrings) true

def test_ignore_case : TestM Unit := do
  let n := "test_ignore_case"
  parsesTo n [] (·.case) .sensitive
  parsesTo n ["--ignore-case"] (·.case) .insensitive
  parsesTo n ["-i"] (·.case) .insensitive
  parsesTo n ["-i", "-s"] (·.case) .sensitive
  parsesTo n ["-s", "-i"] (·.case) .insensitive

def test_invert_match : TestM Unit := do
  let n := "test_invert_match"
  parsesTo n [] (·.invertMatch) false
  parsesTo n ["--invert-match"] (·.invertMatch) true
  parsesTo n ["-v"] (·.invertMatch) true
  parsesTo n ["-v", "--no-invert-match"] (·.invertMatch) false

def test_line_number : TestM Unit := do
  let n := "test_line_number"
  parsesTo n [] (·.lineNumber) none
  parsesTo n ["--line-number"] (·.lineNumber) (some true)
  parsesTo n ["-n"] (·.lineNumber) (some true)
  parsesTo n ["-n", "--no-line-number"] (·.lineNumber) (some false)

def test_no_line_number : TestM Unit := do
  let n := "test_no_line_number"
  parsesTo n [] (·.lineNumber) none
  parsesTo n ["--no-line-number"] (·.lineNumber) (some false)
  parsesTo n ["-N"] (·.lineNumber) (some false)
  parsesTo n ["-N", "--line-number"] (·.lineNumber) (some true)

def test_line_regexp : TestM Unit := do
  let n := "test_line_regexp"
  parsesTo n [] (·.boundary) none
  parsesTo n ["--line-regexp"] (·.boundary) (some .line)
  parsesTo n ["-x"] (·.boundary) (some .line)

def test_regexp : TestM Unit := do
  let n := "test_regexp"
  let pats := (·.patterns)
  parsesTo n [] pats #[]
  parsesTo n ["--regexp", "foo"] pats #[.regexp "foo"]
  parsesTo n ["--regexp=foo"] pats #[.regexp "foo"]
  parsesTo n ["-e", "foo"] pats #[.regexp "foo"]
  parsesTo n ["-efoo"] pats #[.regexp "foo"]
  parsesTo n ["--regexp", "-foo"] pats #[.regexp "-foo"]
  parsesTo n ["--regexp=-foo"] pats #[.regexp "-foo"]
  parsesTo n ["-e", "-foo"] pats #[.regexp "-foo"]
  parsesTo n ["-e-foo"] pats #[.regexp "-foo"]
  parsesTo n ["--regexp=foo", "--regexp", "bar"] pats #[.regexp "foo", .regexp "bar"]
  -- While we support invalid UTF-8 arguments in general, patterns must be valid UTF-8.
  parseErr n ["-e", Os.decode (ByteArray.mk #[0x41, 0xFF, 0x5A])]
  -- Combining -e/--regexp and -f/--file.
  parsesTo n ["-efoo", "-fbar"] pats #[.regexp "foo", .file "bar"]
  parsesTo n ["-efoo", "-fbar", "-equux"] pats #[.regexp "foo", .file "bar", .regexp "quux"]

def test_smart_case : TestM Unit := do
  let n := "test_smart_case"
  parsesTo n [] (·.case) .sensitive
  parsesTo n ["--smart-case"] (·.case) .smart
  parsesTo n ["-S"] (·.case) .smart
  parsesTo n ["-S", "-s"] (·.case) .sensitive
  parsesTo n ["-S", "-i"] (·.case) .insensitive
  parsesTo n ["-s", "-S"] (·.case) .smart
  parsesTo n ["-i", "-S"] (·.case) .smart

def test_word_regexp : TestM Unit := do
  let n := "test_word_regexp"
  parsesTo n [] (·.boundary) none
  parsesTo n ["--word-regexp"] (·.boundary) (some .word)
  parsesTo n ["-w"] (·.boundary) (some .word)
  parsesTo n ["-x", "-w"] (·.boundary) (some .word)
  parsesTo n ["-w", "-x"] (·.boundary) (some .line)

/-! P9.3: the `defs.rs` tests of the remaining core flags. -/

def usizeMax : Nat := 2 ^ 64 - 1

/-- The shared shape of `test_after_context`, `test_before_context` and `test_context`. -/
def contextCases (n long : String) (short : Char) (set : ContextMode → Nat → ContextMode) :
    TestM Unit := do
  let mkctx := set default
  let ctx := (·.context)
  let s := s!"-{short}"
  parsesTo n [] ctx default
  parsesTo n [s!"--{long}", "5"] ctx (mkctx 5)
  parsesTo n [s!"--{long}=5"] ctx (mkctx 5)
  parsesTo n [s, "5"] ctx (mkctx 5)
  parsesTo n [s!"{s}5"] ctx (mkctx 5)
  parsesTo n [s!"{s}5", s!"{s}10"] ctx (mkctx 10)
  parsesTo n [s!"{s}5", s!"{s}0"] ctx (mkctx 0)
  parsesTo n [s!"{s}5", "--passthru"] ctx .passthru
  parsesTo n ["--passthru", s!"{s}5"] ctx (mkctx 5)
  parsesTo n [s!"--{long}", toString usizeMax] ctx (mkctx usizeMax)
  parseErr n [s!"--{long}", toString (usizeMax + 1)]

def test_after_context : TestM Unit :=
  contextCases "test_after_context" "after-context" 'A' ContextMode.setAfter

def test_before_context : TestM Unit :=
  contextCases "test_before_context" "before-context" 'B' ContextMode.setBefore

def test_binary : TestM Unit := do
  let n := "test_binary"
  let b := (·.binary)
  parsesTo n [] b .auto
  parsesTo n ["--binary"] b .searchAndSuppress
  parsesTo n ["--binary", "--no-binary"] b .auto
  parsesTo n ["--no-binary", "--binary"] b .searchAndSuppress
  parsesTo n ["--binary", "-a"] b .asText
  parsesTo n ["-a", "--binary"] b .searchAndSuppress
  parsesTo n ["-a", "--no-binary"] b .auto

def test_byte_offset : TestM Unit := do
  let n := "test_byte_offset"
  parsesTo n [] (·.byteOffset) false
  parsesTo n ["--byte-offset"] (·.byteOffset) true
  parsesTo n ["-b"] (·.byteOffset) true
  parsesTo n ["--byte-offset", "--no-byte-offset"] (·.byteOffset) false
  parsesTo n ["--no-byte-offset", "-b"] (·.byteOffset) true

def test_color : TestM Unit := do
  let n := "test_color"
  parsesTo n [] (·.color) .auto
  parsesTo n ["--color", "never"] (·.color) .never
  parsesTo n ["--color", "auto"] (·.color) .auto
  parsesTo n ["--color", "always"] (·.color) .always
  parsesTo n ["--color", "ansi"] (·.color) .ansi
  parsesTo n ["--color=never"] (·.color) .never
  parsesTo n ["--color", "always", "--color", "never"] (·.color) .never
  parsesTo n ["--color", "never", "--color", "always"] (·.color) .always
  parseErr n ["--color", "foofoo"]
  parseErr n ["--color", "Always"]

def test_colors : TestM Unit := do
  let n := "test_colors"
  -- `"...".parse().unwrap()` of each. A string that did not parse would be left out here,
  -- and would be an "unexpected error" of `parsesTo`.
  let specs (ss : List String) : Array Leangrep.Printer.UserColorSpec :=
    (ss.filterMap fun s => (Leangrep.Printer.UserColorSpec.fromStr s).toOption).toArray
  parsesTo n [] (·.colors) #[]
  parsesTo n ["--colors", "match:fg:magenta"] (·.colors) (specs ["match:fg:magenta"])
  parsesTo n ["--colors", "match:fg:magenta", "--colors", "line:bg:yellow"] (·.colors)
    (specs ["match:fg:magenta", "line:bg:yellow"])
  parsesTo n ["--colors", "highlight:bg:240"] (·.colors) (specs ["highlight:bg:240"])
  parsesTo n ["--colors", "match:fg:magenta", "--colors", "highlight:bg:blue"] (·.colors)
    (specs ["match:fg:magenta", "highlight:bg:blue"])

def test_column : TestM Unit := do
  let n := "test_column"
  parsesTo n [] (·.column) none
  parsesTo n ["--column"] (·.column) (some true)
  parsesTo n ["--column", "--no-column"] (·.column) (some false)
  parsesTo n ["--no-column", "--column"] (·.column) (some true)

def test_context : TestM Unit := do
  let n := "test_context"
  contextCases n "context" 'C' ContextMode.setBoth
  -- -A/-B always partially override -C, wherever they appear.
  let ctx := (·.context)
  let lim := fun (a : LowArgs) => a.context.getLimited?
  let d : ContextMode := default
  parsesTo n ["-A1", "-C5"] ctx ((d.setAfter 1).setBoth 5)
  parsesTo n ["-A1", "-C5"] lim (some (5, 1))
  parsesTo n ["-B1", "-C5"] ctx ((d.setBefore 1).setBoth 5)
  parsesTo n ["-B1", "-C5"] lim (some (1, 5))
  parsesTo n ["-A1", "-B2", "-C5"] ctx (((d.setBefore 2).setAfter 1).setBoth 5)
  parsesTo n ["-A1", "-B2", "-C5"] lim (some (2, 1))
  parsesTo n ["-C5", "-A1"] ctx ((d.setAfter 1).setBoth 5)
  parsesTo n ["-C5", "-A1"] lim (some (5, 1))
  parsesTo n ["-C5", "-B1"] ctx ((d.setBefore 1).setBoth 5)
  parsesTo n ["-C5", "-B1"] lim (some (1, 5))
  parsesTo n ["-C5", "-A1", "-B2"] ctx (((d.setBefore 2).setAfter 1).setBoth 5)
  parsesTo n ["-C5", "-A1", "-B2"] lim (some (2, 1))

/-- Rust's last check of the three separator tests passes a value that is not valid UTF-8 and
expects an error. Arguments are `String` here (D-008), so that value cannot be written. -/
def test_context_separator : TestM Unit := do
  let n := "test_context_separator"
  let get (l : LowArgs) := l.contextSeparator.intoBytes.map (·.toList)
  parsesTo n [] get (some "--".toUTF8.toList)
  parsesTo n ["--context-separator", "XYZ"] get (some "XYZ".toUTF8.toList)
  parsesTo n ["--no-context-separator"] get none
  parsesTo n ["--context-separator", "XYZ", "--no-context-separator"] get none
  parsesTo n ["--no-context-separator", "--context-separator", "XYZ"] get
    (some "XYZ".toUTF8.toList)
  parsesTo n ["--context-separator", r"\xFF"] get (some [0xFF])

def test_count : TestM Unit := do
  let n := "test_count"
  parsesTo n [] (·.mode) (.search .standard)
  parsesTo n ["--count"] (·.mode) (.search .count)
  parsesTo n ["-c"] (·.mode) (.search .count)
  parsesTo n ["--count-matches", "--count"] (·.mode) (.search .count)
  parsesTo n ["--count-matches", "-c"] (·.mode) (.search .count)

def test_count_matches : TestM Unit := do
  let n := "test_count_matches"
  parsesTo n [] (·.mode) (.search .standard)
  parsesTo n ["--count-matches"] (·.mode) (.search .countMatches)
  parsesTo n ["--count", "--count-matches"] (·.mode) (.search .countMatches)
  parsesTo n ["-c", "--count-matches"] (·.mode) (.search .countMatches)

def test_crlf : TestM Unit := do
  let n := "test_crlf"
  let both (l : LowArgs) := (l.crlf, l.nullData)
  parsesTo n [] (·.crlf) false
  parsesTo n ["--crlf"] both (true, false)
  parsesTo n ["--crlf", "--null-data"] both (false, true)
  parsesTo n ["--null-data", "--crlf"] both (true, false)
  parsesTo n ["--null-data", "--no-crlf"] both (false, true)
  parsesTo n ["--null-data", "--crlf", "--no-crlf"] both (false, false)

/-- The shared shape of `test_dfa_size_limit` and `test_regex_size_limit`. -/
def sizeLimitCases (n long : String) (get : LowArgs → Option Nat) : TestM Unit := do
  parsesTo n [] get none
  parsesTo n [s!"--{long}", "9G"] get (some (9 * 2 ^ 30))
  parsesTo n [s!"--{long}=9G"] get (some (9 * 2 ^ 30))
  parsesTo n [s!"--{long}=9G", s!"--{long}=0"] get (some 0)
  parsesTo n [s!"--{long}=0K"] get (some 0)
  parsesTo n [s!"--{long}=0M"] get (some 0)
  parsesTo n [s!"--{long}=0G"] get (some 0)
  parseErr n [s!"--{long}", "9999999999999999999999"]
  parseErr n [s!"--{long}", "9999999999999999G"]

def test_dfa_size_limit : TestM Unit :=
  sizeLimitCases "test_dfa_size_limit" "dfa-size-limit" (·.dfaSizeLimit)

def test_field_context_separator : TestM Unit := do
  let n := "test_field_context_separator"
  let get (l : LowArgs) := l.fieldContextSeparator.sep.toList
  parsesTo n [] get "-".toUTF8.toList
  parsesTo n ["--field-context-separator", "XYZ"] get "XYZ".toUTF8.toList
  parsesTo n ["--field-context-separator=XYZ"] get "XYZ".toUTF8.toList
  parsesTo n ["--field-context-separator", "XYZ", "--field-context-separator", "ABC"] get
    "ABC".toUTF8.toList
  parsesTo n ["--field-context-separator", r"\t"] get "\t".toUTF8.toList
  parsesTo n ["--field-context-separator", r"\x00"] get [0]
  parsesTo n ["--field-context-separator", r"\xFF"] get [0xFF]

def test_field_match_separator : TestM Unit := do
  let n := "test_field_match_separator"
  let get (l : LowArgs) := l.fieldMatchSeparator.sep.toList
  parsesTo n [] get ":".toUTF8.toList
  parsesTo n ["--field-match-separator", "XYZ"] get "XYZ".toUTF8.toList
  parsesTo n ["--field-match-separator=XYZ"] get "XYZ".toUTF8.toList
  parsesTo n ["--field-match-separator", "XYZ", "--field-match-separator", "ABC"] get
    "ABC".toUTF8.toList
  parsesTo n ["--field-match-separator", r"\t"] get "\t".toUTF8.toList
  parsesTo n ["--field-match-separator", r"\x00"] get [0]
  parsesTo n ["--field-match-separator", r"\xFF"] get [0xFF]

def test_files : TestM Unit := do
  let n := "test_files"
  parsesTo n [] (·.mode) (.search .standard)
  parsesTo n ["--files"] (·.mode) .files

def test_files_with_matches : TestM Unit := do
  let n := "test_files_with_matches"
  parsesTo n [] (·.mode) (.search .standard)
  parsesTo n ["--files-with-matches"] (·.mode) (.search .filesWithMatches)
  parsesTo n ["-l"] (·.mode) (.search .filesWithMatches)

def test_files_without_match : TestM Unit := do
  let n := "test_files_without_match"
  parsesTo n [] (·.mode) (.search .standard)
  parsesTo n ["--files-without-match"] (·.mode) (.search .filesWithoutMatch)
  parsesTo n ["--files-with-matches", "--files-without-match"] (·.mode)
    (.search .filesWithoutMatch)
  parsesTo n ["--files-without-match", "--files-with-matches"] (·.mode)
    (.search .filesWithMatches)

def test_glob : TestM Unit := do
  let n := "test_glob"
  let g := (·.globs)
  parsesTo n [] g #[]
  parsesTo n ["--glob", "foo"] g #["foo"]
  parsesTo n ["--glob=foo"] g #["foo"]
  parsesTo n ["-g", "foo"] g #["foo"]
  parsesTo n ["-gfoo"] g #["foo"]
  parsesTo n ["--glob", "-foo"] g #["-foo"]
  parsesTo n ["--glob=-foo"] g #["-foo"]
  parsesTo n ["-g", "-foo"] g #["-foo"]
  parsesTo n ["-g-foo"] g #["-foo"]

def test_heading : TestM Unit := do
  let n := "test_heading"
  parsesTo n [] (·.heading) none
  parsesTo n ["--heading"] (·.heading) (some true)
  parsesTo n ["--no-heading"] (·.heading) (some false)
  parsesTo n ["--heading", "--no-heading"] (·.heading) (some false)
  parsesTo n ["--no-heading", "--heading"] (·.heading) (some true)

def test_help : TestM Unit := do
  let n := "test_help"
  parsesTo n [] (·.special) none
  parsesTo n ["-h"] (·.special) (some .helpShort)
  parsesTo n ["--help"] (·.special) (some .helpLong)
  parsesTo n ["-h", "--help"] (·.special) (some .helpLong)
  parsesTo n ["--help", "-h"] (·.special) (some .helpShort)

def test_hidden : TestM Unit := do
  let n := "test_hidden"
  parsesTo n [] (·.hidden) false
  parsesTo n ["--hidden"] (·.hidden) true
  parsesTo n ["-."] (·.hidden) true
  parsesTo n ["-.", "--no-hidden"] (·.hidden) false
  parsesTo n ["--no-hidden", "-."] (·.hidden) true

def test_include_zero : TestM Unit := do
  let n := "test_include_zero"
  parsesTo n [] (·.includeZero) false
  parsesTo n ["--include-zero"] (·.includeZero) true
  parsesTo n ["--include-zero", "--no-include-zero"] (·.includeZero) false

def test_max_columns : TestM Unit := do
  let n := "test_max_columns"
  parsesTo n [] (·.maxColumns) none
  parsesTo n ["--max-columns", "5"] (·.maxColumns) (some 5)
  parsesTo n ["-M", "5"] (·.maxColumns) (some 5)
  parsesTo n ["-M5"] (·.maxColumns) (some 5)
  parsesTo n ["--max-columns", "5", "-M0"] (·.maxColumns) none

def test_max_columns_preview : TestM Unit := do
  let n := "test_max_columns_preview"
  parsesTo n [] (·.maxColumnsPreview) false
  parsesTo n ["--max-columns-preview"] (·.maxColumnsPreview) true
  parsesTo n ["--max-columns-preview", "--no-max-columns-preview"] (·.maxColumnsPreview) false

def test_max_count : TestM Unit := do
  let n := "test_max_count"
  parsesTo n [] (·.maxCount) none
  parsesTo n ["--max-count", "5"] (·.maxCount) (some 5)
  parsesTo n ["-m", "5"] (·.maxCount) (some 5)
  parsesTo n ["-m", "5", "--max-count=10"] (·.maxCount) (some 10)
  parsesTo n ["-m0"] (·.maxCount) (some 0)

def test_max_depth : TestM Unit := do
  let n := "test_max_depth"
  parsesTo n [] (·.maxDepth) none
  parsesTo n ["--max-depth", "5"] (·.maxDepth) (some 5)
  parsesTo n ["-d", "5"] (·.maxDepth) (some 5)
  parsesTo n ["--max-depth", "5", "--max-depth=10"] (·.maxDepth) (some 10)
  parsesTo n ["--max-depth", "0"] (·.maxDepth) (some 0)
  parsesTo n ["--maxdepth", "5"] (·.maxDepth) (some 5)

def test_mmap : TestM Unit := do
  let n := "test_mmap"
  parsesTo n [] (·.mmap) .auto
  parsesTo n ["--mmap"] (·.mmap) .alwaysTryMmap
  parsesTo n ["--no-mmap"] (·.mmap) .never
  parsesTo n ["--mmap", "--no-mmap"] (·.mmap) .never
  parsesTo n ["--no-mmap", "--mmap"] (·.mmap) .alwaysTryMmap

def ignores (a : LowArgs) : List Bool :=
  [a.noIgnoreDot, a.noIgnoreExclude, a.noIgnoreGlobal, a.noIgnoreParent, a.noIgnoreVcs]

def test_no_ignore : TestM Unit := do
  let n := "test_no_ignore"
  parsesTo n [] ignores [false, false, false, false, false]
  parsesTo n ["--no-ignore"] ignores [true, true, true, true, true]
  parsesTo n ["--no-ignore", "--ignore"] ignores [false, false, false, false, false]

def test_no_ignore_dot : TestM Unit := do
  let n := "test_no_ignore_dot"
  parsesTo n [] (·.noIgnoreDot) false
  parsesTo n ["--no-ignore-dot"] (·.noIgnoreDot) true
  parsesTo n ["--no-ignore-dot", "--ignore-dot"] (·.noIgnoreDot) false

def test_no_ignore_parent : TestM Unit := do
  let n := "test_no_ignore_parent"
  parsesTo n [] (·.noIgnoreParent) false
  parsesTo n ["--no-ignore-parent"] (·.noIgnoreParent) true
  parsesTo n ["--no-ignore-parent", "--ignore-parent"] (·.noIgnoreParent) false

def test_no_ignore_vcs : TestM Unit := do
  let n := "test_no_ignore_vcs"
  parsesTo n [] (·.noIgnoreVcs) false
  parsesTo n ["--no-ignore-vcs"] (·.noIgnoreVcs) true
  parsesTo n ["--no-ignore-vcs", "--ignore-vcs"] (·.noIgnoreVcs) false

def test_no_unicode : TestM Unit := do
  let n := "test_no_unicode"
  parsesTo n [] (·.noUnicode) false
  parsesTo n ["--no-unicode"] (·.noUnicode) true
  parsesTo n ["--no-unicode", "--unicode"] (·.noUnicode) false
  parsesTo n ["--no-unicode", "--pcre2-unicode"] (·.noUnicode) false
  parsesTo n ["--no-pcre2-unicode", "--unicode"] (·.noUnicode) false

def test_null : TestM Unit := do
  let n := "test_null"
  parsesTo n [] (·.null) false
  parsesTo n ["--null"] (·.null) true
  parsesTo n ["-0"] (·.null) true

def test_null_data : TestM Unit := do
  let n := "test_null_data"
  let both (l : LowArgs) := (l.crlf, l.nullData)
  parsesTo n [] (·.nullData) false
  parsesTo n ["--null-data"] (·.nullData) true
  parsesTo n ["--null-data", "--crlf"] both (true, false)
  parsesTo n ["--crlf", "--null-data"] both (false, true)
  parsesTo n ["--null-data", "--no-crlf"] both (false, true)

def test_only_matching : TestM Unit := do
  let n := "test_only_matching"
  parsesTo n [] (·.onlyMatching) false
  parsesTo n ["--only-matching"] (·.onlyMatching) true
  parsesTo n ["-o"] (·.onlyMatching) true

def test_passthru : TestM Unit := do
  let n := "test_passthru"
  parsesTo n [] (·.context) default
  parsesTo n ["--passthru"] (·.context) .passthru
  parsesTo n ["--passthrough"] (·.context) .passthru

def test_path_separator : TestM Unit := do
  let n := "test_path_separator"
  parsesTo n [] (·.pathSeparator) none
  parsesTo n ["--path-separator", "/"] (·.pathSeparator) (some '/'.toUInt8)
  parsesTo n ["--path-separator", r"\"] (·.pathSeparator) (some '\\'.toUInt8)
  parsesTo n ["--path-separator", r"\x00"] (·.pathSeparator) (some 0)
  parsesTo n ["--path-separator", r"\0"] (·.pathSeparator) (some 0)
  parsesTo n ["--path-separator", "\x00"] (·.pathSeparator) (some 0)
  parsesTo n ["--path-separator", "\u0000"] (·.pathSeparator) (some 0)
  parsesTo n ["--path-separator", r"\x00", "--path-separator=/"] (·.pathSeparator)
    (some '/'.toUInt8)
  parseErr n ["--path-separator", "foo"]
  parseErr n ["--path-separator", r"\\x00"]

def test_pretty : TestM Unit := do
  let n := "test_pretty"
  let fields (l : LowArgs) := (l.color, l.heading, l.lineNumber)
  parsesTo n [] fields (.auto, none, none)
  parsesTo n ["--pretty"] fields (.always, some true, some true)
  parsesTo n ["-p"] fields (.always, some true, some true)

def test_quiet : TestM Unit := do
  let n := "test_quiet"
  parsesTo n [] (·.quiet) false
  parsesTo n ["--quiet"] (·.quiet) true
  parsesTo n ["-q"] (·.quiet) true
  -- Flags like -l and --json cannot override -q, regardless of order.
  parsesTo n ["-q", "--json"] (·.quiet) true
  parsesTo n ["-q", "--files-with-matches"] (·.quiet) true
  parsesTo n ["-q", "--files-without-match"] (·.quiet) true
  parsesTo n ["-q", "--count"] (·.quiet) true
  parsesTo n ["-q", "--count-matches"] (·.quiet) true

def test_regex_size_limit : TestM Unit :=
  sizeLimitCases "test_regex_size_limit" "regex-size-limit" (·.regexSizeLimit)

def test_replace : TestM Unit := do
  let n := "test_replace"
  let r (l : LowArgs) := l.replace.map (String.fromUTF8! ·)
  parsesTo n [] r none
  parsesTo n ["--replace", "foo"] r (some "foo")
  parsesTo n ["--replace", "-foo"] r (some "-foo")
  parsesTo n ["-r", "foo"] r (some "foo")
  parsesTo n ["-r", "foo", "-rbar"] r (some "bar")
  parsesTo n ["-r", "foo", "-r", ""] r (some "")

def test_json : TestM Unit := do
  let n := "test_json"
  parsesTo n [] (·.mode) (.search .standard)
  parsesTo n ["--json"] (·.mode) (.search .json)
  parsesTo n ["--json", "--no-json"] (·.mode) (.search .standard)
  parsesTo n ["--json", "--files", "--no-json"] (·.mode) .files
  parsesTo n ["--json", "-l", "--no-json"] (·.mode) (.search .filesWithMatches)

def test_multiline : TestM Unit := do
  let n := "test_multiline"
  parsesTo n [] (·.multiline) false
  parsesTo n ["--multiline"] (·.multiline) true
  parsesTo n ["-U"] (·.multiline) true
  parsesTo n ["-U", "--no-multiline"] (·.multiline) false

def test_multiline_dotall : TestM Unit := do
  let n := "test_multiline_dotall"
  parsesTo n [] (·.multilineDotall) false
  parsesTo n ["--multiline-dotall"] (·.multilineDotall) true
  parsesTo n ["--multiline-dotall", "--no-multiline-dotall"] (·.multilineDotall) false

def test_stats : TestM Unit := do
  let n := "test_stats"
  parsesTo n [] (·.stats) false
  parsesTo n ["--stats"] (·.stats) true
  parsesTo n ["--stats", "--no-stats"] (·.stats) false

def test_stop_on_nonmatch : TestM Unit := do
  let n := "test_stop_on_nonmatch"
  let both (l : LowArgs) := (l.multiline, l.stopOnNonmatch)
  parsesTo n [] (·.stopOnNonmatch) false
  parsesTo n ["--stop-on-nonmatch"] (·.stopOnNonmatch) true
  parsesTo n ["--stop-on-nonmatch", "-U"] both (true, false)
  parsesTo n ["-U", "--stop-on-nonmatch"] both (false, true)
  parsesTo n ["--stop-on-nonmatch", "--no-multiline"] both (false, true)

def test_text : TestM Unit := do
  let n := "test_text"
  let b := (·.binary)
  parsesTo n [] b .auto
  parsesTo n ["--text"] b .asText
  parsesTo n ["-a"] b .asText
  parsesTo n ["-a", "--no-text"] b .auto
  parsesTo n ["-a", "--binary"] b .searchAndSuppress
  parsesTo n ["--binary", "-a"] b .asText
  parsesTo n ["-a", "--no-binary"] b .auto
  parsesTo n ["--binary", "--no-text"] b .auto

def test_threads : TestM Unit := do
  let n := "test_threads"
  parsesTo n [] (·.threads) none
  parsesTo n ["--threads", "5"] (·.threads) (some 5)
  parsesTo n ["-j", "5"] (·.threads) (some 5)
  parsesTo n ["-j5"] (·.threads) (some 5)
  parsesTo n ["-j5", "-j10"] (·.threads) (some 10)
  parsesTo n ["-j5", "-j0"] (·.threads) none

def test_trim : TestM Unit := do
  let n := "test_trim"
  parsesTo n [] (·.trim) false
  parsesTo n ["--trim"] (·.trim) true
  parsesTo n ["--trim", "--no-trim"] (·.trim) false

def test_type : TestM Unit := do
  let n := "test_type"
  let t := (·.typeChanges)
  parsesTo n [] t #[]
  parsesTo n ["--type", "rust"] t #[.select "rust"]
  parsesTo n ["-t", "rust"] t #[.select "rust"]
  parsesTo n ["-trust"] t #[.select "rust"]
  parsesTo n ["-trust", "-tpython"] t #[.select "rust", .select "python"]
  parsesTo n ["-tabcdefxyz"] t #[.select "abcdefxyz"]

def test_type_not : TestM Unit := do
  let n := "test_type_not"
  let t := (·.typeChanges)
  parsesTo n [] t #[]
  parsesTo n ["--type-not", "rust"] t #[.negate "rust"]
  parsesTo n ["-T", "rust"] t #[.negate "rust"]
  parsesTo n ["-Trust"] t #[.negate "rust"]
  parsesTo n ["-Trust", "-Tpython"] t #[.negate "rust", .negate "python"]
  parsesTo n ["-Tabcdefxyz"] t #[.negate "abcdefxyz"]
  parsesTo n ["-Trust", "-ttoml", "-Tjson"] t #[.negate "rust", .select "toml", .negate "json"]

def test_unrestricted : TestM Unit := do
  let n := "test_unrestricted"
  let u := fun (a : LowArgs) => (a.noIgnoreVcs, a.hidden, a.binary)
  parsesTo n [] u (false, false, .auto)
  parsesTo n ["--unrestricted"] u (true, false, .auto)
  parsesTo n ["--unrestricted", "-u"] u (true, true, .auto)
  parsesTo n ["-uuu"] u (true, true, .searchAndSuppress)
  parseErr n ["-uuuu"]

def test_version : TestM Unit := do
  let n := "test_version"
  parsesTo n [] (·.special) none
  parsesTo n ["-V"] (·.special) (some .versionShort)
  parsesTo n ["--version"] (·.special) (some .versionLong)
  parsesTo n ["-V", "--version"] (·.special) (some .versionLong)
  parsesTo n ["--version", "-V"] (·.special) (some .versionShort)

def test_vimgrep : TestM Unit := do
  let n := "test_vimgrep"
  parsesTo n [] (·.vimgrep) false
  parsesTo n ["--vimgrep"] (·.vimgrep) true

def test_with_filename : TestM Unit := do
  let n := "test_with_filename"
  parsesTo n [] (·.withFilename) none
  parsesTo n ["--with-filename"] (·.withFilename) (some true)
  parsesTo n ["-H"] (·.withFilename) (some true)

def test_with_filename_no : TestM Unit := do
  let n := "test_with_filename_no"
  parsesTo n [] (·.withFilename) none
  parsesTo n ["--no-filename"] (·.withFilename) (some false)
  parsesTo n ["-I"] (·.withFilename) (some false)
  parsesTo n ["-I", "-H"] (·.withFilename) (some true)
  parsesTo n ["-H", "-I"] (·.withFilename) (some false)

-- P11.11b: configuration file, messages and buffering.

def test_block_buffered : TestM Unit := do
  let n := "test_block_buffered"
  parsesTo n [] (·.buffer) .auto
  parsesTo n ["--block-buffered"] (·.buffer) .block
  parsesTo n ["--block-buffered", "--no-block-buffered"] (·.buffer) .auto
  parsesTo n ["--block-buffered", "--line-buffered"] (·.buffer) .line

def test_line_buffered : TestM Unit := do
  let n := "test_line_buffered"
  parsesTo n [] (·.buffer) .auto
  parsesTo n ["--line-buffered"] (·.buffer) .line
  parsesTo n ["--line-buffered", "--no-line-buffered"] (·.buffer) .auto
  parsesTo n ["--line-buffered", "--block-buffered"] (·.buffer) .block

def test_no_config : TestM Unit := do
  let n := "test_no_config"
  parsesTo n [] (·.noConfig) false
  parsesTo n ["--no-config"] (·.noConfig) true

def test_no_ignore_messages : TestM Unit := do
  let n := "test_no_ignore_messages"
  parsesTo n [] (·.noIgnoreMessages) false
  parsesTo n ["--no-ignore-messages"] (·.noIgnoreMessages) true
  parsesTo n ["--no-ignore-messages", "--ignore-messages"] (·.noIgnoreMessages) false

def test_no_messages : TestM Unit := do
  let n := "test_no_messages"
  parsesTo n [] (·.noMessages) false
  parsesTo n ["--no-messages"] (·.noMessages) true
  parsesTo n ["--no-messages", "--messages"] (·.noMessages) false

-- P11.12: diagnostics.

def test_debug : TestM Unit := do
  let n := "test_debug"
  parsesTo n [] (·.logging) none
  parsesTo n ["--debug"] (·.logging) (some .debug)
  parsesTo n ["--trace", "--debug"] (·.logging) (some .debug)

def test_trace : TestM Unit := do
  let n := "test_trace"
  parsesTo n [] (·.logging) none
  parsesTo n ["--trace"] (·.logging) (some .trace)
  parsesTo n ["--debug", "--trace"] (·.logging) (some .trace)

-- P11.9a: `-L`, `--max-filesize`, `--sort-files`, `--sort`, `--sortr`, with Rust's tests.

def test_follow : TestM Unit := do
  let n := "test_follow"
  parsesTo n [] (·.follow) false
  parsesTo n ["--follow"] (·.follow) true
  parsesTo n ["-L"] (·.follow) true
  parsesTo n ["-L", "--no-follow"] (·.follow) false
  parsesTo n ["--no-follow", "-L"] (·.follow) true

def test_max_filesize : TestM Unit := do
  let n := "test_max_filesize"
  parsesTo n [] (·.maxFilesize) none
  parsesTo n ["--max-filesize", "1024"] (·.maxFilesize) (some 1024)
  parsesTo n ["--max-filesize", "1K"] (·.maxFilesize) (some 1024)
  parsesTo n ["--max-filesize", "1K", "--max-filesize=1M"] (·.maxFilesize) (some (1024 * 1024))
  -- Ours: the sizes rg 15.2.0 accepts and rejects (PLAN.md P11.9a).
  parsesTo n ["--max-filesize", "0"] (·.maxFilesize) (some 0)
  parsesTo n ["--max-filesize", "2G"] (·.maxFilesize) (some (2 * 1024 ^ 3))
  parsesTo n ["--max-filesize", "18446744073709551615"] (·.maxFilesize) (some (2 ^ 64 - 1))
  for bad in ["45k", "", "1T", "K", "-1", "44444444444444444444", "34359738368G", "1 K"] do
    parseErr n ["--max-filesize", bad]

def test_sort_files : TestM Unit := do
  let n := "test_sort_files"
  let sort (reverse : Bool) (kind : SortModeKind) : Option SortMode := some { reverse, kind }
  parsesTo n [] (·.sort) none
  parsesTo n ["--sort-files"] (·.sort) (sort false .path)
  parsesTo n ["--sort-files", "--no-sort-files"] (·.sort) none
  parsesTo n ["--sort", "created", "--sort-files"] (·.sort) (sort false .path)
  parsesTo n ["--sort-files", "--sort", "created"] (·.sort) (sort false .created)
  parsesTo n ["--sortr", "created", "--sort-files"] (·.sort) (sort false .path)
  parsesTo n ["--sort-files", "--sortr", "created"] (·.sort) (sort true .created)
  parsesTo n ["--sort=path", "--no-sort-files"] (·.sort) none
  parsesTo n ["--sortr=path", "--no-sort-files"] (·.sort) none

def test_sort : TestM Unit := do
  let n := "test_sort"
  let sort (kind : SortModeKind) : Option SortMode := some { reverse := false, kind }
  parsesTo n [] (·.sort) none
  parsesTo n ["--sort", "path"] (·.sort) (sort .path)
  parsesTo n ["--sort", "path", "--sort=created"] (·.sort) (sort .created)
  parsesTo n ["--sort=none"] (·.sort) none
  parsesTo n ["--sort", "path", "--sort=none"] (·.sort) none
  -- Ours: every choice, and the ones that are not.
  parsesTo n ["--sort", "modified"] (·.sort) (sort .lastModified)
  parsesTo n ["--sort", "accessed"] (·.sort) (sort .lastAccessed)
  for bad in ["bogus", "Path", "", "path ", "none,path"] do
    parseErr n ["--sort", bad]

def test_sortr : TestM Unit := do
  let n := "test_sortr"
  let sort (reverse : Bool) (kind : SortModeKind) : Option SortMode := some { reverse, kind }
  parsesTo n [] (·.sort) none
  parsesTo n ["--sortr", "path"] (·.sort) (sort true .path)
  parsesTo n ["--sortr", "path", "--sortr=created"] (·.sort) (sort true .created)
  parsesTo n ["--sortr=none"] (·.sort) none
  parsesTo n ["--sortr", "path", "--sortr=none"] (·.sort) none
  parsesTo n ["--sort=path", "--sortr=path"] (·.sort) (sort true .path)
  parsesTo n ["--sortr=path", "--sort=path"] (·.sort) (sort false .path)
  -- Ours: every choice, and the ones that are not.
  parsesTo n ["--sortr", "modified"] (·.sort) (sort true .lastModified)
  parsesTo n ["--sortr", "accessed"] (·.sort) (sort true .lastAccessed)
  for bad in ["bogus", "Path", "", "path ", "none,path"] do
    parseErr n ["--sortr", bad]

-- P11.10: the filter flags (`--iglob`, the ignore switches, `--type-add`, `--type-clear`,
-- `--type-list`).

def test_glob_case_insensitive : TestM Unit := do
  let n := "test_glob_case_insensitive"
  let g := (·.globCaseInsensitive)
  parsesTo n [] g false
  parsesTo n ["--glob-case-insensitive"] g true
  parsesTo n ["--glob-case-insensitive", "--no-glob-case-insensitive"] g false
  parsesTo n ["--no-glob-case-insensitive", "--glob-case-insensitive"] g true

def test_iglob : TestM Unit := do
  let n := "test_iglob"
  let g := (·.iglobs)
  parsesTo n [] g #[]
  parsesTo n ["--iglob", "foo"] g #["foo"]
  parsesTo n ["--iglob=foo"] g #["foo"]
  parsesTo n ["--iglob", "-foo"] g #["-foo"]
  parsesTo n ["--iglob=-foo"] g #["-foo"]

def test_ignore_file : TestM Unit := do
  let n := "test_ignore_file"
  let f := (·.ignoreFile)
  parsesTo n [] f #[]
  parsesTo n ["--ignore-file", "foo"] f #["foo"]
  parsesTo n ["--ignore-file", "foo", "--ignore-file", "bar"] f #["foo", "bar"]

def test_ignore_file_case_insensitive : TestM Unit := do
  let n := "test_ignore_file_case_insensitive"
  let g := (·.ignoreFileCaseInsensitive)
  parsesTo n [] g false
  parsesTo n ["--ignore-file-case-insensitive"] g true
  parsesTo n ["--ignore-file-case-insensitive", "--no-ignore-file-case-insensitive"] g false
  parsesTo n ["--no-ignore-file-case-insensitive", "--ignore-file-case-insensitive"] g true

def test_no_ignore_exclude : TestM Unit := do
  let n := "test_no_ignore_exclude"
  parsesTo n [] (·.noIgnoreExclude) false
  parsesTo n ["--no-ignore-exclude"] (·.noIgnoreExclude) true
  parsesTo n ["--no-ignore-exclude", "--ignore-exclude"] (·.noIgnoreExclude) false

def test_no_ignore_files : TestM Unit := do
  let n := "test_no_ignore_files"
  parsesTo n [] (·.noIgnoreFiles) false
  parsesTo n ["--no-ignore-files"] (·.noIgnoreFiles) true
  parsesTo n ["--no-ignore-files", "--ignore-files"] (·.noIgnoreFiles) false

def test_no_ignore_global : TestM Unit := do
  let n := "test_no_ignore_global"
  parsesTo n [] (·.noIgnoreGlobal) false
  parsesTo n ["--no-ignore-global"] (·.noIgnoreGlobal) true
  parsesTo n ["--no-ignore-global", "--ignore-global"] (·.noIgnoreGlobal) false

def test_no_require_git : TestM Unit := do
  let n := "test_no_require_git"
  parsesTo n [] (·.noRequireGit) false
  parsesTo n ["--no-require-git"] (·.noRequireGit) true
  parsesTo n ["--no-require-git", "--require-git"] (·.noRequireGit) false

def test_type_add : TestM Unit := do
  let n := "test_type_add"
  let t := (·.typeChanges)
  parsesTo n [] t #[]
  parsesTo n ["--type-add", "foo"] t #[.add "foo"]
  parsesTo n ["--type-add", "foo", "--type-add=bar"] t #[.add "foo", .add "bar"]

def test_type_clear : TestM Unit := do
  let n := "test_type_clear"
  let t := (·.typeChanges)
  parsesTo n [] t #[]
  parsesTo n ["--type-clear", "foo"] t #[.clear "foo"]
  parsesTo n ["--type-clear", "foo", "--type-clear=bar"] t #[.clear "foo", .clear "bar"]

def test_type_list : TestM Unit := do
  let n := "test_type_list"
  parsesTo n [] (·.mode) (.search .standard)
  parsesTo n ["--type-list"] (·.mode) .types

-- P11.11a: `-f/--file` (`File`, `defs.rs:2037`). Without its `#[cfg(unix)]` block: arguments
-- that are not UTF-8 cannot be written (D-008).
def test_file : TestM Unit := do
  let n := "test_file"
  let pats (l : LowArgs) := l.patterns
  parsesTo n [] pats #[]
  parsesTo n ["--file", "foo"] pats #[.file "foo"]
  parsesTo n ["--file=foo"] pats #[.file "foo"]
  parsesTo n ["-f", "foo"] pats #[.file "foo"]
  parsesTo n ["-ffoo"] pats #[.file "foo"]
  parsesTo n ["--file", "-foo"] pats #[.file "-foo"]
  parsesTo n ["--file=-foo"] pats #[.file "-foo"]
  parsesTo n ["-f", "-foo"] pats #[.file "-foo"]
  parsesTo n ["-f-foo"] pats #[.file "-foo"]
  parsesTo n ["--file=foo", "--file", "bar"] pats #[.file "foo", .file "bar"]

/-! P9.3: every flag name is known; skip-tier flags are rejected after parsing (before P11.13's
sweep the later tier was rejected too, one task at a time; `laterLongNames` is now all 51). -/

/-- The long names of Rust's `FLAGS`, in its order, copied from `defs.rs`. -/
def rustLongNames : List String := [
  "regexp", "file", "after-context", "before-context", "binary", "block-buffered",
  "byte-offset", "case-sensitive", "color", "colors", "column", "context", "context-separator",
  "count", "count-matches", "crlf", "debug", "dfa-size-limit", "encoding", "engine",
  "field-context-separator", "field-match-separator", "files", "files-with-matches",
  "files-without-match", "fixed-strings", "follow", "generate", "glob", "glob-case-insensitive",
  "heading", "help", "hidden", "hostname-bin", "hyperlink-format", "iglob", "ignore-case",
  "ignore-file", "ignore-file-case-insensitive", "include-zero", "invert-match", "json",
  "line-buffered", "line-number", "no-line-number", "line-regexp", "max-columns",
  "max-columns-preview", "max-count", "max-depth", "max-filesize", "mmap", "multiline",
  "multiline-dotall", "no-config", "no-ignore", "no-ignore-dot", "no-ignore-exclude",
  "no-ignore-files", "no-ignore-global", "no-ignore-messages", "no-ignore-parent",
  "no-ignore-vcs", "no-messages", "no-require-git", "no-unicode", "null", "null-data",
  "one-file-system", "only-matching", "path-separator", "passthru", "pcre2", "pcre2-version",
  "pre", "pre-glob", "pretty", "quiet", "regex-size-limit", "replace", "search-zip",
  "smart-case", "sort", "sortr", "stats", "stop-on-nonmatch", "text", "threads", "trace", "trim",
  "type", "type-not", "type-add", "type-clear", "type-list", "unrestricted", "version",
  "vimgrep", "with-filename", "no-filename", "word-regexp", "auto-hybrid-regex",
  "no-pcre2-unicode", "sort-files"]

/-- The long names of SCOPE.md's core tier. -/
def coreLongNames : List String := [
  "regexp", "ignore-case", "case-sensitive", "smart-case", "fixed-strings", "word-regexp",
  "line-regexp", "invert-match", "max-count", "text", "binary", "threads", "mmap",
  "line-number", "no-line-number", "with-filename", "no-filename", "heading", "column",
  "only-matching", "after-context", "before-context", "context", "quiet", "count",
  "files-with-matches", "files-without-match", "glob", "type", "type-not", "hidden",
  "no-ignore", "no-ignore-vcs", "no-ignore-dot", "no-ignore-parent", "unrestricted",
  "max-depth", "files", "help", "version"]

/-- The long names of SCOPE.md's later tier: all 51 are ported (Phase 11, P11.1 to P11.12), each
under the task named in the comments. -/
def laterLongNames : List String := ["byte-offset", "color", "colors", "context-separator",
  "count-matches", "crlf", "dfa-size-limit", "field-context-separator", "field-match-separator",
  "include-zero", "json", "max-columns", "max-columns-preview", "multiline", "multiline-dotall",
  "no-unicode", "null", "null-data",
  "passthru", "path-separator", "pretty", "regex-size-limit", "replace", "stats",
  "stop-on-nonmatch", "trim", "vimgrep",
  -- P11.11b
  "block-buffered", "line-buffered", "no-config", "no-ignore-messages", "no-messages",
  -- P11.12
  "debug", "trace",
  -- P11.9a
  "follow", "max-filesize", "sort", "sort-files", "sortr",
  -- P11.10
  "glob-case-insensitive", "iglob", "ignore-file", "ignore-file-case-insensitive",
  "no-ignore-exclude", "no-ignore-files", "no-ignore-global", "no-require-git", "type-add",
  "type-clear", "type-list",
  -- P11.11a
  "file"]

/-- The long names of SCOPE.md's skip tier: the parser knows them, `checkSupported` rejects them. -/
def skipLongNames : List String := [
  "pcre2", "pcre2-version", "engine", "auto-hybrid-regex", "no-pcre2-unicode", "encoding",
  "search-zip", "pre", "pre-glob", "one-file-system", "hyperlink-format", "hostname-bin",
  "generate"]

def accepted (args : List String) : Bool :=
  match parseLowRaw args >>= checkSupported with
  | .ok _ => true
  | .error _ => false

def all_flags_known : TestM Unit := do
  checkEq "all_flags_known count" rustLongNames.length 104
  checkEq "all_flags_known FLAGS" (Defs.FLAGS.toList.map (·.nameLong)) rustLongNames
  for name in rustLongNames do
    check s!"all_flags_known --{name}" (lookup name).isSome
  checkEq "core count" coreLongNames.length 40
  -- P11.13: the three tiers of SCOPE.md hold every flag once (40 + 51 + 13 = 104).
  checkEq "later count" laterLongNames.length 51
  checkEq "skip count" skipLongNames.length 13
  for name in rustLongNames do
    let tiers := [coreLongNames, laterLongNames, skipLongNames].filter (·.contains name)
    checkEq s!"one tier --{name}" tiers.length 1
  -- P11.17 (A-20): `--hyperlink-format` is skip tier but `supported`: its `update` records the
  -- values it rejects itself (`hyperlink_format` below).
  for f in Defs.FLAGS do
    checkEq s!"tier --{f.nameLong}" f.supported
      (coreLongNames.contains f.nameLong || laterLongNames.contains f.nameLong
        || f.nameLong == "hyperlink-format")

def unsupported_rejected : TestM Unit := do
  let n := "unsupported_rejected"
  -- Every name of every flag outside the core tier parses, then is rejected.
  for f in Defs.FLAGS do
    if f.supported then continue
    let value := if f.isSwitch then [] else ["x"]
    let forms := (f.nameLong :: f.aliases.toList).map (fun l => s!"--{l}" :: value)
      ++ (f.nameShort.toList.map fun c => s!"-{c}" :: value)
      ++ (f.nameNegated.toList.map fun l => [s!"--{l}"])
    for args in forms do
      check s!"{n} parses {args}" (parseLowRaw args).toBool
      check s!"{n} rejected {args}" !(accepted args)
  parsesTo n ["-i", "--pre=x", "-n", "-z"] (·.unsupported) #["--pre", "-z"]
  -- P11.13: the 13 skip-tier flags of SCOPE.md are the flags that are still rejected, and
  -- each is rejected by its long name (with a value, if it takes one). Since P11.17 twelve are
  -- `unsupported`; `--hyperlink-format` rejects every value but two in its `update`.
  let rejected := (Defs.FLAGS.toList.filter (!·.supported)).map (·.nameLong)
  checkEq s!"{n} unsupported count" rejected.length 12
  for name in rejected do
    check s!"{n} unsupported --{name} is skip tier" (skipLongNames.contains name)
  for name in skipLongNames.erase "hyperlink-format" do
    check s!"{n} skip-tier --{name} is unsupported" (rejected.contains name)
  for name in skipLongNames do
    let some f := lookup name | check s!"{n} --{name} known" false
    let value := if f.isSwitch then [] else ["x"]
    check s!"{n} skip-tier --{name} rejected" !(accepted (s!"--{name}" :: value))
  -- Every name of every core flag is accepted (-h and -V are special modes).
  for f in Defs.FLAGS do
    if !f.supported then continue
    -- A value every flag takes, but for those that check theirs while parsing.
    let pick : String → String
      | "color" => "always" | "colors" => "match:none" | "sort" | "sortr" => "path"
      | "hyperlink-format" => "none" | _ => "1"
    let value := if f.isSwitch then [] else [pick f.nameLong]
    let forms := (f.nameLong :: f.aliases.toList).map (fun l => s!"--{l}" :: value)
      ++ (f.nameShort.toList.map fun c => s!"-{c}" :: value)
      ++ (f.nameNegated.toList.map fun l => [s!"--{l}"])
    for args in forms do
      check s!"{n} accepted {args}" (accepted args)
  check s!"{n} -uuu" (accepted ["-uuu"])
  check s!"{n} convert +5" (accepted ["-m", "+5"])
  check s!"{n} convert empty" !(accepted ["-m", ""])
  check s!"{n} convert -1" !(accepted ["-m", "-1"])
  check s!"{n} convert 1x" !(accepted ["-m", "1x"])
  -- Lean's `String.toNat?` takes digit separators; Rust's `parse::<u64>` does not.
  check s!"{n} convert 1_0" !(accepted ["-m", "1_0"])

/-! Arguments that are not UTF-8 (P11.15a, A-18). -/

/-- `A\xFFZ` as the argument arrives: the OS string of those bytes. -/
def badArg : String := Os.decode (ByteArray.mk #[0x41, 0xFF, 0x5A])

/-- P11.17 (A-20): `--hyperlink-format` accepts the empty format and `none`, which turn
hyperlinks off, and rejects every other value after parsing; the last occurrence wins. -/
def hyperlink_format : TestM Unit := do
  let n := "hyperlink_format"
  for v in ["", "none"] do
    check s!"{n} accepts {v.quote}" (accepted [s!"--hyperlink-format={v}"])
    check s!"{n} accepts separate {v.quote}" (accepted ["--hyperlink-format", v])
  for v in ["None", "default", "x", " none", "{path}"] do
    check s!"{n} rejects {v.quote}" (parseLowRaw [s!"--hyperlink-format={v}"]).toBool
    check s!"{n} rejected {v.quote}" !(accepted [s!"--hyperlink-format={v}"])
  check s!"{n} last wins: none" (accepted ["--hyperlink-format=x", "--hyperlink-format=none"])
  check s!"{n} last wins: x" !(accepted ["--hyperlink-format=", "--hyperlink-format=x"])
  parsesTo n ["--hyperlink-format=x", "--pre=y", "--hyperlink-format=", "-z"] (·.unsupported)
    #["--pre", "-z"]
  let err := match parseLowRaw [s!"--hyperlink-format={badArg}"] with
    | Except.error e => e
    | Except.ok _ => "parsed"
  checkEq s!"{n} not UTF-8" err "error parsing flag --hyperlink-format: value is not valid UTF-8"

/-- `a`, U+10FFFF, `b`: the text. -/
def astralText : String := "a" ++ String.singleton (Char.ofNat 0x10FFFF) ++ "b"

/-- That text as the argument arrives: four escape characters between the letters. -/
def astralArg : String := Os.decode astralText.toUTF8

def parseErrText (n : String) (args : List String) (suffix : String) : TestM Unit :=
  match parseLowRaw args with
  | .ok _ => fail s!"{n} {args}" "expected an error"
  | .error e => check s!"{n} {args} error text" (e.endsWith suffix) e

/-- Not Rust's: `convert::str` and `convert::string` give the text of an OS string, or the error
`value is not valid UTF-8`, and the number converters call `str` first. -/
def test_convert : TestM Unit := do
  let n := "convert"
  let msg := "value is not valid UTF-8"
  let errOf {α : Type} : Except String α → Option String
    | .error e => some e
    | .ok _ => none
  checkEq s!"{n} str ascii" (Defs.convert.str "abc").toOption (some "abc")
  checkEq s!"{n} str é" (Defs.convert.str "é").toOption (some "é")
  checkEq s!"{n} str not UTF-8" (errOf (Defs.convert.str badArg)) (some msg)
  checkEq s!"{n} string not UTF-8" (errOf (Defs.convert.string badArg)) (some msg)
  checkEq s!"{n} string ascii" (Defs.convert.string "abc").toOption (some "abc")
  -- The result is the text, not the value: U+10FFFF is one character in it, four in the value.
  checkEq s!"{n} str of U+10FFFF" (Defs.convert.str astralArg).toOption (some astralText)
  checkEq s!"{n} string of U+10FFFF" (Defs.convert.string astralArg).toOption (some astralText)
  check s!"{n} value is not text" (astralArg != astralText)
  -- `u64`, `usize` and the size converters call `str` first, so the error is the UTF-8 one.
  let five := Os.decode (ByteArray.mk #[0x35, 0xFF])
  checkEq s!"{n} u64" (errOf (Defs.convert.u64 five)) (some msg)
  checkEq s!"{n} usize" (errOf (Defs.convert.usize five)) (some msg)
  checkEq s!"{n} humanReadableU64" (errOf (Defs.convert.humanReadableU64 five)) (some msg)
  checkEq s!"{n} humanReadableUsize" (errOf (Defs.convert.humanReadableUsize five)) (some msg)
  checkEq s!"{n} u64 valid" (Defs.convert.u64 "5").toOption (some 5)
  checkEq s!"{n} u64 not a number" (errOf (Defs.convert.u64 "x")) (some "value is not a valid number")

/-- Not Rust's: every flag that calls `convert::str` or `convert::string` in `defs.rs` fails on
an OS string that is not UTF-8, and takes the text of one that is (`astralArg`). The flags that
take a path (`-f`, `--ignore-file`) and the positional arguments keep the OS string. -/
def test_not_utf8 : TestM Unit := do
  let n := "not_utf8"
  let suffix := "value is not valid UTF-8"
  -- The long form with `=` too: the value is cut from the argument by characters.
  for flag in ["-e", "-g", "--iglob", "-r", "-t", "-T", "--type-add", "--type-clear", "--type-not",
      "--path-separator", "--sort", "--sortr", "--color", "--colors", "-m", "-A", "-B", "-C",
      "-M", "-d", "-j", "--max-filesize", "--dfa-size-limit", "--regex-size-limit"] do
    parseErrText n [flag, badArg] suffix
  for flag in ["--regexp", "--glob", "--iglob", "--replace", "--type", "--type-not", "--sort",
      "--color", "--max-count", "--max-depth", "--threads", "--context", "--after-context"] do
    parseErrText n [s!"{flag}={badArg}"] suffix
  -- The separators' own message.
  let sepMsg := "separator must be valid UTF-8 (use escape sequences to provide a separator that is not valid UTF-8)"
  for flag in ["--context-separator", "--field-context-separator", "--field-match-separator"] do
    parseErrText n [flag, badArg] sepMsg
    parseErrText n [s!"{flag}={badArg}"] sepMsg
  -- A path, or a positional argument, is not converted.
  parsesTo n ["-f", badArg] (·.patterns) #[.file badArg]
  parsesTo n ["--file", badArg] (·.patterns) #[.file badArg]
  parsesTo n ["--ignore-file", badArg] (·.ignoreFile) #[badArg]
  parsesTo n [badArg] (·.positional) #[badArg]
  parsesTo n ["foo", badArg] (·.positional) #["foo", badArg]
  -- The text of a valid argument with U+10FFFF in it is what the flag stores.
  let text := astralText
  parsesTo n ["-e", astralArg] (·.patterns) #[.regexp text]
  parsesTo n [s!"--regexp={astralArg}"] (·.patterns) #[.regexp text]
  parsesTo n ["-g", astralArg] (·.globs) #[text]
  parsesTo n ["--iglob", astralArg] (·.iglobs) #[text]
  parsesTo n ["-r", astralArg] (·.replace.map (·.toList)) (some text.toUTF8.toList)
  parsesTo n ["-t", astralArg] (·.typeChanges) #[.select text]
  parsesTo n ["-T", astralArg] (·.typeChanges) #[.negate text]
  parsesTo n ["--type-add", astralArg] (·.typeChanges) #[.add text]
  parsesTo n ["--type-clear", astralArg] (·.typeChanges) #[.clear text]
  parsesTo n ["--field-match-separator", astralArg] (·.fieldMatchSeparator.sep.toList) text.toUTF8.toList
  parsesTo n ["--field-context-separator", astralArg] (·.fieldContextSeparator.sep.toList) text.toUTF8.toList
  parsesTo n ["--context-separator", astralArg] (·.contextSeparator.sep.map (·.toList)) (some text.toUTF8.toList)
  -- A value `-e` takes in a cluster: `-ie` then the pattern, cut by characters.
  parsesTo n [s!"-ie{astralArg}"] (·.patterns) #[.regexp text]
  parseErrText n [s!"-ie{badArg}"] suffix
  -- `--path-separator` converts first, then counts bytes of the unescaped text.
  parseErrText n ["--path-separator", badArg] suffix

/-! `mod tests` of defs.rs: invariants over `FLAGS`. -/

def isNameChar (c : Char) : Bool := c.isAlphanum || c == '-'

def allNames (f : Flag) : List String :=
  f.nameLong :: f.aliases.toList ++ f.nameNegated.toList

def shorts_all_ascii_alphanumeric : TestM Unit :=
  for f in Defs.FLAGS do
    if let some c := f.nameShort then
      check s!"shorts_all_ascii_alphanumeric {f.nameLong}"
        (c.toNat < 0x80 && (c.isAlphanum || c == '.'))

def longs_all_ascii_alphanumeric : TestM Unit :=
  for f in Defs.FLAGS do
    for name in allNames f do
      check s!"longs_all_ascii_alphanumeric {name}"
        (name.length ≥ 2 && name.all fun c => c.toNat < 0x80 && isNameChar c)

def shorts_no_duplicates : TestM Unit := do
  let shorts := Defs.FLAGS.toList.filterMap (·.nameShort)
  checkEq "shorts_no_duplicates" shorts.eraseDups.length shorts.length

def longs_no_duplicates : TestM Unit := do
  let longs := Defs.FLAGS.toList.flatMap allNames
  checkEq "longs_no_duplicates" longs.eraseDups.length longs.length

def non_switches_have_variable_names : TestM Unit :=
  for f in Defs.FLAGS do
    if !f.isSwitch then
      check s!"non_switches_have_variable_names {f.nameLong}" f.docVariable.isSome

def switches_have_no_choices : TestM Unit :=
  for f in Defs.FLAGS do
    if f.isSwitch then
      check s!"switches_have_no_choices {f.nameLong}" f.docChoices.isEmpty

def choices_ascii_alphanumeric : TestM Unit :=
  for f in Defs.FLAGS do
    for c in f.docChoices do
      check s!"choices_ascii_alphanumeric {f.nameLong} {c}"
        (c.all fun ch => ch.toNat < 0x80 && (isNameChar ch || ch == ':' || ch == '+'))

/-! Extras: the parser's own behaviour (parse.rs). -/

def extras : TestM Unit := do
  let n := "parse"
  parsesTo n ["foo", "bar"] (·.positional) #["foo", "bar"]
  parsesTo n ["-in", "foo", "--", "-v"] (·.positional) #["foo", "-v"]
  parsesTo n ["-in", "foo", "--", "-v"] (·.invertMatch) false
  parsesTo n ["-in"] (·.lineNumber) (some true)
  parsesTo n ["-h"] (·.special) (some .helpShort)
  parsesTo n ["--help"] (·.special) (some .helpLong)
  parsesTo n ["-V"] (·.special) (some .versionShort)
  parsesTo n ["--version"] (·.special) (some .versionLong)
  parsesTo n ["-ieabc"] (·.patterns) #[.regexp "abc"]
  parseErr n ["--no-such-flag"]
  parseErr n ["-%"]
  parseErr n ["-é"]
  parseErr n ["-e"]
  parseErr n ["--regexp"]
  -- A switch given a value with `=`.
  parseErr n ["--ignore-case=yes"]
  -- Negations have no short form and no value.
  parseErr n ["--no-ignore-case"]
  check "lookup regexp" ((lookup "regexp").map (·.nameLong) == some "regexp")
  check "lookup negation" ((lookup "no-fixed-strings").map (·.nameLong) == some "fixed-strings")
  check "lookup missing" (lookup "nope").isNone
  checkEq "FlagInfo display" (toString (parser.info.filter (·.flag.nameLong == "regexp")).toList)
    "[--regexp, -e]"
  checkEq "Category.asStr" Category.outputModes.asStr "output-modes"

/-! Help and version (P9.6, `doc/help.rs`, `doc/version.rs`, `special` in `main.rs`). -/

/-- The flag names the help lists: each `-X, ` and each `--name` up to `=` or a space, read from
the flag column only (a description may name a flag: "Don't use --ignore-file arguments."). -/
def helpNames (help : String) : List String := Id.run do
  let mut names := []
  for line in help.splitOn "\n" do
    if !line.startsWith "  " then continue
    for word in ((line.drop 2).toString.splitOn "  ").head!.splitOn " " do
      let word := word.trimAsciiEnd.toString
      let name := (word.splitOn "=").head!
      if name.startsWith "--" && name.length > 2 then names := name :: names
      else if name.length == 3 && name.startsWith "-" && name.endsWith "," then
        names := (name.dropEnd 1).toString :: names
  return names

/-- Run `Core.main argv` with stdout and stderr captured: exit code, stdout, stderr. -/
def runCaptured (argv : List String) : IO (UInt32 × String × String) := do
  let out ← IO.mkRef ({} : IO.FS.Stream.Buffer)
  let err ← IO.mkRef ({} : IO.FS.Stream.Buffer)
  let oldOut ← IO.setStdout (IO.FS.Stream.ofBuffer out)
  let oldErr ← IO.setStderr (IO.FS.Stream.ofBuffer err)
  let code ← try Leangrep.Core.main argv finally
    discard <| IO.setStdout oldOut
    discard <| IO.setStderr oldErr
  let text (r : IO.Ref IO.FS.Stream.Buffer) : IO String :=
    return String.fromUTF8! (← r.get).data
  return (code, ← text out, ← text err)

def help_and_version : TestM Unit := do
  let n := "help"
  for help in [Doc.Help.generateShort, Doc.Help.generateLong] do
    let names := helpNames help
    -- Every core flag is listed, by long name and by short name.
    for flag in Defs.FLAGS do
      let long := s!"--{flag.nameLong}"
      let short := flag.nameShort.map (s!"-{·}")
      if flag.supported then
        check s!"{n} lists {long}" (names.contains long)
        if let some sh := short then check s!"{n} lists {sh}" (names.contains sh)
      else
        -- No unsupported flag is offered, under any of its names.
        let all := long :: (short.toList ++ flag.aliases.toList.map (s!"--{·}") ++
          flag.nameNegated.toList.map (s!"--{·}"))
        for name in all do check s!"{n} omits {name}" (!names.contains name)
        -- ... but the paragraph of refused flags names it (A-94).
        check s!"{n} names refused {long}" ((Doc.Help.refusedText.splitOn long).length > 1)
    -- Nothing else is listed: as many names as core flags' long and short names.
    let core := Defs.FLAGS.filter (·.supported)
    checkEq s!"{n} name count" names.length
      (core.size + (core.filter (·.nameShort.isSome)).size)
  -- -h, --help, -V, --version: exit 0, the text on stdout, nothing on stderr.
  let cases := [(["-h"], Doc.Help.generateShort), (["--help"], Doc.Help.generateLong),
    (["-V"], Doc.Version.generateShort), (["--version"], Doc.Version.generateLong),
    -- Special modes short-circuit: the rest of the line is not parsed further or checked.
    (["-h", "--json"], Doc.Help.generateShort), (["foo", "-V"], Doc.Version.generateShort)]
  for (argv, text) in cases do
    let (code, out, err) ← runCaptured argv
    checkEq s!"special {argv} exit" code 0
    checkEq s!"special {argv} stdout" out (text.trimAsciiEnd.toString ++ "\n")
    checkEq s!"special {argv} stderr" err ""
  check "version names leangrep" (Doc.Version.generateShort.startsWith "leangrep 0.1.0-poc.2.3 ")
  -- The refused flags are named in the help text itself, and no line of it is over 80 columns.
  check "help names refused flags" ((Doc.Help.generateShort.splitOn Doc.Help.refusedText).length > 1)
  check "refused text fits 80 columns" ((Doc.Help.refusedText.splitOn "\n").all (·.length ≤ 80))

def run : TestM Unit := do
  test_case_sensitive
  test_fixed_strings
  test_ignore_case
  test_invert_match
  test_line_number
  test_no_line_number
  test_line_regexp
  test_regexp
  test_smart_case
  test_word_regexp
  test_after_context
  test_before_context
  test_binary
  test_byte_offset
  test_color
  test_colors
  test_column
  test_context
  test_context_separator
  test_count
  test_count_matches
  test_crlf
  test_dfa_size_limit
  test_field_context_separator
  test_field_match_separator
  test_files
  test_files_with_matches
  test_files_without_match
  test_glob
  test_heading
  test_help
  test_hidden
  test_include_zero
  test_max_columns
  test_max_columns_preview
  test_max_count
  test_max_depth
  test_mmap
  test_no_ignore
  test_no_ignore_dot
  test_no_ignore_parent
  test_no_ignore_vcs
  test_no_unicode
  test_null
  test_null_data
  test_only_matching
  test_passthru
  test_path_separator
  test_pretty
  test_quiet
  test_regex_size_limit
  test_json
  test_multiline
  test_multiline_dotall
  test_replace
  test_stats
  test_stop_on_nonmatch
  test_text
  test_threads
  test_trim
  test_type
  test_type_not
  test_unrestricted
  test_version
  test_vimgrep
  test_with_filename
  test_with_filename_no
  test_follow
  test_max_filesize
  test_sort_files
  test_sort
  test_sortr
  test_glob_case_insensitive
  test_iglob
  test_ignore_file
  test_ignore_file_case_insensitive
  test_no_ignore_exclude
  test_no_ignore_files
  test_no_ignore_global
  test_no_require_git
  test_type_add
  test_type_clear
  test_type_list
  all_flags_known
  unsupported_rejected
  hyperlink_format
  help_and_version
  shorts_all_ascii_alphanumeric
  longs_all_ascii_alphanumeric
  shorts_no_duplicates
  longs_no_duplicates
  non_switches_have_variable_names
  switches_have_no_choices
  choices_ascii_alphanumeric
  extras
  test_convert
  test_not_utf8
  -- P11.11b
  test_block_buffered
  test_line_buffered
  test_no_config
  test_no_ignore_messages
  test_no_messages
  -- P11.12
  test_debug
  test_trace
  test_file

end Tests.Flags
