import Leangrep.Core.Flags.Parse
import Tests.Harness

/-!
Suite `flags` (PLAN.md P9.2): the `#[test]` functions of `ripgrep/crates/core/flags/defs.rs`
for the flags ported so far, with Rust's names, and the checks of its `mod tests` over
`FLAGS`. Not ported: `test_regexp`'s invalid-UTF-8 block (arguments are `String`, D-008), and
`available_shorts` (it only prints).
-/
namespace Tests.Flags
open Leangrep.Core.Flags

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
  shorts_all_ascii_alphanumeric
  longs_all_ascii_alphanumeric
  shorts_no_duplicates
  longs_no_duplicates
  non_switches_have_variable_names
  switches_have_no_choices
  choices_ascii_alphanumeric
  extras

end Tests.Flags
