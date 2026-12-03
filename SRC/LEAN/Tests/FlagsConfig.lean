import CODE.Leangrep.Core.Flags.Config
import CODE.Leangrep.Os
import Tests.Harness
import Tests.Os

/-!
Suite `flags-config` (PLAN.md P11.11b): the `#[test]` functions of
`ripgrep/crates/core/flags/config.rs`, `basic` and `error`, over `parseReader`, and checks of
`parse` (the file's errors). The `args` function reads `RIPGREP_CONFIG_PATH`, which a test
cannot set in its own process; `testdata/diff/later-config.sh` covers it through the binary.

`error` is Rust's Unix version (`#[cfg(unix)]`, A-18): no error, and the line `foo\xFFbar` kept
as an argument. Arguments are OS strings (`Leangrep.Os`), so the test compares what `Os.encode`
gives for each, as Rust's compares `OsString`s byte by byte. The non-Unix version (one error,
the arguments `quux` and `baz`) is not built on Unix and is not ported.
-/
namespace Tests.FlagsConfig
open Tests
open Leangrep Leangrep.Core.Flags

def basic : TestM Unit := do
  let (args, errs) := Config.parseReader
    "# Test\n--context=0\n   --smart-case\n-u\n\n\n   # --bar\n--foo\n".toUTF8
  check "basic errs" errs.isEmpty
  checkEq "basic args" args #["--context=0", "--smart-case", "-u", "--foo"]

def error : TestM Unit := do
  let (args, errs) := Config.parseReader (ByteArray.mk #[0x71, 0x75, 0x75, 0x78, 0x0A, 0x66, 0x6F,
    0x6F, 0xFF, 0x62, 0x61, 0x72, 0x0A, 0x62, 0x61, 0x7A, 0x0A])  -- "quux\nfoo\xFFbar\nbaz\n"
  check "error errs" errs.isEmpty
  checkEq "error args" (args.map fun a => (Os.encode a).toList)
    #["quux".toUTF8.toList, [0x66, 0x6F, 0x6F, 0xFF, 0x62, 0x61, 0x72], "baz".toUTF8.toList]
  -- The OS string of the second line is not its lossy text, and `toStr?` rejects it.
  checkEq "error toStr?" (args.map Os.toStr?) #[some "quux", none, some "baz"]

/-- Not in Rust: the shapes of a file `basic` does not hold. -/
def extras : TestM Unit := do
  let p (s : String) := Config.parseReader s.toUTF8
  checkEq "empty file" (p "") (#[], #[])
  checkEq "only skipped lines" (p "\n  \n# a\n\t# b\n") (#[], #[])
  checkEq "no final newline" (p "-n\n-i") (#["-n", "-i"], #[])
  checkEq "CRLF" (p "-n\r\n  -i \r\n#c\r\n--foo\r\n") (#["-n", "-i", "--foo"], #[])
  -- bstr's `trim` takes every Unicode White_Space character, not only ASCII.
  checkEq "unicode space" (p " --foo \n") (#["--foo"], #[])
  -- A `#` that is not the first character after trimming is part of the argument.
  checkEq "hash inside" (p "--glob=#x\n") (#["--glob=#x"], #[])
  -- A value on its own line is an argument of its own, in order.
  checkEq "value line" (p "-m\n1\n") (#["-m", "1"], #[])
  -- A line that is not UTF-8 is an argument like another, in its place.
  let (args, errs) := Config.parseReader (ByteArray.mk #[0x23, 0x0A, 0x0A, 0x2D, 0x6E, 0x0A, 0xC3,
    0x28, 0x0A, 0x2D, 0x69, 0x0A])  -- "#\n\n-n\n\xC3(\n-i\n"
  check "bad line errs" errs.isEmpty
  checkEq "bad line args" (args.map fun a => (Os.encode a).toList)
    #[[0x2D, 0x6E], [0xC3, 0x28], [0x2D, 0x69]]
  -- Two bad lines are two arguments, and trimming does not touch their bytes.
  let (args, errs) := Config.parseReader (ByteArray.mk #[0xFF, 0x0A, 0x20, 0x61, 0xFE, 0x20, 0x0A])
  check "two bad lines errs" errs.isEmpty
  checkEq "two bad lines args" (args.map fun a => (Os.encode a).toList) #[[0xFF], [0x61, 0xFE]]
  -- A line that is valid UTF-8 and holds U+10FFFF (F4 8F BF BF) is the OS string of those four
  -- bytes, not one character: `encode` gives the bytes back, and `toStr?` the character.
  let (args, _) := Config.parseReader (ByteArray.mk #[0x61, 0xF4, 0x8F, 0xBF, 0xBF, 0x0A])
  checkEq "U+10FFFF line encode" (args.map fun a => (Os.encode a).toList) #[[0x61, 0xF4, 0x8F, 0xBF, 0xBF]]
  checkEq "U+10FFFF line toStr?" (args.map Os.toStr?) #[some (String.ofList ['a', Char.ofNat 0x10FFFF])]

/-- `parse`: the file's contents, and Rust's two kinds of error. -/
def parseFile : TestM Unit := do
  let (h, path) ← IO.FS.createTempFile
  h.putStr "# rc\n-n\n  --smart-case  \n"
  h.flush
  let p := path.toString
  match ← Config.parse p with
  | .ok r => checkEq "parse file" r (#["-n", "--smart-case"], #[])
  | .error e => fail "parse file" s!"unexpected error: {e}"
  IO.FS.removeFile path
  -- A file that cannot be opened: `{path}: {err}`.
  match ← Config.parse p with
  | .ok _ => fail "parse missing" "expected an error"
  | .error e => check "parse missing" (e.startsWith s!"{p}: ") e
  -- A directory opens, then fails to read: the error has no path in front of it.
  match ← Config.parse "/" with
  | .ok _ => fail "parse directory" "expected an error"
  | .error e => check "parse directory" (!e.startsWith "/") e

/-- P11.15c: `parse` of a file whose name is not UTF-8, and of one with U+10FFFF in its name
(`Tests/Os.lean`'s fixture holds `foo` and `astral`, one line each), and its error text. -/
def parseOsPath : TestM Unit := do
  Tests.Os.withFixture fun dir => do
    let p (name : String) := Tests.Os.at_ dir name
    for (what, name, arg) in [("foo\\xffbar", Tests.Os.nameFoo, "foo"), ("U+10FFFF", Tests.Os.nameAstral, "astral")] do
      match ← Config.parse (p name) with
      | .ok r => checkEq s!"parse {what}" r (#[arg], #[])
      | .error e => fail s!"parse {what}" s!"unexpected error: {e}"
    let missing := p Tests.Os.nameMissing
    match ← Config.parse missing with
    | .ok _ => fail "parse missing (escaped)" "expected an error"
    | .error e => check "parse missing (escaped)" (e.startsWith s!"{missing}: ") e

def run : TestM Unit := do
  basic
  error
  extras
  parseFile
  parseOsPath

end Tests.FlagsConfig
