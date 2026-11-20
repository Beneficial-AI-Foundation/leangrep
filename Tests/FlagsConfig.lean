import Leangrep.Core.Flags.Config
import Tests.Harness

/-!
Suite `flags-config` (PLAN.md P11.11b): the `#[test]` functions of
`ripgrep/crates/core/flags/config.rs`, `basic` and `error`, over `parseReader`, and checks of
`parse` (the file's errors). The `args` function reads `RIPGREP_CONFIG_PATH`, which a test
cannot set in its own process; `testdata/diff/later-config.sh` covers it through the binary.

`error` is Rust's non-Unix version (`config.rs:164`): one error, and the arguments `quux` and
`baz`. Rust's Unix version keeps the line `foo\xFFbar` as an `OsString`; the port's arguments are
`String`s (D-008), so it takes the other branch, a known divergence (D-027).
-/
namespace Tests.FlagsConfig
open Tests
open Leangrep.Core.Flags

def basic : TestM Unit := do
  let (args, errs) := Config.parseReader
    "# Test\n--context=0\n   --smart-case\n-u\n\n\n   # --bar\n--foo\n".toUTF8
  check "basic errs" errs.isEmpty
  checkEq "basic args" args #["--context=0", "--smart-case", "-u", "--foo"]

def error : TestM Unit := do
  let (args, errs) := Config.parseReader (ByteArray.mk #[0x71, 0x75, 0x75, 0x78, 0x0A, 0x66, 0x6F,
    0x6F, 0xFF, 0x62, 0x61, 0x72, 0x0A, 0x62, 0x61, 0x7A, 0x0A])  -- "quux\nfoo\xFFbar\nbaz\n"
  checkEq "error errs.size" errs.size 1
  checkEq "error args" args #["quux", "baz"]
  -- The error is `{line_number}: {err}`, with bstr's text for the offset in the trimmed line.
  checkEq "error text" errs #["2: invalid UTF-8 found at byte offset 3"]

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
  -- The line number counts every line, skipped ones too; a bad line is left out whole.
  let (args, errs) := Config.parseReader (ByteArray.mk #[0x23, 0x0A, 0x0A, 0x2D, 0x6E, 0x0A, 0xC3,
    0x28, 0x0A, 0x2D, 0x69, 0x0A])  -- "#\n\n-n\n\xC3(\n-i\n"
  checkEq "line numbers args" args #["-n", "-i"]
  checkEq "line numbers errs" errs #["4: invalid UTF-8 found at byte offset 0"]
  -- Two bad lines are two errors, in order.
  let (_, errs) := Config.parseReader (ByteArray.mk #[0xFF, 0x0A, 0x61, 0xFE, 0x0A])
  checkEq "two errors" errs
    #["1: invalid UTF-8 found at byte offset 0", "2: invalid UTF-8 found at byte offset 1"]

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

def run : TestM Unit := do
  basic
  error
  extras
  parseFile

end Tests.FlagsConfig
