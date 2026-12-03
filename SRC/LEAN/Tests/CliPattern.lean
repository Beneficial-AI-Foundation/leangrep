import CODE.Leangrep.Cli.Pattern
import CODE.Leangrep.Core.Flags.Parse
import Tests.Harness
import Tests.Os

/-!
Suite `cli-pattern` (PLAN.md P11.11a): the tests of `ripgrep/crates/cli/src/pattern.rs`
(`bytes`; `os` is not ported, D-008), bstr's `lines_without_terminator` (`io.rs:477`) run
through `patternsFromReader`, the errors of a line that is not UTF-8, `patternsFromPath` and
`patternsFromStdin` on real files and a replaced stdin, and the `-f` branch of
`Patterns.fromLowArgs` (`hiargs.rs`). A test with several assertions has one check per
assertion, numbered.
-/
namespace Tests.CliPattern
open Tests
open Leangrep.Cli
open Leangrep.Core.Flags

def bytes (l : List UInt8) : ByteArray := ⟨l.toArray⟩

/-- Core has no `BEq` for `Except`; the checks below compare results with it. -/
instance [BEq ε] [BEq α] : BEq (Except ε α) where
  beq
    | .ok a, .ok b => a == b
    | .error a, .error b => a == b
    | _, _ => false

/-- The text of the error `patternFromBytes` gives for `abc\xFFxyz`-like input. -/
def invalidText (offset : Nat) (original : String) : String :=
  s!"found invalid UTF-8 in pattern at byte offset {offset}: {original} (disable Unicode mode " ++
  "and use hex escape sequences to match arbitrary bytes in a pattern, e.g., '(?-u)\\xFF')"

/-- `#[test] fn bytes()`. -/
def test_bytes : TestM Unit := do
  let n := "bytes"
  match patternFromBytes (bytes [0x61, 0x62, 0x63, 0xFF, 0x78, 0x79, 0x7A]) with
  | .ok _ => fail n "expected an error"
  | .error err =>
    checkEq s!"{n} valid_up_to" err.validUpTo 3
    checkEq s!"{n} original" err.original "abc\\xFFxyz"
    checkEq s!"{n} display" (toString err) (invalidText 3 "abc\\xFFxyz")
  checkEq s!"{n} valid" (patternFromBytes "a€b".toUTF8) (.ok "a€b")
  checkEq s!"{n} empty" (patternFromBytes .empty) (.ok "")
  -- A sequence cut short at the end: valid up to its first byte.
  match patternFromBytes (bytes [0x61, 0xE2, 0x82]) with
  | .ok _ => fail n "truncated: expected an error"
  | .error err => checkEq s!"{n} truncated" err.validUpTo 1
  -- Rejected by the standard library too: overlong, a surrogate, above U+10FFFF.
  for (k, bs) in [("overlong", [0xC0, 0x80]), ("surrogate", [0xED, 0xA0, 0x80]),
      ("too big", [0xF4, 0x90, 0x80, 0x80])] do
    match patternFromBytes (bytes bs) with
    | .ok _ => fail s!"{n} {k}" "expected an error"
    | .error err => checkEq s!"{n} {k}" err.validUpTo 0

/-- `lines_without_terminator`: `collect_lines` is `for_byte_line`, which
`patternsFromReader` runs over its input. -/
def lines_without_terminator : TestM Unit := do
  let n := "lines_without_terminator"
  let cases : List (String × List String) := [
    ("", []),
    ("\n", [""]), ("\n\n", ["", ""]), ("a\nb\n", ["a", "b"]), ("a\nb", ["a", "b"]),
    ("abc\nxyz\n", ["abc", "xyz"]), ("abc\nxyz", ["abc", "xyz"]),
    ("\r\n", [""]), ("\r\n\r\n", ["", ""]), ("a\r\nb\r\n", ["a", "b"]), ("a\r\nb", ["a", "b"]),
    ("abc\r\nxyz\r\n", ["abc", "xyz"]), ("abc\r\nxyz", ["abc", "xyz"]),
    ("abc\rxyz", ["abc\rxyz"])]
  for (input, expected) in cases do
    checkEq s!"{n} {repr input}" (patternsFromReader input.toUTF8) (.ok expected.toArray)
  -- The example of `patterns_from_reader`'s documentation.
  checkEq s!"{n} doc example"
    (patternsFromReader "foo\nbar\\s+foo\n[a-z]{3}\n".toUTF8)
    (.ok #["foo", "bar\\s+foo", "[a-z]{3}"])

/-- The error of the first line that is not UTF-8: its number, offset and text. -/
def invalid_line : TestM Unit := do
  let n := "invalid_line"
  let exp (line offset : Nat) (original : String) : Except String (Array String) :=
    .error s!"{line}: {invalidText offset original}"
  checkEq s!"{n} 1" (patternsFromReader (bytes [0x6F, 0x6B, 0x0A, 0x62, 0x61, 0xFF, 0x64, 0x0A]))
    (exp 2 2 "ba\\xFFd")
  -- The first bad line is the one reported, however many follow.
  checkEq s!"{n} 2"
    (patternsFromReader (bytes [0x61, 0x0A, 0xFE, 0x0A, 0x62, 0xFF, 0x0A]))
    (exp 2 0 "\\xFE")
  -- The `\r` of a CRLF is not part of the line; the last line needs no `\n`.
  checkEq s!"{n} 3" (patternsFromReader (bytes [0x62, 0x61, 0xFF, 0x0D, 0x0A]))
    (exp 1 2 "ba\\xFF")
  checkEq s!"{n} 4" (patternsFromReader (bytes [0x61, 0x0A, 0x62, 0xE2, 0x82]))
    (exp 2 1 "b\\xE2\\x82")
  -- An empty line is a pattern, the empty one.
  checkEq s!"{n} 5" (patternsFromReader "\n\na\n".toUTF8) (.ok #["", "", "a"])

/-- Feed `chunks` to a `PatternReader` one at a time, as short reads would arrive: the patterns
at the end, or the error and the number of chunks fed when it came (P12R.2d). -/
def feedAll (chunks : List ByteArray) : Except (String × Nat) (Array String) := Id.run do
  let mut st : PatternReader := {}
  let mut k := 0
  for c in chunks do
    k := k + 1
    match st.feed c with
    | .ok s => st := s
    | .error e => return .error (e, k)
  match st.finish with
  | .ok ps => return .ok ps
  | .error e => return .error (e, k)

/-- A bad line is reported by the read that completes it, not at the end; a line, a multibyte
character or a CRLF cut between reads is the same as one read; a last line needs no `\n`. -/
def split_reads : TestM Unit := do
  let n := "split_reads"
  -- `FF 0A` and then more: the error comes with chunk 1.
  checkEq s!"{n} early" (feedAll [bytes [0xFF, 0x0A], "later\n".toUTF8])
    (.error (s!"1: {invalidText 0 "\\xFF"}", 1))
  checkEq s!"{n} early line 3" (feedAll ["a\nb\n".toUTF8, bytes [0x63, 0xFF, 0x0D, 0x0A], "x".toUTF8])
    (.error (s!"3: {invalidText 1 "c\\xFF"}", 2))
  -- No `\n` yet: nothing is validated, so a bad byte waits for its line to end.
  checkEq s!"{n} waits" (feedAll [bytes [0x61, 0xFF], bytes [0x0A]])
    (.error (s!"1: {invalidText 1 "a\\xFF"}", 2))
  -- "é" (C3 A9) and "€" (E2 82 AC) cut anywhere, CRLF cut between `\r` and `\n`.
  checkEq s!"{n} multibyte" (feedAll [bytes [0xC3], bytes [0xA9, 0x0A, 0xE2], bytes [0x82], bytes [0xAC, 0x0A]])
    (.ok #["é", "€"])
  checkEq s!"{n} crlf" (feedAll ["foo\r".toUTF8, "\nbar\r".toUTF8, "\n".toUTF8]) (.ok #["foo", "bar"])
  checkEq s!"{n} blank" (feedAll ["\n".toUTF8, "\n".toUTF8, "a".toUTF8]) (.ok #["", "", "a"])
  checkEq s!"{n} final" (feedAll ["a\nb".toUTF8, "c".toUTF8]) (.ok #["a", "bc"])
  checkEq s!"{n} none" (feedAll []) (.ok #[])
  -- A truncated sequence at the end of the input is an error at finish.
  checkEq s!"{n} truncated" (feedAll [bytes [0x61, 0x0A, 0xE2], bytes [0x82]])
    (.error (s!"2: {invalidText 0 "\\xE2\\x82"}", 2))

def withTmp (body : String → TestM Unit) : TestM Unit := do
  let td ← IO.FS.createTempDir
  try body (← IO.FS.realPath td).toString finally IO.FS.removeDirAll td

/-- `patterns_from_path`: files, and the three prefixes of its errors. -/
def patterns_from_path : TestM Unit := do
  let n := "patterns_from_path"
  withTmp fun dir => do
    let p (name : String) := s!"{dir}/{name}"
    IO.FS.writeBinFile (p "ok") "foo\r\nbar\n\nlast".toUTF8
    IO.FS.writeBinFile (p "empty") .empty
    IO.FS.writeBinFile (p "bad") (bytes [0x6F, 0x6B, 0x0A, 0x62, 0x61, 0xFF, 0x64, 0x0A])
    IO.FS.createDir (p "dir")
    checkEq s!"{n} ok" (← patternsFromPath (p "ok")) (.ok #["foo", "bar", "", "last"])
    checkEq s!"{n} empty" (← patternsFromPath (p "empty")) (.ok #[])
    -- Decoding fails: `"{path}:{line}: {err}"`, no space after the path.
    checkEq s!"{n} bad" (← patternsFromPath (p "bad"))
      (.error s!"{p "bad"}:2: {invalidText 2 "ba\\xFFd"}")
    -- The file cannot be opened: `"{path}: {err}"`, a space after the path.
    match ← patternsFromPath (p "missing") with
    | .ok _ => fail s!"{n} missing" "expected an error"
    | .error e => check s!"{n} missing" (e.startsWith s!"{p "missing"}: ") e
    -- A directory opens but cannot be read: `"{path}:{err}"`.
    match ← patternsFromPath (p "dir") with
    | .ok _ => fail s!"{n} directory" "expected an error"
    | .error e =>
      check s!"{n} directory" (e.startsWith s!"{p "dir"}:" && !e.startsWith s!"{p "dir"}: ") e

/-- Run `act` with stdin replaced by `input`. -/
def withStdin (input : ByteArray) (act : IO α) : IO α := do
  let buf ← IO.mkRef ({ data := input } : IO.FS.Stream.Buffer)
  let old ← IO.setStdin (IO.FS.Stream.ofBuffer buf)
  -- `readStdin` reads descriptor 0 once `Core.main` has run in this process; it must read the
  -- replaced stream here.
  let raw ← Leangrep.Os.IO.stdinRaw.modifyGet fun r => (r, false)
  try act finally do discard <| IO.setStdin old; Leangrep.Os.IO.stdinRaw.set raw

/-- `patterns_from_stdin`: the same lines, and `"<stdin>:{err}"`. -/
def patterns_from_stdin : TestM Unit := do
  let n := "patterns_from_stdin"
  checkEq s!"{n} ok" (← withStdin "foo\r\nbar".toUTF8 patternsFromStdin) (.ok #["foo", "bar"])
  checkEq s!"{n} empty" (← withStdin .empty patternsFromStdin) (.ok #[])
  checkEq s!"{n} bad" (← withStdin (bytes [0x61, 0x0A, 0xFF]) patternsFromStdin)
    (.error s!"<stdin>:2: {invalidText 0 "\\xFF"}")
  -- More than one read's worth.
  let big := String.intercalate "\n" ((List.range 20000).map fun i => s!"pattern{i}")
  match ← withStdin big.toUTF8 patternsFromStdin with
  | .ok pats =>
    checkEq s!"{n} big size" pats.size 20000
    checkEq s!"{n} big last" pats.back? (some "pattern19999")
  | .error e => fail s!"{n} big" e

/-- The `-f` branch of `Patterns::from_low_args`. -/
def patterns_from_low_args : TestM Unit := do
  let n := "Patterns.fromLowArgs -f"
  let state : State := { isTerminalStdout := false, cwd := ".", readableStdin := pure false }
  let run (args : List String) (stdin : String := "") (state : State := state) :
      IO (Except String (Patterns × State × LowArgs)) :=
    match parseLowRaw args with
    | .error e => pure (.error s!"parse error: {e}")
    | .ok low => withStdin stdin.toUTF8 (Patterns.fromLowArgs state low).run
  withTmp fun dir => do
    let p (name : String) := s!"{dir}/{name}"
    IO.FS.writeFile (p "ab") "a\nb\n"
    IO.FS.writeFile (p "bc") "b\nc"
    IO.FS.writeBinFile (p "empty") .empty
    -- Command-line order, deduplicated across `-e` and `-f`.
    match ← run ["-e", "z", "-f", p "ab", "-e", "a", "-f", p "bc", "-e", "d", "x"] with
    | .ok (pats, st, l) =>
      checkEq s!"{n} order" pats.patterns #["z", "a", "b", "c", "d"]
      checkEq s!"{n} state" st.stdinConsumed false
      checkEq s!"{n} patterns taken" l.patterns.size 0
      checkEq s!"{n} positional kept" l.positional #["x"]
    | .error e => fail s!"{n} order" e
    -- `-f` alone: no positional argument is taken as a pattern.
    match ← run ["-f", p "ab", "x"] with
    | .ok (pats, _, l) =>
      checkEq s!"{n} alone" pats.patterns #["a", "b"]
      checkEq s!"{n} alone positional" l.positional #["x"]
    | .error e => fail s!"{n} alone" e
    -- An empty file is no pattern, and still not a reason to take the positional one.
    match ← run ["-f", p "empty", "x"] with
    | .ok (pats, _, l) =>
      checkEq s!"{n} empty" pats.patterns #[]
      checkEq s!"{n} empty positional" l.positional #["x"]
    | .error e => fail s!"{n} empty" e
    -- `-f -` reads stdin once and uses it up.
    match ← run ["-f", "-", "-e", "a", "-f", p "ab"] "q\na\n" with
    | .ok (pats, st, _) =>
      checkEq s!"{n} stdin" pats.patterns #["q", "a", "b"]
      checkEq s!"{n} stdin consumed" st.stdinConsumed true
    | .error e => fail s!"{n} stdin" e
    match ← run ["-f", "-", "-f", "-"] "q\n" with
    | .ok _ => fail s!"{n} stdin twice" "expected an error"
    | .error e =>
      checkEq s!"{n} stdin twice"
        e "error reading -f/--file from stdin: stdin has already been consumed"
    -- Already consumed before: the same error, with no read.
    match ← run ["-f", "-"] (state := { state with stdinConsumed := true }) with
    | .ok _ => fail s!"{n} stdin consumed" "expected an error"
    | .error e =>
      checkEq s!"{n} stdin consumed"
        e "error reading -f/--file from stdin: stdin has already been consumed"
    -- Errors of the reader come out as they are.
    match ← run ["-f", p "missing"] with
    | .ok _ => fail s!"{n} missing" "expected an error"
    | .error e => check s!"{n} missing" (e.startsWith s!"{p "missing"}: ") e
    -- Not a search: no patterns, nothing read (the file need not exist).
    match ← run ["--files", "-f", p "missing"] with
    | .ok (pats, _, _) => checkEq s!"{n} not a search" pats.patterns #[]
    | .error e => fail s!"{n} not a search" e

/-- P11.15c: `patterns_from_path` of a path that is not UTF-8 (an OS string), and of one with
U+10FFFF in it; the fixture of `Tests/Os.lean` holds `foo` and `astral` in them. -/
def patterns_from_path_os : TestM Unit := do
  let n := "patterns_from_path_os"
  Tests.Os.withFixture fun dir => do
    let p (name : String) := Tests.Os.at_ dir name
    checkEq s!"{n} foo\\xffbar" (← patternsFromPath (p Tests.Os.nameFoo)) (.ok #["foo"])
    checkEq s!"{n} U+10FFFF" (← patternsFromPath (p Tests.Os.nameAstral)) (.ok #["astral"])
    checkEq s!"{n} in d\\x80" (← patternsFromPath (p (Tests.Os.nameD ++ "/in"))) (.ok #["inner"])
    match ← patternsFromPath (p Tests.Os.nameMissing) with
    | .ok _ => fail s!"{n} missing" "expected an error"
    | .error e => check s!"{n} missing" (e.startsWith s!"{p Tests.Os.nameMissing}: ") e

def run : TestM Unit := do
  test_bytes
  lines_without_terminator
  invalid_line
  split_reads
  patterns_from_path
  patterns_from_path_os
  patterns_from_stdin
  patterns_from_low_args

end Tests.CliPattern
