import CODE.Leangrep.Core.Flags.Parse
import CODE.Leangrep.Core.Logger
import CODE.Leangrep.Core.Main
import Tests.Harness

/-!
Suite `flags-parse` (PLAN.md P11.12): the flag-name suggestions of `core/flags/parse.rs`
(`suggest`, `find_similar_names`, `jaccard_index`, `ngrams`) and the logger of
`core/logger.rs`. Rust has no tests of these. The suggestion lists are what rg 15.2.0
printed for each name (PLAN.md P11.12, D-027), so a flag added to or missing from `Defs.lean`
shows up here.

The logger's level is a global (`Log.maxLevelRef`): every test that sets it puts it back
to `warn`, so no later suite logs to stderr.
-/
namespace Tests.FlagsParse
open Tests
open Leangrep.Core
open Leangrep.Core.Flags

/-- A name's 3-gram as the number `ngrams` uses. -/
def gram (s : String) : Nat :=
  let b := s.toUTF8
  b[0]!.toNat * 65536 + b[1]!.toNat * 256 + b[2]!.toNat

/-- The 3-grams of a name, sorted. -/
def grams (name : String) : List Nat := (ngrams name).toList.mergeSort

/-- `ngrams`: names of 0, 1, 2 and 3 bytes, longer names, repeats and bytes above 0x7F. -/
def test_ngrams : TestM Unit := do
  -- Fewer than three bytes: one 3-gram, padded with `!`.
  checkEq "ngrams 0 bytes" (grams "") [gram "!!!"]
  checkEq "ngrams 1 byte" (grams "a") [gram "a!!"]
  checkEq "ngrams 2 bytes" (grams "ab") [gram "ab!"]
  -- Three bytes: the name itself.
  checkEq "ngrams 3 bytes" (grams "abc") [gram "abc"]
  checkEq "ngrams 4 bytes" (grams "abcd") [gram "abc", gram "bcd"]
  -- It is a set: a repeated 3-gram counts once.
  checkEq "ngrams repeats" (ngrams "aaaaa").size 1
  checkEq "ngrams size" (ngrams "no-ignore").size 7
  -- Rust works on bytes: "é" is the two bytes C3 A9, so it is a name of 2 bytes.
  checkEq "ngrams non-ASCII 2 bytes" (grams "é") [0xC3 * 65536 + 0xA9 * 256 + 0x21]
  checkEq "ngrams non-ASCII 3 bytes" (ngrams "éa").size 1
  -- The padding `!` is a different byte from every one a name has.
  check "ngrams pad differs" (grams "a" != grams "a-")

/-- `jaccard_index` and the threshold: 2 of 5 is similar, just under it is not. -/
def test_jaccard_index : TestM Unit := do
  let a := ngrams "abcd"      -- {abc, bcd}
  let b := ngrams "abcdefg"   -- {abc, bcd, cde, def, efg}
  let c := ngrams "abcdefgh"  -- the same and {fgh}
  checkEq "jaccard 2 of 5" (jaccardIndex a b) (2, 5)
  check "similar at 2 of 5" (similarEnough (jaccardIndex a b))
  checkEq "jaccard symmetric" (jaccardIndex b a) (2, 5)
  checkEq "jaccard 2 of 6" (jaccardIndex a c) (2, 6)
  check "not similar just under" (!similarEnough (jaccardIndex a c))
  checkEq "jaccard same" (jaccardIndex a a) (2, 2)
  check "similar when equal" (similarEnough (jaccardIndex a a))
  checkEq "jaccard disjoint" (jaccardIndex (ngrams "abcd") (ngrams "wxyz")) (0, 4)
  check "not similar when disjoint" (!similarEnough (jaccardIndex (ngrams "abcd") (ngrams "wxyz")))
  -- The comparison on its own: 0.4 is 2/5 and decides the same as Rust's `f64` quotient.
  check "2/5" (similarEnough (2, 5))
  check "4/10" (similarEnough (4, 10))
  check "4/11" (!similarEnough (4, 11))
  check "3/7" (similarEnough (3, 7))
  check "3/8" (!similarEnough (3, 8))
  check "1/2" (similarEnough (1, 2))
  check "1/3" (!similarEnough (1, 3))
  check "0/1" (!similarEnough (0, 1))

/-- Every name rg 15.2.0 gave suggestions for (PLAN.md P11.12), exactly as it printed them. -/
def similarCases : List (String × List String) := [
  ("colour", ["color"]),
  ("no-ignor", ["no-ignore", "ignore", "no-ignore-dot", "no-ignore-exclude", "no-ignore-files",
    "no-ignore-global", "no-ignore-parent", "no-ignore-vcs"]),
  ("sortt", ["sort", "sortr"]),
  ("null-dat", ["null-data"]),
  ("hidde", ["hidden", "no-hidden"]),
  ("type-ad", ["type", "type-add"]),
  ("context-sep", ["context", "context-separator", "no-context-separator",
    "field-context-separator"]),
  ("no-file-name", ["no-filename"]),
  -- No suggestion.
  ("debgu", []), ("fles", []), ("ab", []), ("zzzzzz", []), ("line", [])]

def test_find_similar_names : TestM Unit := do
  for (name, expected) in similarCases do
    checkEq s!"findSimilarNames {name}" (findSimilarNames name).toList expected

def test_suggest : TestM Unit := do
  for (name, expected) in similarCases do
    let text := if expected.isEmpty then none else
      some s!"similar flags that are available: {", ".intercalate (expected.map (s!"--{·}"))}"
    checkEq s!"suggest {name}" (suggest name) text
  -- The edge cases of `ngrams`: an empty name matches nothing, a one-byte name nothing either.
  checkEq "suggest empty" (suggest "") none
  checkEq "suggest one byte" (suggest "q") none

/-- The error of an unrecognised long flag: with the suggestion after an empty line, and none
for a flag of no near name; an unrecognised short flag has none. -/
def test_unrecognized : TestM Unit := do
  let err (args : List String) : Option String :=
    match parseLowRaw args with
    | .ok _ => none
    | .error e => some e
  checkEq "unrecognized colour" (err ["--colour"])
    (some "unrecognized flag --colour\n\nsimilar flags that are available: --color")
  checkEq "unrecognized no-file-name" (err ["--no-file-name"])
    (some "unrecognized flag --no-file-name\n\nsimilar flags that are available: --no-filename")
  checkEq "unrecognized zzzzzz" (err ["--zzzzzz"]) (some "unrecognized flag --zzzzzz")
  checkEq "unrecognized short" (err ["-@"]) (some "unrecognized flag -@")
  -- `--x` and `--i` are short flags: the map holds both kinds of name, so they are known.
  match parseLowRaw ["--x"], parseLowRaw ["-x"] with
  | .ok a, .ok b => checkEq "--x is -x" a.boundary b.boundary
  | _, _ => fail "--x is -x" "expected both to parse"
  match parseLowRaw ["--i"], parseLowRaw ["-i"] with
  | .ok a, .ok b => checkEq "--i is -i" a.case b.case
  | _, _ => fail "--i is -i" "expected both to parse"

/-- `Logger.format`: `"{LEVEL}|{target}|{file}:{line}: {msg}"`, for both levels. -/
def test_logger_format : TestM Unit := do
  checkEq "format debug"
    (Logger.format .debug "Leangrep.Core.Flags.Config" "SRC/LEAN/CODE/Leangrep/Core/Flags/Config.lean" 59 "a message")
    "DEBUG|Leangrep.Core.Flags.Config|SRC/LEAN/CODE/Leangrep/Core/Flags/Config.lean:59: a message"
  checkEq "format trace"
    (Logger.format .trace "Leangrep.Core.Search" "SRC/LEAN/CODE/Leangrep/Core/Search.lean" 284 "h: binary detection: x")
    "TRACE|Leangrep.Core.Search|SRC/LEAN/CODE/Leangrep/Core/Search.lean:284: h: binary detection: x"
  -- The message is written as given, whatever it holds.
  checkEq "format multi-line"
    (Logger.format .debug "t" "f.rs" 1 "a\nb: c|d")
    "DEBUG|t|f.rs:1: a\nb: c|d"
  -- `{:?}` of strings, as the configuration's arguments are logged.
  checkEq "debugStr" (Logger.debugStr "a\"b\\c\nd\te\x01") "\"a\\\"b\\\\c\\nd\\te\\u{1}\""
  checkEq "debugStrs" (Logger.debugStrs #["--foo", "x y"]) "[\"--foo\", \"x y\"]"
  checkEq "debugStrs empty" (Logger.debugStrs #[]) "[]"

/-- The level: `warn` logs nothing, `debug` the debug lines, `trace` both; `setLogLevels` sets it
from `logging`. Puts the level and the message flags back as it found them. -/
def test_logger_level : TestM Unit := do
  let before ← Logger.maxLevel
  let msgs ← Messages.messages
  let ignoreMsgs ← Messages.ignoreMessages
  Logger.setMaxLevel .warn
  check "warn: no debug" (!(← Logger.enabled .debug))
  check "warn: no trace" (!(← Logger.enabled .trace))
  Logger.setMaxLevel .debug
  check "debug: debug" (← Logger.enabled .debug)
  check "debug: no trace" (!(← Logger.enabled .trace))
  Logger.setMaxLevel .trace
  check "trace: debug" (← Logger.enabled .debug)
  check "trace: trace" (← Logger.enabled .trace)
  -- `set_log_levels`: `None` is `Warn`, and the last flag wins.
  let level (args : List String) : IO (Option Logger.Level) := do
    match parseLowRaw args with
    | .ok low =>
      setLogLevels low
      return some (← Logger.maxLevel)
    | .error _ => return none
  checkEq "setLogLevels none" (← level []) (some .warn)
  checkEq "setLogLevels --debug" (← level ["--debug"]) (some .debug)
  checkEq "setLogLevels --trace" (← level ["--trace"]) (some .trace)
  checkEq "setLogLevels --trace --debug" (← level ["--trace", "--debug"]) (some .debug)
  checkEq "setLogLevels --debug --trace" (← level ["--debug", "--trace"]) (some .trace)
  -- Logging does not depend on `--no-messages`.
  checkEq "setLogLevels --no-messages --debug" (← level ["--no-messages", "--debug"]) (some .debug)
  Logger.setMaxLevel before
  Messages.setMessages msgs
  Messages.setIgnoreMessages ignoreMsgs

/-- Run `Core.main argv` with stdout and stderr captured: exit code, stdout, stderr. -/
def capture (argv : List String) : IO (UInt32 × String × String) := do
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

/-- A log record's line number replaced by `N` (`….lean:260:` becomes `….lean:N:`).
`scripts/lint.sh` checks that every log call names its own line (A-94), so these tests do not
pin the numbers and an edit above a call does not break them. -/
def unpin (s : String) : String :=
  "\n".intercalate <| (s.splitOn "\n").map fun l =>
    match l.splitOn ".lean:" with
    | [a, b] => a ++ ".lean:N" ++ String.ofList (b.toList.dropWhile Char.isDigit)
    | _ => l

/-- A log record as leangrep prints it: the level, the Lean module that logs and its file
(`Core.Flags.Parse` gives `Leangrep.Core.Flags.Parse|SRC/LEAN/CODE/Leangrep/Core/Flags/Parse.lean`),
the line as `N` (`unpin`), then the message. -/
def logLine (level mod msg : String) : String :=
  s!"leangrep: {level}|Leangrep.{mod}|SRC/LEAN/CODE/Leangrep/{mod.replace "." "/"}.lean:N: {msg}"

/-- The lines `--debug` and `--trace` write for a search of one file, through `Core.main`
(`--no-config`, so the environment's `RIPGREP_CONFIG_PATH` does not matter). The messages and
the `LEVEL|target|file:line: msg` format are rg's (compared with rg 15.2.0 by hand, session 104);
the target, file and line name the Lean code that logs (A-94). difftest compares only whether
stderr is empty. Only the `core` crate's lines are logged (D-027). -/
def test_log_lines : TestM Unit := do
  let (h, path) ← IO.FS.createTempFile
  h.putStr "hello\nworld\n"
  h.flush
  let p := path.toString
  let cwd := (← IO.currentDir).toString
  let line (level mod msg : String) : String := logLine level mod msg ++ "\n"
  let common :=
    line "DEBUG" "Core.Flags.Parse" "not reading config files because --no-config is present"
    ++ line "DEBUG" "Core.Flags.HiArgs" s!"read CWD from environment: {cwd}"
    ++ line "DEBUG" "Core.Flags.HiArgs" "number of paths given to search: 1"
    ++ line "DEBUG" "Core.Flags.HiArgs" "is_one_file? true"
    ++ line "DEBUG" "Core.Flags.HiArgs" "using 1 thread(s)"
  -- `--no-ignore-global`: the global excludes file, if the machine has one, would add its
  -- `gitignore.rs:409` line (P11.18).
  let (code, out, err) ← capture ["--debug", "--no-config", "--no-ignore-global", "hello", p]
  checkEq "--debug exit" code 0
  checkEq "--debug stdout" out "hello\n"
  checkEq "--debug stderr" (unpin err) common
  let (code, out, err) ← capture ["--trace", "--no-config", "--no-ignore-global", "hello", p]
  checkEq "--trace exit" code 0
  checkEq "--trace stdout" out "hello\n"
  checkEq "--trace stderr" (unpin err)
    (common ++ line "TRACE" "Core.Search" s!"{p}: binary detection: BinaryDetection(Convert(0))"
    ++ line "TRACE" "Searcher.IO" s!"Some({Logger.debugStr p}): searching using generic reader")
  -- `--debug` after `--trace` lowers the level: no trace line.
  let (_, _, err) ← capture ["--trace", "--debug", "--no-config", "--no-ignore-global", "hello", p]
  checkEq "--trace --debug stderr" (unpin err) common
  -- Without either flag nothing is logged. `--no-messages` does not hide the log.
  let (_, _, err) ← capture ["--no-config", "hello", p]
  checkEq "no flag stderr" err ""
  let (_, _, err) ← capture ["--debug", "--no-messages", "--no-config", "--no-ignore-global", "hello", p]
  checkEq "--debug --no-messages stderr" (unpin err) common
  -- A special mode returns before anything is logged.
  for argv in [["--debug", "--version"], ["--debug", "-h"], ["--debug", "--help"],
      ["--trace", "-V"]] do
    let (code, _, err) ← capture argv
    checkEq s!"{argv} exit" code 0
    checkEq s!"{argv} stderr" err ""
  -- A parse error comes before `set_log_levels`: only the error is written.
  let (code, out, err) ← capture ["--debug", "-m", "x"]
  checkEq "--debug -m x exit" code 2
  checkEq "--debug -m x stdout" out ""
  check "--debug -m x stderr" (err.startsWith "leangrep: " && (err.splitOn "DEBUG").length == 1) err
  -- An unrecognised flag: the error with the suggestion, exit 2.
  let (code, _, err) ← capture ["--colour", "hello", p]
  checkEq "--colour exit" code 2
  checkEq "--colour stderr" err
    "leangrep: unrecognized flag --colour\n\nsimilar flags that are available: --color\n"
  IO.FS.removeFile path
  -- Put the level back: `main` set it from the last line it parsed.
  Logger.setMaxLevel .warn

/-- The log lines of the crates below `core` (P11.18: the walker, the gitignore reader, the
searcher), through `Core.main` with the fixture directory as the current directory: what rg
15.2.0 printed for the same arguments and files (session 132, with `-j1 --no-mmap` added),
keeping only the lines of the ported targets. rg also logs globset, grep-regex, `dir.rs`,
`hiargs.rs:1278`/`:1288` and the pure searcher's lines (`mod.rs:762`, `core.rs:67`), which the
port does not (D-027). `./` is given as the path so that stdin is not looked at;
`--no-ignore-global` and `--no-ignore-parent` keep the machine's ignore files out. -/
def test_facade_log_lines : TestM Unit := do
  let td ← IO.FS.createTempDir
  let write (rel contents : String) : IO Unit := IO.FS.writeFile (td / rel) contents
  IO.FS.createDirAll (td / ".hid")
  IO.FS.createDirAll (td / "sub")
  write "a.txt" "hit\n"
  write "big.txt" "hit\nhit\n"
  write "x.log" "hit\n"
  write "keep.log" "hit\n"
  write "m.rs" "hit\n"
  write ".hid/f" "hit\n"
  write ".ignore" "*.log\n!keep.log\n[z-a]\n"
  write "sub/.ignore" "sub/\n"
  write "sub/s.txt" "hit\n"
  let cwd ← IO.currentDir
  IO.Process.setCurrentDir td
  let run (args : List String) : IO String := do
    let (_, _, err) ← capture (["--no-config", "--no-ignore-global", "--no-ignore-parent", "--sort", "path"] ++ args)
    let keep (l : String) :=
      ["|Leangrep.Cli|", "|Leangrep.Ignore.", "|Leangrep.Searcher."].any fun t => (l.splitOn t).length > 1
    return unpin ("\n".intercalate ((err.splitOn "\n").filter keep))
  let walk (what path m : String) : String :=
    logLine "DEBUG" "Ignore.IO.Walk" s!"{what} ./{path}: {m}"
  let ign (path m : String) := walk "ignoring" path s!"Ignore(IgnoreMatch({m}))"
  let wl (path m : String) := walk "whitelisting" path s!"Whitelist(IgnoreMatch({m}))"
  let opened (path : String) :=
    logLine "DEBUG" "Ignore.IO.Dir" s!"opened gitignore file: ./{path}"
  let gi (orig act : String) (wl : Bool) :=
    s!"Gitignore(Glob \{ from: Some(\"./.ignore\"), original: \"{orig}\", actual: \"{act}\", \
      is_whitelist: {wl}, is_only_dir: false })"
  let xlog := ign "x.log" (gi "*.log" "**/*.log" false)
  try
    -- An ignored file, a whitelisted one, hidden ones, a file over `--max-filesize`, and an
    -- ignore file with an invalid glob (still opened and logged).
    checkEq "--max-filesize" (← run ["--debug", "--max-filesize", "5", "hit", "./"]) <| "\n".intercalate [
      opened ".ignore",
      ign ".hid" "Hidden",
      ign ".ignore" "Hidden",
      logLine "DEBUG" "Ignore.IO.Walk" "ignoring ./big.txt: 8 bytes",
      wl "keep.log" (gi "!keep.log" "**/keep.log" true),
      opened "sub/.ignore",
      ign "sub/.ignore" "Hidden",
      xlog]
    -- File types: a match, and the unmatched entries a selection ignores.
    let un := "Types(Glob(UnmatchedIgnore))"
    checkEq "-trust" (← run ["--debug", "-trust", "hit", "./"]) <| "\n".intercalate [
      opened ".ignore",
      ign ".hid" "Hidden", ign ".ignore" un, ign "a.txt" un, ign "big.txt" un,
      ign "keep.log" un,
      wl "m.rs" "Types(Glob(Matched { def: FileTypeDef { name: \"rust\", globs: [\"*.rs\"] } }))",
      opened "sub/.ignore",
      ign "sub/.ignore" un, ign "sub/s.txt" un, xlog]
    -- Overrides: a match, a negated match, and the unmatched entries.
    let un := "Override(Glob(UnmatchedIgnore))"
    let ov (orig act : String) (wl : Bool) :=
      s!"Override(Glob(Matched(Glob \{ from: None, original: \"{orig}\", actual: \"{act}\", \
        is_whitelist: {wl}, is_only_dir: false })))"
    checkEq "-g" (← run ["--debug", "-g", "m.rs", "-g", "!a.txt", "hit", "./"]) <| "\n".intercalate [
      opened ".ignore",
      ign ".hid" "Hidden", ign ".ignore" un, ign "a.txt" (ov "!a.txt" "**/a.txt" true),
      ign "big.txt" un, ign "keep.log" un, wl "m.rs" (ov "m.rs" "**/m.rs" false),
      opened "sub/.ignore",
      ign "sub/.ignore" un, ign "sub/s.txt" un, ign "x.log" un]
    -- The searcher: a file read by the generic reader, and a multi-line search.
    let mod (msg : String) := logLine "TRACE" "Searcher.IO" s!"Some(\"a.txt\"): {msg}"
    checkEq "--trace a.txt" (← run ["--trace", "hit", "a.txt"])
      (mod "searching using generic reader")
    checkEq "--trace -U a.txt" (← run ["--trace", "-U", "hit\\n", "a.txt"]) <| "\n".intercalate [
      mod "reading entire file on to heap for multiline",
      mod "searching via multiline strategy"]
    -- `--trace` only: `--debug` shows no searcher line.
    checkEq "--debug a.txt" (← run ["--debug", "hit", "a.txt"]) ""
  finally
    IO.Process.setCurrentDir cwd
    IO.FS.removeDirAll td
    Logger.setMaxLevel .warn

/-- `is_readable_stdin`'s line (`cli/src/lib.rs:209`) for a pipe and for `/dev/null`: rg 15.2.0's
message (session 132), with the target and file of the Lean code that logs (A-94). The test driver
runs itself with `LEANGREP_TEST_STDIN_LOG` set (`Tests/Main.lean`), which only calls
`Cli.isReadableStdin` at `--debug`. A regular file, a closed stdin and a terminal (no line) were
compared with rg by hand (PROGRESS.md session 132). -/
def test_stdin_log_line : TestM Unit := do
  let line (fifo : Bool) :=
    logLine "DEBUG" "Cli" s!"for heuristic stdin detection on Unix, \
      found that is_file=false, is_fifo={fifo} and is_socket=false, and thus concluded that \
      is_stdin_readable={fifo}" ++ "\n"
  for (name, stdin, fifo) in [("pipe", IO.Process.Stdio.piped, true), ("/dev/null", .null, false)] do
    let child ← IO.Process.spawn {
      cmd := (← IO.appPath).toString, stdin, stderr := .piped,
      env := #[("LEANGREP_TEST_STDIN_LOG", some "1")] }
    let (_, child) ← child.takeStdin
    let err ← child.stderr.readToEnd
    let code ← child.wait
    checkEq s!"{name} exit" code 0
    checkEq s!"{name} stderr" (unpin err) (line fifo)

/-- Error texts as rg 15.2.0 prints them, `leangrep: ` in place of `rg: ` and never naming rg
(A-94; compared with rg by hand, session 493): no pattern, a file that does not exist (Rust's
`io::Error` text, one line), and a regex that does not parse (the pattern with a `^` under the
error, then the message). -/
def test_error_texts : TestM Unit := do
  let (code, _, err) ← capture []
  checkEq "no pattern exit" code 2
  checkEq "no pattern stderr" err "leangrep: leangrep requires at least one pattern to execute a search\n"
  let missing := "/nonexistent-leangrep-test/x.txt"
  -- The error sets the process-wide `errored`; clear it so later runs in this process exit 0.
  let (code, _, err) ← try capture ["--no-config", "x", missing] finally Messages.erroredRef.set false
  checkEq "missing file exit" code 2
  checkEq "missing file stderr" err
    s!"leangrep: {missing}: IO error for operation on {missing}: No such file or directory (os error 2)\n"
  let (code, _, err) ← capture ["--no-config", "(a|b", "/dev/null"]
  checkEq "regex error exit" code 2
  checkEq "regex error stderr" err "leangrep: regex parse error:\n    (?:(a|b)\n    ^\nerror: unclosed group\n"

def run : TestM Unit := do
  test_error_texts
  test_ngrams
  test_jaccard_index
  test_find_similar_names
  test_suggest
  test_unrecognized
  test_logger_format
  test_logger_level
  test_log_lines
  test_facade_log_lines
  test_stdin_log_line

end Tests.FlagsParse
