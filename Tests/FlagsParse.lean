import Leangrep.Core.Flags.Parse
import Leangrep.Core.Logger
import Leangrep.Core.Main
import Tests.Harness

/-!
Suite `flags-parse` (PLAN.md P11.12): the flag-name suggestions of `core/flags/parse.rs`
(`suggest`, `find_similar_names`, `jaccard_index`, `ngrams`) and the logger of
`core/logger.rs`. Rust has no tests of these. The suggestion lists are what rg 15.2.0
printed for each name (PLAN.md P11.12, D-027), so a flag added to or missing from `Defs.lean`
shows up here.

The logger's level is a global (`Logger.maxLevelRef`): every test that sets it puts it back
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
    (Logger.format .debug "rg::flags::config" "crates/core/flags/config.rs" 19 "a message")
    "DEBUG|rg::flags::config|crates/core/flags/config.rs:19: a message"
  checkEq "format trace"
    (Logger.format .trace "rg::search" "crates/core/search.rs" 255 "h: binary detection: x")
    "TRACE|rg::search|crates/core/search.rs:255: h: binary detection: x"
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

/-- The lines `--debug` and `--trace` write for a search of one file, through `Core.main`
(`--no-config`, so the environment's `RIPGREP_CONFIG_PATH` does not matter): rg's text,
targets, files and line numbers (compared with rg 15.2.0 by hand, session 104; difftest compares
only whether stderr is empty). Only the `core` crate's lines are logged (D-027). -/
def test_log_lines : TestM Unit := do
  let (h, path) ← IO.FS.createTempFile
  h.putStr "hello\nworld\n"
  h.flush
  let p := path.toString
  let cwd := (← IO.currentDir).toString
  let line (level target file : String) (n : Nat) (msg : String) : String :=
    s!"rg: {level}|rg::{target}|crates/core/{file}:{n}: {msg}\n"
  let common :=
    line "DEBUG" "flags::parse" "flags/parse.rs" 89
      "not reading config files because --no-config is present"
    ++ line "DEBUG" "flags::hiargs" "flags/hiargs.rs" 954 s!"read CWD from environment: {cwd}"
    ++ line "DEBUG" "flags::hiargs" "flags/hiargs.rs" 1092 "number of paths given to search: 1"
    ++ line "DEBUG" "flags::hiargs" "flags/hiargs.rs" 1103 "is_one_file? true"
    ++ line "DEBUG" "flags::hiargs" "flags/hiargs.rs" 175 "using 1 thread(s)"
  let (code, out, err) ← capture ["--debug", "--no-config", "hello", p]
  checkEq "--debug exit" code 0
  checkEq "--debug stdout" out "hello\n"
  checkEq "--debug stderr" err common
  let (code, out, err) ← capture ["--trace", "--no-config", "hello", p]
  checkEq "--trace exit" code 0
  checkEq "--trace stdout" out "hello\n"
  checkEq "--trace stderr" err
    (common ++ line "TRACE" "search" "search.rs" 255
      s!"{p}: binary detection: BinaryDetection(Convert(0))")
  -- `--debug` after `--trace` lowers the level: no trace line.
  let (_, _, err) ← capture ["--trace", "--debug", "--no-config", "hello", p]
  checkEq "--trace --debug stderr" err common
  -- Without either flag nothing is logged. `--no-messages` does not hide the log.
  let (_, _, err) ← capture ["--no-config", "hello", p]
  checkEq "no flag stderr" err ""
  let (_, _, err) ← capture ["--debug", "--no-messages", "--no-config", "hello", p]
  checkEq "--debug --no-messages stderr" err common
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
  check "--debug -m x stderr" (err.startsWith "rg: " && (err.splitOn "DEBUG").length == 1) err
  -- An unrecognised flag: the error with the suggestion, exit 2.
  let (code, _, err) ← capture ["--colour", "hello", p]
  checkEq "--colour exit" code 2
  checkEq "--colour stderr" err
    "rg: unrecognized flag --colour\n\nsimilar flags that are available: --color\n"
  IO.FS.removeFile path
  -- Put the level back: `main` set it from the last line it parsed.
  Logger.setMaxLevel .warn

def run : TestM Unit := do
  test_ngrams
  test_jaccard_index
  test_find_similar_names
  test_suggest
  test_unrecognized
  test_logger_format
  test_logger_level
  test_log_lines

end Tests.FlagsParse
