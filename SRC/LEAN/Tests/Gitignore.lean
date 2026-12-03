import CODE.Leangrep.Ignore.Gitignore
import Tests.Harness
import Tests.Glob

/-!
Suite `gitignore`: the tests of `ignore/src/gitignore.rs` (`ignored!`, `not_ignored!`,
`regression_106`, `case_insensitive`), `ignore/tests/gitignore_matched_path_or_any_parents_tests.rs`
and `ignore/tests/gitignore_skip_bom.rs`, with Rust's names. The two gitignore files of
`ignore/tests/` are copied to `testdata/ignore/`.

`test_path_should_be_under_root` expects a panic, which a Lean test cannot catch: it checks
`stripUnderRoot`, the condition the panic tests, with Rust's message.
`parse_excludes_file1` to `5` belong to P8.4.

P13.15 (`precedenceTests`): `Gitignore.matchedStripped` against `lastRule`, the rule selection of
`LeangrepProofs/Ignore/Gitignore.lean` with the glob set taken out, where `M i` is the glob
semantics of `Tests/Glob.lean` (`globMatchesB`) for rule `i`'s glob.
-/
namespace Tests.Gitignore
open Tests
open Leangrep.Ignore

def ROOT : String := "/home/foobar/rust/rg"

/-- `gi_from_str`. -/
def giFromStr (root gi : String) : Except String Gitignore := do
  let b ← (GitignoreBuilder.new root |>.addStr none gi).mapError toString
  (b.build).mapError toString

def matchCase (name root gi path : String) (isDir expected : Bool) : TestM Unit :=
  match giFromStr root gi with
  | .error e => fail name s!"unexpected error: {e}"
  | .ok g => checkEq name (g.matched path isDir).isIgnore expected

/-- `ignored!`. -/
def ignored (name root gi path : String) (isDir : Bool) : TestM Unit :=
  matchCase name root gi path isDir true

/-- `not_ignored!`. -/
def notIgnored (name root gi path : String) (isDir : Bool) : TestM Unit :=
  matchCase name root gi path isDir false

def macroCases : TestM Unit := do
  ignored "ig1" ROOT "months" "months" false
  ignored "ig2" ROOT "*.lock" "Cargo.lock" false
  ignored "ig3" ROOT "*.rs" "src/main.rs" false
  ignored "ig4" ROOT "src/*.rs" "src/main.rs" false
  ignored "ig5" ROOT "/*.c" "cat-file.c" false
  ignored "ig6" ROOT "/src/*.rs" "src/main.rs" false
  ignored "ig7" ROOT "!src/main.rs\n*.rs" "src/main.rs" false
  ignored "ig8" ROOT "foo/" "foo" true
  ignored "ig9" ROOT "**/foo" "foo" false
  ignored "ig10" ROOT "**/foo" "src/foo" false
  ignored "ig11" ROOT "**/foo/**" "src/foo/bar" false
  ignored "ig12" ROOT "**/foo/**" "wat/src/foo/bar/baz" false
  ignored "ig13" ROOT "**/foo/bar" "foo/bar" false
  ignored "ig14" ROOT "**/foo/bar" "src/foo/bar" false
  ignored "ig15" ROOT "abc/**" "abc/x" false
  ignored "ig16" ROOT "abc/**" "abc/x/y" false
  ignored "ig17" ROOT "abc/**" "abc/x/y/z" false
  ignored "ig18" ROOT "a/**/b" "a/b" false
  ignored "ig19" ROOT "a/**/b" "a/x/b" false
  ignored "ig20" ROOT "a/**/b" "a/x/y/b" false
  ignored "ig21" ROOT "\\!xy" "!xy" false
  ignored "ig22" ROOT "\\#foo" "#foo" false
  ignored "ig23" ROOT "foo" "./foo" false
  ignored "ig24" ROOT "target" "grep/target" false
  ignored "ig25" ROOT "Cargo.lock" "./tabwriter-bin/Cargo.lock" false
  ignored "ig26" ROOT "/foo/bar/baz" "./foo/bar/baz" false
  ignored "ig27" ROOT "foo/" "xyz/foo" true
  ignored "ig28" "./src" "/llvm/" "./src/llvm" true
  ignored "ig29" ROOT "node_modules/ " "node_modules" true
  ignored "ig30" ROOT "**/" "foo/bar" true
  ignored "ig31" ROOT "path1/*" "path1/foo" false
  ignored "ig32" ROOT ".a/b" ".a/b" false
  ignored "ig33" "./" ".a/b" ".a/b" false
  ignored "ig34" "." ".a/b" ".a/b" false
  ignored "ig35" "./." ".a/b" ".a/b" false
  ignored "ig36" "././" ".a/b" ".a/b" false
  ignored "ig37" "././." ".a/b" ".a/b" false
  ignored "ig38" ROOT "\\[" "[" false
  ignored "ig39" ROOT "\\?" "?" false
  ignored "ig40" ROOT "\\*" "*" false
  ignored "ig41" ROOT "\\a" "a" false
  ignored "ig42" ROOT "s*.rs" "sfoo.rs" false
  ignored "ig43" ROOT "**" "foo.rs" false
  ignored "ig44" ROOT "**/**/*" "a/foo.rs" false
  notIgnored "ignot1" ROOT "amonths" "months" false
  notIgnored "ignot2" ROOT "monthsa" "months" false
  notIgnored "ignot3" ROOT "/src/*.rs" "src/grep/src/main.rs" false
  notIgnored "ignot4" ROOT "/*.c" "mozilla-sha1/sha1.c" false
  notIgnored "ignot5" ROOT "/src/*.rs" "src/grep/src/main.rs" false
  notIgnored "ignot6" ROOT "*.rs\n!src/main.rs" "src/main.rs" false
  notIgnored "ignot7" ROOT "foo/" "foo" false
  notIgnored "ignot8" ROOT "**/foo/**" "wat/src/afoo/bar/baz" false
  notIgnored "ignot9" ROOT "**/foo/**" "wat/src/fooa/bar/baz" false
  notIgnored "ignot10" ROOT "**/foo/bar" "foo/src/bar" false
  notIgnored "ignot11" ROOT "#foo" "#foo" false
  notIgnored "ignot12" ROOT "\n\n\n" "foo" false
  notIgnored "ignot13" ROOT "foo/**" "foo" true
  notIgnored "ignot14" "./third_party/protobuf" "m4/ltoptions.m4" "./third_party/protobuf/csharp/src/packages/repositories.config" false
  notIgnored "ignot15" ROOT "!/bar" "foo/bar" false
  notIgnored "ignot16" ROOT "*\n!**/" "foo" true
  notIgnored "ignot17" ROOT "src/*.rs" "src/grep/src/main.rs" false
  notIgnored "ignot18" ROOT "path1/*" "path2/path1/foo" false
  notIgnored "ignot19" ROOT "s*.rs" "src/foo.rs" false
  ignored "cs1" ROOT "*.html" "foo.html" false
  notIgnored "cs2" ROOT "*.html" "foo.HTML" false
  notIgnored "cs3" ROOT "*.html" "foo.htm" false
  notIgnored "cs4" ROOT "*.html" "foo.HTM" false

def regression106 : TestM Unit :=
  match giFromStr "/" " " with
  | .ok g => checkEq "regression_106" g.len 0
  | .error e => fail "regression_106" e

def caseInsensitive : TestM Unit := do
  match (GitignoreBuilder.new ROOT |>.caseInsensitive true |>.addStr none "*.html") >>= (·.build) with
  | .error e => fail "case_insensitive" (toString e)
  | .ok gi =>
    checkEq "case_insensitive" (#["foo.html", "foo.HTML", "foo.htm", "foo.HTM"].map
      fun p => (gi.matched p false).isIgnore) #[true, true, false, false]

/-- `get_gitignore`: the builder over the copied test file, which must add without error. -/
def getGitignore (file : String) : IO (Except String Gitignore) := do
  let contents ← IO.FS.readBinFile ("testdata/ignore/" ++ file)
  let (b, err) := GitignoreBuilder.new "ROOT" |>.add file contents
  if let some e := err then return .error s!"failed to open gitignore file: {e}"
  return b.build.mapError toString

inductive Kind where | ignore | none

def parentsFile := "gitignore_matched_path_or_any_parents_tests.gitignore"

/-- One `assert!(m(path, is_dir).is_ignore())` or `.is_none()`. -/
def parentsCase (name path : String) (isDir : Bool) (k : Kind) : TestM Unit := do
  match ← getGitignore parentsFile with
  | .error e => fail name e
  | .ok gi =>
    let m := gi.matchedPathOrAnyParents path isDir
    let ok := match k with | .ignore => m.isIgnore | .none => m.isNone
    check s!"{name}: {path}" ok s!"got {repr m}"

def t_files_in_root : TestM Unit := do
  parentsCase "test_files_in_root" "ROOT/file_root_00" false .ignore
  parentsCase "test_files_in_root" "ROOT/file_root_01" false .none
  parentsCase "test_files_in_root" "ROOT/file_root_02" false .none
  parentsCase "test_files_in_root" "ROOT/file_root_03" false .none
  parentsCase "test_files_in_root" "ROOT/file_root_10" false .ignore
  parentsCase "test_files_in_root" "ROOT/file_root_11" false .none
  parentsCase "test_files_in_root" "ROOT/file_root_12" false .none
  parentsCase "test_files_in_root" "ROOT/file_root_13" false .none
  parentsCase "test_files_in_root" "ROOT/file_root_20" false .none
  parentsCase "test_files_in_root" "ROOT/file_root_21" false .none
  parentsCase "test_files_in_root" "ROOT/file_root_22" false .none
  parentsCase "test_files_in_root" "ROOT/file_root_23" false .none
  parentsCase "test_files_in_root" "ROOT/file_root_30" false .ignore
  parentsCase "test_files_in_root" "ROOT/file_root_31" false .none
  parentsCase "test_files_in_root" "ROOT/file_root_32" false .none
  parentsCase "test_files_in_root" "ROOT/file_root_33" false .none

def t_files_in_deep : TestM Unit := do
  parentsCase "test_files_in_deep" "ROOT/parent_dir/file_deep_00" false .ignore
  parentsCase "test_files_in_deep" "ROOT/parent_dir/file_deep_01" false .none
  parentsCase "test_files_in_deep" "ROOT/parent_dir/file_deep_02" false .none
  parentsCase "test_files_in_deep" "ROOT/parent_dir/file_deep_03" false .none
  parentsCase "test_files_in_deep" "ROOT/parent_dir/file_deep_10" false .none
  parentsCase "test_files_in_deep" "ROOT/parent_dir/file_deep_11" false .none
  parentsCase "test_files_in_deep" "ROOT/parent_dir/file_deep_12" false .none
  parentsCase "test_files_in_deep" "ROOT/parent_dir/file_deep_13" false .none
  parentsCase "test_files_in_deep" "ROOT/parent_dir/file_deep_20" false .ignore
  parentsCase "test_files_in_deep" "ROOT/parent_dir/file_deep_21" false .none
  parentsCase "test_files_in_deep" "ROOT/parent_dir/file_deep_22" false .none
  parentsCase "test_files_in_deep" "ROOT/parent_dir/file_deep_23" false .none
  parentsCase "test_files_in_deep" "ROOT/parent_dir/file_deep_30" false .ignore
  parentsCase "test_files_in_deep" "ROOT/parent_dir/file_deep_31" false .none
  parentsCase "test_files_in_deep" "ROOT/parent_dir/file_deep_32" false .none
  parentsCase "test_files_in_deep" "ROOT/parent_dir/file_deep_33" false .none

def t_dirs_in_root : TestM Unit := do
  parentsCase "test_dirs_in_root" "ROOT/dir_root_00" true .ignore
  parentsCase "test_dirs_in_root" "ROOT/dir_root_00/file" false .ignore
  parentsCase "test_dirs_in_root" "ROOT/dir_root_00/child_dir" true .ignore
  parentsCase "test_dirs_in_root" "ROOT/dir_root_00/child_dir/file" false .ignore
  parentsCase "test_dirs_in_root" "ROOT/dir_root_01" true .ignore
  parentsCase "test_dirs_in_root" "ROOT/dir_root_01/file" false .ignore
  parentsCase "test_dirs_in_root" "ROOT/dir_root_01/child_dir" true .ignore
  parentsCase "test_dirs_in_root" "ROOT/dir_root_01/child_dir/file" false .ignore
  parentsCase "test_dirs_in_root" "ROOT/dir_root_02" true .none
  parentsCase "test_dirs_in_root" "ROOT/dir_root_02/file" false .ignore
  parentsCase "test_dirs_in_root" "ROOT/dir_root_02/child_dir" true .ignore
  parentsCase "test_dirs_in_root" "ROOT/dir_root_02/child_dir/file" false .ignore
  parentsCase "test_dirs_in_root" "ROOT/dir_root_03" true .none
  parentsCase "test_dirs_in_root" "ROOT/dir_root_03/file" false .ignore
  parentsCase "test_dirs_in_root" "ROOT/dir_root_03/child_dir" true .ignore
  parentsCase "test_dirs_in_root" "ROOT/dir_root_03/child_dir/file" false .ignore
  parentsCase "test_dirs_in_root" "ROOT/dir_root_10" true .ignore
  parentsCase "test_dirs_in_root" "ROOT/dir_root_10/file" false .ignore
  parentsCase "test_dirs_in_root" "ROOT/dir_root_10/child_dir" true .ignore
  parentsCase "test_dirs_in_root" "ROOT/dir_root_10/child_dir/file" false .ignore
  parentsCase "test_dirs_in_root" "ROOT/dir_root_11" true .ignore
  parentsCase "test_dirs_in_root" "ROOT/dir_root_11/file" false .ignore
  parentsCase "test_dirs_in_root" "ROOT/dir_root_11/child_dir" true .ignore
  parentsCase "test_dirs_in_root" "ROOT/dir_root_11/child_dir/file" false .ignore
  parentsCase "test_dirs_in_root" "ROOT/dir_root_12" true .none
  parentsCase "test_dirs_in_root" "ROOT/dir_root_12/file" false .ignore
  parentsCase "test_dirs_in_root" "ROOT/dir_root_12/child_dir" true .ignore
  parentsCase "test_dirs_in_root" "ROOT/dir_root_12/child_dir/file" false .ignore
  parentsCase "test_dirs_in_root" "ROOT/dir_root_13" true .none
  parentsCase "test_dirs_in_root" "ROOT/dir_root_13/file" false .ignore
  parentsCase "test_dirs_in_root" "ROOT/dir_root_13/child_dir" true .ignore
  parentsCase "test_dirs_in_root" "ROOT/dir_root_13/child_dir/file" false .ignore
  parentsCase "test_dirs_in_root" "ROOT/dir_root_20" true .none
  parentsCase "test_dirs_in_root" "ROOT/dir_root_20/file" false .none
  parentsCase "test_dirs_in_root" "ROOT/dir_root_20/child_dir" true .none
  parentsCase "test_dirs_in_root" "ROOT/dir_root_20/child_dir/file" false .none
  parentsCase "test_dirs_in_root" "ROOT/dir_root_21" true .none
  parentsCase "test_dirs_in_root" "ROOT/dir_root_21/file" false .none
  parentsCase "test_dirs_in_root" "ROOT/dir_root_21/child_dir" true .none
  parentsCase "test_dirs_in_root" "ROOT/dir_root_21/child_dir/file" false .none
  parentsCase "test_dirs_in_root" "ROOT/dir_root_22" true .none
  parentsCase "test_dirs_in_root" "ROOT/dir_root_22/file" false .none
  parentsCase "test_dirs_in_root" "ROOT/dir_root_22/child_dir" true .none
  parentsCase "test_dirs_in_root" "ROOT/dir_root_22/child_dir/file" false .none
  parentsCase "test_dirs_in_root" "ROOT/dir_root_23" true .none
  parentsCase "test_dirs_in_root" "ROOT/dir_root_23/file" false .none
  parentsCase "test_dirs_in_root" "ROOT/dir_root_23/child_dir" true .none
  parentsCase "test_dirs_in_root" "ROOT/dir_root_23/child_dir/file" false .none
  parentsCase "test_dirs_in_root" "ROOT/dir_root_30" true .ignore
  parentsCase "test_dirs_in_root" "ROOT/dir_root_30/file" false .ignore
  parentsCase "test_dirs_in_root" "ROOT/dir_root_30/child_dir" true .ignore
  parentsCase "test_dirs_in_root" "ROOT/dir_root_30/child_dir/file" false .ignore
  parentsCase "test_dirs_in_root" "ROOT/dir_root_31" true .ignore
  parentsCase "test_dirs_in_root" "ROOT/dir_root_31/file" false .ignore
  parentsCase "test_dirs_in_root" "ROOT/dir_root_31/child_dir" true .ignore
  parentsCase "test_dirs_in_root" "ROOT/dir_root_31/child_dir/file" false .ignore
  parentsCase "test_dirs_in_root" "ROOT/dir_root_32" true .none
  parentsCase "test_dirs_in_root" "ROOT/dir_root_32/file" false .ignore
  parentsCase "test_dirs_in_root" "ROOT/dir_root_32/child_dir" true .ignore
  parentsCase "test_dirs_in_root" "ROOT/dir_root_32/child_dir/file" false .ignore
  parentsCase "test_dirs_in_root" "ROOT/dir_root_33" true .none
  parentsCase "test_dirs_in_root" "ROOT/dir_root_33/file" false .ignore
  parentsCase "test_dirs_in_root" "ROOT/dir_root_33/child_dir" true .ignore
  parentsCase "test_dirs_in_root" "ROOT/dir_root_33/child_dir/file" false .ignore

def t_dirs_in_deep : TestM Unit := do
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_00" true .ignore
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_00/file" false .ignore
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_00/child_dir" true .ignore
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_00/child_dir/file" false .ignore
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_01" true .ignore
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_01/file" false .ignore
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_01/child_dir" true .ignore
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_01/child_dir/file" false .ignore
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_02" true .none
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_02/file" false .none
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_02/child_dir" true .none
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_02/child_dir/file" false .none
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_03" true .none
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_03/file" false .none
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_03/child_dir" true .none
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_03/child_dir/file" false .none
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_10" true .none
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_10/file" false .none
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_10/child_dir" true .none
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_10/child_dir/file" false .none
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_11" true .none
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_11/file" false .none
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_11/child_dir" true .none
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_11/child_dir/file" false .none
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_12" true .none
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_12/file" false .none
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_12/child_dir" true .none
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_12/child_dir/file" false .none
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_13" true .none
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_13/file" false .none
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_13/child_dir" true .none
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_13/child_dir/file" false .none
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_20" true .ignore
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_20/file" false .ignore
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_20/child_dir" true .ignore
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_20/child_dir/file" false .ignore
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_21" true .ignore
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_21/file" false .ignore
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_21/child_dir" true .ignore
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_21/child_dir/file" false .ignore
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_22" true .none
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_22/file" false .ignore
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_22/child_dir" true .ignore
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_22/child_dir/file" false .ignore
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_23" true .none
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_23/file" false .ignore
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_23/child_dir" true .ignore
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_23/child_dir/file" false .ignore
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_30" true .ignore
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_30/file" false .ignore
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_30/child_dir" true .ignore
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_30/child_dir/file" false .ignore
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_31" true .ignore
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_31/file" false .ignore
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_31/child_dir" true .ignore
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_31/child_dir/file" false .ignore
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_32" true .none
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_32/file" false .ignore
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_32/child_dir" true .ignore
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_32/child_dir/file" false .ignore
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_33" true .none
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_33/file" false .ignore
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_33/child_dir" true .ignore
  parentsCase "test_dirs_in_deep" "ROOT/parent_dir/dir_deep_33/child_dir/file" false .ignore

def t_path_should_be_under_root : TestM Unit := do
  match ← getGitignore parentsFile with
  | .error e => fail "test_path_should_be_under_root" e
  | .ok gi =>
    checkEq "test_path_should_be_under_root" (gi.stripUnderRoot "/tmp/some_file" |>.toBool,
      match gi.stripUnderRoot "/tmp/some_file" with | .error m => m | .ok _ => "")
      (false, "path is expected to be under the root")

def gitignoreSkipBom : TestM Unit := do
  match ← getGitignore "gitignore_skip_bom.gitignore" with
  | .error e => fail "gitignore_skip_bom" e
  | .ok g => check "gitignore_skip_bom" (g.matched "ignore/this/path" false).isIgnore

/-- Extra checks: line splitting and errors of `add`, counts, `Glob` fields, `allow_unclosed_class`. -/
def extras : TestM Unit := do
  let (b, err) := GitignoreBuilder.new "/r" |>.add "/r/.gitignore"
    "a\r\n!b/\n[\n\\x/\n# c\n  \n".toUTF8
  checkEq "add: no error" (err.map toString) none
  match b.build with
  | .error e => fail "add: build" (toString e)
  | .ok g =>
    checkEq "len" (g.len, g.numIgnores, g.numWhitelists) (4, 3, 1)
    checkEq "globs" (g.globs.map fun x => (x.original, x.actual, x.isWhitelist, x.isOnlyDir))
      #[("a", "**/a", false, false), ("!b/", "**/b", true, true), ("[", "**/[", false, false),
        ("\\x/", "**/\\x", false, true)]
    checkEq "glob from" (g.globs.map (·.from)) #[some "/r/.gitignore", some "/r/.gitignore",
      some "/r/.gitignore", some "/r/.gitignore"]
    check "unclosed class literal" (g.matched "/r/sub/[" false).isIgnore
    check "whitelist dir" (g.matched "b" true).isWhitelist
    check "whitelist dir only" (g.matched "b" false).isNone
  -- With unclosed classes refused, the bad line is reported with its path and line number and
  -- the others are kept.
  let (b, err) := GitignoreBuilder.new "/r" |>.allowUnclosedClass false |>.add "/r/x" "a\n[\nb\n".toUTF8
  checkEq "add: partial error" (err.map toString)
    (some "/r/x: line 2: error parsing glob '[': unclosed character class; missing ']'")
  checkEq "add: valid lines kept" (b.globs.map (·.original)) #["a", "b"]
  -- A line that is not UTF-8 stops the file with an I/O error.
  let (b, err) := GitignoreBuilder.new "/r" |>.add "/r/x" (ByteArray.mk #[0x61, 10, 0xFF, 10, 0x62])
  checkEq "add: invalid UTF-8 is io" (err.map (·.isIo)) (some true)
  checkEq "add: stops at invalid UTF-8" (b.globs.map (·.original)) #["a"]
  -- Trailing Unicode whitespace is trimmed (`trim_right`), but not after `\ `.
  match giFromStr "/r" "a\u3000\nb\\ " with
  | .error e => fail "trim" e
  | .ok g => checkEq "trim" (g.globs.map (·.actual)) #["**/a", "**/b\\ "]
  checkEq "empty" (Gitignore.empty.matched "a" false).isNone true
  -- `actual` after gitignore's rewriting: `**/` added, `/**` becomes `/**/*`, anchors dropped.
  match giFromStr "/r" "abc/**\n/x\n**/y\n**\n\\!z/\n!/w/" with
  | .error e => fail "actual" e
  | .ok g => checkEq "actual" (g.globs.map (·.actual)) #["abc/**/*", "x", "**/y", "**", "**/!z", "w"]

/-- The same text as `lastRule` in `LeangrepProofs/Ignore/Gitignore.lean` (PLAN.md P13.15): of the
rules that match (`M i`) and are allowed on this kind of entry, the last one decides. -/
def lastRule (rules : Array Gitignore.Glob) (M : Nat → Bool) (isDir : Bool) : Match Gitignore.Glob :=
  match (List.range rules.size).reverse.find? fun i => M i && (!rules[i]!.isOnlyDir || isDir) with
  | none => .none
  | some i => if rules[i]!.isWhitelist then .whitelist rules[i]! else .ignore rules[i]!

/-- P13.15: `matchedStripped_lastRule`, run. Random rule files of one to eight lines (bodies with and
without a leading `!` or `/` and a trailing `/`), every path over `a`, `b`, `.`, `/` of one to four
bytes that does not end in `..` (Rust's `file_name` gives that no name: PLAN.md P13.15), both values
of `isDir`. The hypothesis of the theorem (the set returns exactly the indices `i` with `M i`,
ascending) and its conclusion (`matchedStripped path isDir = lastRule gi.globs M isDir`) are both
checked. A file with an alternation glob is skipped (`globMatchesB` is outside it). -/
def precedenceTests : TestM Unit := do
  let bodies := #["a", "b", "*.a", "a*", "*a", "a/b", "**/a/b", "a/**", "**/a", "*", "?", "[ab]", ".a", "a.b",
    "*.[ab]", "a/*", "**/b/*.a"]
  let pre := #["", "!", "/"]
  let post := #["", "/"]
  let mut lines : Array String := #[]
  for b in bodies do
    for x in pre do
      for y in post do lines := lines.push (x ++ b ++ y)
  let alpha := #["a", "b", ".", "/"]
  let mut paths : Array String := #[]
  let mut layer : Array String := #[""]
  for _ in [0:4] do
    let mut next := #[]
    for p in layer do
      for c in alpha do next := next.push (p ++ c)
    paths := paths ++ next
    layer := next
  let mut g : Nat := 12345
  let mut files := 0
  let mut hypN := 0
  let mut hypBad := 0
  let mut concN := 0
  let mut concBad := 0
  let mut decided := 0
  for _ in [0:300] do
    let mut b := GitignoreBuilder.new "."
    g := (g * 6364136223846793005 + 1442695040888963407) % (2^64)
    let n := (g >>> 33) % 8 + 1
    for _ in [0:n] do
      g := (g * 6364136223846793005 + 1442695040888963407) % (2^64)
      if let .ok b' := b.addLine none lines[(g >>> 33) % lines.size]! then b := b'
    let .ok gi := b.build | continue
    if gi.isEmpty then continue
    -- the options `addLine` builds each glob with
    let opts : Leangrep.Globset.GlobOptions :=
      { literalSeparator := true, caseInsensitive := b.isCaseInsensitive,
        backslashEscape := true, allowUnclosedClass := b.allowsUnclosedClass }
    let globs := gi.globs.filterMap fun r => (Leangrep.Globset.GlobBuilder.build { glob := r.actual, opts }).toOption
    if globs.size != gi.globs.size then continue
    if globs.any fun gl => gl.tokens.any fun t => match t with
        | .alternates _ => true
        | _ => false then continue
    files := files + 1
    for p in paths do
      if p == ".." || p.endsWith "/.." then continue
      let M (i : Nat) : Bool := Tests.Glob.globMatchesB globs[i]! p.toUTF8
      -- the hypothesis: ascending, and exactly the matching indices
      let got := (gi.set.matchesCandidate (Leangrep.Globset.Candidate.new p)).toList
      hypN := hypN + 1
      if got != (List.range gi.globs.size).filter M then
        hypBad := hypBad + 1
        if hypBad ≤ 3 then
          fail "precedence" s!"rules {gi.globs.map (·.original)} path {repr p}: set gives {got}"
      -- the conclusion
      for isDir in [false, true] do
        let want := lastRule gi.globs M isDir
        let have_ := gi.matchedStripped p isDir
        concN := concN + 1
        if !have_.isNone then decided := decided + 1
        if have_ != want then
          concBad := concBad + 1
          if concBad ≤ 3 then
            fail "precedence" s!"rules {gi.globs.map (·.original)} path {repr p} isDir {isDir}: got {repr have_}"
  check s!"precedence: {hypN} (rule file, path) pairs: the set returns the matching indices, ascending: {hypBad} wrong"
    (hypN ≥ 100000 && hypBad == 0)
  check s!"precedence: {concN} comparisons of matchedStripped with lastRule, {decided} with a deciding rule: {concBad} wrong"
    (concN ≥ 200000 && decided ≥ 50000 && concBad == 0)
  IO.println s!"gitignore: precedence: {files} rule files, {hypN} hypothesis checks, {concN} comparisons of matchedStripped with lastRule, {decided} with a deciding rule, {hypBad + concBad} wrong"

def run : TestM Unit := do
  macroCases
  regression106
  caseInsensitive
  t_path_should_be_under_root
  t_files_in_root
  t_files_in_deep
  t_dirs_in_root
  t_dirs_in_deep
  gitignoreSkipBom
  extras
  precedenceTests

end Tests.Gitignore
