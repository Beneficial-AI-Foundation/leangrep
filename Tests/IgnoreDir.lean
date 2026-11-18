import Leangrep.Ignore.Dir
import Leangrep.Ignore.IO.Dir
import Tests.Harness

/-!
Suite `ignore-dir`: the tests of `ripgrep/crates/ignore/src/dir.rs`, with Rust's names, over
temporary directories read through the `FileSystem IO` instance.

`explicit_ignore` builds its matcher as `Gitignore::new` does (root = the file's directory,
then `add`), since `Gitignore::new` reads the file and is I/O (P8.4).
The tests of `add_parents` belong to P8.4. `git_info_exclude_in_linked_worktree` is ported
here because `resolve_git_commondir` is part of `add_child`.
-/
namespace Tests.IgnoreDir
open Tests
open Leangrep.Ignore

/-- Run `body` in a fresh temporary directory, removed afterwards. -/
def withTmp (body : String → TestM Unit) : TestM Unit := do
  let td ← IO.FS.createTempDir
  try body td.toString finally IO.FS.removeDirAll td

def wfile (path contents : String) : TestM Unit := IO.FS.writeFile path contents

def mkdirp (path : String) : TestM Unit := IO.FS.createDirAll path

def j := Pathutil.join

/-- `partial`: the errors of a partial error. -/
def partialLen : Option Error → Option Nat
  | some (.partial errs) => some errs.size
  | _ => none

/-- `add_child`, in `IO`. -/
def add (ig : Ignore) (dir : String) : IO (Ignore × Option Error) := ig.addChild dir

/-- `IgnoreBuilder::new().build().add_child(dir)`, with the builder changed by `f`. -/
def addChild (dir : String)
    (f : IgnoreBuilder Gitignore Override Types → IgnoreBuilder Gitignore Override Types := id) :
    TestM (Ignore × Option Error) :=
  add (f IgnoreBuilder.new).build dir

/-- The three checks most tests end with: `foo` ignored, `bar` whitelisted, `baz` neither. -/
def fooBarBaz (name : String) (ig : Ignore) : TestM Unit := do
  check s!"{name} foo" (ig.matched "foo" false).isIgnore
  check s!"{name} bar" (ig.matched "bar" false).isWhitelist
  check s!"{name} baz" (ig.matched "baz" false).isNone

def explicitIgnore : TestM Unit := withTmp fun td => do
  wfile (j td "not-an-ignore") "foo\n!bar"
  let gipath := j td "not-an-ignore"
  let (b, err) := (GitignoreBuilder.new td).add gipath (← IO.FS.readBinFile gipath)
  check "explicit_ignore gitignore err" err.isNone
  let .ok gi := b.build | fail "explicit_ignore" "build failed"
  let (ig, err) ← addChild td ({ · with explicitIgnores := #[gi] })
  check "explicit_ignore err" err.isNone
  fooBarBaz "explicit_ignore" ig

def gitExclude : TestM Unit := withTmp fun td => do
  mkdirp (j td ".git/info")
  wfile (j td ".git/info/exclude") "foo\n!bar"
  let (ig, err) ← addChild td
  check "git_exclude err" err.isNone
  fooBarBaz "git_exclude" ig

def gitignore : TestM Unit := withTmp fun td => do
  mkdirp (j td ".git")
  wfile (j td ".gitignore") "foo\n!bar"
  let (ig, err) ← addChild td
  check "gitignore err" err.isNone
  fooBarBaz "gitignore" ig

def gitignoreWithJj : TestM Unit := withTmp fun td => do
  mkdirp (j td ".jj")
  wfile (j td ".gitignore") "foo\n!bar"
  let (ig, err) ← addChild td
  check "gitignore_with_jj err" err.isNone
  fooBarBaz "gitignore_with_jj" ig

def gitignoreNoGit : TestM Unit := withTmp fun td => do
  wfile (j td ".gitignore") "foo\n!bar"
  let (ig, err) ← addChild td
  check "gitignore_no_git err" err.isNone
  for p in ["foo", "bar", "baz"] do
    check s!"gitignore_no_git {p}" (ig.matched p false).isNone

def gitignoreAllowedNoGit : TestM Unit := withTmp fun td => do
  wfile (j td ".gitignore") "foo\n!bar"
  let (ig, err) ← addChild td fun b => { b with opts.requireGit := false }
  check "gitignore_allowed_no_git err" err.isNone
  fooBarBaz "gitignore_allowed_no_git" ig

def ignore : TestM Unit := withTmp fun td => do
  wfile (j td ".ignore") "foo\n!bar"
  let (ig, err) ← addChild td
  check "ignore err" err.isNone
  fooBarBaz "ignore" ig

def customIgnore : TestM Unit := withTmp fun td => do
  wfile (j td ".customignore") "foo\n!bar"
  let (ig, err) ← addChild td ({ · with customIgnoreFilenames := #[".customignore"] })
  check "custom_ignore err" err.isNone
  fooBarBaz "custom_ignore" ig

def customIgnoreOverIgnore : TestM Unit := withTmp fun td => do
  wfile (j td ".ignore") "foo"
  wfile (j td ".customignore") "!foo"
  let (ig, err) ← addChild td ({ · with customIgnoreFilenames := #[".customignore"] })
  check "custom_ignore_over_ignore err" err.isNone
  check "custom_ignore_over_ignore foo" (ig.matched "foo" false).isWhitelist

def customIgnorePrecedence : TestM Unit := withTmp fun td => do
  wfile (j td ".customignore1") "foo"
  wfile (j td ".customignore2") "!foo"
  let (ig, err) ← addChild td
    ({ · with customIgnoreFilenames := #[".customignore1", ".customignore2"] })
  check "custom_ignore_precedence err" err.isNone
  check "custom_ignore_precedence foo" (ig.matched "foo" false).isWhitelist

def ignoreOverGitignore : TestM Unit := withTmp fun td => do
  wfile (j td ".gitignore") "foo"
  wfile (j td ".ignore") "!foo"
  let (ig, err) ← addChild td
  check "ignore_over_gitignore err" err.isNone
  check "ignore_over_gitignore foo" (ig.matched "foo" false).isWhitelist

def excludeLowest : TestM Unit := withTmp fun td => do
  wfile (j td ".gitignore") "!foo"
  wfile (j td ".ignore") "!bar"
  mkdirp (j td ".git/info")
  wfile (j td ".git/info/exclude") "foo\nbar\nbaz"
  let (ig, err) ← addChild td
  check "exclude_lowest err" err.isNone
  check "exclude_lowest baz" (ig.matched "baz" false).isIgnore
  check "exclude_lowest foo" (ig.matched "foo" false).isWhitelist
  check "exclude_lowest bar" (ig.matched "bar" false).isWhitelist

def errored : TestM Unit := withTmp fun td => do
  wfile (j td ".gitignore") "{foo"
  let (_, err) ← addChild td
  check "errored" err.isSome

def erroredBoth : TestM Unit := withTmp fun td => do
  wfile (j td ".gitignore") "{foo"
  wfile (j td ".ignore") "{bar"
  let (_, err) ← addChild td
  checkEq "errored_both" (partialLen err) (some 2)

def erroredPartial : TestM Unit := withTmp fun td => do
  mkdirp (j td ".git")
  wfile (j td ".gitignore") "{foo\nbar"
  let (ig, err) ← addChild td
  check "errored_partial err" err.isSome
  check "errored_partial bar" (ig.matched "bar" false).isIgnore

def erroredPartialAndIgnore : TestM Unit := withTmp fun td => do
  wfile (j td ".gitignore") "{foo\nbar"
  wfile (j td ".ignore") "!bar"
  let (ig, err) ← addChild td
  check "errored_partial_and_ignore err" err.isSome
  check "errored_partial_and_ignore bar" (ig.matched "bar" false).isWhitelist

def notPresentEmpty : TestM Unit := withTmp fun td => do
  let (_, err) ← addChild td
  check "not_present_empty" err.isNone

def stopsAtGitDir : TestM Unit := withTmp fun td => do
  mkdirp (j td ".git")
  mkdirp (j td "foo/.git")
  wfile (j td ".gitignore") "foo"
  wfile (j td ".ignore") "bar"
  let ig0 := IgnoreBuilder.new.build
  let (ig1, err) ← add ig0 td
  check "stops_at_git_dir err1" err.isNone
  let (ig2, err) ← add ig1 (j ig1.path "foo")
  check "stops_at_git_dir err2" err.isNone
  check "stops_at_git_dir ig1 foo" (ig1.matched "foo" false).isIgnore
  check "stops_at_git_dir ig2 foo" (ig2.matched "foo" false).isNone
  check "stops_at_git_dir ig1 bar" (ig1.matched "bar" false).isIgnore
  check "stops_at_git_dir ig2 bar" (ig2.matched "bar" false).isIgnore

def gitInfoExcludeInLinkedWorktree : TestM Unit := withTmp fun td => do
  let name := "git_info_exclude_in_linked_worktree"
  let gitDir := j td ".git"
  mkdirp (j gitDir "info")
  wfile (j gitDir "info/exclude") "ignore_me"
  mkdirp (j gitDir "worktrees/linked-worktree")
  let commondirPath := j gitDir "worktrees/linked-worktree/commondir"
  mkdirp (j td "linked-worktree")
  wfile (j td "linked-worktree/.git") s!"gitdir: {j gitDir "worktrees/linked-worktree"}"
  let ib := IgnoreBuilder.new.build
  -- relative commondir
  wfile commondirPath "../.."
  let (ig, err) ← add ib (j td "linked-worktree")
  check s!"{name} relative err" err.isNone
  check s!"{name} relative" (ig.matched "ignore_me" false).isIgnore
  -- absolute commondir
  wfile commondirPath gitDir
  let (ig, err) ← add ib (j td "linked-worktree")
  check s!"{name} absolute err" err.isNone
  check s!"{name} absolute" (ig.matched "ignore_me" false).isIgnore
  -- missing commondir file: the error is squashed
  IO.FS.removeFile commondirPath
  let (_, err) ← add ib (j td "linked-worktree")
  check s!"{name} missing commondir" err.isNone
  wfile (j td "linked-worktree/.git") "garbage"
  let (_, err) ← add ib (j td "linked-worktree")
  check s!"{name} garbage" err.isNone
  wfile (j td "linked-worktree/.git") "gitdir: garbage"
  let (_, err) ← add ib (j td "linked-worktree")
  check s!"{name} gitdir garbage" err.isNone

/-- Checks beyond Rust's tests: precedence against overrides, types and hidden files. -/
def extras : TestM Unit := withTmp fun td => do
  wfile (j td ".ignore") "foo\n!bar"
  let .ok ov := (OverrideBuilder.new td).add "!foo" >>= (·.build)
    | fail "extras" "override build failed"
  let (ig, _) ← addChild td ({ · with overrides := ov })
  -- Overrides come first: `!foo` ignores foo through the override, not the .ignore file.
  check "extras override first" (ig.matched "foo" false matches .ignore (.override _))
  -- No whitelist override, so an unmatched path is not ignored.
  check "extras override unmatched" (ig.matched "baz" false).isNone
  let tys := do (← TypesBuilder.new.add "rust" "*.rs").select "rust" |>.build
  let .ok tys := tys
    | fail "extras" "types build failed"
  let (ig, _) ← addChild td ({ · with types := tys })
  check "extras types ignore" (ig.matched "x.c" false matches .ignore (.types _))
  check "extras types whitelist" (ig.matched "x.rs" false matches .whitelist (.types _))
  check "extras ignore beats types" (ig.matched "foo" false matches .ignore (.gitignore _))
  let (ig, _) ← addChild td
  check "extras hidden" (ig.matchedDirEntry ".x" false matches .ignore .hidden)
  check "extras hidden ./" (ig.matchedDirEntry "./a/.x" false matches .ignore .hidden)
  check "extras not hidden" (ig.matchedDirEntry "a/x" false).isNone
  check "extras whitelist beats hidden" (ig.matchedDirEntry "bar" false).isWhitelist
  let (ig, _) ← addChild td fun b => { b with opts.hidden := false }
  check "extras hidden off" (ig.matchedDirEntry ".x" false).isNone
  let (ig, _) ← addChild td fun b => { b with opts.ignore := false }
  check "extras ignore off" (ig.matched "foo" false).isNone
  check "extras ./ stripped" (ig.matched "./foo" false).isNone
  let (ig, _) ← addChild td
  check "extras ./ stripped on" (ig.matched "./foo" false).isIgnore
  check "extras root" IgnoreBuilder.new.build.isRoot
  check "extras not root" (!ig.isRoot && (ig.parent.map (·.isRoot)) == some true)

/-- `ignore_over_gitignore` inside a repository, where the `.gitignore` applies. -/
def ignoreOverGitignoreInRepo : TestM Unit := withTmp fun td => do
  mkdirp (j td ".git")
  wfile (j td ".gitignore") "foo\n!bar"
  wfile (j td ".ignore") "!foo\nbar"
  let (ig, _) ← addChild td
  check "extras ignore over gitignore in repo foo" (ig.matched "foo" false).isWhitelist
  check "extras ignore over gitignore in repo bar" (ig.matched "bar" false).isIgnore

def run : TestM Unit := do
  explicitIgnore
  gitExclude
  gitignore
  gitignoreWithJj
  gitignoreNoGit
  gitignoreAllowedNoGit
  ignore
  customIgnore
  customIgnoreOverIgnore
  customIgnorePrecedence
  ignoreOverGitignore
  excludeLowest
  errored
  erroredBoth
  erroredPartial
  erroredPartialAndIgnore
  notPresentEmpty
  stopsAtGitDir
  gitInfoExcludeInLinkedWorktree
  extras
  ignoreOverGitignoreInRepo

end Tests.IgnoreDir
