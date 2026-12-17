import CODE.Leangrep.Ignore.Dir
import CODE.Leangrep.Ignore.IO.Dir
import CODE.Leangrep.Ignore.IO.Gitignore
import Tests.Harness

/-!
Suite `ignore-dir`: the tests of `ripgrep/crates/ignore/src/dir.rs`, with Rust's names, over
temporary directories read through the `FileSystem IO` instance.

`explicit_ignore` builds its matcher as `Gitignore::new` does (root = the file's directory,
then `add`), since `Gitignore::new` reads the file and is I/O (P8.4).
`git_info_exclude_in_linked_worktree` is ported with P8.3 because `resolve_git_commondir` is
part of `add_child`. The `add_parents` tests (P8.4) leave out Rust's `Arc::ptr_eq` checks: the
parent cache is not ported, so `absolute_parent_matchers_are_cached_across_roots` is not
either. `parse_excludes_file1` to `5` of `gitignore.rs` are here too (PLAN.md P8.4), with the
home directory passed in as `$HOME`.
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
  -- P11.15d: a git directory whose name holds U+10FFFF (valid text; four escapes as an OS string).
  -- The line of the `.git` file and the `commondir` file are paths, so the escape must not turn
  -- into the byte 0xFF (it did, and the exclude file was never found).
  let wild := j td ("g" ++ String.singleton (Char.ofNat 0x10FFFF))
  mkdirp (j wild "info")
  wfile (j wild "info/exclude") "ignore_me"
  mkdirp (j wild "worktrees/lw")
  mkdirp (j td "lw2")
  wfile (j td "lw2/.git") s!"gitdir: {j wild "worktrees/lw"}"
  wfile (j wild "worktrees/lw/commondir") "../.."
  let (ig, err) ← add ib (j td "lw2")
  check s!"{name} U+10FFFF relative err" err.isNone
  check s!"{name} U+10FFFF relative" (ig.matched "ignore_me" false).isIgnore
  wfile (j wild "worktrees/lw/commondir") wild
  let (ig, err) ← add ib (j td "lw2")
  check s!"{name} U+10FFFF absolute err" err.isNone
  check s!"{name} U+10FFFF absolute" (ig.matched "ignore_me" false).isIgnore
  -- A first line that is not UTF-8 is the I/O error of Rust's `lines()`.
  IO.FS.writeBinFile (j td "lw2/.git") (⟨#[0x67, 0x69, 0x74, 0x64, 0x69, 0x72, 0x3A, 0x20, 0xFF]⟩ : ByteArray)
  let (_, err) ← add ib (j td "lw2")
  check s!"{name} a first line that is not UTF-8 is an error" err.isSome

/-- `add_parents`, in `IO`. -/
def addPar (ig : Ignore) (path : String) : IO (Ignore × Option Error) := do
  let (ig, err, _) ← ig.addParents path {}
  return (ig, err)

/-- `add_parents` with the cache threaded, in `IO`. -/
def addParC (ig : Ignore) (path : String) (cache : Ignore.ParentCache) :
    IO (Ignore × Option Error × Ignore.ParentCache) := ig.addParents path cache

def absoluteParent : TestM Unit := withTmp fun td => do
  mkdirp (j td ".git")
  mkdirp (j td "foo")
  wfile (j td ".gitignore") "bar"
  -- Baseline: without the parents, the parent's .gitignore is not seen.
  let ig0 := IgnoreBuilder.new.build
  let (ig1, err) ← add ig0 (j td "foo")
  check "absolute_parent baseline err" err.isNone
  check "absolute_parent baseline" (ig1.matched "bar" false).isNone
  let (ig1, err) ← addPar ig0 (j td "foo")
  check "absolute_parent parents err" err.isNone
  let (ig2, err) ← add ig1 (j td "foo")
  check "absolute_parent child err" err.isNone
  check "absolute_parent bar" (ig2.matched "bar" false).isIgnore

def absoluteParentAnchored : TestM Unit := withTmp fun td => do
  let name := "absolute_parent_anchored"
  mkdirp (j td ".git")
  mkdirp (j td "src/llvm")
  wfile (j td ".gitignore") "/llvm/\nfoo"
  let ig0 := IgnoreBuilder.new.build
  let (ig1, err) ← addPar ig0 (j td "src")
  check s!"{name} parents err" err.isNone
  let (ig2, err) ← add ig1 "src"
  check s!"{name} child err" err.isNone
  check s!"{name} ig1 llvm" (ig1.matched "llvm" true).isNone
  check s!"{name} ig2 llvm" (ig2.matched "llvm" true).isNone
  check s!"{name} ig2 src/llvm" (ig2.matched "src/llvm" true).isNone
  check s!"{name} ig2 foo" (ig2.matched "foo" false).isIgnore
  check s!"{name} ig2 src/foo" (ig2.matched "src/foo" false).isIgnore

/-- `td` relative to the current directory if under it, as the CLI's walk gives paths. -/
def relToCwd (td : String) : TestM String := do
  let cwd := (← IO.currentDir).toString
  return (Pathutil.stripPrefix (cwd ++ "/") td).getD td

/-- `add_parents` then `add_child` of `root`. -/
def parentsThenChild (ig0 : Ignore) (name root : String) : TestM Ignore := do
  let (parents, err) ← addPar ig0 root
  check s!"{name} parents err {root}" err.isNone
  let (ig, err) ← add parents root
  check s!"{name} child err {root}" err.isNone
  return ig

/-- P12.13 (PR-10): two roots under one parent share its compiled matcher. The parent's
`.gitignore` is rewritten between the two calls: a cache hit still has the first contents (so it
was read once), a fresh `addParents` sees the new ones; the answers for the first root are as
without the cache. -/
def parentCacheSharesParents : TestM Unit := withTmp fun td => do
  let name := "parent_cache_shares_parents"
  mkdirp (j td ".git")
  mkdirp (j td "src")
  mkdirp (j td "tests")
  wfile (j td ".gitignore") "old\n"
  let ig0 := IgnoreBuilder.new.build
  let (srcP, err, cache) ← addParC ig0 (j td "src") {}
  check s!"{name} first err" err.isNone
  check s!"{name} cache holds the parents" (cache.size > 1)
  wfile (j td ".gitignore") "new\n"
  let (testsP, err, cache2) ← addParC ig0 (j td "tests") cache
  check s!"{name} second err" err.isNone
  check s!"{name} nothing added" (cache2.size == cache.size)
  check s!"{name} second root has the cached matcher" (testsP.matched "old" false).isIgnore
  check s!"{name} second root does not re-read" (testsP.matched "new" false).isNone
  check s!"{name} bases differ" (srcP.absoluteBase != testsP.absoluteBase && testsP.absoluteBase.isSome)
  let (fresh, _, _) ← addParC ig0 (j td "tests") {}
  check s!"{name} an empty cache reads again" (fresh.matched "new" false).isIgnore

def multiRootGitignoreOrderIndependent : TestM Unit := withTmp fun td => do
  let name := "multi_root_gitignore_order_independent"
  let root ← relToCwd td
  let srcRoot := j root "src"
  let testsRoot := j root "tests"
  mkdirp (j td ".git")
  mkdirp (j td "src")
  mkdirp (j td "tests")
  wfile (j td ".gitignore") "src/invalid\n"
  wfile (j td "src/invalid") "x"
  wfile (j td "src/valid") "x"
  wfile (j td "tests/valid") "x"
  -- Historically buggy order: `src` first, then `tests`.
  let ig0 := IgnoreBuilder.new.build
  let src ← parentsThenChild ig0 name srcRoot
  let tests ← parentsThenChild ig0 name testsRoot
  check s!"{name} bases differ" (src.absoluteBase != tests.absoluteBase && src.absoluteBase.isSome)
  check s!"{name} src invalid" (src.matched (j srcRoot "invalid") false).isIgnore
  check s!"{name} src valid" (src.matched (j srcRoot "valid") false).isNone
  check s!"{name} tests valid" (tests.matched (j testsRoot "valid") false).isNone
  -- Reverse order.
  let ig0 := IgnoreBuilder.new.build
  let tests ← parentsThenChild ig0 name testsRoot
  let src ← parentsThenChild ig0 name srcRoot
  check s!"{name} rev src invalid" (src.matched (j srcRoot "invalid") false).isIgnore
  check s!"{name} rev src valid" (src.matched (j srcRoot "valid") false).isNone
  check s!"{name} rev tests valid" (tests.matched (j testsRoot "valid") false).isNone

def multiRootCustomIgnoreOrderIndependent : TestM Unit := withTmp fun td => do
  let name := "multi_root_custom_ignore_order_independent"
  let root ← relToCwd td
  let alphaRoot := j root "alpha"
  let betaRoot := j root "beta"
  mkdirp (j td "alpha")
  mkdirp (j td "beta")
  wfile (j td ".rgignore") "beta/**/*.svg\n"
  wfile (j td "alpha/a.txt") "x"
  wfile (j td "beta/x.svg") "x"
  let ig0 := ({ IgnoreBuilder.new with
    customIgnoreFilenames := #[".rgignore"],
    opts.ignore := false, opts.gitIgnore := false, opts.gitGlobal := false,
    opts.gitExclude := false } : IgnoreBuilder Gitignore Override Types).build
  let alpha ← parentsThenChild ig0 name alphaRoot
  let beta ← parentsThenChild ig0 name betaRoot
  check s!"{name} bases differ" (alpha.absoluteBase != beta.absoluteBase)
  check s!"{name} alpha a.txt" (alpha.matched (j alphaRoot "a.txt") false).isNone
  check s!"{name} beta x.svg" (beta.matched (j betaRoot "x.svg") false).isIgnore

/-- `parse_excludes_file1` to `5` of `gitignore.rs`. -/
def parseExcludesFiles : TestM Unit := do
  let home ← homeDir
  let parse (s : String) := parseExcludesFile home s.toUTF8
  checkEq "parse_excludes_file1" (parse "[core]\nexcludesFile = /foo/bar") (some "/foo/bar")
  checkEq "parse_excludes_file2" (parse "[core]\nexcludesFile = ~/foo/bar")
    (some (expandTilde home "~/foo/bar"))
  checkEq "parse_excludes_file3" (parse "[core]\nexcludeFile = /foo/bar") none
  checkEq "parse_excludes_file4" (parse "[core]\nexcludesFile = \"~/foo/bar\"")
    (some (expandTilde home "~/foo/bar"))
  checkEq "parse_excludes_file5" (parse "[core]\nexcludesFile = \" \"~/foo/bar \" \"") none
  -- Extras: case-insensitive key, tilde with a known home, spaces and CRLF.
  checkEq "parse_excludes_file case" (parseExcludesFile none "  EXCLUDESFILE=/x\r\n".toUTF8)
    (some "/x")
  checkEq "parse_excludes_file tilde" (parseExcludesFile (some "/h") "excludesfile = ~/i".toUTF8)
    (some "/h/i")
  -- P11.15d: the home directory is an OS string. A byte that is not UTF-8 in it becomes U+FFFD in
  -- `expand_tilde` (`to_string_lossy`), a valid U+10FFFF (four escapes) is the character, and the
  -- path `parse_excludes_file` returns is an OS string again (the character, four escapes).
  let bad := Leangrep.Os.decode ⟨#[0x2F, 0x68, 0xFF]⟩  -- /h\xff
  checkEq "expand_tilde: a home that is not UTF-8 is lossy" (expandTilde (some bad) "~/x")
    ("/h" ++ String.singleton (Char.ofNat 0xFFFD) ++ "/x")
  let astral := Leangrep.Os.decode ⟨#[0x2F, 0x68, 0xF4, 0x8F, 0xBF, 0xBF]⟩  -- /h<U+10FFFF>
  checkEq "expand_tilde: a home with U+10FFFF is the character" (expandTilde (some astral) "~/x")
    ("/h" ++ String.singleton (Char.ofNat 0x10FFFF) ++ "/x")
  checkEq "parse_excludes_file: U+10FFFF in the home comes back as an OS string"
    (parseExcludesFile (some astral) "excludesfile = ~/i".toUTF8) (some (astral ++ "/i"))
  checkEq "parse_excludes_file: the lossy home is text, U+FFFD" (parseExcludesFile (some bad) "excludesfile = ~/i".toUTF8)
    (some ("/h" ++ String.singleton (Char.ofNat 0xFFFD) ++ "/i"))
  checkEq "parse_excludes_file: a path with U+10FFFF is an OS string"
    (parseExcludesFile none ("excludesfile = /p" ++ String.singleton (Char.ofNat 0x10FFFF)).toUTF8)
    (some (Leangrep.Os.decode ("/p" ++ String.singleton (Char.ofNat 0x10FFFF)).toUTF8))
  checkEq "parse_excludes_file: a path that is not UTF-8 is none"
    (parseExcludesFile none (ByteArray.mk #[0x65, 0x78, 0x63, 0x6C, 0x75, 0x64, 0x65, 0x73, 0x66, 0x69, 0x6C, 0x65, 0x3D, 0x2F, 0xFF])) none
  checkEq "parse_excludes_file later line"
    (parseExcludesFile none "[user]\nname = a\n[core]\n\texcludesfile = /g\n".toUTF8) (some "/g")

/-- Extras for P8.4: `Path::parent` of absolute paths, the parents' matchers, `Gitignore::new`. -/
def parentsExtras : TestM Unit := withTmp fun td => do
  checkEq "extras parent /a" (Pathutil.parent "/a") (some "/")
  checkEq "extras parent /" (Pathutil.parent "/") none
  checkEq "extras parent /a/b/" (Pathutil.parent "/a/b/") (some "/a")
  checkEq "extras parent a" (Pathutil.parent "a") (some "")
  mkdirp (j td "a/b")
  let (ig, err) ← addPar IgnoreBuilder.new.build (j td "a/b")
  check "extras add_parents err" err.isNone
  let canon := (← IO.FS.realPath td).toString
  -- The innermost parent is `a`; every parent up to `/` is an absolute parent.
  checkEq "extras add_parents path" ig.path (j canon "a")
  check "extras add_parents all absolute" (ig.inner :: ig.parents.drop 1 |>.all (·.isAbsoluteParent))
  checkEq "extras add_parents depth" (ig.parents.length)
    ((canon.splitOn "/").length + 1 + 1)
  check "extras add_parents base" (ig.absoluteBase == some (j canon "a/b"))
  -- Missing path: the matcher comes back unchanged, with no error.
  let (ig, err) ← addPar IgnoreBuilder.new.build (j td "missing")
  check "extras add_parents missing" (err.isNone && ig.isRoot && ig.absoluteBase.isNone)
  -- No option needs the parents: unchanged.
  let off (b : IgnoreBuilder Gitignore Override Types) : IgnoreBuilder Gitignore Override Types :=
    { b with opts.parents := false, opts.gitIgnore := false, opts.gitExclude := false,
             opts.gitGlobal := false }
  let b := (off IgnoreBuilder.new).build
  let (ig, _) ← addPar b (j td "a")
  check "extras add_parents off" (ig.isRoot && ig.absoluteBase.isNone)
  -- `opts.parents` off: the parents are added but their ignore files are not matched.
  wfile (j td ".ignore") "zzz"
  let (ig, _) ← addPar IgnoreBuilder.new.build (j td "a")
  let (ig, _) ← add ig (j td "a")
  check "extras parents .ignore" (ig.matched "zzz" false).isIgnore
  let b := ({ IgnoreBuilder.new with opts.parents := false } :
    IgnoreBuilder Gitignore Override Types).build
  let (ig, _) ← addPar b (j td "a")
  let (ig, _) ← add ig (j td "a")
  check "extras parents off .ignore" (ig.matched "zzz" false).isNone
  -- `Gitignore::new`: rooted at the file's directory; a missing file gives an empty matcher
  -- and no error (`maybe_push_ignore_io` drops I/O errors).
  -- `add` of a folder: it opens, so the read error is tagged with line 1, as rg prints it.
  mkdirp (j td "a/gidir")
  let (_, err) ← (GitignoreBuilder.new td).addPath (j td "a/gidir")
  checkEq "extras add folder" (err.map toString)
    (some s!"{j td "a/gidir"}: line 1: Is a directory (os error 21)")
  wfile (j td "a/gi") "x\n!y"
  let (gi, err) ← Gitignore.new (j td "a/gi")
  check "extras Gitignore::new err" err.isNone
  checkEq "extras Gitignore::new root" gi.path (j td "a")
  check "extras Gitignore::new x" (gi.matched (j td "a/x") false).isIgnore
  let (gi, err) ← Gitignore.new (j td "a/nope")
  check "extras Gitignore::new missing" (err.isNone && gi.isEmpty)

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
  absoluteParent
  absoluteParentAnchored
  parentCacheSharesParents
  multiRootGitignoreOrderIndependent
  multiRootCustomIgnoreOrderIndependent
  parseExcludesFiles
  extras
  ignoreOverGitignoreInRepo
  parentsExtras

end Tests.IgnoreDir
