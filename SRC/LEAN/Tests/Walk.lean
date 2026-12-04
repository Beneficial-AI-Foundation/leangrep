import CODE.Leangrep.Ignore.IO.Walk
import Tests.Harness
import CODE.Leangrep.Os.IO
import Tests.Os

/-!
Suite `walk`: the tests of `ripgrep/crates/ignore/src/walk.rs`, with Rust's names, over
temporary directories. `assert_paths` checks the serial walker only (the parallel walker is
out of scope). Besides the eleven PLAN.md P8.5 names, the walker options are ported here too:
`from_iter`, `max_filesize`, `symlinks`, `first_path_not_symlink`, `symlink_loop`.
Not ported: `same_file_system` (never, D-014) and `no_read_permissions` (needs an unreadable
`/root`, and its check is that `/root` itself is yielded, which `extras` covers with a
directory made unreadable).

P11.15c adds `nonUtf8Roots` (not a Rust test): roots and an explicit ignore file whose names
are not UTF-8, made by the fixture of `Tests/Os.lean`.
-/
namespace Tests.Walk
open Tests
open Leangrep.Ignore

def withTmp (body : String → TestM Unit) : TestM Unit := do
  let td ← IO.FS.createTempDir
  try body (← IO.FS.realPath td).toString finally IO.FS.removeDirAll td

def j := Pathutil.join

def wfile (path contents : String) : TestM Unit := IO.FS.writeFile path contents

def wfileSize (path : String) (size : Nat) : TestM Unit :=
  IO.FS.writeBinFile path ⟨Array.replicate size 0⟩

def mkdirp (path : String) : TestM Unit := IO.FS.createDirAll path

def symlink (src dst : String) : TestM Unit := do
  let _ ← IO.Process.run { cmd := "ln", args := #["-s", src, dst] }

/-- Every entry the walk yields, errors dropped. -/
partial def walkEntries (c : WalkConfig) (overrides : Override := .empty)
    (types : Types := .empty) : IO (Array DirEntry) := do
  let (w, _) ← IO.api.build c overrides types
  go w #[]
where
  go (w : Walk) (acc : Array DirEntry) : IO (Array DirEntry) := do
    match ← IO.api.next w with
    | (none, _) => return acc
    | (some (.ok d), w) => go w (acc.push d)
    | (some (.error _), w) => go w acc

/-- `walk_collect`: the paths below `pfx`, sorted, without `pfx` itself. -/
def walkCollect (pfx : String) (c : WalkConfig) : IO (List String) := do
  let ents ← walkEntries c
  let paths := ents.toList.filterMap fun d =>
    (Pathutil.stripPrefix pfx d.path).map (fun p => (Pathutil.stripPrefix "/" p).getD p)
  return (paths.filter (!·.isEmpty)).mergeSort

def assertPaths (name pfx : String) (c : WalkConfig) (expected : List String) : TestM Unit := do
  checkEq name (← walkCollect pfx c) expected.mergeSort

def builder (path : String) : WalkConfig := { paths := #[path] }

def noIgnores : TestM Unit := withTmp fun td => do
  mkdirp (j td "a/b/c"); mkdirp (j td "x/y")
  wfile (j td "a/b/foo") ""; wfile (j td "x/y/foo") ""
  assertPaths "no_ignores" td (builder td) ["x", "x/y", "x/y/foo", "a", "a/b", "a/b/foo", "a/b/c"]

/-- The tree of `custom_ignore` and its neighbours: `foo` ignored by the file `igname`. -/
def fooBarTree (td igname : String) : TestM Unit := do
  mkdirp (j td "a")
  wfile (j td igname) "foo"
  wfile (j td "foo") ""; wfile (j td "a/foo") ""
  wfile (j td "bar") ""; wfile (j td "a/bar") ""

def customIgnore : TestM Unit := withTmp fun td => do
  fooBarTree td ".customignore"
  assertPaths "custom_ignore" td
    { builder td with customIgnoreFilenames := #[".customignore"] } ["bar", "a", "a/bar"]

def customIgnoreExclusiveUse : TestM Unit := withTmp fun td => do
  fooBarTree td ".customignore"
  let c := builder td
  let ig : IgnoreOptions :=
    { c.ignore with ignore := false, gitIgnore := false, gitGlobal := false, gitExclude := false }
  let c := { c with customIgnoreFilenames := #[".customignore"], ignore := ig }
  assertPaths "custom_ignore_exclusive_use" td c ["bar", "a", "a/bar"]

def gitignore : TestM Unit := withTmp fun td => do
  mkdirp (j td ".git")
  fooBarTree td ".gitignore"
  assertPaths "gitignore" td (builder td) ["bar", "a", "a/bar"]

def explicitIgnore : TestM Unit := withTmp fun td => do
  let igpath := j td ".not-an-ignore"
  fooBarTree td ".not-an-ignore"
  let c := { builder td with ignoreFiles := #[igpath] }
  let (_, errs) ← IO.api.build c .empty .empty
  check "explicit_ignore add_ignore" errs.isEmpty
  assertPaths "explicit_ignore" td c ["bar", "a", "a/bar"]

def explicitIgnoreExclusiveUse : TestM Unit := withTmp fun td => do
  let igpath := j td ".not-an-ignore"
  fooBarTree td ".not-an-ignore"
  let c := { (builder td).standardFilters false with ignoreFiles := #[igpath] }
  let (_, errs) ← IO.api.build c .empty .empty
  check "explicit_ignore_exclusive_use add_ignore" errs.isEmpty
  assertPaths "explicit_ignore_exclusive_use" td c [".not-an-ignore", "bar", "a", "a/bar"]

def gitignoreParent : TestM Unit := withTmp fun td => do
  mkdirp (j td ".git"); mkdirp (j td "a")
  wfile (j td ".gitignore") "foo"
  wfile (j td "a/foo") ""; wfile (j td "a/bar") ""
  let root := j td "a"
  assertPaths "gitignore_parent" root (builder root) ["bar"]

/-- The tree of `max_depth` and `min_depth`. -/
def depthTree (td : String) : TestM Unit := do
  mkdirp (j td "a/b/c")
  wfile (j td "foo") ""; wfile (j td "a/foo") ""
  wfile (j td "a/b/foo") ""; wfile (j td "a/b/c/foo") ""

def allDepth : List String := ["a", "a/b", "a/b/c", "foo", "a/foo", "a/b/foo", "a/b/c/foo"]

def maxDepth : TestM Unit := withTmp fun td => do
  depthTree td
  let b := builder td
  assertPaths "max_depth none" td b allDepth
  assertPaths "max_depth 0" td (b.setMaxDepth (some 0)) []
  assertPaths "max_depth 1" td (b.setMaxDepth (some 1)) ["a", "foo"]
  assertPaths "max_depth 2" td (b.setMaxDepth (some 2)) ["a", "a/b", "foo", "a/foo"]

def minDepth : TestM Unit := withTmp fun td => do
  depthTree td
  let b := builder td
  assertPaths "min_depth none" td b allDepth
  assertPaths "min_depth 0" td (b.setMinDepth (some 0)) allDepth
  assertPaths "min_depth 1" td (b.setMinDepth (some 1)) allDepth
  assertPaths "min_depth 2" td (b.setMinDepth (some 2))
    ["a/b", "a/b/c", "a/b/c/foo", "a/b/foo", "a/foo"]
  assertPaths "min_depth 3" td (b.setMinDepth (some 3)) ["a/b/c", "a/b/c/foo", "a/b/foo"]
  assertPaths "min_depth 10" td (b.setMinDepth (some 10)) []
  assertPaths "min_depth 2 max_depth 1" td ((b.setMinDepth (some 2)).setMaxDepth (some 1))
    ["a/b", "a/foo"]

def maxFilesize : TestM Unit := withTmp fun td => do
  mkdirp (j td "a/b")
  wfileSize (j td "foo") 0; wfileSize (j td "bar") 400; wfileSize (j td "baz") 600
  wfileSize (j td "a/foo") 600; wfileSize (j td "a/bar") 500; wfileSize (j td "a/baz") 200
  let b := builder td
  assertPaths "max_filesize none" td b
    ["a", "a/b", "foo", "bar", "baz", "a/foo", "a/bar", "a/baz"]
  assertPaths "max_filesize 0" td { b with maxFilesize := some 0 } ["a", "a/b", "foo"]
  assertPaths "max_filesize 500" td { b with maxFilesize := some 500 }
    ["a", "a/b", "foo", "bar", "a/bar", "a/baz"]
  assertPaths "max_filesize 50000" td { b with maxFilesize := some 50000 }
    ["a", "a/b", "foo", "bar", "baz", "a/foo", "a/bar", "a/baz"]

def symlinks : TestM Unit := withTmp fun td => do
  mkdirp (j td "a/b")
  symlink (j td "a/b") (j td "z")
  wfile (j td "a/b/foo") ""
  let b := builder td
  assertPaths "symlinks" td b ["a", "a/b", "a/b/foo", "z"]
  assertPaths "symlinks follow" td { b with followLinks := true }
    ["a", "a/b", "a/b/foo", "z", "z/foo"]

def firstPathNotSymlink : TestM Unit := withTmp fun td => do
  mkdirp (j td "foo")
  let ents ← walkEntries (builder (j td "foo"))
  checkEq "first_path_not_symlink len" ents.size 1
  check "first_path_not_symlink" (ents.all (!·.pathIsSymlink))

def symlinkLoop : TestM Unit := withTmp fun td => do
  mkdirp (j td "a/b")
  symlink (j td "a") (j td "a/b/c")
  let b := builder td
  assertPaths "symlink_loop" td b ["a", "a/b", "a/b/c"]
  assertPaths "symlink_loop follow" td { b with followLinks := true } ["a", "a/b"]

def filter : TestM Unit := withTmp fun td => do
  mkdirp (j td "a/b/c"); mkdirp (j td "x/y")
  wfile (j td "a/b/foo") ""; wfile (j td "x/y/foo") ""
  assertPaths "filter none" td (builder td)
    ["x", "x/y", "x/y/foo", "a", "a/b", "a/b/foo", "a/b/c"]
  assertPaths "filter" td { builder td with filter := some (·.fileName != "a") }
    ["x", "x/y", "x/y/foo"]

def empty : TestM Unit := withTmp fun td => do
  assertPaths "empty" td {} []
  assertPaths "empty from_iter" td { paths := #[] } []

def fromIter : TestM Unit := withTmp fun td => do
  mkdirp (j td "a/b/c"); mkdirp (j td "d/e/f"); mkdirp (j td "x/y")
  wfile (j td "a/b/foo") ""; wfile (j td "d/e/f/foo") ""; wfile (j td "x/y/foo") ""
  assertPaths "from_iter" td { paths := #[j td "a", j td "d", j td "x"] }
    ["x", "x/y", "x/y/foo", "d", "d/e", "d/e/f", "d/e/f/foo", "a", "a/b", "a/b/foo", "a/b/c"]

/-- Checks beyond Rust's: order, depths, stdin, file roots, errors, sorting, overrides. -/
def extras : TestM Unit := withTmp fun td => do
  mkdirp (j td "d/sub")
  wfile (j td "d/b") ""; wfile (j td "d/a") ""; wfile (j td "d/sub/c") ""; wfile (j td "f") ""
  -- Depth first, each directory's entries right after it; depths from the root.
  let ents ← walkEntries { builder (j td "d") with sortByFileName := true }
  checkEq "sorted order" (ents.map (·.path)).toList
    [j td "d", j td "d/a", j td "d/b", j td "d/sub", j td "d/sub/c"]
  checkEq "depths" (ents.map (·.depth)).toList [0, 1, 1, 1, 2]
  check "dir type" (ents[0]!.isDir && ents[3]!.isDir && !ents[1]!.isDir)
  -- Paths in order; `-` is stdin; a file root is yielded even when it would be ignored.
  wfile (j td ".gitignore") "f"
  mkdirp (j td ".git")
  let ents ← walkEntries { paths := #[j td "f", "-", j td "d/a"] }
  checkEq "roots in order" (ents.map (·.path)).toList [j td "f", "<stdin>", j td "d/a"]
  check "stdin entry" (ents[1]!.isStdin && ents[1]!.fileType.isNone)
  check "file root depth 0" (ents[0]!.depth == 0 && ents[0]!.fileType == some .file)
  -- A root is never skipped, even when hidden.
  mkdirp (j td ".h/x")
  checkEq "hidden root" ((← walkEntries (builder (j td ".h"))).map (·.fileName)).toList [".h", "x"]
  -- A missing root is an error with its path, at depth 0.
  let (w, _) ← IO.api.build { paths := #[j td "missing"] } .empty .empty
  match ← IO.api.next w with
  | (some (.error e), w) =>
    check "missing root depth" (e.depth == some 0)
    check "missing root io" e.isIo
    check "missing root path" ((toString e).startsWith (j td "missing"))
    check "missing root then end" (← IO.api.next w).1.isNone
  | _ => fail "missing root" "expected an error"
  -- A directory symlinked as the root is walked, but its entry stays a link.
  symlink (j td "d") (j td "ln")
  let ents ← walkEntries (builder (j td "ln"))
  checkEq "symlinked root count" ents.size 5
  check "symlinked root is link" ents[0]!.pathIsSymlink
  -- Overrides and types reach the matcher.
  let .ok ov := (OverrideBuilder.new td).add "!b" >>= OverrideBuilder.build
    | fail "override" "build failed"
  let names (es : Array DirEntry) := (es.map (·.fileName)).toList.mergeSort
  checkEq "override" (names (← walkEntries (builder (j td "d")) ov)) ["a", "c", "d", "sub"]
  let .ok tb := TypesBuilder.new.add "cee" "c" | fail "types" "add failed"
  let .ok ty := (tb.select "cee").build | fail "types" "build failed"
  checkEq "types" (names (← walkEntries (builder (j td "d")) .empty ty)) ["c", "d", "sub"]
  -- An add_ignore file that does not exist is reported by build.
  let (_, errs) ← IO.api.build { ignoreFiles := #[j td "nope"] } .empty .empty
  checkEq "add_ignore missing" errs.size 1
  -- A directory that cannot be read: the entry is yielded, then an error.
  mkdirp (j td "locked/in")
  let _ ← IO.Process.run { cmd := "chmod", args := #["000", j td "locked"] }
  try
    let (w, _) ← IO.api.build (builder (j td "locked")) .empty .empty
    let (r1, w) ← IO.api.next w
    let (r2, _) ← IO.api.next w
    let euid ← IO.Process.run { cmd := "id", args := #["-u"] }
    if euid.trimAscii.toString == "0" then skip 2  -- root reads it anyway
    else
      check "no_read_permissions entry" (r1 matches some (.ok _))
      check "no_read_permissions error" (r2 matches some (.error _))
  finally
    let _ ← IO.Process.run { cmd := "chmod", args := #["755", j td "locked"] }

/-- P10R.2: a path that does not resolve is never stdout, and is not an error. -/
def pathEqualsDangling : TestM Unit := withTmp fun td => do
  wfile (j td "f") "x"
  symlink (j td "nonexistent") (j td "broken")
  symlink (j td "self") (j td "self")
  let ent (p : String) : DirEntry := { path := j td p, fileType := some .symlink, depth := 1 }
  let stdout ← Leangrep.Os.IO.fileId (j td "f")
  check "path_equals dangling" ((← pathEquals (ent "broken") stdout) matches .ok false)
  check "path_equals self loop" ((← pathEquals (ent "self") stdout) matches .ok false)
  check "path_equals same file" ((← pathEquals (ent "f") stdout) matches .ok true)
  -- P12R.4: a hard link is the same file; a link that is not followed is not (its own inode
  -- differs), and a followed one (type `file`) is; a distinct file is not.
  let _ ← IO.Process.run { cmd := "ln", args := #[j td "f", j td "hard"] }
  symlink (j td "f") (j td "soft")
  wfile (j td "g") "x"
  let entTy (p : String) (t : IO.FS.FileType) : DirEntry := { path := j td p, fileType := some t, depth := 1 }
  check "path_equals hard link" ((← pathEquals (entTy "hard" .file) stdout) matches .ok true)
  check "path_equals link not followed" ((← pathEquals (entTy "soft" .symlink) stdout) matches .ok false)
  check "path_equals link followed" ((← pathEquals (entTy "soft" .file) stdout) matches .ok true)
  check "path_equals other file" ((← pathEquals (entTy "g" .file) stdout) matches .ok false)

/-- P11.15c: a root, and an `add_ignore` file, with a name that is not UTF-8 (`Os.decode`d
bytes). The walk finds the root's children by their own names, a root that is a link is
followed, and the ignore file is read: `foo\xffbar` of the fixture holds `foo`. -/
def nonUtf8Roots : TestM Unit := Tests.Os.withFixture fun dir => do
  let d := Tests.Os.at_ dir Tests.Os.nameD
  -- A directory `d\x80`, listed through the shim because Lean's `readDir` cannot open it.
  assertPaths "non-UTF-8 root: d\\x80" dir (builder d) [Tests.Os.nameD, j Tests.Os.nameD "in"]
  -- The link `lnk` to it: the root is followed, and its children found through the link.
  assertPaths "non-UTF-8 root: link to d\\x80" dir (builder (Tests.Os.at_ dir "lnk"))
    ["lnk", "lnk/in"]
  -- A file with such a name is one entry.
  assertPaths "non-UTF-8 root: file foo\\xffbar" dir (builder (Tests.Os.at_ dir Tests.Os.nameFoo))
    [Tests.Os.nameFoo]
  assertPaths "non-UTF-8 root: file U+10FFFF" dir (builder (Tests.Os.at_ dir Tests.Os.nameAstral))
    [Tests.Os.nameAstral]
  -- Two roots at once, the second a directory.
  assertPaths "non-UTF-8 roots: two" dir
    { builder (Tests.Os.at_ dir Tests.Os.nameFoo) with paths := #[Tests.Os.at_ dir Tests.Os.nameFoo, d] }
    [Tests.Os.nameFoo, Tests.Os.nameD, j Tests.Os.nameD "in"]
  -- The entries are directories or files as the file system says.
  let ents ← walkEntries (builder d)
  checkEq "non-UTF-8 root: types" (ents.map (·.isDir)).toList [true, false]
  -- A missing root with such a name is an error entry, not a crash.
  let (w, _) ← IO.api.build (builder (Tests.Os.at_ dir Tests.Os.nameMissing)) .empty .empty
  match ← IO.api.next w with
  | (some (.error _), _) => pass
  | _ => fail "non-UTF-8 root: missing" "expected an error"
  -- `add_ignore` of a file whose name is not UTF-8.
  withTmp fun td => do
    fooBarTree td ".unused"
    let ig := Tests.Os.at_ dir Tests.Os.nameFoo
    let c := { builder td with ignoreFiles := #[ig] }
    let (_, errs) ← IO.api.build c .empty .empty
    check "non-UTF-8 add_ignore: no error" errs.isEmpty
    assertPaths "non-UTF-8 add_ignore" td c ["bar", "a", "a/bar"]
    let c := { builder td with ignoreFiles := #[Tests.Os.at_ dir Tests.Os.nameMissing] }
    let (_, errs) ← IO.api.build c .empty .empty
    checkEq "non-UTF-8 add_ignore: a missing file is one error" errs.size 1

def run : TestM Unit := do
  noIgnores
  customIgnore
  customIgnoreExclusiveUse
  gitignore
  explicitIgnore
  explicitIgnoreExclusiveUse
  gitignoreParent
  maxDepth
  minDepth
  maxFilesize
  symlinks
  firstPathNotSymlink
  symlinkLoop
  filter
  empty
  fromIter
  extras
  pathEqualsDangling
  nonUtf8Roots

end Tests.Walk
