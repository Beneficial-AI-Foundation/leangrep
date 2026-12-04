import CODE.Leangrep.Walkdir
import Tests.Harness
import Tests.Os

/-!
Suite `walkdir`: the tests of `walkdir-2.5.0/src/tests/recursive.rs` that the port can run
(PLAN.md P11.9b), with Rust's names, in Rust's order, over temporary directories. The helpers
are `src/tests/util.rs`'s: `Dir` (`tmp`, `mkdirp`, `touch`, `touch_all`, `symlink_file`,
`symlink_dir`), `RecursiveResults` (`ents`, `errs`, `paths`, `sorted_paths`, `sorted_ents`,
`assert_no_errors`) and `run_recursive`. Every check is named `<rust test>: <what>`.

Each Rust `assert!` and `assert_eq!` is one check, with these differences:
- Every `metadata()` assertion is left out: `DirEntry::metadata` is not ported
  (`Leangrep/Walkdir.lean` header). The other assertions of the same test stay.
- `sorted_ents` orders by `Path::cmp`, which compares component by component (so `d/a/zzz`
  sorts before `d/a-link`, where a byte sort would put it after); `sortedEnts` does the same.
- `symlink_file` and `symlink_dir` are one function: on Unix Rust makes both with `symlink`.
  Rust has no `readlink` helper in util.rs; `read_link` runs `readlink`, as Lean has no call.
- `nested`'s expected paths are the prefixes of its path, built by a loop instead of written
  out as 26 literals; the values are the same.
- `regression_skip_current_dir` has no `max_open(1)` (the port reads a directory whole), and
  Rust's version asserts nothing, since its failure was a panic. This one also checks that the
  walk goes on after the two `skip_current_dir` calls (it yields the other branch, at depths
  2 then 3, then ends) and that a third call on the finished walk changes nothing.

Not ported, 11 of the 48 tests, each for a reason in `Leangrep/Walkdir.lean`'s header or
D-027:
- `send_sync_traits`: Rust traits (`Send`, `Sync`).
- `nested_small_max_open`, `sort_max_open`: `max_open`; the Lean walker reads a directory whole.
- `contents_first`: not ported.
- `same_file_system`: never (D-014: Lean cannot read device numbers).
- `filter_entry`: `FilterEntry` (the ignore walker filters itself).
- `sort_by`, `sort_by_key`: only `sort_by_file_name` is ported.
- `broken_sym_root_dir_nofollow_and_root_nofollow`, `broken_sym_root_dir_follow_and_root_nofollow`,
  `sym_root_dir_nofollow_root_nofollow`: `follow_root_links(false)`; the port always follows a
  root that is a link.
-/
namespace Tests.Walkdir
open Tests
open Leangrep.Walkdir

/-- util.rs `Dir`: a fresh temporary directory; paths given to its functions are relative to it. -/
structure Dir where
  path : String
  /-- `path`'s last component, from the standard library, for the `file_name` checks. -/
  name : String

namespace Dir

/-- `Dir::join`. -/
def join (d : Dir) (p : String) : String := d.path ++ "/" ++ p

def mkdirp (d : Dir) (p : String) : IO Unit := IO.FS.createDirAll (d.join p)

def touch (d : Dir) (p : String) : IO Unit := IO.FS.writeFile (d.join p) ""

def touchAll (d : Dir) (ps : List String) : IO Unit := ps.forM d.touch

/-- `symlink_file` and `symlink_dir`: both paths are joined to the directory, so the link holds
an absolute target (`src` need not exist). -/
def symlink (d : Dir) (src linkName : String) : IO Unit := do
  let _ ← IO.Process.run { cmd := "ln", args := #["-s", d.join src, d.join linkName] }

end Dir

/-- `Dir::tmp`, and the removal that `TempDir`'s `Drop` does. -/
def withDir (body : Dir → TestM Unit) : TestM Unit := do
  let td ← IO.FS.createTempDir
  try body ⟨(← IO.FS.realPath td).toString, td.fileName.getD ""⟩ finally IO.FS.removeDirAll td

/-- `fs::read_link`. A path that is not a link gives `""` (and `readlink`'s status is not
looked at), so the check that uses it fails instead of the whole suite stopping on an exception. -/
def readLink (path : String) : IO String := do
  return (← IO.Process.output { cmd := "readlink", args := #[path] }).stdout.trimAscii.toString

/-- `Path::cmp`: compare component by component. -/
def pathLt (a b : String) : Bool :=
  let components (p : String) := (p.splitOn "/").filter (!·.isEmpty)
  decide (components a < components b)

/-- util.rs `RecursiveResults`. -/
structure RecursiveResults where
  ents : Array DirEntry := #[]
  errs : Array Error := #[]

namespace RecursiveResults

/-- `assert_no_errors`. -/
def assertNoErrors (r : RecursiveResults) (t : String) : TestM Unit :=
  check s!"{t}: assert_no_errors" r.errs.isEmpty s!"expected to find no errors, but found: {repr r.errs}"

def paths (r : RecursiveResults) : List String := (r.ents.map (·.path)).toList

/-- `sorted_ents`: by full path, as `Path::cmp`. -/
def sortedEnts (r : RecursiveResults) : Array DirEntry :=
  (r.ents.toList.mergeSort fun a b => !pathLt b.path a.path).toArray

def sortedPaths (r : RecursiveResults) : List String := (r.sortedEnts.map (·.path)).toList

end RecursiveResults

/-- `run_recursive`: drain a walk into its entries and its errors. -/
partial def runRecursive (w : WalkDir) : IO RecursiveResults := go w.intoIter {}
where
  go (it : IntoIter) (r : RecursiveResults) : IO RecursiveResults := do
    match ← it.next with
    | (none, _) => return r
    | (some (.ok e), it) => go it { r with ents := r.ents.push e }
    | (some (.error e), it) => go it { r with errs := r.errs.push e }

def ck (t what : String) (ok : Bool) : TestM Unit := check s!"{t}: {what}" ok

def ckEq [BEq α] [Repr α] (t what : String) (actual expected : α) : TestM Unit :=
  checkEq s!"{t}: {what}" actual expected

/-- `ents[i]`. Rust panics on a missing one; here the test fails and goes on with a default. -/
def entAt (t : String) (ents : Array DirEntry) (i : Nat) : TestM DirEntry := do
  match ents[i]? with
  | some e => return e
  | none => fail s!"{t}: ents[{i}]" s!"missing, {ents.size} entries"; return default

/-- `file_type().is_symlink()`, `.is_file()` and `.is_dir()`, each expected as given. -/
def fileType (t : String) (e : DirEntry) (sym file dir : Bool) : TestM Unit := do
  ckEq t "file_type is_symlink" (e.ty == .symlink) sym
  ckEq t "file_type is_file" (e.ty == .file) file
  ckEq t "file_type is_dir" (e.ty == .dir) dir

/-- `Error::io_error().is_some()`. -/
def isIoError (e : Error) : Bool := match e.inner with | .io .. => true | .loop .. => false

/-- The path and the names of `nested` and the tests like it. -/
def nestedPath : String := "a/b/c/d/e/f/g/h/i/j/k/l/m/n/o/p/q/r/s/t/u/v/w/x/y/z"

def empty (t : String) : TestM Unit := withDir fun dir => do
  let r ← runRecursive (WalkDir.new dir.path)
  r.assertNoErrors t
  ckEq t "len" r.ents.size 1
  let ent ← entAt t r.ents 0
  ck t "file_type is_dir" (ent.ty == .dir)
  ck t "!path_is_symlink" (!ent.pathIsSymlink)
  ckEq t "depth" ent.depth 0
  ckEq t "path" ent.path dir.path
  ckEq t "file_name" ent.fileName dir.name

def emptyFollow (t : String) : TestM Unit := withDir fun dir => do
  let r ← runRecursive ((WalkDir.new dir.path).followLinks true)
  r.assertNoErrors t
  ckEq t "len" r.ents.size 1
  let ent ← entAt t r.ents 0
  ck t "file_type is_dir" (ent.ty == .dir)
  ck t "!path_is_symlink" (!ent.pathIsSymlink)
  ckEq t "depth" ent.depth 0
  ckEq t "path" ent.path dir.path
  ckEq t "file_name" ent.fileName dir.name

def emptyFile (t : String) : TestM Unit := withDir fun dir => do
  dir.touch "a"
  let r ← runRecursive (WalkDir.new (dir.join "a"))
  r.assertNoErrors t
  ckEq t "len" r.ents.size 1
  let ent ← entAt t r.ents 0
  ck t "file_type is_file" (ent.ty == .file)
  ck t "!path_is_symlink" (!ent.pathIsSymlink)
  ckEq t "depth" ent.depth 0
  ckEq t "path" ent.path (dir.join "a")
  ckEq t "file_name" ent.fileName "a"

def emptyFileFollow (t : String) : TestM Unit := withDir fun dir => do
  dir.touch "a"
  let r ← runRecursive ((WalkDir.new (dir.join "a")).followLinks true)
  r.assertNoErrors t
  ckEq t "len" r.ents.size 1
  let ent ← entAt t r.ents 0
  ck t "file_type is_file" (ent.ty == .file)
  ck t "!path_is_symlink" (!ent.pathIsSymlink)
  ckEq t "depth" ent.depth 0
  ckEq t "path" ent.path (dir.join "a")
  ckEq t "file_name" ent.fileName "a"

def oneDir (t : String) : TestM Unit := withDir fun dir => do
  dir.mkdirp "a"
  let r ← runRecursive (WalkDir.new dir.path)
  r.assertNoErrors t
  ckEq t "len" r.ents.size 2
  let ent ← entAt t r.ents 1
  ckEq t "path" ent.path (dir.join "a")
  ckEq t "depth" ent.depth 1
  ckEq t "file_name" ent.fileName "a"
  ck t "file_type is_dir" (ent.ty == .dir)

def oneFile (t : String) : TestM Unit := withDir fun dir => do
  dir.touch "a"
  let r ← runRecursive (WalkDir.new dir.path)
  r.assertNoErrors t
  ckEq t "len" r.ents.size 2
  let ent ← entAt t r.ents 1
  ckEq t "path" ent.path (dir.join "a")
  ckEq t "depth" ent.depth 1
  ckEq t "file_name" ent.fileName "a"
  ck t "file_type is_file" (ent.ty == .file)

def oneDirOneFile (t : String) : TestM Unit := withDir fun dir => do
  dir.mkdirp "foo"
  dir.touch "foo/a"
  let r ← runRecursive (WalkDir.new dir.path)
  r.assertNoErrors t
  ckEq t "sorted_paths" r.sortedPaths [dir.path, dir.join "foo", dir.join "foo/a"]

def manyFiles (t : String) : TestM Unit := withDir fun dir => do
  dir.mkdirp "foo"
  dir.touchAll ["foo/a", "foo/b", "foo/c"]
  let r ← runRecursive (WalkDir.new dir.path)
  r.assertNoErrors t
  ckEq t "sorted_paths" r.sortedPaths
    [dir.path, dir.join "foo", dir.join "foo/a", dir.join "foo/b", dir.join "foo/c"]

def manyDirs (t : String) : TestM Unit := withDir fun dir => do
  dir.mkdirp "foo/a"
  dir.mkdirp "foo/b"
  dir.mkdirp "foo/c"
  let r ← runRecursive (WalkDir.new dir.path)
  r.assertNoErrors t
  ckEq t "sorted_paths" r.sortedPaths
    [dir.path, dir.join "foo", dir.join "foo/a", dir.join "foo/b", dir.join "foo/c"]

def manyMixed (t : String) : TestM Unit := withDir fun dir => do
  dir.mkdirp "foo/a"
  dir.mkdirp "foo/c"
  dir.mkdirp "foo/e"
  dir.touchAll ["foo/b", "foo/d", "foo/f"]
  let r ← runRecursive (WalkDir.new dir.path)
  r.assertNoErrors t
  ckEq t "sorted_paths" r.sortedPaths
    [dir.path, dir.join "foo", dir.join "foo/a", dir.join "foo/b", dir.join "foo/c",
     dir.join "foo/d", dir.join "foo/e", dir.join "foo/f"]

/-- Every prefix of `nestedPath` that ends at a component: `a`, `a/b`, ... -/
def nestedPrefixes : List String :=
  (nestedPath.splitOn "/").foldl (fun acc c =>
    acc ++ [match acc.getLast? with | some p => p ++ "/" ++ c | none => c]) []

def nested (t : String) : TestM Unit := withDir fun dir => do
  dir.mkdirp nestedPath
  dir.touch (nestedPath ++ "/A")
  let r ← runRecursive (WalkDir.new dir.path)
  r.assertNoErrors t
  ckEq t "sorted_paths" r.sortedPaths
    ([dir.path] ++ nestedPrefixes.map dir.join ++ [dir.join (nestedPath ++ "/A")])

def siblings (t : String) : TestM Unit := withDir fun dir => do
  dir.mkdirp "foo"
  dir.mkdirp "bar"
  dir.touchAll ["foo/a", "foo/b"]
  dir.touchAll ["bar/a", "bar/b"]
  let r ← runRecursive (WalkDir.new dir.path)
  r.assertNoErrors t
  ckEq t "sorted_paths" r.sortedPaths
    [dir.path, dir.join "bar", dir.join "bar/a", dir.join "bar/b",
     dir.join "foo", dir.join "foo/a", dir.join "foo/b"]

def symRootFileNofollow (t : String) : TestM Unit := withDir fun dir => do
  dir.touch "a"
  dir.symlink "a" "a-link"
  let r ← runRecursive (WalkDir.new (dir.join "a-link"))
  r.assertNoErrors t
  let ents := r.sortedEnts
  ckEq t "len" ents.size 1
  let link ← entAt t ents 0
  ckEq t "path" link.path (dir.join "a-link")
  ck t "path_is_symlink" link.pathIsSymlink
  ckEq t "read_link" (← readLink link.path) (dir.join "a")
  ckEq t "depth" link.depth 0
  fileType t link true false false

def symRootFileFollow (t : String) : TestM Unit := withDir fun dir => do
  dir.touch "a"
  dir.symlink "a" "a-link"
  let r ← runRecursive ((WalkDir.new (dir.join "a-link")).followLinks true)
  r.assertNoErrors t
  let ents := r.sortedEnts
  let link ← entAt t ents 0
  ckEq t "path" link.path (dir.join "a-link")
  ck t "path_is_symlink" link.pathIsSymlink
  ckEq t "read_link" (← readLink link.path) (dir.join "a")
  ckEq t "depth" link.depth 0
  fileType t link false true false

def brokenSymRootDirRootIsAlwaysFollowed (t : String) : TestM Unit := withDir fun dir => do
  dir.symlink "broken" "a-link"
  for followSymlinks in [true, false] do
    let r ← runRecursive ((WalkDir.new (dir.join "a-link")).followLinks followSymlinks)
    ck t s!"sorted_ents is_empty (follow_links {followSymlinks})" r.sortedEnts.isEmpty
    ckEq t s!"errs len, a broken symlink in roots cannot be traversed, they are always followed (follow_links {followSymlinks})"
      r.errs.size 1

def symRootDirNofollowRootFollow (t : String) : TestM Unit := withDir fun dir => do
  dir.mkdirp "a"
  dir.symlink "a" "a-link"
  dir.touch "a/zzz"
  let r ← runRecursive (WalkDir.new (dir.join "a-link"))
  r.assertNoErrors t
  let ents := r.sortedEnts
  ckEq t "len" ents.size 2
  let link ← entAt t ents 0
  ckEq t "path" link.path (dir.join "a-link")
  ck t "path_is_symlink" link.pathIsSymlink
  ckEq t "read_link" (← readLink link.path) (dir.join "a")
  ckEq t "depth" link.depth 0
  fileType t link true false false
  let linkZzz ← entAt t ents 1
  ckEq t "link_zzz path" linkZzz.path (dir.join "a-link/zzz")
  ck t "!link_zzz path_is_symlink" (!linkZzz.pathIsSymlink)

def symRootDirFollow (t : String) : TestM Unit := withDir fun dir => do
  dir.mkdirp "a"
  dir.symlink "a" "a-link"
  dir.touch "a/zzz"
  let r ← runRecursive ((WalkDir.new (dir.join "a-link")).followLinks true)
  r.assertNoErrors t
  let ents := r.sortedEnts
  ckEq t "len" ents.size 2
  let link ← entAt t ents 0
  ckEq t "path" link.path (dir.join "a-link")
  ck t "path_is_symlink" link.pathIsSymlink
  ckEq t "read_link" (← readLink link.path) (dir.join "a")
  ckEq t "depth" link.depth 0
  fileType t link false false true
  let linkZzz ← entAt t ents 1
  ckEq t "link_zzz path" linkZzz.path (dir.join "a-link/zzz")
  ck t "!link_zzz path_is_symlink" (!linkZzz.pathIsSymlink)

def symFileNofollow (t : String) : TestM Unit := withDir fun dir => do
  dir.touch "a"
  dir.symlink "a" "a-link"
  let r ← runRecursive (WalkDir.new dir.path)
  r.assertNoErrors t
  let ents := r.sortedEnts
  ckEq t "len" ents.size 3
  let src ← entAt t ents 1
  let link ← entAt t ents 2
  ckEq t "src path" src.path (dir.join "a")
  ckEq t "link path" link.path (dir.join "a-link")
  ck t "!src path_is_symlink" (!src.pathIsSymlink)
  ck t "link path_is_symlink" link.pathIsSymlink
  ckEq t "read_link" (← readLink link.path) (dir.join "a")
  ckEq t "src depth" src.depth 1
  ckEq t "link depth" link.depth 1
  ck t "src file_type is_file" (src.ty == .file)
  fileType t link true false false

def symFileFollow (t : String) : TestM Unit := withDir fun dir => do
  dir.touch "a"
  dir.symlink "a" "a-link"
  let r ← runRecursive ((WalkDir.new dir.path).followLinks true)
  r.assertNoErrors t
  let ents := r.sortedEnts
  ckEq t "len" ents.size 3
  let src ← entAt t ents 1
  let link ← entAt t ents 2
  ckEq t "src path" src.path (dir.join "a")
  ckEq t "link path" link.path (dir.join "a-link")
  ck t "!src path_is_symlink" (!src.pathIsSymlink)
  ck t "link path_is_symlink" link.pathIsSymlink
  ckEq t "read_link" (← readLink link.path) (dir.join "a")
  ckEq t "src depth" src.depth 1
  ckEq t "link depth" link.depth 1
  ck t "src file_type is_file" (src.ty == .file)
  fileType t link false true false

def symDirNofollow (t : String) : TestM Unit := withDir fun dir => do
  dir.mkdirp "a"
  dir.symlink "a" "a-link"
  dir.touch "a/zzz"
  let r ← runRecursive (WalkDir.new dir.path)
  r.assertNoErrors t
  let ents := r.sortedEnts
  ckEq t "len" ents.size 4
  let src ← entAt t ents 1
  let link ← entAt t ents 3
  ckEq t "src path" src.path (dir.join "a")
  ckEq t "link path" link.path (dir.join "a-link")
  ck t "!src path_is_symlink" (!src.pathIsSymlink)
  ck t "link path_is_symlink" link.pathIsSymlink
  ckEq t "read_link" (← readLink link.path) (dir.join "a")
  ckEq t "src depth" src.depth 1
  ckEq t "link depth" link.depth 1
  ck t "src file_type is_dir" (src.ty == .dir)
  fileType t link true false false

def symDirFollow (t : String) : TestM Unit := withDir fun dir => do
  dir.mkdirp "a"
  dir.symlink "a" "a-link"
  dir.touch "a/zzz"
  let r ← runRecursive ((WalkDir.new dir.path).followLinks true)
  r.assertNoErrors t
  let ents := r.sortedEnts
  ckEq t "len" ents.size 5
  let src ← entAt t ents 1
  let link ← entAt t ents 3
  ckEq t "src path" src.path (dir.join "a")
  ckEq t "link path" link.path (dir.join "a-link")
  ck t "!src path_is_symlink" (!src.pathIsSymlink)
  ck t "link path_is_symlink" link.pathIsSymlink
  ckEq t "read_link" (← readLink link.path) (dir.join "a")
  ckEq t "src depth" src.depth 1
  ckEq t "link depth" link.depth 1
  ck t "src file_type is_dir" (src.ty == .dir)
  fileType t link false false true
  let srcZzz ← entAt t ents 2
  let linkZzz ← entAt t ents 4
  ckEq t "src_zzz path" srcZzz.path (dir.join "a/zzz")
  ckEq t "link_zzz path" linkZzz.path (dir.join "a-link/zzz")
  ck t "!src_zzz path_is_symlink" (!srcZzz.pathIsSymlink)
  ck t "!link_zzz path_is_symlink" (!linkZzz.pathIsSymlink)

def symNoloop (t : String) : TestM Unit := withDir fun dir => do
  dir.mkdirp "a/b/c"
  dir.symlink "a" "a/b/c/a-link"
  let r ← runRecursive (WalkDir.new dir.path)
  -- There's no loop if we aren't following symlinks.
  r.assertNoErrors t
  ckEq t "len" r.ents.size 5

def symLoopDetect (t : String) : TestM Unit := withDir fun dir => do
  dir.mkdirp "a/b/c"
  dir.symlink "a" "a/b/c/a-link"
  let r ← runRecursive ((WalkDir.new dir.path).followLinks true)
  ckEq t "ents len" r.sortedEnts.size 4
  ckEq t "errs len" r.errs.size 1
  match r.errs[0]? with
  | none => fail s!"{t}: errs[0]" "missing"
  | some err =>
    ckEq t "err path" err.path (some (dir.join "a/b/c/a-link"))
    ckEq t "err loop_ancestor" err.loopAncestor (some (dir.join "a"))
    ckEq t "err depth" err.depth 4
    ck t "err io_error is_none" (!isIoError err)

def symSelfLoopNoError (t : String) : TestM Unit := withDir fun dir => do
  dir.symlink "a" "a"
  let r ← runRecursive (WalkDir.new dir.path)
  -- No errors occur because even though the symlink points to nowhere, it
  -- is never followed, and thus no error occurs.
  r.assertNoErrors t
  ckEq t "len" r.ents.size 2
  let ent ← entAt t r.ents 1
  ckEq t "path" ent.path (dir.join "a")
  ck t "path_is_symlink" ent.pathIsSymlink
  fileType t ent true false false

def symFileSelfLoopIoError (t : String) : TestM Unit := withDir fun dir => do
  dir.symlink "a" "a"
  let r ← runRecursive ((WalkDir.new dir.path).followLinks true)
  ckEq t "ents len" r.sortedEnts.size 1
  ckEq t "errs len" r.errs.size 1
  match r.errs[0]? with
  | none => fail s!"{t}: errs[0]" "missing"
  | some err =>
    ckEq t "err path" err.path (some (dir.join "a"))
    ckEq t "err depth" err.depth 1
    ck t "err loop_ancestor is_none" err.loopAncestor.isNone
    ck t "err io_error is_some" (isIoError err)

def symDirSelfLoopIoError (t : String) : TestM Unit := withDir fun dir => do
  dir.symlink "a" "a"
  let r ← runRecursive ((WalkDir.new dir.path).followLinks true)
  ckEq t "ents len" r.sortedEnts.size 1
  ckEq t "errs len" r.errs.size 1
  match r.errs[0]? with
  | none => fail s!"{t}: errs[0]" "missing"
  | some err =>
    ckEq t "err path" err.path (some (dir.join "a"))
    ckEq t "err depth" err.depth 1
    ck t "err loop_ancestor is_none" err.loopAncestor.isNone
    ck t "err io_error is_some" (isIoError err)

def minDepth1 (t : String) : TestM Unit := withDir fun dir => do
  dir.mkdirp "a/b"
  let r ← runRecursive ((WalkDir.new dir.path).minDepth 1)
  r.assertNoErrors t
  ckEq t "sorted_paths" r.sortedPaths [dir.join "a", dir.join "a/b"]

def minDepth2 (t : String) : TestM Unit := withDir fun dir => do
  dir.mkdirp "a/b"
  let r ← runRecursive ((WalkDir.new dir.path).minDepth 2)
  r.assertNoErrors t
  ckEq t "sorted_paths" r.sortedPaths [dir.join "a/b"]

def maxDepth0 (t : String) : TestM Unit := withDir fun dir => do
  dir.mkdirp "a/b"
  let r ← runRecursive ((WalkDir.new dir.path).maxDepth 0)
  r.assertNoErrors t
  ckEq t "sorted_paths" r.sortedPaths [dir.path]

def maxDepth1 (t : String) : TestM Unit := withDir fun dir => do
  dir.mkdirp "a/b"
  let r ← runRecursive ((WalkDir.new dir.path).maxDepth 1)
  r.assertNoErrors t
  ckEq t "sorted_paths" r.sortedPaths [dir.path, dir.join "a"]

def maxDepth2 (t : String) : TestM Unit := withDir fun dir => do
  dir.mkdirp "a/b"
  let r ← runRecursive ((WalkDir.new dir.path).maxDepth 2)
  r.assertNoErrors t
  ckEq t "sorted_paths" r.sortedPaths [dir.path, dir.join "a", dir.join "a/b"]

-- FIXME (Rust's comment): This test seems wrong. It should return nothing!
def minMaxDepthDiffNada (t : String) : TestM Unit := withDir fun dir => do
  dir.mkdirp "a/b/c"
  let r ← runRecursive (((WalkDir.new dir.path).minDepth 3).maxDepth 2)
  r.assertNoErrors t
  ckEq t "sorted_paths" r.sortedPaths [dir.join "a/b/c"]

def minMaxDepthDiff0 (t : String) : TestM Unit := withDir fun dir => do
  dir.mkdirp "a/b/c"
  let r ← runRecursive (((WalkDir.new dir.path).minDepth 2).maxDepth 2)
  r.assertNoErrors t
  ckEq t "sorted_paths" r.sortedPaths [dir.join "a/b"]

def minMaxDepthDiff1 (t : String) : TestM Unit := withDir fun dir => do
  dir.mkdirp "a/b/c"
  let r ← runRecursive (((WalkDir.new dir.path).minDepth 1).maxDepth 2)
  r.assertNoErrors t
  ckEq t "sorted_paths" r.sortedPaths [dir.join "a", dir.join "a/b"]

def skipCurrentDir (t : String) : TestM Unit := withDir fun dir => do
  dir.mkdirp "foo/bar/baz"
  dir.mkdirp "quux"
  let mut paths : Array String := #[]
  let mut it := (WalkDir.new dir.path).intoIter
  repeat
    let (r, it') ← it.next
    it := it'
    match r with
    | none => break
    | some (.error e) => fail s!"{t}: unwrap" s!"{e}"
    | some (.ok ent) =>
      paths := paths.push ent.path
      if ent.fileName == "bar" then it := it.skipCurrentDir
  let sorted := paths.toList.mergeSort fun a b => !pathLt b a
  ckEq t "paths" sorted [dir.path, dir.join "foo", dir.join "foo/bar", dir.join "quux"]

def sortByFileName (t : String) : TestM Unit := withDir fun dir => do
  dir.mkdirp "foo/bar/baz/abc"
  dir.mkdirp "quux"
  let r ← runRecursive ((WalkDir.new dir.path).sortByFileName true)
  r.assertNoErrors t
  ckEq t "paths" r.paths
    [dir.path, dir.join "foo", dir.join "foo/bar", dir.join "foo/bar/baz",
     dir.join "foo/bar/baz/abc", dir.join "quux"]

def regressionSkipCurrentDir (t : String) : TestM Unit := withDir fun dir => do
  dir.mkdirp "foo/a/b"
  dir.mkdirp "foo/1/2"
  let mut wd := (WalkDir.new dir.path).intoIter
  for _ in [0:4] do
    wd := (← wd.next).2
  wd := wd.skipCurrentDir
  wd := wd.skipCurrentDir
  -- Rust's test ends here, at `wd.next()`. What it means by "harmless", as checks: the walk
  -- yields the other branch of `foo` (depths 2, 3) and ends; a skip on a finished walk is a no-op.
  let mut depths : Array Nat := #[]
  let mut errs := 0
  repeat
    let (r, wd') ← wd.next
    wd := wd'
    match r with
    | none => break
    | some (.error _) => errs := errs + 1
    | some (.ok ent) => depths := depths.push ent.depth
  ckEq t "depths after the skips" depths.toList [2, 3]
  ckEq t "errors after the skips" errs 0
  ck t "skip_current_dir on a finished walk" (← wd.skipCurrentDir.next).1.isNone

/-- Rust's tests, by name, in Rust's order. Each is run with its name, which prefixes its checks. -/
def tests : List (String × (String → TestM Unit)) := [
  ("empty", empty),
  ("empty_follow", emptyFollow),
  ("empty_file", emptyFile),
  ("empty_file_follow", emptyFileFollow),
  ("one_dir", oneDir),
  ("one_file", oneFile),
  ("one_dir_one_file", oneDirOneFile),
  ("many_files", manyFiles),
  ("many_dirs", manyDirs),
  ("many_mixed", manyMixed),
  ("nested", nested),
  ("siblings", siblings),
  ("sym_root_file_nofollow", symRootFileNofollow),
  ("sym_root_file_follow", symRootFileFollow),
  ("broken_sym_root_dir_root_is_always_followed", brokenSymRootDirRootIsAlwaysFollowed),
  ("sym_root_dir_nofollow_root_follow", symRootDirNofollowRootFollow),
  ("sym_root_dir_follow", symRootDirFollow),
  ("sym_file_nofollow", symFileNofollow),
  ("sym_file_follow", symFileFollow),
  ("sym_dir_nofollow", symDirNofollow),
  ("sym_dir_follow", symDirFollow),
  ("sym_noloop", symNoloop),
  ("sym_loop_detect", symLoopDetect),
  ("sym_self_loop_no_error", symSelfLoopNoError),
  ("sym_file_self_loop_io_error", symFileSelfLoopIoError),
  ("sym_dir_self_loop_io_error", symDirSelfLoopIoError),
  ("min_depth_1", minDepth1),
  ("min_depth_2", minDepth2),
  ("max_depth_0", maxDepth0),
  ("max_depth_1", maxDepth1),
  ("max_depth_2", maxDepth2),
  ("min_max_depth_diff_nada", minMaxDepthDiffNada),
  ("min_max_depth_diff_0", minMaxDepthDiff0),
  ("min_max_depth_diff_1", minMaxDepthDiff1),
  ("skip_current_dir", skipCurrentDir),
  ("sort_by_file_name", sortByFileName),
  ("regression_skip_current_dir", regressionSkipCurrentDir)
]

/-- P11.15c (not a Rust test): a root with a name that is not UTF-8. `DirEntry.fromPath` takes
its `lstat` by bytes, a directory with such a name is listed by the shim, and a root that is a
link is followed. The fixture is `Tests/Os.lean`'s. -/
def nonUtf8Roots : TestM Unit := Tests.Os.withFixture fun dir => do
  let t := "non_utf8_root"
  let d := Tests.Os.at_ dir Tests.Os.nameD
  let r ← runRecursive (WalkDir.new d)
  r.assertNoErrors t
  ckEq t "d\\x80 paths" r.sortedPaths [d, d ++ "/in"]
  ckEq t "d\\x80 types" (r.ents.map (·.ty)).toList [.dir, .file]
  let r ← runRecursive (WalkDir.new (Tests.Os.at_ dir "lnk"))
  r.assertNoErrors t
  ckEq t "link: paths" r.sortedPaths [Tests.Os.at_ dir "lnk", Tests.Os.at_ dir "lnk/in"]
  ckEq t "link: the root says it is a symlink" (r.ents[0]!.ty) .symlink
  -- A directory with no escape in its path that holds a valid name with U+10FFFF: the walker gives
  -- the OS string (four escapes), and the file is found (a regression guard from P11.15c, when
  -- Lean's `readDir` still listed such a directory and its one-character name had to be turned
  -- into the OS string).
  let wd ← IO.FS.createTempDir
  try
    IO.FS.writeFile (wd.toString ++ "/a" ++ (Char.ofNat 0x10FFFF).toString ++ "b") ""
    IO.FS.writeFile (wd.toString ++ "/plain") ""
    let r ← runRecursive (WalkDir.new wd.toString)
    r.assertNoErrors t
    ckEq t "U+10FFFF name: three entries" r.ents.size 3
    let want := (wd.toString ++ "/a").toUTF8 ++ ByteArray.mk #[0xF4, 0x8F, 0xBF, 0xBF, 0x62]
    -- The path is the OS string (four escapes), not the one character Lean's `readDir` gave.
    ck t "U+10FFFF name: the entry's path is its OS string"
      (r.ents.any fun e => e.path != wd.toString ++ "/a" ++ (Char.ofNat 0x10FFFF).toString ++ "b"
        && Leangrep.Os.encode e.path == want)
    ck t "U+10FFFF name: it is a file" (r.ents.any fun e => e.ty == .file && Leangrep.Os.encode e.path == want)
  finally IO.FS.removeDirAll wd
  let r ← runRecursive (WalkDir.new (Tests.Os.at_ dir Tests.Os.nameFoo))
  r.assertNoErrors t
  ckEq t "file: one entry" (r.ents.map (·.ty)).toList [.file]
  ckEq t "file: its path" r.paths [Tests.Os.at_ dir Tests.Os.nameFoo]
  let r ← runRecursive (WalkDir.new (Tests.Os.at_ dir Tests.Os.nameMissing))
  checkEq (t ++ ": missing") (r.ents.size, r.errs.size) (0, 1)

/-- The names the walker finds in a directory it lists itself (P11.15d), where Lean's `readDir`
gave a name with U+FFFD and the entry was an error. The first fixture is `Tests/Os.lean`'s. -/
def nonUtf8Names : TestM Unit := Tests.Os.withFixture fun dir => do
  let t := "non_utf8_names"
  let at_ := Tests.Os.at_
  let r ← runRecursive (WalkDir.new dir)
  r.assertNoErrors t
  -- The root, the nine names, `d\x80/in`, and the 1,000 files of `big`.
  ckEq t "entries" r.ents.size (1 + 9 + 1 + 1000)
  let ty (p : String) := (r.ents.find? (·.path == at_ dir p)).map (·.ty)
  ckEq t "foo\\xffbar is a file" (ty Tests.Os.nameFoo) (some .file)
  ckEq t "d\\x80 is a directory" (ty Tests.Os.nameD) (some .dir)
  ckEq t "d\\x80/in is a file, found inside it" (ty (Tests.Os.nameD ++ "/in")) (some .file)
  ckEq t "a link is a link (d_type, not followed)" (ty "lnk") (some .symlink)
  ckEq t "a link to a file" (ty "oklink") (some .symlink)
  ckEq t "a dangling link" (ty "dangling") (some .symlink)
  ckEq t "the name U+10FFFF is a file" (ty Tests.Os.nameAstral) (some .file)
  ckEq t "a directory" (ty "empty") (some .dir)
  -- The same names with links followed: `lnk` is a directory and its child is found; the dangling
  -- link is an error of its own, and the walk goes on.
  let r ← runRecursive ((WalkDir.new dir).followLinks true)
  ckEq t "follow: one error (the dangling link)" r.errs.size 1
  ckEq t "follow: the error is the entry's path"
    (r.errs.map (·.path)) #[some (at_ dir "dangling")]
  ck t "follow: lnk/in is found" (r.ents.any (·.path == at_ dir "lnk/in"))
  ckEq t "follow: lnk is a directory now" ((r.ents.find? (·.path == at_ dir "lnk")).map (·.ty)) (some .dir)
  ckEq t "follow: foo\\xffbar is still found" (r.ents.any (·.path == at_ dir Tests.Os.nameFoo)) true

/-- Sorted by file name the walker orders each directory's names by their bytes: `x\x80` is below
`xé` (C3 A9), below `x<U+10FFFF>` (F4 8F BF BF), below `x\xff`, and `xa` is below all of them,
where the escaped strings would put `xé` first. -/
def sortByBytes : TestM Unit := do
  let t := "sort_by_file_name_bytes"
  let b := Tests.Os.bytes
  let nm (l : List UInt8) := Leangrep.Os.decode (b l)
  let names := [nm [0x78, 0x61], nm [0x78, 0x80], nm [0x78, 0xC3, 0xA9], nm [0x78, 0xF4, 0x8F, 0xBF, 0xBF],
    nm [0x78, 0xFF], nm [0x64, 0x80], nm [0x64, 0xC3, 0xA9]]
  let wd ← IO.FS.createTempDir
  let dir := wd.toString
  try
    Tests.Os.sh "cd \"$1\"; for n in 'xa' 'x\\200' 'x\\303\\251' 'x\\364\\217\\277\\277' 'x\\377'; do : > \"$(printf \"$n\")\"; done; for n in 'd\\200' 'd\\303\\251'; do mkdir \"$(printf \"$n\")\"; : > \"$(printf \"$n\")/a\"; : > \"$(printf \"$n\")/b\"; done" dir
    let r ← runRecursive ((WalkDir.new dir).sortByFileName true)
    r.assertNoErrors t
    -- Depth first, each directory in byte order: the root, `d\x80` and its children, `dé` and its
    -- children, then `xa`, `x\x80`, `xé`, `x<U+10FFFF>`, `x\xff`.
    let j := Tests.Os.at_
    ckEq t "order of the walk" r.paths
      [dir, j dir (names[5]!), j (j dir names[5]!) "a", j (j dir names[5]!) "b",
       j dir (names[6]!), j (j dir names[6]!) "a", j (j dir names[6]!) "b",
       j dir names[0]!, j dir names[1]!, j dir names[2]!, j dir names[3]!, j dir names[4]!]
    -- Not sorted, the same entries.
    let u ← runRecursive (WalkDir.new dir)
    ckEq t "the unsorted walk finds the same entries"
      (u.paths.toArray.qsort (Leangrep.Os.cmp · · == .lt)) (r.paths.toArray.qsort (Leangrep.Os.cmp · · == .lt))
  finally Tests.Os.sh "rm -rf -- \"$1\"" dir

/-- P12R.6a: an unsorted walk lists a directory only when it needs its entries, so skipping a
directory just yielded never lists it. `locked` cannot be listed (mode 000): a listing would be an
error entry. Not a Rust test (Rust's `read_dir` is lazy by itself). Skipped when the user can read
a mode-000 directory (root). -/
def skipNoRead : TestM Unit := withDir fun dir => do
  let t := "skip_current_dir_no_read"
  dir.mkdirp "locked/inner"
  dir.touch "locked/inner/f"
  dir.mkdirp "ok"
  dir.touch "ok/g"
  dir.touch "top"
  let _ ← IO.Process.run { cmd := "chmod", args := #["000", dir.join "locked"] }
  try
    if (← (Leangrep.Os.IO.readDirEntries (dir.join "locked")).toBaseIO).isOk then return
    let walk (w : WalkDir) (skip : Bool) : IO (Array String × Nat) := do
      let mut paths : Array String := #[]
      let mut errs := 0
      let mut it := w.intoIter
      repeat
        let (r, it') ← it.next
        it := it'
        match r with
        | none => break
        | some (.error _) => errs := errs + 1
        | some (.ok ent) =>
          paths := paths.push ent.path
          if skip && ent.fileName == "locked" then it := it.skipCurrentDir
      return (paths.qsort (· < ·), errs)
    let all := [dir.path, dir.join "locked", dir.join "ok", dir.join "ok/g", dir.join "top"]
    let (p, e) ← walk (WalkDir.new dir.path) true
    ckEq t "unsorted, skipped: entries" p.toList all
    ckEq t "unsorted, skipped: no listing error" e 0
    let (p, e) ← walk ((WalkDir.new dir.path).followLinks true) true
    ckEq t "unsorted, -L, skipped: entries" p.toList all
    ckEq t "unsorted, -L, skipped: no listing error" e 0
    let (_, e) ← walk (WalkDir.new dir.path) false
    ckEq t "unsorted, not skipped: the listing error" e 1
    let (p, e) ← walk ((WalkDir.new dir.path).sortByFileName true) true
    ckEq t "sorted, skipped: entries" p.toList all
    -- Listed at push, as Rust collects, but the skip drops the list, error included.
    ckEq t "sorted, skipped: no error is yielded" e 0
    let (_, e) ← walk ((WalkDir.new dir.path).sortByFileName true) false
    ckEq t "sorted, not skipped: the listing error" e 1
    let (p, e) ← walk ((WalkDir.new dir.path).maxDepth 0) false
    ckEq t "max_depth 0: entries" p.toList [dir.path]
    ckEq t "max_depth 0: no listing" e 0
  finally
    let _ ← IO.Process.run { cmd := "chmod", args := #["755", dir.join "locked"] }


def run : TestM Unit := do
  for (name, test) in tests do
    test name
  ckEq "walkdir" "tests ported" tests.length 37
  nonUtf8Roots
  nonUtf8Names
  sortByBytes
  skipNoRead

end Tests.Walkdir
