import CODE.Leangrep.Os.IO

/-!
Port of `walkdir-2.5.0/src/lib.rs`, `dent.rs` and `error.rs` (PLAN.md P8.5): a depth-first
directory iterator with depth limits, sorting by file name, and symbolic link following with
loop detection. The serial walker of the ignore crate (`Ignore/IO/Walk.lean`) drives it.

Deliberate differences from Rust:
- The iterator is a value: `next` returns the next result and the iterator's new value.
- A directory is read whole (`Os.IO.readDirEntries` returns an array), so every `DirList` is
  "closed" and `max_open` has nothing to do; it is not ported. Rust's `read_dir` hands out
  entries lazily, so `skip_current_dir` on a directory just pushed costs it no enumeration. To
  keep that, an unsorted `push` stacks `DirList.pending` and the directory is listed when `next`
  first needs its entries (P12R.6a); a sorted `push` lists at once, as Rust collects at once. A
  failed listing is that directory's only entry either way, as Rust's `Opened { it: Err }` is.
- An entry's file type is the `d_type` of the listing (`Os.IO.readDirEntries`, which `lstat`s the
  entries whose `d_type` is unknown), as `DirEntry::from_entry`'s `file_type` is; the failure of
  that `lstat` is the error of that entry, as in Rust (`dent.rs:206-208`). A root's type, and the
  type of a followed link, come from `lstat` and `stat` (`DirEntry.fromPath`).
- Loop detection compares `realPath`s instead of device and inode numbers (D-014).
- Not ported: `contents_first`, `same_file_system` (D-014), `sort_by` with an arbitrary
  comparator (rg sorts only by file name, so it is the flag `sortByFileName`), `FilterEntry`
  (the ignore walker filters itself), `DirEntry::metadata` and `ino`.
- Paths are OS strings (D-008, A-18): a name that is not UTF-8 is a path with escape characters,
  and every directory is listed, and every path stat'ed or resolved, through `Os.IO`, which takes
  the bytes (Lean's standard library cannot open such a path). The names of a directory are
  sorted by their bytes (`Os.cmp`), as `OsStr`'s order is (P11.15d).
-/
namespace Leangrep.Walkdir

/-- error.rs `ErrorInner`. -/
inductive ErrorInner where
  /-- An I/O error, as its message, and the path it happened on, if known. -/
  | io (path : Option String) (msg : String)
  | loop (ancestor child : String)
  deriving BEq, Repr, Inhabited

/-- error.rs `Error`: an error and the depth at which it happened. -/
structure Error where
  depth : Nat
  inner : ErrorInner
  deriving BEq, Repr, Inhabited

namespace Error

/-- `path`: the path the error is about (the child, for a loop). -/
def path (e : Error) : Option String :=
  match e.inner with
  | .io p _ => p
  | .loop _ child => some child

/-- `loop_ancestor`. -/
def loopAncestor (e : Error) : Option String :=
  match e.inner with
  | .loop ancestor _ => some ancestor
  | .io .. => none

def fromPath (depth : Nat) (path : String) (err : IO.Error) : Error :=
  ⟨depth, .io (some path) (toString err)⟩

def fromIo (depth : Nat) (err : IO.Error) : Error := ⟨depth, .io none (toString err)⟩

def fromLoop (depth : Nat) (ancestor child : String) : Error := ⟨depth, .loop ancestor child⟩

/-- `Display`. -/
protected def toString (e : Error) : String :=
  match e.inner with
  | .io none msg => msg
  | .io (some p) msg => s!"IO error for operation on {p}: {msg}"
  | .loop ancestor child => s!"File system loop found: {child} points to an ancestor {ancestor}"

instance : ToString Error := ⟨Error.toString⟩

end Error

/-- dent.rs `DirEntry`. -/
structure DirEntry where
  path : String
  /-- The file type; the target's when `followLink`. -/
  ty : IO.FS.FileType
  /-- The entry was a symbolic link that was followed. -/
  followLink : Bool
  depth : Nat

instance : Inhabited DirEntry := ⟨{ path := "", ty := .file, followLink := false, depth := 0 }⟩

namespace DirEntry

/-- `path_is_symlink`. -/
def pathIsSymlink (d : DirEntry) : Bool := d.ty == .symlink || d.followLink

/-- `is_dir`. -/
def isDir (d : DirEntry) : Bool := d.ty == .dir

/-- `file_name`: the final component, or the whole path if it has none (either separator ends a
component on Windows: `Os.IO.slashed`). -/
def fileName (d : DirEntry) : String :=
  let name := ((Os.IO.slashed d.path).splitOn "/").reverse.find? (!·.isEmpty) |>.getD d.path
  if name == "." || name == ".." then d.path else name

/-- `from_path`: stat the path, following a symbolic link if `follow`. -/
def fromPath (depth : Nat) (path : String) (follow : Bool) : IO (Except Error DirEntry) := do
  match ← (if follow then Os.IO.metadata path else Os.IO.symlinkMetadata path).toBaseIO with
  | .ok md => return .ok { path, ty := md.type, followLink := follow, depth }
  | .error e => return .error (.fromPath depth path e)

end DirEntry

/-- `Path::join` of a directory and an entry name (`\` on Windows: `Os.IO.join`). -/
private def join (dir name : String) : String := Os.IO.join dir name

/-- `WalkDirOptions`, with the defaults of `WalkDir::new` (`follow_root_links` is always on). -/
structure WalkDirOptions where
  followLinks : Bool := false
  minDepth : Nat := 0
  /-- `none` is `usize::MAX`. -/
  maxDepth : Option Nat := none
  /-- `sort_by_file_name`: each directory's entries in ascending byte order of their names. -/
  sortByFileName : Bool := false
  deriving Repr, Inhabited

/-- `WalkDir`: a root path and its options. -/
structure WalkDir where
  root : String
  opts : WalkDirOptions := {}
  deriving Repr, Inhabited

namespace WalkDir

def new (root : String) : WalkDir := { root }

/-- `min_depth`, kept at most `max_depth`. -/
def minDepth (w : WalkDir) (depth : Nat) : WalkDir :=
  let d := match w.opts.maxDepth with | some hi => min depth hi | none => depth
  { w with opts.minDepth := d }

/-- `max_depth`, kept at least `min_depth`. -/
def maxDepth (w : WalkDir) (depth : Nat) : WalkDir :=
  { w with opts.maxDepth := some (max depth w.opts.minDepth) }

def followLinks (w : WalkDir) (yes : Bool) : WalkDir := { w with opts.followLinks := yes }

def sortByFileName (w : WalkDir) (yes : Bool) : WalkDir := { w with opts.sortByFileName := yes }

end WalkDir

/-- `DirList`: a directory on the stack. -/
inductive DirList where
  /-- Pushed but not yet listed: the path and the depth of the directory itself. -/
  | pending (path : String) (depth : Nat)
  /-- The entries left. -/
  | listed (entries : List (Except Error DirEntry))
  deriving Inhabited

/-- `IntoIter`: the walk in progress. -/
structure IntoIter where
  opts : WalkDirOptions
  /-- The root, until the first call to `next`. -/
  start : Option String
  /-- `stack_list`: the entries left in each open directory, outermost first. -/
  stackList : Array DirList
  /-- `stack_path`: the open directories, kept only when following links. -/
  stackPath : Array String
  depth : Nat
  deriving Inhabited

/-- `into_iter`. -/
def WalkDir.intoIter (w : WalkDir) : IntoIter :=
  { opts := w.opts, start := some w.root, stackList := #[], stackPath := #[], depth := 0 }

namespace IntoIter

/-- `skippable`: the current depth is outside the depth limits. -/
def skippable (it : IntoIter) : Bool :=
  it.depth < it.opts.minDepth || it.opts.maxDepth.any (it.depth > ·)

def pop (it : IntoIter) : IntoIter :=
  { it with stackList := it.stackList.pop,
            stackPath := if it.opts.followLinks then it.stackPath.pop else it.stackPath }

/-- `skip_current_dir`: do not descend further into the directory last yielded. -/
def skipCurrentDir (it : IntoIter) : IntoIter :=
  if it.stackList.isEmpty then it else it.pop

/-- List a directory: a read error is its only entry; an entry whose file type cannot be found is
an error entry of its own. `depth` is the directory's. -/
def list (opts : WalkDirOptions) (path : String) (depth : Nat) :
    IO (List (Except Error DirEntry)) := do
  let list : List (Except Error DirEntry) ← match ← (Os.IO.readDirEntries path).toBaseIO with
    | .error e => pure [.error (.fromPath depth path e)]
    | .ok entries => pure <| entries.toList.map fun (name, ty) =>
        let child := join path name
        match ty with
        | .ok ty => .ok { path := child, ty, followLink := false, depth := depth + 1 }
        | .error e => .error (.fromPath (depth + 1) child e)
  if !opts.sortByFileName then return list
  -- Errors first, then entries by name's bytes, as Rust's comparator; the sort is stable.
  return list.mergeSort fun
    | .ok a, .ok b => Os.cmp a.fileName b.fileName != .gt
    | .error _, _ => true
    | .ok _, .error _ => false

/-- `push`: make the directory the current one. Sorted, its entries are read now; unsorted, they
are read when `next` needs them, so `skipCurrentDir` can still discard it. -/
def push (it : IntoIter) (dent : DirEntry) : IO IntoIter := do
  let entry ← if it.opts.sortByFileName then
      pure (DirList.listed (← list it.opts dent.path it.depth))
    else pure (DirList.pending dent.path it.depth)
  return { it with
    stackPath := if it.opts.followLinks then it.stackPath.push dent.path else it.stackPath
    stackList := it.stackList.push entry }

/-- `check_loop`: is `child` one of the open directories? -/
def checkLoop (it : IntoIter) (child : String) : IO (Except Error Unit) := do
  let rp (p : String) := Os.IO.realPath p
  match ← (rp child).toBaseIO with
  | .error e => return .error (.fromIo it.depth e)
  | .ok hchild =>
    for ancestor in it.stackPath.reverse do
      match ← (rp ancestor).toBaseIO with
      | .error e => return .error (.fromIo it.depth e)
      | .ok h => if h == hchild then return .error (.fromLoop it.depth ancestor child)
    return .ok ()

/-- `follow`: the entry for a symbolic link's target. -/
def follow (it : IntoIter) (dent : DirEntry) : IO (Except Error DirEntry) := do
  match ← DirEntry.fromPath it.depth dent.path true with
  | .error e => return .error e
  | .ok dent =>
    if dent.isDir then
      if let .error e ← it.checkLoop dent.path then return .error e
    return .ok dent

/-- `handle_entry`: descend into a directory, and say whether to yield the entry. -/
def handleEntry (it : IntoIter) (dent : DirEntry) :
    IO (Option (Except Error DirEntry) × IntoIter) := do
  let dent ← if it.opts.followLinks && dent.ty == .symlink then
      match ← it.follow dent with
      | .error e => return (some (.error e), it)
      | .ok d => pure d
    else pure dent
  let isNormalDir := dent.ty != .symlink && dent.isDir
  let mut it := it
  if isNormalDir then
    it ← it.push dent
  else if dent.depth == 0 && dent.ty == .symlink then
    -- A root that is a symbolic link is always followed (`follow_root_links`), but its entry
    -- still says it is a link.
    match ← (Os.IO.metadata dent.path).toBaseIO with
    | .error e => return (some (.error (.fromPath dent.depth dent.path e)), it)
    | .ok md => if md.type == .dir then it ← it.push dent
  return (if it.skippable then none else some (.ok dent), it)

/-- `Iterator::next`. -/
partial def next (it : IntoIter) : IO (Option (Except Error DirEntry) × IntoIter) := do
  if let some start := it.start then
    let it := { it with start := none }
    match ← DirEntry.fromPath 0 start false with
    | .error e => return (some (.error e), it)
    | .ok dent =>
      let (r, it) ← it.handleEntry dent
      if r.isSome then return (r, it)
      loop it
  else loop it
where
  loop (it : IntoIter) : IO (Option (Except Error DirEntry) × IntoIter) := do
    if it.stackList.isEmpty then return (none, it)
    let it := { it with depth := it.stackList.size }
    if it.opts.maxDepth.any (it.depth > ·) then return ← loop it.pop
    let top := it.stackList.size - 1
    match it.stackList.back! with
    | .pending path depth =>
      let entries ← list it.opts path depth
      loop { it with stackList := it.stackList.set! top (.listed entries) }
    | .listed [] => loop it.pop
    | .listed (ent :: rest) =>
      let it := { it with stackList := it.stackList.set! top (.listed rest) }
      match ent with
      | .error e => return (some (.error e), it)
      | .ok dent =>
        let (r, it) ← it.handleEntry dent
        if r.isSome then return (r, it)
        loop it

end IntoIter

end Leangrep.Walkdir
