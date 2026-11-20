import Leangrep.Os.IO

/-!
Port of `walkdir-2.5.0/src/lib.rs`, `dent.rs` and `error.rs` (PLAN.md P8.5): a depth-first
directory iterator with depth limits, sorting by file name, and symbolic link following with
loop detection. The serial walker of the ignore crate (`Ignore/IO/Walk.lean`) drives it.

Deliberate differences from Rust:
- The iterator is a value: `next` returns the next result and the iterator's new value.
- A directory is read whole when it is pushed (Lean's `readDir` returns an array), so every
  `DirList` is "closed" and `max_open` has nothing to do; it is not ported.
- An entry's file type comes from `symlinkMetadata` (`lstat`), not from `d_type`.
  -- ponytail: one `lstat` per entry; read `d_type` through FFI if walking is ever the bottleneck.
- Loop detection compares `realPath`s instead of device and inode numbers (D-014).
- Not ported: `contents_first`, `same_file_system` (D-014), `sort_by` with an arbitrary
  comparator (rg sorts only by file name, so it is the flag `sortByFileName`), `FilterEntry`
  (the ignore walker filters itself), `DirEntry::metadata` and `ino`.
- Paths are OS strings (D-008, A-18). An entry's `lstat` (`DirEntry.fromPath`) and a root
  link's `stat` go through `Os.IO`, which takes the bytes, so a path with an escape character
  (a name that is not UTF-8) works; `push` lists a directory whose path has one through
  `Os.IO.readDir` (Lean's `readDir` cannot open it) and any other through Lean's, whose names
  `push` turns into OS strings (a valid name holding U+10FF80 to U+10FFFF is four escapes).
  `checkLoop` resolves by `Os.IO.realPath`.
  -- ponytail: a name read from an ordinary directory arrives from Lean's `readDir` with U+FFFD
  -- for a byte that is not UTF-8, so such an entry is an error; `push` should list every
  -- directory through `Os.IO.readDir` (which also gives `d_type`) and sort names on their
  -- `Os.encode`d bytes (P11.15d).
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

/-- `file_name`: the final component, or the whole path if it has none. -/
def fileName (d : DirEntry) : String :=
  let name := (d.path.splitOn "/").reverse.find? (!·.isEmpty) |>.getD d.path
  if name == "." || name == ".." then d.path else name

/-- `from_path`: stat the path, following a symbolic link if `follow`. -/
def fromPath (depth : Nat) (path : String) (follow : Bool) : IO (Except Error DirEntry) := do
  match ← (if follow then Os.IO.metadata path else Os.IO.symlinkMetadata path).toBaseIO with
  | .ok md => return .ok { path, ty := md.type, followLink := follow, depth }
  | .error e => return .error (.fromPath depth path e)

end DirEntry

/-- `Path::join` of a directory and an entry name. -/
private def join (dir name : String) : String :=
  if dir.endsWith "/" then dir ++ name else dir ++ "/" ++ name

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

/-- `IntoIter`: the walk in progress. -/
structure IntoIter where
  opts : WalkDirOptions
  /-- The root, until the first call to `next`. -/
  start : Option String
  /-- `stack_list`: the entries left in each open directory, outermost first. -/
  stackList : Array (List (Except Error DirEntry))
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

/-- `push`: read the directory's entries and make it the current one. A read error is the
directory's only entry. -/
def push (it : IntoIter) (dent : DirEntry) : IO IntoIter := do
  -- A name from Lean's `readDir` is a raw `String`: a valid one holding U+10FF80 to U+10FFFF
  -- (noncharacters) must become the OS string it is (four escapes), or `Os.encode` would turn the
  -- character into one byte. `decode` is the identity for every other valid name.
  let osName (n : String) := if n.any Os.isEscape then Os.decode n.toUTF8 else n
  let names ← (if dent.path.any Os.isEscape then (·.map (·.1)) <$> Os.IO.readDir dent.path
    else (·.map (osName ·.fileName)) <$> System.FilePath.readDir dent.path).toBaseIO
  let list ← match names with
    | .error e => pure [.error (.fromPath it.depth dent.path e)]
    | .ok names => names.toList.mapM fun name =>
        DirEntry.fromPath (it.depth + 1) (join dent.path name) false
  let list := if !it.opts.sortByFileName then list else
    -- Errors first, then entries by name, as Rust's comparator; the sort is stable.
    list.mergeSort fun
      | .ok a, .ok b => compare a.fileName b.fileName != .gt
      | .error _, _ => true
      | .ok _, .error _ => false
  return { it with
    stackPath := if it.opts.followLinks then it.stackPath.push dent.path else it.stackPath
    stackList := it.stackList.push list }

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
    match it.stackList.back! with
    | [] => loop it.pop
    | ent :: rest =>
      let it := { it with stackList := it.stackList.set! (it.stackList.size - 1) rest }
      match ent with
      | .error e => return (some (.error e), it)
      | .ok dent =>
        let (r, it) ← it.handleEntry dent
        if r.isSome then return (r, it)
        loop it

end IntoIter

end Leangrep.Walkdir
