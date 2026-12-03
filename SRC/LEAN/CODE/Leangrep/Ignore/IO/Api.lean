import CODE.Leangrep.Ignore.Api

/-!
The contract of the walker (PLAN.md Phase 1): `WalkConfig`, the options of `WalkBuilder` with
Rust's defaults, `DirEntry`, and `Api`, whose fields are the serial walk of
`ripgrep/crates/ignore/src/walk.rs`. Task P8.5 defines `Ignore.IO.api`.

`WalkConfig` holds the builder's plain options. The matchers it takes (`overrides`, `types`)
are arguments of `Api.build`, and the files of `add_ignore` are listed by path and read when
the walk is built, which returns their errors in order (rg prints each one).

`Api` takes the types later tasks define as parameters (D-021): `Override` and `Types` (P8.2)
and the walk itself (P8.5).

Deliberate differences from Rust:
- The walk is an iterator as a value: `next` returns the next result and the walk's new value.
- Sorting: rg only ever sorts by file name in ascending byte order
  (`sort_by_file_name(|a, b| a.cmp(b))`), so the comparator is a flag, `sortByFileName`.
- Not ported: the parallel walker and `threads` (out of scope), `same_file_system`
  (SCOPE.md: skip, D-014), `DirEntry::ino` (D-014), `DirEntry::metadata` (only in rg's
  debug logging), `sort_by_file_path`.
-/
namespace Leangrep.Ignore

/-- `ignore::DirEntry`: one path the walk yields. -/
structure DirEntry where
  /-- The full path; `<stdin>` for stdin. -/
  path : String
  /-- The entry is stdin: `-` given as a path. -/
  isStdin : Bool := false
  /-- The file type, following symbolic links only when the walk follows them; `none` for
  stdin. -/
  fileType : Option IO.FS.FileType
  /-- The path is a symbolic link. -/
  pathIsSymlink : Bool := false
  /-- The distance from the root path it was found under, which has depth 0. -/
  depth : Nat
  /-- An error from reading this directory's ignore files (`DirEntry::error`). -/
  err : Option Error := none
  deriving Repr, Inhabited

namespace DirEntry

/-- `new_stdin`: the entry for `-`. -/
def stdin : DirEntry := { path := "<stdin>", isStdin := true, fileType := none, depth := 0 }

/-- Does the entry point to a directory? -/
def isDir (d : DirEntry) : Bool := d.fileType == some .dir

end DirEntry

/-- The options of `WalkBuilder`, with the defaults of `WalkBuilder::empty`. -/
structure WalkConfig where
  /-- The paths to walk, in order (`new`, `add`). `-` is stdin. -/
  paths : Array String := #[]
  /-- Set it with `setMaxDepth`, which keeps it at least `minDepth`. -/
  maxDepth : Option Nat := none
  /-- Set it with `setMinDepth`, which keeps it at most `maxDepth`. -/
  minDepth : Option Nat := none
  /-- Skip files larger than this many bytes. -/
  maxFilesize : Option Nat := none
  followLinks : Bool := false
  /-- Skip the file that stdout is redirected to. -/
  skipStdout : Bool := false
  /-- List each directory's entries in ascending byte order of their names. -/
  sortByFileName : Bool := false
  /-- `add_ignore`: global ignore files, lowest precedence first. -/
  ignoreFiles : Array String := #[]
  /-- `add_custom_ignore_filename`: extra ignore file names, lowest precedence first. -/
  customIgnoreFilenames : Array String := #[]
  /-- `current_dir`: where global gitignores match from; `none` asks the environment. -/
  currentDir : Option String := none
  /-- `hidden`, `parents`, `ignore`, `git_global`, `git_ignore`, `git_exclude`,
  `require_git`, `ignore_case_insensitive`. -/
  ignore : IgnoreOptions := {}
  /-- `filter_entry`: skip the entries (and directories' contents) it returns false for. -/
  filter : Option (DirEntry → Bool) := none
  deriving Inhabited

namespace WalkConfig

/-- `max_depth`. -/
def setMaxDepth (c : WalkConfig) (depth : Option Nat) : WalkConfig :=
  let maxDepth := match c.minDepth, depth with
    | some lo, some hi => some (max lo hi)
    | _, d => d
  { c with maxDepth }

/-- `min_depth`. -/
def setMinDepth (c : WalkConfig) (depth : Option Nat) : WalkConfig :=
  let minDepth := match c.maxDepth, depth with
    | some hi, some lo => some (min lo hi)
    | _, d => d
  { c with minDepth }

/-- `standard_filters`: turn the six default filters on or off together. -/
def standardFilters (c : WalkConfig) (yes : Bool) : WalkConfig :=
  { c with ignore := { c.ignore with
      hidden := yes, parents := yes, ignore := yes, gitIgnore := yes, gitGlobal := yes,
      gitExclude := yes } }

end WalkConfig

/-- The serial walker. -/
structure IO.Api (Override Types Walk : Type) where
  /-- `WalkBuilder::build`, after `overrides` and `types`. Also returns the errors from reading
  `ignoreFiles` (Rust's `add_ignore` results), in order. -/
  build : WalkConfig → Override → Types → IO (Walk × Array Error)
  /-- `Iterator::next`: the next entry or error, or `none` when the walk is over. -/
  next : Walk → IO (Option (Except Error DirEntry) × Walk)

end Leangrep.Ignore
