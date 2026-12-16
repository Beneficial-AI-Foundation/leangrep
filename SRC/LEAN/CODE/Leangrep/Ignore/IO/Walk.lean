import Std.Data.HashMap
import CODE.Leangrep.Ignore.IO.Api
import CODE.Leangrep.Ignore.IO.Dir
import CODE.Leangrep.Ignore.IO.Gitignore
import CODE.Leangrep.Log.IO
import CODE.Leangrep.Os.IO
import CODE.Leangrep.Walkdir

/-!
Port of the serial half of `ripgrep/crates/ignore/src/walk.rs` (PLAN.md P8.5): `WalkBuilder`
(`build`, `add_ignore`, the global gitignore of `build_with_cwd`), `Walk` and its iterator,
`WalkEventIter`, `skip_entry`, `should_skip_entry`, `walkdir_is_dir`, `stdout_handle`,
`path_equals`, `skip_filesize`; and `Ignore.IO.api`. The builder's options, `DirEntry` and the
contract are in `Ignore/IO/Api.lean`.

Deliberate differences from Rust:
- The builder is `WalkConfig` plus the two matchers; `build` reads the `add_ignore` files and
  the global gitignore, and returns the `add_ignore` errors (D-005).
- `Error::from_walkdir` (ignore's `lib.rs`) is `Error.fromWalkdir` here, so the pure
  `Ignore.lean` does not import the walker.
- Skipping stdout compares device and inode numbers, as Rust's `Handle` does (P12R.4):
  `stdoutHandle` is the identity of descriptor 1 when it is a regular file (`fstat`, D-030),
  and `pathEquals` takes the entry's own inode (`lstat` for a link that is not followed, `stat`
  otherwise: what `DirEntry::ino` is) and only on a match `stat`s the path again, an error of
  that second call being the entry's error, as in Rust. A link to the stdout file is therefore
  not skipped unless `-L` follows it, and a dangling link is not an error.
  -- ponytail: one `stat` per entry when stdout is a file, where Rust reads `d_ino` from the
  -- directory listing; the shim's `read_dir` would need to return inodes.
- An exit event at the root matcher keeps the root, where Rust's `parent().unwrap()` panics.
  It happens only with `min_depth` (which rg never sets) and a root close to `/`.
- Every path the walker stats, resolves or reads goes through `Os.IO` (P11.15c; paths are OS
  strings, D-008, A-18): a root's metadata (`walkdirIsDir`, `Walk.next`'s `is_dir`, `build`'s
  `is_file`), `skip_filesize`, `path_equals`, `stdout_handle`, and the ignore files (`IO/Dir.lean`).
  A path holding an escape character, a name that is not UTF-8 or one holding U+10FFFF, cannot go
  to Lean's standard library.
- `skip_filesize` and `should_skip_entry` log their reasons (`walk.rs:1998`, `:2011`, `:2014`)
  through the facade (`Log/IO.lean`, P11.18). `debugMatch` writes the `{:?}` of the match that
  rg prints; `should_skip_entry` is `IO` for it. The path is written as the port holds it
  (Rust's `display()` replaces bytes that are not UTF-8 by U+FFFD).
- `DirEntry::new_raw`, `WalkParallel` and `same_file_system` are not ported (out of scope).
-/
namespace Leangrep.Ignore

/-- `Error::from_walkdir`. -/
def Error.fromWalkdir (err : Walkdir.Error) : Error :=
  match err.loopAncestor, err.path with
  | some anc, some child => .withDepth err.depth (.loop anc child)
  | _, path =>
    let e := Error.withDepth err.depth (.io (toString err))
    match path with
    | some p => .withPath p e
    | none => e

namespace DirEntry

/-- `new_walkdir`. -/
def newWalkdir (d : Walkdir.DirEntry) (err : Option Error) : DirEntry :=
  { path := d.path, fileType := some d.ty, pathIsSymlink := d.pathIsSymlink, depth := d.depth,
    err }

/-- `file_name`: the final component, or the whole path if it has none. -/
def fileName (d : DirEntry) : String :=
  ({ path := d.path, ty := .file, followLink := false, depth := 0 } : Walkdir.DirEntry).fileName

end DirEntry

/-- `WalkEvent`. -/
inductive WalkEvent where
  | dir (ent : Walkdir.DirEntry)
  | file (ent : Walkdir.DirEntry)
  | exit

/-- `walkdir_is_dir`: a directory, or a root that is a symbolic link to one. -/
def walkdirIsDir (dent : Walkdir.DirEntry) : IO Bool := do
  if dent.ty == .dir then return true
  if dent.ty != .symlink || dent.depth > 0 then return false
  Os.IO.isDir dent.path

/-- `WalkEventIter`: walkdir's entries, with an `exit` event after each directory's contents. -/
structure WalkEventIter where
  depth : Nat := 0
  it : Walkdir.IntoIter
  /-- `next`: an entry read but not yet returned; `none` means read the next one. -/
  pending : Option (Option (Except Walkdir.Error Walkdir.DirEntry)) := none
  deriving Inhabited

namespace WalkEventIter

def next (self : WalkEventIter) : IO (Option (Except Walkdir.Error WalkEvent) × WalkEventIter) := do
  let (dent, self) ← match self.pending with
    | some d => pure (d, { self with pending := none })
    | none => do
      let (d, it) ← self.it.next
      pure (d, { self with it })
  let depth := match dent with
    | none => 0
    | some (.ok d) => d.depth
    | some (.error e) => e.depth
  if depth < self.depth then
    return (some (.ok .exit), { self with depth := self.depth - 1, pending := some dent })
  let self := { self with depth }
  match dent with
  | none => return (none, self)
  | some (.error e) => return (some (.error e), self)
  | some (.ok d) =>
    if ← walkdirIsDir d then return (some (.ok (.dir d)), { self with depth := depth + 1 })
    else return (some (.ok (.file d)), self)

end WalkEventIter

/-- `Walk`: the serial walk over every path. -/
structure Walk where
  /-- The paths left, each with its walk; `none` for stdin. -/
  its : List (String × Option WalkEventIter)
  it : Option WalkEventIter := none
  igRoot : Ignore
  /-- dir.rs's map of compiled parent matchers, for `igRoot` (P12.13). -/
  parentCache : Ignore.ParentCache := {}
  ig : Ignore
  maxFilesize : Option Nat
  /-- `skip`: the identity of the file stdout writes to. -/
  skipPath : Option Os.IO.FileId
  filter : Option (DirEntry → Bool)
  deriving Inhabited

/-- `stdout_handle`: the identity of the file stdout is redirected to, if it is a regular file. -/
def stdoutHandle : IO (Option Os.IO.FileId) := do
  match ← Os.IO.stdoutStat.toBaseIO with
  | .ok (.file, id) => return some id
  | _ => return none

/-- `path_equals`: is the entry the file `handle`? Its own inode must match first (the `stat` of
a link that is not followed is of the link, so it never does); then the path is `stat`ed, and
that failing is the entry's error. A first `stat` that fails (a dangling link) is `false`.
Windows has no inode shortcut (Rust's `never_equal` is `false` off Unix): every entry is
`stat`ed, following links. -/
def pathEquals (dent : DirEntry) (handle : Os.IO.FileId) : IO (Except Error Bool) := do
  if dent.isStdin then return .ok false
  let full : IO (Except Error Bool) := do
    match ← (Os.IO.fileId dent.path).toBaseIO with
    | .ok h => return .ok (h == handle)
    | .error e => return .error (.withDepth dent.depth (.withPath dent.path (.io (toString e))))
  if System.Platform.isWindows then return ← full
  let follow := dent.fileType != some .symlink
  match ← (Os.IO.fileId dent.path follow).toBaseIO with
  | .error _ => return .ok false
  | .ok id =>
    if id.ino != handle.ino then return .ok false
    full

/-- `skip_filesize`: is the file larger than `maxFilesize`? Unreadable metadata is not. -/
def skipFilesize (maxFilesize : Nat) (dent : DirEntry) : IO Bool := do
  let md ← (if dent.fileType == some .symlink then Os.IO.symlinkMetadata dent.path
    else Os.IO.metadata dent.path).toBaseIO
  match md with
  | .ok md =>
    let fs := md.byteSize.toNat
    if fs > maxFilesize then
      Log.debug "Leangrep.Ignore.IO.Walk" "SRC/LEAN/CODE/Leangrep/Ignore/IO/Walk.lean" 159 s!"ignoring {dent.path}: {fs} bytes"
      return true
    return false
  | .error _ => return false

/-- Rust's `{:?}` of a gitignore `Glob`. -/
def debugGitignoreGlob (g : Gitignore.Glob) : String :=
  let from_ := match g.«from» with
    | some p => s!"Some({Log.debugStr p})"
    | none => "None"
  s!"Glob \{ from: {from_}, original: {Log.debugStr g.original}, \
    actual: {Log.debugStr g.actual}, is_whitelist: {g.isWhitelist}, is_only_dir: {g.isOnlyDir} }"

/-- Rust's `{:?}` of a `Match<IgnoreMatch>`, as `should_skip_entry` logs it. -/
def debugMatch (m : Match IgnoreMatch) : String :=
  let inner : IgnoreMatch → String
    | .override .unmatchedIgnore => "Override(Glob(UnmatchedIgnore))"
    | .override (.matched g) => s!"Override(Glob(Matched({debugGitignoreGlob g})))"
    | .gitignore g => s!"Gitignore({debugGitignoreGlob g})"
    | .types .unmatchedIgnore => "Types(Glob(UnmatchedIgnore))"
    | .types (.matched d) =>
      s!"Types(Glob(Matched \{ def: FileTypeDef \{ name: {Log.debugStr d.name}, \
        globs: {Log.debugStrs d.globs} } }))"
    | .hidden => "Hidden"
  match m with
  | .none => "None"
  | .ignore t => s!"Ignore(IgnoreMatch({inner t}))"
  | .whitelist t => s!"Whitelist(IgnoreMatch({inner t}))"

/-- `should_skip_entry`: do the ignore rules ignore the entry? -/
def shouldSkipEntry (ig : Ignore) (dent : DirEntry) : IO Bool := do
  let m := ig.matchedDirEntry (Os.IO.slashed dent.path) dent.isDir
  match m with
  | .ignore _ =>
    if ← Log.enabled .debug then
      Log.debug "Leangrep.Ignore.IO.Walk" "SRC/LEAN/CODE/Leangrep/Ignore/IO/Walk.lean" 194
        s!"ignoring {dent.path}: {debugMatch m}"
    return true
  | .whitelist _ =>
    if ← Log.enabled .debug then
      Log.debug "Leangrep.Ignore.IO.Walk" "SRC/LEAN/CODE/Leangrep/Ignore/IO/Walk.lean" 199
        s!"whitelisting {dent.path}: {debugMatch m}"
    return false
  | .none =>
    if ig.inner.opts.hidden && (← Os.IO.hiddenAttribute dent.path) then
      Log.debug "Leangrep.Ignore.IO.Walk" "SRC/LEAN/CODE/Leangrep/Ignore/IO/Walk.lean" 204
        s!"ignoring {dent.path}: {debugMatch (.ignore .hidden)}"
      return true
    return false

namespace Walk

/-- `skip_entry`: should the walk leave this entry out? Roots never are. -/
def skipEntry (self : Walk) (ent : DirEntry) : IO (Except Error Bool) := do
  if ent.depth == 0 then return .ok false
  if ← shouldSkipEntry self.ig ent then return .ok true
  if let some stdout := self.skipPath then
    match ← pathEquals ent stdout with
    | .error e => return .error e
    | .ok true => return .ok true
    | .ok false => pure ()
  if let some max := self.maxFilesize then
    if !ent.isDir then return .ok (← skipFilesize max ent)
  if let some f := self.filter then
    if !f ent then return .ok true
  return .ok false

/-- `Iterator::next`. -/
partial def next (self : Walk) : IO (Option (Except Error DirEntry) × Walk) := do
  let (ev, self) ← match self.it with
    | none => pure (none, self)
    | some it => do
      let (ev, it) ← it.next
      pure (ev, { self with it := some it })
  match ev with
  | none =>
    match self.its with
    | [] => return (none, { self with it := none })
    | (_, none) :: rest => return (some (.ok .stdin), { self with its := rest, it := none })
    | (path, some it) :: rest =>
      let self := { self with its := rest, it := some it }
      if ← Os.IO.isDir path then
        let (ig, err, parentCache) ← self.igRoot.addParents (Os.IO.slashed path) self.parentCache
        let self := { self with ig, parentCache }
        if let some err := err then return (some (.error err), self)
        next self
      else next { self with ig := self.igRoot }
  | some (.error err) => return (some (.error (.fromWalkdir err)), self)
  | some (.ok .exit) =>
    -- Rust unwraps the parent. With `min_depth` the walk gets more exits than directory
    -- events (skipped directories still close), so near `/` Rust would panic; stay at the root.
    next { self with ig := self.ig.parent.getD self.ig }
  | some (.ok (.dir d)) =>
    let ent := DirEntry.newWalkdir d none
    match ← self.skipEntry ent with
    | .error err => return (some (.error err), self)
    | .ok true =>
      -- Still push a matcher: the directory's exit event pops one. Its errors do not matter.
      let it := self.it.map fun w => { w with it := w.it.skipCurrentDir }
      let (ig, _) ← self.ig.addChild (Os.IO.slashed ent.path)
      next { self with it, ig }
    | .ok false =>
      let (ig, err) ← self.ig.addChild (Os.IO.slashed ent.path)
      return (some (.ok { ent with err }), { self with ig })
  | some (.ok (.file d)) =>
    let ent := DirEntry.newWalkdir d none
    match ← self.skipEntry ent with
    | .error err => return (some (.error err), self)
    | .ok true => next self
    | .ok false => return (some (.ok ent), self)

end Walk

/-- `add_ignore`: the matcher of a global ignore file, rooted at `cwd`. -/
def addIgnore (cwd : Option String) (path : String) : IO (Option Gitignore × Option Error) := do
  let some cwd := cwd
    | return (none, some (.io s!"CWD is not known, ignoring global gitignore {path}"))
  let (b, err) ← (GitignoreBuilder.new cwd).addPath path
  let errs := PartialErrorBuilder.maybePush #[] err
  match b.build with
  | .ok gi => return (some gi, errs.intoErrorOption)
  | .error e => return (none, PartialErrorBuilder.intoErrorOption (errs.push e))

/-- `WalkBuilder::build`, after `overrides` and `types`; also returns the errors of the
`add_ignore` files, in order. -/
def WalkConfig.build (c : WalkConfig) (overrides : Override) (tys : Types) :
    IO (Walk × Array Error) := do
  let cwd ← match c.currentDir with
    | some d => pure (some d)
    | none => pure (← Os.IO.currentDirOs.toBaseIO).toOption
  let cwd := cwd.map Os.IO.slashed
  let mut explicitIgnores := #[]
  let mut errs := #[]
  for path in c.ignoreFiles do
    let (gi, err) ← addIgnore cwd path
    if let some gi := gi then explicitIgnores := explicitIgnores.push gi
    if let some err := err then errs := errs.push err
  -- `build_with_cwd`: the global gitignore, whose errors are only logged.
  let gitGlobal ← match cwd, c.ignore.gitGlobal with
    | some cwd, true => Prod.fst <$> ((GitignoreBuilder.new cwd).caseInsensitive
        c.ignore.ignoreCaseInsensitive).buildGlobal
    | _, _ => pure Gitignore.empty
  let ib : IgnoreBuilder Gitignore Override Types :=
    { overrides := overrides, types := tys, explicitIgnores := explicitIgnores,
      gitGlobal := gitGlobal, customIgnoreFilenames := c.customIgnoreFilenames,
      currentDir := cwd, opts := c.ignore }
  let igRoot := ib.build
  let mut its := []
  for p in c.paths.toList.reverse do
    if p == "-" then its := (p, none) :: its
    else
      let isFile := (← (Os.IO.metadata p).toBaseIO) matches .ok { type := .file, .. }
      let mut wd := (Walkdir.WalkDir.new p).followLinks (c.followLinks || isFile)
        |>.sortByFileName c.sortByFileName
      if let some d := c.maxDepth then wd := wd.maxDepth d
      if let some d := c.minDepth then wd := wd.minDepth d
      its := (p, some { it := wd.intoIter }) :: its
  let stdout ← if c.skipStdout then stdoutHandle else pure none
  let walk : Walk :=
    { its := its, igRoot := igRoot, ig := igRoot, maxFilesize := c.maxFilesize,
      skipPath := stdout, filter := c.filter }
  return (walk, errs)

/-- The walker's contract. -/
def IO.api : IO.Api Override Types Walk where
  build := WalkConfig.build
  next := Walk.next

end Leangrep.Ignore
