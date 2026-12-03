import CODE.Leangrep.Ignore.Api
import CODE.Leangrep.Ignore.Gitignore
import CODE.Leangrep.Ignore.Overrides
import CODE.Leangrep.Ignore.Types
import CODE.Leangrep.Os
import Std.Data.HashMap

/-!
Port of `ripgrep/crates/ignore/src/dir.rs` (PLAN.md P8.3): `Ignore`, the matcher that stacks
the ignore files of a directory and its parents, and `IgnoreBuilder.build`. `IgnoreMatch`,
`IgnoreOptions` and `IgnoreBuilder` are in `Ignore/Api.lean` (P1.7).

Deliberate differences from Rust:
- File reads go through `FileSystem m` (D-005); `Dir.lean` in the I/O half of the crate is the instance.
  `Path::exists` is `fileKind` returning a value; `metadata().file_type()` is `fileKind`.
- `IgnoreInner` is a value with its parent inside it, not behind an `Arc`, so matchers are
  shared by value (persistent, as in Rust).
- The cache of compiled parent matchers (`compiled`) is a `ParentCache` map that the caller
  threads through `add_parents` (P12.13, PR-10), not a `Weak` map shared by clones of the root.
- Not ported: `add_child_with_entries` / `IgnoreFilesFound` (fewer probes, same matchers). So
  `add_child_path_with_found_ignore_files` is `addChildPath`, with every probe made.
- `add_parents` (P8.4) comes after `add_child_path`, which it calls (Lean needs definitions
  before use; Rust has it first).
- `IgnoreBuilder` is a structure with defaults (Api.lean), so its setters are field updates;
  `IgnoreBuilder.new` gives the empty matchers. The global gitignore arrives already built
  (`IgnoreBuilder.gitGlobal`, D-005); `build` still drops it unless `gitGlobal` is set and the
  current directory is known, as `build_with_cwd` does.
- `matched_dir_entry` takes the entry's path and `is_dir` (the `DirEntry` type is in the I/O
  half). `is_hidden` (pathutil.rs, Unix) is `isHidden` here, on the path.
- Paths are OS strings (D-008, A-18). The first line of a `.git` file or of `commondir` is text
  (`BufRead::lines`: a line that is not UTF-8 is an error) that becomes a path, so `firstLine`
  returns its OS string (`Os.decode`): a valid U+10FFFF in it is four escapes, as in a path from
  an argument, and `Os.encode` gives the bytes back (P11.15d).
-/
namespace Leangrep.Ignore

/-- `IgnoreInner`: the ignore rules of one directory, and its parent's. -/
structure IgnoreInner where
  /-- The directory this matcher was built from. -/
  dir : String
  overrides : Override
  types : Types
  /-- The enclosing directory's matcher; `none` at the root. -/
  parent : Option IgnoreInner
  /-- An absolute parent matcher, as `add_parents` adds (the root is one too). -/
  isAbsoluteParent : Bool
  /-- Where global and explicit gitignores match from; `none` if unknown. -/
  globalGitignoresRelativeTo : Option String
  explicitIgnores : Array Gitignore
  customIgnoreFilenames : Array String
  customIgnoreMatcher : Gitignore
  ignoreMatcher : Gitignore
  gitGlobalMatcher : Gitignore
  gitIgnoreMatcher : Gitignore
  gitExcludeMatcher : Gitignore
  /-- The directory has a `.git` (directory or file) or `.jj`. -/
  hasGit : Bool
  opts : IgnoreOptions

instance : Inhabited IgnoreInner :=
  ⟨{ dir := "", overrides := .empty, types := .empty, parent := none, isAbsoluteParent := true,
     globalGitignoresRelativeTo := none, explicitIgnores := #[], customIgnoreFilenames := #[],
     customIgnoreMatcher := .empty, ignoreMatcher := .empty, gitGlobalMatcher := .empty,
     gitIgnoreMatcher := .empty, gitExcludeMatcher := .empty, hasGit := false, opts := {} }⟩

/-- `Ignore`: a directory's matcher and the absolute path `add_parents` was given. -/
structure Ignore where
  inner : IgnoreInner
  absoluteBase : Option String := none
  deriving Inhabited

namespace Pathutil

/-- `is_hidden` (Unix): the final component starts with `.`. -/
def isHidden (path : String) : Bool :=
  match fileName path with
  | some name => name.startsWith "."
  | none => false

/-- `Path::join` (Unix): an absolute `p` replaces `base`; otherwise one `/` between them. -/
def join (base p : String) : String :=
  if p.startsWith "/" || base.isEmpty then p
  else if base.endsWith "/" then base ++ p
  else base ++ "/" ++ p

end Pathutil

/-- `create_gitignore`: a matcher for files below `dir`, from the files `names` (lowest
precedence first) in `dirForIgnorefile`. Files that do not exist and read errors are skipped. -/
def createGitignore {m : Type → Type} [Monad m] [FileSystem m] (dir dirForIgnorefile : String)
    (names : Array String) (caseInsensitive : Bool) : m (Gitignore × Option Error) := do
  let mut builder := (GitignoreBuilder.new dir).caseInsensitive caseInsensitive
  let mut errs : PartialErrorBuilder := #[]
  for name in names do
    let gipath := Pathutil.join dirForIgnorefile name
    if (← FileSystem.fileKind gipath).isSome then
      match ← FileSystem.readFile gipath with
      | .error msg => errs := errs.pushIgnoreIo (.withPath gipath (.io msg))
      | .ok contents =>
        let (b, err) := builder.add gipath contents
        builder := b
        errs := errs.maybePushIgnoreIo err
  let gi ← match builder.build with
    | .ok gi => pure gi
    | .error err =>
      errs := errs.push err
      pure ((GitignoreBuilder.new dir).build.toOption.getD .empty)
  return (gi, errs.intoErrorOption)

/-- The first line of a file, as `BufRead::lines().next()`: without its `\n` or `\r\n`;
`none` for an empty file; an I/O error if it is not UTF-8. The line is a path in both callers
(`gitdir:` and `commondir`), so it is returned as an OS string. -/
private def firstLine (bytes : ByteArray) : Except String (Option String) :=
  if bytes.isEmpty then .ok none
  else
    let n := (bytes.findIdx? (· == 10)).getD bytes.size
    -- A `\r` is dropped only before a `\n`.
    let n := if n < bytes.size && n > 0 && bytes[n - 1]! == 13 then n - 1 else n
    match String.fromUTF8? (bytes.extract 0 n) with
    | some _ => .ok (some (Os.decode (bytes.extract 0 n)))
    | none => .error "stream did not contain valid UTF-8"

/-- `resolve_git_commondir`: the directory holding `info/exclude` for `dir`, which is `.git`
unless `.git` is a file (a linked worktree's `gitdir:` pointer). `.error none` means "no
exclude file, and nothing to report". -/
def resolveGitCommondir {m : Type → Type} [Monad m] [FileSystem m] (dir : String)
    (gitType : Option FileKind) : m (Except (Option Error) String) := do
  let gitDir := Pathutil.join dir ".git"
  if gitType != some .file then return .ok gitDir
  let dotGitLine ← match ← FileSystem.readFile gitDir with
    | .error msg => return .error (some (.withPath gitDir (.io msg)))
    | .ok bytes => match firstLine bytes with
      | .error msg => return .error (some (.withPath gitDir (.io msg)))
      | .ok none => return .error none
      | .ok (some l) => pure l
  let some realGitDir := dotGitLine.dropPrefix? "gitdir: " |>.map (·.toString)
    | return .error none
  let commondirFile := Pathutil.join realGitDir "commondir"
  let commondirLine ← match ← FileSystem.readFile commondirFile with
    | .error _ => return .error none
    | .ok bytes => match firstLine bytes with
      | .error msg => return .error (some (.withPath commondirFile (.io msg)))
      | .ok none => return .error none
      | .ok (some l) => pure l
  return .ok (if commondirLine.startsWith "." then Pathutil.join realGitDir commondirLine
    else commondirLine)

/-- `strip_if_is_prefix`. -/
private def stripIfIsPrefix (pfx path : String) : String :=
  (Pathutil.stripPrefix pfx path).getD path

namespace IgnoreBuilder

/-- `IgnoreBuilder::new`: no overrides, no types, no global gitignore. -/
def new : IgnoreBuilder Gitignore Override Types :=
  { overrides := .empty, types := .empty, gitGlobal := .empty }

/-- `build_with_cwd` (the current directory is `currentDir`): the root matcher, which matches
nothing until directories are added. -/
def build (self : IgnoreBuilder Gitignore Override Types) : Ignore :=
  let gitGlobalMatcher :=
    if self.opts.gitGlobal && self.currentDir.isSome then self.gitGlobal else .empty
  { inner := {
      dir := "", overrides := self.overrides, types := self.types, parent := none,
      isAbsoluteParent := true, globalGitignoresRelativeTo := self.currentDir,
      explicitIgnores := self.explicitIgnores, customIgnoreFilenames := self.customIgnoreFilenames,
      customIgnoreMatcher := .empty, ignoreMatcher := .empty, gitGlobalMatcher,
      gitIgnoreMatcher := .empty, gitExcludeMatcher := .empty, hasGit := false,
      opts := self.opts } }

end IgnoreBuilder

namespace Ignore

/-- `path` (test-only in Rust): the directory of this matcher. -/
def path (self : Ignore) : String := self.inner.dir

/-- `is_root`: the matcher has no parent. -/
def isRoot (self : Ignore) : Bool := self.inner.parent.isNone

/-- `parent`: the enclosing directory's matcher, with the same absolute base. -/
def parent (self : Ignore) : Option Ignore :=
  self.inner.parent.map ({ inner := ·, absoluteBase := self.absoluteBase })

/-- `parents`: this matcher and all its parents, innermost first. -/
def parents (self : Ignore) : List IgnoreInner :=
  go self.inner
where
  go (ig : IgnoreInner) : List IgnoreInner :=
    ig :: (match _h : ig.parent with | some p => go p | none => [])
  termination_by ig
  decreasing_by cases ig; simp_all; omega

/-- `add_child_path` (`add_child_path_with_found_ignore_files` with no entry list): the inner
matcher for the child directory `dir`. -/
def addChildPath {m : Type → Type} [Monad m] [FileSystem m] (self : Ignore) (dir : String) :
    m (IgnoreInner × Option Error) := do
  let opts := self.inner.opts
  let checkVcsDir := opts.requireGit && (opts.gitIgnore || opts.gitExclude)
  let gitType ← if checkVcsDir then FileSystem.fileKind (Pathutil.join dir ".git")
    else pure none
  let hasJj ← if checkVcsDir then
      Option.isSome <$> FileSystem.fileKind (Pathutil.join dir ".jj")
    else pure false
  let hasGit := checkVcsDir && (gitType.isSome || hasJj)
  let mut errs : PartialErrorBuilder := #[]
  let customIgMatcher ← if self.inner.customIgnoreFilenames.isEmpty then pure Gitignore.empty
    else do
      let (m, err) ← createGitignore dir dir self.inner.customIgnoreFilenames
        opts.ignoreCaseInsensitive
      errs := errs.maybePush err
      pure m
  let igMatcher ← if !opts.ignore then pure Gitignore.empty
    else do
      let (m, err) ← createGitignore dir dir #[".ignore"] opts.ignoreCaseInsensitive
      errs := errs.maybePush err
      pure m
  let giMatcher ← if !opts.gitIgnore then pure Gitignore.empty
    else do
      let (m, err) ← createGitignore dir dir #[".gitignore"] opts.ignoreCaseInsensitive
      errs := errs.maybePush err
      pure m
  let giExcludeMatcher ← if !opts.gitExclude then pure Gitignore.empty
    else match ← resolveGitCommondir dir gitType with
      | .ok gitDir => do
        let (m, err) ← createGitignore dir gitDir #["info/exclude"] opts.ignoreCaseInsensitive
        errs := errs.maybePush err
        pure m
      | .error err =>
        errs := errs.maybePush err
        pure Gitignore.empty
  let ig : IgnoreInner := { self.inner with
    dir, parent := some self.inner, isAbsoluteParent := false,
    customIgnoreMatcher := customIgMatcher, ignoreMatcher := igMatcher,
    gitIgnoreMatcher := giMatcher, gitExcludeMatcher := giExcludeMatcher, hasGit }
  return (ig, errs.intoErrorOption)

/-- The compiled matchers of parent directories, by canonical path: dir.rs's `compiled` map.
Rust shares one between every clone of the root matcher through a `Weak`; the walk threads
this one through `addParents` instead, so it is only valid with the one root matcher it was
filled from. -/
abbrev ParentCache := Std.HashMap String Ignore

/-- `add_parents`: a root matcher stacked with the ignore files of every parent directory of
`path` (canonicalized), from `/` down. `self` comes back unchanged when no option needs the
parents or `path` cannot be canonicalized (that error is dropped, as in Rust). A parent found
in `cache` is not read again (and so reports no error twice); the cache comes back with the
parents this call built. -/
def addParents {m : Type → Type} [Monad m] [FileSystem m] (self : Ignore) (path : String)
    (cache : ParentCache) : m (Ignore × Option Error × ParentCache) := do
  let opts := self.inner.opts
  if !opts.parents && !opts.gitIgnore && !opts.gitExclude && !opts.gitGlobal then
    return (self, none, cache)
  if !self.isRoot then
    panic! "Ignore::add_parents called on non-root matcher" -- unreachable: callers pass the root matcher (Rust panics too)
  let .ok absoluteBase ← FileSystem.canonicalize path | return (self, none, cache)
  -- The parents, from child to root.
  let mut parents : Array String := #[]
  let mut p := absoluteBase
  for _ in [0:absoluteBase.length] do
    match Pathutil.parent p with
    | some q => parents := parents.push q; p := q
    | none => break
  let mut errs : PartialErrorBuilder := #[]
  let mut ig := self
  let mut cache := cache
  for parent in parents.reverse do
    if let some prebuilt := cache[parent]? then
      ig := { prebuilt with absoluteBase := some absoluteBase }
      continue
    let (igtmp, err) ← ig.addChildPath parent
    errs := errs.maybePush err
    let hasGit ← if opts.requireGit && opts.gitIgnore then do
        let git := (← FileSystem.fileKind (Pathutil.join parent ".git")).isSome
        let jj := (← FileSystem.fileKind (Pathutil.join parent ".jj")).isSome
        pure (git || jj)
      else pure false
    ig := { inner := { igtmp with isAbsoluteParent := true, hasGit },
            absoluteBase := some absoluteBase }
    cache := cache.insert parent ig
  return (ig, errs.intoErrorOption, cache)

/-- `add_child`: the matcher for the child directory `dir`, reading its ignore files. A
matcher is always returned; errors from ignore files are returned beside it. -/
def addChild {m : Type → Type} [Monad m] [FileSystem m] (self : Ignore) (dir : String) :
    m (Ignore × Option Error) := do
  let (ig, err) ← self.addChildPath dir
  return ({ inner := ig, absoluteBase := self.absoluteBase }, err)

/-- `has_any_ignore_rules`: should any ignore file be matched at all? -/
def hasAnyIgnoreRules (self : Ignore) : Bool :=
  let opts := self.inner.opts
  opts.ignore || opts.gitGlobal || opts.gitIgnore || opts.gitExclude
    || !self.inner.customIgnoreFilenames.isEmpty || !self.inner.explicitIgnores.isEmpty

/-- The five ignore-file matches `matched_ignore` accumulates over the parents. -/
private structure IgnoreAcc where
  custom : Match IgnoreMatch := .none
  ignore : Match IgnoreMatch := .none
  gi : Match IgnoreMatch := .none
  giExclude : Match IgnoreMatch := .none
  sawGit : Bool := false

/-- One step of either loop of `matched_ignore`: fill each match still `none` from `ig`. -/
private def accumulate (anyGit : Bool) (path : String) (isDir : Bool) (acc : IgnoreAcc)
    (ig : IgnoreInner) : IgnoreAcc :=
  let get (g : Gitignore) := (g.matched path isDir).map IgnoreMatch.gitignore
  { custom := if acc.custom.isNone then get ig.customIgnoreMatcher else acc.custom
    ignore := if acc.ignore.isNone then get ig.ignoreMatcher else acc.ignore
    gi := if anyGit && !acc.sawGit && acc.gi.isNone then get ig.gitIgnoreMatcher else acc.gi
    giExclude := if anyGit && !acc.sawGit && acc.giExclude.isNone
      then get ig.gitExcludeMatcher else acc.giExclude
    sawGit := acc.sawGit || ig.hasGit }

/-- `matched_ignore`: match only the ignore files of this directory and its parents, then the
explicit and global ones. -/
def matchedIgnore (self : Ignore) (path : String) (isDir : Bool) : Match IgnoreMatch := Id.run do
  let parents := self.parents
  let anyGit := !self.inner.opts.requireGit || parents.any (·.hasGit)
  let relative := parents.takeWhile (!·.isAbsoluteParent)
  let mut acc := relative.foldl (accumulate anyGit path isDir) {}
  if self.inner.opts.parents then
    if let some absParentPath := self.absoluteBase then
      let rel := match relative.getLast? with
        | none => path
        | some ig =>
          -- A search root of `.` (as some tools pass): stripping a leading `.` from the path
          -- below would mangle a hidden file name.
          if Pathutil.isCurDir ig.dir then path
          else
            let withoutDotSlash := stripIfIsPrefix "./" ig.dir
            let relativeBase := stripIfIsPrefix withoutDotSlash path
            stripIfIsPrefix "/" relativeBase
      let absPath := Pathutil.join absParentPath rel
      acc := (parents.dropWhile (!·.isAbsoluteParent)).foldl (accumulate anyGit absPath isDir) acc
  let mut mExplicit : Match IgnoreMatch := .none
  for gi in self.inner.explicitIgnores.reverse do
    if !mExplicit.isNone then break
    mExplicit := (gi.matched path isDir).map IgnoreMatch.gitignore
  let mGlobal := if anyGit then (self.inner.gitGlobalMatcher.matched path isDir).map
      IgnoreMatch.gitignore
    else .none
  return acc.custom.or acc.ignore |>.or acc.gi |>.or acc.giExclude |>.or mGlobal |>.or mExplicit

/-- `matched`: is the path (a directory if `isDir`) ignored or whitelisted? Overrides first,
then ignore files, then file types; a whitelist match is kept only if nothing ignores. -/
def matched (self : Ignore) (path : String) (isDir : Bool) : Match IgnoreMatch := Id.run do
  let path := (Pathutil.stripPrefix "./" path).getD path
  if !self.inner.overrides.isEmpty then
    let mat := (self.inner.overrides.matched path isDir).map IgnoreMatch.override
    if !mat.isNone then return mat
  let mut whitelisted : Match IgnoreMatch := .none
  if self.hasAnyIgnoreRules then
    let mat := self.matchedIgnore path isDir
    if mat.isIgnore then return mat
    else if mat.isWhitelist then whitelisted := mat
  if !self.inner.types.isEmpty then
    let mat := (self.inner.types.matched path isDir).map IgnoreMatch.types
    if mat.isIgnore then return mat
    else if mat.isWhitelist then whitelisted := mat
  return whitelisted

/-- `matched_dir_entry` for the entry at `path`: `matched`, then hidden files. -/
def matchedDirEntry (self : Ignore) (path : String) (isDir : Bool) : Match IgnoreMatch :=
  let m := self.matched path isDir
  if m.isNone && self.inner.opts.hidden && Pathutil.isHidden path then .ignore .hidden else m

end Ignore

/-- The contract of the pure half of the crate (`Ignore/Api.lean`). -/
def api : Api Gitignore GitignoreBuilder Override OverrideBuilder Types TypesBuilder Ignore where
  gitignore := {
    empty := .empty, builderNew := GitignoreBuilder.new,
    caseInsensitive := GitignoreBuilder.caseInsensitive,
    allowUnclosedClass := GitignoreBuilder.allowUnclosedClass,
    addLine := GitignoreBuilder.addLine, add := GitignoreBuilder.add,
    build := GitignoreBuilder.build, path := Gitignore.path, isEmpty := Gitignore.isEmpty,
    len := Gitignore.len, numIgnores := Gitignore.numIgnores,
    numWhitelists := Gitignore.numWhitelists, matched := Gitignore.matched,
    matchedPathOrAnyParents := Gitignore.matchedPathOrAnyParents }
  overrides := {
    empty := .empty, builderNew := OverrideBuilder.new, add := OverrideBuilder.add,
    caseInsensitive := OverrideBuilder.caseInsensitive,
    allowUnclosedClass := OverrideBuilder.allowUnclosedClass, build := OverrideBuilder.build,
    path := Override.path, isEmpty := Override.isEmpty, numIgnores := Override.numIgnores,
    numWhitelists := Override.numWhitelists, matched := Override.matched }
  types := {
    empty := .empty, builderNew := TypesBuilder.new, addDefaults := TypesBuilder.addDefaults,
    add := TypesBuilder.add, addDef := TypesBuilder.addDef, select := TypesBuilder.select,
    negate := TypesBuilder.negate, clear := TypesBuilder.clear, build := TypesBuilder.build,
    isEmpty := Types.isEmpty, len := Types.len, definitions := Types.definitions,
    matched := Types.matched }
  dir := {
    build := IgnoreBuilder.build, addParents := Ignore.addParents, addChild := Ignore.addChild,
    parent := Ignore.parent, isRoot := Ignore.isRoot, matchedDirEntry := Ignore.matchedDirEntry }

end Leangrep.Ignore
