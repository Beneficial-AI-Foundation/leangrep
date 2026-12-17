import CODE.Leangrep.Ignore.Dir
import CODE.Leangrep.Log.IO
import CODE.Leangrep.Os.IO

/-!
The I/O half of `ripgrep/crates/ignore/src/gitignore.rs` (D-005, PLAN.md P8.4):
`Gitignore::new`, `Gitignore::global`, `GitignoreBuilder::build_global`, and the readers of
git's configuration that find `core.excludesFile`. The parser of that setting
(`parse_excludes_file`) is pure, in `Ignore/Gitignore.lean`.

Deliberate differences from Rust:
- `GitignoreBuilder.addPath` is Rust's `add(path)`: it reads the file, then calls the pure
  `add` on its contents. Between opening and reading it logs `gitignore.rs:409` through the
  facade (`Log/IO.lean`, P11.18), as Rust does. A read error is tagged with line 1, where Rust
  tags the line its `lines()` loop failed on: the two agree for a folder, which opens but cannot be
  read (`--ignore-file DIR`: `DIR: line 1: Is a directory (os error 21)`).
- Paths are OS strings (D-008, A-18). `addPath` opens the file through `Os.IO.openRead`
  (P11.15c), so a path that is not UTF-8 (`--ignore-file`) works; the git configuration files
  (`readContents`), the check that `core.excludesFile` is a file (`buildGlobal`) and the
  environment variables that name a path (`HOME`, `XDG_CONFIG_HOME`, `GIT_CONFIG_GLOBAL`,
  `GIT_CONFIG_SYSTEM`: `Os.IO.getEnvOs`, `var_os`) do the same since P11.15d.
- `home_dir` is `$HOME` only.
  -- ponytail: no `getpwuid` fallback when `$HOME` is unset (needs FFI); `none` then.
-/
namespace Leangrep.Ignore

/-- `home_dir`: `$HOME` (`%USERPROFILE%` on Windows), if set. -/
def homeDir : IO (Option String) := Os.IO.getEnvOs Os.IO.homeVar

/-- The contents of a file, or `none` if it cannot be read. -/
private def readContents (path : String) : IO (Option ByteArray) := do
  try return some (← (← Os.IO.openRead path).readBinToEnd) catch _ => return none

/-- An environment variable's value as a path, unless unset or empty. -/
private def envPath (name : String) : IO (Option String) := do
  return (← Os.IO.getEnvOs name).filter (!·.isEmpty)

/-- `gitconfig_global_env_contents`: the file `$GIT_CONFIG_GLOBAL` names. -/
def gitconfigGlobalEnvContents : IO (Option ByteArray) := do
  let some path ← envPath "GIT_CONFIG_GLOBAL" | return none
  readContents path

/-- `gitconfig_system_contents`: `$GIT_CONFIG_SYSTEM`, or `/etc/gitconfig`. -/
def gitconfigSystemContents : IO (Option ByteArray) := do
  readContents ((← envPath "GIT_CONFIG_SYSTEM").getD "/etc/gitconfig")

/-- `gitconfig_home_contents`: `$HOME/.gitconfig`. -/
def gitconfigHomeContents : IO (Option ByteArray) := do
  let some home ← homeDir | return none
  readContents (Pathutil.join home ".gitconfig")

/-- `$XDG_CONFIG_HOME` if set and not empty, else `$HOME/.config`. -/
private def xdgConfigHome : IO (Option String) := do
  if let some x ← envPath "XDG_CONFIG_HOME" then return some x
  return (← homeDir).map (Pathutil.join · ".config")

/-- `gitconfig_xdg_contents`: `$XDG_CONFIG_HOME/git/config`. -/
def gitconfigXdgContents : IO (Option ByteArray) := do
  let some dir ← xdgConfigHome | return none
  readContents (Pathutil.join dir "git/config")

/-- `excludes_file_default`: `$XDG_CONFIG_HOME/git/ignore`. -/
def excludesFileDefault : IO (Option String) := do
  return (← xdgConfigHome).map (Pathutil.join · "git/ignore")

/-- `gitconfig_excludes_path`: `core.excludesFile` from `$GIT_CONFIG_GLOBAL` (which replaces
the next two), `~/.gitconfig`, the XDG config, then the system config; else the default. -/
def gitconfigExcludesPath : IO (Option String) := do
  let home ← homeDir
  let parse (c : Option ByteArray) := c.bind (parseExcludesFile home)
  if let some p := parse (← gitconfigGlobalEnvContents) then return some p
  if let some p := parse (← gitconfigHomeContents) then return some p
  if let some p := parse (← gitconfigXdgContents) then return some p
  if let some p := parse (← gitconfigSystemContents) then return some p
  excludesFileDefault

namespace GitignoreBuilder

/-- `add(path)`: read the gitignore file at `path` and add its globs. -/
def addPath (self : GitignoreBuilder) (path : String) : IO (GitignoreBuilder × Option Error) := do
  match ← (Os.IO.openRead path).toBaseIO with
  | .error e => return (self, some (.withPath path (.io (toString e))))
  | .ok file =>
    Log.debug "Leangrep.Ignore.IO.Gitignore" "SRC/LEAN/CODE/Leangrep/Ignore/IO/Gitignore.lean" 84
      s!"opened gitignore file: {path}"
    -- A read error is tagged with its line, as Rust's `lines()` loop does (a folder: line 1).
    -- ponytail: the file is read whole, so a read error after some lines still says line 1;
    -- reading line by line would give Rust's number.
    match ← file.readBinToEnd.toBaseIO with
    | .error e => return (self, some ((Error.io (toString e)).tagged path 1))
    | .ok contents => return self.add path contents

/-- Build, keeping partial errors; on failure an empty matcher and every error. -/
private def buildKeeping (self : GitignoreBuilder) (errs : PartialErrorBuilder) :
    Gitignore × Option Error :=
  match self.build with
  | .ok gi => (gi, errs.intoErrorOption)
  | .error err => (.empty, PartialErrorBuilder.intoErrorOption (errs.push err))

/-- `build_global`: the matcher of git's global excludes file, empty if there is none. -/
def buildGlobal (self : GitignoreBuilder) : IO (Gitignore × Option Error) := do
  let some path ← gitconfigExcludesPath | return (.empty, none)
  let isFile := (← (Os.IO.metadata path).toBaseIO) matches .ok { type := .file, .. }
  if !isFile then return (.empty, none)
  let (b, err) ← self.addPath path
  return b.buildKeeping (PartialErrorBuilder.maybePushIgnoreIo #[] err)

end GitignoreBuilder

namespace Gitignore

/-- `Gitignore::new`: a matcher from the file at `path`, rooted at its directory. -/
def new (path : String) : IO (Gitignore × Option Error) := do
  let (b, err) ← (GitignoreBuilder.new ((Pathutil.parent path).getD "/")).addPath path
  return GitignoreBuilder.buildKeeping b (PartialErrorBuilder.maybePushIgnoreIo #[] err)

/-- `Gitignore::global`: `build_global` rooted at the current directory. -/
def global : IO (Gitignore × Option Error) := do
  (GitignoreBuilder.new (← Os.IO.currentDirOs)).buildGlobal

end Gitignore

end Leangrep.Ignore
