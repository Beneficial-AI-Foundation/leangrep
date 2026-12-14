import CODE.Leangrep.Ignore.IO.Walk
import CODE.Leangrep.Os.IO
import CODE.Leangrep.Core.Messages
import CODE.Leangrep.Core.Logger

/-!
Port of `ripgrep/crates/core/haystack.rs`: a walked entry plus the rule for whether it is
searched (explicit paths and files are; directories and other kinds are not).

Deliberate differences from the Rust:

- `is_dir` and `is_explicit` are in `IO`, because a symbolic link's target is checked with
  `Os.IO.isDir` (`Path::is_dir`, over OS strings: P11.15c).
- The `log::debug!` for a skipped entry (`haystack.rs:70`) is `Logger.debug` with Rust's text
  (P11.12), except that it does not show the entry's `metadata`: `DirEntry::metadata` is not
  ported (`Ignore/IO/Api.lean`), so the line ends with `metadata: not shown`. Only that
  stderr text differs (D-015 compares none).
-/
namespace Leangrep.Core

open Leangrep.Ignore (DirEntry)

/-- `HaystackBuilder`. -/
structure HaystackBuilder where
  stripDotPrefix : Bool := false
  deriving Inhabited

/-- `Haystack`. -/
structure Haystack where
  dent : DirEntry
  stripDotPrefix : Bool
  deriving Inhabited

namespace Haystack

/-- `path`: without a leading `./` when rg chose the path itself. -/
def path (self : Haystack) : String :=
  let p := self.dent.path
  -- Rust's `Path::strip_prefix("./")` works on components, so repeated slashes go too.
  if self.stripDotPrefix && p.startsWith "./" then
    (p.drop 2).dropWhile (· == '/') |>.toString
  else p

/-- `is_stdin`. -/
def isStdin (self : Haystack) : Bool := self.dent.isStdin

/-- `is_dir`: a directory, or a symbolic link to one. -/
def isDir (self : Haystack) : IO Bool := do
  let some ft := self.dent.fileType | return false
  if ft == .dir then return true
  return self.dent.pathIsSymlink && (← Os.IO.isDir self.dent.path)

/-- `is_file`. -/
def isFile (self : Haystack) : Bool := self.dent.fileType == some .file

/-- `is_explicit`: stdin, or a path given on the command line that is not a directory. -/
def isExplicit (self : Haystack) : IO Bool := do
  if self.isStdin then return true
  return self.dent.depth == 0 && !(← self.isDir)

end Haystack

namespace HaystackBuilder

/-- Rust's `{:?}` of `DirEntry::file_type()`: `Some(FileType { is_file: .., .. })`, or `None`
for stdin. -/
private def debugFileType : Option IO.FS.FileType → String
  | none => "None"
  | some ft =>
    s!"Some(FileType \{ is_file: {ft == .file}, is_dir: {ft == .dir}, is_symlink: {ft == .symlink}, .. })"

/-- `build`. -/
def build (self : HaystackBuilder) (dent : DirEntry) : IO (Option Haystack) := do
  let hay : Haystack := { dent, stripDotPrefix := self.stripDotPrefix }
  if let some err := hay.dent.err then Messages.ignoreMessage (toString err)
  if ← hay.isExplicit then return some hay
  if hay.isFile then return some hay
  -- We got nothing. Emit a debug message, but only if this isn't a directory. Otherwise,
  -- emitting messages for directories is just noisy.
  unless ← hay.isDir do
    Logger.debug "Leangrep.Core.Haystack" "SRC/LEAN/CODE/Leangrep/Core/Haystack.lean" 81
      s!"ignoring {hay.dent.path}: failed to pass haystack filter: \
         file type: {debugFileType hay.dent.fileType}, metadata: not shown"
  return none

/-- `build_from_result`: a walk error is reported and skipped. -/
def buildFromResult (self : HaystackBuilder) (result : Except Ignore.Error DirEntry) :
    IO (Option Haystack) := do
  match result with
  | .ok dent => self.build dent
  | .error err =>
    Messages.errMessage (toString err)
    return none

end HaystackBuilder

end Leangrep.Core
