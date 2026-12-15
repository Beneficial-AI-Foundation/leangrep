import CODE.Leangrep.Ignore.Dir
import CODE.Leangrep.Log.IO
import CODE.Leangrep.Os.IO

/-!
The `FileSystem IO` instance for the directory matcher of `ripgrep/crates/ignore/src/dir.rs`
(D-005, PLAN.md P8.3): the reads `Ignore/Dir.lean` makes, done through `Os.IO` (paths are OS
strings, D-008, A-18: a path with an escape character, a name that is not UTF-8 or one holding
U+10FFFF, cannot go to Lean's standard library). `fileKind` follows symbolic links, as Rust's `fs::metadata` and
`Path::exists` do.

`readFile` logs `gitignore.rs:409` ("opened gitignore file", P11.18) for the ignore files that
`create_gitignore` reads, where Rust's `GitignoreBuilder::add` logs it: `Ignore/Dir.lean` is
pure (D-005), so its IO instance logs, between opening and reading as Rust does. The two other
reads of `Dir.lean`, the `.git` file and `commondir` (`resolve_git_commondir`), are told apart
by their names, since the `FileSystem` class (`Api.lean`) does not say why a file is read.
-- ponytail: an ignore file named `.git` or `commondir` would not be logged; rg names only
`.gitignore`, `.ignore` and `.rgignore`. A `FileSystem` method for ignore files (an `Api.lean`
change) if that ever matters.
-/
namespace Leangrep.Ignore

instance : FileSystem IO where
  readFile p := do
    try
      let file ← Os.IO.openRead p
      let name := (p.splitOn "/").getLast!
      if name != ".git" && name != "commondir" then
        Log.debug "Leangrep.Ignore.IO.Dir" "SRC/LEAN/CODE/Leangrep/Ignore/IO/Dir.lean" 29
          s!"opened gitignore file: {p}"
      return .ok (← file.readBinToEnd)
    catch e => return .error (toString e)
  fileKind p := do
    -- Windows: `addParents` goes from `C:/a` to `C:` and then to the empty path, which is no
    -- directory there (the probes would be of the current one): nothing is in it. No other probe has
    -- no `/` in it, or is of `.git/info/exclude` itself.
    if System.Platform.isWindows && (!p.contains '/' || p == ".git/info/exclude") then return none
    try
      let md ← Os.IO.metadata p
      return some (match md.type with
        | .dir => .dir
        | .file => .file
        | _ => .other)
    catch _ => return none
  canonicalize p := do
    try return .ok (← Os.IO.realPath p) catch e => return .error (toString e)

end Leangrep.Ignore
