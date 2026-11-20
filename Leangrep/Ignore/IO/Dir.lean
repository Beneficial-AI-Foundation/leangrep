import Leangrep.Ignore.Dir
import Leangrep.Os.IO

/-!
The `FileSystem IO` instance for the directory matcher of `ripgrep/crates/ignore/src/dir.rs`
(D-005, PLAN.md P8.3): the reads `Ignore/Dir.lean` makes, done through `Os.IO` (paths are OS
strings, D-008, A-18: a path with an escape character, a name that is not UTF-8 or one holding
U+10FFFF, cannot go to Lean's standard library). `fileKind` follows symbolic links, as Rust's `fs::metadata` and
`Path::exists` do.
-/
namespace Leangrep.Ignore

instance : FileSystem IO where
  readFile p := do
    try return .ok (← (← Os.IO.openRead p).readBinToEnd) catch e => return .error (toString e)
  fileKind p := do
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
