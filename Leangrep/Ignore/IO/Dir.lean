import Leangrep.Ignore.Dir

/-!
The `FileSystem IO` instance for the directory matcher of `ripgrep/crates/ignore/src/dir.rs`
(D-005, PLAN.md P8.3): the reads `Ignore/Dir.lean` makes, done with Lean's standard library.
`fileKind` follows symbolic links, as Rust's `fs::metadata` and `Path::exists` do.
-/
namespace Leangrep.Ignore

instance : FileSystem IO where
  readFile p := do
    try return .ok (← IO.FS.readBinFile p) catch e => return .error (toString e)
  fileKind p := do
    try
      let md ← System.FilePath.metadata p
      return some (match md.type with
        | .dir => .dir
        | .file => .file
        | _ => .other)
    catch _ => return none
  canonicalize p := do
    try return .ok (← IO.FS.realPath p).toString catch e => return .error (toString e)

end Leangrep.Ignore
