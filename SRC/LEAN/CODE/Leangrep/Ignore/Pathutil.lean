/-!
Port of `ripgrep/crates/ignore/src/pathutil.rs`: path helpers of the ignore crate. Paths are
`String` (D-008); the Unix versions only (D-014), which work on the path's bytes, so a byte
prefix of a valid UTF-8 path is a string prefix.

Deliberate differences from Rust:
- `is_hidden` takes a `DirEntry` and is ported with its first caller, the directory matcher
  (P8.3).
- `parent` and `isCurDir` are not in `pathutil.rs`: they are the parts of `std::path::Path`
  (`parent`, `== Path::new(".")`) that `gitignore.rs` uses.
-/
namespace Leangrep.Ignore.Pathutil

/-- `strip_prefix`: the rest of `path` after the byte prefix `pfx`, if it has it. -/
def stripPrefix (pfx path : String) : Option String :=
  (path.dropPrefix? pfx).map (·.toString)

/-- `is_file_name`: the path has no `/`, so its parent is empty. -/
def isFileName (path : String) : Bool := !path.contains '/'

/-- `file_name`: the final component, or `none` when the path is empty, or ends in `.` (which
also covers `..`). -/
def fileName (path : String) : Option String :=
  if path.isEmpty || path.back == '.' then none
  else some (path.splitOn "/").getLast!

/-- `Path::new(s) == Path::new(".")`: the only component is `.` (`.`, `./`, `./.`, ...). -/
def isCurDir (s : String) : Bool :=
  match s.splitOn "/" with
  | "." :: rest => rest.all (fun c => c.isEmpty || c == ".")
  | _ => false

/-- `Path::parent`: drop trailing `/`, then the last component; `none` for the empty path and
for `/`. The parent of a one-component path is the empty path, or `/` if it is absolute.
On Windows (where the walker hands the matchers its paths with `/`) a drive is a root, as there:
`C:`, `C:/`, `//?/C:/` and the shim's network root `?:/` have no parent, and the parent of `C:/a`
is `C:/`.
-- ponytail: textual; `.` components inside the path are not skipped as `Path::parent` skips
them (`a/.` has parent `` in Rust, `a` here); normalise first if the walker ever yields them. -/
def parent (path : String) : Option String :=
  let comps := (path.splitOn "/").reverse.dropWhile String.isEmpty |>.reverse
  if isDrive ("/".intercalate comps) then none else
  match comps.dropLast with
  | [] => if comps.isEmpty then none else some ""
  | ps =>
    let p := "/".intercalate (ps.reverse.dropWhile String.isEmpty |>.reverse)
    some (if p.isEmpty && path.startsWith "/" then "/" else if isDrive p then p ++ "/" else p)
where
  /-- A Windows drive, `C:` (`?:` is the shim's network root), alone or after `//?/` or `//./`;
  never one elsewhere, where `C:` is a file name. -/
  isDrive (c : String) : Bool :=
    System.Platform.isWindows && match c.toList with
      | [d, ':'] | ['/', '/', '?', '/', d, ':'] | ['/', '/', '.', '/', d, ':'] => d.isAlpha || d == '?'
      | _ => false

end Leangrep.Ignore.Pathutil
