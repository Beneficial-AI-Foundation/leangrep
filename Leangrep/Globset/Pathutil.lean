/-!
Port of `ripgrep/crates/globset/src/pathutil.rs`: the file name and extension of a path given
as bytes, and path normalisation.

Deliberate differences from Rust:
- `Cow<[u8]>` is `ByteArray`; borrowing versus owning is not visible in Lean.
- `normalize_path` is the Unix version only (D-014): it returns the path unchanged.
-/
namespace Leangrep.Globset.Pathutil

/-- The index of the last `b` in `bs`. -/
private def rfindByte (bs : ByteArray) (b : UInt8) : Option Nat := Id.run do
  let mut i := bs.size
  while i > 0 do
    i := i - 1
    if bs[i]! == b then return some i
  return none

/-- `file_name`: the final component of the path, or `none` when the path is empty or ends in
`..`. -/
def fileName (path : ByteArray) : Option ByteArray :=
  if path.isEmpty then none
  else
    let lastSlash := (rfindByte path '/'.toUInt8).map (· + 1) |>.getD 0
    let got := path.extract lastSlash path.size
    if got == "..".toUTF8 then none else some got

/-- `file_name_ext`: the part of a file name from its last `.` (included), or `none` when the
name is empty or has no `.`. Unlike `std::path::Path::extension`, `.rs` has the extension
`.rs`. -/
def fileNameExt (name : ByteArray) : Option ByteArray :=
  if name.isEmpty then none
  else (rfindByte name '.'.toUInt8).map fun i => name.extract i name.size

/-- `normalize_path`: Unix uses only `/`, so the path is unchanged. -/
def normalizePath (path : ByteArray) : ByteArray := path

end Leangrep.Globset.Pathutil
