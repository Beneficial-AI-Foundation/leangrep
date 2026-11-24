/-!
Port of `ripgrep/crates/globset/src/pathutil.rs`: the file name and extension of a path given
as bytes, and path normalisation.

Deliberate differences from Rust:
- `Cow<[u8]>` is `ByteArray`; borrowing versus owning is not visible in Lean.
- `normalize_path` is the Unix version only (D-014): it returns the path unchanged.
- `afterLastSlash` and `lastComponent` are not in `pathutil.rs` (PLAN.md P13.18).
-/
namespace Leangrep.Globset.Pathutil

/-- The index of the last `b` among the first `i` bytes of `bs` (a total recursion, so that a
proof can unfold it: a `while` loop does not unfold; PLAN.md P13.45). -/
def rfindByteBefore (bs : ByteArray) (b : UInt8) : Nat → Option Nat
  | 0 => none
  | i + 1 => if bs[i]! == b then some i else rfindByteBefore bs b i

/-- The index of the last `b` in `bs`. -/
def rfindByte (bs : ByteArray) (b : UInt8) : Option Nat := rfindByteBefore bs b bs.size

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

/-- The index after the last `/` among the first `i` bytes of `bs`; 0 when there is none. -/
def afterLastSlash (bs : ByteArray) : Nat → Nat
  | 0 => 0
  | i + 1 => if bs[i]! == '/'.toUInt8 then i + 1 else afterLastSlash bs i

/-- Not in Rust (PLAN.md P13.18): the text after the path's last `/`: all of it when there is
none, empty when the path ends in `/`. Unlike `fileName`, a last component `..` is returned as it
is, so the basename prefix and suffix strategies agree with the glob's regex on such a path. -/
def lastComponent (path : ByteArray) : ByteArray :=
  path.extract (afterLastSlash path path.size) path.size

/-- `normalize_path`: Unix uses only `/`, so the path is unchanged. -/
def normalizePath (path : ByteArray) : ByteArray := path

end Leangrep.Globset.Pathutil
