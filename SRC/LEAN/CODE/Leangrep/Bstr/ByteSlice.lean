import CODE.Leangrep.Memchr
import CODE.Leangrep.Bstr.Utf8

/-!
Port of the `ByteSlice` methods of `bstr-1.13.0/src/ext_slice.rs` that ripgrep calls:
`to_str_lossy`, `find`, `rfind`, `find_iter`, `find_byte`, `rfind_byte`, `replace`, `lines`,
`lines_with_terminator`, `trim`, `trim_start`, `trim_end`. The whitespace scans come from
`src/unicode/whitespace.rs`.

Deliberate differences from Rust:
- Functions return copies (`ByteArray`, `Array ByteArray`) where Rust returns sub-slices or
  iterators. Searching within a range is done with `Leangrep.Memchr` directly.
- `to_str_lossy` builds the string from `Utf8.chars` instead of looping over `validate`; both
  substitute maximal subparts, and the `to_str_lossy` test pins this down.
- `whitespace_len_fwd` and `whitespace_len_rev` decode scalar values and test them against
  the `White_Space` property instead of running bstr's precompiled `\s+` DFAs. Both accept
  exactly the valid UTF-8 encodings of `White_Space` characters.
-/
namespace Leangrep.Bstr.ByteSlice

open Leangrep.Memchr

/-- Decode lossily into a string, replacing each maximal invalid subpart with U+FFFD. -/
def toStrLossy (bs : ByteArray) : String :=
  match String.fromUTF8? bs with
  | some s => s
  | none => (Utf8.chars bs).foldl String.push ""

/-- The first occurrence of `needle`. -/
def find (bs needle : ByteArray) : Option Nat := memmem.find bs needle

/-- The last occurrence of `needle`. -/
def rfind (bs needle : ByteArray) : Option Nat := memmem.rfind bs needle

/-- The starts of the non-overlapping occurrences of `needle`, left to right. An empty needle
matches at every position, including `bs.size`. -/
def findIter (bs needle : ByteArray) : Array Nat := Id.run do
  let finder := memmem.Finder.new needle
  let mut out := #[]
  let mut pos := 0
  -- Each match advances `pos` by at least one, so `bs.size + 1` steps suffice.
  for _ in [0:bs.size + 1] do
    if bs.size < pos then break
    match finder.find bs pos with
    | none => break
    | some i =>
      out := out.push i
      pos := i + max 1 needle.size
  return out

/-- The first occurrence of `byte`. -/
def findByte (bs : ByteArray) (byte : UInt8) : Option Nat := memchr byte bs

/-- The last occurrence of `byte`. -/
def rfindByte (bs : ByteArray) (byte : UInt8) : Option Nat := memrchr byte bs

/-- Replace every match of `needle` with `replacement` (Rust `replace`, via `replace_into`). -/
def replace (bs needle replacement : ByteArray) : ByteArray := Id.run do
  let mut dest := ByteArray.empty
  let mut last := 0
  for start in findIter bs needle do
    dest := dest ++ bs.extract last start ++ replacement
    last := start + needle.size
  return dest ++ bs.extract last bs.size

/-- The lines, each with its `\n` if it has one (Rust `LinesWithTerminator`). Concatenating
them gives back `bs`. -/
def linesWithTerminator (bs : ByteArray) : Array ByteArray := Id.run do
  let mut out := #[]
  let mut pos := 0
  for _ in [0:bs.size] do
    if bs.size ≤ pos then break
    match memchr '\n'.toUInt8 bs pos with
    | none =>
      out := out.push (bs.extract pos bs.size)
      pos := bs.size
    | some e =>
      out := out.push (bs.extract pos (e + 1))
      pos := e + 1
  return out

/-- Drop a trailing `\n` or `\r\n` (Rust `trim_last_terminator`). -/
private def trimLastTerminator (s : ByteArray) : ByteArray :=
  if s.size > 0 && s[s.size - 1]! == '\n'.toUInt8 then
    let s := s.extract 0 (s.size - 1)
    if s.size > 0 && s[s.size - 1]! == '\r'.toUInt8 then s.extract 0 (s.size - 1) else s
  else s

/-- The lines without their terminators, `\n` or `\r\n` (Rust `Lines`). -/
def lines (bs : ByteArray) : Array ByteArray :=
  (linesWithTerminator bs).map trimLastTerminator

/-- The Unicode `White_Space` property (regex-syntax `perl_space::WHITE_SPACE`). -/
def isWhiteSpace (c : Char) : Bool :=
  let n := c.toNat
  (0x09 ≤ n && n ≤ 0x0D) || n == 0x20 || n == 0x85 || n == 0xA0 || n == 0x1680
    || (0x2000 ≤ n && n ≤ 0x200A) || n == 0x2028 || n == 0x2029 || n == 0x202F
    || n == 0x205F || n == 0x3000

/-- The end of the leading whitespace. -/
private def whitespaceLenFwd (bs : ByteArray) : Nat := Id.run do
  let mut i := 0
  for _ in [0:bs.size] do
    match Utf8.decode bs i with
    | (some c, size) => if isWhiteSpace c then i := i + size else break
    | (none, _) => break
  return i

/-- The start of the trailing whitespace. -/
private def whitespaceLenRev (bs : ByteArray) : Nat := Id.run do
  let mut e := bs.size
  for _ in [0:bs.size] do
    match Utf8.decodeLast bs 0 e with
    | (some c, size) => if isWhiteSpace c then e := e - size else break
    | (none, _) => break
  return e

/-- Remove leading `White_Space` characters. -/
def trimStart (bs : ByteArray) : ByteArray := bs.extract (whitespaceLenFwd bs) bs.size

/-- Remove trailing `White_Space` characters. -/
def trimEnd (bs : ByteArray) : ByteArray := bs.extract 0 (whitespaceLenRev bs)

/-- Remove leading and trailing `White_Space` characters. -/
def trim (bs : ByteArray) : ByteArray := trimEnd (trimStart bs)

end Leangrep.Bstr.ByteSlice
