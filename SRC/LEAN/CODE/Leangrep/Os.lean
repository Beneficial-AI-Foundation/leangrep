import CODE.Leangrep.Bstr.Utf8

/-!
`Leangrep.Os`: how the port carries an `OsStr` (a Unix argument, path or file name: any byte
string) inside a `String` (DECISIONS.md D-008 as amended by A-18, PR-6 part 2a). It ports no
Rust file. Rust's `OsStr::as_bytes` is `encode`, `OsStr::to_str` is `toStr?`, and the bytes the
operating system hands over become a value by `decode`.

An *OS string* is the `decode` of raw bytes. *Text* is what `toStr?` returns for it. The
port's arguments, configuration lines, environment variables that name a path (P11.15c) and
(from P11.15b on) paths are OS strings; a pattern, a
glob, a flag value is text, and the code turns the one into the other where Rust calls `to_str`
or `into_string`.

The escape: `decode` keeps every valid UTF-8 scalar value as itself, except U+10FF80 to
U+10FFFF, and writes every other byte `b` (each byte of an invalid sequence, and each of the
four bytes of a scalar in that range) as the character U+10FF00 + `b`. `encode` maps U+10FF80
to U+10FFFF back to the byte `b` and every other character to its UTF-8. So:

1. `encode (decode b) = b` for every byte string `b`;
2. `decode b = String.fromUTF8! b` when `b` is valid UTF-8 without U+10FF80 to U+10FFFF (those
   are noncharacters and private use, which no file name needs), so a valid name keeps working
   with `System.FilePath` and the standard library;
3. `encode (s ++ t) = encode s ++ encode t`, so `/` joins keep working.

Lean-specific reason against Rust's structure (CLAUDE.md rule 5): Lean's `System.FilePath` and
all its file functions take `String`, so valid paths keep the standard library and no `Api.lean` changes.
-/
namespace Leangrep.Os

/-- The escape of the byte `b` (at least 0x80) is the character U+10FF00 + `b`. -/
def escapeBase : Nat := 0x10FF00

/-- Is `c` one of the 128 escape characters, U+10FF80 to U+10FFFF? -/
@[inline] def isEscape (c : Char) : Bool := 0x10FF80 ≤ c.toNat

/-- The OS string of the bytes `bs`: every valid scalar value except U+10FF80 to U+10FFFF as
itself, and each other byte as its escape. One scalar at a time, with bstr's strict decoder
(`Bstr.Utf8.decode`); a failure, or a scalar in the escaped range, escapes one byte and goes on
at the next, so the continuation bytes behind it fail in turn and are escaped too. -/
def decode (bs : ByteArray) : String := Id.run do
  let mut out := ""
  let mut i := 0
  while i < bs.size do
    match Bstr.Utf8.decode bs i with
    | (some c, n) =>
      if isEscape c then
        out := out.push (Char.ofNat (escapeBase + bs[i]!.toNat))
        i := i + 1
      else
        out := out.push c
        i := i + n
    | (none, _) =>
      out := out.push (Char.ofNat (escapeBase + bs[i]!.toNat))
      i := i + 1
  return out

/-- The bytes of the OS string `s` (`OsStr::as_bytes`): the inverse of `decode`. -/
def encode (s : String) : ByteArray :=
  if !s.any isEscape then s.toUTF8
  else s.foldl (init := ByteArray.empty) fun out c =>
    if isEscape c then out.push (c.toNat - escapeBase).toUInt8
    else out ++ (String.singleton c).toUTF8

/-- The order of two OS strings is that of their bytes (`OsStr`'s `Ord`: the order of
`sort_by_file_name` and of `Path::cmp` on a normal component). It is `String`'s own order, by
code point, only while no escape is involved: an escape (U+10FF80 and up) is above every other
character, but the byte it stands for sorts among the others (the byte 0x80 is below `é`, whose
first byte is 0xC3). -/
def cmp (a b : String) : Ordering :=
  if !a.any isEscape && !b.any isEscape then compare a b
  else
    let x := encode a
    let y := encode b
    let n := min x.size y.size
    Id.run do
      for i in [0:n] do
        let o := compare x[i]! y[i]!
        if o != .eq then return o
      return compare x.size y.size

/-- `OsStr::to_str`: the text the OS string `s` holds, or `none` when its bytes are not UTF-8.
This is not `s` itself: a valid argument with U+10FFFF in it is four escape characters in `s`,
and one character in the result. -/
def toStr? (s : String) : Option String := String.fromUTF8? (encode s)

/-- Windows' `OsStr::to_string_lossy`, which rg prints paths with: each lone surrogate (its three
WTF-8 bytes `ED A0..BF xx`) becomes U+FFFD. Elsewhere `s` itself. -/
def lossyOnWindows (s : String) : String := Id.run do
  if !System.Platform.isWindows then return s
  let b := encode s
  let mut out := ByteArray.empty
  let mut i := 0
  while i < b.size do
    if b[i]! == 0xED && i + 2 < b.size && b[i+1]! ≥ 0xA0 && b[i+1]! ≤ 0xBF then
      out := out.push 0xEF |>.push 0xBF |>.push 0xBD
      i := i + 3
    else
      out := out.push b[i]!
      i := i + 1
  return decode out

/-- `std::env::var_os(name)`, over the bytes of a process's environment block (the contents of
`/proc/self/environ`: `NAME=value` entries, each ended by a NUL): the value of the first entry
named `name`, as an OS string. `getenv` returns the first of two entries with one name, and so
does this. An entry with no `=` is never a match. -/
def environLookup (environ : ByteArray) (name : String) : Option String := Id.run do
  let key := (encode name).push '='.toNat.toUInt8
  let mut i := 0
  while i < environ.size do
    let mut j := i
    while j < environ.size && environ[j]! != 0 do j := j + 1
    if key.size ≤ j - i && environ.extract i (i + key.size) == key then
      return some (decode (environ.extract (i + key.size) j))
    i := j + 1
  return none

end Leangrep.Os
