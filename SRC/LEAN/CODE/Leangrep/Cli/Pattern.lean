import CODE.Leangrep.Bstr.Utf8
import CODE.Leangrep.Bstr.ByteSlice
import CODE.Leangrep.Cli.Escape
import CODE.Leangrep.Os.IO

/-!
Port of `ripgrep/crates/cli/src/pattern.rs`: patterns from bytes, files and stdin, as `-f` (`--file`)
reads them.

Deliberate differences from the Rust:

- `pattern_from_os` and its test `os` are not ported: arguments and paths are `String` (D-008),
  and a pattern that is not UTF-8 is refused where `HiArgs` reads it (P11.15a).
- `patterns_from_reader` takes the bytes already read (it is pure, like the rest of the core)
  and splits them with `Bstr.ByteSlice.lines`, which gives the lines of bstr's `for_byte_line`
  (`\n` ends a line, a `\r` before it goes too, a last line without `\n` counts, an empty
  input has no line; the cases of its test `lines_without_terminator` are in suite
  `cli-pattern`).
- Rust validates each line as `for_byte_line` produces it and stops at the first one that is not
  UTF-8. `PatternReader` does the same over short reads (P12R.2d): each read's complete lines are
  validated at once, the bytes after its last `\n` wait for the next read, and the end of the
  input finishes a last line without `\n`. The reads are `read(2)` (`Os.IO.readStdin`,
  `Os.IO.withReadFd`), so a producer that stays open after a bad line still gets the error.
  `patternsFromReader` (the tests' entry) is the same code over one chunk.
- `patterns_from_path` opens its file with `Os.IO.withReadFd`, which goes through the shim, so a
  path that is not UTF-8 (an OS string, A-18) works (P11.15c).
- `patterns_from_path` and `patterns_from_stdin` return `Except String` in `IO`, the error
  being the `io::Error`'s message. Lean's I/O error texts differ from Rust's (D-015: error text
  is not compared); the prefixes and the order (`"{path}: {err}"` when the file cannot be
  opened, `"{path}:{err}"` when reading or decoding fails, `"<stdin>:{err}"`) are Rust's.
- `InvalidPatternError.valid_up_to` is a field, `validUpTo`; `Display` is `ToString`.
-/
namespace Leangrep.Cli

/-- An error that occurs when a pattern could not be converted to valid UTF-8. -/
structure InvalidPatternError where
  /-- The pattern, escaped with `escape`. -/
  original : String
  /-- The index in the pattern up to which valid UTF-8 was verified. -/
  validUpTo : Nat
  deriving BEq, Repr, Inhabited

/-- `Display` for `InvalidPatternError`. -/
instance : ToString InvalidPatternError where
  toString e :=
    s!"found invalid UTF-8 in pattern at byte offset {e.validUpTo}: {e.original} " ++
    "(disable Unicode mode and use hex escape sequences to match arbitrary bytes in a " ++
    "pattern, e.g., '(?-u)\\xFF')"

/-- `pattern_from_bytes`: arbitrary bytes into a pattern, or a targeted error saying where the
invalid UTF-8 starts. -/
def patternFromBytes (pattern : ByteArray) : Except InvalidPatternError String :=
  match String.fromUTF8? pattern with
  | some s => .ok s
  | none =>
    -- `Utf8.validate` and `String.fromUTF8?` agree on what is valid (RFC 3629), so the error
    -- case always has an offset; `pattern.size` is only the total fallback.
    let validUpTo := match Bstr.Utf8.validate pattern with
      | .error e => e.validUpTo
      | .ok () => pattern.size
    .error { original := escape pattern, validUpTo }

/-- The state of `patterns_from_reader` between reads: the patterns so far, the number of lines
done, and the bytes of the line that has not ended yet. -/
structure PatternReader where
  patterns : Array String := #[]
  lineNumber : Nat := 0
  pending : ByteArray := .empty

namespace PatternReader

/-- One line, as `patterns_from_reader`'s closure takes it. An error is `"{line_number}: {err}"`. -/
private def line (st : PatternReader) (line : ByteArray) : Except String PatternReader :=
  let lineNumber := st.lineNumber + 1
  match patternFromBytes line with
  | .ok pattern => .ok { st with patterns := st.patterns.push pattern, lineNumber }
  | .error err => .error s!"{lineNumber}: {err}"

private def lines (st : PatternReader) (bytes : ByteArray) : Except String PatternReader :=
  (Bstr.ByteSlice.lines bytes).foldlM line st

/-- What one read gave: every line it completes is validated now, and the bytes after the last
`\n` wait for the next read (P12R.2d), so the first bad line is reported as soon as its `\n`
arrives and not at the end of the input. -/
def feed (st : PatternReader) (chunk : ByteArray) : Except String PatternReader :=
  let buf := st.pending ++ chunk
  match Memchr.memrchr 0x0A buf with
  | none => .ok { st with pending := buf }
  | some i => lines { st with pending := buf.extract (i + 1) buf.size } (buf.extract 0 (i + 1))

/-- The end of the input: a last line with no `\n` still counts. -/
def finish (st : PatternReader) : Except String (Array String) := do
  let st ← lines { st with pending := .empty } st.pending
  return st.patterns

end PatternReader

/-- `patterns_from_reader`, over the bytes read: one pattern per line. An error is
`"{line_number}: {err}"`, for the first line that is not UTF-8. -/
def patternsFromReader (bytes : ByteArray) : Except String (Array String) := do
  (← ({} : PatternReader).feed bytes).finish

/-- `patterns_from_reader` over `read`, `feed`ing each chunk as it arrives. The outer `Except` is
the error of a line, the inner one a read failure (`io::Error`). -/
private partial def patternsFromRead (read : USize → IO ByteArray) :
    IO (Except String (Except IO.Error (Array String))) := do
  let rec go (st : PatternReader) := do
    match ← (read 65536).toBaseIO with
    | .error err => return .ok (.error err)
    | .ok chunk =>
      if chunk.isEmpty then return (st.finish.map .ok)
      match st.feed chunk with
      | .error e => return .error e
      | .ok st => go st
  go {}

/-- `patterns_from_path`: the patterns of a file, one per line. -/
def patternsFromPath (path : String) : IO (Except String (Array String)) := do
  let r ← (Os.IO.withReadFd path patternsFromRead).toBaseIO
  match r with
  | .error err => return .error s!"{path}: {err}"
  | .ok (.error e) => return .error s!"{path}:{e}"
  | .ok (.ok (.error err)) => return .error s!"{path}:{err}"
  | .ok (.ok (.ok pats)) => return .ok pats

/-- `patterns_from_stdin`: the patterns on stdin, one per line. -/
def patternsFromStdin : IO (Except String (Array String)) := do
  match ← patternsFromRead (fun n => Os.IO.readStdin n.toNat) with
  | .error e => return .error s!"<stdin>:{e}"
  | .ok (.error err) => return .error s!"<stdin>:{err}"
  | .ok (.ok pats) => return .ok pats

end Leangrep.Cli
