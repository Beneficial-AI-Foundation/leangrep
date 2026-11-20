import Leangrep.Bstr.Utf8
import Leangrep.Bstr.ByteSlice
import Leangrep.Cli.Escape
import Leangrep.Os.IO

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
  `cli-pattern`). Rust stops reading at the first line that is not UTF-8; reading all of the
  input first changes nothing but how much is read before the error.
- `patterns_from_path` opens its file with `Os.IO.openRead`, so a path that is not UTF-8 (an
  OS string, A-18) works (P11.15c).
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

/-- `patterns_from_reader`, over the bytes read: one pattern per line. An error is
`"{line_number}: {err}"`, for the first line that is not UTF-8. -/
def patternsFromReader (bytes : ByteArray) : Except String (Array String) := do
  let mut patterns := #[]
  let mut lineNumber := 0
  for line in Bstr.ByteSlice.lines bytes do
    lineNumber := lineNumber + 1
    match patternFromBytes line with
    | .ok pattern => patterns := patterns.push pattern
    | .error err => throw s!"{lineNumber}: {err}"
  return patterns

/-- Everything `read` still has to give, up to the end of the input. -/
private partial def readToEnd (read : USize → IO ByteArray) (acc : ByteArray := .empty) :
    IO ByteArray := do
  let chunk ← read 65536
  if chunk.isEmpty then return acc else readToEnd read (acc ++ chunk)

/-- `patterns_from_path`: the patterns of a file, one per line. -/
def patternsFromPath (path : String) : IO (Except String (Array String)) := do
  match ← (Os.IO.openRead path).toBaseIO with
  | .error err => return .error s!"{path}: {err}"
  | .ok file =>
    match ← (readToEnd file.read).toBaseIO with
    | .error err => return .error s!"{path}:{err}"
    | .ok bytes => return (patternsFromReader bytes).mapError (s!"{path}:{·}")

/-- `patterns_from_stdin`: the patterns on stdin, one per line. -/
def patternsFromStdin : IO (Except String (Array String)) := do
  let stdin ← IO.getStdin
  match ← (readToEnd stdin.read).toBaseIO with
  | .error err => return .error s!"<stdin>:{err}"
  | .ok bytes => return (patternsFromReader bytes).mapError (s!"<stdin>:{·}")

end Leangrep.Cli
