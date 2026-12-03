import CODE.Leangrep.Printer.Stats
import CODE.Leangrep.Os

/-!
Port of `ripgrep/crates/printer/src/jsont.rs`: the messages of the JSON printer and how each
is written, plus what Rust leaves to serde_json (DECISIONS.md D-025).

Deliberate differences from Rust:
- Rust derives the text with serde's `Serialize` impls; here each type has a `toBytes` that
  writes the JSON text of the same fields in the order of Rust's `serialize_field` calls, with
  no spaces (serde_json's compact form; rg never asks for the pretty one). The output is a
  `ByteArray`, since a `text` may hold any UTF-8.
- serde_json's string escapes, written by hand: `"` and `\` with a backslash, `\b`, `\t`, `\n`,
  `\f`, `\r` by name, every other byte below 0x20 as `\u00xx` in lower-case hex. DEL, `/` and
  non-ASCII text are written as they are. A byte below 0x80 is never part of a longer UTF-8
  sequence, so escaping byte by byte is exact.
- `Data.text` holds the bytes of a valid UTF-8 string (Rust's `Cow<str>`), not a `String`,
  so a line is not copied to be validated and then copied back. `Data.ofBytes` is `from_bytes`.
  A path (`Data.ofPath`) is text when its bytes (`Os.encode`: paths are OS strings, D-008, A-18)
  are valid UTF-8, and `bytes` when they are not, as Rust's `Data::from_path` does.
- `NiceDuration`'s and `Stats`'s `Serialize` impls (in `util.rs` and `stats.rs` in Rust) are
  here, since the writers are: `Stats` cannot import this module. `toJsonSorted` is the same
  value as `serde_json::json!` builds it for `print_stats`, a map with sorted keys at every level
  (seen on rg 15.2.0, D-025); the printer's messages keep the field order of `toBytes`.
- The messages' `Option<&Path>` is `Option String`, and `u64`/`usize` are `Nat` (D-021). `Match`
  and `Context` have the same fields in Rust and here; they share the writer of their fields.
-/
namespace Leangrep.Printer.Jsont

/-- Bytes of an ASCII literal. -/
private def lit (s : String) : ByteArray := s.toUTF8

/-- `"…"` with serde_json's escapes, for the bytes of a valid UTF-8 string. -/
def quoted (text : ByteArray) : ByteArray := Id.run do
  let hex (n : UInt8) : UInt8 := if n < 10 then 0x30 + n else 0x57 + n
  let mut out := ByteArray.empty.push 0x22
  for b in text do
    match b with
    | 0x22 => out := (out.push 0x5C).push 0x22
    | 0x5C => out := (out.push 0x5C).push 0x5C
    | 0x08 => out := (out.push 0x5C).push 'b'.toUInt8
    | 0x09 => out := (out.push 0x5C).push 't'.toUInt8
    | 0x0A => out := (out.push 0x5C).push 'n'.toUInt8
    | 0x0C => out := (out.push 0x5C).push 'f'.toUInt8
    | 0x0D => out := (out.push 0x5C).push 'r'.toUInt8
    | _ =>
      if b < 0x20 then
        out := (((((out.push 0x5C).push 'u'.toUInt8).push 0x30).push 0x30).push (hex (b / 16))).push
          (hex (b % 16))
      else out := out.push b
  return out.push 0x22

/-- `base64_standard`: RFC 3548 base64 with padding. -/
def base64Standard (bytes : ByteArray) : String := Id.run do
  let alphabet := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList.toArray
  let ch (n : Nat) : Char := alphabet[n % 64]! -- unreachable: `% 64` is below the alphabet's length
  let mut out := ""
  let mut i := 0
  while i + 3 ≤ bytes.size do
    let g := (bytes[i]!.toNat <<< 16) ||| (bytes[i + 1]!.toNat <<< 8) ||| bytes[i + 2]!.toNat
    out := out.push (ch (g >>> 18)) |>.push (ch (g >>> 12)) |>.push (ch (g >>> 6)) |>.push (ch g)
    i := i + 3
  if bytes.size - i == 1 then
    let g := bytes[i]!.toNat
    out := out.push (ch (g >>> 2)) |>.push (ch (g <<< 4)) |>.push '=' |>.push '='
  else if bytes.size - i == 2 then
    let g := (bytes[i]!.toNat <<< 8) ||| bytes[i + 1]!.toNat
    out := out.push (ch (g >>> 10)) |>.push (ch (g >>> 4)) |>.push (ch (g <<< 2)) |>.push '='
  return out

/-- `Data`: things that look like strings but may not be valid UTF-8. Written as an object
with one key: `text` for valid UTF-8, else `bytes` in base64. -/
inductive Data where
  /-- The bytes of a valid UTF-8 string. -/
  | text (text : ByteArray)
  | bytes (bytes : ByteArray)

namespace Data

/-- `Data::from_bytes`. -/
def ofBytes (bytes : ByteArray) : Data :=
  if bytes.validateUTF8 then .text bytes else .bytes bytes

/-- `Data::from_path`: `to_str` when it succeeds, else the bytes: the bytes of the OS string
`path`, as `ofBytes` takes them. -/
def ofPath (path : String) : Data := ofBytes (Os.encode path)

def toBytes : Data → ByteArray
  | .text t => lit "{\"text\":" ++ quoted t ++ lit "}"
  | .bytes b => lit "{\"bytes\":" ++ quoted (base64Standard b).toUTF8 ++ lit "}"

end Data

/-- `null`, or the value. -/
private def option (f : α → ByteArray) : Option α → ByteArray
  | some a => f a
  | none => lit "null"

private def nat (n : Nat) : ByteArray := lit (toString n)

/-- The duration as the printer writes it: `secs`, `nanos`, then `human`. -/
def _root_.Leangrep.Printer.NiceDuration.toBytes (d : NiceDuration) : ByteArray :=
  lit s!"\{\"secs\":{d.nanos / 1000000000},\"nanos\":{d.nanos % 1000000000},\"human\":\"{d}\"}"

/-- The same value as `serde_json::json!` builds it: keys sorted. -/
def _root_.Leangrep.Printer.NiceDuration.toJsonSorted (d : NiceDuration) : ByteArray :=
  lit s!"\{\"human\":\"{d}\",\"nanos\":{d.nanos % 1000000000},\"secs\":{d.nanos / 1000000000}}"

/-- `Serialize for Stats`. -/
def _root_.Leangrep.Printer.Stats.toBytes (s : Stats) : ByteArray :=
  lit "{\"elapsed\":" ++ s.elapsed.toBytes
    ++ lit s!",\"searches\":{s.searches},\"searches_with_match\":{s.searchesWithMatch},\
      \"bytes_searched\":{s.bytesSearched},\"bytes_printed\":{s.bytesPrinted},\
      \"matched_lines\":{s.matchedLines},\"matches\":{s.«matches»}}"

/-- The same value as `serde_json::json!` builds it: keys sorted. -/
def _root_.Leangrep.Printer.Stats.toJsonSorted (s : Stats) : ByteArray :=
  lit s!"\{\"bytes_printed\":{s.bytesPrinted},\"bytes_searched\":{s.bytesSearched},\"elapsed\":"
    ++ s.elapsed.toJsonSorted
    ++ lit s!",\"matched_lines\":{s.matchedLines},\"matches\":{s.«matches»},\
      \"searches\":{s.searches},\"searches_with_match\":{s.searchesWithMatch}}"

/-- A match within the lines of a `Match` or `Context`. -/
structure SubMatch where
  /-- `m`: the matched bytes. -/
  m : ByteArray
  replacement : Option ByteArray
  start : Nat
  «end» : Nat

def SubMatch.toBytes (self : SubMatch) : ByteArray :=
  lit "{\"match\":" ++ (Data.ofBytes self.m).toBytes
    ++ (match self.replacement with
      | some r => lit ",\"replacement\":" ++ (Data.ofBytes r).toBytes
      | none => .empty)
    ++ lit s!",\"start\":{self.start},\"end\":{self.end}}"

structure Begin where
  path : Option String

structure End where
  path : Option String
  binaryOffset : Option Nat
  stats : Stats

structure Match where
  path : Option String
  lines : ByteArray
  lineNumber : Option Nat
  absoluteOffset : Nat
  submatches : Array SubMatch

structure Context where
  path : Option String
  lines : ByteArray
  lineNumber : Option Nat
  absoluteOffset : Nat
  submatches : Array SubMatch

private def pathBytes (path : Option String) : ByteArray :=
  lit "\"path\":" ++ option (fun p => (Data.ofPath p).toBytes) path

/-- The five fields `Match` and `Context` both have. -/
private def linesBytes (path : Option String) (lines : ByteArray) (lineNumber : Option Nat)
    (absoluteOffset : Nat) (submatches : Array SubMatch) : ByteArray :=
  lit "{" ++ pathBytes path ++ lit ",\"lines\":" ++ (Data.ofBytes lines).toBytes
    ++ lit ",\"line_number\":" ++ option nat lineNumber
    ++ lit s!",\"absolute_offset\":{absoluteOffset},\"submatches\":["
    ++ (submatches.foldl (fun (acc : ByteArray × Bool) s =>
        ((if acc.2 then acc.1.push ','.toUInt8 else acc.1) ++ s.toBytes, true)) (.empty, false)).1
    ++ lit "]}"

/-- One line of the JSON printer's output, without the line break. -/
inductive Message where
  | begin (msg : Begin)
  | «end» (msg : End)
  | «match» (msg : Match)
  | context (msg : Context)

/-- `Serialize for Message`: the envelope `{"type":…,"data":…}`. -/
def Message.toBytes : Message → ByteArray
  | .begin m => lit "{\"type\":\"begin\",\"data\":{" ++ pathBytes m.path ++ lit "}}"
  | .end m =>
    lit "{\"type\":\"end\",\"data\":{" ++ pathBytes m.path
      ++ lit ",\"binary_offset\":" ++ option nat m.binaryOffset
      ++ lit ",\"stats\":" ++ m.stats.toBytes ++ lit "}}"
  | .match m =>
    lit "{\"type\":\"match\",\"data\":"
      ++ linesBytes m.path m.lines m.lineNumber m.absoluteOffset m.submatches ++ lit "}"
  | .context m =>
    lit "{\"type\":\"context\",\"data\":"
      ++ linesBytes m.path m.lines m.lineNumber m.absoluteOffset m.submatches ++ lit "}"

end Leangrep.Printer.Jsont
