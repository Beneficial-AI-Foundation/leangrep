import Leangrep.Searcher

/-!
Port of `ripgrep/crates/printer/src/util.rs`: `Sunk`, `PrinterPath`, `DecimalFormatter`,
`trim_ascii_prefix`, `find_iter_at_in_context`, `trim_line_terminator`.

Deliberate differences from Rust:
- `Replacer` and `replace_with_captures_in_context` come with replacements (P11.3);
  `NiceDuration` with stats (P11.8); `PrinterPath`'s hyperlink is skipped (SCOPE.md).
- `MAX_LOOK_AHEAD` is from `lib.rs`; it lives here, its only user, until `Printer.lean` (P6.4).
- `Sunk` holds copies of its bytes and matches (Lean has no borrowed slices).
- `PrinterPath` holds the path's UTF-8 bytes (paths are `String`, D-008).
- `DecimalFormatter` is `toString`: Rust hand-rolls it only to skip its formatting machinery.
- `findIterAtInContext` runs its callback in any monad, and returns the matcher's error as its
  message (Rust's `io::Error::error_message`). `trimLineTerminator` returns the trimmed range
  with the removed terminator (Rust's `&mut Match`).
-/
namespace Leangrep.Printer

open Leangrep.Matcher (Match LineTerminator)
open Leangrep.Searcher (SinkMatch SinkContext SinkContextKind LineIter)

/-- How far past a match a multi-line search may look to find the match again. -/
def MAX_LOOK_AHEAD : Nat := 128

/-- A match or a context line, with the individual matches on it, possibly after a
replacement (`bytes` and `matches` are then the replacement's, `originalMatches` the
searcher's). -/
structure Sunk where
  bytes : ByteArray
  absoluteByteOffset : Nat
  lineNumber : Option Nat
  contextKind : Option SinkContextKind
  «matches» : Array Match
  originalMatches : Array Match
  deriving Inhabited

namespace Sunk

def empty : Sunk :=
  { bytes := .empty, absoluteByteOffset := 0, lineNumber := none, contextKind := none,
    «matches» := #[], originalMatches := #[] }

def fromSinkMatch (sunk : SinkMatch) (originalMatches : Array Match)
    (replacement : Option (ByteArray × Array Match)) : Sunk :=
  let (bytes, «matches») := replacement.getD (sunk.bytes, originalMatches)
  { bytes, absoluteByteOffset := sunk.absoluteByteOffset, lineNumber := sunk.lineNumber,
    contextKind := none, «matches», originalMatches }

def fromSinkContext (sunk : SinkContext) (originalMatches : Array Match)
    (replacement : Option (ByteArray × Array Match)) : Sunk :=
  let (bytes, «matches») := replacement.getD (sunk.bytes, originalMatches)
  { bytes, absoluteByteOffset := sunk.absoluteByteOffset, lineNumber := sunk.lineNumber,
    contextKind := some sunk.kind, «matches», originalMatches }

def lines (self : Sunk) (lineTerm : UInt8) : LineIter := LineIter.new lineTerm self.bytes

end Sunk

/-- A path ready for printing: its bytes, with the separator replaced if asked. -/
structure PrinterPath where
  bytes : ByteArray
  deriving BEq, Inhabited

namespace PrinterPath

def new (path : String) : PrinterPath := { bytes := path.toUTF8 }

/-- Replace every `/` with `sep`, if given (Linux only, D-014: `\` is not a separator). -/
def withSeparator (self : PrinterPath) (sep : Option UInt8) : PrinterPath :=
  match sep with
  | none => self
  | some sep => { bytes := ⟨self.bytes.data.map fun b => if b == '/'.toUInt8 then sep else b⟩ }

def asBytes (self : PrinterPath) : ByteArray := self.bytes

end PrinterPath

/-- `DecimalFormatter::new(n).as_bytes()`: `n` in decimal ASCII. -/
def DecimalFormatter.new (n : Nat) : ByteArray := (toString n).toUTF8

/-- Move `range`'s start past its leading ASCII whitespace, stopping at a line terminator
byte. -/
def trimAsciiPrefix (lineTerm : LineTerminator) (slice : ByteArray) (range : Match) : Match :=
  let isSpace (b : UInt8) : Bool :=
    b == 9 || b == 10 || b == 11 || b == 12 || b == 13 || b == 32
  let term := lineTerm.asBytes
  let rec count (i : Nat) : Nat :=
    if h : i < range.end ∧ i < slice.size then
      let b := slice[i]
      if isSpace b && !term.data.contains b then count (i + 1) else i
    else i
  termination_by range.end - i
  range.withStart (count range.start)

/-- If `buf[line]` ends with the searcher's line terminator, the range without it (and without
a `\r` before it for CRLF), and the removed bytes; otherwise `line` and no bytes. -/
def trimLineTerminator (searcher : Searcher) (buf : ByteArray) (line : Match) :
    ByteArray × Match :=
  let lineterm := searcher.lineTerminator
  if lineterm.isSuffix (buf.extract line.start line.end) then
    let e := line.end - 1
    let e := if lineterm.isCrlf && e > 0 && buf[e - 1]? == some '\r'.toUInt8 then e - 1 else e
    (buf.extract e line.end, line.withEnd e)
  else (.empty, line)

/-- Call `matched` on each match in `bytes` that starts in `range`, as the searcher found
them: a single-line search sees the line without its terminator, so look-around cannot see
it; a multi-line search sees at most `MAX_LOOK_AHEAD` bytes past the range. -/
def findIterAtInContext {M Caps Err : Type} [Matcher M Caps Err] [ToString Err]
    {m : Type → Type} [Monad m] (searcher : Searcher) (matcher : M) (bytes : ByteArray)
    (range : Match) (matched : Match → m Bool) : m (Except String Unit) := do
  let bytes :=
    if searcher.multiLineWithMatcher matcher then
      if bytes.size - range.end >= MAX_LOOK_AHEAD then bytes.extract 0 (range.end + MAX_LOOK_AHEAD)
      else bytes
    else
      let (_, m) := trimLineTerminator searcher bytes (Match.new 0 range.end)
      bytes.extract 0 m.end
  let r ← Matcher.findIterAt matcher bytes range.start fun m =>
    if m.start >= range.end then pure false else matched m
  return r.mapError toString

end Leangrep.Printer
