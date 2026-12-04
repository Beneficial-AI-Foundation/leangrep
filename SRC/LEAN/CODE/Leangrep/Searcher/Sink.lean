import CODE.Leangrep.Searcher.Searcher
import CODE.Leangrep.Searcher.Lines
import CODE.Leangrep.Memchr

/-!
Port of `ripgrep/crates/searcher/src/sink.rs`: the events a searcher reports and the `Sink`
class that receives them.

How a sink works here (DECISIONS.md D-005):
- `Sink S m` is Rust's `Sink` trait for a sink value of type `S`, run in the searcher's monad
  `m`. Each method takes the sink value and returns its new value (Rust's `&mut self`). Pure
  sinks, such as the printers, are instances for every monad; a test sink may keep its state
  in the monad instead.
- Rust's `Result<bool, Self::Error>` is `m (Except SinkError (Bool × S))`. `true` continues.
  `false` stops the search, and `finish` is still called. An error stops the search at once,
  `finish` is not called, and the search returns the error.
- `SinkError` is `String`, the error's message. Rust's associated `Error` type and its
  `SinkError` trait are gone: the impls ripgrep uses (`io::Error`, `Box<dyn Error>`) carry
  only a message there, and D-015 compares no message text. The searcher turns its own errors
  (configuration, reading, matcher) into messages, as the trait's `error_message` does.

Deliberate differences from Rust:
- `SinkMatch` holds `buffer` and `bytesRangeInBuffer`, and `bytes` is computed from them (a
  copy); Rust slices `bytes` from the same buffer.
- `SinkContext` has no `line_term` and no `lines` (Rust keeps them only under `cfg(test)`).
- `u64` offsets and line numbers are `Nat` (D-021).
- Not ported: the forwarding impls for `&mut S` and `Box<S>`, and the `sinks` module (`UTF8`,
  `Lossy`, `Bytes`), which rg does not use; searcher tests that use them get a test sink.
- Two methods Rust's trait has not (PLAN.md Phase 21, step 2, P21.6; A-65, A-67): `matchedRun`,
  matching lines that follow one another in one call, by default the `matched` calls, one a line
  (`Sink.matchedRunLines`); and `mayQuit`, whether `matched` may answer `false`, by default `true`.
  The searcher hands runs only to a sink that answers `false` there, so a sink that keeps both
  defaults is called as before. A sink that overrides either keeps the laws of
  `LeangrepProofs/Searcher/Sink.lean` (`Sink.TakesRuns`).
-/
namespace Leangrep.Searcher

/-- The error a sink or a search reports: its message. -/
abbrev SinkError := String

/-- What a search reports when it ends without error. -/
structure SinkFinish where
  /-- The number of bytes searched. -/
  byteCount : Nat
  /-- The absolute offset of the first binary byte, if binary detection found one. -/
  binaryByteOffset : Option Nat
  deriving BEq, Repr

/-- A match reported by a searcher: one line, or several in multi-line mode, with their line
terminators. -/
structure SinkMatch where
  lineTerm : Matcher.LineTerminator
  /-- The offset of the match's first byte from the start of the input. -/
  absoluteByteOffset : Nat
  /-- The number of the first line, if the searcher counts lines. -/
  lineNumber : Option Nat
  /-- As much of the searched buffer as is available. -/
  buffer : ByteArray
  /-- Where the matched lines are in `buffer`. -/
  bytesRangeInBuffer : Matcher.Match

-- ponytail: a copy of the lines for every match, as every `SinkContext.bytes` is one of its
-- line; Rust lends slices of the buffer. The slice view of `Core.lean`'s marker (Phase 12).

/-- The matched lines, with their terminators. -/
@[inline]
def SinkMatch.bytes (self : SinkMatch) : ByteArray :=
  self.buffer.extract self.bytesRangeInBuffer.start self.bytesRangeInBuffer.end

/-- An iterator over the matched lines, with their terminators. -/
def SinkMatch.lines (self : SinkMatch) : LineIter :=
  LineIter.new self.lineTerm.asByte self.bytes

/-- Why a context line is reported. -/
inductive SinkContextKind where
  | before
  | after
  /-- Any other context, such as every non-matching line in passthru mode. -/
  | other
  deriving BEq, Repr, Inhabited

/-- A context line reported by a searcher, with its terminator. -/
structure SinkContext where
  bytes : ByteArray
  kind : SinkContextKind
  absoluteByteOffset : Nat
  lineNumber : Option Nat

/-- The default of `Sink.matchedRun` (PLAN.md Phase 21, step 2): `matched` once for each line of
`mat`'s range, in order, each line's offset and number its own, until one answers `false`. The
result is that answer and the end of the last line handed over. -/
def Sink.matchedRunLines {S : Type} {m : Type → Type} [Monad m]
    (matched : S → Searcher → SinkMatch → m (Except SinkError (Bool × S))) (searcher : Searcher)
    (mat : SinkMatch) : Nat → Nat → Option Nat → S → m (Except SinkError (Bool × Nat × S))
  | 0, pos, _, s => pure (.ok (true, pos, s))
  | fuel + 1, pos, lineNumber, s => do
    let range := mat.bytesRangeInBuffer
    if pos ≥ range.end then return .ok (true, pos, s)
    let lineEnd := match Memchr.memchr mat.lineTerm.asByte mat.buffer pos range.end with
      | some i => i + 1
      | none => range.end
    let line : SinkMatch := { mat with
      absoluteByteOffset := mat.absoluteByteOffset + (pos - range.start), lineNumber,
      bytesRangeInBuffer := ⟨pos, lineEnd⟩ }
    match ← matched s searcher line with
    | .error e => return .error e
    | .ok (false, s) => return .ok (false, lineEnd, s)
    | .ok (true, s) => Sink.matchedRunLines matched searcher mat fuel lineEnd (lineNumber.map (· + 1)) s

/-- Receives the events of a search (Rust's `Sink` trait). `matched` is required; the other
methods default to Rust's: continue, do nothing. -/
class Sink (S : Type) (m : Type → Type) [Monad m] where
  /-- A matching line (several in multi-line mode, possibly holding several matches). -/
  matched : S → Searcher → SinkMatch → m (Except SinkError (Bool × S))
  /-- A context line. -/
  context : S → Searcher → SinkContext → m (Except SinkError (Bool × S)) :=
    fun s _ _ => pure (.ok (true, s))
  /-- A break between groups of context lines that are not contiguous. -/
  contextBreak : S → Searcher → m (Except SinkError (Bool × S)) :=
    fun s _ => pure (.ok (true, s))
  /-- Binary data was found at this absolute offset (at least once, for the first one). -/
  binaryData : S → Searcher → Nat → m (Except SinkError (Bool × S)) :=
    fun s _ _ => pure (.ok (true, s))
  /-- Called before anything is searched. -/
  begin : S → Searcher → m (Except SinkError (Bool × S)) :=
    fun s _ => pure (.ok (true, s))
  /-- Called when the search ends without error, including after a sink returned `false`. -/
  finish : S → Searcher → SinkFinish → m (Except SinkError S) :=
    fun s _ _ => pure (.ok s)
  /-- Matching lines that follow one another (PLAN.md Phase 21, step 2; not Rust's): `mat`'s range
  holds whole lines, terminators included, and `mat.lineNumber` is the first one's number. By
  default `matched` once a line, in order, until one answers `false` (`Sink.matchedRunLines`); the
  result is that answer and the end of the last line handed over. -/
  matchedRun : S → Searcher → SinkMatch → m (Except SinkError (Bool × Nat × S)) :=
    fun s searcher mat =>
      Sink.matchedRunLines matched searcher mat (mat.bytesRangeInBuffer.len + 1)
        mat.bytesRangeInBuffer.start mat.lineNumber s
  /-- Whether `matched` may answer `false` (PLAN.md Phase 21, step 2; not Rust's). The searcher hands
  a sink that answers `false` here runs of more than one line, found before any is handed over; by
  default `true`, and the searcher hands over each line before it searches for the next. -/
  mayQuit : S → Searcher → Bool := fun _ _ => true

end Leangrep.Searcher
