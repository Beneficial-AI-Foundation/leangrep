import CODE.Leangrep.Termcolor

/-!
Port of `ripgrep/crates/cli/src/wtr.rs`: `StandardStream`, stdout with line or block
buffering.

Deliberate differences from the Rust:

- Colour: a constructor decides as termcolor's streams do (`WriterInner::create`, not
  Windows) whether the stream takes colour, reading `TERM` and `NO_COLOR` for
  `ColorChoice::should_attempt_color`, and keeps the answer in `ansi`. That is
  `supports_color`. The other `WriteColor` methods are not here: a printer writes its escape
  sequences into its own output (D-005), built with the same `ansi`, and the stream only
  writes those bytes.
- The stream is a value naming its buffering; `write` writes to Lean's stdout and, when line
  buffered, flushes. Rust's line buffering flushes up to the last newline of each write; the
  printers' events (`Core.DrainSink`, D-005) each end at a line end, so flushing the whole
  write is the same.
- Block buffering is Rust's `BufWriter` (8 KiB) ported, in `blockBuf`, so a write error on
  stdout (a broken pipe, a full disk) surfaces at the write where rg sees it: the first one
  that does not fit the buffer. Each spill is flushed through Lean's stdout at once, so its
  error is not hidden in libc's buffer. The buffer belongs to the process (one stdout), and
  what is left in it at exit is written by `finish`, which ignores errors as Rust's drop does.
  Rust's `Stdout` adds a line buffer under the `BufWriter`; it holds back at most the part of
  a spill after its last newline, so it does not move which write fails.
-/
namespace Leangrep.Cli

/-- `StandardStream`: stdout, line buffered or block buffered, taking colour or not. -/
structure StandardStream where
  lineBuffered : Bool
  /-- `supports_color`: termcolor's stream is its `Ansi` writer, not its `NoColor`. -/
  ansi : Bool
  deriving BEq, Repr, Inhabited

/-- `ColorChoice::should_attempt_color`, with the environment it reads. -/
private def shouldAttemptColor (colorChoice : Termcolor.ColorChoice) : IO Bool :=
  return colorChoice.shouldAttemptColor (← IO.getEnv "TERM") (← IO.getEnv "NO_COLOR")

/-- `stdout_buffered_line`. -/
def stdoutBufferedLine (colorChoice : Termcolor.ColorChoice) : IO StandardStream :=
  return { lineBuffered := true, ansi := ← shouldAttemptColor colorChoice }

/-- `stdout_buffered_block`. -/
def stdoutBufferedBlock (colorChoice : Termcolor.ColorChoice) : IO StandardStream :=
  return { lineBuffered := false, ansi := ← shouldAttemptColor colorChoice }

/-- `stdout`: line buffered when stdout is a terminal, block buffered otherwise. -/
def stdout (colorChoice : Termcolor.ColorChoice) : IO StandardStream := do
  if ← (← IO.getStdout).isTty then stdoutBufferedLine colorChoice
  else stdoutBufferedBlock colorChoice

/-- The capacity of Rust's `BufWriter::new`. -/
def blockCapacity : Nat := 8 * 1024

/- What `initialize` declares, written out (an `@[init]` opaque and its init action): the Lean
Comparator of the VeriApps certificate parses every command and does not classify `initialize`
(Core/Messages.lean). -/
private def mkBlockBuf : IO (IO.Ref ByteArray) := IO.mkRef .empty

/-- The bytes of a block buffered stdout not yet written. As in `BufWriter`, a failed flush
keeps them, so every later write fails too. -/
@[init mkBlockBuf] opaque blockBuf : IO.Ref ByteArray

/-- Write `buf` to Lean's stdout and flush, so a write error is raised here. -/
private def writeOut (buf : ByteArray) : IO Unit := do
  let out ← IO.getStdout
  out.write buf
  out.flush

/-- `BufWriter::flush_buf`. Lean's write is all or nothing, so on an error nothing is
removed from the buffer. -/
private def flushBuf : IO Unit := do
  let buf ← blockBuf.get
  unless buf.isEmpty do
    writeOut buf
    blockBuf.set .empty

namespace StandardStream

/-- `write` (all of it, as `write_all`). Block buffered, it is `BufWriter::write_all`. -/
def write (self : StandardStream) (buf : ByteArray) : IO Unit := do
  if self.lineBuffered then
    writeOut buf
    return
  if (← blockBuf.get).size + buf.size > blockCapacity then flushBuf
  if buf.size >= blockCapacity then writeOut buf
  else blockBuf.modify (· ++ buf)

/-- `flush`. -/
def flush (_self : StandardStream) : IO Unit := do
  flushBuf
  (← IO.getStdout).flush

end StandardStream

/-- What Rust does when the program ends: drop the `BufWriter` (flush it, ignoring errors),
then flush `Stdout`, ignoring errors. -/
def finish : IO Unit := do
  try flushBuf catch _ => pure ()
  try (← IO.getStdout).flush catch _ => pure ()

/-- `err.kind() == io::ErrorKind::BrokenPipe`: `EPIPE`, which Lean reports as
`resourceVanished` with that code (Linux, D-014). -/
def isBrokenPipe : IO.Error → Bool
  | .resourceVanished 32 _ => true
  | _ => false

end Leangrep.Cli
