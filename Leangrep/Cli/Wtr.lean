/-!
Port of `ripgrep/crates/cli/src/wtr.rs`: `StandardStream`, stdout with line or block
buffering.

Deliberate differences from the Rust:

- No colour: termcolor is P11.1, so the constructors take no `ColorChoice` and the
  `WriteColor` methods are not here.
- The stream is a value naming its buffering; `write` writes to Lean's stdout and, when line
  buffered, flushes. Rust's line buffering flushes up to the last newline of each write; the
  printers hand over whole lines (one file's output at a time, D-005), so flushing the whole
  write is the same.
-/
namespace Leangrep.Cli

/-- `StandardStream`: stdout, line buffered or block buffered. -/
structure StandardStream where
  lineBuffered : Bool
  deriving BEq, Repr, Inhabited

/-- `stdout_buffered_line`. -/
def stdoutBufferedLine : StandardStream := ⟨true⟩

/-- `stdout_buffered_block`. -/
def stdoutBufferedBlock : StandardStream := ⟨false⟩

/-- `stdout`: line buffered when stdout is a terminal, block buffered otherwise. -/
def stdout : IO StandardStream := do
  return if ← (← IO.getStdout).isTty then stdoutBufferedLine else stdoutBufferedBlock

namespace StandardStream

/-- `write` (all of it, as `write_all`). -/
def write (self : StandardStream) (buf : ByteArray) : IO Unit := do
  let out ← IO.getStdout
  out.write buf
  if self.lineBuffered then out.flush

/-- `flush`. -/
def flush (_self : StandardStream) : IO Unit := do (← IO.getStdout).flush

end StandardStream

end Leangrep.Cli
