/-!
Port of `ripgrep/crates/cli/src/lib.rs`: `is_readable_stdin`.

Deliberate differences from the Rust:

- `is_readable_stdin` cannot ask for stdin's file type (Lean's metadata has no FIFO or socket
  kind), so it uses the D-014 heuristic: readable if `/dev/stdin` is a `file`, or if it is
  `other` and `realPath` fails on it (a pipe or socket; `/dev/null` and other devices resolve).
  Linux only (D-014).
- The deprecated `is_tty_*` functions are not ported (rg calls `IsTerminal` directly; here
  `IO.FS.Stream.isTty`). The re-exports of the other modules (decompression, processes,
  hostname: out of scope; `escape`, `human`, `pattern`: Phase 11) are not here.
-/
namespace Leangrep.Cli

/-- `is_readable_stdin`: stdin is not a terminal and is a file, a FIFO or a socket, so rg
searches it instead of `./` when given no paths. -/
def isReadableStdin : IO Bool := do
  if ← (← IO.getStdin).isTty then return false
  let md ← (System.FilePath.metadata "/dev/stdin").toBaseIO
  let resolved ← (IO.FS.realPath "/dev/stdin").toBaseIO
  match md, resolved with
  | .ok { type := .file, .. }, _ => return true
  | .ok { type := .other, .. }, .error _ => return true
  | _, _ => return false

end Leangrep.Cli
