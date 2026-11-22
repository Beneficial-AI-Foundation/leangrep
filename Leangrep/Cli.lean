import Leangrep.Log.IO
import Leangrep.Os.IO

/-!
Port of `ripgrep/crates/cli/src/lib.rs`: `is_readable_stdin`. Also here, because
`is_readable_stdin` depends on it: `sanitize_standard_fds` of Rust's runtime
(`std/src/sys/pal/unix/mod.rs`), which runs before `main`.

Deliberate differences from the Rust:

- `is_readable_stdin` cannot ask for stdin's file type (Lean's metadata has no FIFO or socket
  kind), so it uses the D-014 heuristic: readable if `/dev/stdin` is a `file`, or if it is
  `other` and `realPath` fails on it (a pipe or socket; `/dev/null` and other devices resolve).
  Linux only (D-014).
- Its `log::debug!` (`lib.rs:209`) is logged through the facade (`Log/IO.lean`, P11.18) with
  what the heuristic found: `is_fifo` is true for a pipe or a socket, `is_socket` never.
  -- ponytail: a socket is logged as a FIFO; P12R.2b's real file type fixes it.
  Of Rust's two failure lines, `:184` (cloning the descriptor) has no counterpart, since the
  heuristic clones nothing; `:196` (its metadata) is logged when `metadata` of `/dev/stdin`
  fails. A terminal logs nothing, as in Rust (`imp` is not called).
- `sanitize_standard_fds` cannot poll the descriptors before the runtime starts: by the time
  `main` runs, Lean's runtime (libuv) has put its own handles on every standard descriptor
  that was closed. Those are close-on-exec, which an inherited descriptor never is, so
  `closedAtStart` reads that flag from `/proc/self/fdinfo`. Lean cannot reopen a descriptor
  either (no `dup2`), so the streams `IO.getStdin` and the others return are replaced; every
  write of the port goes through them. A search of stdin reads descriptor 0 itself
  (`Os.IO.readStdin`, P12R.2a), so it is switched on here only when descriptor 0 was
  inherited; otherwise it reads the replaced stream. Linux only (D-014).
- The deprecated `is_tty_*` functions are not ported (rg calls `IsTerminal` directly; here
  `IO.FS.Stream.isTty`). The re-exports of the other modules (decompression, processes,
  hostname: out of scope; `escape`, `human`, `pattern`: Phase 11) are not here.
-/
namespace Leangrep.Cli

/-- Whether the text of `/proc/self/fdinfo/<fd>` says the descriptor is close-on-exec: its
`flags:` line is octal and `O_CLOEXEC` is `0o2000000`. -/
def closeOnExec (fdinfo : String) : Bool :=
  (fdinfo.splitOn "\n").any fun line =>
    match line.splitOn "flags:" with
    | ["", v] =>
      let flags := v.foldl (fun n c => if '0' ≤ c ∧ c ≤ '7' then n * 8 + (c.toNat - 48) else n) 0
      flags / 0o2000000 % 2 == 1
    | _ => false

/-- Whether standard descriptor `fd` was closed when the program started: nothing is there
now, or what is there was opened by this process (see the header). -/
def closedAtStart (fd : Nat) : IO Bool := do
  match ← (IO.FS.readFile s!"/proc/self/fdinfo/{fd}").toBaseIO with
  | .ok fdinfo => return closeOnExec fdinfo
  | .error _ => return true

/-- `sanitize_standard_fds`: a standard stream that was closed at startup becomes
`/dev/null`. Call it first in `main`. -/
def sanitizeStandardFds : IO Unit := do
  let null (mode : IO.FS.Mode) := IO.FS.Stream.ofHandle <$> IO.FS.Handle.mk "/dev/null" mode
  if ← closedAtStart 0 then discard <| IO.setStdin (← null .read)
  else Os.IO.stdinRaw.set true
  if ← closedAtStart 1 then discard <| IO.setStdout (← null .write)
  if ← closedAtStart 2 then discard <| IO.setStderr (← null .write)

/-- `is_readable_stdin`: stdin is not a terminal and is a file, a FIFO or a socket, so rg
searches it instead of `./` when given no paths. -/
def isReadableStdin : IO Bool := do
  let found (isFile isFifo : Bool) : IO Bool := do
    let isReadable := isFile || isFifo
    Log.debug "grep_cli" "crates/cli/src/lib.rs" 209
      s!"for heuristic stdin detection on Unix, found that is_file={isFile}, \
         is_fifo={isFifo} and is_socket=false, and thus concluded that \
         is_stdin_readable={isReadable}"
    return isReadable
  -- Rust sees the `/dev/null` of `sanitize_standard_fds`, a character device.
  if ← closedAtStart 0 then return ← found false false
  if ← (← IO.getStdin).isTty then return false
  match ← (System.FilePath.metadata "/dev/stdin").toBaseIO with
  | .error err =>
    Log.debug "grep_cli" "crates/cli/src/lib.rs" 196
      s!"for heuristic stdin detection on Unix, could not get file metadata for stdin \
         (thus assuming stdin is not readable): {err}"
    return false
  | .ok { type := .file, .. } => found true false
  | .ok { type := .other, .. } =>
    let resolved ← (IO.FS.realPath "/dev/stdin").toBaseIO
    found false (resolved matches .error _)
  | .ok _ => found false false

end Leangrep.Cli
