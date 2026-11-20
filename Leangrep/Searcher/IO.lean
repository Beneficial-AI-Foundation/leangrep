import Leangrep.Searcher
import Leangrep.Os.IO

/-!
The I/O layer of the grep-searcher port: `search_path` and `search_file` of
`ripgrep/crates/searcher/src/searcher/mod.rs` (`search_file_maybe_path`), and the `Reader`
instances for a file handle and for stdin (D-005).

Deliberate differences from Rust:
- No memory maps (out of scope), so a file is always searched through `searchReaderWith`.
  Rust's multi-line fast path (`fill_multi_line_buffer_from_file`: read the whole file into a
  buffer allocated at its size) goes there too: it reads the same bytes, by the same loop when
  there is a heap limit, and it only differs in not pre-allocating. It also skips
  `check_config`, which `searchReaderWith` runs: a multi-line search of a file whose matcher and
  searcher disagree on the line terminator, or with a heap limit of 0, fails there with another
  error message. The command line cannot make either (`HiArgs` sets both from one flag).
- An I/O error is returned as its message (`SinkError`, D-005), not thrown.
- `search_path` opens its file with `Os.IO.openRead`: the path is an OS string (D-008, A-18),
  and one with an escape character (a name that is not UTF-8) cannot be opened by Lean's
  `IO.FS.Handle.mk` (P11.15c).
- `search_path` and `search_file` take the line buffer kept between searches and return it
  (see `searchReaderWith`).
- `Stdin` ports the part of Rust's standard library that decides how much of stdin one read
  returns: `std::io::Stdin` is a process-wide `BufReader` of 8 KiB over the descriptor. The
  searcher first reads 3 bytes to look for a BOM, which fills that buffer, so its next read
  gets only the 8189 bytes left there, however big the line buffer is, and binary detection
  sees no further (P10R.3). `h.read n` waits for `n` bytes or the end of the input where
  Rust's `read` returns what a pipe holds, so on a pipe the pieces can still differ, as they
  do between two runs of rg.
-/
namespace Leangrep.Searcher

instance : Reader IO.FS.Handle IO where
  read h n := do
    try return .ok (← h.read n.toUSize, h)
    catch e => return .error (toString e)

/-- The capacity of the `BufReader` in Rust's `Stdin` (the standard library's
`DEFAULT_BUF_SIZE`). -/
def STDIN_BUF_SIZE : Nat := 8 * 1024

/-- What Rust's `Stdin` has read ahead and not yet handed out. It belongs to the process, as
in Rust: what one search of stdin leaves here, the next one reads first (`rg -m1 a - -`). -/
initialize stdinBuf : IO.Ref ByteArray ← IO.mkRef .empty

/-- Rust's `io::stdin()`: the process's standard input behind `stdinBuf`. -/
structure Stdin

/-- `BufReader::read`. -/
instance : Reader Stdin IO where
  read r n := do
    try
      let stdin ← IO.getStdin
      let mut buf ← stdinBuf.get
      if buf.isEmpty then
        -- Nothing read ahead: a read of at least the capacity goes past the buffer.
        if n ≥ STDIN_BUF_SIZE then return .ok (← stdin.read n.toUSize, r)
        buf ← stdin.read STDIN_BUF_SIZE.toUSize
      stdinBuf.set (buf.extract n buf.size)
      return .ok (buf.extract 0 n, r)
    catch e => return .error (toString e)

variable {M Caps MErr S : Type} [Matcher M Caps MErr] [ToString MErr] [Sink S IO]

/-- Search an open file and report to the sink. -/
def searchFile (self : Searcher) (matcher : M) (file : IO.FS.Handle) (writeTo : S)
    (lineBuffer : LineBuffer) : IO (Except SinkError (S × LineBuffer)) :=
  self.searchReaderWith matcher file writeTo lineBuffer

/-- Open and search the file at `path`. -/
def searchPath (self : Searcher) (matcher : M) (path : System.FilePath) (writeTo : S)
    (lineBuffer : LineBuffer) : IO (Except SinkError (S × LineBuffer)) := do
  let file ← try Os.IO.openRead path.toString
    catch e => return .error (toString e)
  self.searchFile matcher file writeTo lineBuffer

end Leangrep.Searcher
