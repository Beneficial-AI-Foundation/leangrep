import CODE.Leangrep.Searcher
import CODE.Leangrep.Log.IO
import CODE.Leangrep.Os.IO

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
- `search_file_maybe_path`'s `log::trace!` lines (`mod.rs:697`, `:702`, `:711`) are logged
  through the facade (`Log/IO.lean`, P11.18), the path as `{:?}` of an `Option<&Path>`. `:702`
  is logged before the file is read (the read is in `searchReaderWith`); Rust logs it after,
  so on a read error the port writes one line more. The
  lines of `search_reader` and `search_slice` (`:747` to `:792`) and of `core.rs` are in the
  pure searcher and are not logged (D-005).
- An I/O error is returned as its message (`SinkError`, D-005), not thrown.
- `search_path` opens its file with `Os.IO.openRead`: the path is an OS string (D-008, A-18),
  and one with an escape character (a name that is not UTF-8) cannot be opened by Lean's
  `IO.FS.Handle.mk` (P11.15c).
- `search_path` and `search_file` take the line buffer kept between searches and return it
  (see `searchReaderWith`), and the matcher's cache likewise (P17.6b, PR-12, A-22; Lean-specific,
  `Matcher.lean` header): they take it after the matcher and return it beside the line buffer.
- `Stdin` ports the part of Rust's standard library that decides how much of stdin one read
  returns: `std::io::Stdin` is a process-wide `BufReader` of 8 KiB over the descriptor. The
  searcher first reads 3 bytes to look for a BOM, which fills that buffer, so its next read
  gets only the 8189 bytes left there, however big the line buffer is, and binary detection
  sees no further (P10R.3). Each read is one `read(2)` of descriptor 0 (`Os.IO.readStdin`),
  which returns what a pipe holds, as Rust's does, so a search that stops early (`-q`, `-m`)
  ends while the writer is still open (P12R.2a). Lean's `h.read n` would wait for `n` bytes.
-/
namespace Leangrep.Searcher

instance : Reader IO.FS.Handle IO where
  read h n := do
    try return .ok (← h.read n.toUSize, h)
    catch e => return .error (toString e)

/-- The capacity of the `BufReader` in Rust's `Stdin` (the standard library's
`DEFAULT_BUF_SIZE`). -/
def STDIN_BUF_SIZE : Nat := 8 * 1024

/- What `initialize` declares, written out (an `@[init]` opaque and its init action): the Lean
Comparator of the VeriApps certificate parses every command and does not classify `initialize`
(Core/Messages.lean). -/
private def mkStdinBuf : IO (IO.Ref ByteArray) := IO.mkRef .empty

/-- What Rust's `Stdin` has read ahead and not yet handed out. It belongs to the process, as
in Rust: what one search of stdin leaves here, the next one reads first (`rg -m1 a - -`). -/
@[init mkStdinBuf] opaque stdinBuf : IO.Ref ByteArray

/-- Rust's `io::stdin()`: the process's standard input behind `stdinBuf`. -/
structure Stdin

/-- `BufReader::read`. -/
instance : Reader Stdin IO where
  read r n := do
    try
      let mut buf ← stdinBuf.get
      if buf.isEmpty then
        -- Nothing read ahead: a read of at least the capacity goes past the buffer.
        if n ≥ STDIN_BUF_SIZE then return .ok (← Os.IO.readStdin n, r)
        buf ← Os.IO.readStdin STDIN_BUF_SIZE
      stdinBuf.set (buf.extract n buf.size)
      return .ok (buf.extract 0 n, r)
    catch e => return .error (toString e)

variable {M Caps MErr Cache S : Type} [Matcher M Caps MErr Cache] [ToString MErr] [Sink S IO]

/-- `search_file_maybe_path`: search an open file; `path` is only logged. -/
def searchFileMaybePath (self : Searcher) (matcher : M) (cache : Cache)
    (path : Option System.FilePath) (file : IO.FS.Handle) (writeTo : S) (lineBuffer : LineBuffer) :
    IO (Except SinkError (S × LineBuffer × Cache)) := do
  if ← Log.enabled .trace then
    let p := match path with
      | some p => s!"Some({Log.debugStr p.toString})"
      | none => "None"
    let trace (line : Nat) (msg : String) :=
      Log.trace "grep_searcher::searcher" "crates/searcher/src/searcher/mod.rs" line s!"{p}: {msg}"
    if self.multiLineWithMatcher matcher then
      trace 697 "reading entire file on to heap for multiline"
      trace 702 "searching via multiline strategy"
    else
      trace 711 "searching using generic reader"
  self.searchReaderWith matcher cache file writeTo lineBuffer

/-- Search an open file and report to the sink. -/
def searchFile (self : Searcher) (matcher : M) (cache : Cache) (file : IO.FS.Handle)
    (writeTo : S) (lineBuffer : LineBuffer) : IO (Except SinkError (S × LineBuffer × Cache)) :=
  self.searchFileMaybePath matcher cache none file writeTo lineBuffer

/-- Open and search the file at `path`. -/
def searchPath (self : Searcher) (matcher : M) (cache : Cache) (path : System.FilePath)
    (writeTo : S) (lineBuffer : LineBuffer) : IO (Except SinkError (S × LineBuffer × Cache)) := do
  let file ← try Os.IO.openRead path.toString
    catch e => return .error (toString e)
  self.searchFileMaybePath matcher cache (some path) file writeTo lineBuffer

end Leangrep.Searcher
