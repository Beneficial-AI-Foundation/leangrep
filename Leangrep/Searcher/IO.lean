import Leangrep.Searcher

/-!
The I/O layer of the grep-searcher port: `search_path` and `search_file` of
`ripgrep/crates/searcher/src/searcher/mod.rs` (`search_file_maybe_path`), and the `Reader`
instances for a file handle and a stream (D-005).

Deliberate differences from Rust:
- No memory maps (out of scope), so a file is always searched through `searchReader`. Rust's
  multi-line fast path (read the whole file first) goes through `searchReader` too, which
  holds the multi-line stub until P11.6.
- An I/O error is returned as its message (`SinkError`, D-005), not thrown.
-/
namespace Leangrep.Searcher

instance : Reader IO.FS.Handle IO where
  read h n := do
    try return .ok (← h.read n.toUSize, h)
    catch e => return .error (toString e)

/-- Stdin and other streams (`search_reader` over `io::stdin()`). -/
instance : Reader IO.FS.Stream IO where
  read h n := do
    try return .ok (← h.read n.toUSize, h)
    catch e => return .error (toString e)

variable {M Caps MErr S : Type} [Matcher M Caps MErr] [ToString MErr] [Sink S IO]

/-- Search an open file and report to the sink. -/
def searchFile (self : Searcher) (matcher : M) (file : IO.FS.Handle) (writeTo : S) :
    IO (Except SinkError S) :=
  self.searchReader matcher file writeTo

/-- Open and search the file at `path`. -/
def searchPath (self : Searcher) (matcher : M) (path : System.FilePath) (writeTo : S) :
    IO (Except SinkError S) := do
  let file ← try IO.FS.Handle.mk path .read
    catch e => return .error (toString e)
  self.searchFile matcher file writeTo

end Leangrep.Searcher
