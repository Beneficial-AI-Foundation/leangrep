import Leangrep.GrepRegex
import Leangrep.Printer
import Leangrep.Searcher.IO
import Leangrep.Cli.Wtr
import Leangrep.Core.Haystack

/-!
Port of `ripgrep/crates/core/search.rs`: the search worker, which ties the matcher, the
searcher and the printer together and searches one haystack at a time.

Deliberate differences from the Rust:

- `PatternMatcher` has one variant (PCRE2 is out of scope), so it is the Rust regex matcher.
- `Printer` has no `JSON` variant until P11.8. Rust's writer parameter `W` is gone: a printer
  owns its `Output` (D-005), and the worker holds the `StandardStream` it hands each search's
  output to once the search ends. A search that fails part way loses that file's output.
- Left out with their skip-tier flags (SCOPE.md): the preprocessor (`--pre`, `--pre-glob`),
  decompression (`-z`), and so `CommandReaderBuilder`, `should_preprocess`,
  `search_preprocessor`, `should_decompress`, `search_decompress`.
- `SearchResult` has no `stats` until P11.8.
- `search_path` and `search_reader` (the free functions) are one `searchWith`, which takes the
  search to run on the printer's sink; Rust repeats the same body per printer and reader.
- `search` returns the updated worker (Rust's `&mut self`), and errors as their message.
-/
namespace Leangrep.Core

/-- `PatternMatcher`: only `RustRegex`. -/
abbrev PatternMatcher := GrepRegex.RegexMatcher

/-- `Printer`: the printer for the search mode. -/
inductive Printer where
  | standard (p : Leangrep.Printer.Standard)
  | summary (p : Leangrep.Printer.Summary)
  deriving Inhabited

/-- `Config` of the search worker (binary detection only; see the module header). -/
structure SearchWorkerConfig where
  binaryImplicit : Searcher.BinaryDetection := .none
  binaryExplicit : Searcher.BinaryDetection := .none
  deriving Inhabited

/-- `SearchWorkerBuilder` (its setters are field updates of `config`). -/
structure SearchWorkerBuilder where
  config : SearchWorkerConfig := {}

/-- `SearchResult`. -/
structure SearchResult where
  hasMatch : Bool := false
  deriving Inhabited

/-- `SearchWorker`. -/
structure SearchWorker where
  config : SearchWorkerConfig
  matcher : PatternMatcher
  searcher : Searcher
  printer : Printer
  wtr : Cli.StandardStream

/-- `SearchWorkerBuilder::build`. -/
def SearchWorkerBuilder.build (self : SearchWorkerBuilder) (matcher : PatternMatcher)
    (searcher : Searcher) (printer : Printer) (wtr : Cli.StandardStream) : SearchWorker :=
  { config := self.config, matcher, searcher, printer, wtr }

namespace SearchWorker

/-- `search_path` / `search_reader`: run `run` on the printer's sink for `path`, write the
output, and keep the printer's new state. -/
def searchWith (self : SearchWorker) (path : String)
    (run : {S : Type} → [Searcher.Sink S IO] → S → IO (Except Searcher.SinkError S)) :
    IO (Except String (SearchResult × SearchWorker)) := do
  match self.printer with
  | .standard p =>
    match ← run (p.sinkWithPath self.matcher path) with
    | .error e => return .error e
    | .ok sink =>
      let (bytes, p) := sink.standard.takeOutput
      self.wtr.write bytes
      return .ok ({ hasMatch := sink.hasMatch }, { self with printer := .standard p })
  | .summary p =>
    match ← run (p.sinkWithPath self.matcher path) with
    | .error e => return .error e
    | .ok sink =>
      let (bytes, p) := sink.summary.takeOutput
      self.wtr.write bytes
      return .ok ({ hasMatch := sink.hasMatch }, { self with printer := .summary p })

/-- `search`: binary detection by whether the haystack was given explicitly, then stdin or
the file. -/
def search (self : SearchWorker) (haystack : Haystack) :
    IO (Except String (SearchResult × SearchWorker)) := do
  let bin := if ← haystack.isExplicit then self.config.binaryExplicit
    else self.config.binaryImplicit
  let path := haystack.path
  let self := { self with searcher := self.searcher.setBinaryDetection bin }
  let searcher := self.searcher
  let matcher := self.matcher
  if haystack.isStdin then
    let stdin ← IO.getStdin
    self.searchWith path fun sink => searcher.searchReader matcher stdin sink
  else
    self.searchWith path fun sink => searcher.searchPath matcher path sink

end SearchWorker

end Leangrep.Core
