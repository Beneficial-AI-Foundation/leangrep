import CODE.Leangrep.Matcher

/-!
Port of the types of `ripgrep/crates/searcher/src/searcher/mod.rs` that a sink sees:
`BinaryDetection`, `Config` with Rust's defaults, `ConfigError`, and `Searcher` with its query
methods. The search entry points of that file (`search_slice`, `search_reader`,
`check_config`) come with task P5.7, in `Leangrep/Searcher.lean`.

Deliberate differences from Rust:
- Rust's `sink.rs` and `searcher/mod.rs` import each other; Lean modules cannot. So the types
  the sink needs live here, `Sink.lean` imports this module, and the entry points, which need
  the sink and the search loop, go in the crate root `Leangrep/Searcher.lean`.
- Names (D-021): the crate's main type `Searcher` takes the crate namespace's place, and the
  crate's other types live in its namespace (`Searcher.Config`, `Searcher.Sink`, ...).
- `SearcherBuilder` is `Config` itself: set fields with structure-instance syntax, then call
  `Config.build`.
- `Searcher` holds only its configuration. Rust also keeps its line, decode and multi-line
  buffers there for reuse between searches. The line buffer's size changes what a search
  reads at once, and so its results, so the caller keeps it between searches
  (`searchReaderWith` in `Leangrep/Searcher.lean`, P10R.3). The other two are not ported.
- One `BinaryDetection` type serves the searcher and the line buffer (Rust wraps
  `line_buffer::BinaryDetection`, which has the same three cases).
- Left out as out of scope: `encoding`, `Encoding` and `ConfigError::UnknownEncoding`
  (non-UTF-8 encodings), `mmap` and `MmapChoice` (mmap). With memory maps never enabled, a
  heap limit of 0 always gives `ConfigError.searchUnavailable` (P5.7).
- `u64` counts and offsets are `Nat` (D-021).
-/
namespace Leangrep

/-- How the searcher detects binary data and what it does then. -/
inductive Searcher.BinaryDetection where
  /-- No detection: reported data may contain any byte. The default. -/
  | none
  /-- The data is binary if it contains this byte; the search then stops as if at the end of
  the input. -/
  | quit (binaryByte : UInt8)
  /-- This byte is replaced by the line terminator (by `\n` when the terminator is CRLF). -/
  | convert (binaryByte : UInt8)
  deriving BEq, Repr, Inhabited

namespace Searcher.BinaryDetection

/-- The byte that makes a search quit, for the `quit` strategy. -/
def quitByte : BinaryDetection → Option UInt8
  | .quit b => some b
  | _ => Option.none

/-- The byte replaced by the line terminator, for the `convert` strategy. -/
def convertByte : BinaryDetection → Option UInt8
  | .convert b => some b
  | _ => Option.none

end Searcher.BinaryDetection

/-- The searcher's configuration, with the defaults of Rust's `Config::default`. It plays the
role of `SearcherBuilder`: set fields, then `build`. -/
structure Searcher.Config where
  lineTerm : Matcher.LineTerminator := default
  invertMatch : Bool := false
  /-- Lines of context after each match. -/
  afterContext : Nat := 0
  /-- Lines of context before each match. -/
  beforeContext : Nat := 0
  /-- Report every non-matching line as context. `build` then zeroes both context counts. -/
  passthru : Bool := false
  lineNumber : Bool := true
  /-- Approximate heap limit in bytes; `none` is no limit. -/
  heapLimit : Option Nat := none
  binary : BinaryDetection := .none
  multiLine : Bool := false
  /-- BOM sniffing: strip a UTF-8 BOM and transcode a UTF-16 file to UTF-8 (D-017, D-028;
  `SearcherBuilder::build` passes it to the decoder as `strip_bom` and `bom_sniffing`). -/
  bomSniffing : Bool := true
  /-- Stop at the first non-matching line after a matching one. -/
  stopOnNonmatch : Bool := false
  /-- Stop after this many matches; `0` searches nothing. -/
  maxMatches : Option Nat := none
  deriving BEq, Repr, Inhabited

/-- A searcher built from a `Config`. -/
structure Searcher where
  config : Searcher.Config
  deriving BEq, Repr, Inhabited

/-- A configuration that does not fit the matcher or the available strategies. -/
inductive Searcher.ConfigError where
  /-- The heap limit rules out every strategy (a limit of 0, since mmap is unavailable). -/
  | searchUnavailable
  /-- The matcher's line terminator differs from the searcher's. -/
  | mismatchedLineTerminators (matcher searcher : Matcher.LineTerminator)
  deriving BEq, Repr

namespace Searcher

instance : ToString ConfigError where
  toString
    | .searchUnavailable => "grep config error: no available searchers"
    | .mismatchedLineTerminators m s =>
      s!"grep config error: mismatched line terminators, matcher has {repr m} but searcher \
        has {repr s}"

/-- The number of context lines the configuration needs; 0 means none. -/
def Config.maxContext (self : Config) : Nat := max self.beforeContext self.afterContext

/-- `SearcherBuilder::build`. -/
def Config.build (config : Config) : Searcher :=
  if config.passthru then { config := { config with beforeContext := 0, afterContext := 0 } }
  else { config }

/-- A searcher with the default configuration. -/
def new : Searcher := Config.build {}

def setBinaryDetection (self : Searcher) (detection : BinaryDetection) : Searcher :=
  { config := { self.config with binary := detection } }

def lineTerminator (self : Searcher) : Matcher.LineTerminator := self.config.lineTerm
def binaryDetection (self : Searcher) : BinaryDetection := self.config.binary
def invertMatch (self : Searcher) : Bool := self.config.invertMatch
def lineNumber (self : Searcher) : Bool := self.config.lineNumber
def multiLine (self : Searcher) : Bool := self.config.multiLine
def stopOnNonmatch (self : Searcher) : Bool := self.config.stopOnNonmatch
def maxMatches (self : Searcher) : Option Nat := self.config.maxMatches

/-- Does this searcher pick a multi-line strategy for `matcher`? Not when the matcher
guarantees that no match spans a line terminator. -/
def multiLineWithMatcher [Matcher M Caps Err Cache] (self : Searcher) (matcher : M) : Bool := Id.run do
  if !self.multiLine then return false
  if let some lineTerm := Matcher.lineTerminator matcher then
    if lineTerm == self.lineTerminator then return false
  if let some nonMatching := Matcher.nonMatchingBytes matcher then
    -- With CRLF only `\n` matters: a `\r` neither ends a line nor is needed to end one.
    if nonMatching.contains self.lineTerminator.asByte then return false
  return true

def afterContext (self : Searcher) : Nat := self.config.afterContext
def beforeContext (self : Searcher) : Nat := self.config.beforeContext
def passthru (self : Searcher) : Bool := self.config.passthru

end Searcher

end Leangrep
