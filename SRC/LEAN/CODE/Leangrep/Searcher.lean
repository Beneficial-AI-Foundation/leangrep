import CODE.Leangrep.Searcher.Glue
import CODE.Leangrep.EncodingRsIo

/-!
The crate root of the grep-searcher port: the search entry points of
`ripgrep/crates/searcher/src/searcher/mod.rs` (`search_reader`, `search_slice`,
`check_config`, `slice_has_bom`, `Config::line_buffer`) and `Searcher.api`. The types of that
file are in `Searcher/Searcher.lean` (D-005, module split); searching a path or a file handle
is in the I/O module beside this one.

Deliberate differences from Rust:
- Rust's `Searcher` owns its line buffer and every `search_reader` reuses it. A Lean `Searcher`
  is its configuration, a value every sink call receives, so the buffer is a parameter:
  `searchReaderWith` takes the line buffer and returns it, and whoever runs several searches
  keeps it in between (`Core.SearchWorker`). `searchReader`, the entry point of `Api`, is
  `searchReaderWith` on a new buffer: the first search of a new Rust searcher. So is
  `searchSlice` when a BOM sends it to the reader.
- Transcoding is `encoding_rs_io::DecodeReaderBytes` (`Leangrep.EncodingRsIo`), built in
  `searchReaderWith` as `SearcherBuilder::build` configures it: no encoding, UTF-8
  pass-through, `strip_bom` and `bom_sniffing` set from `Config.bomSniffing`, an internal buffer
  of 8 KiB. A file that starts with a UTF-16 BOM is read as UTF-8, one that starts with a UTF-8
  BOM loses the BOM, and every other input passes through (P11.14b, D-028). Rust builds the
  decoder with `build_with_buffer` over the searcher's own `decode_buffer`, of which only the
  allocation survives from one search to the next, so a new buffer is the same.
  `Config.encoding` (`--encoding`) does not exist: `slice_needs_transcoding` has no
  `encoding.is_some()` term.
- The matcher's cache (P17.6b, PR-12, A-22; Lean-specific, `Matcher.lean` header): Rust's
  `meta::Regex` keeps a pool of caches, and one thread's searches share it. Here the caller holds
  the cache and passes it: `searchSlice`, `searchReader` and `searchReaderWith` take it after
  the matcher and return it beside the sink (and the line buffer) when the search succeeds, so
  whoever runs several searches keeps it between them (`Core.SearchWorker`). A search that
  fails returns no cache, and the caller makes a new one with `Matcher.newCache`. The cache
  belongs to the matcher that made it. `searchSlice` sends a slice with a BOM to the reader with
  the cache it was given.
- `SliceReader` is Rust's `io::Read` for `&[u8]`.
- `fillMultiLineBufferFromReader` returns the buffer it reads, where Rust fills a field of the
  searcher (`multi_line_buffer`) that it clears at every fill: only its allocation survives
  between searches, so only that is lost. The multi-line branch of `searchReaderWith` returns
  the line buffer untouched, as Rust does not use it there. `fill_multi_line_buffer_from_file`
  is `searchFile`'s business, in the I/O module.
-/
namespace Leangrep.Searcher
open Leangrep.EncodingRs (Encoding)

/-- Rust's `io::Read` for a byte slice. -/
structure SliceReader where
  bytes : ByteArray
  pos : Nat := 0

instance [Monad m] : Reader SliceReader m where
  read r n :=
    let stop := min r.bytes.size (r.pos + n)
    pure (.ok (r.bytes.extract r.pos stop, { r with pos := stop }))

/-- The size of the internal buffer of the decoder `SearcherBuilder::build` configures:
`vec![0; 8 * (1 << 10)]`. -/
def DECODE_BUFFER_SIZE : Nat := 8 * 1024

/-- Does `slice` start with a UTF-8 or UTF-16 BOM? (`Encoding::for_bom` only knows those
three, so Rust's check of the encoding against the list of the three is always true.) -/
def sliceHasBom (slice : ByteArray) : Bool :=
  (Encoding.forBom slice).isSome

/-- `Config::line_buffer`: a heap limit caps the capacity and how far the buffer may grow. -/
def Config.lineBuffer (config : Config) : LineBuffer :=
  let base : LineBuffer.Config := { lineterm := config.lineTerm.asByte, binary := config.binary }
  match config.heapLimit with
  | none => base.build
  | some limit =>
    let (capacity, additional) :=
      if limit ≤ DEFAULT_BUFFER_CAPACITY then (limit, 0)
      else (DEFAULT_BUFFER_CAPACITY, limit - DEFAULT_BUFFER_CAPACITY)
    { base with capacity, bufferAlloc := .error additional }.build

variable {M Caps MErr Cache R S : Type} {m : Type → Type} [Matcher M Caps MErr Cache] [ToString MErr]
  [Monad m] [Sink S m]

/-- `fill_multi_line_buffer_from_reader`: read everything. With a heap limit the buffer starts
at `min DEFAULT_BUFFER_CAPACITY limit` and doubles up to the limit, and it is an error when it
is full and cannot grow: so an input of exactly `limit` bytes fails, before the reader says it
has ended (`big_error_multi_line` and `minimal_heap_limit`'s `1 +` depend on it). -/
def fillMultiLineBufferFromReader [Reader R m] (self : Searcher) (readFrom : R) :
    m (Except String ByteArray) := do
  let mut rdr := readFrom
  let mut buf := ByteArray.empty
  match self.config.heapLimit with
  | none =>
    -- std's `read_to_end`
    repeat
      match ← Reader.read rdr DEFAULT_BUFFER_CAPACITY with
      | .error e => return .error e
      | .ok (bytes, r) =>
        rdr := r
        if bytes.isEmpty then return .ok buf
        buf := buf ++ bytes
  | some limit =>
    if limit == 0 then return .error (allocError limit)
    -- Rust's `buf.len()`: the room it has made, of which `buf.size` is filled.
    let mut room := min DEFAULT_BUFFER_CAPACITY limit
    repeat
      match ← Reader.read rdr (room - buf.size) with
      | .error e => return .error e
      | .ok (bytes, r) =>
        rdr := r
        if bytes.isEmpty then return .ok buf
        buf := buf ++ bytes
        if buf.size ≥ room then
          if limit - room == 0 then return .error (allocError limit)
          room := min (2 * room) limit

/-- Check that the configuration and the matcher are consistent. Memory maps are never
enabled, so a heap limit of 0 leaves no strategy. -/
def checkConfig (self : Searcher) (matcher : M) : Except ConfigError Unit := do
  if self.config.heapLimit == some 0 then throw .searchUnavailable
  if let some lineTerm := Matcher.lineTerminator matcher then
    if lineTerm != self.config.lineTerm then
      throw (.mismatchedLineTerminators lineTerm self.config.lineTerm)

/-- Does `slice` need the reader path (to strip a BOM or transcode UTF-16)? -/
def sliceNeedsTranscoding (self : Searcher) (slice : ByteArray) : Bool :=
  self.config.bomSniffing && sliceHasBom slice

/-- `search_reader` on a line buffer kept from the searcher's last search (at first
`self.config.lineBuffer`). Returns the sink's final value and the line buffer for the next
search. The buffer matters to the results, not only to speed: `clear` keeps the size it grew
to for a long line, a bigger buffer reads more of the next input at once, and binary
detection looks at what one read brought in. -/
def searchReaderWith [Reader R m] (self : Searcher) (matcher : M) (cache : Cache) (readFrom : R)
    (writeTo : S) (lineBuffer : LineBuffer) : m (Except SinkError (S × LineBuffer × Cache)) := do
  if let .error e := self.checkConfig matcher then return .error (toString e)
  let decodeBuilder : EncodingRsIo.DecodeReaderBytesBuilder :=
    { stripBom := self.config.bomSniffing, bomSniffing := self.config.bomSniffing }
  let decoder ← match decodeBuilder.buildWithBuffer readFrom DECODE_BUFFER_SIZE with
    | .error e => return .error e
    | .ok decoder => pure decoder
  if self.multiLineWithMatcher matcher then
    -- The whole input goes to the heap; the line buffer is not used and stays as it was.
    match ← self.fillMultiLineBufferFromReader decoder with
    | .error e => return .error e
    | .ok buf =>
      return (← (MultiLine.new self matcher cache buf writeTo).run).map
        fun (sink, cache) => (sink, lineBuffer, cache)
  -- `Searcher::set_binary_detection` sets the line buffer's detection too.
  let rdr := LineBufferReader.new decoder (lineBuffer.setBinaryDetection self.config.binary)
  (ReadByLine.new self matcher cache rdr writeTo).run

/-- Search a reader incrementally and report to the sink. Returns the sink's final value and
the matcher's cache. -/
def searchReader [Reader R m] (self : Searcher) (matcher : M) (cache : Cache) (readFrom : R)
    (writeTo : S) : m (Except SinkError (S × Cache)) :=
  (·.map fun (sink, _, cache) => (sink, cache)) <$>
    self.searchReaderWith matcher cache readFrom writeTo self.config.lineBuffer

/-- Search a slice held in memory and report to the sink. Returns the sink's final value and
the matcher's cache. -/
def searchSlice (self : Searcher) (matcher : M) (cache : Cache) (slice : ByteArray) (writeTo : S) :
    m (Except SinkError (S × Cache)) := do
  if let .error e := self.checkConfig matcher then return .error (toString e)
  if self.sliceNeedsTranscoding slice then
    return ← self.searchReader matcher cache ({ bytes := slice } : SliceReader) writeTo
  if self.multiLineWithMatcher matcher then
    (MultiLine.new self matcher cache slice writeTo).run
  else
    (SliceByLine.new self matcher cache slice writeTo).run

/-- The entry points of grep-searcher, as `Api.lean` planned them. -/
def api : Api where
  build := Config.build
  searchSlice := fun s mat cache slice sink => searchSlice s mat cache slice sink
  searchReader := fun s mat cache rdr sink => searchReader s mat cache rdr sink

end Leangrep.Searcher
