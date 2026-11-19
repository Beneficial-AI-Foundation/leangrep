import Leangrep.Searcher.Glue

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
- Transcoding (`encoding_rs_io::DecodeReaderBytes`) is replaced by `BomReader`, which only
  strips a UTF-8 BOM when BOM sniffing is on, which is what Rust's decoder does with
  `utf8_passthru` and no explicit encoding. UTF-16 is not transcoded (D-017, P11.14): such
  input is searched as it is, and `sliceHasBom` still routes it to the reader, as in Rust.
- `SliceReader` is Rust's `io::Read` for `&[u8]`.
- `fillMultiLineBufferFromReader` returns the buffer it reads, where Rust fills a field of the
  searcher (`multi_line_buffer`) that it clears at every fill: only its allocation survives
  between searches, so only that is lost. The multi-line branch of `searchReaderWith` returns
  the line buffer untouched, as Rust does not use it there. `fill_multi_line_buffer_from_file`
  is `searchFile`'s business, in the I/O module.
-/
namespace Leangrep.Searcher

/-- Rust's `io::Read` for a byte slice. -/
structure SliceReader where
  bytes : ByteArray
  pos : Nat := 0

instance [Monad m] : Reader SliceReader m where
  read r n :=
    let stop := min r.bytes.size (r.pos + n)
    pure (.ok (r.bytes.extract r.pos stop, { r with pos := stop }))

/-- The UTF-8 byte-order mark. -/
def UTF8_BOM : ByteArray := ⟨#[0xEF, 0xBB, 0xBF]⟩

/-- A reader that drops a UTF-8 BOM at the start of its input when `stripBom` is set.
`peeked` is `none` until the first read peeks, then the bytes read ahead and not yet
returned. -/
structure BomReader (R : Type) where
  rdr : R
  stripBom : Bool
  peeked : Option ByteArray := none

/-- Read 3 bytes, or up to the end of the input, as Rust's `BomPeeker` does, and drop a UTF-8
BOM from them. -/
private def BomReader.peek [Monad m] [Reader R m] (r : BomReader R) :
    m (Except String (BomReader R)) := do
  let mut buf := ByteArray.empty
  let mut rdr := r.rdr
  for _ in [0:3] do
    match ← Reader.read rdr (3 - buf.size) with
    | .error e => return .error e
    | .ok (b, rdr') =>
      rdr := rdr'
      if b.isEmpty then break
      buf := buf ++ b
  if buf.extract 0 3 == UTF8_BOM then buf := buf.extract 3 buf.size
  return .ok { r with rdr, peeked := some buf }

instance [Monad m] [Reader R m] : Reader (BomReader R) m where
  read r n := do
    let r ← match r.peeked, r.stripBom with
      | none, true => match ← r.peek with
        | .error e => return .error e
        | .ok r => pure r
      | _, _ => pure r
    match r.peeked with
    | some peeked =>
      if !peeked.isEmpty then
        return .ok (peeked.extract 0 n, { r with peeked := some (peeked.extract n peeked.size) })
    | none => pure ()
    -- Nothing read ahead (left): read on. An empty peek must not look like the end.
    return (← Reader.read r.rdr n).map fun (b, rdr) => (b, { r with rdr })

/-- Does `slice` start with a UTF-8 or UTF-16 BOM? -/
def sliceHasBom (slice : ByteArray) : Bool :=
  slice.extract 0 3 == UTF8_BOM || slice.extract 0 2 == ⟨#[0xFF, 0xFE]⟩ ||
    slice.extract 0 2 == ⟨#[0xFE, 0xFF]⟩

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

variable {M Caps MErr R S : Type} {m : Type → Type} [Matcher M Caps MErr] [ToString MErr]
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

/-- Does `slice` need the reader path (here: to strip a BOM)? -/
def sliceNeedsTranscoding (self : Searcher) (slice : ByteArray) : Bool :=
  self.config.bomSniffing && sliceHasBom slice

/-- `search_reader` on a line buffer kept from the searcher's last search (at first
`self.config.lineBuffer`). Returns the sink's final value and the line buffer for the next
search. The buffer matters to the results, not only to speed: `clear` keeps the size it grew
to for a long line, a bigger buffer reads more of the next input at once, and binary
detection looks at what one read brought in. -/
def searchReaderWith [Reader R m] (self : Searcher) (matcher : M) (readFrom : R) (writeTo : S)
    (lineBuffer : LineBuffer) : m (Except SinkError (S × LineBuffer)) := do
  if let .error e := self.checkConfig matcher then return .error (toString e)
  let decoder : BomReader R := { rdr := readFrom, stripBom := self.config.bomSniffing }
  if self.multiLineWithMatcher matcher then
    -- The whole input goes to the heap; the line buffer is not used and stays as it was.
    match ← self.fillMultiLineBufferFromReader decoder with
    | .error e => return .error e
    | .ok buf =>
      return (← (MultiLine.new self matcher buf writeTo).run).map (·, lineBuffer)
  -- `Searcher::set_binary_detection` sets the line buffer's detection too.
  let rdr := LineBufferReader.new decoder (lineBuffer.setBinaryDetection self.config.binary)
  (ReadByLine.new self matcher rdr writeTo).run

/-- Search a reader incrementally and report to the sink. Returns the sink's final value. -/
def searchReader [Reader R m] (self : Searcher) (matcher : M) (readFrom : R) (writeTo : S) :
    m (Except SinkError S) :=
  (·.map (·.1)) <$> self.searchReaderWith matcher readFrom writeTo self.config.lineBuffer

/-- Search a slice held in memory and report to the sink. Returns the sink's final value. -/
def searchSlice (self : Searcher) (matcher : M) (slice : ByteArray) (writeTo : S) :
    m (Except SinkError S) := do
  if let .error e := self.checkConfig matcher then return .error (toString e)
  if self.sliceNeedsTranscoding slice then
    return ← self.searchReader matcher ({ bytes := slice } : SliceReader) writeTo
  if self.multiLineWithMatcher matcher then
    (MultiLine.new self matcher slice writeTo).run
  else
    (SliceByLine.new self matcher slice writeTo).run

/-- The entry points of grep-searcher, as `Api.lean` planned them. -/
def api : Api where
  build := Config.build
  searchSlice := fun s mat slice sink => searchSlice s mat slice sink
  searchReader := fun s mat rdr sink => searchReader s mat rdr sink

end Leangrep.Searcher
