import CODE.Leangrep.EncodingRsIo
import CODE.Leangrep.Searcher
import Tests.Harness
import Tests.Golden
import Tests.SearcherUtil
import Tests.EncodingRs

/-!
Suite `encoding-rs-io` (PLAN.md P11.14b): `Leangrep.EncodingRsIo` against the tests of
`encoding_rs_io-0.1.7/src/util.rs` and `lib.rs`, against the `reader` records of
`testdata/golden/utf16.jsonl` (the crate itself, through `tools/oracle utf16`, TESTING.md
section 3), and against checks of the Lean side that the Rust tests cannot make.

Ported, with Rust's names (23): from `util.rs` `tiny_utf16_normal`, `tiny_utf16_invalid`,
`peeker_empty`, `peeker_one`, `peeker_two`, `peeker_three`, `peeker_four`,
`peeker_one_at_a_time`, `peeker_without_bom`, `peeker_without_bom_nobom`; from `lib.rs`
`trans_utf16_bom` (all but its third block), `trans_utf16_basic`,
`trans_utf16_basic_without_bom`, `trans_utf16_smallbuf`, `trans_utf16_incomplete`,
`trans_utf16_minimal_buffer_normal_caller_buffer`, `trans_utf16_minimal_buffers`,
`trans_utf16_byte_api`, `trans_utf16_no_sniffing`, `trans_utf16_no_sniffing_strip_bom`,
`trans_utf16_minimal_buffer_byte_api`, `buffer_too_small`, `trans_simple_auto`.

Not ported (each sets an encoding, which only `--encoding` does, or needs a UTF-8 decoder):
`trans_utf16_bom`'s third block (a UTF-8 BOM with `utf8_passthru` off), `trans_utf16_bom_override`,
`trans_utf16_no_sniffing_encoding_override`,
`trans_utf16_no_sniffing_encoding_override_strip_bom`, and the ten other `test_trans_simple!`
cases (`trans_simple_utf8`, `_utf16le`, `_utf16be`, `_chinese`, `_korean`, `_big5_hkscs`, `_gbk`,
`_sjis`, `_eucjp`, `_latin1`).

Differences from Rust:
- Rust's `read_to_string` and `bytes()` are reading with a buffer of 4096 bytes and one byte at
  a time (the sizes `read_to_end` uses never matter to these inputs); the port compares the
  bytes.
- `DecodeReaderBytes::new` has UTF-8 pass-through always on (`EncodingRsIo` header); the
  UTF-16 tests are not affected, and `trans_utf16_bom`'s last block asks for it anyway.
- `trans_simple_auto`'s label lookup (`Encoding::for_label`) does not exist: an unknown label is
  no encoding, so the test reads with the default builder.

Beyond Rust (the Lean side):
- `D-029 preconditions`: a reader whose underlying reads return one byte each, over `FF FE FF`,
  `FF FE FF FE 61 00` and their big-endian twins, read at sizes 1 to 5. The golden reader
  records have full underlying reads; this puts the decoder's lone first BOM byte in front of
  every caller size. A panic aborts the driver (`LEAN_ABORT_ON_PANIC`), so a pass shows that
  neither of D-029's panics is reached.
- `LineBuffer asks`: what `LineBuffer` asks the decoder for on the `late` file, measured here
  through a logging reader, is the list the corpus gives the oracle (`LATE_ASKS` of
  `scripts/utf16-corpus.py`), so the golden reads of that file are the reads of a search.
-/
namespace Tests.EncodingRsIo
open Tests
open Tests.SearcherUtil
open Tests.EncodingRs (bytes unhex toHex decoder utf16le)
open Leangrep
open Leangrep.EncodingRs
open Leangrep.EncodingRsIo
open Leangrep.Searcher
open Lean (Json)

def slice (b : ByteArray) : SliceReader := { bytes := b }

instance : Repr ByteArray := ⟨fun b _ => repr (toHex b)⟩

/-- A reader that returns one byte per read, whatever is asked (a pipe or terminal). -/
structure ByteReader where
  bytes : ByteArray
  pos : Nat := 0

instance {μ : Type → Type} [Monad μ] : Reader ByteReader μ where
  read r _ :=
    let stop := min r.bytes.size (r.pos + 1)
    pure (.ok (r.bytes.extract r.pos stop, { r with pos := stop }))

/-- One read of `n` bytes; a read error fails the test, and returns nothing. -/
def readN [Reader R Id] (name : String) (rdr : R) (n : Nat) : TestM (ByteArray × R) := do
  match (Reader.read rdr n : Id _) with
  | .ok r => pure r
  | .error e => fail name s!"read failed: {e}"; pure (.empty, rdr)

/-- Read until a read returns nothing, `n` bytes at a time. -/
def readAll [Reader R Id] (name : String) (rdr : R) (n : Nat := 4096) : TestM ByteArray := do
  let mut rdr := rdr
  let mut out := ByteArray.empty
  for _ in [0:100000] do
    let (b, r) ← readN name rdr n
    rdr := r
    if b.isEmpty then return out
    out := out ++ b
  fail name "the reader never ended"
  return out

/-- Rust's `bytes()`: one byte at a time. -/
def readBytes [Reader R Id] (name : String) (rdr : R) : TestM ByteArray := readAll name rdr 1

def utf8 (s : String) : ByteArray := s.toUTF8

/-- The result of an action of the readers, in `Id`, or the error. -/
def runId (x : ExceptT String Id α) : Except String α := Id.run x.run

def lib (src : List Nat) (b : DecodeReaderBytesBuilder := {}) : DecodeReaderBytes SliceReader :=
  b.build (slice (bytes src))

/-! ### `util.rs` -/

def tinyUtf16Normal : TestM Unit := do
  let n := "tiny_utf16_normal"
  let src := bytes ("f\x00o\x00o\x00b\x00a\x00r\x00b\x00a\x00z\x00".toList.map Char.toNat)
  let (t1, dec, nin, nout) := TinyTranscoder.new.transcode (decoder .UTF_16LE) src false
  checkEq s!"{n}/nin 1" nin 14
  checkEq s!"{n}/nout 1" nout 7
  let mut tiny := t1
  for c in "foobarb".toList do
    let (b, t) := tiny.read 1
    tiny := t
    checkEq s!"{n}/read {c}" b (bytes [c.toNat])
  let (t2, dec, nin, nout) := tiny.transcode dec src false nin
  checkEq s!"{n}/nin 2" nin 4
  checkEq s!"{n}/nout 2" nout 2
  tiny := t2
  for c in "az".toList do
    let (b, t) := tiny.read 1
    tiny := t
    checkEq s!"{n}/read {c}" b (bytes [c.toNat])
  let (t3, _, nin, nout) := tiny.transcode dec src true src.size
  checkEq s!"{n}/nin 3" nin 0
  checkEq s!"{n}/nout 3" nout 0
  checkEq s!"{n}/end" (t3.read 1).1.size 0

def tinyUtf16Invalid : TestM Unit := do
  let n := "tiny_utf16_invalid"
  let src := bytes [0]
  let (t1, dec, nin, nout) := TinyTranscoder.new.transcode (decoder .UTF_16LE) src false
  checkEq s!"{n}/nin 1" nin 1
  checkEq s!"{n}/nout 1" nout 0
  checkEq s!"{n}/empty" (t1.read 1).1.size 0
  let (t2, _, nin, nout) := t1.transcode dec src true 1
  checkEq s!"{n}/nin 2" nin 0
  checkEq s!"{n}/nout 2" nout 3
  let mut tiny := t2
  for b in [0xEF, 0xBF, 0xBD] do
    let (got, t) := tiny.read 1
    tiny := t
    checkEq s!"{n}/read {b}" got (bytes [b])
  checkEq s!"{n}/end" (tiny.read 1).1.size 0

/-- `peek_bom` of a fresh peeker over `src`. -/
def peek (name : String) (p : BomPeeker SliceReader) : TestM (PossibleBom × BomPeeker SliceReader) :=
  match runId p.peekBom with
  | .ok r => pure r
  | .error e => do fail name s!"peek failed: {e}"; pure (.new, p)

def bom (b : List Nat) (len : Nat) : PossibleBom := { bytes := bytes b, len }

def peekerEmpty : TestM Unit := do
  let n := "peeker_empty"
  let (b, p) ← peek n (.withBom (slice (bytes [])))
  check s!"{n}/peek" (b == PossibleBom.new)
  let (got, _) ← readN n p 100
  checkEq s!"{n}/read" got.size 0

/-- `peeker_one` to `peeker_four`: with a BOM-less stream, `peek` is the first (up to) 3 bytes,
and `read` hands them out as one read, then the rest. -/
def peekerN (name : String) (src : List Nat) (expectBom : PossibleBom) (reads : List (List Nat)) :
    TestM Unit := do
  let (b, p) ← peek name (.withBom (slice (bytes src)))
  check s!"{name}/peek" (b == expectBom) s!"{toHex b.bytes} {b.len}"
  let mut p := p
  for r in reads do
    let (got, p') ← readN name p 100
    p := p'
    checkEq s!"{name}/read {r}" got (bytes r)

def peekerOneAtATime : TestM Unit := do
  let n := "peeker_one_at_a_time"
  let mut p : BomPeeker SliceReader := .withBom (slice (bytes [1, 2, 3, 4]))
  let (got, p') ← readN n p 0
  p := p'
  checkEq s!"{n}/empty buffer" got.size 0
  for b in [1, 2, 3, 4] do
    let (got, p') ← readN n p 1
    p := p'
    checkEq s!"{n}/read {b}" got (bytes [b])

def peekerWithoutBom : TestM Unit := do
  let n := "peeker_without_bom"
  let (b, p) ← peek n (.withoutBom (slice (bytes [0xEF, 0xBB, 0xBF, 0x61])))
  check s!"{n}/peek" (b == bom [0xEF, 0xBB, 0xBF] 3)
  let (got, p) ← readN n p 100
  checkEq s!"{n}/read" got (bytes [0x61])
  let (got, _) ← readN n p 100
  checkEq s!"{n}/end" got.size 0

def peekerWithoutBomNobom : TestM Unit := do
  let n := "peeker_without_bom_nobom"
  let (b, p) ← peek n (.withoutBom (slice (bytes [1, 2, 3, 4])))
  check s!"{n}/peek" (b == bom [1, 2, 3] 3)
  let (got, p) ← readN n p 100
  checkEq s!"{n}/read 1" got (bytes [1, 2, 3])
  let (got, p) ← readN n p 100
  checkEq s!"{n}/read 2" got (bytes [4])
  let (got, _) ← readN n p 100
  checkEq s!"{n}/end" got.size 0

/-! ### `lib.rs` -/

def transUtf16Bom : TestM Unit := do
  let n := "trans_utf16_bom"
  for src in [[0xFF, 0xFE], [0xFE, 0xFF]] do
    let (got, _) ← readN n (lib src) 8192
    checkEq s!"{n}/{src}" got (bytes src)
  -- Not ported: [0xEF, 0xBB, 0xBF] without `utf8_passthru` (a UTF-8 decoder).
  let (got, _) ← readN n (lib [0xEF, 0xBB, 0xBF]) 8192
  checkEq s!"{n}/utf8 passthru" got (bytes [0xEF, 0xBB, 0xBF])

def transUtf16Basic : TestM Unit := do
  let n := "trans_utf16_basic"
  checkEq s!"{n}/le" (← readAll n (lib [0xFF, 0xFE, 0x61, 0x00])) (utf8 "a")
  checkEq s!"{n}/be" (← readAll n (lib [0xFE, 0xFF, 0x00, 0x61])) (utf8 "a")

def transUtf16BasicWithoutBom : TestM Unit := do
  let n := "trans_utf16_basic_without_bom"
  let b : DecodeReaderBytesBuilder := { stripBom := true }
  checkEq s!"{n}/le" (← readAll n (lib [0xFF, 0xFE, 0x61, 0x00] b)) (utf8 "a")
  checkEq s!"{n}/be" (← readAll n (lib [0xFE, 0xFF, 0x00, 0x61] b)) (utf8 "a")

def transUtf16Smallbuf : TestM Unit := do
  let n := "trans_utf16_smallbuf"
  let mut rdr := lib [0xFF, 0xFE, 0x61, 0x00, 0x62, 0x00, 0x63, 0x00]
  for c in ['a', 'b', 'c'] do
    let (got, r) ← readN n rdr 1
    rdr := r
    checkEq s!"{n}/{c}" got (bytes [c.toNat])
  let (got, _) ← readN n rdr 1
  checkEq s!"{n}/end" got.size 0

def transUtf16Incomplete : TestM Unit := do
  let n := "trans_utf16_incomplete"
  checkEq n (← readAll n (lib [0xFF, 0xFE, 0x61, 0x00, 0x00])) (utf8 "a�")

def abcdefgh : List Nat := [0xFF, 0xFE, 0x61, 0x00, 0x62, 0x00, 0x63, 0x00, 0x64, 0x00, 0x65, 0x00,
  0x66, 0x00, 0x67, 0x00, 0x68, 0x00]

/-- A reader over `src` with a 4-byte internal buffer. -/
def minimal (src : List Nat) : Except String (DecodeReaderBytes SliceReader) :=
  ({} : DecodeReaderBytesBuilder).buildWithBuffer (slice (bytes src)) 4

def transUtf16MinimalBufferNormalCallerBuffer : TestM Unit := do
  let n := "trans_utf16_minimal_buffer_normal_caller_buffer"
  match minimal abcdefgh with
  | .ok rdr => checkEq n (← readAll n rdr) (utf8 "abcdefgh")
  | .error e => fail n e

def transUtf16MinimalBuffers : TestM Unit := do
  let n := "trans_utf16_minimal_buffers"
  match minimal [0xFF, 0xFE, 0x61, 0x00, 0x62, 0x00, 0x63, 0x00] with
  | .ok rdr =>
    let mut rdr := rdr
    for c in ['a', 'b', 'c'] do
      let (got, r) ← readN n rdr 1
      rdr := r
      checkEq s!"{n}/{c}" got (bytes [c.toNat])
    let (got, _) ← readN n rdr 1
    checkEq s!"{n}/end" got.size 0
  | .error e => fail n e

def transUtf16ByteApi : TestM Unit := do
  let n := "trans_utf16_byte_api"
  checkEq n (← readBytes n (lib abcdefgh)) (utf8 "abcdefgh")

def transUtf16NoSniffing : TestM Unit := do
  let n := "trans_utf16_no_sniffing"
  let src := [0xFF, 0xFE, 0x61, 0x00]
  checkEq n (← readBytes n (lib src { bomSniffing := false })) (bytes src)

def transUtf16NoSniffingStripBom : TestM Unit := do
  let n := "trans_utf16_no_sniffing_strip_bom"
  let src := [0xFF, 0xFE, 0x61, 0x00]
  checkEq n (← readBytes n (lib src { bomSniffing := false, stripBom := true })) (bytes [0x61, 0x00])

def transUtf16MinimalBufferByteApi : TestM Unit := do
  let n := "trans_utf16_minimal_buffer_byte_api"
  match minimal abcdefgh with
  | .ok rdr => checkEq n (← readBytes n rdr) (utf8 "abcdefgh")
  | .error e => fail n e

def bufferTooSmall : TestM Unit := do
  let n := "buffer_too_small"
  check n (({} : DecodeReaderBytesBuilder).buildWithBuffer (slice (bytes [])) 3 matches .error _)
  check s!"{n}/4 is enough" (({} : DecodeReaderBytesBuilder).buildWithBuffer (slice (bytes [])) 4 matches .ok _)

/-- An unknown label is no encoding: the default builder, which passes UTF-8 through. -/
def transSimpleAuto : TestM Unit := do
  let n := "trans_simple_auto"
  checkEq n (← readAll n (lib [0xD0, 0x96])) (utf8 "Ж")

/-! ### Beyond Rust -/

/-- D-029's preconditions, with underlying reads of one byte. `FF FE FF` ends in a lone first
BOM byte of the next (doubled) BOM, a lone odd byte at the end; `FF FE FF FE 61 00` is a doubled
BOM. Read at caller sizes 1 to 5. -/
def testD029 : TestM Unit := do
  let n := "D-029 preconditions"
  let cases : List (String × List Nat × String) := [
    ("le lone FF", [0xFF, 0xFE, 0xFF], "�"),
    ("le doubled bom", [0xFF, 0xFE, 0xFF, 0xFE, 0x61, 0x00], "a"),
    ("be lone FE", [0xFE, 0xFF, 0xFE], "�"),
    ("be doubled bom", [0xFE, 0xFF, 0xFE, 0xFF, 0x00, 0x61], "a"),
    ("le other order's bom", [0xFF, 0xFE, 0xFE, 0xFF, 0x61, 0x00], "￾a"),
    ("le bom then FF 61 00", [0xFF, 0xFE, 0xFF, 0x61, 0x00], "\u61FF\uFFFD")]
  for (label, src, expect) in cases do
    for size in [1, 2, 3, 4, 5, 8192] do
      let rdr := ({ stripBom := true } : DecodeReaderBytesBuilder).build ({ bytes := bytes src } : ByteReader)
      let got ← readAll s!"{n}: {label}" rdr size
      -- Rust drops what a read under 3 bytes cannot return of a U+FFFD at the very end
      -- (`exhausted` is checked before the tiny transcoder is read).
      let exp := utf8 expect
      let cut := if size < 3 && expect.endsWith "\uFFFD" then exp.size - (3 - size) else exp.size
      let tail := exp.extract 0 cut
      check s!"{n}: {label}, size {size}" (got == tail) s!"got {toHex got}, expected {toHex tail}"

/-- A late-file text of the corpus (`late_text` of `scripts/utf16-corpus.py`). -/
def lateText (fillers : Nat) : String :=
  "foo first\n" ++ String.join ((List.range fillers).map fun i => s!"line {i + 1} filler text\n")
    ++ "x\x00y\n" ++ String.join ((List.range 50).map fun i => s!"foo after {i + 1}\n")

def lateLe (fillers : Nat) : ByteArray := (bytes [0xFF, 0xFE]) ++ utf16le (lateText fillers)

/-- A reader that writes the size of each read it is asked for into a state. -/
structure Logged (R : Type) where
  inner : R

instance [Reader R Id] : Reader (Logged R) (StateM (Array Nat)) where
  read r n := do
    modify (·.push n)
    match (Reader.read r.inner n : Id _) with
    | .ok (b, inner) => pure (.ok (b, { inner }))
    | .error e => pure (.error e)

/-- The sizes `LineBuffer` asks the decoder for in a search of `input` for `foo` with binary
detection that quits at a NUL, as rg searches a file it walked. -/
def lineBufferAsks (input : ByteArray) : Array Nat :=
  let searcher := ({ binary := .quit 0 } : Config).build
  let decoder := ({ stripBom := true } : DecodeReaderBytesBuilder).build (slice input)
  let rdr := LineBufferReader.new (Logged.mk decoder)
    (searcher.config.lineBuffer.setBinaryDetection searcher.config.binary)
  let matcher := RegexMatcher.new "foo"
  let (_, asks) := ((ReadByLine.new searcher matcher (Matcher.newCache matcher) rdr
      KitchenSink.new).run :
    StateM (Array Nat) (Except SinkError (KitchenSink × LineBuffer × Unit))).run #[]
  asks

/-- One `reader` record of `utf16.jsonl`. Returns how many reads it replayed. -/
def checkRecord (idx : Nat) (j : Json) : TestM Nat := do
  let r : Except String (Bool × Bool × Nat × String × Array Json) := do
    pure (← j.getObjValAs? Bool "strip", ← j.getObjValAs? Bool "sniff", ← j.getObjValAs? Nat "bufsize",
      ← j.getObjValAs? String "input", ← j.getObjValAs? (Array Json) "reads")
  let .ok (strip, sniff, bufsize, inputHex, reads) := r | fail s!"reader record {idx}" j.compress; return 0
  let input := unhex (if inputHex == "-" then "" else inputHex)
  let builder : DecodeReaderBytesBuilder := { stripBom := strip, bomSniffing := sniff }
  let .ok rdr := builder.buildWithBuffer (slice input) bufsize
    | fail s!"reader record {idx}" s!"buffer of {bufsize}"; return 0
  let mut rdr := rdr
  let mut n := 0
  let name := s!"reader record {idx} (strip {strip}, sniff {sniff}, buffer {bufsize}, input {inputHex.take 40}.. of {input.size} bytes)"
  for c in reads do
    let r : Except String (Nat × String) := do pure (← c.getObjValAs? Nat "size", ← c.getObjValAs? String "out")
    let .ok (size, out) := r | fail name c.compress; continue
    let (got, r) ← readN name rdr size
    rdr := r
    check s!"{name} read {n}" (toHex got == out) s!"size {size}: expected {out.take 80}.. ({out.length / 2} bytes), got {(toHex got).take 80}.. ({got.size} bytes)"
    n := n + 1
  return n

def run : TestM Unit := do
  tinyUtf16Normal
  tinyUtf16Invalid
  peekerEmpty
  peekerN "peeker_one" [1] (bom [1, 0, 0] 1) [[1], []]
  peekerN "peeker_two" [1, 2] (bom [1, 2, 0] 2) [[1, 2], []]
  peekerN "peeker_three" [1, 2, 3] (bom [1, 2, 3] 3) [[1, 2, 3], []]
  peekerN "peeker_four" [1, 2, 3, 4] (bom [1, 2, 3] 3) [[1, 2, 3], [4], []]
  peekerOneAtATime
  peekerWithoutBom
  peekerWithoutBomNobom
  transUtf16Bom
  transUtf16Basic
  transUtf16BasicWithoutBom
  transUtf16Smallbuf
  transUtf16Incomplete
  transUtf16MinimalBufferNormalCallerBuffer
  transUtf16MinimalBuffers
  transUtf16ByteApi
  transUtf16NoSniffing
  transUtf16NoSniffingStripBom
  transUtf16MinimalBufferByteApi
  bufferTooSmall
  transSimpleAuto
  testD029
  -- What `LineBuffer` asks on the `late` file is what the corpus has the oracle read.
  let asks := lineBufferAsks (lateLe 400)
  IO.println s!"encoding-rs-io: LineBuffer asks on `late`: {asks.toList}"
  let mut records := 0
  let mut reads := 0
  let mut lateRecords := 0
  for j in ← Golden.load "utf16" do
    if (j.getObjValAs? String "kind").toOption == some "reader" then
      reads := reads + (← checkRecord records j)
      records := records + 1
      let size := (j.getObjValAs? String "input").toOption.map (·.length / 2)
      let sizes := (j.getObjValAs? (Array Nat) "sizes").toOption
      if size == some (lateLe 400).size && sizes == some asks then lateRecords := lateRecords + 1
  check s!"utf16.jsonl: at least 300 reader records ({records} records, {reads} reads)" (records ≥ 300)
  check s!"utf16.jsonl: a late-file record is read at the sizes LineBuffer asks ({lateRecords})" (lateRecords ≥ 1)

end Tests.EncodingRsIo
