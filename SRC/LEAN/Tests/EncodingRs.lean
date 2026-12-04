import CODE.Leangrep.EncodingRs
import Tests.Harness
import Tests.Golden

/-!
Suite `encoding-rs` (PLAN.md P11.14a): the UTF-16 decoder of `Leangrep.EncodingRs` against
`utf_16.rs`'s tests (`encoding_rs-0.8.35/src/utf_16.rs`, helpers of `testing.rs`) and against
the `decode` records of `testdata/golden/utf16.jsonl`, which `tools/oracle utf16` writes from
the crate itself (TESTING.md section 3).

Ported, with Rust's names: `test_utf_16_decode` (18 of its 20 calls),
`test_utf_16le_decode_near_end`, `test_utf_16be_decode_near_end`.

Differences from Rust:
- `decode_without_padding` runs `decode_to_utf8`, `decode_to_utf16` and `decode_to_string`; only
  the `decode_to_utf8` part (`decode_to_utf8_impl`, `decode_to_utf8_with_boundary`) is here. It
  builds `new_decoder()`, which sniffs a BOM; the port uses `newDecoderWithBomRemoval`, which
  takes the same path on these 18 inputs (none starts with the other byte order's BOM or with
  `EF`). Its split loop is `for i in 0..bytes.len()`, so the two calls on `b""` have no split
  point and run nothing, in Rust too; they are kept.
- Not ported: the two calls of `test_utf_16_decode` that start with the other byte order's BOM
  (`decode_utf_16le(b"\xFE\xFF\x00\x61\x00\x62", ..)` and its BE twin), which need sniffing;
  `test_utf_16_encode` (no encoder); `test_utf_16{be,le}_decode_one_by_one`,
  `..._three_at_a_time`, `..._bom_prefixed_split_byte_pair` and `..._bom_prefix`, which decode to
  UTF-16: the golden data feeds their inputs the same ways to UTF-8 (`utf16-corpus.py`).
- The `near_end` tests also assert that bytes of `output` that were not written are still 0
  (`output[0] == 0x0` after a call that wrote nothing, `output[3] == 0x00`). The port returns
  only the bytes written, so there is nothing to look at; the checks for what is written are
  there.
- The golden data replays each call with its slice of the input as `src[start:stop]`, with
  the cursor moved by the recorded `read`.
- The `forBom` and `maxUtf8BufferLength` checks at the start are not from Rust's tests: they are
  the examples of `for_bom`'s documentation and the formulas of `utf_16.rs`.
-/
namespace Tests.EncodingRs
open Tests
open Leangrep.EncodingRs
open Lean (Json)

/-- `b"\x61\x00"` as bytes. -/
def bytes (l : List Nat) : ByteArray := ⟨(l.map Nat.toUInt8).toArray⟩

/-- A string of the code points `l`, as UTF-8 bytes (`"\u{0061}\u{FFFD}"`). -/
def utf8 (l : List Nat) : ByteArray := (String.ofList (l.map Char.ofNat)).toUTF8

def unhex (s : String) : ByteArray :=
  let ds := s.toList.map fun c => if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10
  let rec go : List Nat → List Nat
    | a :: b :: rest => (a * 16 + b) :: go rest
    | _ => []
  bytes (go ds)

def toHex (b : ByteArray) : String :=
  String.join (b.toList.map fun x => (if x < 16 then "0" else "") ++ String.ofList (Nat.toDigits 16 x.toNat))

def decoder (enc : Encoding) : Decoder :=
  match enc.newDecoderWithBomRemoval with
  | some d => d
  | none => panic! "no decoder" -- unreachable: only UTF-16 encodings are asked for here

/-- `testing.rs`'s `decode_to_utf8_with_boundary`: decode `head` (not last) and then `tail`
(last) into a destination of `max_utf8_buffer_length` bytes, and compare with `expect`. -/
def decodeToUtf8WithBoundary (name : String) (enc : Encoding) (head tail expect : ByteArray) :
    TestM Unit := do
  let dec := decoder enc
  let room := dec.maxUtf8BufferLength (head.size + tail.size)
  let r1 := dec.decodeToUtf8 head room false
  let r2 := r1.decoder.decodeToUtf8 tail (room - r1.written) true
  let ok := r1.result == .inputEmpty && r2.result == .inputEmpty
    && r1.read + r2.read == head.size + tail.size
    && r1.written + r2.written == expect.size
    && r1.bytes ++ r2.bytes == expect
  check name ok
    s!"head {toHex head} tail {toHex tail}: results {repr r1.result} {repr r2.result}, read {r1.read + r2.read}, wrote {toHex (r1.bytes ++ r2.bytes)}, expected {toHex expect}"

/-- `decode_to_utf8_impl` with padding 0: every split point `0 <= i < bytes.len()`. -/
def decodeToUtf8Impl (name : String) (enc : Encoding) (bytes expect : ByteArray) : TestM Unit := do
  for i in [0:bytes.size] do
    decodeToUtf8WithBoundary s!"{name}/split {i}" enc (bytes.extract 0 i) (bytes.extract i bytes.size) expect

/-- `decode_without_padding`, its `decode_to_utf8` part. -/
def decodeWithoutPadding (name : String) (enc : Encoding) (bytes expect : ByteArray) :
    TestM Unit :=
  decodeToUtf8Impl name enc bytes expect

def decodeUtf16le (bytes expect : ByteArray) : TestM Unit :=
  decodeWithoutPadding s!"test_utf_16_decode: decode_utf_16le({toHex bytes})" .UTF_16LE bytes expect

def decodeUtf16be (bytes expect : ByteArray) : TestM Unit :=
  decodeWithoutPadding s!"test_utf_16_decode: decode_utf_16be({toHex bytes})" .UTF_16BE bytes expect

def longLe : ByteArray := unhex "00000000000000003dd8a9dc00000000000000003dd80000000000000000a9dc000000000000000000000000000000003dd8ff00000000000000003dd8a9dc00000000000000003dd80000000000000000a9dc000000000000000000000000000000003dd8"
def longBe : ByteArray := unhex "0000000000000000d83ddca90000000000000000d83d0000000000000000dca900000000000000000000000000000000d83dff0000000000000000d83ddca90000000000000000d83d0000000000000000dca900000000000000000000000000000000d83d"

def testUtf16Decode : TestM Unit := do
  decodeUtf16le (bytes []) (utf8 [])
  decodeUtf16be (bytes []) (utf8 [])
  decodeUtf16le (bytes [0x61, 0x00, 0x62, 0x00]) (utf8 [0x61, 0x62])
  decodeUtf16be (bytes [0x00, 0x61, 0x00, 0x62]) (utf8 [0x61, 0x62])
  -- Not ported: decode_utf_16le(b"\xFE\xFF\x00\x61\x00\x62", ..) and its BE twin (they sniff).
  decodeUtf16le (bytes [0x61, 0x00, 0x62]) (utf8 [0x61, 0xFFFD])
  decodeUtf16be (bytes [0x00, 0x61, 0x00]) (utf8 [0x61, 0xFFFD])
  decodeUtf16le (bytes [0x3D, 0xD8, 0xA9]) (utf8 [0xFFFD])
  decodeUtf16be (bytes [0xD8, 0x3D, 0xDC]) (utf8 [0xFFFD])
  decodeUtf16le (bytes [0x3D, 0xD8, 0xA9, 0xDC, 0x03, 0x26]) (utf8 [0x1F4A9, 0x2603])
  decodeUtf16be (bytes [0xD8, 0x3D, 0xDC, 0xA9, 0x26, 0x03]) (utf8 [0x1F4A9, 0x2603])
  decodeUtf16le (bytes [0xA9, 0xDC, 0x03, 0x26]) (utf8 [0xFFFD, 0x2603])
  decodeUtf16be (bytes [0xDC, 0xA9, 0x26, 0x03]) (utf8 [0xFFFD, 0x2603])
  decodeUtf16le (bytes [0x3D, 0xD8, 0x03, 0x26]) (utf8 [0xFFFD, 0x2603])
  decodeUtf16be (bytes [0xD8, 0x3D, 0x26, 0x03]) (utf8 [0xFFFD, 0x2603])
  -- The \xFF makes sure that the parts before and after have different alignment
  let longExpect := utf8 ([0, 0, 0, 0, 0x1F4A9, 0, 0, 0, 0, 0xFFFD, 0, 0, 0, 0, 0xFFFD]
    ++ [0, 0, 0, 0, 0, 0, 0, 0, 0xFFFD])
  decodeUtf16le (longLe.extract 0 (longLe.size / 2)) longExpect
  decodeUtf16be (longBe.extract 0 (longBe.size / 2)) longExpect
  decodeUtf16le (longLe.extract (longLe.size / 2 + 1) longLe.size) longExpect
  decodeUtf16be (longBe.extract (longBe.size / 2 + 1) longBe.size) longExpect

/-- One `decode_to_utf8` call of a `near_end` test: result, read, written, `had_errors`, and
the bytes written. -/
def checkCall (name : String) (r : Decoded Decoder CoderResult) (result : CoderResult)
    (read : Nat) (written : List Nat) : TestM Unit := do
  checkEq s!"{name}: result" r.result result
  checkEq s!"{name}: read" r.read read
  checkEq s!"{name}: written" r.written written.length
  check s!"{name}: no errors" (!r.hadErrors)
  checkEq s!"{name}: bytes" (toHex r.bytes) (toHex (bytes written))

def testUtf16leDecodeNearEnd : TestM Unit := do
  let n := "test_utf_16le_decode_near_end"
  let dec := decoder .UTF_16LE
  let r1 := dec.decodeToUtf8 (bytes [0x03]) 4 false
  checkCall s!"{n}/1" r1 .inputEmpty 1 []
  let r2 := r1.decoder.decodeToUtf8 (bytes [0x26, 0x03, 0x26]) 4 false
  checkCall s!"{n}/2" r2 .outputFull 1 [0xE2, 0x98, 0x83]

def testUtf16beDecodeNearEnd : TestM Unit := do
  let n := "test_utf_16be_decode_near_end"
  let dec := decoder .UTF_16BE
  let r1 := dec.decodeToUtf8 (bytes [0x26]) 4 false
  checkCall s!"{n}/1" r1 .inputEmpty 1 []
  let r2 := r1.decoder.decodeToUtf8 (bytes [0x03, 0x26, 0x03]) 4 false
  checkCall s!"{n}/2" r2 .outputFull 1 [0xE2, 0x98, 0x83]

/-- `Encoding::for_bom` (its documentation's examples) and the buffer-length formulas. -/
def testApi : TestM Unit := do
  checkEq "for_bom: UTF-8" ((Encoding.forBom (bytes [0xEF, 0xBB, 0xBF, 0x61])).map (·.2)) (some 3)
  check "for_bom: UTF-8 encoding" ((Encoding.forBom (bytes [0xEF, 0xBB, 0xBF])).map (·.1) == some .UTF_8)
  check "for_bom: UTF-16LE" (Encoding.forBom (bytes [0xFF, 0xFE, 0x61]) == some (.UTF_16LE, 2))
  check "for_bom: UTF-16BE" (Encoding.forBom (bytes [0xFE, 0xFF]) == some (.UTF_16BE, 2))
  check "for_bom: none" (Encoding.forBom (bytes [0x61, 0x62, 0x63]) == none)
  check "for_bom: too short" (Encoding.forBom (bytes [0xEF, 0xBB]) == none)
  check "for_bom: FF alone" (Encoding.forBom (bytes [0xFF]) == none)
  check "for_bom: empty" (Encoding.forBom (bytes []) == none)
  check "no UTF-8 decoder" (Encoding.UTF_8.newDecoderWithBomRemoval.isNone)
  -- A fresh decoder adds 1 byte of state: 1 + 3 * ((n + 1) / 2).
  checkEq "max_utf8_buffer_length of a fresh decoder, 0" ((decoder .UTF_16LE).maxUtf8BufferLength 0) 1
  checkEq "max_utf8_buffer_length of a fresh decoder, 10" ((decoder .UTF_16BE).maxUtf8BufferLength 10) 16
  -- After a lone first BOM byte: 1 + 3 * ((n + 3) / 2).
  let r := (decoder .UTF_16LE).decodeToUtf8 (bytes [0xFF]) 4 false
  check "a lone first BOM byte is read and writes nothing" (r.read == 1 && r.written == 0 && r.result == .inputEmpty)
  checkEq "max_utf8_buffer_length after FF, 10" (r.decoder.maxUtf8BufferLength 10) 19

/-- UTF-16LE bytes of `s`, for the throughput check. -/
def utf16le (s : String) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  let push (out : ByteArray) (u : Nat) : ByteArray := (out.push (u % 256).toUInt8).push (u / 256).toUInt8
  for c in s.toList do
    let n := c.toNat
    if n < 0x10000 then out := push out n
    else out := push (push out (0xD800 + (n - 0x10000) / 1024)) (0xDC00 + (n - 0x10000) % 1024)
  return out

/-- Not a Rust test: decode about 1 MiB of mixed text the way encoding_rs_io will (8 KiB of
input at a time, rooms of 4 KiB, the unread rest fed again) and check the result; the time is
printed for PROGRESS.md's performance notes. -/
def testThroughput : TestM Unit := do
  let text := String.join (List.replicate 6000 "Zażółć gęślą jaźń: 日本語, 😀 and plain ASCII text.\n")
  let input := utf16le text
  let t0 ← IO.monoNanosNow
  let mut dec := decoder .UTF_16LE
  let mut pos := 0
  let mut out := ByteArray.empty
  while pos < input.size do
    let stop := min input.size (pos + 8192)
    let r := dec.decodeToUtf8 input 4096 (stop == input.size) pos stop
    dec := r.decoder
    pos := pos + r.read
    out := out ++ r.bytes
  let t1 ← IO.monoNanosNow
  IO.println s!"encoding-rs: decoded {input.size / 1024} KiB of UTF-16LE in {(t1 - t0) / 1000000} ms"
  check "throughput: the text comes back" (out == text.toUTF8)

/-- One `decode` record of `utf16.jsonl`. Returns how many calls it replayed. -/
def checkRecord (idx : Nat) (j : Json) : TestM Nat := do
  let r : Except String (String × Bool × String × Array Json) := do
    pure (← j.getObjValAs? String "enc", ← j.getObjValAs? Bool "replace",
      ← j.getObjValAs? String "input", ← j.getObjValAs? (Array Json) "calls")
  let .ok (encName, replace, inputHex, calls) := r | fail s!"utf16 record {idx}" j.compress; return 0
  let enc := if encName == "be" then Encoding.UTF_16BE else .UTF_16LE
  let input := unhex (if inputHex == "-" then "" else inputHex)
  let mut dec := decoder enc
  let mut pos := 0
  let mut n := 0
  for c in calls do
    let r : Except String (Nat × Nat × Bool × String × Nat × Nat × String × Option Bool) := do
      pure (← c.getObjValAs? Nat "feed", ← c.getObjValAs? Nat "room", ← c.getObjValAs? Bool "last",
        ← c.getObjValAs? String "result", ← c.getObjValAs? Nat "read", ← c.getObjValAs? Nat "written",
        ← c.getObjValAs? String "out", (c.getObjValAs? Bool "had_errors").toOption)
    let .ok (feed, room, last, result, read, written, out, hadErrors) := r
      | fail s!"utf16 record {idx} call" c.compress; continue
    let stop := pos + feed
    let mut resultName := ""
    let mut gotRead := 0
    let mut gotBytes := ByteArray.empty
    let mut gotHad : Option Bool := none
    if replace then
      let d := dec.decodeToUtf8 input room last pos stop
      dec := d.decoder
      resultName := match d.result with | .inputEmpty => "input_empty" | .outputFull => "output_full"
      gotRead := d.read
      gotBytes := d.bytes
      gotHad := some d.hadErrors
    else
      let d := dec.decodeToUtf8WithoutReplacement input room last pos stop
      dec := d.decoder
      resultName := match d.result with
        | .inputEmpty => "input_empty"
        | .outputFull => "output_full"
        | .malformed a b => s!"malformed:{a}:{b}"
      gotRead := d.read
      gotBytes := d.bytes
    let ok := resultName == result && gotRead == read && gotBytes.size == written
      && toHex gotBytes == out && gotHad == hadErrors
    check s!"utf16 record {idx} ({encName}, replace {replace}, input {inputHex}) call {n}" ok
      s!"feed {feed} room {room} last {last}: expected {result} read {read} wrote {out} errors {hadErrors}; got {resultName} read {gotRead} wrote {toHex gotBytes} errors {gotHad}"
    pos := pos + read
    n := n + 1
  return n

def run : TestM Unit := do
  testApi
  testUtf16Decode
  testUtf16leDecodeNearEnd
  testUtf16beDecodeNearEnd
  testThroughput
  let mut records := 0
  let mut calls := 0
  for j in ← Golden.load "utf16" do
    if (j.getObjValAs? String "kind").toOption == some "decode" then
      calls := calls + (← checkRecord records j)
      records := records + 1
  check s!"utf16.jsonl: at least 2000 decode calls ({records} records, {calls} calls)" (calls ≥ 2000)

end Tests.EncodingRs
