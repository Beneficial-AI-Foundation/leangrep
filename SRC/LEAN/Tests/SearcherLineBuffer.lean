import CODE.Leangrep.Searcher.LineBuffer
import Tests.Harness

/-!
Suite `searcher-linebuffer` (PLAN.md P5.6): the 21 tests of
`ripgrep/crates/searcher/src/line_buffer.rs`, over an in-memory reader in `Id`,
plus two extra checks on paths those tests do not reach.

Each Rust `assert!` is one check, named `<test> <n>`. A `fill` that Rust `unwrap`s and that
fails here is a failed check, and the test goes on with the buffer the failed `fill` left.
-/
namespace Tests.SearcherLineBuffer
open Tests
open Leangrep.Searcher

/-- Rust's `io::Read` for `&[u8]`: the bytes not yet read. -/
structure SliceReader where
  bytes : ByteArray
  pos : Nat := 0

instance : Reader SliceReader Id where
  read r n :=
    let stop := min r.bytes.size (r.pos + n)
    .ok (r.bytes.extract r.pos stop, { r with pos := stop })

abbrev Rdr := LineBufferReader SliceReader

def SHERLOCK : String :=
  "For the Doctor Watsons of this world, as opposed to the Sherlock\n" ++
  "Holmeses, success in the province of detective work must always\n" ++
  "be, to a very large extent, the result of luck. Sherlock Holmes\n" ++
  "can extract a clew from a wisp of straw or a flake of cigar ash;\n" ++
  "but Doctor Watson has to have it taken out for him and dusted,\n" ++
  "and exhibited clearly, with a label attached."

/-- A test's state: the reader and how many checks it has made (for their names). -/
structure St where
  name : String
  rdr : Rdr
  n : Nat := 0

abbrev T := StateT St TestM

def nextName : T String := do
  let s ← get
  set { s with n := s.n + 1 }
  return s!"{s.name} {s.n + 1}"

def chk (ok : Bool) (msg : String := "") : T Unit := do
  let name ← nextName
  check name ok msg

def chkEq [BEq α] [Repr α] (actual expected : α) : T Unit := do
  let name ← nextName
  checkEq name actual expected

/-- `rdr.fill()`. -/
def fill : T (Except String Bool) := do
  let s ← get
  let (r, rdr) := Id.run s.rdr.fill
  set { s with rdr }
  return r

/-- `assert!(rdr.fill().unwrap())`, or its negation. -/
def fillIs (expected : Bool) : T Unit := do
  match ← fill with
  | .ok b => chkEq b expected
  | .error e => chk false s!"fill failed: {e}"

def fillErr : T Unit := do
  let r ← fill
  chk (r matches .error _) "fill did not fail"

def bstr : T String := return String.fromUTF8! (← get).rdr.buffer
def bstrIs (expected : String) : T Unit := do chkEq (← bstr) expected
def consume (amt : Nat) : T Unit := modify fun s => { s with rdr := s.rdr.consume amt }
def consumeAll : T Unit := modify fun s => { s with rdr := s.rdr.consumeAll }
def absIs (n : Nat) : T Unit := do chkEq (← get).rdr.absoluteByteOffset n
def binIs (o : Option Nat) : T Unit := do chkEq (← get).rdr.binaryByteOffset o
def bufferEmpty : T Unit := do chk (← get).rdr.buffer.isEmpty "buffer not empty"

def runTest (name : String) (bytes : String) (config : LineBuffer.Config := {}) (body : T Unit) :
    TestM Unit := do
  let rdr := LineBufferReader.new { bytes := bytes.toUTF8 } config.build
  discard <| body.run { name, rdr }

def replaceStr (slice : String) (src replacement : Char) : String × Option Nat :=
  let (dst, r) := replaceBytes slice.toUTF8 src.toUInt8 replacement.toUInt8
  (String.fromUTF8! dst, r)

def replace : TestM Unit := do
  checkEq "replace 1" (replaceStr "" 'b' 'z') ("", none)
  checkEq "replace 2" (replaceStr "a" 'a' 'a') ("a", none)
  checkEq "replace 3" (replaceStr "a" 'b' 'z') ("a", none)
  checkEq "replace 4" (replaceStr "abc" 'b' 'z') ("azc", some 1)
  checkEq "replace 5" (replaceStr "abb" 'b' 'z') ("azz", some 1)
  checkEq "replace 6" (replaceStr "aba" 'a' 'z') ("zbz", some 0)
  checkEq "replace 7" (replaceStr "bbb" 'b' 'z') ("zzz", some 0)
  checkEq "replace 8" (replaceStr "bac" 'b' 'z') ("zac", some 0)

/-- Tests whose input reads to the end in one `fill` after the first. -/
def basics (name bytes : String) (first : String) : TestM Unit :=
  runTest name bytes {} do
    fillIs true; bstrIs first; consumeAll
    fillIs false; absIs bytes.utf8ByteSize; binIs none

/-- `replaceBytes` before P12.7, a plain byte loop: the reference for the `memchr` version. -/
def replaceBytesRef (bytes : ByteArray) (src replacement : UInt8) (start stop : Nat) :
    ByteArray × Option Nat := Id.run do
  if src == replacement then return (bytes, none)
  let mut bytes := bytes
  let mut first := none
  for i in [start:min stop bytes.size] do
    if bytes[i]! == src then
      bytes := bytes.set! i replacement
      if first.isNone then first := some (i - start)
  return (bytes, first)

/-- 10,000 fixed-seed comparisons with the plain loop (P12.7): runs of the byte, bytes at both
ends of the range, ranges past the end, `src == replacement`. -/
def replaceGenerated : TestM Unit := do
  let mut g : Rng := { state := 0x12E7 }
  for iter in [0:10000] do
    let (len, g1) := g.below 80; g := g1
    let (dense, g1) := g.below 4; g := g1
    let mut bytes := ByteArray.empty
    for _ in [0:len] do
      let (b, g1) := g.below (dense + 2); g := g1
      bytes := bytes.push b.toUInt8
    let (x, g1) := g.below (len + 3); g := g1
    let (y, g1) := g.below (len + 3); g := g1
    let (src, g1) := g.below 3; g := g1
    let (rep, g1) := g.below 3; g := g1
    let (start, stop) := (min x y, max x y)
    checkEq s!"replace #{iter} {bytes.toList} {src}->{rep} [{start},{stop})"
      ((fun (b, r) => (b.toList, r)) (replaceBytes bytes src.toUInt8 rep.toUInt8 start stop))
      ((fun (b, r) => (b.toList, r)) (replaceBytesRef bytes src.toUInt8 rep.toUInt8 start stop))

def bufferBasics1 : TestM Unit :=
  let bytes := "homer\nlisa\nmaggie"
  runTest "buffer_basics1" bytes {} do
    bufferEmpty
    fillIs true; bstrIs "homer\nlisa\n"; absIs 0
    consume 5; absIs 5
    consumeAll; absIs 11
    fillIs true; bstrIs "maggie"; consumeAll
    fillIs false; absIs bytes.utf8ByteSize; binIs none

def bufferEmpty' : TestM Unit :=
  runTest "buffer_empty" "" {} do
    fillIs false; absIs 0; binIs none

def bufferZeroCapacity : TestM Unit :=
  let bytes := "homer\nlisa\nmaggie"
  runTest "buffer_zero_capacity" bytes { capacity := 0 } do
    for _ in [0:bytes.length + 2] do
      match ← fill with
      | .ok true => consumeAll
      | .ok false => break
      | .error e => chk false s!"fill failed: {e}"; break
    absIs bytes.utf8ByteSize; binIs none

def bufferSmallCapacity : TestM Unit :=
  let bytes := "homer\nlisa\nmaggie"
  runTest "buffer_small_capacity" bytes { capacity := 1 } do
    let mut got := ""
    for _ in [0:bytes.length + 2] do
      match ← fill with
      | .ok true => got := got ++ (← bstr); consumeAll
      | .ok false => break
      | .error e => chk false s!"fill failed: {e}"; break
    chkEq got bytes
    absIs bytes.utf8ByteSize; binIs none

def bufferLimitedCapacity1 : TestM Unit :=
  runTest "buffer_limited_capacity1" "homer\nlisa\nmaggie"
      { capacity := 1, bufferAlloc := .error 5 } do
    fillIs true; bstrIs "homer\n"; consumeAll
    fillIs true; bstrIs "lisa\n"; consumeAll
    -- Room for maggie but not one more byte, so whether this is the end is unknown.
    fillErr
    bstrIs "m"; consumeAll
    fillIs true; bstrIs "aggie"; consumeAll
    fillIs false

def bufferLimitedCapacity2 : TestM Unit :=
  runTest "buffer_limited_capacity2" "homer\nlisa\nmaggie"
      { capacity := 1, bufferAlloc := .error 6 } do
    fillIs true; bstrIs "homer\n"; consumeAll
    fillIs true; bstrIs "lisa\n"; consumeAll
    fillIs true; bstrIs "maggie"; consumeAll
    fillIs false

def bufferLimitedCapacity3 : TestM Unit :=
  runTest "buffer_limited_capacity3" "homer\nlisa\nmaggie"
      { capacity := 1, bufferAlloc := .error 0 } do
    fillErr; bstrIs ""

def bufferBinaryNone : TestM Unit :=
  let bytes := "homer\nli\x00sa\nmaggie\n"
  runTest "buffer_binary_none" bytes {} do
    bufferEmpty
    fillIs true; bstrIs "homer\nli\x00sa\nmaggie\n"; consumeAll
    fillIs false; absIs bytes.utf8ByteSize; binIs none

def quit0 : LineBuffer.Config := { binary := .quit 0 }
def convert0 : LineBuffer.Config := { binary := .convert 0 }

def bufferBinaryQuit1 : TestM Unit :=
  runTest "buffer_binary_quit1" "homer\nli\x00sa\nmaggie\n" quit0 do
    bufferEmpty
    fillIs true; bstrIs "homer\nli"; consumeAll
    fillIs false; absIs 8; binIs (some 8)

def bufferBinaryQuit2 : TestM Unit :=
  runTest "buffer_binary_quit2" "\x00homer\nlisa\nmaggie\n" quit0 do
    fillIs false; bstrIs ""; absIs 0; binIs (some 0)

def bufferBinaryQuit3 : TestM Unit :=
  let bytes := "homer\nlisa\nmaggie\n\x00"
  runTest "buffer_binary_quit3" bytes quit0 do
    bufferEmpty
    fillIs true; bstrIs "homer\nlisa\nmaggie\n"; consumeAll
    fillIs false; absIs (bytes.utf8ByteSize - 1); binIs (some (bytes.utf8ByteSize - 1))

def bufferBinaryQuit4 : TestM Unit :=
  let bytes := "homer\nlisa\nmaggie\x00\n"
  runTest "buffer_binary_quit4" bytes quit0 do
    bufferEmpty
    fillIs true; bstrIs "homer\nlisa\nmaggie"; consumeAll
    fillIs false; absIs (bytes.utf8ByteSize - 2); binIs (some (bytes.utf8ByteSize - 2))

def bufferBinaryQuit5 : TestM Unit :=
  runTest "buffer_binary_quit5" SHERLOCK { binary := .quit 'u'.toUInt8 } do
    bufferEmpty
    fillIs true
    bstrIs "For the Doctor Watsons of this world, as opposed to the Sherlock\nHolmeses, s"
    consumeAll
    fillIs false; absIs 76; binIs (some 76)
    chkEq SHERLOCK.toUTF8[76]! 'u'.toUInt8

def bufferBinaryConvert1 : TestM Unit :=
  let bytes := "homer\nli\x00sa\nmaggie\n"
  runTest "buffer_binary_convert1" bytes convert0 do
    bufferEmpty
    fillIs true; bstrIs "homer\nli\nsa\nmaggie\n"; consumeAll
    fillIs false; absIs bytes.utf8ByteSize; binIs (some 8)

def bufferBinaryConvert2 : TestM Unit :=
  let bytes := "\x00homer\nlisa\nmaggie\n"
  runTest "buffer_binary_convert2" bytes convert0 do
    bufferEmpty
    fillIs true; bstrIs "\nhomer\nlisa\nmaggie\n"; consumeAll
    fillIs false; absIs bytes.utf8ByteSize; binIs (some 0)

def bufferBinaryConvert3 : TestM Unit :=
  let bytes := "homer\nlisa\nmaggie\n\x00"
  runTest "buffer_binary_convert3" bytes convert0 do
    bufferEmpty
    fillIs true; bstrIs "homer\nlisa\nmaggie\n\n"; consumeAll
    fillIs false; absIs bytes.utf8ByteSize; binIs (some (bytes.utf8ByteSize - 1))

def bufferBinaryConvert4 : TestM Unit :=
  let bytes := "homer\nlisa\nmaggie\x00\n"
  runTest "buffer_binary_convert4" bytes convert0 do
    bufferEmpty
    fillIs true; bstrIs "homer\nlisa\nmaggie\n\n"; consumeAll
    fillIs false; absIs bytes.utf8ByteSize; binIs (some (bytes.utf8ByteSize - 2))

/-! Extra checks, not in Rust: paths the Rust tests do not reach. -/

/-- After a quit, `fill` reads no more, even when the reader has more input. -/
def extraQuitStopsReading : TestM Unit :=
  runTest "extra_quit_stops_reading" "ab\x00c\n" { capacity := 1, binary := .quit 0 } do
    fillIs true; bstrIs "ab"; consumeAll
    fillIs false; binIs (some 2)

/-- Convert records the first binary offset only, also across reads. -/
def extraConvertFirstOffset : TestM Unit :=
  runTest "extra_convert_first_offset" "a\x00b\x00\n" { capacity := 1, binary := .convert 0 } do
    fillIs true; bstrIs "a\n"; consumeAll
    fillIs true; bstrIs "b\n\n"; binIs (some 1)

def run : TestM Unit := do
  replace
  replaceGenerated
  bufferBasics1
  basics "buffer_basics2" "homer\nlisa\nmaggie\n" "homer\nlisa\nmaggie\n"
  basics "buffer_basics3" "\n" "\n"
  basics "buffer_basics4" "\n\n" "\n\n"
  bufferEmpty'
  bufferZeroCapacity
  bufferSmallCapacity
  bufferLimitedCapacity1
  bufferLimitedCapacity2
  bufferLimitedCapacity3
  bufferBinaryNone
  bufferBinaryQuit1
  bufferBinaryQuit2
  bufferBinaryQuit3
  bufferBinaryQuit4
  bufferBinaryQuit5
  bufferBinaryConvert1
  bufferBinaryConvert2
  bufferBinaryConvert3
  bufferBinaryConvert4
  extraQuitStopsReading
  extraConvertFirstOffset

end Tests.SearcherLineBuffer
