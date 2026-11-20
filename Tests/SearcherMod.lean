import Leangrep.Searcher.IO
import Tests.SearcherUtil
import Tests.Os

/-!
Suite `searcher-mod`: the tests of `ripgrep/crates/searcher/src/searcher/mod.rs`, extra checks
on BOM stripping through the reader, searches of a temporary file through
`Searcher/IO.lean` (P5.7), and the line buffer kept between searches and the `Stdin` reader
(P10R.3). The expected values of the last two follow from `line_buffer.rs`, `glue.rs` and
`BufReader::read`; `testdata/diff/core-binary.sh` checks the same against rg.

`uft8_bom_sniffing` keeps Rust's spelling. Only its UTF-8 part exists in Rust; UTF-16 is
P11.14.
-/
namespace Tests.SearcherMod
open Tests
open Tests.SearcherUtil
open Leangrep
open Leangrep.Searcher
open Leangrep.Matcher (LineTerminator)

/-- A reader that returns one byte per read, to exercise `BomReader`'s peeking. -/
structure ByteReader where
  bytes : ByteArray
  pos : Nat := 0

instance : Reader ByteReader Id where
  read r _ :=
    let stop := min r.bytes.size (r.pos + 1)
    .ok (r.bytes.extract r.pos stop, { r with pos := stop })

/-- The sink's text, or the error with `error: ` in front. -/
def output (r : Except SinkError KitchenSink) : String :=
  match r with
  | .ok sink => sink.asString
  | .error e => s!"error: {e}"

def run : TestM Unit := do
  -- config_error_heap_limit
  let r := ({ heapLimit := some 0 } : Config).build.searchSlice (RegexMatcher.new "")
    ByteArray.empty KitchenSink.new (m := Id)
  check "config_error_heap_limit" (r matches .error _)
  -- config_error_line_terminator
  let matcher := (RegexMatcher.new "").setLineTerm (some (LineTerminator.byte 'z'.toUInt8))
  let r := Searcher.new.searchSlice matcher ByteArray.empty KitchenSink.new (m := Id)
  check "config_error_line_terminator" (r matches .error _)
  -- uft8_bom_sniffing
  let haystack : ByteArray := ⟨#[0xef, 0xbb, 0xbf, 0x66, 0x6f, 0x6f]⟩
  let foo := RegexMatcher.new "foo"
  checkEq "uft8_bom_sniffing"
    (output (Searcher.new.searchSlice foo haystack KitchenSink.new (m := Id)))
    ("1:0:foo\nbyte count:3\n")

  -- BOM stripping through the reader, also when the BOM arrives one byte per read.
  checkEq "bom reader"
    (output (Searcher.new.searchReader foo ({ bytes := haystack } : SliceReader)
      KitchenSink.new (m := Id)))
    ("1:0:foo\nbyte count:3\n")
  checkEq "bom byte reader"
    (output (Searcher.new.searchReader foo ({ bytes := haystack } : ByteReader)
      KitchenSink.new (m := Id)))
    ("1:0:foo\nbyte count:3\n")
  checkEq "bom sniffing off"
    (output (({ bomSniffing := false } : Config).build.searchSlice foo haystack
      KitchenSink.new (m := Id)))
    ("1:0:\uFEFFfoo\nbyte count:6\n")
  checkEq "short input without bom"
    (output (Searcher.new.searchReader (RegexMatcher.new "o") ({ bytes := "o".toUTF8 } : ByteReader)
      KitchenSink.new (m := Id)))
    ("1:0:o\nbyte count:1\n")

  -- A search stopped by the match limit counts the bytes up to the end of the last line
  -- searched (`ReadByLine::consume_remaining`), like the slice strategy. BOM sniffing is off
  -- so the reader's first read is not cut at 3 bytes and the search stops in the first buffer.
  let limited := ({ maxMatches := some 1, lineNumber := false, bomSniffing := false } : Config).build
  let exp := "0:a\n\nbyte count:2\n"
  checkEq "max matches reader" (output (limited.searchReader (RegexMatcher.new "a")
    ({ bytes := "a\nb\na\n".toUTF8 } : SliceReader) KitchenSink.new (m := Id))) exp
  checkEq "max matches slice" (output (limited.searchSlice (RegexMatcher.new "a")
    "a\nb\na\n".toUTF8 KitchenSink.new (m := Id))) exp

  -- Searching a temporary file through `Searcher/IO.lean`.
  let (h, path) ← IO.FS.createTempFile
  h.putStr (SHERLOCK)
  h.flush
  let sherlock := RegexMatcher.new "Sherlock"
  let exp := "1:0:For the Doctor Watsons of this world, as opposed to the Sherlock\n" ++
    "3:129:be, to a very large extent, the result of luck. Sherlock Holmes\n" ++
    "\nbyte count:366\n"
  let lb := Searcher.new.config.lineBuffer
  let sink (r : Except SinkError (KitchenSink × LineBuffer)) := r.map (·.1)
  checkEq "io searchPath"
    (output (sink (← Searcher.new.searchPath sherlock path KitchenSink.new lb))) exp
  let file ← IO.FS.Handle.mk path .read
  checkEq "io searchFile"
    (output (sink (← Searcher.new.searchFile sherlock file KitchenSink.new lb))) exp
  IO.FS.removeFile path
  let r ← Searcher.new.searchPath sherlock path KitchenSink.new lb
  check "io searchPath missing file" (r matches .error _)

  -- P11.15c: a path that is not UTF-8 (an OS string), and one with U+10FFFF in it, are opened
  -- through `Os.IO.openRead` (`Tests/Os.lean`'s fixture holds `foo` and `astral`).
  Tests.Os.withFixture fun dir => do
    let foo := RegexMatcher.new "foo"
    let astral := RegexMatcher.new "astral"
    for (what, name, m, exp) in [("foo\\xffbar", Tests.Os.nameFoo, foo, "1:0:foo\n\nbyte count:4\n"),
        ("U+10FFFF", Tests.Os.nameAstral, astral, "1:0:astral\n\nbyte count:7\n"),
        ("in d\\x80", Tests.Os.nameD ++ "/in", RegexMatcher.new "inner", "1:0:inner\n\nbyte count:6\n")] do
      checkEq s!"io searchPath {what}"
        (output (sink (← Searcher.new.searchPath m (Tests.Os.at_ dir name) KitchenSink.new lb))) exp
    let r ← Searcher.new.searchPath foo (Tests.Os.at_ dir Tests.Os.nameMissing)
      KitchenSink.new lb
    check "io searchPath missing file (escaped)" (r matches .error _)

  -- The line buffer is kept between searches (P10R.3). A line of 70000 bytes grows it from
  -- 64 KiB to three times that (`ensure_capacity` adds twice the length), and it stays so.
  let quit := ({ binary := .quit 0, lineNumber := false } : Config).build
  let needle := RegexMatcher.new "needle"
  let long := ("".pushn 'x' 70000 ++ "\n").toUTF8
  let bin := ("needle\n" ++ String.join (List.replicate 40000 "y\n") ++ "\x00\n").toUTF8
  let search (haystack : ByteArray) (lb : LineBuffer) :=
    quit.searchReaderWith needle ({ bytes := haystack } : SliceReader) KitchenSink.new lb (m := Id)
  let grown ← match search long quit.config.lineBuffer with
    | .ok (sink, lb) =>
      checkEq "kept line buffer: long line" sink.asString "\nbyte count:70001\n"
      pure lb
    | .error e =>
      check "kept line buffer: long line" false e
      pure quit.config.lineBuffer
  checkEq "kept line buffer: grown" grown.buf.size (3 * DEFAULT_BUFFER_CAPACITY)
  -- The grown buffer takes the whole next input in one fill, NUL included, so the search
  -- quits before its first line. A new buffer reads 64 KiB, and the match is reported.
  checkEq "kept line buffer: binary in the first fill" (output (sink (search bin grown)))
    "\nbyte count:0\nbinary offset:80007\n"
  checkEq "new line buffer: match before the binary data"
    (output (quit.searchReader needle ({ bytes := bin } : SliceReader) KitchenSink.new (m := Id)))
    "0:needle\n\nbyte count:65535\nbinary offset:80007\n"

  -- `Stdin` (P10R.3): `BufReader::read` with a capacity of 8 KiB. A small read fills the
  -- buffer, later reads drain it, and a read of at least the capacity on an empty buffer goes
  -- to the stream.
  let data : ByteArray := ⟨(Array.range 20000).map (·.toUInt8)⟩
  let old ← IO.setStdin (IO.FS.Stream.ofBuffer (← IO.mkRef { data }))
  let mut got : Array ByteArray := #[]
  for n in [3, 65533, 100, 65536, 65536, 10] do
    match ← (Reader.read Stdin.mk n : IO _) with
    | .ok (bytes, _) => got := got.push bytes
    | .error e => check "stdin read" false e
  discard <| IO.setStdin old
  checkEq "stdin read sizes" (got.map (·.size)) #[3, 8189, 100, 8092, 3616, 0]
  check "stdin read bytes" (got.foldl (· ++ ·) .empty == data)

end Tests.SearcherMod
