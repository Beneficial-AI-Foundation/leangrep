import Leangrep.Searcher.IO
import Tests.SearcherUtil

/-!
Suite `searcher-mod`: the tests of `ripgrep/crates/searcher/src/searcher/mod.rs`, extra checks
on BOM stripping through the reader, and searches of a temporary file through
`Searcher/IO.lean` (P5.7).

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
  checkEq "io searchPath" (output (← Searcher.new.searchPath sherlock path KitchenSink.new))
    exp
  let file ← IO.FS.Handle.mk path .read
  checkEq "io searchFile" (output (← Searcher.new.searchFile sherlock file KitchenSink.new))
    exp
  IO.FS.removeFile path
  let r ← Searcher.new.searchPath sherlock path KitchenSink.new
  check "io searchPath missing file" (r matches .error _)

end Tests.SearcherMod
