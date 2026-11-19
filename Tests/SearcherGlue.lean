import Leangrep.Searcher
import Leangrep.GrepRegex
import Tests.SearcherUtil

/-!
Suite `searcher-glue`: the tests of `ripgrep/crates/searcher/src/searcher/glue.rs`, run through
`SearcherTester` with the reader strategy (`searchReader`, P5.7) and the slice strategy
(`searchSlice`). The multi-line configurations of each test, and the multi-line tests
`multi_line_overlap1`, `multi_line_overlap2` and `big_error_multi_line`, are skips until the
`MultiLine` strategy exists (P11.6). The context and passthru tests (P5.4) were transcribed
from `glue.rs` by a script; each configuration of a Rust test is named after the comment
above it. Not ported: `scratch`, which prints its matches and asserts nothing.
-/
namespace Tests.SearcherGlue
open Tests
open Tests.SearcherUtil
open Leangrep
open Leangrep.Searcher

/-- `searchReader` over the haystack's bytes, for configurations that do not need the
multi-line strategy. -/
def readerStrategy : Strategy where
  name := "reader"
  slice := false
  search searcher matcher haystack sink :=
    searcher.searchReader matcher ({ bytes := haystack } : SliceReader) sink (m := Id)
  handles searcher matcher := !searcher.multiLineWithMatcher matcher

/-- `searchSlice`, for configurations that do not need the multi-line strategy. -/
def sliceStrategy : Strategy where
  name := "slice"
  slice := true
  search searcher matcher haystack sink := searcher.searchSlice matcher haystack sink (m := Id)
  handles searcher matcher := !searcher.multiLineWithMatcher matcher

/-- Rust's order: each configuration through the reader, then the slice. -/
def strategies : List Strategy := [readerStrategy, sliceStrategy]

/-- Rust's `sinks::UTF8` with a closure that records a match. -/
structure MatchedSink where
  matched : Bool := false

instance [Monad n] : Sink MatchedSink n where
  matched _ _ _ := pure (.ok (true, { matched := true }))

/-- `CODE` of the `glue.rs` tests. -/
def CODE : String := "\
extern crate snap;

use std::io;

fn main() {
    let stdin = io::stdin();
    let stdout = io::stdout();

    // Wrap the stdin reader in a Snappy reader.
    let mut rdr = snap::Reader::new(stdin.lock());
    let mut wtr = stdout.lock();
    io::copy(&mut rdr, &mut wtr).expect(\"I/O operation failed\");
}
"

def run : TestM Unit := do
  let t (h p : String) : SearcherTester := SearcherTester.new h p
  let basic1Exp :=
    "0:For the Doctor Watsons of this world, as opposed to the Sherlock\n" ++
    "129:be, to a very large extent, the result of luck. Sherlock Holmes\n" ++
    "\nbyte count:366\n"
  { t SHERLOCK "Sherlock" with lineNumber := false, expectedNoLineNumber := basic1Exp }.test
    "basic1" strategies
  { t SHERLOCK "NADA" with lineNumber := false, expectedNoLineNumber := "\nbyte count:366\n" }.test
    "basic2" strategies
  { t SHERLOCK "a" with lineNumber := false, expectedNoLineNumber :=
    "0:For the Doctor Watsons of this world, as opposed to the Sherlock\n" ++
    "65:Holmeses, success in the province of detective work must always\n" ++
    "129:be, to a very large extent, the result of luck. Sherlock Holmes\n" ++
    "193:can extract a clew from a wisp of straw or a flake of cigar ash;\n" ++
    "258:but Doctor Watson has to have it taken out for him and dusted,\n" ++
    "321:and exhibited clearly, with a label attached.\nbyte count:366\n" }.test
    "basic3" strategies
  let haystack4 := "a\nb\n\nc\n\n\nd\n"
  let exp4 := s!"0:a\n\nbyte count:{haystack4.utf8ByteSize}\n"
  { t haystack4 "a" with lineNumber := false, expectedNoLineNumber := exp4 }.test
    "basic4" strategies
  let invertExp :=
    "65:Holmeses, success in the province of detective work must always\n" ++
    "193:can extract a clew from a wisp of straw or a flake of cigar ash;\n" ++
    "258:but Doctor Watson has to have it taken out for him and dusted,\n" ++
    "321:and exhibited clearly, with a label attached.\nbyte count:366\n"
  let inv := { t SHERLOCK "Sherlock" with lineNumber := false, invertMatch := true }
  { inv with expectedNoLineNumber := invertExp }.test "invert1" strategies
  { t SHERLOCK "Sherlock" with expectedNoLineNumber := basic1Exp, expectedWithLineNumber :=
    "1:0:For the Doctor Watsons of this world, as opposed to the Sherlock\n" ++
    "3:129:be, to a very large extent, the result of luck. Sherlock Holmes\n" ++
    "\nbyte count:366\n" }.test "line_number1" strategies
  { inv with lineNumber := true, expectedNoLineNumber := invertExp, expectedWithLineNumber :=
    "2:65:Holmeses, success in the province of detective work must always\n" ++
    "4:193:can extract a clew from a wisp of straw or a flake of cigar ash;\n" ++
    "5:258:but Doctor Watson has to have it taken out for him and dusted,\n" ++
    "6:321:and exhibited clearly, with a label attached.\nbyte count:366\n" }.test
    "line_number_invert1" strategies
  let both (h exp expLine : String) : SearcherTester :=
    { t h "^$" with expectedNoLineNumber := exp, expectedWithLineNumber := expLine }
  (both "" "\nbyte count:0\n" "\nbyte count:0\n").test "empty_line1" strategies
  (both "\n" "0:\n\nbyte count:1\n" "1:0:\n\nbyte count:1\n").test "empty_line2" strategies
  (both "\n\n" "0:\n1:\n\nbyte count:2\n" "1:0:\n2:1:\n\nbyte count:2\n").test
    "empty_line3" strategies
  let h4 := "a\nb\n\nc\n\n\nd\n"
  (both h4 s!"4:\n7:\n8:\n\nbyte count:{h4.utf8ByteSize}\n"
    s!"3:4:\n5:7:\n6:8:\n\nbyte count:{h4.utf8ByteSize}\n").test "empty_line4" strategies
  let h5 := "a\nb\n\nc\n\n\nd"
  (both h5 s!"4:\n7:\n8:\n\nbyte count:{h5.utf8ByteSize}\n"
    s!"3:4:\n5:7:\n6:8:\n\nbyte count:{h5.utf8ByteSize}\n").test "empty_line5" strategies
  let h6 := "a\nb\n\nc\n\n\nd\n\n"
  (both h6 s!"4:\n7:\n8:\n11:\n\nbyte count:{h6.utf8ByteSize}\n"
    s!"3:4:\n5:7:\n6:8:\n8:11:\n\nbyte count:{h6.utf8ByteSize}\n").test "empty_line6" strategies
  -- More lines than the buffer's capacity.
  let big := "a\n" ++ String.join (List.replicate (4 * (DEFAULT_BUFFER_CAPACITY + 7)) "zzz\n") ++ "a\n"
  let expBig := s!"0:a\n1048690:a\n\nbyte count:{big.utf8ByteSize}\n"
  { t big "a" with lineNumber := false, expectedNoLineNumber := expBig }.test "big1" strategies
  -- `big_error_one_line`: a heap limit one byte short of the longest line.
  let r := (({ heapLimit := some 3 } : Config).build.searchReader (RegexMatcher.new "a")
    ({ bytes := big.toUTF8 } : SliceReader) KitchenSink.new (m := Id))
  check "big_error_one_line" (r matches .error _)
  -- `multi_line_overlap1`, `multi_line_overlap2`, `big_error_multi_line`: P11.6.
  skip 3

  -- Binary detection (P5.5).
  { t "\x00a" "a" with
    binary := .quit 0, lineNumber := false,
    expectedNoLineNumber := "\nbyte count:0\nbinary offset:0\n" }.test "binary1" strategies
  { t "a\x00" "a" with
    binary := .quit 0, lineNumber := false,
    expectedNoLineNumber := "\nbyte count:0\nbinary offset:1\n" }.test "binary2" strategies
  let zzz := String.join (List.replicate DEFAULT_BUFFER_CAPACITY "zzz\n")
  -- The reader strategy checks each whole buffer for binary data before searching it; the
  -- slice strategy checks only the first chunk, then only matches.
  { t ("a\n" ++ zzz ++ "a\nzzz\na\x00a\nzzz\na\n") "a" with
    binary := .quit 0, lineNumber := false, autoHeapLimit := false,
    expectedNoLineNumber := "0:a\n\nbyte count:262146\nbinary offset:262153\n",
    expectedSliceNoLineNumber := "0:a\n262146:a\n\nbyte count:262153\nbinary offset:262153\n"
    }.test "binary3" strategies
  -- `b\x00b` is no match, so the slice strategy finds the binary data one line later.
  { t ("a\n" ++ zzz ++ "a\nb\x00b\na\x00a\na\n") "a" with
    binary := .quit 0, lineNumber := false, autoHeapLimit := false,
    expectedNoLineNumber := "0:a\n\nbyte count:262146\nbinary offset:262149\n",
    expectedSliceNoLineNumber := "0:a\n262146:a\n\nbyte count:262153\nbinary offset:262153\n"
    }.test "binary4" strategies

  -- Context and passthru (P5.4), generated from the Rust tests; each Rust test runs
  -- several configurations, named after the comment above each one.
  -- passthru_sherlock1
  { t SHERLOCK "Sherlock" with
    passthru := true,
    lineNumber := false,
    expectedNoLineNumber := "\
0:For the Doctor Watsons of this world, as opposed to the Sherlock
65-Holmeses, success in the province of detective work must always
129:be, to a very large extent, the result of luck. Sherlock Holmes
193-can extract a clew from a wisp of straw or a flake of cigar ash;
258-but Doctor Watson has to have it taken out for him and dusted,
321-and exhibited clearly, with a label attached.
byte count:366
" }.test
    "passthru_sherlock1 (all)" strategies
  -- passthru_sherlock_invert1
  { t SHERLOCK "Sherlock" with
    passthru := true,
    lineNumber := false,
    invertMatch := true,
    expectedNoLineNumber := "\
0-For the Doctor Watsons of this world, as opposed to the Sherlock
65:Holmeses, success in the province of detective work must always
129-be, to a very large extent, the result of luck. Sherlock Holmes
193:can extract a clew from a wisp of straw or a flake of cigar ash;
258:but Doctor Watson has to have it taken out for him and dusted,
321:and exhibited clearly, with a label attached.
byte count:366
" }.test
    "passthru_sherlock_invert1 (all)" strategies
  -- context_sherlock1
  { t SHERLOCK "Sherlock" with
    afterContext := 1,
    beforeContext := 1,
    lineNumber := true,
    expectedNoLineNumber := "\
0:For the Doctor Watsons of this world, as opposed to the Sherlock
65-Holmeses, success in the province of detective work must always
129:be, to a very large extent, the result of luck. Sherlock Holmes
193-can extract a clew from a wisp of straw or a flake of cigar ash;

byte count:366
",
    expectedWithLineNumber := "\
1:0:For the Doctor Watsons of this world, as opposed to the Sherlock
2-65-Holmeses, success in the province of detective work must always
3:129:be, to a very large extent, the result of luck. Sherlock Holmes
4-193-can extract a clew from a wisp of straw or a flake of cigar ash;

byte count:366
" }.test
    "context_sherlock1 (before and after + line numbers)" strategies
  { t SHERLOCK "Sherlock" with
    afterContext := 1,
    lineNumber := false,
    expectedNoLineNumber := "\
0:For the Doctor Watsons of this world, as opposed to the Sherlock
65-Holmeses, success in the province of detective work must always
129:be, to a very large extent, the result of luck. Sherlock Holmes
193-can extract a clew from a wisp of straw or a flake of cigar ash;

byte count:366
" }.test
    "context_sherlock1 (after)" strategies
  { t SHERLOCK "Sherlock" with
    beforeContext := 1,
    lineNumber := false,
    expectedNoLineNumber := "\
0:For the Doctor Watsons of this world, as opposed to the Sherlock
65-Holmeses, success in the province of detective work must always
129:be, to a very large extent, the result of luck. Sherlock Holmes

byte count:366
" }.test
    "context_sherlock1 (before)" strategies
  -- context_sherlock_invert1
  { t SHERLOCK "Sherlock" with
    afterContext := 1,
    beforeContext := 1,
    lineNumber := true,
    invertMatch := true,
    expectedNoLineNumber := "\
0-For the Doctor Watsons of this world, as opposed to the Sherlock
65:Holmeses, success in the province of detective work must always
129-be, to a very large extent, the result of luck. Sherlock Holmes
193:can extract a clew from a wisp of straw or a flake of cigar ash;
258:but Doctor Watson has to have it taken out for him and dusted,
321:and exhibited clearly, with a label attached.
byte count:366
",
    expectedWithLineNumber := "\
1-0-For the Doctor Watsons of this world, as opposed to the Sherlock
2:65:Holmeses, success in the province of detective work must always
3-129-be, to a very large extent, the result of luck. Sherlock Holmes
4:193:can extract a clew from a wisp of straw or a flake of cigar ash;
5:258:but Doctor Watson has to have it taken out for him and dusted,
6:321:and exhibited clearly, with a label attached.
byte count:366
" }.test
    "context_sherlock_invert1 (before and after + line numbers)" strategies
  { t SHERLOCK "Sherlock" with
    beforeContext := 1,
    lineNumber := false,
    invertMatch := true,
    expectedNoLineNumber := "\
0-For the Doctor Watsons of this world, as opposed to the Sherlock
65:Holmeses, success in the province of detective work must always
129-be, to a very large extent, the result of luck. Sherlock Holmes
193:can extract a clew from a wisp of straw or a flake of cigar ash;
258:but Doctor Watson has to have it taken out for him and dusted,
321:and exhibited clearly, with a label attached.
byte count:366
" }.test
    "context_sherlock_invert1 (before)" strategies
  { t SHERLOCK "Sherlock" with
    afterContext := 1,
    lineNumber := false,
    invertMatch := true,
    expectedNoLineNumber := "\
65:Holmeses, success in the province of detective work must always
129-be, to a very large extent, the result of luck. Sherlock Holmes
193:can extract a clew from a wisp of straw or a flake of cigar ash;
258:but Doctor Watson has to have it taken out for him and dusted,
321:and exhibited clearly, with a label attached.
byte count:366
" }.test
    "context_sherlock_invert1 (after)" strategies
  -- context_sherlock2
  { t SHERLOCK " a " with
    afterContext := 1,
    beforeContext := 1,
    lineNumber := true,
    expectedNoLineNumber := "\
65-Holmeses, success in the province of detective work must always
129:be, to a very large extent, the result of luck. Sherlock Holmes
193:can extract a clew from a wisp of straw or a flake of cigar ash;
258-but Doctor Watson has to have it taken out for him and dusted,
321:and exhibited clearly, with a label attached.
byte count:366
",
    expectedWithLineNumber := "\
2-65-Holmeses, success in the province of detective work must always
3:129:be, to a very large extent, the result of luck. Sherlock Holmes
4:193:can extract a clew from a wisp of straw or a flake of cigar ash;
5-258-but Doctor Watson has to have it taken out for him and dusted,
6:321:and exhibited clearly, with a label attached.
byte count:366
" }.test
    "context_sherlock2 (before + after + line numbers)" strategies
  { t SHERLOCK " a " with
    beforeContext := 1,
    lineNumber := false,
    expectedNoLineNumber := "\
65-Holmeses, success in the province of detective work must always
129:be, to a very large extent, the result of luck. Sherlock Holmes
193:can extract a clew from a wisp of straw or a flake of cigar ash;
258-but Doctor Watson has to have it taken out for him and dusted,
321:and exhibited clearly, with a label attached.
byte count:366
" }.test
    "context_sherlock2 (before)" strategies
  { t SHERLOCK " a " with
    afterContext := 1,
    lineNumber := false,
    expectedNoLineNumber := "\
129:be, to a very large extent, the result of luck. Sherlock Holmes
193:can extract a clew from a wisp of straw or a flake of cigar ash;
258-but Doctor Watson has to have it taken out for him and dusted,
321:and exhibited clearly, with a label attached.
byte count:366
" }.test
    "context_sherlock2 (after)" strategies
  -- context_sherlock_invert2
  { t SHERLOCK " a " with
    afterContext := 1,
    beforeContext := 1,
    lineNumber := true,
    invertMatch := true,
    expectedNoLineNumber := "\
0:For the Doctor Watsons of this world, as opposed to the Sherlock
65:Holmeses, success in the province of detective work must always
129-be, to a very large extent, the result of luck. Sherlock Holmes
193-can extract a clew from a wisp of straw or a flake of cigar ash;
258:but Doctor Watson has to have it taken out for him and dusted,
321-and exhibited clearly, with a label attached.
byte count:366
",
    expectedWithLineNumber := "\
1:0:For the Doctor Watsons of this world, as opposed to the Sherlock
2:65:Holmeses, success in the province of detective work must always
3-129-be, to a very large extent, the result of luck. Sherlock Holmes
4-193-can extract a clew from a wisp of straw or a flake of cigar ash;
5:258:but Doctor Watson has to have it taken out for him and dusted,
6-321-and exhibited clearly, with a label attached.
byte count:366
" }.test
    "context_sherlock_invert2 (before + after + line numbers)" strategies
  { t SHERLOCK " a " with
    beforeContext := 1,
    lineNumber := false,
    invertMatch := true,
    expectedNoLineNumber := "\
0:For the Doctor Watsons of this world, as opposed to the Sherlock
65:Holmeses, success in the province of detective work must always
--
193-can extract a clew from a wisp of straw or a flake of cigar ash;
258:but Doctor Watson has to have it taken out for him and dusted,

byte count:366
" }.test
    "context_sherlock_invert2 (before)" strategies
  { t SHERLOCK " a " with
    afterContext := 1,
    lineNumber := false,
    invertMatch := true,
    expectedNoLineNumber := "\
0:For the Doctor Watsons of this world, as opposed to the Sherlock
65:Holmeses, success in the province of detective work must always
129-be, to a very large extent, the result of luck. Sherlock Holmes
--
258:but Doctor Watson has to have it taken out for him and dusted,
321-and exhibited clearly, with a label attached.
byte count:366
" }.test
    "context_sherlock_invert2 (after)" strategies
  -- context_sherlock3
  { t SHERLOCK "Sherlock" with
    afterContext := 2,
    beforeContext := 2,
    lineNumber := true,
    expectedNoLineNumber := "\
0:For the Doctor Watsons of this world, as opposed to the Sherlock
65-Holmeses, success in the province of detective work must always
129:be, to a very large extent, the result of luck. Sherlock Holmes
193-can extract a clew from a wisp of straw or a flake of cigar ash;
258-but Doctor Watson has to have it taken out for him and dusted,

byte count:366
",
    expectedWithLineNumber := "\
1:0:For the Doctor Watsons of this world, as opposed to the Sherlock
2-65-Holmeses, success in the province of detective work must always
3:129:be, to a very large extent, the result of luck. Sherlock Holmes
4-193-can extract a clew from a wisp of straw or a flake of cigar ash;
5-258-but Doctor Watson has to have it taken out for him and dusted,

byte count:366
" }.test
    "context_sherlock3 (before and after + line numbers)" strategies
  { t SHERLOCK "Sherlock" with
    afterContext := 2,
    lineNumber := false,
    expectedNoLineNumber := "\
0:For the Doctor Watsons of this world, as opposed to the Sherlock
65-Holmeses, success in the province of detective work must always
129:be, to a very large extent, the result of luck. Sherlock Holmes
193-can extract a clew from a wisp of straw or a flake of cigar ash;
258-but Doctor Watson has to have it taken out for him and dusted,

byte count:366
" }.test
    "context_sherlock3 (after)" strategies
  { t SHERLOCK "Sherlock" with
    beforeContext := 2,
    lineNumber := false,
    expectedNoLineNumber := "\
0:For the Doctor Watsons of this world, as opposed to the Sherlock
65-Holmeses, success in the province of detective work must always
129:be, to a very large extent, the result of luck. Sherlock Holmes

byte count:366
" }.test
    "context_sherlock3 (before)" strategies
  -- context_sherlock4
  { t SHERLOCK "dusted" with
    afterContext := 2,
    beforeContext := 2,
    lineNumber := true,
    expectedNoLineNumber := "\
129-be, to a very large extent, the result of luck. Sherlock Holmes
193-can extract a clew from a wisp of straw or a flake of cigar ash;
258:but Doctor Watson has to have it taken out for him and dusted,
321-and exhibited clearly, with a label attached.
byte count:366
",
    expectedWithLineNumber := "\
3-129-be, to a very large extent, the result of luck. Sherlock Holmes
4-193-can extract a clew from a wisp of straw or a flake of cigar ash;
5:258:but Doctor Watson has to have it taken out for him and dusted,
6-321-and exhibited clearly, with a label attached.
byte count:366
" }.test
    "context_sherlock4 (before and after + line numbers)" strategies
  { t SHERLOCK "dusted" with
    afterContext := 2,
    lineNumber := false,
    expectedNoLineNumber := "\
258:but Doctor Watson has to have it taken out for him and dusted,
321-and exhibited clearly, with a label attached.
byte count:366
" }.test
    "context_sherlock4 (after)" strategies
  { t SHERLOCK "dusted" with
    beforeContext := 2,
    lineNumber := false,
    expectedNoLineNumber := "\
129-be, to a very large extent, the result of luck. Sherlock Holmes
193-can extract a clew from a wisp of straw or a flake of cigar ash;
258:but Doctor Watson has to have it taken out for him and dusted,

byte count:366
" }.test
    "context_sherlock4 (before)" strategies
  -- context_sherlock5
  { t SHERLOCK "success|attached" with
    afterContext := 2,
    beforeContext := 2,
    lineNumber := true,
    expectedNoLineNumber := "\
0-For the Doctor Watsons of this world, as opposed to the Sherlock
65:Holmeses, success in the province of detective work must always
129-be, to a very large extent, the result of luck. Sherlock Holmes
193-can extract a clew from a wisp of straw or a flake of cigar ash;
258-but Doctor Watson has to have it taken out for him and dusted,
321:and exhibited clearly, with a label attached.
byte count:366
",
    expectedWithLineNumber := "\
1-0-For the Doctor Watsons of this world, as opposed to the Sherlock
2:65:Holmeses, success in the province of detective work must always
3-129-be, to a very large extent, the result of luck. Sherlock Holmes
4-193-can extract a clew from a wisp of straw or a flake of cigar ash;
5-258-but Doctor Watson has to have it taken out for him and dusted,
6:321:and exhibited clearly, with a label attached.
byte count:366
" }.test
    "context_sherlock5 (before and after + line numbers)" strategies
  { t SHERLOCK "success|attached" with
    afterContext := 2,
    lineNumber := false,
    expectedNoLineNumber := "\
65:Holmeses, success in the province of detective work must always
129-be, to a very large extent, the result of luck. Sherlock Holmes
193-can extract a clew from a wisp of straw or a flake of cigar ash;
--
321:and exhibited clearly, with a label attached.
byte count:366
" }.test
    "context_sherlock5 (after)" strategies
  { t SHERLOCK "success|attached" with
    beforeContext := 2,
    lineNumber := false,
    expectedNoLineNumber := "\
0-For the Doctor Watsons of this world, as opposed to the Sherlock
65:Holmeses, success in the province of detective work must always
--
193-can extract a clew from a wisp of straw or a flake of cigar ash;
258-but Doctor Watson has to have it taken out for him and dusted,
321:and exhibited clearly, with a label attached.
byte count:366
" }.test
    "context_sherlock5 (before)" strategies
  -- context_sherlock6
  { t SHERLOCK "Sherlock" with
    afterContext := 3,
    beforeContext := 3,
    lineNumber := true,
    expectedNoLineNumber := "\
0:For the Doctor Watsons of this world, as opposed to the Sherlock
65-Holmeses, success in the province of detective work must always
129:be, to a very large extent, the result of luck. Sherlock Holmes
193-can extract a clew from a wisp of straw or a flake of cigar ash;
258-but Doctor Watson has to have it taken out for him and dusted,
321-and exhibited clearly, with a label attached.
byte count:366
",
    expectedWithLineNumber := "\
1:0:For the Doctor Watsons of this world, as opposed to the Sherlock
2-65-Holmeses, success in the province of detective work must always
3:129:be, to a very large extent, the result of luck. Sherlock Holmes
4-193-can extract a clew from a wisp of straw or a flake of cigar ash;
5-258-but Doctor Watson has to have it taken out for him and dusted,
6-321-and exhibited clearly, with a label attached.
byte count:366
" }.test
    "context_sherlock6 (before and after + line numbers)" strategies
  { t SHERLOCK "Sherlock" with
    afterContext := 3,
    lineNumber := false,
    expectedNoLineNumber := "\
0:For the Doctor Watsons of this world, as opposed to the Sherlock
65-Holmeses, success in the province of detective work must always
129:be, to a very large extent, the result of luck. Sherlock Holmes
193-can extract a clew from a wisp of straw or a flake of cigar ash;
258-but Doctor Watson has to have it taken out for him and dusted,
321-and exhibited clearly, with a label attached.
byte count:366
" }.test
    "context_sherlock6 (after)" strategies
  { t SHERLOCK "Sherlock" with
    beforeContext := 3,
    lineNumber := false,
    expectedNoLineNumber := "\
0:For the Doctor Watsons of this world, as opposed to the Sherlock
65-Holmeses, success in the province of detective work must always
129:be, to a very large extent, the result of luck. Sherlock Holmes

byte count:366
" }.test
    "context_sherlock6 (before)" strategies
  -- context_code1
  { t CODE "stdin" with
    afterContext := 2,
    beforeContext := 2,
    lineNumber := true,
    expectedNoLineNumber := "\
33-
34-fn main() {
46:    let stdin = io::stdin();
75-    let stdout = io::stdout();
106-
107:    // Wrap the stdin reader in a Snappy reader.
156:    let mut rdr = snap::Reader::new(stdin.lock());
207-    let mut wtr = stdout.lock();
240-    io::copy(&mut rdr, &mut wtr).expect(\"I/O operation failed\");

byte count:307
",
    expectedWithLineNumber := "\
4-33-
5-34-fn main() {
6:46:    let stdin = io::stdin();
7-75-    let stdout = io::stdout();
8-106-
9:107:    // Wrap the stdin reader in a Snappy reader.
10:156:    let mut rdr = snap::Reader::new(stdin.lock());
11-207-    let mut wtr = stdout.lock();
12-240-    io::copy(&mut rdr, &mut wtr).expect(\"I/O operation failed\");

byte count:307
" }.test
    "context_code1 (before and after + line numbers)" strategies
  { t CODE "stdin" with
    afterContext := 2,
    lineNumber := false,
    expectedNoLineNumber := "\
46:    let stdin = io::stdin();
75-    let stdout = io::stdout();
106-
107:    // Wrap the stdin reader in a Snappy reader.
156:    let mut rdr = snap::Reader::new(stdin.lock());
207-    let mut wtr = stdout.lock();
240-    io::copy(&mut rdr, &mut wtr).expect(\"I/O operation failed\");

byte count:307
" }.test
    "context_code1 (after)" strategies
  { t CODE "stdin" with
    beforeContext := 2,
    lineNumber := false,
    expectedNoLineNumber := "\
33-
34-fn main() {
46:    let stdin = io::stdin();
75-    let stdout = io::stdout();
106-
107:    // Wrap the stdin reader in a Snappy reader.
156:    let mut rdr = snap::Reader::new(stdin.lock());

byte count:307
" }.test
    "context_code1 (before)" strategies
  -- context_code2
  { t CODE "stdout" with
    afterContext := 2,
    beforeContext := 2,
    lineNumber := true,
    expectedNoLineNumber := "\
34-fn main() {
46-    let stdin = io::stdin();
75:    let stdout = io::stdout();
106-
107-    // Wrap the stdin reader in a Snappy reader.
156-    let mut rdr = snap::Reader::new(stdin.lock());
207:    let mut wtr = stdout.lock();
240-    io::copy(&mut rdr, &mut wtr).expect(\"I/O operation failed\");
305-}

byte count:307
",
    expectedWithLineNumber := "\
5-34-fn main() {
6-46-    let stdin = io::stdin();
7:75:    let stdout = io::stdout();
8-106-
9-107-    // Wrap the stdin reader in a Snappy reader.
10-156-    let mut rdr = snap::Reader::new(stdin.lock());
11:207:    let mut wtr = stdout.lock();
12-240-    io::copy(&mut rdr, &mut wtr).expect(\"I/O operation failed\");
13-305-}

byte count:307
" }.test
    "context_code2 (before and after + line numbers)" strategies
  { t CODE "stdout" with
    afterContext := 2,
    lineNumber := false,
    expectedNoLineNumber := "\
75:    let stdout = io::stdout();
106-
107-    // Wrap the stdin reader in a Snappy reader.
--
207:    let mut wtr = stdout.lock();
240-    io::copy(&mut rdr, &mut wtr).expect(\"I/O operation failed\");
305-}

byte count:307
" }.test
    "context_code2 (after)" strategies
  { t CODE "stdout" with
    beforeContext := 2,
    lineNumber := false,
    expectedNoLineNumber := "\
34-fn main() {
46-    let stdin = io::stdin();
75:    let stdout = io::stdout();
--
107-    // Wrap the stdin reader in a Snappy reader.
156-    let mut rdr = snap::Reader::new(stdin.lock());
207:    let mut wtr = stdout.lock();

byte count:307
" }.test
    "context_code2 (before)" strategies
  -- context_code3
  { t CODE "fn main|let mut rdr" with
    afterContext := 2,
    beforeContext := 2,
    lineNumber := true,
    expectedNoLineNumber := "\
20-use std::io;
33-
34:fn main() {
46-    let stdin = io::stdin();
75-    let stdout = io::stdout();
106-
107-    // Wrap the stdin reader in a Snappy reader.
156:    let mut rdr = snap::Reader::new(stdin.lock());
207-    let mut wtr = stdout.lock();
240-    io::copy(&mut rdr, &mut wtr).expect(\"I/O operation failed\");

byte count:307
",
    expectedWithLineNumber := "\
3-20-use std::io;
4-33-
5:34:fn main() {
6-46-    let stdin = io::stdin();
7-75-    let stdout = io::stdout();
8-106-
9-107-    // Wrap the stdin reader in a Snappy reader.
10:156:    let mut rdr = snap::Reader::new(stdin.lock());
11-207-    let mut wtr = stdout.lock();
12-240-    io::copy(&mut rdr, &mut wtr).expect(\"I/O operation failed\");

byte count:307
" }.test
    "context_code3 (before and after + line numbers)" strategies
  { t CODE "fn main|let mut rdr" with
    afterContext := 2,
    lineNumber := false,
    expectedNoLineNumber := "\
34:fn main() {
46-    let stdin = io::stdin();
75-    let stdout = io::stdout();
--
156:    let mut rdr = snap::Reader::new(stdin.lock());
207-    let mut wtr = stdout.lock();
240-    io::copy(&mut rdr, &mut wtr).expect(\"I/O operation failed\");

byte count:307
" }.test
    "context_code3 (after)" strategies
  { t CODE "fn main|let mut rdr" with
    beforeContext := 2,
    lineNumber := false,
    expectedNoLineNumber := "\
20-use std::io;
33-
34:fn main() {
--
106-
107-    // Wrap the stdin reader in a Snappy reader.
156:    let mut rdr = snap::Reader::new(stdin.lock());

byte count:307
" }.test
    "context_code3 (before)" strategies

  -- `regression_2260`: grep-regex's matcher with a line terminator, line numbers on.
  match GrepRegex.RegexMatcherBuilder.new.lineTerminator (some '\n'.toUInt8) |>.build "^\\w+$" with
  | .error e => fail "regression_2260" (toString e)
  | .ok matcher =>
    let searcher := ({ lineNumber := true } : Config).build
    let r := searcher.searchSlice matcher "GATC\n".toUTF8 ({} : MatchedSink) (m := Id)
    checkEq "regression_2260" (r.toOption.map (·.matched)) (some true)

end Tests.SearcherGlue
