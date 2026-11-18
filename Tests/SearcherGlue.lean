import Leangrep.Searcher.Glue
import Leangrep.GrepRegex
import Tests.SearcherUtil

/-!
Suite `searcher-glue`: the tests of `ripgrep/crates/searcher/src/searcher/glue.rs`, run through
`SearcherTester` with the slice strategy (`SliceByLine`). The multi-line configurations of each
test are skips until the `MultiLine` strategy exists (P11.6); the reader strategies come with
P5.7.
-/
namespace Tests.SearcherGlue
open Tests
open Tests.SearcherUtil
open Leangrep
open Leangrep.Searcher

/-- `SliceByLine`, for configurations that do not need the multi-line strategy. -/
def sliceStrategy : Strategy where
  name := "slice"
  slice := true
  search searcher matcher haystack sink :=
    (SliceByLine.new searcher matcher haystack sink).run (m := Id)
  handles searcher matcher := !searcher.multiLineWithMatcher matcher

def strategies : List Strategy := [sliceStrategy]

/-- Rust's `sinks::UTF8` with a closure that records a match. -/
structure MatchedSink where
  matched : Bool := false

instance [Monad n] : Sink MatchedSink n where
  matched _ _ _ := pure (.ok (true, { matched := true }))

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

  -- `regression_2260`: grep-regex's matcher with a line terminator, line numbers on.
  match GrepRegex.RegexMatcherBuilder.new.lineTerminator (some '\n'.toUInt8) |>.build "^\\w+$" with
  | .error e => fail "regression_2260" (toString e)
  | .ok matcher =>
    let searcher := ({ lineNumber := true } : Config).build
    let r := (SliceByLine.new searcher matcher "GATC\n".toUTF8 ({} : MatchedSink)).run (m := Id)
    checkEq "regression_2260" (r.toOption.map (·.matched)) (some true)

end Tests.SearcherGlue
