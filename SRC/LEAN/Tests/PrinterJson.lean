import CODE.Leangrep.GrepRegex
import CODE.Leangrep.Printer
import CODE.Leangrep.Os
import Tests.Harness
import Tests.SearcherFresh

/-!
Suite `printer-json`: the tests of `ripgrep/crates/printer/src/json.rs` and `jsont.rs`
(PLAN.md P11.8b), with Rust's names, then ours: serde_json's string escapes for every byte
below 0x80, `Data` for the byte sequences Rust's `from_utf8` rejects, the text of each message,
and the statistics. Each test runs `search_reader` over `SHERLOCK` or a small input, in `Id`,
where the clock reads 0.
-/
namespace Tests.PrinterJson
open Tests
open Leangrep
open Leangrep.Printer
open Leangrep.Searcher (SliceReader SinkError BinaryDetection)
open Leangrep.GrepRegex (RegexMatcher RegexMatcherBuilder)

/-- `json.rs`'s `SHERLOCK`: unlike `standard.rs`'s, it ends with a line break. -/
def SHERLOCK : String :=
  "For the Doctor Watsons of this world, as opposed to the Sherlock
Holmeses, success in the province of detective work must always
be, to a very large extent, the result of luck. Sherlock Holmes
can extract a clew from a wisp of straw or a flake of cigar ash;
but Doctor Watson has to have it taken out for him and dusted,
and exhibited clearly, with a label attached.
"

/-- Search `haystack` for `pattern` with a sink of a JSON printer built from `config`
(with `path`, if given), and return the sink after the search. -/
def searchSink (config : JSONConfig) (searcher : Searcher.Config) (pattern : String)
    (haystack : ByteArray := SHERLOCK.toUTF8) (path : Option String := none)
    (mb : RegexMatcherBuilder := .new) : Except SinkError (JSONSink RegexMatcher GrepRegex.RegexCache) := do
  let matcher ← (mb.build pattern).mapError toString
  let printer := config.build {}
  let sink := match path with
    | some p => printer.sinkWithPath matcher (Matcher.newCache matcher) p
    | none => printer.sink matcher (Matcher.newCache matcher)
  Id.run (searcher.build.searchReaderFresh matcher ({ bytes := haystack } : SliceReader) sink)

/-- `printer_contents` after the search, or the error with `error: ` in front. -/
def contents (config : JSONConfig) (searcher : Searcher.Config) (pattern : String)
    (haystack : ByteArray := SHERLOCK.toUTF8) (path : Option String := none)
    (mb : RegexMatcherBuilder := .new) : String :=
  match searchSink config searcher pattern haystack path mb with
  | .ok s => String.fromUTF8! s.json.wtr.wtr.bytes
  | .error e => s!"error: {e}"

/-- `got.lines()`: every message ends with a line break, and holds no other. -/
def lines (s : String) : List String :=
  (s.splitOn "\n").dropLast

def isInfix (needle hay : String) : Bool := (hay.splitOn needle).length > 1

/-- The JSON text of the byte `b` as a string value, from serde_json's table: the names of
`\b \t \n \f \r`, `\u00xx` in lower-case hex for the other control bytes, a backslash before
`"` and `\`, and every other byte as it is. -/
def serdeEscape (b : Nat) : String :=
  let c := Char.ofNat b
  let hex := "0123456789abcdef".toList
  let body :=
    if b == 8 then "\\b" else if b == 9 then "\\t" else if b == 10 then "\\n"
    else if b == 12 then "\\f" else if b == 13 then "\\r"
    else if b == 0x22 then "\\\"" else if b == 0x5C then "\\\\"
    else if b < 0x20 then s!"\\u00{hex[b / 16]!}{hex[b % 16]!}"
    else c.toString
  "\"" ++ body ++ "\""

def run : TestM Unit := do
  -- jsont.rs: base64_basic (RFC 4648, section 10).
  let b64 (s : String) := Jsont.base64Standard s.toUTF8
  checkEq "base64_basic ''" (b64 "") ""
  checkEq "base64_basic f" (b64 "f") "Zg=="
  checkEq "base64_basic fo" (b64 "fo") "Zm8="
  checkEq "base64_basic foo" (b64 "foo") "Zm9v"
  checkEq "base64_basic foob" (b64 "foob") "Zm9vYg=="
  checkEq "base64_basic fooba" (b64 "fooba") "Zm9vYmE="
  checkEq "base64_basic foobar" (b64 "foobar") "Zm9vYmFy"

  -- json.rs: binary_detection
  let binary := "For the Doctor Watsons of this world, as opposed to the Sherlock
Holmeses, success in the province of detective work must always
be, to a very large extent, the result of luck. Sherlock Holmes
can extract a clew \x00 from a wisp of straw or a flake of cigar ash;
but Doctor Watson has to have it taken out for him and dusted,
and exhibited clearly, with a label attached."
  let got := contents {} { binary := .quit 0, heapLimit := some 80 } "Watson" binary.toUTF8
  checkEq "binary_detection lines" (lines got).length 3
  check "binary_detection offset" (isInfix "\"binary_offset\":212," (lines got).getLast!)

  -- json.rs: max_matches
  checkEq "max_matches" (lines (contents {} { maxMatches := some 1 } "Watson")).length 3

  -- json.rs: max_matches_after_context
  let abc := "a\nb\nc\nd\ne\nd\ne\nd\ne\nd\ne\n"
  checkEq "max_matches_after_context"
    (lines (contents {} { afterContext := 2, maxMatches := some 1 } "d" abc.toUTF8)).length 5

  -- json.rs: no_match
  checkEq "no_match" (contents {} {} "DOES NOT MATCH") ""

  -- json.rs: always_begin_end_no_match
  let got := contents { alwaysBeginEnd := true } {} "DOES NOT MATCH"
  checkEq "always_begin_end_no_match lines" (lines got).length 2
  check "always_begin_end_no_match" (isInfix "begin" got && isInfix "end" got)

  -- json.rs: missing_crlf
  let crlf := "test\r\n".toUTF8
  let got := contents {} {} "test" crlf
  checkEq "missing_crlf lines" (lines got).length 3
  check "missing_crlf" (isInfix "test\\r\\n" (lines got)[1]!)
  let got := contents {} { lineTerm := .crlf } "test" crlf (mb := RegexMatcherBuilder.new.crlf true)
  checkEq "missing_crlf --crlf lines" (lines got).length 3
  check "missing_crlf --crlf" (isInfix "test\\r\\n" (lines got)[1]!)

  -- Ours: the escape of each byte below 0x80 is serde_json's.
  for b in List.range 128 do
    checkEq s!"escape byte {b}" (String.fromUTF8! (Jsont.quoted (ByteArray.mk #[b.toUInt8])))
      (serdeEscape b)
  -- Bytes of UTF-8 are written as they are, `/` and DEL too.
  checkEq "escape é, €, U+1F600" (String.fromUTF8! (Jsont.quoted "é€😀/\x7f".toUTF8))
    "\"é€😀/\x7f\""

  -- Ours: `Data` is `text` exactly when the bytes are UTF-8 (Rust's `str::from_utf8`).
  let data (bs : List UInt8) := String.fromUTF8! (Jsont.Data.ofBytes (ByteArray.mk bs.toArray)).toBytes
  checkEq "data text" (data [0x61, 0xC3, 0xA9]) "{\"text\":\"aé\"}"
  checkEq "data empty" (data []) "{\"text\":\"\"}"
  checkEq "data U+10FFFF" (data [0xF4, 0x8F, 0xBF, 0xBF]) ("{\"text\":\"" ++ (Char.ofNat 0x10FFFF).toString ++ "\"}")
  checkEq "data 0xFF" (data [0xFF]) "{\"bytes\":\"/w==\"}"
  checkEq "data truncated é" (data [0xC3]) "{\"bytes\":\"ww==\"}"
  checkEq "data surrogate" (data [0xED, 0xA0, 0x80]) "{\"bytes\":\"7aCA\"}"
  checkEq "data overlong" (data [0xC0, 0x80]) "{\"bytes\":\"wIA=\"}"
  checkEq "data above U+10FFFF" (data [0xF4, 0x90, 0x80, 0x80]) "{\"bytes\":\"9JCAgA==\"}"
  checkEq "data bytes, 0 left over" (data [0xFF, 0xFE, 0xFD]) "{\"bytes\":\"//79\"}"
  checkEq "data bytes, 2 left over" (data [0xFF, 0xFE]) "{\"bytes\":\"//4=\"}"
  checkEq "data path" (String.fromUTF8! (Jsont.Data.ofPath "a/b").toBytes) "{\"text\":\"a/b\"}"
  -- P11.15c: `Data::from_path` over an OS string: text when its bytes are UTF-8 (U+10FFFF is four
  -- escape characters in the path and one character in the text), `bytes` when they are not.
  let path (bs : List UInt8) := String.fromUTF8! (Jsont.Data.ofPath (Os.decode (ByteArray.mk bs.toArray))).toBytes
  checkEq "data path U+10FFFF" (path [0xF4, 0x8F, 0xBF, 0xBF])
    ("{\"text\":\"" ++ (Char.ofNat 0x10FFFF).toString ++ "\"}")
  checkEq "data path foo\\xffbar" (path [0x66, 0x6F, 0x6F, 0xFF, 0x62, 0x61, 0x72])
    "{\"bytes\":\"Zm9v/2Jhcg==\"}"
  checkEq "data path d\\x80/a" (path [0x64, 0x80, 0x2F, 0x61]) "{\"bytes\":\"ZIAvYQ==\"}"
  checkEq "data path é" (path [0xC3, 0xA9]) "{\"text\":\"é\"}"

  -- Ours: the text of each message, in the order of Rust's `serialize_field` calls.
  checkEq "messages with a path"
    (lines (contents {} { lineNumber := true, beforeContext := 1 } "Sherlock Holmes"
      (path := some "sherlock")))
    ["{\"type\":\"begin\",\"data\":{\"path\":{\"text\":\"sherlock\"}}}",
     "{\"type\":\"context\",\"data\":{\"path\":{\"text\":\"sherlock\"},\"lines\":{\"text\":\
      \"Holmeses, success in the province of detective work must always\\n\"},\
      \"line_number\":2,\"absolute_offset\":65,\"submatches\":[]}}",
     "{\"type\":\"match\",\"data\":{\"path\":{\"text\":\"sherlock\"},\"lines\":{\"text\":\
      \"be, to a very large extent, the result of luck. Sherlock Holmes\\n\"},\
      \"line_number\":3,\"absolute_offset\":129,\"submatches\":[{\"match\":{\"text\":\
      \"Sherlock Holmes\"},\"start\":48,\"end\":63}]}}",
     "{\"type\":\"end\",\"data\":{\"path\":{\"text\":\"sherlock\"},\"binary_offset\":null,\
      \"stats\":{\"elapsed\":{\"secs\":0,\"nanos\":0,\"human\":\"0.000000s\"},\"searches\":1,\
      \"searches_with_match\":1,\"bytes_searched\":367,\"bytes_printed\":494,\
      \"matched_lines\":1,\"matches\":1}}}"]
  -- No path: `null`. No line numbers: `null`. Two matches on a line: two submatches.
  checkEq "messages without a path or line numbers"
    (lines (contents {} { lineNumber := false } "o" "foo\n".toUTF8))
    ["{\"type\":\"begin\",\"data\":{\"path\":null}}",
     "{\"type\":\"match\",\"data\":{\"path\":null,\"lines\":{\"text\":\"foo\\n\"},\
      \"line_number\":null,\"absolute_offset\":0,\"submatches\":[\
      {\"match\":{\"text\":\"o\"},\"start\":1,\"end\":2},\
      {\"match\":{\"text\":\"o\"},\"start\":2,\"end\":3}]}}",
     "{\"type\":\"end\",\"data\":{\"path\":null,\"binary_offset\":null,\
      \"stats\":{\"elapsed\":{\"secs\":0,\"nanos\":0,\"human\":\"0.000000s\"},\"searches\":1,\
      \"searches_with_match\":1,\"bytes_searched\":4,\"bytes_printed\":"
      ++ (toString (((lines (contents {} { lineNumber := false } "o" "foo\n".toUTF8)).take 2).foldl
        (fun n l => n + l.utf8ByteSize + 1) 0))
      ++ ",\"matched_lines\":1,\"matches\":2}}}"]
  -- A replacement is in each submatch, after `match`.
  check "replacement"
    (isInfix "\"submatches\":[{\"match\":{\"text\":\"Sherlock Holmes\"},\"replacement\":\
      {\"text\":\"John Watson\"},\"start\":48,\"end\":63}]"
      (contents { replacement := some "John Watson".toUTF8 } { lineNumber := true } "Sherlock Holmes"))
  -- Control bytes, quotes and backslashes in a line, and invalid UTF-8 in a line and a match.
  check "escapes in lines"
    (isInfix "\"lines\":{\"text\":\"a\\tb\\u0001\\u001f\\\"\\\\\x7f é\\n\"}"
      (contents {} {} "a" "a\tb\x01\x1f\"\\\x7f é\n".toUTF8))
  let bad := ByteArray.mk #[0x71, 0xFF, 0x62, 0x0A]
  let got := contents {} { lineNumber := true } "(?-u)\\xFF" bad
    (mb := RegexMatcherBuilder.new)
  check "invalid UTF-8 in a line and a match"
    (isInfix "\"lines\":{\"bytes\":\"cf9iCg==\"},\"line_number\":1,\"absolute_offset\":0,\
      \"submatches\":[{\"match\":{\"bytes\":\"/w==\"},\"start\":1,\"end\":2}]" got)

  -- Ours: context lines carry submatches only when the search is inverted.
  let xs := "a\nb\na\n".toUTF8
  checkEq "context without invert has no submatches"
    ((lines (contents {} { afterContext := 1 } "a" xs)).map (isInfix "\"type\":\"context\""))
    [false, false, true, false, false]
  let inv := lines (contents {} { invertMatch := true, afterContext := 1 } "a" xs)
  check "context with invert has submatches"
    (isInfix "\"type\":\"context\"" inv[2]! && isInfix "\"submatches\":[{\"match\":{\"text\":\"a\"}" inv[2]!)
  -- No context break message exists in the JSON printer.
  checkEq "no context break"
    (lines (contents {} { beforeContext := 0, afterContext := 0 } "a" "a\nx\nx\na\n".toUTF8)).length 4
  checkEq "context gap prints no separator"
    (lines (contents {} { afterContext := 1 } "a" "a\nx\nx\na\n".toUTF8)).length 5

  -- Ours: the statistics of the sink, and `has_match`.
  match searchSink {} {} "Watson|Sherlock" with
  | .ok s =>
    checkEq "stats matches" s.stats.«matches» 4
    checkEq "stats matched_lines" s.stats.matchedLines 3
    checkEq "stats searches" (s.stats.searches, s.stats.searchesWithMatch) (1, 1)
    checkEq "stats bytes_searched" s.stats.bytesSearched SHERLOCK.utf8ByteSize
    check "has_match" s.hasMatch
  | .error e => fail "stats" e
  match searchSink {} {} "NOPE" with
  | .ok s =>
    checkEq "stats no match" (s.stats.«matches», s.stats.searchesWithMatch, s.stats.searches) (0, 0, 1)
    check "no has_match" !s.hasMatch
  | .error e => fail "stats no match" e
  -- A matcher error surfaces as an error.
  check "matcher error" (match searchSink {} {} "(" with | .error _ => true | .ok _ => false)

  -- Ours: `Stats` and `NiceDuration` as the printer's messages and `print_stats` write them.
  checkEq "NiceDuration 36296 ns"
    (String.fromUTF8! (NiceDuration.toBytes ⟨36296⟩))
    "{\"secs\":0,\"nanos\":36296,\"human\":\"0.000036s\"}"
  checkEq "NiceDuration 61 s + 1 ns"
    (String.fromUTF8! (NiceDuration.toBytes ⟨61000000001⟩))
    "{\"secs\":61,\"nanos\":1,\"human\":\"61.000000s\"}"
  checkEq "NiceDuration sorted"
    (String.fromUTF8! (NiceDuration.toJsonSorted ⟨1500000000⟩))
    "{\"human\":\"1.500000s\",\"nanos\":500000000,\"secs\":1}"
  let st : Stats :=
    { elapsed := ⟨36296⟩, searches := 1, searchesWithMatch := 1,
      bytesSearched := 367, bytesPrinted := 494, matchedLines := 2, «matches» := 3 }
  checkEq "Stats"
    (String.fromUTF8! st.toBytes)
    "{\"elapsed\":{\"secs\":0,\"nanos\":36296,\"human\":\"0.000036s\"},\"searches\":1,\
     \"searches_with_match\":1,\"bytes_searched\":367,\"bytes_printed\":494,\
     \"matched_lines\":2,\"matches\":3}"
  checkEq "Stats sorted"
    (String.fromUTF8! st.toJsonSorted)
    "{\"bytes_printed\":494,\"bytes_searched\":367,\"elapsed\":{\"human\":\"0.000036s\",\
     \"nanos\":36296,\"secs\":0},\"matched_lines\":2,\"matches\":3,\"searches\":1,\
     \"searches_with_match\":1}"

end Tests.PrinterJson
