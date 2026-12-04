import CODE.Leangrep.Bstr.Utf8
import CODE.Leangrep.Bstr.ByteSlice
import CODE.Leangrep.Bstr.Escape
import Tests.Harness

/-!
Suite `bstr` (PLAN.md P1.2): the tests of `bstr-1.13.0/src/utf8.rs`, `src/escape_bytes.rs`
and `src/ext_slice.rs` (`to_str_lossy`, `lines_iteration`), the doc examples of the ported
functions, and agreement with Lean's `String.fromUTF8?`.

Rust byte literals `b"..."` are written `B r"..."`: `B` reads `\xHH` as one byte and every
other character as its UTF-8 encoding.

Not ported: `utf8_chunks` (`Utf8Chunks` is not ported) and the `count` half of `chars`
(there is no separate `count`). The reverse halves of `chars` and `lines_iteration` test Rust's
double-ended iterators: `chars` reverse is ported as a `decodeLastLossy` loop, while
`lines_iteration` reverse has nothing to test since `lines` returns an array.
-/
namespace Tests.Bstr
open Leangrep.Bstr
open Leangrep.Bstr.Utf8 (Utf8Error)

/-- Bytes from a string, reading `\xHH` as one byte. -/
def B (s : String) : ByteArray := go s.toList .empty
where
  hex (c : Char) : Nat := if c ≤ '9' then c.toNat - 48 else c.toLower.toNat - 87
  go : List Char → ByteArray → ByteArray
    | '\\' :: 'x' :: h :: l :: rest, out => go rest (out.push (hex h * 16 + hex l).toUInt8)
    | c :: rest, out => go rest (out ++ c.toString.toUTF8)
    | [], out => out

/-- `validate`'s error, or `none` when the input is valid. -/
def err (bs : ByteArray) : Option Utf8Error :=
  match Utf8.validate bs with
  | .ok () => none
  | .error e => some e

def utf8e (validUpTo : Nat) : Option Utf8Error := some { validUpTo, errorLen := none }
def utf8e2 (validUpTo errorLen : Nat) : Option Utf8Error :=
  some { validUpTo, errorLen := some errorLen }

/-- Decode front to back with `decode`, as the Rust tests' `d` helpers do. -/
def decodeAll (bs : ByteArray) : List (Option Char) := Id.run do
  let mut out := #[]
  let mut i := 0
  for _ in [0:bs.size] do
    if bs.size ≤ i then break
    let (ch, size) := Utf8.decode bs i
    out := out.push ch
    i := i + size
  return out.toList

/-- Decode back to front with `decodeLast`. -/
def decodeAllLast (bs : ByteArray) : List (Option Char) := Id.run do
  let mut out := #[]
  let mut e := bs.size
  for _ in [0:bs.size] do
    if e == 0 then break
    let (ch, size) := Utf8.decodeLast bs 0 e
    out := out.push ch
    e := e - size
  return out.toList

def validateMultipleCodepoints : TestM Unit := do
  for s in [r"abc", r"a\xE2\x98\x83a", r"a\xF0\x9D\x9C\xB7a", r"\xE2\x98\x83\xF0\x9D\x9C\xB7",
      r"a\xE2\x98\x83a\xF0\x9D\x9C\xB7a", r"\xEF\xBF\xBD\xE2\x98\x83\xEF\xBF\xBD"] do
    checkEq s!"validate_multiple_codepoints {s}" (err (B s)) none

def validateErrors : TestM Unit := do
  let cases : List (String × Option Utf8Error) := [
    -- single invalid byte, after ASCII, after a 2, 3 and 4 byte sequence
    (r"\xFF", utf8e2 0 1), (r"a\xFF", utf8e2 1 1), (r"\xCE\xB2\xFF", utf8e2 2 1),
    (r"\xE2\x98\x83\xFF", utf8e2 3 1), (r"\xF0\x9D\x9D\xB1\xFF", utf8e2 4 1),
    -- invalid 2, 3 and 4 byte sequences with valid prefixes
    (r"\xCE\xF0", utf8e2 0 1), (r"\xE2\x98\xF0", utf8e2 0 2), (r"\xF0\x9D\x9D\xF0", utf8e2 0 3),
    -- an overlong sequence
    (r"\xF0\x82\x82\xAC", utf8e2 0 1), (r"a\xF0\x82\x82\xAC", utf8e2 1 1),
    (r"\xE2\x98\x83\xF0\x82\x82\xAC", utf8e2 3 1),
    -- an encoded surrogate
    (r"\xED\xA0\x80", utf8e2 0 1), (r"a\xED\xA0\x80", utf8e2 1 1),
    (r"\xE2\x98\x83\xED\xA0\x80", utf8e2 3 1),
    -- incomplete 2, 3 and 4 byte sequences
    (r"\xCEa", utf8e2 0 1), (r"a\xCEa", utf8e2 1 1), (r"\xE2\x98\x83\xCE\xE2\x98\x83", utf8e2 3 1),
    (r"\xE2\x98a", utf8e2 0 2), (r"a\xE2\x98a", utf8e2 1 2),
    (r"\xE2\x98\x83\xE2\x98\xE2\x98\x83", utf8e2 3 2),
    (r"\xF0\x9D\x9Ca", utf8e2 0 3), (r"a\xF0\x9D\x9Ca", utf8e2 1 3),
    (r"\xF0\x9D\x9C\xB1\xF0\x9D\x9C\xE2\x98\x83", utf8e2 4 3),
    (r"foobar\xF1\x80\x80quux", utf8e2 6 3),
    -- incomplete (EOF) 2, 3 and 4 byte sequences
    (r"\xCE", utf8e 0), (r"a\xCE", utf8e 1), (r"\xE2\x98\x83\xCE", utf8e 3),
    (r"\xE2\x98", utf8e 0), (r"a\xE2\x98", utf8e 1), (r"\xE2\x98\x83\xE2\x98", utf8e 3),
    (r"\xF0\x9D\x9C", utf8e 0), (r"a\xF0\x9D\x9C", utf8e 1),
    (r"\xF0\x9D\x9C\xB1\xF0\x9D\x9C", utf8e 4),
    -- errors after long valid sequences
    (r"\xe2\x98\x83\xce\xb2\xe3\x83\x84\xFF", utf8e2 8 1)
  ]
  for (input, expected) in cases do
    checkEq s!"validate_errors {input}" (err (B input)) expected

def decodeValid : TestM Unit := do
  for s in ["☃", "☃☃", "αβγδε", "☃⛄⛇", "𝗮𝗯𝗰𝗱𝗲"] do
    checkEq s!"decode_valid {s}" (decodeAll s.toUTF8) (s.toList.map some)
    checkEq s!"decode_last_valid {s}" (decodeAllLast s.toUTF8) (s.toList.reverse.map some)

def decodeInvalid : TestM Unit := do
  let cases : List (String × Nat) := [
    ("", 0), (r"\xFF", 1), (r"\xCE\xF0", 1), (r"\xE2\x98\xF0", 2), (r"\xF0\x9D\x9D", 3),
    (r"\xF0\x9D\x9D\xF0", 3), (r"\xF0\x82\x82\xAC", 1), (r"\xED\xA0\x80", 1), (r"\xCEa", 1),
    (r"\xE2\x98a", 2), (r"\xF0\x9D\x9Ca", 3)]
  for (input, size) in cases do
    checkEq s!"decode_invalid {input}" (Utf8.decode (B input)) (none, size)

def decodeLossy : TestM Unit := do
  let cases : List (String × Nat) := [
    ("", 0), (r"\xFF", 1), (r"\xCE\xF0", 1), (r"\xE2\x98\xF0", 2), (r"\xF0\x9D\x9D\xF0", 3),
    (r"\xF0\x82\x82\xAC", 1), (r"\xED\xA0\x80", 1), (r"\xCEa", 1), (r"\xE2\x98a", 2),
    (r"\xF0\x9D\x9Ca", 3)]
  for (input, size) in cases do
    checkEq s!"decode_lossy {input}" (Utf8.decodeLossy (B input)) ('�', size)

/-- Shared by `decode_last_invalid` and `decode_last_lossy`, which use the same inputs. -/
def decodeLastCases : List (String × Nat) := [
  ("", 0), (r"\xFF", 1), (r"\xCE\xF0", 1), (r"\xCE", 1), (r"\xE2\x98\xF0", 1), (r"\xE2\x98", 2),
  (r"\xF0\x9D\x9D\xF0", 1), (r"\xF0\x9D\x9D", 3), (r"\xF0\x82\x82\xAC", 1), (r"\xED\xA0\x80", 1),
  (r"\xED\xA0", 1), (r"\xED", 1), (r"a\xCE", 1), (r"a\xE2\x98", 2), (r"a\xF0\x9D\x9C", 3)]

def decodeLastInvalid : TestM Unit := do
  for (input, size) in decodeLastCases do
    checkEq s!"decode_last_invalid {input}" (Utf8.decodeLast (B input)) (none, size)

def decodeLastLossy : TestM Unit := do
  for (input, size) in decodeLastCases do
    checkEq s!"decode_last_lossy {input}" (Utf8.decodeLastLossy (B input)) ('�', size)

/-- `LOSSY_TESTS` of `bstr-1.13.0/src/tests.rs`: (expected, input). -/
def lossyTests : List (String × String) := [
  ("a", r"a"),
  ("�", r"\xFF"),
  ("��", r"\xFF\xFF"),
  ("β�", r"\xCE\xB2\xFF"),
  ("☃�", r"\xE2\x98\x83\xFF"),
  ("𝝱�", r"\xF0\x9D\x9D\xB1\xFF"),
  ("��", r"\xCE\xF0"),
  ("��", r"\xCE\xFF"),
  ("��", r"\xE2\x98\xF0"),
  ("��", r"\xE2\x98\xFF"),
  ("�", r"\xF0\x9D\x9D"),
  ("��", r"\xF0\x9D\x9D\xF0"),
  ("��", r"\xF0\x9D\x9D\xFF"),
  ("�", r"\xCE"),
  ("a�", r"a\xCE"),
  ("�", r"\xE2\x98"),
  ("a�", r"a\xE2\x98"),
  ("�", r"\xF0\x9D\x9C"),
  ("a�", r"a\xF0\x9D\x9C"),
  ("a���z", r"a\xED\xA0\x80z"),
  ("☃βツ�", r"\xe2\x98\x83\xce\xb2\xe3\x83\x84\xFF"),
  ("a���b", r"\x61\xF1\x80\x80\xE1\x80\xC2\x62")
]

def charsTest : TestM Unit := do
  for (expected, input) in lossyTests do
    let bs := B input
    checkEq s!"chars {input}" (Utf8.chars bs).toList expected.toList
    checkEq s!"char_indices {input}" ((Utf8.charIndices bs).map (·.2.2)).toList expected.toList
    -- chars().rev(): decode from the back.
    let mut rev := #[]
    let mut e := bs.size
    for _ in [0:bs.size] do
      if e == 0 then break
      let (ch, size) := Utf8.decodeLastLossy bs 0 e
      rev := rev.push ch
      e := e - size
    checkEq s!"chars.rev {input}" rev.toList expected.toList.reverse

def toStrLossyTest : TestM Unit := do
  for (expected, input) in lossyTests do
    checkEq s!"to_str_lossy {input}" (ByteSlice.toStrLossy (B input)) expected

def linesIteration : TestM Unit := do
  let t (name : String) (actual : Array ByteArray) (expected : List String) : TestM Unit :=
    checkEq s!"lines_iteration {name}" (actual.toList.map (·.toList))
      (expected.map (·.toUTF8.toList))
  let L (s : String) := ByteSlice.lines s.toUTF8
  let LT (s : String) := ByteSlice.linesWithTerminator s.toUTF8
  t "Lines empty" (L "") []
  t "LWT empty" (LT "") []
  t "Lines \\n" (L "\n") [""]
  t "Lines \\r\\n" (L "\r\n") [""]
  t "LWT \\n" (LT "\n") ["\n"]
  t "Lines a" (L "a") ["a"]
  t "LWT a" (LT "a") ["a"]
  t "Lines abc" (L "abc") ["abc"]
  t "LWT abc" (LT "abc") ["abc"]
  t "Lines abc\\n" (L "abc\n") ["abc"]
  t "Lines abc\\r\\n" (L "abc\r\n") ["abc"]
  t "LWT abc\\n" (LT "abc\n") ["abc\n"]
  t "Lines abc\\n\\n" (L "abc\n\n") ["abc", ""]
  t "LWT abc\\n\\n" (LT "abc\n\n") ["abc\n", "\n"]
  t "Lines abc\\n\\ndef" (L "abc\n\ndef") ["abc", "", "def"]
  t "LWT abc\\n\\ndef" (LT "abc\n\ndef") ["abc\n", "\n", "def"]
  t "Lines abc\\n\\ndef\\n" (L "abc\n\ndef\n") ["abc", "", "def"]
  t "LWT abc\\n\\ndef\\n" (LT "abc\n\ndef\n") ["abc\n", "\n", "def\n"]
  t "Lines \\na\\nb\\n" (L "\na\nb\n") ["", "a", "b"]
  t "LWT \\na\\nb\\n" (LT "\na\nb\n") ["\n", "a\n", "b\n"]
  t "Lines \\n\\n\\n" (L "\n\n\n") ["", "", ""]
  t "LWT \\n\\n\\n" (LT "\n\n\n") ["\n", "\n", "\n"]

def escapeTest : TestM Unit := do
  let cases : List (String × ByteArray) := [
    (r"a", "a".toUTF8),
    (r"\\x61", "\\x61".toUTF8),
    (r"a", B r"\x61"),
    (r"~", B r"\x7E"),
    (r"\x7F", B r"\x7F"),
    (r"\n", "\n".toUTF8),
    (r"\r", "\r".toUTF8),
    (r"\t", "\t".toUTF8),
    (r"\\", "\\".toUTF8),
    (r"\0", B r"\x00"),
    (r"\0", B r"\x00"),
    (r"\x88", B r"\x88"),
    (r"\x8F", B r"\x8F"),
    (r"\xF8", B r"\xF8"),
    (r"\xFF", B r"\xFF"),
    (r"\xE2", B r"\xE2"),
    (r"\xE2\x98", B r"\xE2\x98"),
    (r"☃", B r"\xE2\x98\x83"),
    (r"\xF0", B r"\xF0"),
    (r"\xF0\x9F", B r"\xF0\x9F"),
    (r"\xF0\x9F\x92", B r"\xF0\x9F\x92"),
    (r"💩", B r"\xF0\x9F\x92\xA9")]
  for (expected, input) in cases do
    checkEq s!"escape {expected}" (Escape.escapeBytes input) expected

def unescapeTest : TestM Unit := do
  let cases : List (ByteArray × String) := [
    ("a".toUTF8, r"a"),
    ("\\x61".toUTF8, r"\\x61"),
    ("a".toUTF8, r"\x61"),
    ("~".toUTF8, r"\x7E"),
    (B r"\x7F", r"\x7F"),
    ("\n".toUTF8, r"\n"),
    ("\r".toUTF8, r"\r"),
    ("\t".toUTF8, r"\t"),
    ("\\".toUTF8, r"\\"),
    (B r"\x00", r"\0"),
    (B r"\x00", r"\x00"),
    (B r"\x88", r"\x88"),
    (B r"\x8F", r"\x8F"),
    (B r"\xF8", r"\xF8"),
    (B r"\xFF", r"\xFF"),
    (B r"\xE2", r"\xE2"),
    (B r"\xE2\x98", r"\xE2\x98"),
    ("☃".toUTF8, r"\xE2\x98\x83"),
    (B r"\xF0", r"\xf0"),
    (B r"\xF0\x9F", r"\xf0\x9f"),
    (B r"\xF0\x9F\x92", r"\xf0\x9f\x92"),
    ("💩".toUTF8, r"\xf0\x9f\x92\xa9")]
  for (expected, input) in cases do
    checkEq s!"unescape {input}" (Escape.unescapeBytes input).toList expected.toList

def unescapeWeird : TestM Unit := do
  let cases : List (String × String) := [
    ("\\", r"\"),
    ("\\", r"\\"),
    ("\\x", r"\x"),
    ("\\xA", r"\xA"),
    ("\\xZ", r"\xZ"),
    ("\\xZZ", r"\xZZ"),
    ("\\i", r"\i"),
    ("\\u", r"\u"),
    ("\\u{2603}", r"\u{2603}")]
  for (expected, input) in cases do
    checkEq s!"unescape_weird {input}" (Escape.unescapeBytes input).toList expected.toUTF8.toList

/-- The doc examples of the ported functions in `utf8.rs` and `ext_slice.rs`. -/
def docExamples : TestM Unit := do
  -- utf8.rs: decode, decode_last, Utf8Error
  checkEq "doc decode valid" (Utf8.decode (B r"\xE2\x98\x83")) (some '☃', 3)
  checkEq "doc decode incomplete" (Utf8.decode (B r"\xE2\x98")) (none, 2)
  let mixed := B r"\xE2\x98\x83\xFF\xF0\x9D\x9E\x83\xE2\x98\x61"
  checkEq "doc decode loop" ((decodeAll mixed).map (·.getD '�')) ['☃', '�', '𝞃', '�', 'a']
  checkEq "doc decode_last valid" (Utf8.decodeLast (B r"\xE2\x98\x83")) (some '☃', 3)
  checkEq "doc decode_last incomplete" (Utf8.decodeLast (B r"\xE2\x98")) (none, 2)
  checkEq "doc decode_last loop" ((decodeAllLast mixed).map (·.getD '�'))
    ['a', '�', '𝞃', '�', '☃']
  checkEq "doc Utf8Error eof" (err (B r"foobar\xF1\x80\x80")) (utf8e 6)
  checkEq "doc Utf8Error prefix" (err (B r"foobar\xF1\x80\x80quux")) (utf8e2 6 3)
  checkEq "doc Utf8Error two bytes" (err (B r"foobar\xFF\xFFquux")) (utf8e2 6 1)
  checkEq "doc Utf8Error at end" (err (B r"foobar\xFF")) (utf8e2 6 1)
  -- ext_slice.rs
  checkEq "doc to_str_lossy valid" (ByteSlice.toStrLossy "☃βツ".toUTF8) "☃βツ"
  checkEq "doc to_str_lossy FF" (ByteSlice.toStrLossy ("☃βツ".toUTF8.push 0xFF)) "☃βツ�"
  checkEq "doc to_str_lossy maximal subparts"
    (ByteSlice.toStrLossy (B r"\x61\xF1\x80\x80\xE1\x80\xC2\x62")) "a���b"
  let s := "foo bar baz".toUTF8
  checkEq "doc find foo" (ByteSlice.find s "foo".toUTF8) (some 0)
  checkEq "doc find bar" (ByteSlice.find s "bar".toUTF8) (some 4)
  checkEq "doc find quux" (ByteSlice.find s "quux".toUTF8) none
  checkEq "doc rfind foo" (ByteSlice.rfind s "foo".toUTF8) (some 0)
  checkEq "doc rfind bar" (ByteSlice.rfind s "bar".toUTF8) (some 4)
  checkEq "doc rfind ba" (ByteSlice.rfind s "ba".toUTF8) (some 8)
  checkEq "doc rfind quux" (ByteSlice.rfind s "quux".toUTF8) none
  checkEq "doc find_iter" (ByteSlice.findIter "foo bar foo foo quux foo".toUTF8 "foo".toUTF8)
    #[0, 8, 12, 21]
  checkEq "doc find_iter empty" (ByteSlice.findIter "foo".toUTF8 .empty) #[0, 1, 2, 3]
  checkEq "doc find_iter empty empty" (ByteSlice.findIter .empty .empty) #[0]
  checkEq "doc find_byte z" (ByteSlice.findByte s 'z'.toUInt8) (some 10)
  checkEq "doc find_byte y" (ByteSlice.findByte s 'y'.toUInt8) none
  checkEq "doc rfind_byte z" (ByteSlice.rfindByte s 'z'.toUInt8) (some 10)
  checkEq "doc rfind_byte y" (ByteSlice.rfindByte s 'y'.toUInt8) none
  let rep (h n r : String) := (ByteSlice.replace h.toUTF8 n.toUTF8 r.toUTF8).toList
  checkEq "doc replace" (rep "this is old" "old" "new") "this is new".toUTF8.toList
  checkEq "doc replace no match" (rep "this is old" "nada nada" "limonada") "this is old".toUTF8.toList
  checkEq "doc replace empty" (rep "foo" "" "Z") "ZfZoZoZ".toUTF8.toList
  let text := "foo\n\nbar\r\nbaz\n\n\nquux".toUTF8
  checkEq "doc lines" ((ByteSlice.lines text).toList.map (·.toList))
    (["foo", "", "bar", "baz", "", "", "quux"].map (·.toUTF8.toList))
  checkEq "doc lines_with_terminator" ((ByteSlice.linesWithTerminator text).toList.map (·.toList))
    (["foo\n", "\n", "bar\r\n", "baz\n", "\n", "\n", "quux"].map (·.toUTF8.toList))
  let ws := " foo\tbar\t \n".toUTF8
  checkEq "doc trim" (ByteSlice.trim ws).toList "foo\tbar".toUTF8.toList
  checkEq "doc trim_start" (ByteSlice.trimStart ws).toList "foo\tbar\t \n".toUTF8.toList
  checkEq "doc trim_end" (ByteSlice.trimEnd ws).toList " foo\tbar".toUTF8.toList

/-- Checks not in the Rust sources, for behaviour the ported tests leave open. -/
def extraChecks : TestM Unit := do
  -- trim removes all 25 `White_Space` characters and nothing else.
  let ws := "\t\n\x0B\x0C\r \u0085          \
           　"
  checkEq "trim every White_Space" (ByteSlice.trim (ws ++ "x" ++ ws).toUTF8).toList "x".toUTF8.toList
  let notWs := "​᠎﻿"
  checkEq "trim keeps non-White_Space" (ByteSlice.trim notWs.toUTF8).toList notWs.toUTF8.toList
  checkEq "trim stops at invalid UTF-8" (ByteSlice.trim (B r" \xFF ")).toList (B r"\xFF").toList
  -- After `\x`, an invalid character is consumed as itself and does not start an escape.
  checkEq "unescape \\x\\n" (Escape.unescapeBytes r"\x\n").toList "\\x\\n".toUTF8.toList
  checkEq "unescape \\xA\\n" (Escape.unescapeBytes r"\xA\n").toList "\\xA\\n".toUTF8.toList
  -- Space is not printable for escape_bytes.
  checkEq "escape space" (Escape.escapeBytes " ".toUTF8) r"\x20"
  -- escape then unescape is the identity on bytes.
  let all := ByteArray.mk ((List.range 256).map (·.toUInt8)).toArray
  checkEq "unescape (escape all bytes)" (Escape.unescapeBytes (Escape.escapeBytes all)).toList all.toList

/-- `decode`, `decodeLast` and `validate` agree with `String.fromUTF8?` on the encodings of the
scalar values at the 1, 2, 3 and 4 byte boundaries, and on encodings just outside them
(overlong forms, surrogates, past U+10FFFF). -/
def fromUtf8Agreement : TestM Unit := do
  let boundaries : List (Nat × Nat) := [
    (0x0, 1), (0x1, 1), (0x7E, 1), (0x7F, 1),
    (0x80, 2), (0x81, 2), (0x7FE, 2), (0x7FF, 2),
    (0x800, 3), (0x801, 3), (0xD7FF, 3), (0xE000, 3), (0xFFFD, 3), (0xFFFF, 3),
    (0x10000, 4), (0x10001, 4), (0x10FFFE, 4), (0x10FFFF, 4)]
  for (n, len) in boundaries do
    let c := Char.ofNat n
    let enc := c.toString.toUTF8
    let name := s!"U+{n}"
    checkEq s!"encoding length {name}" enc.size len
    checkEq s!"fromUTF8? {name}" (String.fromUTF8? enc) (some c.toString)
    checkEq s!"decode {name}" (Utf8.decode enc) (some c, len)
    checkEq s!"decode_last {name}" (Utf8.decodeLast enc) (some c, len)
    checkEq s!"validate {name}" (err enc) none
  let invalid := [r"\xC0\x80", r"\xC1\xBF", r"\xE0\x80\x80", r"\xE0\x9F\xBF", r"\xED\xA0\x80",
    r"\xED\xBF\xBF", r"\xF0\x80\x80\x80", r"\xF0\x8F\xBF\xBF", r"\xF4\x90\x80\x80",
    r"\xF5\x80\x80\x80", r"\x80", r"\xBF", r"\xFE", r"\xFF"]
  for s in invalid do
    let bs := B s
    checkEq s!"fromUTF8? rejects {s}" (String.fromUTF8? bs).isSome false
    checkEq s!"decode rejects {s}" (Utf8.decode bs).1 none
    checkEq s!"decode_last rejects {s}" (Utf8.decodeLast bs).1 none
    checkEq s!"validate rejects {s}" (err bs).isSome true

/-- `validate_all_codepoints`, plus `decode` and `decodeLast` of every scalar value's
encoding. One check per function, counting mismatches. -/
def allCodepoints : TestM Unit := do
  let mut badValidate := 0
  let mut badDecode := 0
  let mut badDecodeLast := 0
  for n in [0:0x110000] do
    if 0xD800 ≤ n && n ≤ 0xDFFF then continue
    let c := Char.ofNat n
    let enc := c.toString.toUTF8
    if (err enc).isSome then badValidate := badValidate + 1
    if Utf8.decode enc != (some c, enc.size) then badDecode := badDecode + 1
    if Utf8.decodeLast enc != (some c, enc.size) then badDecodeLast := badDecodeLast + 1
  checkEq "validate_all_codepoints" badValidate 0
  checkEq "decode all codepoints" badDecode 0
  checkEq "decode_last all codepoints" badDecodeLast 0

/-- On random short byte strings drawn from bytes at the UTF-8 class boundaries, `validate`
accepts exactly what `String.fromUTF8?` accepts, and `toStrLossy` of a valid string is that
string. -/
def randomAgreement : TestM Unit := do
  let alphabet : Array UInt8 := #[0x00, 0x41, 0x7F, 0x80, 0x8F, 0x90, 0x9F, 0xA0, 0xBF, 0xC0,
    0xC1, 0xC2, 0xDF, 0xE0, 0xE1, 0xED, 0xEE, 0xEF, 0xF0, 0xF1, 0xF4, 0xF5, 0xFF]
  let mut g : Rng := {}
  let mut mismatches := 0
  for _ in [0:20000] do
    let (len, g1) := g.below 9; g := g1
    let mut bs := ByteArray.empty
    for _ in [0:len] do
      let (k, g1) := g.below alphabet.size; g := g1
      bs := bs.push alphabet[k]!
    let lean := String.fromUTF8? bs
    if (err bs).isNone != lean.isSome then mismatches := mismatches + 1
    if let some s := lean then
      if ByteSlice.toStrLossy bs != s then mismatches := mismatches + 1
  checkEq "validate agrees with fromUTF8? on 20000 random inputs" mismatches 0

def run : TestM Unit := do
  validateMultipleCodepoints
  validateErrors
  decodeValid
  decodeInvalid
  decodeLossy
  decodeLastInvalid
  decodeLastLossy
  charsTest
  toStrLossyTest
  linesIteration
  escapeTest
  unescapeTest
  unescapeWeird
  docExamples
  extraChecks
  fromUtf8Agreement
  allCodepoints
  randomAgreement

end Tests.Bstr
