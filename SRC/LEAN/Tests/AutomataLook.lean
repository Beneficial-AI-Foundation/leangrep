import CODE.Leangrep.RegexAutomata.Util.Look
import Tests.Harness

/-!
Suite `automata-look` (PLAN.md P3.2, P3.3): the tests of
`regex-automata-0.4.15/src/util/look.rs`, through `LookMatcher.matches` as the Rust
`testlook!` macro does: every assertion test (P3.2: line, text and ASCII word; P3.3: Unicode
word) and the `LookSet` tests.

In the haystacks, `𝛃` (`\xF0\x9D\x9B\x83`) is in `\w` and `𐆀` (`\xF0\x90\x86\x80`) is not.
-/
namespace Tests.AutomataLook
open Leangrep.RegexSyntax.Hir (Look LookSet)
open Leangrep.RegexAutomata.Util.Look (LookMatcher)

def testlook (look : Look) (haystack : String) (pos : Nat) : Bool :=
  LookMatcher.new.matches look haystack.toUTF8 pos

/-- One `assert!(testlook!(..))` (expected `true`) or `assert!(!testlook!(..))` per case. -/
def cases (name : String) (look : Look) (cs : List (String × Nat × Bool)) : TestM Unit := do
  for (haystack, pos, expected) in cs do
    checkEq s!"{name} {repr haystack} {pos}" (testlook look haystack pos) expected

def lookMatchesStartLine : TestM Unit :=
  cases "look_matches_start_line" .startLF [
    ("", 0, true), ("\n", 0, true), ("\n", 1, true), ("a", 0, true), ("\na", 1, true),
    ("a", 1, false), ("a\na", 1, false)]

def lookMatchesEndLine : TestM Unit :=
  cases "look_matches_end_line" .endLF [
    ("", 0, true), ("\n", 1, true), ("\na", 0, true), ("\na", 2, true), ("a\na", 1, true),
    ("a", 0, false), ("\na", 1, false), ("a\na", 0, false), ("a\na", 2, false)]

def lookMatchesStartText : TestM Unit :=
  cases "look_matches_start_text" .start [
    ("", 0, true), ("\n", 0, true), ("a", 0, true),
    ("\n", 1, false), ("\na", 1, false), ("a", 1, false), ("a\na", 1, false)]

def lookMatchesEndText : TestM Unit :=
  cases "look_matches_end_text" .end [
    ("", 0, true), ("\n", 1, true), ("\na", 2, true),
    ("\na", 0, false), ("a\na", 1, false), ("a", 0, false), ("\na", 1, false),
    ("a\na", 0, false), ("a\na", 2, false)]

def lookMatchesWordUnicode : TestM Unit :=
  cases "look_matches_word_unicode" .wordUnicode [
    -- Simple ASCII word boundaries.
    ("a", 0, true), ("a", 1, true), ("a ", 1, true), (" a ", 1, true), (" a ", 2, true),
    -- Unicode word boundaries with a non-ASCII codepoint.
    ("𝛃", 0, true), ("𝛃", 4, true), ("𝛃 ", 4, true), (" 𝛃 ", 1, true), (" 𝛃 ", 5, true),
    -- Unicode word boundaries between non-ASCII codepoints.
    ("𝛃𐆀", 0, true), ("𝛃𐆀", 4, true),
    -- Non word boundaries for ASCII.
    ("", 0, false), ("ab", 1, false), ("a ", 2, false), (" a ", 0, false), (" a ", 3, false),
    -- Non word boundaries with a non-ASCII codepoint.
    ("𝛃b", 4, false), ("𝛃 ", 5, false), (" 𝛃 ", 0, false), (" 𝛃 ", 6, false),
    ("𝛃", 1, false), ("𝛃", 2, false), ("𝛃", 3, false),
    -- Non word boundaries with non-ASCII codepoints.
    ("𝛃𐆀", 1, false), ("𝛃𐆀", 2, false), ("𝛃𐆀", 3, false), ("𝛃𐆀", 5, false),
    ("𝛃𐆀", 6, false), ("𝛃𐆀", 7, false), ("𝛃𐆀", 8, false)]

def lookMatchesWordUnicodeNegate : TestM Unit :=
  cases "look_matches_word_unicode_negate" .wordUnicodeNegate [
    ("a", 0, false), ("a", 1, false), ("a ", 1, false), (" a ", 1, false), (" a ", 2, false),
    ("𝛃", 0, false), ("𝛃", 4, false), ("𝛃 ", 4, false), (" 𝛃 ", 1, false), (" 𝛃 ", 5, false),
    ("𝛃𐆀", 0, false), ("𝛃𐆀", 4, false),
    ("", 0, true), ("ab", 1, true), ("a ", 2, true), (" a ", 0, true), (" a ", 3, true),
    ("𝛃b", 4, true), ("𝛃 ", 5, true), (" 𝛃 ", 0, true), (" 𝛃 ", 6, true),
    -- These don't match because they could otherwise return an offset that splits the UTF-8
    -- encoding of a codepoint.
    ("𝛃", 1, false), ("𝛃", 2, false), ("𝛃", 3, false),
    ("𝛃𐆀", 1, false), ("𝛃𐆀", 2, false), ("𝛃𐆀", 3, false), ("𝛃𐆀", 5, false),
    ("𝛃𐆀", 6, false), ("𝛃𐆀", 7, false),
    -- But this one does, since 𐆀 isn't a word codepoint, and 8 is the end of the haystack.
    ("𝛃𐆀", 8, true)]

def lookMatchesWordAscii : TestM Unit :=
  cases "look_matches_word_ascii" .wordAscii [
    -- Simple ASCII word boundaries.
    ("a", 0, true), ("a", 1, true), ("a ", 1, true), (" a ", 1, true), (" a ", 2, true),
    -- Unicode word boundaries with a non-ASCII codepoint: not ASCII boundaries.
    ("𝛃", 0, false), ("𝛃", 4, false), ("𝛃 ", 4, false), (" 𝛃 ", 1, false), (" 𝛃 ", 5, false),
    -- Unicode word boundaries between non-ASCII codepoints.
    ("𝛃𐆀", 0, false), ("𝛃𐆀", 4, false),
    -- Non word boundaries for ASCII.
    ("", 0, false), ("ab", 1, false), ("a ", 2, false), (" a ", 0, false), (" a ", 3, false),
    -- Non word boundaries with a non-ASCII codepoint.
    ("𝛃b", 4, true), ("𝛃 ", 5, false), (" 𝛃 ", 0, false), (" 𝛃 ", 6, false),
    ("𝛃", 1, false), ("𝛃", 2, false), ("𝛃", 3, false),
    -- Non word boundaries with non-ASCII codepoints.
    ("𝛃𐆀", 1, false), ("𝛃𐆀", 2, false), ("𝛃𐆀", 3, false), ("𝛃𐆀", 5, false),
    ("𝛃𐆀", 6, false), ("𝛃𐆀", 7, false), ("𝛃𐆀", 8, false)]

def lookMatchesWordAsciiNegate : TestM Unit :=
  cases "look_matches_word_ascii_negate" .wordAsciiNegate [
    ("a", 0, false), ("a", 1, false), ("a ", 1, false), (" a ", 1, false), (" a ", 2, false),
    ("𝛃", 0, true), ("𝛃", 4, true), ("𝛃 ", 4, true), (" 𝛃 ", 1, true), (" 𝛃 ", 5, true),
    ("𝛃𐆀", 0, true), ("𝛃𐆀", 4, true),
    ("", 0, true), ("ab", 1, true), ("a ", 2, true), (" a ", 0, true), (" a ", 3, true),
    ("𝛃b", 4, false), ("𝛃 ", 5, true), (" 𝛃 ", 0, true), (" 𝛃 ", 6, true),
    ("𝛃", 1, true), ("𝛃", 2, true), ("𝛃", 3, true),
    ("𝛃𐆀", 1, true), ("𝛃𐆀", 2, true), ("𝛃𐆀", 3, true), ("𝛃𐆀", 5, true),
    ("𝛃𐆀", 6, true), ("𝛃𐆀", 7, true), ("𝛃𐆀", 8, true)]

def lookMatchesWordStartAscii : TestM Unit :=
  cases "look_matches_word_start_ascii" .wordStartAscii [
    ("a", 0, true), ("a", 1, false), ("a ", 1, false), (" a ", 1, true), (" a ", 2, false),
    ("𝛃", 0, false), ("𝛃", 4, false), ("𝛃 ", 4, false), (" 𝛃 ", 1, false), (" 𝛃 ", 5, false),
    ("𝛃𐆀", 0, false), ("𝛃𐆀", 4, false),
    ("", 0, false), ("ab", 1, false), ("a ", 2, false), (" a ", 0, false), (" a ", 3, false),
    ("𝛃b", 4, true), ("b𝛃", 1, false), ("𝛃 ", 5, false), (" 𝛃 ", 0, false),
    (" 𝛃 ", 6, false), ("𝛃", 1, false), ("𝛃", 2, false), ("𝛃", 3, false),
    ("𝛃𐆀", 1, false), ("𝛃𐆀", 2, false), ("𝛃𐆀", 3, false), ("𝛃𐆀", 5, false),
    ("𝛃𐆀", 6, false), ("𝛃𐆀", 7, false), ("𝛃𐆀", 8, false)]

def lookMatchesWordEndAscii : TestM Unit :=
  cases "look_matches_word_end_ascii" .wordEndAscii [
    ("a", 0, false), ("a", 1, true), ("a ", 1, true), (" a ", 1, false), (" a ", 2, true),
    ("𝛃", 0, false), ("𝛃", 4, false), ("𝛃 ", 4, false), (" 𝛃 ", 1, false), (" 𝛃 ", 5, false),
    ("𝛃𐆀", 0, false), ("𝛃𐆀", 4, false),
    ("", 0, false), ("ab", 1, false), ("a ", 2, false), (" a ", 0, false), (" a ", 3, false),
    ("𝛃b", 4, false), ("b𝛃", 1, true), ("𝛃 ", 5, false), (" 𝛃 ", 0, false),
    (" 𝛃 ", 6, false), ("𝛃", 1, false), ("𝛃", 2, false), ("𝛃", 3, false),
    ("𝛃𐆀", 1, false), ("𝛃𐆀", 2, false), ("𝛃𐆀", 3, false), ("𝛃𐆀", 5, false),
    ("𝛃𐆀", 6, false), ("𝛃𐆀", 7, false), ("𝛃𐆀", 8, false)]

def lookMatchesWordStartUnicode : TestM Unit :=
  cases "look_matches_word_start_unicode" .wordStartUnicode [
    ("a", 0, true), ("a", 1, false), ("a ", 1, false), (" a ", 1, true), (" a ", 2, false),
    ("𝛃", 0, true), ("𝛃", 4, false), ("𝛃 ", 4, false), (" 𝛃 ", 1, true), (" 𝛃 ", 5, false),
    ("𝛃𐆀", 0, true), ("𝛃𐆀", 4, false),
    ("", 0, false), ("ab", 1, false), ("a ", 2, false), (" a ", 0, false), (" a ", 3, false),
    ("𝛃b", 4, false), ("b𝛃", 1, false), ("𝛃 ", 5, false), (" 𝛃 ", 0, false),
    (" 𝛃 ", 6, false), ("𝛃", 1, false), ("𝛃", 2, false), ("𝛃", 3, false),
    ("𝛃𐆀", 1, false), ("𝛃𐆀", 2, false), ("𝛃𐆀", 3, false), ("𝛃𐆀", 5, false),
    ("𝛃𐆀", 6, false), ("𝛃𐆀", 7, false), ("𝛃𐆀", 8, false)]

def lookMatchesWordEndUnicode : TestM Unit :=
  cases "look_matches_word_end_unicode" .wordEndUnicode [
    ("a", 0, false), ("a", 1, true), ("a ", 1, true), (" a ", 1, false), (" a ", 2, true),
    ("𝛃", 0, false), ("𝛃", 4, true), ("𝛃 ", 4, true), (" 𝛃 ", 1, false), (" 𝛃 ", 5, true),
    ("𝛃𐆀", 0, false), ("𝛃𐆀", 4, true),
    ("", 0, false), ("ab", 1, false), ("a ", 2, false), (" a ", 0, false), (" a ", 3, false),
    ("𝛃b", 4, false), ("b𝛃", 1, false), ("𝛃 ", 5, false), (" 𝛃 ", 0, false),
    (" 𝛃 ", 6, false), ("𝛃", 1, false), ("𝛃", 2, false), ("𝛃", 3, false),
    ("𝛃𐆀", 1, false), ("𝛃𐆀", 2, false), ("𝛃𐆀", 3, false), ("𝛃𐆀", 5, false),
    ("𝛃𐆀", 6, false), ("𝛃𐆀", 7, false), ("𝛃𐆀", 8, false)]

def lookMatchesWordStartHalfAscii : TestM Unit :=
  cases "look_matches_word_start_half_ascii" .wordStartHalfAscii [
    ("a", 0, true), ("a", 1, false), ("a ", 1, false), (" a ", 1, true), (" a ", 2, false),
    ("𝛃", 0, true), ("𝛃", 4, true), ("𝛃 ", 4, true), (" 𝛃 ", 1, true), (" 𝛃 ", 5, true),
    ("𝛃𐆀", 0, true), ("𝛃𐆀", 4, true),
    ("", 0, true), ("ab", 1, false), ("a ", 2, true), (" a ", 0, true), (" a ", 3, true),
    ("𝛃b", 4, true), ("b𝛃", 1, false), ("𝛃 ", 5, true), (" 𝛃 ", 0, true), (" 𝛃 ", 6, true),
    ("𝛃", 1, true), ("𝛃", 2, true), ("𝛃", 3, true),
    ("𝛃𐆀", 1, true), ("𝛃𐆀", 2, true), ("𝛃𐆀", 3, true), ("𝛃𐆀", 5, true),
    ("𝛃𐆀", 6, true), ("𝛃𐆀", 7, true), ("𝛃𐆀", 8, true)]

def lookMatchesWordEndHalfAscii : TestM Unit :=
  cases "look_matches_word_end_half_ascii" .wordEndHalfAscii [
    ("a", 0, false), ("a", 1, true), ("a ", 1, true), (" a ", 1, false), (" a ", 2, true),
    ("𝛃", 0, true), ("𝛃", 4, true), ("𝛃 ", 4, true), (" 𝛃 ", 1, true), (" 𝛃 ", 5, true),
    ("𝛃𐆀", 0, true), ("𝛃𐆀", 4, true),
    ("", 0, true), ("ab", 1, false), ("a ", 2, true), (" a ", 0, true), (" a ", 3, true),
    ("𝛃b", 4, false), ("b𝛃", 1, true), ("𝛃 ", 5, true), (" 𝛃 ", 0, true), (" 𝛃 ", 6, true),
    ("𝛃", 1, true), ("𝛃", 2, true), ("𝛃", 3, true),
    ("𝛃𐆀", 1, true), ("𝛃𐆀", 2, true), ("𝛃𐆀", 3, true), ("𝛃𐆀", 5, true),
    ("𝛃𐆀", 6, true), ("𝛃𐆀", 7, true), ("𝛃𐆀", 8, true)]

def lookMatchesWordStartHalfUnicode : TestM Unit :=
  cases "look_matches_word_start_half_unicode" .wordStartHalfUnicode [
    ("a", 0, true), ("a", 1, false), ("a ", 1, false), (" a ", 1, true), (" a ", 2, false),
    ("𝛃", 0, true), ("𝛃", 4, false), ("𝛃 ", 4, false), (" 𝛃 ", 1, true), (" 𝛃 ", 5, false),
    ("𝛃𐆀", 0, true), ("𝛃𐆀", 4, false),
    ("", 0, true), ("ab", 1, false), ("a ", 2, true), (" a ", 0, true), (" a ", 3, true),
    ("𝛃b", 4, false), ("b𝛃", 1, false), ("𝛃 ", 5, true), (" 𝛃 ", 0, true), (" 𝛃 ", 6, true),
    ("𝛃", 1, false), ("𝛃", 2, false), ("𝛃", 3, false),
    ("𝛃𐆀", 1, false), ("𝛃𐆀", 2, false), ("𝛃𐆀", 3, false), ("𝛃𐆀", 5, false),
    ("𝛃𐆀", 6, false), ("𝛃𐆀", 7, false), ("𝛃𐆀", 8, true)]

def lookMatchesWordEndHalfUnicode : TestM Unit :=
  cases "look_matches_word_end_half_unicode" .wordEndHalfUnicode [
    ("a", 0, false), ("a", 1, true), ("a ", 1, true), (" a ", 1, false), (" a ", 2, true),
    ("𝛃", 0, false), ("𝛃", 4, true), ("𝛃 ", 4, true), (" 𝛃 ", 1, false), (" 𝛃 ", 5, true),
    ("𝛃𐆀", 0, false), ("𝛃𐆀", 4, true),
    ("", 0, true), ("ab", 1, false), ("a ", 2, true), (" a ", 0, true), (" a ", 3, true),
    ("𝛃b", 4, false), ("b𝛃", 1, false), ("𝛃 ", 5, true), (" 𝛃 ", 0, true), (" 𝛃 ", 6, true),
    ("𝛃", 1, false), ("𝛃", 2, false), ("𝛃", 3, false),
    ("𝛃𐆀", 1, false), ("𝛃𐆀", 2, false), ("𝛃𐆀", 3, false), ("𝛃𐆀", 5, false),
    ("𝛃𐆀", 6, false), ("𝛃𐆀", 7, false), ("𝛃𐆀", 8, true)]

def lookSet : TestM Unit := do
  let mut f : LookSet := default
  for look in [Look.start, .end, .startLF, .endLF, .wordUnicode, .wordUnicodeNegate,
      .wordAscii, .wordAsciiNegate] do
    check s!"look_set default !contains {repr look}" (!f.contains look)
  -- Insert then remove each assertion, in the Rust test's order.
  for look in [Look.start, .end, .startLF, .endLF, .startCRLF, .endCRLF, .wordUnicode,
      .wordUnicodeNegate, .wordAscii, .wordAsciiNegate, .wordStartAscii, .wordEndAscii,
      .wordStartUnicode, .wordEndUnicode, .wordStartHalfAscii, .wordEndHalfAscii,
      .wordStartHalfUnicode, .wordEndHalfUnicode] do
    f := f.insert look
    check s!"look_set insert {repr look}" (f.contains look)
    f := f.remove look
    check s!"look_set remove {repr look}" (!f.contains look)

def lookSetIter : TestM Unit := do
  checkEq "look_set_iter empty" LookSet.empty.iter.length 0
  checkEq "look_set_iter full" LookSet.full.iter.length 18
  checkEq "look_set_iter two" (LookSet.empty.insert .startLF |>.insert .wordUnicode).iter.length 2
  checkEq "look_set_iter StartLF" (LookSet.empty.insert .startLF).iter.length 1
  checkEq "look_set_iter WordAsciiNegate" (LookSet.empty.insert .wordAsciiNegate).iter.length 1
  checkEq "look_set_iter WordEndHalfUnicode"
    (LookSet.empty.insert .wordEndHalfUnicode).iter.length 1

def lookSetDebug : TestM Unit := do
  checkEq "look_set_debug empty" (toString LookSet.empty) "∅"
  checkEq "look_set_debug full" (toString LookSet.full) "Az^$rRbB𝛃𝚩<>〈〉◁▷◀▶"

/-- Not a Rust test: the `LookMatcher` doc example, without the PikeVM. With NUL as the line
terminator, `(?m:^)` and `(?m:$)` hold around NUL and no longer around `\n`; the CRLF anchors
ignore the setting. -/
def lineTerminator : TestM Unit := do
  let nul := LookMatcher.new.setLineTerminator 0
  checkEq "get_line_terminator default" LookMatcher.new.getLineTerminator '\n'.toUInt8
  checkEq "get_line_terminator NUL" nul.getLineTerminator 0
  let z := "\x00abc\x00".toUTF8
  let n := "\nabc\n".toUTF8
  checkEq "NUL startLF after NUL" (nul.matches .startLF z 1) true
  checkEq "NUL endLF before NUL" (nul.matches .endLF z 4) true
  checkEq "NUL startLF after \\n" (nul.matches .startLF n 1) false
  checkEq "NUL endLF before \\n" (nul.matches .endLF n 4) false
  checkEq "NUL startCRLF after \\n" (nul.matches .startCRLF n 1) true
  checkEq "NUL endCRLF before \\n" (nul.matches .endCRLF n 4) true

/-- Not a Rust test: the CRLF anchors, which no Rust test in `look.rs` covers, and
`matchesSet`. -/
def crlfAndSets : TestM Unit := do
  let m := LookMatcher.new
  let h := "a\r\nb\rc\nd".toUTF8  -- offsets: a0 \r1 \n2 b3 \r4 c5 \n6 d7, size 8
  -- startCRLF: start, after \n, after \r unless \n follows.
  let starts := (List.range 9).filter fun i => m.matches .startCRLF h i
  checkEq "startCRLF positions" starts [0, 3, 5, 7]
  -- endCRLF: end, before \r, before \n unless \r precedes.
  let ends := (List.range 9).filter fun i => m.matches .endCRLF h i
  checkEq "endCRLF positions" ends [1, 4, 6, 8]
  checkEq "matches_set empty" (m.matchesSet LookSet.empty "ab".toUTF8 1) true
  let s := LookSet.empty.insert .startLF |>.insert .wordStartAscii
  checkEq "matches_set both hold" (m.matchesSet s "x\nab".toUTF8 2) true
  checkEq "matches_set one fails" (m.matchesSet s "x\n ab".toUTF8 2) false
  checkEq "matches_set other fails" (m.matchesSet s "xab".toUTF8 1) false

/-- Not a Rust test (`util/utf8.rs` has none): `decode` and `decodeLast`, including the quirk
that `decodeLast` does not check where the scalar value it backs up to ends. -/
def utf8Decode : TestM Unit := do
  let d (bs : List UInt8) (start stop : Nat) := Leangrep.RegexAutomata.Util.Utf8.decode ⟨bs.toArray⟩ start stop
  let dl (bs : List UInt8) (start stop : Nat) := Leangrep.RegexAutomata.Util.Utf8.decodeLast ⟨bs.toArray⟩ start stop
  let fmt : Option (Except UInt8 Char) → String
    | none => "None"
    | some (.ok c) => s!"Ok({c})"
    | some (.error b) => s!"Err({b})"
  let snow := [0xE2, 0x98, 0x83]  -- ☃
  checkEq "decode empty" (fmt (d [] 0 0)) "None"
  checkEq "decode empty range" (fmt (d snow 2 2)) "None"
  checkEq "decode ascii" (fmt (d [0x61, 0x62] 0 2)) "Ok(a)"
  checkEq "decode snowman" (fmt (d snow 0 3)) "Ok(☃)"
  checkEq "decode 4-byte" (fmt (d [0xF0, 0x9D, 0x9B, 0x83] 0 4)) "Ok(𝛃)"
  checkEq "decode truncated by stop" (fmt (d snow 0 2)) "Err(226)"
  checkEq "decode continuation" (fmt (d snow 1 3)) "Err(152)"
  checkEq "decode invalid leading" (fmt (d [0xFF] 0 1)) "Err(255)"
  checkEq "decode C0 overlong" (fmt (d [0xC0, 0x80] 0 2)) "Err(192)"
  checkEq "decode surrogate" (fmt (d [0xED, 0xA0, 0x80] 0 3)) "Err(237)"
  checkEq "decode F5" (fmt (d [0xF5, 0x80, 0x80, 0x80] 0 4)) "Err(245)"
  checkEq "decodeLast empty" (fmt (dl [] 0 0)) "None"
  checkEq "decodeLast ascii" (fmt (dl [0x61, 0x62] 0 2)) "Ok(b)"
  checkEq "decodeLast snowman" (fmt (dl ([0x61] ++ snow) 0 4)) "Ok(☃)"
  checkEq "decodeLast truncated" (fmt (dl snow 0 2)) "Err(152)"
  checkEq "decodeLast range start" (fmt (dl snow 1 3)) "Err(131)"
  checkEq "decodeLast lone continuation" (fmt (dl [0x80] 0 1)) "Err(128)"
  -- Backs up over the stray 0x80 to `a` and decodes it: the quirk.
  checkEq "decodeLast a then continuation" (fmt (dl [0x61, 0x80] 0 2)) "Ok(a)"
  -- Backs up over the stray 0x80 and both continuation bytes, then decodes `☃` from 0.
  checkEq "decodeLast quirk" (fmt (dl (snow ++ [0x80]) 0 4)) "Ok(☃)"
  -- Five continuation bytes: backs up only three, lands on one, fails.
  checkEq "decodeLast stops after 3" (fmt (dl [0xE2, 0x80, 0x80, 0x80, 0x80] 0 5)) "Err(128)"

/-- Not a Rust test: the example in Rust's comment on `is_word_unicode_negate`, `\b\w+\b`
matching `abc` in `\xFFabc\xFF`; and `\B` and the half assertions inside invalid UTF-8.
Every expected list was printed by regex-automata 0.4.15's `LookMatcher` (session 22). -/
def invalidUtf8 : TestM Unit := do
  let m := LookMatcher.new
  let h : ByteArray := ⟨#[0xFF, 0x61, 0x62, 0x63, 0xFF]⟩
  let at? (look : Look) := (List.range 6).filter fun i => m.matches look h i
  checkEq "\\b in \\xFFabc\\xFF" (at? .wordUnicode) [1, 4]
  checkEq "\\B in \\xFFabc\\xFF" (at? .wordUnicodeNegate) [2, 3]
  checkEq "\\b{start} in \\xFFabc\\xFF" (at? .wordStartUnicode) [1]
  checkEq "\\b{end} in \\xFFabc\\xFF" (at? .wordEndUnicode) [4]
  checkEq "\\b{start-half} in \\xFFabc\\xFF" (at? .wordStartHalfUnicode) [0]
  checkEq "\\b{end-half} in \\xFFabc\\xFF" (at? .wordEndHalfUnicode) [5]
  -- Truncated `𝛃` (3 of 4 bytes) then `a`: it decodes from none of its offsets.
  let t : ByteArray := ⟨#[0xF0, 0x9D, 0x9B, 0x61]⟩
  let atT (look : Look) := (List.range 5).filter fun i => m.matches look t i
  checkEq "\\b in truncated 𝛃 a" (atT .wordUnicode) [3, 4]
  checkEq "\\B in truncated 𝛃 a" (atT .wordUnicodeNegate) []
  -- The `decodeLast` quirk, seen through look-around: at 4, the left side of `☃\x80`
  -- decodes as `☃` (not a word), so `\B` and the start half hold at the end.
  let q : ByteArray := ⟨#[0xE2, 0x98, 0x83, 0x80]⟩
  let atQ (look : Look) := (List.range 5).filter fun i => m.matches look q i
  checkEq "\\B in ☃\\x80" (atQ .wordUnicodeNegate) [0, 4]
  checkEq "\\b{start-half} in ☃\\x80" (atQ .wordStartHalfUnicode) [0, 3, 4]
  -- Backs up three bytes at most: at 5, the left side starts on a continuation byte.
  let e : ByteArray := ⟨#[0xE2, 0x80, 0x80, 0x80, 0x80]⟩
  let atE (look : Look) := (List.range 6).filter fun i => m.matches look e i
  checkEq "\\b{start-half} in \\xE2\\x80x4" (atE .wordStartHalfUnicode) [0, 3, 4]

namespace Decoding
open Leangrep.RegexAutomata.Util
open Leangrep.RegexSyntax

/-- The Unicode word assertions as they were before P12.9's ASCII byte checks: every side
decoded, and the `\w` table searched for every scalar value. The oracle of `asciiByteChecks`. -/
def word (ch : Char) : Bool := UnicodeTables.contains UnicodeTables.perlWord.get ch

def fwd (h : ByteArray) (pos : Nat) : Bool :=
  match Utf8.decode h pos with
  | some (.ok ch) => word ch
  | _ => false

def rev (h : ByteArray) (pos start : Nat) : Bool :=
  match Utf8.decodeLast h start pos with
  | some (.ok ch) => word ch
  | _ => false

def «matches» (look : Look) (h : ByteArray) (pos start : Nat) : Bool :=
  match look with
  | .wordUnicode => rev h pos start != fwd h pos
  | .wordStartUnicode => !rev h pos start && fwd h pos
  | .wordEndUnicode => rev h pos start && !fwd h pos
  | .wordUnicodeNegate =>
    let b : Option Bool :=
      if pos == start then some false else
      match Utf8.decodeLast h start pos with
      | some (.ok ch) => some (word ch)
      | _ => none
    let a : Option Bool :=
      if pos ≥ h.size then some false else
      match Utf8.decode h pos with
      | some (.ok ch) => some (word ch)
      | _ => none
    match b, a with
    | some b, some a => b == a
    | _, _ => false
  | .wordStartHalfUnicode =>
    pos == start ||
      match Utf8.decodeLast h start pos with
      | some (.ok ch) => !word ch
      | _ => false
  | .wordEndHalfUnicode =>
    pos ≥ h.size ||
      match Utf8.decode h pos with
      | some (.ok ch) => !word ch
      | _ => false
  | _ => false  -- unreachable in the test: only the six Unicode word assertions are asked

end Decoding

/-- The pieces of `asciiByteChecks`' haystacks: ASCII word and non-word bytes, 0x7F, `é` and
`𝛃` (words), `☃` (not), their bytes alone (truncated leads, stray continuations), 0x80, 0xFF. -/
def lookPieces : Array (Array UInt8) := #[
  #[0x61], #[0x5A], #[0x30], #[0x5F], #[0x20], #[0x2D], #[0x0A], #[0x7F], #[0x00],
  #[0xC3, 0xA9], #[0xF0, 0x9D, 0x9B, 0x83], #[0xE2, 0x98, 0x83],
  #[0xC3], #[0xA9], #[0xF0, 0x9D], #[0xE2, 0x98], #[0x9B, 0x83], #[0x80], #[0xFF]]

/-- P12.9: the six Unicode word assertions through `LookMatcher.matches` against `Decoding` at
every position (the end included) of 800 fixed-seed haystacks, from start 0 and from a random
start (a word byte may sit just before it). -/
def asciiByteChecks : TestM Unit := do
  let looks : List Look := [.wordUnicode, .wordUnicodeNegate, .wordStartUnicode,
    .wordEndUnicode, .wordStartHalfUnicode, .wordEndHalfUnicode]
  let m := LookMatcher.new
  let mut g : Rng := ⟨1299⟩
  let mut positions := 0
  for _ in [0:800] do
    let (n, g1) := g.below 12; g := g1
    let mut h := ByteArray.empty
    for _ in [0:n] do
      let (i, g2) := g.below lookPieces.size; g := g2
      h := lookPieces[i]!.foldl ByteArray.push h
    let (r, g3) := g.below (h.size + 1); g := g3
    for start in [0, r] do
      for pos in [start:h.size + 1] do
        positions := positions + 1
        for look in looks do
          checkEq s!"{repr look} {h.toList} start {start} pos {pos}"
            (m.matches look h pos start) (Decoding.matches look h pos start)
  check s!"asciiByteChecks: at least 10,000 positions ({positions})" (positions ≥ 10000)

def run : TestM Unit := do
  lookMatchesStartLine
  lookMatchesEndLine
  lookMatchesStartText
  lookMatchesEndText
  lookMatchesWordUnicode
  lookMatchesWordAscii
  lookMatchesWordUnicodeNegate
  lookMatchesWordAsciiNegate
  lookMatchesWordStartAscii
  lookMatchesWordEndAscii
  lookMatchesWordStartUnicode
  lookMatchesWordEndUnicode
  lookMatchesWordStartHalfAscii
  lookMatchesWordEndHalfAscii
  lookMatchesWordStartHalfUnicode
  lookMatchesWordEndHalfUnicode
  lookSet
  lookSetIter
  lookSetDebug
  lineTerminator
  crlfAndSets
  utf8Decode
  invalidUtf8
  asciiByteChecks

end Tests.AutomataLook
