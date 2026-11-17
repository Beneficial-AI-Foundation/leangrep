import Leangrep.RegexAutomata.Util.Look
import Tests.Harness

/-!
Suite `automata-look` (PLAN.md P3.2, P3.3): the tests of
`regex-automata-0.4.15/src/util/look.rs`, through `LookMatcher.matches` as the Rust
`testlook!` macro does. P3.2 ports the line, text and ASCII word assertions and the `LookSet`
tests; the six Unicode word tests come with P3.3.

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

def run : TestM Unit := do
  lookMatchesStartLine
  lookMatchesEndLine
  lookMatchesStartText
  lookMatchesEndText
  lookMatchesWordAscii
  lookMatchesWordAsciiNegate
  lookMatchesWordStartAscii
  lookMatchesWordEndAscii
  lookMatchesWordStartHalfAscii
  lookMatchesWordEndHalfAscii
  lookSet
  lookSetIter
  lookSetDebug
  lineTerminator
  crlfAndSets

end Tests.AutomataLook
