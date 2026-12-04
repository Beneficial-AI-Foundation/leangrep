import CODE.Leangrep.Matcher
import CODE.Leangrep.GrepRegex.Api
import CODE.Leangrep.Memchr
import Tests.Harness

/-!
Suite `matcher-types` (PLAN.md P1.5): `Match`, `LineTerminator` and `ByteSet` of
`ripgrep/crates/matcher/src/lib.rs`, from their doc comments and definitions; a toy
`Matcher` instance that uses every default; the grep-regex `Config` defaults.
-/
namespace Tests.MatcherTypes
open Leangrep
open Leangrep.Matcher (Match LineTerminator ByteSet NoCaptures NoError LineMatchKind)

def matchChecks : TestM Unit := do
  -- The doc example of `Match`: slicing `abcdefghi` with 2..5 gives `cde`.
  let m := Match.new 2 5
  let bytes := "abcdefghi".toUTF8
  checkEq "Match index" (bytes.extract m.start m.end).toList "cde".toUTF8.toList
  checkEq "new start" m.start 2
  checkEq "new end" m.end 5
  checkEq "len" m.len 3
  checkEq "is_empty" m.isEmpty false
  checkEq "zero" (Match.zero 7) ⟨7, 7⟩
  checkEq "zero is_empty" (Match.zero 7).isEmpty true
  checkEq "zero len" (Match.zero 7).len 0
  checkEq "with_start" (m.withStart 4) ⟨4, 5⟩
  checkEq "with_start equal to end" (m.withStart 5) ⟨5, 5⟩
  checkEq "with_end" (m.withEnd 9) ⟨2, 9⟩
  checkEq "with_end equal to start" (m.withEnd 2) ⟨2, 2⟩
  checkEq "offset" (m.offset 10) ⟨12, 15⟩
  checkEq "offset zero" (m.offset 0) m
  checkEq "new empty" (Match.new 3 3).isEmpty true

def lineTerminatorChecks : TestM Unit := do
  let nl := LineTerminator.byte '\n'.toUInt8
  checkEq "default is \\n" (default : LineTerminator) nl
  checkEq "byte as_bytes" nl.asBytes.toList [10]
  checkEq "byte as_byte" nl.asByte 10
  checkEq "byte is_crlf" nl.isCrlf false
  checkEq "crlf as_bytes" LineTerminator.crlf.asBytes.toList [13, 10]
  checkEq "crlf as_byte" LineTerminator.crlf.asByte 10
  checkEq "crlf is_crlf" LineTerminator.crlf.isCrlf true
  checkEq "NUL as_bytes" (LineTerminator.byte 0).asBytes.toList [0]
  checkEq "is_suffix" (nl.isSuffix "abc\n".toUTF8) true
  checkEq "is_suffix no" (nl.isSuffix "abc".toUTF8) false
  checkEq "is_suffix empty" (nl.isSuffix ByteArray.empty) false
  checkEq "crlf is_suffix \\r\\n" (LineTerminator.crlf.isSuffix "abc\r\n".toUTF8) true
  -- For CRLF only the final `\n` is checked.
  checkEq "crlf is_suffix lone \\n" (LineTerminator.crlf.isSuffix "abc\n".toUTF8) true
  checkEq "crlf is_suffix \\r" (LineTerminator.crlf.isSuffix "abc\r".toUTF8) false
  checkEq "byte vs crlf" (nl == LineTerminator.crlf) false

def byteSetChecks : TestM Unit := do
  let all := (List.range 256).map (·.toUInt8)
  checkEq "empty contains nothing" (all.filter ByteSet.empty.contains).length 0
  checkEq "full contains everything" (all.filter ByteSet.full.contains).length 256
  let s := ByteSet.empty.add 0 |>.add 63 |>.add 64 |>.add 255
  checkEq "add members" (all.filter s.contains) [0, 63, 64, 255]
  checkEq "add is idempotent" (s.add 63) s
  checkEq "remove" (all.filter (s.remove 63).contains) [0, 64, 255]
  checkEq "remove absent is a no-op" (s.remove 1) s
  let r := ByteSet.empty.addAll 'a'.toUInt8 'z'.toUInt8
  checkEq "add_all count" (all.filter r.contains).length 26
  checkEq "add_all bounds" (r.contains 'a'.toUInt8 && r.contains 'z'.toUInt8) true
  checkEq "add_all outside" (r.contains '`'.toUInt8 || r.contains '{'.toUInt8) false
  checkEq "add_all single" (all.filter (ByteSet.empty.addAll 7 7).contains) [7]
  checkEq "add_all reversed is empty" (all.filter (ByteSet.empty.addAll 9 3).contains) []
  checkEq "add_all whole range" (ByteSet.empty.addAll 0 255) ByteSet.full
  checkEq "remove_all" (all.filter (ByteSet.full.removeAll 1 254).contains) [0, 255]

/-- A matcher for one literal, using every default of the class. -/
structure Substr where
  needle : ByteArray

instance : Matcher Substr NoCaptures NoError Unit where
  newCache _ := ()
  findAt m haystack pos c :=
    (c, .ok ((Memchr.memmem.find haystack m.needle pos).map fun i => Match.new i (i + m.needle.size)))
  newCaptures _ := .ok NoCaptures.new

def matcherDefaults : TestM Unit := do
  let m : Substr := ⟨"bc".toUTF8⟩
  let hay := "abcabc".toUTF8
  let ok {α} [BEq α] : Unit × Except NoError α → α → Bool
    | (_, .ok a), b => a == b
    | (_, .error e), _ => nomatch e
  check "find_at" (ok (Matcher.findAt m hay 2 ()) (some ⟨4, 6⟩))
  check "capture_count default" (Matcher.captureCount m == 0)
  check "capture_index default" (Matcher.captureIndex m "x" == none)
  check "shortest_match_at default" (ok (Matcher.shortestMatchAt m hay 0 ()) (some 3))
  check "shortest_match_at none" (ok (Matcher.shortestMatchAt m hay 5 ()) none)
  check "find_candidate_line default"
    (ok (Matcher.findCandidateLine m hay ()) (some (LineMatchKind.confirmed 3)))
  check "captures_at default" (ok (let (c, r) := Matcher.capturesAt m hay 0 NoCaptures.new (); (c, r.map (·.2))) false)
  check "non_matching_bytes default" (Matcher.nonMatchingBytes m == none)
  check "line_terminator default" (Matcher.lineTerminator m == none)
  check "NoCaptures len" (Matcher.Captures.len NoCaptures.new == 0)
  check "NoCaptures is_empty" (Matcher.Captures.isEmpty NoCaptures.new)

def configDefaults : TestM Unit := do
  -- config.rs `impl Default for Config`
  let c : GrepRegex.Config := {}
  checkEq "case_insensitive" c.caseInsensitive false
  checkEq "case_smart" c.caseSmart false
  checkEq "multi_line" c.multiLine false
  checkEq "dot_matches_new_line" c.dotMatchesNewLine false
  checkEq "swap_greed" c.swapGreed false
  checkEq "ignore_whitespace" c.ignoreWhitespace false
  checkEq "unicode" c.unicode true
  checkEq "octal" c.octal false
  checkEq "size_limit" c.sizeLimit 104857600
  checkEq "dfa_size_limit" c.dfaSizeLimit 1048576000
  checkEq "nest_limit" c.nestLimit 250
  checkEq "line_terminator" c.lineTerminator none
  checkEq "ban" c.ban none
  checkEq "crlf" c.crlf false
  checkEq "word" c.word false
  checkEq "fixed_strings" c.fixedStrings false
  checkEq "whole_line" c.wholeLine false

def run : TestM Unit := do
  matchChecks
  lineTerminatorChecks
  byteSetChecks
  matcherDefaults
  configDefaults

end Tests.MatcherTypes
