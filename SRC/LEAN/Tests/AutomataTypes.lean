import CODE.Leangrep.RegexAutomata.Api
import Tests.Harness

/-!
Suite `automata-types` (PLAN.md P1.4): the doc examples of `Input`, `Anchored`, `Match` and
`PatternSet` in `regex-automata-0.4.15/src/util/search.rs` that need no regex engine, checks
of `Span`, `HalfMatch` and the primitives, and the configuration defaults.

The examples of `Input::span`, `Input::anchored`, `Input::earliest` and `MatchKind` run a
PikeVM; they belong to the engine tasks (P3.9 and later).
-/
namespace Tests.AutomataTypes
open Leangrep.RegexAutomata

def foobar : Input := Input.new "foobar".toUTF8

def inputExamples : TestM Unit := do
  -- Input::range
  checkEq "range default" foobar.getRange (0, 6)
  checkEq "range 2..=4" (foobar.setRange 2 5).getRange (2, 5)
  -- Input::set_span
  checkEq "set_span" (foobar.setSpan ⟨2, 4⟩).getRange (2, 4)
  -- Input::set_range
  checkEq "set_range 2..=4" (foobar.setRange 2 5).getRange (2, 5)
  checkEq "set_range 6.." (foobar.setRange 6).getRange (6, 6)
  -- Input::set_start, set_end
  checkEq "set_start" (foobar.setStart 5).getRange (5, 6)
  checkEq "set_end" (foobar.setEnd 5).getRange (0, 5)
  -- Input::set_anchored, get_anchored
  checkEq "get_anchored default" foobar.getAnchored .no
  let pid := PatternID.must 5
  checkEq "set_anchored" (foobar.setAnchored (.pattern pid)).getAnchored (.pattern pid)
  -- Input::set_earliest, get_earliest
  checkEq "get_earliest default" foobar.getEarliest false
  checkEq "set_earliest" (foobar.setEarliest true).getEarliest true
  -- Input::haystack, start, end, get_span
  checkEq "haystack" foobar.haystack.toList "foobar".toUTF8.toList
  checkEq "start" foobar.start 0
  checkEq "start span 2..4" (foobar.setSpan ⟨2, 4⟩).start 2
  checkEq "end" foobar.end 6
  checkEq "end span 2..4" (foobar.setSpan ⟨2, 4⟩).end 4
  checkEq "get_span" foobar.getSpan ⟨0, 6⟩
  -- Input::is_done
  checkEq "is_done" foobar.isDone false
  checkEq "is_done start 6" (foobar.setStart 6).isDone false
  checkEq "is_done start 7" (foobar.setStart 7).isDone true
  -- Input::is_char_boundary
  let snowman := Input.new "☃".toUTF8
  for (offset, expected) in [(0, true), (1, false), (2, false), (3, true), (4, false)] do
    checkEq s!"is_char_boundary {offset}" (snowman.isCharBoundary offset) expected

def anchoredExamples : TestM Unit := do
  -- Anchored::is_anchored
  checkEq "is_anchored No" Anchored.no.isAnchored false
  checkEq "is_anchored Yes" Anchored.yes.isAnchored true
  checkEq "is_anchored Pattern" (Anchored.pattern PatternID.ZERO).isAnchored true
  -- Anchored::pattern
  checkEq "pattern No" Anchored.no.pattern? none
  checkEq "pattern Yes" Anchored.yes.pattern? none
  let pid := PatternID.must 5
  checkEq "pattern Pattern" (Anchored.pattern pid).pattern? (some pid)

def matchExamples : TestM Unit := do
  -- Match::new
  let m := Match.new PatternID.ZERO ⟨5, 10⟩
  checkEq "Match::new pattern" m.pattern.asUsize 0
  checkEq "Match::new start" m.start 5
  checkEq "Match::new end" m.end 10
  -- Match::must
  let m := Match.must 3 ⟨5, 10⟩
  checkEq "Match::must pattern" m.pattern.asUsize 3
  checkEq "Match::must start" m.start 5
  checkEq "Match::must end" m.end 10
  checkEq "Match len" m.len 5
  checkEq "Match is_empty" m.isEmpty false
  checkEq "Match range" m.range (5, 10)
  checkEq "Match empty" (Match.must 0 ⟨4, 4⟩).isEmpty true
  -- HalfMatch
  let h := HalfMatch.must 2 7
  checkEq "HalfMatch pattern" h.pattern (PatternID.must 2)
  checkEq "HalfMatch offset" h.offset 7
  checkEq "HalfMatch new" (HalfMatch.new (PatternID.must 2) 7) h

def patternSetExample : TestM Unit := do
  let pid1 := PatternID.must 5
  let pid2 := PatternID.must 8
  let set := PatternSet.new 10
  let (set, new1) := set.insert pid1
  let (set, new2) := set.insert pid2
  checkEq "insert new" (new1, new2) (true, true)
  checkEq "contains pid1" (set.contains pid1) true
  checkEq "contains pid2" (set.contains pid2) true
  checkEq "iter" (set.iter.map (·.asUsize)) [5, 8]
  checkEq "len" set.len 2
  checkEq "insert again" (set.insert pid1).2 false
  checkEq "contains beyond capacity" (set.contains (PatternID.must 10)) false
  checkEq "try_insert beyond capacity"
    (match set.tryInsert (PatternID.must 10) with | .error e => some e.capacity | .ok _ => none)
    (some 10)
  let set := set.clear
  checkEq "clear is_empty" set.isEmpty true
  checkEq "clear capacity" set.capacity 10
  checkEq "is_full" ((PatternSet.new 1).insert PatternID.ZERO).1.isFull true

def spanChecks : TestM Unit := do
  let s : Span := ⟨3, 7⟩
  checkEq "span len" s.len 4
  checkEq "span is_empty" s.isEmpty false
  checkEq "span empty when start ≥ end" (Span.mk 7 3).isEmpty true
  checkEq "span len saturates" (Span.mk 7 3).len 0
  checkEq "span contains start" (s.contains 3) true
  -- As in Rust, `contains` includes the end offset.
  checkEq "span contains end" (s.contains 7) true
  checkEq "span contains past end" (s.contains 8) false
  checkEq "empty span contains nothing" ((Span.mk 3 3).contains 3) false
  checkEq "span offset" (s.offset 10) ⟨13, 17⟩
  checkEq "span range" s.range (3, 7)

def primitiveChecks : TestM Unit := do
  checkEq "PatternID::MAX" PatternID.MAX.asUsize 2147483646
  checkEq "PatternID::LIMIT" PatternID.LIMIT 2147483647
  checkEq "StateID::MAX" StateID.MAX.asU32 2147483646
  checkEq "PatternID::new max ok" ((PatternID.new 2147483646).toOption.map (·.asUsize)) (some 2147483646)
  checkEq "PatternID::new too big"
    (match PatternID.new 2147483647 with | .error e => some e.attempted | .ok _ => none)
    (some 2147483647)
  checkEq "StateID::new" ((StateID.new 7).toOption.map (·.asUsize)) (some 7)
  checkEq "one_more" (PatternID.must 4).oneMore 5
  checkEq "PatternID repr" (toString (repr (PatternID.must 5))) "PatternID(5)"
  check "PatternID ordering" (compare (PatternID.must 1) (PatternID.must 2) == .lt)

def configDefaults : TestM Unit := do
  -- util::syntax::Config::new
  let s : SyntaxConfig := {}
  checkEq "syntax case_insensitive" s.caseInsensitive false
  checkEq "syntax multi_line" s.multiLine false
  checkEq "syntax dot_matches_new_line" s.dotMatchesNewLine false
  checkEq "syntax crlf" s.crlf false
  checkEq "syntax line_terminator" s.lineTerminator 0x0A
  checkEq "syntax swap_greed" s.swapGreed false
  checkEq "syntax ignore_whitespace" s.ignoreWhitespace false
  checkEq "syntax unicode" s.unicode true
  checkEq "syntax utf8" s.utf8 true
  checkEq "syntax nest_limit" s.nestLimit 250
  checkEq "syntax octal" s.octal false
  -- meta::Config getters with nothing set
  let c : Config := {}
  checkEq "meta match_kind" c.matchKind .leftmostFirst
  checkEq "meta utf8_empty" c.utf8Empty true
  checkEq "meta nfa_size_limit" c.nfaSizeLimit (some 10485760)
  checkEq "meta onepass_size_limit" c.onepassSizeLimit (some 1048576)
  checkEq "meta hybrid_cache_capacity" c.hybridCacheCapacity 2097152
  checkEq "meta dfa_size_limit" c.dfaSizeLimit (some 40960)
  checkEq "meta dfa_state_limit" c.dfaStateLimit (some 30)
  checkEq "meta line_terminator" c.lineTerminator 0x0A
  checkEq "MatchKind default" (default : MatchKind) .leftmostFirst

def matchErrorMessages : TestM Unit := do
  checkEq "quit message" (toString (MatchError.quit 0xFF 5))
    "quit search after observing byte \\xFF at offset 5"
  checkEq "quit space" (toString (MatchError.quit 0x20 0))
    "quit search after observing byte ' ' at offset 0"
  checkEq "gave up" (toString (MatchError.gaveUp 3)) "gave up searching at offset 3"
  checkEq "unsupported pattern" (toString (MatchError.unsupportedAnchored (.pattern (PatternID.must 2))))
    "anchored searches for a specific pattern (2) are not supported or enabled"

def run : TestM Unit := do
  inputExamples
  anchoredExamples
  matchExamples
  patternSetExample
  spanChecks
  primitiveChecks
  configDefaults
  matchErrorMessages

end Tests.AutomataTypes
