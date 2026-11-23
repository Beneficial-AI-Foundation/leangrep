import Leangrep.RegexAutomata
import Tests.Harness
import Tests.AutomataMetaHybrid

/-!
Suite `automata-meta` (PLAN.md P3.11): the doc examples of
`regex-automata-0.4.15/src/meta/regex.rs`, its one unit test
(`regression_suffix_literal_count`), and `RegexAutomata.api`.

Not ported: the examples of `split`, `splitn` and `which_overlapping_matches` (not ported,
`Meta/Regex.lean` header), and the second half of the `earliest` example (`abc|b` gives
`0..3` in Rust because a literal strategy, not the PikeVM, answers it; Rust's meta suite
blacklists earliest offsets for the same reason).
-/
namespace Tests.AutomataMeta
open Tests
open Leangrep.RegexAutomata (Input Match HalfMatch PatternID Api api SyntaxConfig)
open Leangrep.RegexAutomata.Meta (Regex BuildError)
open Leangrep.RegexAutomata.Util (Captures)

def b (s : String) : ByteArray := s.toUTF8

/-- Run `k` on the regex, or fail `name` with the build error. -/
def withRe (name : String) (r : Except BuildError Regex) (k : Regex → TestM Unit) : TestM Unit :=
  match r with
  | .ok re => k re
  | .error e => fail s!"automata-meta/{name}" (toString e)

def docs : TestM Unit := do
  withRe "is_match" (Regex.new r"^[0-9]{4}-[0-9]{2}-[0-9]{2}$") fun re =>
    check "automata-meta/is_match/date" (re.isMatch (.new (b "2010-03-14")))
  withRe "input" (Regex.new r"\bfoo\b") fun re => do
    checkEq "automata-meta/input/range"
      (re.find ((Input.new (b "xx foo xx")).setRange 3 |>.setAnchored .yes)) (some (Match.must 0 ⟨3, 6⟩))
    checkEq "automata-meta/input/context"
      (re.find ((Input.new (b "xxfoo xx")).setRange 2 |>.setAnchored .yes)) none
    checkEq "automata-meta/input/sliced"
      (re.find ((Input.new (b "foo xx")).setAnchored .yes)) (some (Match.must 0 ⟨0, 3⟩))
  withRe "earliest" (Regex.new r"[a-z]{3}|b") fun re =>
    checkEq "automata-meta/earliest" (re.find ((Input.new (b "abc")).setEarliest true))
      (some (Match.must 0 ⟨1, 2⟩))
  withRe "line_terminator"
      (Regex.builder.syntax { multiLine := true } |>.configure { lineTerminator := 0 } |>.build r"^foo$")
      fun re =>
    checkEq "automata-meta/line_terminator" (re.find (.new (b "\x00foo\x00"))) (some (Match.must 0 ⟨1, 4⟩))
  withRe "crlf" (Regex.new r"(?Rm)^foo$") fun re =>
    checkEq "automata-meta/crlf" (re.find (.new (b "\r\nfoo\r\n"))) (some (Match.must 0 ⟨2, 5⟩))
  withRe "new_many" (Regex.newMany #[r"[[:space:]]", r"[A-Za-z0-9][A-Za-z0-9_]+", r"->", r"."]) fun re =>
    checkEq "automata-meta/new_many"
      ((re.findIter (.new (b "fn is_boss(bruce: i32, springsteen: String) -> bool;"))).toArray.map
        fun m => (m.pattern.asUsize, m.start, m.end))
      #[(1, 0, 2), (0, 2, 3), (1, 3, 10), (3, 10, 11), (1, 11, 16), (3, 16, 17), (0, 17, 18),
        (1, 18, 21), (3, 21, 22), (0, 22, 23), (1, 23, 34), (3, 34, 35), (0, 35, 36),
        (1, 36, 42), (3, 42, 43), (0, 43, 44), (2, 44, 46), (0, 46, 47), (1, 47, 51),
        (3, 51, 52)]
  checkEq "automata-meta/new_many/error"
    (match Regex.newMany #["a", "b", r"\p{Foo}", "c"] with
     | .error e => e.pattern.map (·.asUsize) | .ok _ => none) (some 2)
  -- Not from Rust: a parse error (the example's `\p{Foo}` fails in translation) names its
  -- pattern too, and parse errors come before translation errors of earlier patterns.
  checkEq "automata-meta/new_many/parse-error"
    (match Regex.newMany #["a", r"\p{Foo}", "(", "c"] with
     | .error e => e.pattern.map (·.asUsize) | .ok _ => none) (some 2)
  withRe "new_many/empty" (Regex.newMany #[]) fun re =>
    checkEq "automata-meta/new_many/empty" (re.find (.new (b ""))) none
  -- Rust's example: `\pL` fails at 20 KiB, because the reverse NFA (built for the DFAs)
  -- exceeds it.
  checkEq "automata-meta/nfa_size_limit"
    (Regex.builder.configure { nfaSizeLimit := some (20 * 1024) } |>.build r"\pL" |>.isOk) false
  -- Not from Rust: with `hybrid(false).dfa(false)` no reverse NFA is built, and the forward
  -- NFA fails at 16 KiB and builds at 20 KiB (a throwaway Rust program, session 30).
  let sizeError (kib : Nat) : Option (Option Nat) :=
    let cfg : Leangrep.RegexAutomata.Config := { nfaSizeLimit := some (kib * 1024), hybrid := false, dfa := false }
    match Regex.builder.configure cfg |>.build r"\pL" with
    | .error e => some e.sizeLimit
    | .ok _ => none
  checkEq "automata-meta/nfa_size_limit/forward" [sizeError 16, sizeError 20]
    [some (some 16384), none]
  withRe "is_match" (Regex.new "foo[0-9]+bar") fun re =>
    checkEq "automata-meta/is_match" (re.isMatch (.new (b "foo12345bar")), re.isMatch (.new (b "foobar")))
      (true, false)
  let snow := (Input.new (b "☃")).setSpan ⟨1, 2⟩
  withRe "utf8_empty" (Regex.new "a*") fun re =>
    checkEq "automata-meta/utf8_empty/yes" (re.isMatch snow, re.find snow) (false, none)
  withRe "utf8_empty" (Regex.builder.configure { utf8Empty := false } |>.build "a*") fun re =>
    checkEq "automata-meta/utf8_empty/no" (re.isMatch snow, re.find snow)
      (true, some (Match.must 0 ⟨1, 1⟩))
  let crlf := (Input.new (b "\r\n")).setSpan ⟨1, 1⟩
  withRe "crlf_anchor" (Regex.new r"(?Rm:$)") fun re =>
    checkEq "automata-meta/crlf_anchor/R" (re.isMatch crlf) false
  withRe "crlf_anchor" (Regex.new r"(?m:$)") fun re =>
    checkEq "automata-meta/crlf_anchor/m" (re.isMatch crlf) true
  withRe "find" (Regex.new "foo[0-9]+") fun re =>
    checkEq "automata-meta/find" (re.find (.new (b "foo12345"))) (some (Match.must 0 ⟨0, 8⟩))
  withRe "captures" (Regex.new r"^([0-9]{4})-([0-9]{2})-([0-9]{2})$") fun re => do
    let caps := re.captures (.new (b "2010-03-14")) re.createCaptures
    checkEq "automata-meta/captures" (caps.isMatch, caps.getGroup 1, caps.getGroup 2, caps.getGroup 3)
      (true, some ⟨0, 4⟩, some ⟨5, 7⟩, some ⟨8, 10⟩)
  let foos := Input.new (b "foo1 foo12 foo123")
  withRe "find_iter" (Regex.new "foo[0-9]+") fun re =>
    checkEq "automata-meta/find_iter" (re.findIter foos).toArray
      #[Match.must 0 ⟨0, 4⟩, Match.must 0 ⟨5, 10⟩, Match.must 0 ⟨11, 17⟩]
  withRe "captures_iter" (Regex.new "foo(?P<numbers>[0-9]+)") fun re =>
    checkEq "automata-meta/captures_iter"
      ((re.capturesIter foos).toArray.map (·.getGroupByName "numbers"))
      #[some ⟨3, 4⟩, some ⟨8, 10⟩, some ⟨14, 17⟩]
  let sam := Input.new (b "one of the chief characters, Samwise the Brave")
  withRe "search" (Regex.new r"Samwise|Sam") fun re => do
    checkEq "automata-meta/search" (re.search sam) (some (Match.must 0 ⟨29, 36⟩))
    checkEq "automata-meta/search_half" (re.searchHalf sam) (some (HalfMatch.must 0 36))
    checkEq "automata-meta/search_with" (Id.run ((re.searchWith sam).run' re.createCache))
      (some (Match.must 0 ⟨29, 36⟩))
    checkEq "automata-meta/search_half_with" (Id.run ((re.searchHalfWith sam).run' re.createCache))
      (some (HalfMatch.must 0 36))
  withRe "search_captures" (Regex.newMany #["[a-z0-9]{6}", "[a-z][a-z0-9]{5}"]) fun re => do
    let hay := b "foo123"
    checkEq "automata-meta/search_captures/any" (re.searchCaptures (.new hay) re.createCaptures).getMatch
      (some (Match.must 0 ⟨0, 6⟩))
    let input := (Input.new hay).setAnchored (.pattern (PatternID.must 1))
    let caps := (re.searchCapturesWith input re.createCaptures).run' re.createCache
    checkEq "automata-meta/search_captures/pattern" caps.getMatch (some (Match.must 1 ⟨0, 6⟩))
  withRe "search_captures" (Regex.new r"\b[0-9]{3}\b") fun re => do
    let hay := b "foo123bar"
    checkEq "automata-meta/search_captures/sub-slice"
      (re.searchCaptures (.new (hay.extract 3 6)) re.createCaptures).getMatch (some (Match.must 0 ⟨0, 3⟩))
    checkEq "automata-meta/search_captures/range"
      (re.searchCaptures ((Input.new hay).setRange 3 6) re.createCaptures).getMatch none
  withRe "search_slots" (Regex.newMany #[r"\pL+", r"\d+"]) fun re => do
    let (pid, slots) := re.searchSlots (.new (b "!@#123")) (Array.replicate 4 none)
    checkEq "automata-meta/search_slots" (pid, slots[2]!, slots[3]!) (some (PatternID.must 1), some 3, some 6)
  withRe "group_info" (Regex.new r"(?<first>[A-Z][a-z]+) (?<last>[A-Z][a-z]+)") fun re => do
    let hay := Input.new (b "Bruce Springsteen")
    let all := re.captures hay (Captures.all re.groupInfo)
    checkEq "automata-meta/group_info/all"
      (all.getMatch, all.getGroupByName "first", all.getGroupByName "last")
      (some (Match.must 0 ⟨0, 17⟩), some ⟨0, 5⟩, some ⟨6, 17⟩)
    let ms := re.captures hay (Captures.matches re.groupInfo)
    checkEq "automata-meta/group_info/matches"
      (ms.getMatch, ms.getGroupByName "first", ms.getGroupByName "last")
      (some (Match.must 0 ⟨0, 17⟩), none, none)
    let empty := re.captures hay (Captures.empty re.groupInfo)
    checkEq "automata-meta/group_info/empty"
      (empty.isMatch, empty.pattern, empty.getMatch, empty.getGroupByName "first")
      (true, some PatternID.ZERO, none, none)
  withRe "ascii_word" (Regex.new r"(?-u)m\w+\s+m\w+") fun re =>
    checkEq "automata-meta/ascii_word" (re.search (.new (b "crazy janey and her mission man")))
      (some (Match.must 0 ⟨20, 31⟩))
  checkEq "automata-meta/pattern_len"
    ([#[r"(?m)^[a-z]$"], #[], #["a", "b", "c"]].map fun ps => (Regex.newMany ps).toOption.map (·.patternLen))
    [some 1, some 0, some 3]
  let one := [("a", 1, some 1), ("(a)", 2, some 2), ("(a)|(b)", 3, some 2), ("(a)(b)|(c)(d)", 5, some 3),
    ("(a)|b", 2, none), ("a|(b)", 2, none), ("(b)*", 2, none), ("(b)+", 2, some 2)]
  for (p, len, slen) in one do
    withRe "captures_len" (Regex.new p) fun re =>
      checkEq s!"automata-meta/captures_len/{p}" (re.capturesLen, re.staticCapturesLen) (len, slen)
  let many := [(#["a", "b"], 2, some 1), (#["(a)", "(b)"], 4, some 2),
    (#["(a)|(b)", "(c)|(d)"], 6, some 2), (#["(a)(b)|(c)(d)", "(x)(y)"], 8, some 3),
    (#["(a)", "b"], 3, none), (#["a", "(b)"], 3, none), (#["(a)", "(b)*"], 4, none),
    (#["(a)+", "(b)+"], 4, some 2)]
  for (ps, len, slen) in many do
    withRe "captures_len" (Regex.newMany ps) fun re =>
      checkEq s!"automata-meta/captures_len/{ps}" (re.capturesLen, re.staticCapturesLen) (len, slen)
  -- `regression_suffix_literal_count`
  withRe "regression" (Regex.new r"[a-zA-Z]+ing") fun re =>
    checkEq "automata-meta/regression_suffix_literal_count" (re.findIter (.new (b "tingling"))).toArray.size 1

/-- `isImpossible` answers for anchored and length-bounded patterns without searching; each
answer must be the one the search gives. -/
def impossible : TestM Unit := do
  for (p, hay, start, stop, anchored, want) in [
      ("^abc", "xabc", 1, 4, false, false), ("^abc", "abc", 0, 3, false, true),
      ("abc$", "abcx", 0, 3, false, false), ("abc$", "xabc", 0, 4, false, true),
      ("abcd", "abcd", 0, 3, false, false), ("abcd", "abcd", 0, 4, false, true),
      ("a{2,3}$", "aaaa", 0, 4, true, false), ("a{2,3}$", "aaaa", 1, 4, true, true),
      ("a{2,3}$", "aaaa", 0, 4, false, true), ("a*$", "aaaa", 0, 4, true, true)] do
    withRe "impossible" (Regex.new p) fun re => do
      let input := (Input.new (b hay)).setRange start stop |>.setAnchored (if anchored then .yes else .no)
      checkEq s!"automata-meta/impossible/{p}/{hay}/{start}..{stop}/{anchored}"
        (re.info.isImpossible input, re.isMatch input) (!want, want)

/-- `RegexAutomata.api` reaches the real functions. -/
def apiChecks : TestM Unit := do
  match api.buildMany { caseInsensitive := true } {} #["foo(?<n>[0-9]+)", "bar"] with
  | .error e => fail "automata-meta/api/build_many" (toString e)
  | .ok re =>
    let hay := Input.new (b "BAR foo12")
    checkEq "automata-meta/api/find" (api.find re hay, api.search re hay, api.searchHalf re hay)
      (some (Match.must 1 ⟨0, 3⟩), some (Match.must 1 ⟨0, 3⟩), some (HalfMatch.must 1 3))
    checkEq "automata-meta/api/find_iter" (api.findIter re hay)
      #[Match.must 1 ⟨0, 3⟩, Match.must 0 ⟨4, 9⟩]
    let caps := api.searchCaptures re (hay.setStart 1)
    checkEq "automata-meta/api/search_captures" (caps.getMatch, caps.getGroupByName "n")
      (some (Match.must 0 ⟨4, 9⟩), some ⟨7, 9⟩)
    checkEq "automata-meta/api/info"
      (api.patternLen re, api.capturesLen re, (api.groupInfo re).toIndex PatternID.ZERO "n",
        (api.createCaptures re).slots.size, api.isMatch re (.new (b "baz")))
      (2, 3, some 1, 6, false)
  checkEq "automata-meta/api/build/error"
    ((api.build {} {} "a(").toOption.isNone, (api.build { ignoreWhitespace := true } {} "a b").toOption.map
      fun re => api.isMatch re (.new (b "ab"))) (true, some true)
  match Leangrep.RegexSyntax.parse "a+" with
  | .error _ => fail "automata-meta/api/from_hir" "parse failed"
  | .ok hir =>
    checkEq "automata-meta/api/from_hir"
      (((api.buildFromHir {} hir).toOption.map fun re => api.find re (.new (b "xaa"))),
       ((api.buildManyFromHir {} #[hir, hir]).toOption.map api.patternLen))
      (some (some (Match.must 0 ⟨1, 3⟩)), some 2)

/-- `syntax` on the Thompson compiler and the PikeVM builder (ported with `util/syntax.rs`). -/
def pikevmSyntax : TestM Unit := do
  let builder := Leangrep.RegexAutomata.Nfa.Thompson.PikeVM.Builder.new
  match (builder.syntax { caseInsensitive := true, ignoreWhitespace := true }).build "a b" with
  | .error e => fail "automata-meta/pikevm-syntax" (toString e)
  | .ok re =>
    checkEq "automata-meta/pikevm-syntax" (Id.run ((re.find (.new (b "xAB"))).run' re.createCache))
      (some (Match.must 0 ⟨1, 3⟩))

def run : TestM Unit := do
  pikevmSyntax
  docs
  impossible
  apiChecks
  Tests.AutomataMetaHybrid.run

end Tests.AutomataMeta
