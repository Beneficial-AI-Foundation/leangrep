import CODE.Leangrep.Matcher
import CODE.Leangrep.RegexAutomata
import Tests.Harness

/-!
Suite `matcher` (PLAN.md P4.1): the tests of `ripgrep/crates/matcher/tests/test_matcher.rs`
and the `find!` and `interp!` tests of `src/interpolate.rs`.

`tests/util.rs` builds its test matchers on the `regex` crate; here they are built on the
`meta` facade, which is what `regex::bytes::Regex` runs on. As in Rust, they implement only
the required methods plus `captures_at`, `capture_count` and `capture_index`, so the provided
methods are tested through their defaults.
-/
namespace Tests.Matcher
open Tests
open Leangrep
open Leangrep.Matcher (Match NoCaptures NoError Captures)
open Leangrep.Matcher.Interpolate (CaptureRef Ref findCapRef interpolate)
open Leangrep.RegexAutomata (Input PatternID)
open Leangrep.RegexAutomata.Meta (Regex)

/-! ## `tests/util.rs` -/

structure RegexMatcher where
  re : Regex

structure RegexMatcherNoCaps where
  re : Regex

structure RegexCaptures where
  caps : RegexAutomata.Util.Captures

instance : Captures RegexCaptures where
  len c := c.caps.groupInfo.groupLen PatternID.ZERO
  get c i := (c.caps.getGroup i).map fun s => Match.new s.start s.end

private def findAtRe (re : Regex) (haystack : ByteArray) (pos : Nat) : Option Match :=
  (re.find ((Input.new haystack).setRange pos)).map fun m => Match.new m.start m.end

-- Like `tests/util.rs`'s matchers, these have no state: the cache is `Unit` and the searches are
-- the facade's plain ones (P17.6a). The cache's own tests are the counting matcher below.
instance : Leangrep.Matcher RegexMatcher RegexCaptures NoError Unit where
  newCache _ := ()
  findAt m haystack pos c := (c, .ok (findAtRe m.re haystack pos))
  newCaptures m := .ok ⟨m.re.createCaptures⟩
  capturesAt m haystack pos caps c :=
    let r := m.re.searchCaptures ((Input.new haystack).setRange pos) caps.caps
    (c, .ok (⟨r⟩, r.isMatch))
  captureCount m := m.re.capturesLen
  captureIndex m name := m.re.groupInfo.toIndex PatternID.ZERO name

instance : Leangrep.Matcher RegexMatcherNoCaps NoCaptures NoError Unit where
  newCache _ := ()
  findAt m haystack pos c := (c, .ok (findAtRe m.re haystack pos))
  newCaptures _ := .ok NoCaptures.new

/-! ## `tests/test_matcher.rs` -/

def regex (pattern : String) : Regex :=
  match Regex.new pattern with
  | .ok re => re
  | .error e => panic! s!"bad test pattern: {e}" -- unreachable: the test patterns are valid

def matcher (pattern : String) : RegexMatcher := ⟨regex pattern⟩
def matcherNoCaps (pattern : String) : RegexMatcherNoCaps := ⟨regex pattern⟩

def m (start «end» : Nat) : Match := Match.new start «end»

/-- Rust's `unwrap` on a `NoError` result. -/
def ok : Except NoError α → α
  | .ok a => a
  | .error e => nomatch e

/-- `ok` on a result that comes with the (`Unit`) cache. -/
def okc : Unit × Except NoError α → α
  | (_, r) => ok r

def b (s : String) : ByteArray := s.toUTF8

instance : Repr ByteArray := ⟨fun a _ => repr a.toList⟩

/-- The error of `try_find_iter` and `try_captures_iter`. -/
structure MyError where
  deriving BEq, Repr

def find : TestM Unit := do
  let matcher := matcher r"(\w+)\s+(\w+)"
  checkEq "find" (okc (Leangrep.Matcher.find matcher (b " homer simpson ") ())) (some (m 1 14))

def findIter : TestM Unit := do
  let matcher := matcher r"(\w+)\s+(\w+)"
  let collect (goOn : Bool) : StateM (Array Match) (Unit × Except NoError Unit) :=
    Leangrep.Matcher.findIter matcher (b "aa bb cc dd") () fun mat => do
      modify (·.push mat)
      return goOn
  let (r, ms) := (collect true).run #[]
  let () := okc r
  checkEq "find_iter" ms #[m 0 5, m 6 11]
  -- Short circuiting.
  let (r, ms) := (collect false).run #[]
  let () := okc r
  checkEq "find_iter short circuit" ms #[m 0 5]

def tryFindIter : TestM Unit := do
  let matcher := matcher r"(\w+)\s+(\w+)"
  let run : StateM (Array Match) _ :=
    Leangrep.Matcher.tryFindIter matcher (b "aa bb cc dd") () fun mat => do
      if (← get).isEmpty then
        modify (·.push mat)
        return .ok true
      else return .error MyError.mk
  let (r, ms) := run.run #[]
  checkEq "try_find_iter ms" ms #[m 0 5]
  checkEq "try_find_iter error" (match okc r with | .error e => some e | .ok () => none)
    (some MyError.mk)

def shortestMatch : TestM Unit := do
  let matcher := matcher r"a+"
  -- The default defers to `find`.
  checkEq "shortest_match" (okc (Leangrep.Matcher.shortestMatch matcher (b "aaa") ())) (some 3)
  -- The underlying regex is smarter.
  checkEq "regex shortest_match"
    ((matcher.re.searchHalf ((Input.new (b "aaa")).setEarliest true)).map (·.offset)) (some 1)

def captures : TestM Unit := do
  let matcher := matcher r"(?P<a>\w+)\s+(?P<b>\w+)"
  checkEq "capture_count" (Leangrep.Matcher.captureCount matcher) 3
  checkEq "capture_index a" (Leangrep.Matcher.captureIndex matcher "a") (some 1)
  checkEq "capture_index b" (Leangrep.Matcher.captureIndex matcher "b") (some 2)
  checkEq "capture_index nada" (Leangrep.Matcher.captureIndex matcher "nada") none
  let caps := ok (Leangrep.Matcher.newCaptures matcher)
  let (caps, matched) := okc (Leangrep.Matcher.captures matcher (b " homer simpson ") caps ())
  check "captures" matched
  checkEq "captures 0" (Captures.get caps 0) (some (m 1 14))
  checkEq "captures 1" (Captures.get caps 1) (some (m 1 6))
  checkEq "captures 2" (Captures.get caps 2) (some (m 7 14))

/-- Groups 0 to 2 of `caps`. -/
def groups3 (caps : RegexCaptures) : Array Match :=
  #[0, 1, 2].map fun i => (Captures.get caps i).get!

def capturesIter : TestM Unit := do
  let matcher := matcher r"(?P<a>\w+)\s+(?P<b>\w+)"
  let caps := ok (Leangrep.Matcher.newCaptures matcher)
  let collect (goOn : Bool) : StateM (Array Match) (Unit × Except NoError Unit) :=
    Leangrep.Matcher.capturesIter matcher (b "aa bb cc dd") caps () fun caps => do
      modify (· ++ groups3 caps)
      return goOn
  let (r, ms) := (collect true).run #[]
  let () := okc r
  checkEq "captures_iter" ms #[m 0 5, m 0 2, m 3 5, m 6 11, m 6 8, m 9 11]
  -- Short circuiting.
  let (r, ms) := (collect false).run #[]
  let () := okc r
  checkEq "captures_iter short circuit" ms #[m 0 5, m 0 2, m 3 5]

def tryCapturesIter : TestM Unit := do
  let matcher := matcher r"(?P<a>\w+)\s+(?P<b>\w+)"
  let caps := ok (Leangrep.Matcher.newCaptures matcher)
  let run : StateM (Array Match) _ :=
    Leangrep.Matcher.tryCapturesIter matcher (b "aa bb cc dd") caps () fun caps => do
      if (← get).isEmpty then
        modify (· ++ groups3 caps)
        return .ok true
      else return .error MyError.mk
  let (r, ms) := run.run #[]
  checkEq "try_captures_iter ms" ms #[m 0 5, m 0 2, m 3 5]
  checkEq "try_captures_iter error" (match okc r with | .error e => some e | .ok () => none)
    (some MyError.mk)

/-- Without capture support, every capturing API fails fast. -/
def noCaptures : TestM Unit := do
  let matcher := matcherNoCaps r"(?P<a>\w+)\s+(?P<b>\w+)"
  checkEq "no_captures capture_count" (Leangrep.Matcher.captureCount matcher) 0
  checkEq "no_captures capture_index a" (Leangrep.Matcher.captureIndex matcher "a") none
  checkEq "no_captures capture_index b" (Leangrep.Matcher.captureIndex matcher "b") none
  checkEq "no_captures capture_index nada" (Leangrep.Matcher.captureIndex matcher "nada") none
  let caps := ok (Leangrep.Matcher.newCaptures matcher)
  check "no_captures captures" !(okc (Leangrep.Matcher.captures matcher (b "homer simpson") caps ())).2
  let run : StateM Bool (Unit × Except NoError Unit) :=
    Leangrep.Matcher.capturesIter matcher (b "homer simpson") caps () fun _ => do
      set true
      return true
  let (r, called) := run.run false
  let () := okc r
  check "no_captures captures_iter not called" !called

def replace : TestM Unit := do
  let matcher := matcher r"(\w+)\s+(\w+)"
  let rep (goOn : Bool) : ByteArray :=
    okc <| Id.run <| Leangrep.Matcher.replace matcher (b "aa bb cc dd") .empty () fun _ dst =>
      pure (goOn, dst.push 'z'.toUInt8)
  checkEq "replace" (rep true) (b "z z")
  -- Short circuiting.
  checkEq "replace short circuit" (rep false) (b "z cc dd")

def replaceWithCaptures : TestM Unit := do
  let matcher := matcher r"(\w+)\s+(\w+)"
  let haystack := b "aa bb cc dd"
  let caps := ok (Leangrep.Matcher.newCaptures matcher)
  let rep (goOn : Bool) : ByteArray :=
    okc <| Id.run <| Leangrep.Matcher.replaceWithCaptures matcher haystack caps () .empty fun caps dst =>
      pure (goOn, Captures.interpolate caps (Leangrep.Matcher.captureIndex matcher ·) haystack
        (b "$2 $1") dst)
  checkEq "replace_with_captures" (rep true) (b "bb aa dd cc")
  -- Short circuiting.
  checkEq "replace_with_captures short circuit" (rep false) (b "bb aa cc dd")

/-! ## `src/interpolate.rs` -/

def findChecks : TestM Unit := do
  let c (cap : Ref) (pos : Nat) : Option CaptureRef := some { cap, «end» := pos }
  let cases : List (String × String × Option CaptureRef) := [
    ("find_cap_ref1", "$foo", c (.named "foo") 4),
    ("find_cap_ref2", "${foo}", c (.named "foo") 6),
    ("find_cap_ref3", "$0", c (.number 0) 2),
    ("find_cap_ref4", "$5", c (.number 5) 2),
    ("find_cap_ref5", "$10", c (.number 10) 3),
    ("find_cap_ref6", "$42a", c (.named "42a") 4),
    ("find_cap_ref7", "${42}a", c (.number 42) 5),
    ("find_cap_ref8", "${42", none),
    ("find_cap_ref9", "${42 ", none),
    ("find_cap_ref10", " $0 ", none),
    ("find_cap_ref11", "$", none),
    ("find_cap_ref12", " ", none),
    ("find_cap_ref13", "", none)]
  for (name, text, expected) in cases do
    checkEq name (findCapRef (b text)) expected

/-- The test's convenience wrapper: `caps` are group texts by index. -/
def interpolateString (nameToIndex : List (String × Nat)) (caps : Array String)
    (replacement : String) : String :=
  let dst := interpolate (b replacement)
    (fun i dst => match caps[i]? with
      | some s => dst ++ b s
      | none => dst)
    (fun name => nameToIndex.lookup name) .empty
  String.fromUTF8! dst

def interpChecks : TestM Unit := do
  let foo := [("foo", 2)]
  let fooCaps := #["", "", "xxx"]
  let barFoo := [("bar", 1), ("foo", 2)]
  let barFooCaps := #["", "yyy", "xxx"]
  let cases : List (String × List (String × Nat) × Array String × String × String) := [
    ("interp1", foo, fooCaps, "test $foo test", "test xxx test"),
    ("interp2", foo, fooCaps, "test$footest", "test"),
    ("interp3", foo, fooCaps, "test${foo}test", "testxxxtest"),
    ("interp4", foo, fooCaps, "test$2test", "test"),
    ("interp5", foo, fooCaps, "test${2}test", "testxxxtest"),
    ("interp6", foo, fooCaps, "test $$foo test", "test $foo test"),
    ("interp7", foo, fooCaps, "test $foo", "test xxx"),
    ("interp8", foo, fooCaps, "$foo test", "xxx test"),
    ("interp9", barFoo, barFooCaps, "test $bar$foo", "test yyyxxx"),
    ("interp10", barFoo, barFooCaps, "test $ test", "test $ test"),
    ("interp11", barFoo, barFooCaps, "test ${} test", "test ${} test"),
    ("interp12", barFoo, barFooCaps, "test ${ } test", "test ${ } test"),
    ("interp13", barFoo, barFooCaps, "test ${a b} test", "test ${a b} test"),
    ("interp14", barFoo, barFooCaps, "test ${a} test", "test  test")]
  for (name, map, caps, hay, expected) in cases do
    checkEq name (interpolateString map caps hay) expected

/-! ## Extra checks: empty matches in the default iteration -/

def emptyMatches : TestM Unit := do
  -- `a*` on `aab`: the empty match at 2, right after `aa`, is skipped.
  let collect (pattern hay : String) (pos : Nat := 0) : Array Match :=
    let go : StateM (Array Match) (Unit × Except NoError Unit) :=
      Leangrep.Matcher.findIterAt (matcher pattern) (b hay) pos () fun mat => do
        modify (·.push mat)
        return true
    let (r, ms) := go.run #[]
    let () := okc r; ms
  checkEq "find_iter a* on aab" (collect "a*" "aab") #[m 0 2, m 3 3]
  checkEq "find_iter empty pattern" (collect "" "ab") #[m 0 0, m 1 1, m 2 2]
  checkEq "find_iter_at from 1" (collect "a*" "aab" 1) #[m 1 2, m 3 3]
  let capsIter : StateM (Array Match) (Unit × Except NoError Unit) :=
    let mt := matcher "a*"
    Leangrep.Matcher.capturesIter mt (b "aab") (ok (Leangrep.Matcher.newCaptures mt)) () fun c => do
      modify (·.push (Captures.asMatch c))
      return true
  let (r, ms) := capsIter.run #[]
  let () := okc r
  checkEq "captures_iter a* on aab" ms #[m 0 2, m 3 3]
  checkEq "find_iter_at past ms" (collect "x" "aab" 3) #[]
  checkEq "is_match" (okc (Leangrep.Matcher.isMatch (matcher "b") (b "aab") ())) true
  checkEq "is_match_at past" (okc (Leangrep.Matcher.isMatchAt (matcher "a") (b "aab") 2 ())) false
  checkEq "interpolate missing group"
    (Captures.interpolate (ok (Leangrep.Matcher.newCaptures (matcher "a"))) (fun _ => none)
      (b "a") (b "[$1]") .empty) (b "[]")
  checkEq "find_cap_ref u32 overflow" (findCapRef (b "$4294967296"))
    (some { cap := .named "4294967296", «end» := 11 })
  checkEq "find_cap_ref u32 max" (findCapRef (b "$4294967295"))
    (some { cap := .number 4294967295, «end» := 11 })
  -- Lean's `String.toNat?` takes digit separators; Rust's `parse::<u32>` does not.
  checkEq "find_cap_ref digits with underscore" (findCapRef (b "$1_0"))
    (some { cap := .named "1_0", «end» := 4 })

/-! ## The cache (P17.6a) -/

/-- The error of `Counting`: it has one value. -/
structure CountErr where
  deriving BEq, Repr

/-- A matcher whose cache is the number of searches made on it (`findAt` and `capturesAt` each
add one; the other searching methods are the class's defaults, built on `findAt`). The search
whose number is `failOn` fails with `CountErr`, and still returns its increment. -/
structure Counting where
  re : Regex
  failOn : Option Nat := none
  /-- The matcher's line terminator (P17.6b: the searcher's fast path needs one). -/
  lineTerm : Option Leangrep.Matcher.LineTerminator := none
  /-- `findCandidateLine` reports a candidate, not a confirmed line (P17.6b: the searcher then
  confirms it with `isMatch`, one more search). -/
  candidates : Bool := false

/-- The one search of `Counting`: it adds one to the count, and fails if it is search `failOn`. -/
def countingFindAt (m : Counting) (haystack : ByteArray) (pos n : Nat) :
    Nat × Except CountErr (Option Match) :=
  if m.failOn == some (n + 1) then (n + 1, .error ⟨⟩)
  else (n + 1, .ok (findAtRe m.re haystack pos))

instance : Leangrep.Matcher Counting RegexCaptures CountErr Nat where
  newCache _ := 0
  findAt := countingFindAt
  newCaptures m := .ok ⟨m.re.createCaptures⟩
  capturesAt m haystack pos caps n :=
    if m.failOn == some (n + 1) then (n + 1, .error ⟨⟩)
    else
      let r := m.re.searchCaptures ((Input.new haystack).setRange pos) caps.caps
      (n + 1, .ok (⟨r⟩, r.isMatch))
  lineTerminator m := m.lineTerm
  -- The class's default (one `findAt` at 0, the match's end), made a candidate if asked.
  findCandidateLine m haystack n :=
    let (n, r) := countingFindAt m haystack 0 n
    (n, r.map (·.map fun mat => if m.candidates then .candidate mat.end else .confirmed mat.end))

private def newCaps (mt : Counting) : RegexCaptures := ⟨mt.re.createCaptures⟩

private def isError : Except CountErr α → Bool
  | .error _ => true
  | .ok _ => false

/-- `findIter`, `capturesIter`, `replace` and `isMatch` (and the rest of the provided methods) give
back a cache that counts every search they made: in a full run, after a stop, and on the error
path (a failing search, a failing callback). A cache that is passed in is continued, not
replaced. -/
def counting : TestM Unit := do
  let mt : Counting := { re := regex r"\w+" }
  let hay := b "aa bb cc dd"
  -- Searches of a full run, at 0, 2, 5, 8, 11: four matches, then none.
  let findRun (mt : Counting) (goOn : Bool) (c0 : Nat) : Nat × Bool × Nat :=
    let ((c, r), ms) := (Leangrep.Matcher.findIter mt hay c0 (fun mat => do
      modify (·.push mat); return goOn) : StateM (Array Match) _).run #[]
    (c, isError r, ms.size)
  checkEq "counting find_iter" (findRun mt true 0) (5, false, 4)
  checkEq "counting find_iter continues the cache" (findRun mt true 10) (15, false, 4)
  checkEq "counting find_iter stop" (findRun mt false 0) (1, false, 1)
  checkEq "counting find_iter stop, cache passed in" (findRun mt false 10) (11, false, 1)
  checkEq "counting find_iter error" (findRun { mt with failOn := some 3 } true 0) (3, true, 2)
  checkEq "counting find_iter error, cache passed in"
    (findRun { mt with failOn := some 13 } true 10) (13, true, 2)
  let capsRun (mt : Counting) (goOn : Bool) (c0 : Nat) : Nat × Bool × Nat :=
    let caps := newCaps mt
    let ((c, r), ms) := (Leangrep.Matcher.capturesIter mt hay caps c0 (fun caps => do
      modify (·.push (Captures.asMatch caps)); return goOn) : StateM (Array Match) _).run #[]
    (c, isError r, ms.size)
  checkEq "counting captures_iter" (capsRun mt true 0) (5, false, 4)
  checkEq "counting captures_iter continues the cache" (capsRun mt true 10) (15, false, 4)
  checkEq "counting captures_iter stop" (capsRun mt false 0) (1, false, 1)
  checkEq "counting captures_iter error" (capsRun { mt with failOn := some 3 } true 0) (3, true, 2)
  let replaceRun (mt : Counting) (goOn : Bool) (c0 : Nat) : Nat × Bool × ByteArray :=
    let (c, r) := Id.run <| Leangrep.Matcher.replace mt hay .empty c0 fun _ dst =>
      pure (goOn, dst.push 'z'.toUInt8)
    (c, isError r, r.toOption.getD .empty)
  checkEq "counting replace" (replaceRun mt true 0) (5, false, b "z z z z")
  checkEq "counting replace stop" (replaceRun mt false 0) (1, false, b "z bb cc dd")
  checkEq "counting replace error" (replaceRun { mt with failOn := some 3 } true 0) (3, true, .empty)
  let replaceCapsRun (mt : Counting) (goOn : Bool) (c0 : Nat) : Nat × Bool :=
    let caps := newCaps mt
    let (c, r) := Id.run <| Leangrep.Matcher.replaceWithCaptures mt hay caps c0 .empty fun _ dst =>
      pure (goOn, dst)
    (c, isError r)
  checkEq "counting replace_with_captures" (replaceCapsRun mt true 0) (5, false)
  checkEq "counting replace_with_captures stop" (replaceCapsRun mt false 0) (1, false)
  checkEq "counting replace_with_captures error"
    (replaceCapsRun { mt with failOn := some 3 } true 0) (3, true)
  -- `isMatch`, `isMatchAt`, `shortestMatch` (the default `shortestMatchAt`), `find`, `captures`.
  checkEq "counting is_match" ((Leangrep.Matcher.isMatch mt hay 7).1) 8
  checkEq "counting is_match_at" ((Leangrep.Matcher.isMatchAt mt hay 2 7).1) 8
  checkEq "counting shortest_match" ((Leangrep.Matcher.shortestMatch mt hay 7).1) 8
  checkEq "counting find" ((Leangrep.Matcher.find mt hay 7).1) 8
  checkEq "counting captures"
    ((Leangrep.Matcher.captures mt hay (newCaps mt) 7).1) 8
  let failing : Counting := { mt with failOn := some 8 }
  let (c, r) := Leangrep.Matcher.isMatch failing hay 7
  checkEq "counting is_match error" (c, isError r) (8, true)
  let (c, r) := Leangrep.Matcher.find failing hay 7
  checkEq "counting find error" (c, isError r) (8, true)
  let (c, r) := Leangrep.Matcher.captures failing hay (newCaps mt) 7
  checkEq "counting captures error" (c, isError r) (8, true)
  let (c, r) := Leangrep.Matcher.shortestMatch failing hay 7
  checkEq "counting shortest_match error" (c, isError r) (8, true)
  -- A callback that fails still returns the cache, with every search made so far.
  let cb : StateM Nat (Nat × Bool × Bool) := do
    let (c, r) ← Leangrep.Matcher.tryFindIter mt hay 0 fun (_ : Match) => do
      modify (· + 1)
      return if (← get) < 2 then Except.ok true else Except.error MyError.mk
    return (c, isError r, match r with | .ok (.error _) => true | _ => false)
  checkEq "counting try_find_iter callback error" (Id.run (cb.run' 0)) (2, false, true)

def run : TestM Unit := do
  find
  findIter
  tryFindIter
  shortestMatch
  captures
  capturesIter
  tryCapturesIter
  noCaptures
  replace
  replaceWithCaptures
  findChecks
  interpChecks
  emptyMatches
  counting

end Tests.Matcher
