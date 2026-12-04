import CODE.Leangrep.RegexAutomata
import Tests.Harness

/-!
The lazy DFA in `meta`'s `Core` (PLAN.md P17.5), part of suite `automata-meta`.

What it checks, by what the cache shows and not by the answers alone (a lazy DFA that was never
tried gives the PikeVM's answers too):

- `buildTests`, `capacityTests`: the configuration of `wrappers.rs:558-587` on both DFAs, a build
  error (the capacity check) giving no lazy DFA, and the capacity boundary, which is the larger of
  the two NFAs' minima.
- `dispatchTests`: a first search takes transition misses (`Hybrid.Cache.misses`), an identical
  second search on the cache the first returned takes none, and neither runs the PikeVM
  (`Meta.Cache.nofail`).
- `clearTests`: a clear that succeeds, a give-up and a quit, each followed by the PikeVM on the
  original input (and observed at the engine's own `trySearch`).
- `fallbackTests`: a forward failure and a reverse failure after the forward search succeeded
  (`\Bfoo\b` on `éxfoo`: the prefilter takes the forward search past the bytes the reverse one
  reads), for `search`, `search_half`, `is_match` and `search_slots`, on windows whose answer
  changes if the haystack is sliced: the PikeVM's answer is the one with hybrid off, the cache it
  ran on is the one the lazy DFA left.
- `halfTests`: half searches and `is_match` leave the reverse cache as it was.
- `captureTests`: the four outcomes of `try_search_mayfail` in `search_slots`.
- `randomPairs`: 300+ fixed-seed pairs, hybrid on, off, at its smallest capacity and at 0.
-/
namespace Tests.AutomataMetaHybrid
open Tests
open Leangrep.RegexAutomata
open Leangrep.RegexAutomata.Meta
open Leangrep.RegexAutomata.Util (Captures)

def bs (s : String) : ByteArray := s.toUTF8

def mkRe (pats : Array String) (cfg : Config := {}) : TestM (Option Regex) := do
  match Regex.builder.configure cfg |>.buildMany pats with
  | .ok re => return some re
  | .error e =>
    fail s!"automata-meta-hybrid: build {pats}" (toString e)
    return none

def coreOf (re : Regex) : Option Core :=
  match re.strat with | .core c => some c | .pre _ => none

def hybridOf (re : Regex) : Option Hybrid.Regex := (coreOf re).bind (·.hybrid)

/-- What a lazy DFA cache holds: states, non-unknown transitions and start entries, the clear
count, the transition misses, the memory count, the bytes searched since the last clear and
whether a search is in progress. Two equal values are one cache as far as a search can have
changed it. -/
structure Occ where
  states : Nat
  trans : Nat
  starts : Nat
  clears : Nat
  misses : Nat
  mem : Nat
  bytes : Nat
  progress : Bool
  deriving BEq, Repr

def occ (c : Hybrid.Cache) : Occ :=
  { states := c.states.size, trans := (c.trans.filter (!·.isUnknown)).size,
    starts := (c.starts.filter (!·.isUnknown)).size, clears := c.clearCount, misses := c.misses,
    mem := c.memoryUsage, bytes := c.bytesSearched, progress := c.progress.isSome }

/-- The same without the bytes searched, which every search adds to (a second search is not a miss). -/
def Occ.shape (o : Occ) : Occ := { o with bytes := 0 }

def hc (c : Cache) : Hybrid.Regex.Cache := c.hybrid.getD default
def fwd (c : Cache) : Occ := occ (hc c).forward
def rev (c : Cache) : Occ := occ (hc c).reverse

/-- A cache whose forward (or reverse) lazy DFA cannot add a state: it has been cleared three
times and its memory is full, so the next state it needs gives the search up. -/
def poison (re : Regex) (cache : Cache) (forward : Bool) : Cache :=
  match cache.hybrid, hybridOf re with
  | some h, some r =>
    let p (c : Hybrid.Cache) (d : Hybrid.DFA) : Hybrid.Cache :=
      { c with clearCount := 3, memoryUsageState := d.cacheCapacity }
    let h := if forward then { h with forward := p h.forward r.forward }
             else { h with reverse := p h.reverse r.reverse }
    { cache with hybrid := some h }
  | _, _ => cache

def search (re : Regex) (i : Input) (c : Cache) : Option Match × Cache := (re.searchWith i).run c
def half (re : Regex) (i : Input) (c : Cache) : Option HalfMatch × Cache := (re.searchHalfWith i).run c
def isMatch (re : Regex) (i : Input) (c : Cache) : Bool × Cache := (re.isMatchWith i).run c
def slots (re : Regex) (i : Input) (c : Cache) : (Option PatternID × Array (Option Nat)) × Cache :=
  (re.searchSlotsWith i re.createCaptures.slots).run c

/-! ### The configuration -/

def patterns : Array String := #["\\w+\\s+Error", "foo[0-9]+", "(a|b)*a(a|b){6}", "\\bfoo\\b", "(\\w+)@(\\w+)"]

def buildTests : TestM Unit := do
  for p in patterns do
    let some re ← mkRe #[p] | continue
    let some c := coreOf re | fail s!"automata-meta-hybrid/build {p}" "a literal strategy"; continue
    let some h := c.hybrid | fail s!"automata-meta-hybrid/build {p}" "no lazy DFA"; continue
    let pre := c.pre.isSome
    let nm := s!"automata-meta-hybrid/build/{p}"
    -- The forward DFA.
    let f := h.forward.config
    checkEq s!"{nm}/fwd match kind" f.getMatchKind .leftmostFirst
    checkEq s!"{nm}/fwd prefilter" f.getPrefilter.isSome pre
    check s!"{nm}/fwd starts for each pattern" f.getStartsForEachPattern
    check s!"{nm}/fwd byte classes" f.getByteClasses
    check s!"{nm}/fwd unicode word boundary" f.getUnicodeWordBoundary
    checkEq s!"{nm}/fwd specialize start states = a prefilter" f.getSpecializeStartStates pre
    checkEq s!"{nm}/fwd capacity" f.getCacheCapacity (2 * (1 <<< 20))
    checkEq s!"{nm}/fwd capacity of the DFA" h.forward.cacheCapacity (2 * (1 <<< 20))
    check s!"{nm}/fwd capacity check kept" (!f.getSkipCacheCapacityCheck)
    checkEq s!"{nm}/fwd minimum clear count" f.getMinimumCacheClearCount (some 3)
    checkEq s!"{nm}/fwd minimum bytes per state" f.getMinimumBytesPerState (some 10)
    check s!"{nm}/fwd is the forward NFA" (!h.forward.getNfa.isReverse)
    checkEq s!"{nm}/fwd NFA is Core's" h.forward.getNfa.states.size c.nfa.states.size
    -- The reverse DFA: match kind all, no prefilter, start states not specialised.
    let r := h.reverse.config
    checkEq s!"{nm}/rev match kind" r.getMatchKind .all
    check s!"{nm}/rev no prefilter" r.getPrefilter.isNone
    check s!"{nm}/rev start states not specialised" (!r.getSpecializeStartStates)
    check s!"{nm}/rev starts for each pattern" r.getStartsForEachPattern
    check s!"{nm}/rev byte classes" r.getByteClasses
    check s!"{nm}/rev unicode word boundary" r.getUnicodeWordBoundary
    checkEq s!"{nm}/rev capacity" h.reverse.cacheCapacity (2 * (1 <<< 20))
    checkEq s!"{nm}/rev minimum clear count" r.getMinimumCacheClearCount (some 3)
    checkEq s!"{nm}/rev minimum bytes per state" r.getMinimumBytesPerState (some 10)
    check s!"{nm}/rev is the reverse NFA" h.reverse.getNfa.isReverse
    checkEq s!"{nm}/rev NFA is Core's" h.reverse.getNfa.states.size (c.nfarev.map (·.states.size)).get!
  -- The options of the regex that reach the DFAs.
  if let some re ← mkRe #["foo[0-9]+"] { matchKind := .all, byteClasses := false, hybridCacheCapacity := 123456 } then
    if let some h := hybridOf re then
      checkEq "automata-meta-hybrid/build/all: fwd match kind" h.forward.config.getMatchKind .all
      checkEq "automata-meta-hybrid/build/all: rev match kind" h.reverse.config.getMatchKind .all
      check "automata-meta-hybrid/build/no classes: fwd" (!h.forward.config.getByteClasses)
      check "automata-meta-hybrid/build/no classes: rev" (!h.reverse.config.getByteClasses)
      checkEq "automata-meta-hybrid/build/no classes: one class per byte" h.forward.classes.alphabetLen 257
      checkEq "automata-meta-hybrid/build/capacity: fwd" h.forward.cacheCapacity 123456
      checkEq "automata-meta-hybrid/build/capacity: rev" h.reverse.cacheCapacity 123456
    else fail "automata-meta-hybrid/build/options" "no lazy DFA"
  -- Off: no lazy DFA, and no cache for one.
  for (nm, cfg) in [("hybrid off", ({ hybrid := false } : Config)), ("both off", { hybrid := false, dfa := false })] do
    if let some re ← mkRe #["foo[0-9]+"] cfg then
      check s!"automata-meta-hybrid/build/{nm}: no engine" (hybridOf re).isNone
      check s!"automata-meta-hybrid/build/{nm}: no cache" re.createCache.hybrid.isNone
  -- A literal strategy has none either.
  if let some re ← mkRe #["foo"] then
    check "automata-meta-hybrid/build/Pre: no engine" (hybridOf re).isNone
    check "automata-meta-hybrid/build/Pre: no cache" re.createCache.hybrid.isNone
  -- A regex that does build has a cache for it, which is `createCache`'s.
  if let some re ← mkRe #["foo[0-9]+"] then
    check "automata-meta-hybrid/build/cache" re.createCache.hybrid.isSome
    checkEq "automata-meta-hybrid/build/cache: nothing ran on the PikeVM" re.createCache.nofail 0

/-! ### The capacity -/

/-- The minimum capacity of each DFA of `re`, as the builder computes it (it needs the DFA's
classes, which come from the quit set, so they are read from a DFA that was built). -/
def minima (h : Hybrid.Regex) : Nat × Nat :=
  (Hybrid.minimumCacheCapacity h.forward.nfa h.forward.classes true,
   Hybrid.minimumCacheCapacity h.reverse.nfa h.reverse.classes true)

def capacityTests : TestM Unit := do
  let mut boundaries : Array (String × Nat × Nat × Nat) := #[]
  for p in patterns do
    let some re ← mkRe #[p] | continue
    let some h := hybridOf re | fail s!"automata-meta-hybrid/capacity {p}" "no lazy DFA"; continue
    let (minF, minR) := minima h
    let m := max minF minR
    boundaries := boundaries.push (p, minF, minR, m)
    -- Refused below the larger minimum, built at it.
    let caps : List (Nat × Bool) := [(0, false), (m - 1, false), (m, true), (m + 1, true)] ++
      (if minF == minR then [] else [(min minF minR, false)])
    for (cap, want) in caps do
      let some re' ← mkRe #[p] { hybridCacheCapacity := cap } | continue
      checkEq s!"automata-meta-hybrid/capacity/{p}: built at {cap} (minima {minF}, {minR})"
        (hybridOf re').isSome want
      if let some h' := hybridOf re' then
        checkEq s!"automata-meta-hybrid/capacity/{p}: capacity at {cap}" (h'.forward.cacheCapacity, h'.reverse.cacheCapacity) (cap, cap)
      -- Refused or not, a search is answered, and the same.
      let input := Input.new (bs "xx foo12 Error bar abab foo@bar é")
      let (r, c) := search re' input re'.createCache
      let (r0, _) := search re input re.createCache
      checkEq s!"automata-meta-hybrid/capacity/{p}: answer at {cap}" r r0
      checkEq s!"automata-meta-hybrid/capacity/{p}: no lazy DFA cache at {cap}" c.hybrid.isSome want
      if !want then checkEq s!"automata-meta-hybrid/capacity/{p}: the PikeVM ran at {cap}" c.nofail 1
  for (p, minF, minR, m) in boundaries do
    IO.println s!"  [capacity] {p}: forward minimum {minF}, reverse minimum {minR}, built from {m}"
  -- Both halves matter: one pattern whose forward DFA needs more, one whose reverse DFA does.
  check "automata-meta-hybrid/capacity/the forward minimum can be the larger"
    (boundaries.any fun (_, f, r, _) => f > r)
  check "automata-meta-hybrid/capacity/the reverse minimum can be the larger"
    (boundaries.any fun (_, f, r, _) => r > f)
  -- The refusal is the builder's own: `insufficientCacheCapacity` with the computed minimum.
  if let some re ← mkRe #["\\w+\\s+Error"] then
    if let some h := hybridOf re then
      let (_, minR) := minima h
      let cfg : Hybrid.Config :=
        { cacheCapacity := some (minR - 1), startsForEachPattern := some true, unicodeWordBoundary := some true }
      match (Hybrid.Builder.new.configure cfg).buildFromNfa h.reverse.nfa with
      | .error (.insufficientCacheCapacity mn gv) =>
        checkEq "automata-meta-hybrid/capacity/error: minimum and given" (mn, gv) (minR, minR - 1)
      | _ => fail "automata-meta-hybrid/capacity/error" "not an insufficientCacheCapacity"

/-! ### Dispatch -/

/-- Every operation on a new cache and on the cache it returned, with the cache's own counters:
the first takes misses, the second none, and none of them runs the PikeVM. -/
def dispatchTests : TestM Unit := do
  let cases : List (String × Array String × String) :=
    [ ("a word and Error", #["\\w+\\s+Error"], "xx foo  Error bar yy"),
      ("a prefilter", #["foo[0-9]+"], "xx foo12 bar foo345 yy"),
      ("several patterns", #["[a-c]+x", "zz+", "q(a|b)"], "abc zzz qb cbax"),
      ("a word boundary, ASCII", #["\\bfoo\\b"], "a foo b") ]
  for (name, pats, hay) in cases do
    let some re ← mkRe pats | continue
    let input := Input.new (bs hay)
    let nm := s!"automata-meta-hybrid/dispatch/{name}"
    check s!"{nm}: a lazy DFA was built" (hybridOf re).isSome
    let c0 := re.createCache
    check s!"{nm}: a new cache has taken no miss" ((fwd c0).misses == 0 && (rev c0).misses == 0)
    -- search: both DFAs.
    let (r1, c1) := search re input c0
    check s!"{nm}/search: found" r1.isSome
    check s!"{nm}/search: forward misses on the first search" ((fwd c1).misses > 0)
    check s!"{nm}/search: reverse misses on the first search" ((rev c1).misses > 0)
    checkEq s!"{nm}/search: the PikeVM did not run" c1.nofail 0
    checkEq s!"{nm}/search: no clear" ((fwd c1).clears, (rev c1).clears) (0, 0)
    let (r2, c2) := search re input c1
    checkEq s!"{nm}/search: the same answer" r2 r1
    checkEq s!"{nm}/search: no miss on the second search, forward" (fwd c2).shape (fwd c1).shape
    checkEq s!"{nm}/search: no miss on the second search, reverse" (rev c2).shape (rev c1).shape
    checkEq s!"{nm}/search: the PikeVM did not run again" c2.nofail 0
    -- search_half: the forward DFA.
    let (h1, d1) := half re input c0
    check s!"{nm}/half: found" h1.isSome
    check s!"{nm}/half: forward misses" ((fwd d1).misses > 0)
    checkEq s!"{nm}/half: the PikeVM did not run" d1.nofail 0
    let (h2, d2) := half re input d1
    checkEq s!"{nm}/half: the same answer" h2 h1
    checkEq s!"{nm}/half: no miss the second time" (fwd d2).shape (fwd d1).shape
    -- is_match.
    let (m1, e1) := isMatch re input c0
    check s!"{nm}/is_match: found" m1
    check s!"{nm}/is_match: forward misses" ((fwd e1).misses > 0)
    checkEq s!"{nm}/is_match: the PikeVM did not run" e1.nofail 0
    let (_, e2) := isMatch re input e1
    checkEq s!"{nm}/is_match: no miss the second time" (fwd e2).shape (fwd e1).shape
    -- search_slots, without explicit groups asked: a plain search.
    let (s1, f1) := (re.searchSlotsWith input #[none, none]).run c0
    check s!"{nm}/slots (no groups): found" s1.1.isSome
    checkEq s!"{nm}/slots (no groups): the PikeVM did not run" f1.nofail 0
    let (_, f2) := (re.searchSlotsWith input #[none, none]).run f1
    checkEq s!"{nm}/slots (no groups): no miss the second time" ((fwd f2).shape, (rev f2).shape) ((fwd f1).shape, (rev f1).shape)
  -- Explicit groups: the lazy DFA finds the match, the PikeVM resolves the groups, once.
  if let some re ← mkRe #["(\\w+)\\s+(Error)"] then
    let input := Input.new (bs "xx foo  Error bar yy")
    let (s1, c1) := slots re input re.createCache
    check "automata-meta-hybrid/dispatch/slots (groups): found" s1.1.isSome
    check "automata-meta-hybrid/dispatch/slots (groups): misses" ((fwd c1).misses > 0 && (rev c1).misses > 0)
    checkEq "automata-meta-hybrid/dispatch/slots (groups): the PikeVM ran once, on the match" c1.nofail 1
    let (s2, c2) := slots re input c1
    checkEq "automata-meta-hybrid/dispatch/slots (groups): same slots" s2 s1
    checkEq "automata-meta-hybrid/dispatch/slots (groups): no miss the second time" ((fwd c2).shape, (rev c2).shape) ((fwd c1).shape, (rev c1).shape)
    checkEq "automata-meta-hybrid/dispatch/slots (groups): the PikeVM ran once more" c2.nofail 2

/-! ### A clear, a give-up, a quit -/

def abRandom (seed n : Nat) : ByteArray := Id.run do
  let mut s := seed
  let mut out := ByteArray.empty
  for _ in [0:n] do
    s := (s * 6364136223846793005 + 1442695040888963407) % 18446744073709551616
    out := out.push (if (s >>> 33) % 2 == 0 then 97 else 98)
  return out

def clearTests : TestM Unit := do
  let pat := "(a|b)*a(a|b){6}"
  let offCfg : Config := { hybrid := false }
  let some ref ← mkRe #[pat] offCfg | return
  -- A clear that succeeds: the cache is cleared and the lazy DFA still answers.
  if let some re ← mkRe #[pat] { hybridCacheCapacity := 5000 } then
    let input := Input.new (abRandom 7 60)
    let (r, c) := search re input re.createCache
    check "automata-meta-hybrid/clear: a clear happened" ((fwd c).clears ≥ 1)
    checkEq "automata-meta-hybrid/clear: and the lazy DFA gave the answer" c.nofail 0
    checkEq "automata-meta-hybrid/clear: the answer is the PikeVM's" r (search ref input ref.createCache).1
    check "automata-meta-hybrid/clear: a match" r.isSome
    -- Natural give-up: the efficiency rule (3 clears, then fewer than 10 bytes per state).
    let big := Input.new (abRandom 7 2000)
    let (r, c) := search re big re.createCache
    checkEq "automata-meta-hybrid/give-up: three clears" (fwd c).clears 3
    checkEq "automata-meta-hybrid/give-up: the PikeVM ran" c.nofail 1
    checkEq "automata-meta-hybrid/give-up: the answer is the PikeVM's" r (search ref big ref.createCache).1
    check "automata-meta-hybrid/give-up: the lazy DFA's cache is kept, not new" ((fwd c).misses > 0 && (fwd c).states > 3)
    -- The engine itself reports the give-up.
    if let some h := hybridOf re then
      let (e, _) := (h.trySearch big).runOn (h.createCache)
      match e with
      | .error { kind := .gaveUp o } => check "automata-meta-hybrid/give-up: gave up at an offset" (o ≤ 2000)
      | _ => fail "automata-meta-hybrid/give-up: engine" "not a give-up"
  -- `reset_cache`: the clear counts go to 0 and the cache is as a new one's for searching.
  if let some re ← mkRe #[pat] { hybridCacheCapacity := 5000 } then
    let big := Input.new (abRandom 7 2000)
    let (r1, c1) := search re big re.createCache
    checkEq "automata-meta-hybrid/reset: before, three clears" (fwd c1).clears 3
    let c2 := re.strat.resetCache c1
    checkEq "automata-meta-hybrid/reset: clear count back to 0" (fwd c2).clears 0
    checkEq "automata-meta-hybrid/reset: the PikeVM's counter is kept" c2.nofail c1.nofail
    let (r2, c3) := search re big c2
    checkEq "automata-meta-hybrid/reset: the same answer" r2 r1
    checkEq "automata-meta-hybrid/reset: the same give-up again" ((fwd c3).clears, c3.nofail) (3, c1.nofail + 1)
    -- Without the reset the cache stays given up.
    let (_, c4) := search re (Input.new (abRandom 7 60)) c1
    checkEq "automata-meta-hybrid/reset: control, no reset, no new clear is allowed" c4.nofail (c1.nofail + 1)
  -- The smallest capacity gives up at once.
  if let some re ← mkRe #[pat] { hybridCacheCapacity := 1210 } then
    check "automata-meta-hybrid/clear: built at the smallest capacity" (hybridOf re).isSome
    let input := Input.new (abRandom 7 100)
    let (r, c) := search re input re.createCache
    checkEq "automata-meta-hybrid/give-up (smallest capacity): the PikeVM ran" c.nofail 1
    checkEq "automata-meta-hybrid/give-up (smallest capacity): the answer" r (search ref input ref.createCache).1
  -- A quit: a Unicode word boundary and a byte from 0x80.
  if let some re ← mkRe #["\\bfoo\\b"] then
    let some qref ← mkRe #["\\bfoo\\b"] offCfg | return
    let ascii := Input.new (bs "a foo b")
    let (_, ca) := search re ascii re.createCache
    checkEq "automata-meta-hybrid/quit: ASCII needs no PikeVM" ca.nofail 0
    let uni := Input.new (bs "a foo é")
    let (r, c) := search re uni re.createCache
    checkEq "automata-meta-hybrid/quit: the PikeVM ran" c.nofail 1
    checkEq "automata-meta-hybrid/quit: the answer is the PikeVM's" r (search qref uni qref.createCache).1
    check "automata-meta-hybrid/quit: a match" r.isSome
    if let some h := hybridOf re then
      let (e, _) := (h.trySearch uni).runOn h.createCache
      match e with
      | .error { kind := .quit byte o } =>
        checkEq "automata-meta-hybrid/quit: byte and offset" (byte, o) (0xC3, 6)
      | _ => fail "automata-meta-hybrid/quit: engine" "not a quit"
  -- A quit byte does not need a Unicode word boundary in the haystack's text, only in the
  -- pattern: without one the same bytes are searched.
  if let some re ← mkRe #["foo"] then
    let (_, c) := search re (Input.new (bs "é foo é")) re.createCache
    checkEq "automata-meta-hybrid/quit: no word boundary, no quit" c.nofail 0

/-! ### Fallbacks -/

/-- A scenario: a regex, the input, and how to make the cache fail (or not): the operations that
fall back, in the order search, half, is_match, slots (with groups asked). -/
structure Scenario where
  name : String
  pats : Array String
  cfg : Config := {}
  input : Input
  /-- Poison the forward cache, the reverse cache. -/
  poisonFwd : Bool := false
  poisonRev : Bool := false
  /-- Whether search, search_half, is_match and search_slots fall back to the PikeVM. -/
  falls : Bool × Bool × Bool × Bool
  /-- Whether the forward lazy DFA did some work (took a miss) before the failure. -/
  fwdWork : Bool := true

def windowed (hay : String) (start e : Nat) (win : Nat := 0) : Input :=
  { (Input.new (bs hay)).setRange start e with haystackStart := win }

def scenarios : List Scenario :=
  [ -- The forward search reads a quit byte before it starts (the look-behind byte).
    { name := "forward quit at the start: a window after é", pats := #["(\\Bfoo)"],
      input := windowed "éfoo" 2 5, falls := (true, true, true, true), fwdWork := false },
    -- The forward search reads a quit byte after the match.
    -- (An earliest search, `is_match`, stops at the match, before it reads `é`.)
    { name := "forward quit in the scan", pats := #["(\\bfoo\\b)"], input := windowed "a foo é" 0 7,
      falls := (true, true, false, true) },
    -- The forward search succeeds, the reverse one reads é.
    { name := "reverse quit after a forward success", pats := #["(\\Bfoo\\b)"],
      input := windowed "éxfoo" 0 6, falls := (true, false, false, true) },
    -- A forward give-up forced by a full cache.
    { name := "forward give-up", pats := #["(\\w+)\\s+(Error)"], input := windowed "xx foo  Error bar" 0 17,
      poisonFwd := true, falls := (true, true, true, true) },
    -- A reverse give-up after the forward search has succeeded.
    { name := "reverse give-up after a forward success", pats := #["(\\w+)\\s+(Error)"],
      input := windowed "xx foo  Error bar" 0 17, poisonRev := true, falls := (true, false, false, true) },
    -- The same, on a window whose answer changes if the haystack is sliced: `\B` at the start of
    -- the window sees the byte before it.
    { name := "reverse give-up, a window", pats := #["(\\Bfoo)(bar)?"],
      input := windowed "xxfoobar" 1 8, poisonRev := true, falls := (true, false, false, true) },
    { name := "forward give-up, a window", pats := #["(\\Bfoo)(bar)?"],
      input := windowed "xxfoobar" 1 8, poisonFwd := true, falls := (true, true, true, true) },
    -- A logical window start: `^` matches there and not before.
    { name := "forward give-up, a window origin", pats := #["^(foo)(bar)?"],
      input := windowed "xxfoobar" 2 8 (win := 2), poisonFwd := true, falls := (true, true, true, true) },
    -- Anchored at the start of the haystack: the reverse DFA is not needed, so its failure is not met.
    { name := "reverse give-up, not needed: anchored", pats := #["^(foo)(bar)?"],
      input := windowed "xxfoobar" 2 8 (win := 2), poisonRev := true, falls := (false, false, false, true) },
    -- Competing patterns: the second one wins.
    { name := "competing patterns, forward give-up", pats := #["(zzz)", "(\\Bfoo)(bar)?", "(f)(o)o"],
      input := windowed "xfoobar" 1 7, poisonFwd := true, falls := (true, true, true, true) },
    { name := "competing patterns, reverse give-up", pats := #["(zzz)", "(\\Bfoo)(bar)?", "(f)(o)o"],
      input := windowed "xfoobar" 1 7, poisonRev := true, falls := (true, false, false, true) },
    -- No failure: nothing runs on the PikeVM but the capture search after a match.
    { name := "no failure, ASCII", pats := #["(\\Bfoo)(bar)?"], input := windowed "xfoobar" 1 7,
      falls := (false, false, false, true) } ]

def fallbackTests : TestM Unit := do
  let mut ran := 0
  for sc in scenarios do
    let some re ← mkRe sc.pats sc.cfg | continue
    let some ref ← mkRe sc.pats { sc.cfg with hybrid := false } | continue
    let nm := s!"automata-meta-hybrid/fallback/{sc.name}"
    let start (re : Regex) : Cache :=
      let c := re.createCache
      let c := if sc.poisonFwd then poison re c true else c
      if sc.poisonRev then poison re c false else c
    let c0 := start re
    let (fb, fh, fi, _) := sc.falls
    -- search
    let (r, c) := search re sc.input c0
    let (rr, _) := search ref sc.input ref.createCache
    checkEq s!"{nm}/search: the PikeVM's answer" r rr
    check s!"{nm}/search: there is a match" r.isSome
    checkEq s!"{nm}/search: fell back" c.nofail (if fb then 1 else 0)
    if fb then
      -- The cache is the one the lazy DFA left, not a new one.
      if sc.poisonFwd then checkEq s!"{nm}/search: the poisoned cache is kept" (fwd c).clears 3
      else if sc.poisonRev then
        checkEq s!"{nm}/search: the poisoned reverse cache is kept" (rev c).clears 3
        check s!"{nm}/search: the forward search's work is kept" ((fwd c).misses > 0)
      else if sc.fwdWork then check s!"{nm}/search: the lazy DFA's work is kept" ((fwd c).misses > 0)
    -- search_half
    let (hr, hc') := half re sc.input c0
    let (hrr, _) := half ref sc.input ref.createCache
    checkEq s!"{nm}/half: the PikeVM's answer" hr hrr
    checkEq s!"{nm}/half: fell back" hc'.nofail (if fh then 1 else 0)
    if !fh && !sc.poisonFwd then
      checkEq s!"{nm}/half: the reverse cache is untouched" (rev hc') (rev c0)
    -- is_match
    let (ir, ic) := isMatch re sc.input c0
    let (irr, _) := isMatch ref sc.input ref.createCache
    checkEq s!"{nm}/is_match: the PikeVM's answer" ir irr
    checkEq s!"{nm}/is_match: fell back" ic.nofail (if fi then 1 else 0)
    if !fi && !sc.poisonFwd then
      checkEq s!"{nm}/is_match: the reverse cache is untouched" (rev ic) (rev c0)
    -- search_slots, groups asked
    let (sr, scache) := slots re sc.input c0
    let (srr, _) := slots ref sc.input ref.createCache
    checkEq s!"{nm}/slots: the PikeVM's answer" sr srr
    check s!"{nm}/slots: there is a match" sr.1.isSome
    -- With a failure the PikeVM runs once, on the original input; after a match, once on the span.
    checkEq s!"{nm}/slots: the PikeVM ran once" scache.nofail 1
    ran := ran + 1
  checkEq "automata-meta-hybrid/fallback: scenarios run" ran scenarios.length
  -- The three kinds of failure the scenarios use are the engine's: a forward quit at the start,
  -- a forward quit in the scan, a reverse quit after a forward success, and gave-ups.
  if let some re ← mkRe #["\\Bfoo\\b"] then
    if let some h := hybridOf re then
      let input := windowed "éxfoo" 0 6
      let (f, _) := (Hybrid.Regex.onForward (h.forward.trySearchFwd input)).runOn h.createCache
      check "automata-meta-hybrid/fallback/engine: the forward search alone succeeds" (match f with | .ok (some _) => true | _ => false)
      let (e, _) := (h.trySearch input).runOn h.createCache
      match e with
      | .error { kind := .quit byte o } =>
        checkEq "automata-meta-hybrid/fallback/engine: the reverse search quits" (byte, o) (0xA9, 1)
      | _ => fail "automata-meta-hybrid/fallback/engine" "not a reverse quit"
  -- The retry's error is Rust's `From<MatchError>`.
  checkEq "automata-meta-hybrid/error: quit" (RetryFailError.ofMatchError (.quit 0xC3 6)) (RetryFailError.fromOffset 6)
  checkEq "automata-meta-hybrid/error: gave up" (RetryFailError.ofMatchError (.gaveUp 9)) (RetryFailError.fromOffset 9)
  checkEq "automata-meta-hybrid/error: display" (toString (RetryFailError.fromOffset 9)) "regex engine failed at offset 9"

/-! ### Half searches leave the reverse cache -/

def halfTests : TestM Unit := do
  for (name, pats, hay) in [("words", #["\\w+\\s+Error"], "xx foo  Error bar"), ("prefilter", #["foo[0-9]+"], "xx foo12 b"),
      ("patterns", #["[a-c]+x", "zz+"], "abc zzz cbax")] do
    let some re ← mkRe pats | continue
    let input := Input.new (bs hay)
    let c0 := re.createCache
    let nm := s!"automata-meta-hybrid/half/{name}"
    let (h1, c1) := half re input c0
    check s!"{nm}: found" h1.isSome
    checkEq s!"{nm}/search_half: reverse cache untouched" (rev c1) (rev c0)
    check s!"{nm}/search_half: forward cache used" ((fwd c1).misses > 0)
    let (m1, c2) := isMatch re input c0
    check s!"{nm}: is_match found" m1
    checkEq s!"{nm}/is_match: reverse cache untouched" (rev c2) (rev c0)
    check s!"{nm}/is_match: forward cache used" ((fwd c2).misses > 0)
    -- Control: a full search does use the reverse cache, so the check above can fail.
    let (_, c3) := search re input c0
    check s!"{nm}/control: search uses the reverse cache" (rev c3 != rev c0)

/-! ### `search_slots`: the four outcomes of `try_search_mayfail` -/

def captureTests : TestM Unit := do
  let pats := #["(zzz)", "(\\Bfoo)(bar)?", "(f)(o)o"]
  let some re ← mkRe pats | return
  let some ref ← mkRe pats { hybrid := false } | return
  let some c := coreOf re | return
  let wide := re.createCaptures.slots
  -- 1. A definitive match: the capture search runs on the span, anchored to the winning pattern.
  --    `\B` needs the byte before the span (`x`), so a sliced haystack would not match.
  let m := windowed "xfoobar" 1 7
  let (mayfail, c1) := (c.trySearchMayfail m).run re.createCache
  match mayfail with
  | some (.ok (some mm)) => checkEq "automata-meta-hybrid/captures/1: the lazy DFA's match" (mm.pattern.asUsize, mm.start, mm.end) (1, 1, 7)
  | _ => fail "automata-meta-hybrid/captures/1" "not a match"
  let (s1, c1) := (re.searchSlotsWith m wide).run c1
  let (sr, _) := (ref.searchSlotsWith m wide).run ref.createCache
  checkEq "automata-meta-hybrid/captures/1: slots equal the PikeVM's" s1 sr
  checkEq "automata-meta-hybrid/captures/1: the winning pattern" (s1.1.map (·.asUsize)) (some 1)
  check "automata-meta-hybrid/captures/1: the groups are there" (s1.2.any (·.isSome))
  checkEq "automata-meta-hybrid/captures/1: the PikeVM ran once" c1.nofail 1
  -- The match starts after the search start: the capture search must run on the match's span.
  let whole := windowed "xfoobar" 0 7
  let (sw, kw) := (re.searchSlotsWith whole wide).run re.createCache
  let (swr, _) := (ref.searchSlotsWith whole wide).run ref.createCache
  checkEq "automata-meta-hybrid/captures/1: match after the search start" sw swr
  checkEq "automata-meta-hybrid/captures/1: match after the search start: pattern 1" (sw.1.map (·.asUsize)) (some 1)
  checkEq "automata-meta-hybrid/captures/1: match after the search start: ran once" kw.nofail 1
  -- A window origin: `^` is true only at the window's start. A window of the same bytes, longer.
  let some re2 ← mkRe #["^(foo)(bar)"] | return
  let some ref2 ← mkRe #["^(foo)(bar)"] { hybrid := false } | return
  let w := windowed "xxfoobar" 2 8 (win := 2)
  let (o2, k2) := (re2.searchSlotsWith w re2.createCaptures.slots).run re2.createCache
  let (o2r, _) := (ref2.searchSlotsWith w ref2.createCaptures.slots).run ref2.createCache
  checkEq "automata-meta-hybrid/captures/1: window origin kept" o2 o2r
  check "automata-meta-hybrid/captures/1: window origin: a match" o2.1.isSome
  checkEq "automata-meta-hybrid/captures/1: window origin: ran once" k2.nofail 1
  -- 2. A definitive miss: nothing runs on the PikeVM, the slots come back as given. The prefilter
  --    finds `foo` at the start of the haystack, where `\B` is false, so the lazy DFA does run.
  let some re2m ← mkRe #["(zzz)", "(\\Bfoo)(bar)?"] | return
  let some c2m := coreOf re2m | return
  let miss := windowed "foo zz" 0 6
  match (c2m.trySearchMayfail miss).run re2m.createCache with
  | (some (.ok none), _) => pass
  | _ => fail "automata-meta-hybrid/captures/2" "not a definitive miss"
  let wide2 := re2m.createCaptures.slots
  let (s2, k) := (re2m.searchSlotsWith miss wide2).run re2m.createCache
  checkEq "automata-meta-hybrid/captures/2: no match" s2.1 none
  checkEq "automata-meta-hybrid/captures/2: the slots as given" s2.2 wide2
  checkEq "automata-meta-hybrid/captures/2: the PikeVM did not run" k.nofail 0
  check "automata-meta-hybrid/captures/2: the lazy DFA ran" ((fwd k).misses > 0)
  -- 3. A retryable failure: the capture search runs on the original input (a window after `é`,
  --    where the lazy DFA quits reading the look-behind byte and `\B` sees `é` as a word byte).
  let some re3 ← mkRe #["(\\Bfoo)"] | return
  let some ref3 ← mkRe #["(\\Bfoo)"] { hybrid := false } | return
  let some c3 := coreOf re3 | return
  let q := windowed "éfoo" 2 5
  match (c3.trySearchMayfail q).run re3.createCache with
  | (some (.error e), _) => checkEq "automata-meta-hybrid/captures/3: a quit" e (RetryFailError.fromOffset 1)
  | _ => fail "automata-meta-hybrid/captures/3" "not a retryable failure"
  let (s3, k3) := (re3.searchSlotsWith q re3.createCaptures.slots).run re3.createCache
  let (s3r, _) := (ref3.searchSlotsWith q ref3.createCaptures.slots).run ref3.createCache
  checkEq "automata-meta-hybrid/captures/3: slots equal the PikeVM's on the original input" s3 s3r
  checkEq "automata-meta-hybrid/captures/3: the match is in the original's offsets" (s3.2) #[some 2, some 5, some 2, some 5]
  checkEq "automata-meta-hybrid/captures/3: the PikeVM ran once" k3.nofail 1
  -- 4. An absent engine: the same, with no lazy DFA.
  for (nm, cfg) in [("hybrid off", ({ hybrid := false } : Config)), ("capacity 0", { hybridCacheCapacity := 0 })] do
    let some re4 ← mkRe #["(\\Bfoo)"] cfg | continue
    let some c4 := coreOf re4 | continue
    check s!"automata-meta-hybrid/captures/4 ({nm}): no engine" c4.hybrid.isNone
    match (c4.trySearchMayfail q).run re4.createCache with
    | (none, _) => pass
    | _ => fail s!"automata-meta-hybrid/captures/4 ({nm})" "an engine answered"
    let (s4, k4) := (re4.searchSlotsWith q re4.createCaptures.slots).run re4.createCache
    checkEq s!"automata-meta-hybrid/captures/4 ({nm}): slots" s4 s3r
    checkEq s!"automata-meta-hybrid/captures/4 ({nm}): the PikeVM ran once" k4.nofail 1
  -- A reverse failure after the forward search succeeded is a retryable failure too.
  let some re5 ← mkRe #["(\\Bfoo\\b)"] | return
  let some ref5 ← mkRe #["(\\Bfoo\\b)"] { hybrid := false } | return
  let some c5 := coreOf re5 | return
  let r5 := windowed "éxfoo" 0 6
  match (c5.trySearchMayfail r5).run re5.createCache with
  | (some (.error e), _) => checkEq "automata-meta-hybrid/captures/3: reverse quit offset" e (RetryFailError.fromOffset 1)
  | _ => fail "automata-meta-hybrid/captures/3b" "not a retryable failure"
  let (s5, k5) := (re5.searchSlotsWith r5 re5.createCaptures.slots).run re5.createCache
  let (s5r, _) := (ref5.searchSlotsWith r5 ref5.createCaptures.slots).run ref5.createCache
  checkEq "automata-meta-hybrid/captures/3b: slots equal the PikeVM's" s5 s5r
  checkEq "automata-meta-hybrid/captures/3b: the PikeVM ran once" k5.nofail 1
  check "automata-meta-hybrid/captures/3b: the forward search's work is kept" ((fwd k5).misses > 0)
  -- The outcome of the three engine-less cases is one and the same answer, and equals `capturesIter`'s
  -- first item: `search_captures` is `search_slots`.
  let caps := (re.searchCapturesWith m re.createCaptures).run' re.createCache
  checkEq "automata-meta-hybrid/captures/search_captures" (caps.pid.map (·.asUsize), caps.slots) (sr.1.map (·.asUsize), sr.2)

/-! ### 300+ pairs: hybrid on, off, at the smallest capacity, and at 0 -/

def pick (g : Rng) (xs : Array String) : String × Rng :=
  let (i, g) := g.below xs.size
  (xs[i]!, g)

def atoms : Array String :=
  #["a", "b", "c", "x", "foo", "bar", "é", "é+", "\\w", "[a-c]", "[^b]", ".", "\\b", "\\B", "^", "$", "(?m)^", "(?m)$",
    "[aé]", "\\s", " ", "(?i)A", "a|b", "(?:ab|a)", "(?:a|ab)", "(a)", "(b|c)", "(\\w)", "(?-u)\\b", "(?-u)\\B",
    "\\n", "(?s).", "\\z", "\\A", "b|", "(x*)", "[a-z]+"]

def quants : Array String := #["", "", "", "*", "+", "?", "{2}", "{1,3}", "*?", "+?", "??"]

def genPattern (g : Rng) : String × Rng := Id.run do
  let (n, g) := g.below 4
  let mut g := g
  let mut s := ""
  for _ in [0:n + 1] do
    let (a, g') := pick g atoms
    let (q, g') := pick g' quants
    s := s ++ (if q.isEmpty then a else s!"(?:{a}){q}")
    g := g'
  let (alt, g2) := g.below 5
  if alt == 0 then
    let (a, g3) := pick g2 atoms
    return (s ++ "|" ++ a, g3)
  return (s, g2)

def genHaystack (g : Rng) : ByteArray × Rng := Id.run do
  let parts : Array ByteArray :=
    #["a", "b", "c", "x", " ", "é", "\n", "ab", "aab", "ba", "A", "foo", "bar", "fooé", "éfoo", "xfoo"].map (·.toUTF8) |>.push ⟨#[0xFF]⟩
  let (n, g) := g.below 16
  let mut g := g
  let mut hay := ByteArray.empty
  for _ in [0:n] do
    let (i, g') := g.below parts.size
    hay := hay ++ parts[i]!
    g := g'
  return (hay, g)

/-- The four operations on a regex and a cache, and the cache they leave: search, search_half,
is_match and search_captures (every group), in that order, on one cache. -/
def ops (re : Regex) (input : Input) (cache : Cache) :
    (Option Match × Option HalfMatch × Bool × (Option PatternID × Array (Option Nat))) × Cache :=
  let (m, c) := search re input cache
  let (h, c) := half re input c
  let (i, c) := isMatch re input c
  let (caps, c) := (re.searchCapturesWith input re.createCaptures).run c
  ((m, h, i, (caps.pid, caps.slots)), c)

def hasUnicodeBoundary (p : String) : Bool :=
  (p.splitOn "\\b").length > 1 || (p.splitOn "\\B").length > 1

def randomPairs : TestM Unit := do
  let mut g : Rng := { state := 0x5EED17F5 }
  let mut pairs := 0
  let mut tries := 0
  let mut multi := 0
  let mut empties := 0
  let mut noMatch := 0
  let mut windows := 0
  let mut nonAsciiQuit := 0
  let mut groups := 0
  let mut groupMatches := 0
  let mut lazyOnly := 0
  let mut zeroNoEngine := 0
  let mut lazyPairs := 0
  let mut tinyBuilt := 0
  let mut tinyFell := 0
  let mut diffs := 0
  let mut checks := 0
  let offCfg : Config := { hybrid := false }
  while pairs < 330 && tries < 5000 do
    tries := tries + 1
    let (np, g1) := g.below 4
    g := g1
    let np := if np == 0 then 2 else if np == 1 then 3 else 1
    let mut pats := #[]
    for _ in [0:np] do
      let (p, g') := genPattern g
      pats := pats.push p
      g := g'
    let (hay, g') := genHaystack g
    g := g'
    let (wsel, g') := g.below 3
    let (ws, g') := g'.below (hay.size + 1)
    let (we, g') := g'.below (hay.size + 1)
    let (wo, g') := g'.below (hay.size + 1)
    g := g'
    let .ok ref := Regex.builder.configure offCfg |>.buildMany pats | continue
    let .ok reOn := Regex.newMany pats | continue
    let s := min ws we
    let e := max ws we
    -- Inputs: the whole haystack, and (two times out of three) a window with a logical start.
    let isWin := wsel != 0
    let full := Input.new hay
    let win : Input := { (Input.new hay).setRange s e with haystackStart := min wo s }
    let some tinyCap := (hybridOf reOn).map (fun h => let (a, b) := minima h; max a b) | do
      -- No lazy DFA for this regex (a literal strategy): nothing to compare but the answers.
      pairs := pairs + 1
      let want := ops ref full ref.createCache
      let got := ops reOn full reOn.createCache
      checks := checks + 1
      if want.1 != got.1 then fail "automata-meta/hybrid-pairs" s!"{pats} on {repr hay.data}: literal strategy"; diffs := diffs + 1
      continue
    let .ok tiny := Regex.builder.configure { hybridCacheCapacity := tinyCap } |>.buildMany pats | continue
    let .ok zero := Regex.builder.configure { hybridCacheCapacity := 0 } |>.buildMany pats | continue
    pairs := pairs + 1
    lazyPairs := lazyPairs + 1
    if (hybridOf zero).isNone then zeroNoEngine := zeroNoEngine + 1
    if (hybridOf tiny).isSome then tinyBuilt := tinyBuilt + 1
    let inputs := if isWin then [full, win] else [full]
    let mut cOn := reOn.createCache
    let mut cTiny := tiny.createCache
    let mut cOff := ref.createCache
    let mut cZero := zero.createCache
    let mut anyMatch := false
    let mut anyEmpty := false
    for input in inputs do
      let (want, c1) := ops ref input cOff
      cOff := c1
      let (a, c2) := ops reOn input cOn
      cOn := c2
      let (b, c3) := ops tiny input cTiny
      cTiny := c3
      let (z, c4) := ops zero input cZero
      cZero := c4
      for (nm, got) in [("on", a), ("smallest capacity", b), ("capacity 0", z)] do
        checks := checks + 1
        if got != want then
          diffs := diffs + 1
          fail s!"automata-meta/hybrid-pairs/{nm}" s!"{pats} on {repr hay.data} window {repr input.span}: hybrid off {repr want.1}, {repr got.1}"
      if want.1.isSome then anyMatch := true
      if want.1.any (·.isEmpty) then anyEmpty := true
    if np > 1 then multi := multi + 1
    if anyEmpty then empties := empties + 1
    if !anyMatch then noMatch := noMatch + 1
    if isWin then windows := windows + 1
    let explicit := reOn.createCaptures.slots.size > 2 * reOn.patternLen
    if explicit then groups := groups + 1
    if explicit && anyMatch then groupMatches := groupMatches + 1
    if pats.any hasUnicodeBoundary && !hay.data.all (· < 0x80) && cOn.nofail > 0 then nonAsciiQuit := nonAsciiQuit + 1
    if cOn.nofail == 0 && (fwd cOn).misses > 0 then lazyOnly := lazyOnly + 1
    if cTiny.nofail > 0 then tinyFell := tinyFell + 1
  IO.println s!"  [hybrid pairs] {pairs} pairs of {tries} tries, {checks} comparisons: {multi} with several patterns, {empties} with an empty match, {noMatch} with no match, {windows} with a window, {nonAsciiQuit} quit (a Unicode word boundary on a non-ASCII haystack), {groups} with explicit groups ({groupMatches} that matched), {lazyOnly} answered by the lazy DFA alone, {tinyBuilt} built at the smallest capacity ({tinyFell} of them ran the PikeVM), {zeroNoEngine} with no engine at capacity 0"
  check s!"automata-meta/hybrid-pairs/count: {pairs}, at least 300" (pairs ≥ 300)
  checkEq "automata-meta/hybrid-pairs/differences" diffs 0
  for (k, n, floor) in [("several patterns", multi, 60), ("an empty match", empties, 30), ("no match", noMatch, 20),
      ("a window", windows, 150), ("a quit on a non-ASCII haystack", nonAsciiQuit, 25),
      ("explicit groups", groups, 100), ("explicit groups that matched", groupMatches, 50),
      ("the lazy DFA alone", lazyOnly, 100), ("the smallest capacity built", tinyBuilt, 150),
      ("the smallest capacity falling back", tinyFell, 5)] do
    check s!"automata-meta/hybrid-pairs/covers {k}: {n}, at least {floor}" (n ≥ floor)
  checkEq "automata-meta/hybrid-pairs/capacity 0 has no engine for the regexes that have one" zeroNoEngine lazyPairs

/-- PLAN.md P13.32 (run first): `Search.scanFwdFast`, which reads the two tables directly, gives the
result of `Search.scanFwd`, which calls `DFA.nextStateUntagged` and `ByteClasses.get`: on the forward
lazy DFA of random regexes and the cache real searches left (so that the table holds known transitions,
unknown ones and tagged ones), for every state the cache holds, from every position of the haystack,
with `stop` at the end and at the middle. (Both read out of bounds with a panic, `stop` past the haystack
or a state past the table, so the check stays within them: a call from `fwdLoop` always does.) -/
def scanFwdChecks : TestM Unit := do
  let same (a b : Hybrid.Search.Scan) : Bool :=
    a.pos == b.pos && a.prev == b.prev && a.next == b.next && a.stopped == b.stopped
  let mut g : Rng := { state := 0x5CA7F0D }
  let mut sets := 0
  let mut tries := 0
  let mut comps := 0
  let mut stoppedN := 0
  let mut ranOut := 0
  let mut longRuns := 0
  let mut unknownN := 0
  let mut diffs := 0
  while sets < 120 && tries < 5000 do
    tries := tries + 1
    let (np, g1) := g.below 3
    g := g1
    let mut pats := #[]
    for _ in [0:np + 1] do
      let (p, g') := genPattern g
      pats := pats.push p
      g := g'
    let (hay, g') := genHaystack g
    g := g'
    let .ok re := Regex.newMany pats | continue
    let some h := hybridOf re | continue
    let (_, c1) := search re (Input.new hay) re.createCache
    let (_, c2) := isMatch re (Input.new hay) c1
    let some hc := c2.hybrid | continue
    let dfa := h.forward
    let cache := hc.forward
    sets := sets + 1
    let stride := 1 <<< dfa.stride2
    for i in [0:cache.states.size] do
      let sid := Hybrid.LazyStateID.newUnchecked (i * stride)
      for pos in [0:hay.size + 1] do
        for stop in [hay.size, (pos + hay.size) / 2] do
          let a := Hybrid.Search.scanFwd dfa cache hay stop pos sid
          let b := Hybrid.Search.scanFwdFast dfa.classes.classes cache.trans hay stop pos sid
          comps := comps + 1
          if a.stopped then stoppedN := stoppedN + 1 else ranOut := ranOut + 1
          if a.pos > pos + 1 then longRuns := longRuns + 1
          if a.stopped && a.next.isUnknown then unknownN := unknownN + 1
          if !same a b then
            diffs := diffs + 1
            fail "automata-meta/scanFwdFast" s!"{pats} on {repr hay.data}: sid {repr sid} pos {pos} stop {stop}"
  IO.println s!"  [scanFwdFast] {sets} regexes of {tries} tries, {comps} comparisons ({stoppedN} stopped, {unknownN} of them at an unknown transition, {ranOut} ran to the end, {longRuns} that followed more than one transition)"
  checkEq "automata-meta/scanFwdFast/differences" diffs 0
  for (k, n, floor) in [("regexes", sets, 100), ("comparisons", comps, 10000), ("stopped scans", stoppedN, 1000), ("scans stopped at an unknown transition", unknownN, 100),
      ("scans that ran to the end", ranOut, 1000), ("long runs", longRuns, 500)] do
    check s!"automata-meta/scanFwdFast/covers {k}: {n}, at least {floor}" (n ≥ floor)

def run : TestM Unit := do
  buildTests
  capacityTests
  dispatchTests
  clearTests
  fallbackTests
  halfTests
  captureTests
  randomPairs
  scanFwdChecks

end Tests.AutomataMetaHybrid
