import Tests.Harness
import CODE.Leangrep.AhoCorasick.Ahocorasick

/-!
Suite `aho-corasick` (PLAN.md P18.6a): the Aho-Corasick automata of `Leangrep/AhoCorasick/`.

* `tables`: the tests of `aho-corasick-1.1.4/src/tests.rs` for leftmost-first, unanchored searches
  (`AC_LEFTMOST_FIRST`: the collections `BASICS`, `NON_OVERLAPPING`, `LEFTMOST`, `LEFTMOST_FIRST`
  and `REGRESSION`, 89 tests, names kept), on the noncontiguous NFA and on the DFA: Rust's
  `search_leftmost_first::nfa_noncontig_no_prefilter` and `search_leftmost_first::dfa_no_prefilter`.
  Not ported: the collections of the other match kinds and of anchored, overlapping and stream
  searches, and the configurations of what the port does not have (the contiguous NFA, the crate's
  prefilters, `StartKind::Both`, `ascii_case_insensitive`, `dense_depth`, `byte_classes(false)`).
* `againstFindAt`: both automata against the packed Rabin-Karp's `findAt`, which is proved to return
  the leftmost-first match (`findAt_spec`), on random needle sets, from every start and with two ends.
* `semantics`: the executable form of the specification the proofs use
  (`LeangrepProofs/AhoCorasick/`): `TransWF` on the three stages of the NFA, `TrieWF` on
  `NFA.trie`, `FailWF` and `NextSpec` on `NFA.unshuffled` and `NFA.new`, and the fields of `Sem`
  on `NFA.new` and on the DFA built from it, on random needle sets.
-/
namespace Tests.AhoCorasick
open Leangrep.AhoCorasick Leangrep.AhoCorasick.Nfa.Noncontiguous
open Leangrep.AhoCorasick.Packed (RabinKarp)

/-- `SearchTest` of `tests.rs`: needles, a haystack, and every match `(pattern, start, end)`. -/
structure SearchTest where
  name : String
  patterns : Array String
  haystack : String
  «matches» : Array (Nat × Nat × Nat)

def BASICS : Array SearchTest := #[
  ⟨"basic000", #[], "", #[]⟩,
  ⟨"basic001", #[""], "a", #[(0, 0, 0), (0, 1, 1)]⟩,
  ⟨"basic002", #["a"], "", #[]⟩,
  ⟨"basic010", #["a"], "a", #[(0, 0, 1)]⟩,
  ⟨"basic020", #["a"], "aa", #[(0, 0, 1), (0, 1, 2)]⟩,
  ⟨"basic030", #["a"], "aaa", #[(0, 0, 1), (0, 1, 2), (0, 2, 3)]⟩,
  ⟨"basic040", #["a"], "aba", #[(0, 0, 1), (0, 2, 3)]⟩,
  ⟨"basic050", #["a"], "bba", #[(0, 2, 3)]⟩,
  ⟨"basic060", #["a"], "bbb", #[]⟩,
  ⟨"basic070", #["a"], "bababbbba", #[(0, 1, 2), (0, 3, 4), (0, 8, 9)]⟩,
  ⟨"basic100", #["aa"], "", #[]⟩,
  ⟨"basic110", #["aa"], "aa", #[(0, 0, 2)]⟩,
  ⟨"basic120", #["aa"], "aabbaa", #[(0, 0, 2), (0, 4, 6)]⟩,
  ⟨"basic130", #["aa"], "abbab", #[]⟩,
  ⟨"basic140", #["aa"], "abbabaa", #[(0, 5, 7)]⟩,
  ⟨"basic200", #["abc"], "abc", #[(0, 0, 3)]⟩,
  ⟨"basic210", #["abc"], "zazabzabcz", #[(0, 6, 9)]⟩,
  ⟨"basic220", #["abc"], "zazabczabcz", #[(0, 3, 6), (0, 7, 10)]⟩,
  ⟨"basic300", #["a", "b"], "", #[]⟩,
  ⟨"basic310", #["a", "b"], "z", #[]⟩,
  ⟨"basic320", #["a", "b"], "b", #[(1, 0, 1)]⟩,
  ⟨"basic330", #["a", "b"], "a", #[(0, 0, 1)]⟩,
  ⟨"basic340", #["a", "b"], "abba", #[(0, 0, 1), (1, 1, 2), (1, 2, 3), (0, 3, 4)]⟩,
  ⟨"basic350", #["b", "a"], "abba", #[(1, 0, 1), (0, 1, 2), (0, 2, 3), (1, 3, 4)]⟩,
  ⟨"basic360", #["abc", "bc"], "xbc", #[(1, 1, 3)]⟩,
  ⟨"basic400", #["foo", "bar"], "", #[]⟩,
  ⟨"basic410", #["foo", "bar"], "foobar", #[(0, 0, 3), (1, 3, 6)]⟩,
  ⟨"basic420", #["foo", "bar"], "barfoo", #[(1, 0, 3), (0, 3, 6)]⟩,
  ⟨"basic430", #["foo", "bar"], "foofoo", #[(0, 0, 3), (0, 3, 6)]⟩,
  ⟨"basic440", #["foo", "bar"], "barbar", #[(1, 0, 3), (1, 3, 6)]⟩,
  ⟨"basic450", #["foo", "bar"], "bafofoo", #[(0, 4, 7)]⟩,
  ⟨"basic460", #["bar", "foo"], "bafofoo", #[(1, 4, 7)]⟩,
  ⟨"basic470", #["foo", "bar"], "fobabar", #[(1, 4, 7)]⟩,
  ⟨"basic480", #["bar", "foo"], "fobabar", #[(0, 4, 7)]⟩,
  ⟨"basic600", #[""], "", #[(0, 0, 0)]⟩,
  ⟨"basic610", #[""], "a", #[(0, 0, 0), (0, 1, 1)]⟩,
  ⟨"basic620", #[""], "abc", #[(0, 0, 0), (0, 1, 1), (0, 2, 2), (0, 3, 3)]⟩,
  ⟨"basic700", #["yabcdef", "abcdezghi"], "yabcdefghi", #[(0, 0, 7)]⟩,
  ⟨"basic710", #["yabcdef", "abcdezghi"], "yabcdezghi", #[(1, 1, 10)]⟩,
  ⟨"basic720", #["yabcdef", "bcdeyabc", "abcdezghi"], "yabcdezghi", #[(2, 1, 10)]⟩
]

def NON_OVERLAPPING : Array SearchTest := #[
  ⟨"nover010", #["abcd", "bcd", "cd"], "abcd", #[(0, 0, 4)]⟩,
  ⟨"nover020", #["bcd", "cd", "abcd"], "abcd", #[(2, 0, 4)]⟩,
  ⟨"nover030", #["abc", "bc"], "zazabcz", #[(0, 3, 6)]⟩,
  ⟨"nover100", #["ab", "ba"], "abababa", #[(0, 0, 2), (0, 2, 4), (0, 4, 6)]⟩,
  ⟨"nover200", #["foo", "foo"], "foobarfoo", #[(0, 0, 3), (0, 6, 9)]⟩,
  ⟨"nover300", #["", ""], "", #[(0, 0, 0)]⟩,
  ⟨"nover310", #["", ""], "a", #[(0, 0, 0), (0, 1, 1)]⟩
]

def LEFTMOST : Array SearchTest := #[
  ⟨"leftmost000", #["ab", "ab"], "abcd", #[(0, 0, 2)]⟩,
  ⟨"leftmost010", #["a", ""], "a", #[(0, 0, 1)]⟩,
  ⟨"leftmost011", #["a", ""], "ab", #[(0, 0, 1), (1, 2, 2)]⟩,
  ⟨"leftmost020", #["", ""], "a", #[(0, 0, 0), (0, 1, 1)]⟩,
  ⟨"leftmost030", #["a", "ab"], "aa", #[(0, 0, 1), (0, 1, 2)]⟩,
  ⟨"leftmost031", #["ab", "a"], "aa", #[(1, 0, 1), (1, 1, 2)]⟩,
  ⟨"leftmost032", #["ab", "a"], "xayabbbz", #[(1, 1, 2), (0, 3, 5)]⟩,
  ⟨"leftmost300", #["abcd", "bce", "b"], "abce", #[(1, 1, 4)]⟩,
  ⟨"leftmost310", #["abcd", "ce", "bc"], "abce", #[(2, 1, 3)]⟩,
  ⟨"leftmost320", #["abcd", "bce", "ce", "b"], "abce", #[(1, 1, 4)]⟩,
  ⟨"leftmost330", #["abcd", "bce", "cz", "bc"], "abcz", #[(3, 1, 3)]⟩,
  ⟨"leftmost340", #["bce", "cz", "bc"], "bcz", #[(2, 0, 2)]⟩,
  ⟨"leftmost350", #["abc", "bd", "ab"], "abd", #[(2, 0, 2)]⟩,
  ⟨"leftmost360", #["abcdefghi", "hz", "abcdefgh"], "abcdefghz", #[(2, 0, 8)]⟩,
  ⟨"leftmost370", #["abcdefghi", "cde", "hz", "abcdefgh"], "abcdefghz", #[(3, 0, 8)]⟩,
  ⟨"leftmost380", #["abcdefghi", "hz", "abcdefgh", "a"], "abcdefghz", #[(2, 0, 8)]⟩,
  ⟨"leftmost390", #["b", "abcdefghi", "hz", "abcdefgh"], "abcdefghz", #[(3, 0, 8)]⟩,
  ⟨"leftmost400", #["h", "abcdefghi", "hz", "abcdefgh"], "abcdefghz", #[(3, 0, 8)]⟩,
  ⟨"leftmost410", #["z", "abcdefghi", "hz", "abcdefgh"], "abcdefghz", #[(3, 0, 8), (0, 8, 9)]⟩
]

def LEFTMOST_FIRST : Array SearchTest := #[
  ⟨"leftfirst000", #["ab", "abcd"], "abcd", #[(0, 0, 2)]⟩,
  ⟨"leftfirst010", #["", "a"], "a", #[(0, 0, 0), (0, 1, 1)]⟩,
  ⟨"leftfirst011", #["", "a", ""], "a", #[(0, 0, 0), (0, 1, 1)]⟩,
  ⟨"leftfirst012", #["a", "", ""], "a", #[(0, 0, 1)]⟩,
  ⟨"leftfirst013", #["", "", "a"], "a", #[(0, 0, 0), (0, 1, 1)]⟩,
  ⟨"leftfirst014", #["a", ""], "a", #[(0, 0, 1)]⟩,
  ⟨"leftfirst015", #["a", ""], "ab", #[(0, 0, 1), (1, 2, 2)]⟩,
  ⟨"leftfirst020", #["abcd", "ab"], "abcd", #[(0, 0, 4)]⟩,
  ⟨"leftfirst030", #["ab", "ab"], "abcd", #[(0, 0, 2)]⟩,
  ⟨"leftfirst040", #["a", "ab"], "xayabbbz", #[(0, 1, 2), (0, 3, 4)]⟩,
  ⟨"leftfirst100", #["abcdefg", "bcde", "bcdef"], "abcdef", #[(1, 1, 5)]⟩,
  ⟨"leftfirst110", #["abcdefg", "bcdef", "bcde"], "abcdef", #[(1, 1, 6)]⟩,
  ⟨"leftfirst300", #["abcd", "b", "bce"], "abce", #[(1, 1, 2)]⟩,
  ⟨"leftfirst310", #["abcd", "b", "bce", "ce"], "abce", #[(1, 1, 2), (3, 2, 4)]⟩,
  ⟨"leftfirst320", #["a", "abcdefghi", "hz", "abcdefgh"], "abcdefghz", #[(0, 0, 1), (2, 7, 9)]⟩,
  ⟨"leftfirst330", #["a", "abab"], "abab", #[(0, 0, 1), (0, 2, 3)]⟩,
  ⟨"leftfirst400", #["amwix", "samwise", "sam"], "Zsamwix", #[(2, 1, 4)]⟩
]

def REGRESSION : Array SearchTest := #[
  ⟨"regression010", #["inf", "ind"], "infind", #[(0, 0, 3), (1, 3, 6)]⟩,
  ⟨"regression020", #["ind", "inf"], "infind", #[(1, 0, 3), (0, 3, 6)]⟩,
  ⟨"regression030", #["libcore/", "libstd/"], "libcore/char/methods.rs", #[(0, 0, 8)]⟩,
  ⟨"regression040", #["libstd/", "libcore/"], "libcore/char/methods.rs", #[(1, 0, 8)]⟩,
  ⟨"regression050", #["\x00\x00\x01", "\x00\x00\x00"], "\x00\x00\x00", #[(1, 0, 3)]⟩,
  ⟨"regression060", #["\x00\x00\x00", "\x00\x00\x01"], "\x00\x00\x00", #[(0, 0, 3)]⟩
]


/-- `AC_LEFTMOST_FIRST`. -/
def AC_LEFTMOST_FIRST : Array (Array SearchTest) :=
  #[BASICS, NON_OVERLAPPING, LEFTMOST, LEFTMOST_FIRST, REGRESSION]

/-- `FindIter` (`automaton.rs`): the matches of `find`, one after the other. An empty match where
the match before ended is not reported: the search is made again one byte on. -/
def findIter (ac : AhoCorasick) (hay : ByteArray) : Array (Nat × Nat × Nat) := Id.run do
  let mut out := #[]
  let mut start := 0
  let mut last : Option Nat := none
  for _ in [0:hay.size + 2] do
    let some m := ac.find hay start hay.size | break
    let mut m := m
    if m.start == m.stop && some m.stop == last then
      start := start + 1
      let some m' := ac.find hay start hay.size | break
      m := m'
    start := m.stop
    last := some m.stop
    out := out.push (m.id, m.start, m.stop)
  return out

/-- `run_search_tests` for one automaton. -/
def tables : TestM Unit := do
  for (kind, cfg) in [(AhoCorasickKind.noncontiguousNFA, "nfa_noncontig_no_prefilter"),
      (AhoCorasickKind.dfa, "dfa_no_prefilter")] do
    for coll in AC_LEFTMOST_FIRST do
      for t in coll do
        let ac := AhoCorasick.new kind (t.patterns.map (·.toUTF8))
        checkEq s!"aho-corasick/search_leftmost_first::{cfg}/{t.name}"
          (findIter ac t.haystack.toUTF8) t.«matches»

/-- Random needles: `n` of them, 1 to `maxLen` bytes each, over the first `alpha` letters. -/
def randomNeedles (g : Rng) (n maxLen alpha : Nat) : Array ByteArray × Rng := Id.run do
  let mut g := g
  let mut pats : Array ByteArray := #[]
  for _ in [0:n] do
    let (len, g1) := g.below maxLen
    g := g1
    let mut p := ByteArray.empty
    for _ in [0:len + 1] do
      let (c, g2) := g.below alpha
      g := g2
      p := p.push (97 + c).toUInt8
    pats := pats.push p
  return (pats, g)

/-- Both automata return what `RabinKarp.findAt` returns. -/
def againstFindAt : TestM Unit := do
  let mut g : Rng := {}
  let mut runs := 0
  let mut bad := 0
  for _ in [0:3000] do
    let (alpha, g1) := g.below 2
    let (n, g2) := g1.below 7
    let (pats, g3) := randomNeedles g2 (n + 1) 5 (alpha + 2)
    let (hlen, g4) := g3.below 25
    g := g4
    let mut hay := ByteArray.empty
    for _ in [0:hlen] do
      let (c, g5) := g.below (alpha + 2)
      g := g5
      hay := hay.push (97 + c).toUInt8
    let some rk := RabinKarp.new pats | fail "aho-corasick/against-findAt/new" s!"{pats}"; continue
    let nfa := AhoCorasick.new .noncontiguousNFA pats
    let dfa := AhoCorasick.new .dfa pats
    for start in [0:hay.size + 2] do
      for stop in [hay.size - 1, hay.size + 1] do
        let want := rk.findAt hay start stop
        runs := runs + 2
        if nfa.find hay start stop != want then bad := bad + 1
        if dfa.find hay start stop != want then bad := bad + 1
  IO.println s!"  aho-corasick/against-findAt: {runs} comparisons, {bad} mismatches"
  checkEq "aho-corasick/against-findAt" bad 0

/-! ### The specification, in executable form -/

/-- `Occurs` (`LeangrepProofs`): the needle occurs in `buf` at `p` and ends by `hi`. -/
def occursAt (pat buf : ByteArray) (p hi : Nat) : Bool :=
  p + pat.size ≤ hi && (List.range pat.size).all fun j => buf[p + j]! == pat[j]!

/-- `Live`: no earlier needle is a proper prefix of needle `i`. -/
def live (pats : Array ByteArray) (i : Nat) : Bool :=
  (List.range i).all fun j =>
    !(pats[j]!.size < pats[i]!.size && occursAt pats[j]! pats[i]! 0 pats[i]!.size)

/-- `InT`: `buf[lo:hi]` is a prefix of a live needle. -/
def inT (pats : Array ByteArray) (buf : ByteArray) (lo hi : Nat) : Bool :=
  (List.range pats.size).any fun i =>
    live pats i && hi - lo ≤ pats[i]!.size &&
      (List.range (hi - lo)).all fun x => buf[lo + x]! == pats[i]![x]!

/-- `NoOccBefore`: no needle occurs in `buf[lo:hi]` starting before `k`. -/
def noOccBefore (pats : Array ByteArray) (buf : ByteArray) (lo k hi : Nat) : Bool :=
  (List.range pats.size).all fun i =>
    (List.range (k - lo)).all fun d => !occursAt pats[i]! buf (lo + d) hi

/-- The label of every state `Lab` reaches (the bytes of the trie path to it), and whether some
state was reached twice. -/
def labels (nfa : NFA) : Array (Option ByteArray) × Bool := Id.run do
  let uid := nfa.special.startUnanchoredId
  let mut lab : Array (Option ByteArray) := Array.replicate nfa.states.size none
  lab := lab.set! uid (some ByteArray.empty)
  let mut twice := false
  let mut queue := #[uid]
  let mut head := 0
  while head < queue.size do
    let s := queue[head]!
    head := head + 1
    let u := (lab[s]!).getD ByteArray.empty
    for b in [0:256] do
      let t := nfa.followTransition s b.toUInt8
      if t != FAIL && t != DEAD && t != uid then
        if (lab[t]!).isSome then twice := true
        lab := lab.set! t (some (u.push b.toUInt8))
        queue := queue.push t
  return (lab, twice)

/-- The state whose label is `buf[lo:hi]`. -/
def stateOf (lab : Array (Option ByteArray)) (buf : ByteArray) (lo hi : Nat) : Option Nat :=
  (List.range lab.size).find? fun s => match lab[s]! with
    | some u => u.size == hi - lo && (List.range u.size).all fun x => u[x]! == buf[lo + x]!
    | none => false

/-- The checks of one needle set: `(checks, the first failure)`. -/
def semanticsOf (pats : Array ByteArray) (bytes : Array UInt8) : Nat × Option String := Id.run do
  let mut n := 0
  let mut bad : Option String := none
  let note (bad : Option String) (ok : Bool) (msg : String) : Option String :=
    if ok || bad.isSome then bad else some msg
  -- `TransWF` on the three stages; `TrieWF` on `NFA.trie`; `FailWF` and `NextSpec` on the two others
  for (name, nfa) in [("trie", NFA.trie pats), ("unshuffled", NFA.unshuffled pats), ("new", NFA.new pats)] do
    let uid := nfa.special.startUnanchoredId
    let (lab, twice) := labels nfa
    n := n + 3
    bad := note bad (uid != DEAD && uid != FAIL) s!"{name}: start_ne"
    bad := note bad (bytes.all fun b => nfa.followTransition DEAD b == DEAD) s!"{name}: dead_loop"
    bad := note bad (bytes.all fun b => nfa.followTransition uid b != FAIL) s!"{name}: start_loop"
    n := n + 1
    bad := note bad (!twice) s!"{name}: inj"
    n := n + 3
    bad := note bad nfa.states[DEAD]!.«matches».isEmpty s!"{name}: dead_matches"
    bad := note bad ((List.range 256).all fun b =>
      let t := nfa.followTransition uid b.toUInt8
      t == uid || (t != FAIL && t != DEAD)) s!"{name}: start_edge"
    bad := note bad (nfa.dense.all (· < nfa.states.size)) s!"{name}: dense_lt"
    -- a state's transitions are sorted, `followTransition` is the lookup in them, and two bytes
    -- of one class go to the same state (the first byte of a class stands for it)
    for s in [0:nfa.states.size] do
      let sparse := nfa.states[s]!.sparse
      n := n + 3
      bad := note bad ((List.range (sparse.size - 1)).all fun i => sparse[i]!.byte < sparse[i + 1]!.byte)
        s!"{name}: sparse_sorted (state {s})"
      bad := note bad ((List.range 256).all fun b =>
        nfa.followTransition s b.toUInt8 == followTransitionSparse sparse b.toUInt8)
        s!"{name}: follow_sparse (state {s})"
      bad := note bad ((List.range 255).all fun b =>
        nfa.byteClasses.get b.toUInt8 != nfa.byteClasses.get (b + 1).toUInt8 ||
          nfa.followTransition s b.toUInt8 == nfa.followTransition s (b + 1).toUInt8)
        s!"{name}: class_eq (state {s})"
    for i in [0:pats.size] do
      n := n + 2
      bad := note bad (nfa.patternLens[i]! == pats[i]!.size) s!"{name}: lens"
      bad := note bad (pats[i]!.size ≤ nfa.maxPatternLen) s!"{name}: maxLen"
      if live pats i then
        for d in [0:pats[i]!.size + 1] do
          n := n + 1
          bad := note bad (stateOf lab pats[i]! 0 d).isSome s!"{name}: complete (needle {i}, {d})"
    for s in [0:nfa.states.size] do
      let ms := nfa.states[s]!.«matches».toList
      n := n + 1
      bad := note bad (ms.zip (ms.drop 1) |>.all fun (a, b) => a < b) s!"{name}: sorted (state {s})"
      n := n + 1
      bad := note bad (nfa.states[s]!.fail < nfa.states.size &&
        nfa.states[s]!.sparse.all (·.next < nfa.states.size)) s!"{name}: fail_lt, next_lt (state {s})"
      let some u := lab[s]! | continue
      let hi := u.size
      n := n + 2
      bad := note bad (inT pats u 0 hi) s!"{name}: inT (state {s})"
      bad := note bad (hi == 0 || (List.range 256).all fun b =>
        let t := nfa.followTransition s b.toUInt8
        t == FAIL || (t != DEAD && t != uid)) s!"{name}: step_edge (state {s})"
      if name == "trie" then
        n := n + 2
        let own := (List.range pats.size).filter fun i =>
          live pats i && pats[i]!.size == hi && occursAt pats[i]! u 0 hi
        bad := note bad (ms == own) s!"trie: own (state {s}): {ms}, expected {own}"
        bad := note bad (hi == 0 || nfa.states[s]!.fail == uid) s!"trie: fail_start (state {s})"
      else
        -- `FailWF`: the failure transition and the matches
        n := n + 1
        let want := (List.range pats.size).filter fun i => live pats i &&
          (List.range (hi + 1)).any fun c =>
            c + pats[i]!.size == hi && occursAt pats[i]! u c hi && noOccBefore pats u 0 c hi
        bad := note bad (ms == want) s!"{name}: matches (state {s}): {ms}, expected {want}"
        if hi > 0 then
          n := n + 1
          let k := ((List.range (hi + 1)).find? fun k => k ≥ 1 && inT pats u k hi).getD hi
          let wantFail := if noOccBefore pats u 0 k hi then (stateOf lab u k hi).getD FAIL else DEAD
          bad := note bad (nfa.states[s]!.fail == wantFail)
            s!"{name}: fail (state {s}): {nfa.states[s]!.fail}, expected {wantFail}"
        -- `NextSpec`
        for b in bytes do
          n := n + 1
          let buf := u.push b
          let k := ((List.range (hi + 2)).find? fun k => inT pats buf k (hi + 1)).getD (hi + 1)
          let wantNext := if noOccBefore pats buf 0 k hi then (stateOf lab buf k (hi + 1)).getD FAIL else DEAD
          bad := note bad (nfa.nextState false s b == wantNext)
            s!"{name}: next (state {s}, byte {b}): {nfa.nextState false s b}, expected {wantNext}"
  -- `Sem` on `NFA.new` and on the DFA: a labelled state is alive, special exactly when a match
  -- state, a match state exactly when it has matches; the DFA is the NFA with every ID times the stride
  let nfa := NFA.new pats
  let dfa := DFA.fromNoncontiguous nfa
  let stride := 1 <<< dfa.stride2
  let (lab, _) := labels nfa
  n := n + 2
  bad := note bad (dfa.startState == nfa.special.startUnanchoredId * stride) "dfa: start"
  bad := note bad (stride == 1 <<< stride2 nfa.byteClasses) "dfa: stride"
  for s in [0:nfa.states.size] do
    let some _ := lab[s]! | continue
    let ms := nfa.states[s]!.«matches»
    n := n + 6
    bad := note bad (!nfa.isDead s && !dfa.isDead (s * stride)) s!"sem: alive (state {s})"
    bad := note bad (nfa.isSpecial s == nfa.isMatch s) s!"sem: special (state {s})"
    bad := note bad (dfa.isSpecial (s * stride) == dfa.isMatch (s * stride)) s!"sem: dfa special (state {s})"
    bad := note bad (nfa.isMatch s == !ms.isEmpty) s!"sem: isMatch (state {s})"
    bad := note bad (dfa.isMatch (s * stride) == !ms.isEmpty) s!"sem: dfa isMatch (state {s})"
    bad := note bad (ms.isEmpty || (dfa.matchPattern (s * stride) 0 == ms[0]! &&
      dfa.patternLen ms[0]! == pats[ms[0]!]!.size && nfa.patternLen ms[0]! == pats[ms[0]!]!.size))
      s!"sem: first pattern (state {s})"
    for b in bytes do
      n := n + 1
      bad := note bad (dfa.nextState (s * stride) b == nfa.nextState false s b * stride)
        s!"sem: dfa next (state {s}, byte {b})"
  return (n, bad)

/-- The specification on random needle sets (none empty), and on a few fixed ones. -/
def semantics : TestM Unit := do
  let bytes : Array UInt8 := #[97, 98, 99, 120, 0, 255]
  let mut g : Rng := {}
  let mut n := 0
  let mut sets := 0
  let mut bad : Option String := none
  let fixed : List (Array String) := [#["a"], #["ab", "abcd"], #["abcd", "ab"], #["abcd", "bc"],
    #["abcd", "bcx", "bc"], #["xabyz", "ab", "aby"], #["abcd", "b", "bce"], #["a", "a"],
    #["amwix", "samwise", "sam"], #["abcdefg", "bcde", "bcdef"]]
  for ps in fixed do
    let (c, b) := semanticsOf (ps.map (·.toUTF8)) bytes
    n := n + c
    sets := sets + 1
    if bad.isNone then bad := b.map fun m => s!"{ps}: {m}"
  for _ in [0:1500] do
    let (alpha, g1) := g.below 2
    let (k, g2) := g1.below 7
    let (pats, g3) := randomNeedles g2 (k + 1) 6 (alpha + 2)
    g := g3
    let (c, b) := semanticsOf pats bytes
    n := n + c
    sets := sets + 1
    if bad.isNone then bad := b.map fun m => s!"{pats}: {m}"
  IO.println s!"  aho-corasick/semantics: {sets} needle sets, {n} checks"
  match bad with
  | none => pass
  | some m => fail "aho-corasick/semantics" m

def run : TestM Unit := do
  tables
  againstFindAt
  semantics

end Tests.AhoCorasick
