import Leangrep.RegexAutomata
import Tests.Harness

/-!
Suite `automata-prefilter` (PLAN.md P12.5): the prefilters of `Util/Prefilter.lean`, the
strategy `meta::Regex` picks (`Pre`, `Core` with a prefilter, `Core` without), and fixed-seed
comparisons of every search against the same regex built with `autoPrefilter := false`, which
is always a plain `Core`.

Not from Rust (regex-automata has no tests of these private types); the expected strategies
follow `strategy.rs` and `util/prefilter/mod.rs`. The comparisons keep `Anchored.pattern` to
valid pattern IDs: Rust's `Pre` ignores which pattern is asked for.
-/
namespace Tests.AutomataPrefilter
open Tests
open Leangrep.RegexAutomata (Input Span Anchored PatternID Config)
open Leangrep.RegexAutomata.Meta (Regex Strategy)
open Leangrep.RegexAutomata.Util (Prefilter)
open Leangrep.RegexAutomata.Util.Prefilter (Choice)

def b (s : String) : ByteArray := s.toUTF8

/-- The strategy of a regex: `pre`, `core-pre` (a prefilter in the PikeVM) or `core`. -/
def kind (re : Regex) : String :=
  match re.strat with
  | .pre _ => "pre"
  | .core c => if c.pre.isSome then "core-pre" else "core"

def choiceName : Option Choice → String
  | some (.memchr _) => "memchr" | some (.memchr2 ..) => "memchr2"
  | some (.memchr3 ..) => "memchr3" | some (.memmem _) => "memmem"
  | some (.byteSet _) => "byteset" | some (.rabinKarp ..) => "rabinkarp" | none => "none"

def choices : TestM Unit := do
  let c (name : String) (needles : Array String) (exp : String) :=
    checkEq s!"automata-prefilter/choice/{name}" (choiceName (Choice.new .leftmostFirst (needles.map b))) exp
  c "empty-set" #[] "none"
  c "empty-needle" #["a", ""] "none"
  c "one-byte" #["a"] "memchr"
  c "two-bytes" #["a", "b"] "memchr2"
  c "three-bytes" #["a", "b", "c"] "memchr3"
  c "four-bytes" #["a", "b", "c", "d"] "byteset"
  c "one-needle" #["foo"] "memmem"
  c "two-needles" #["foo", "bar"] "rabinkarp"
  c "mixed-lengths" #["a", "bc"] "rabinkarp"
  c "four-longer-needles" #["a", "b", "c", "de"] "rabinkarp"
  c "one-multibyte-char" #["é"] "memmem"
  checkEq "automata-prefilter/is_fast"
    (#[#["a"], #["a", "b"], #["a", "b", "c"], #["ab"], #["a", "b", "c", "d"], #["foo", "bar"]].map fun n =>
      (Prefilter.new .leftmostFirst (n.map b)).map (·.isFast))
    #[some true, some true, some true, some true, some false, some false]
  checkEq "automata-prefilter/max_needle_len"
    ((Prefilter.new .leftmostFirst #[b "abc"]).map (·.maxNeedleLen)) (some 3)
  -- find: absolute offsets, bounded by the span.
  let hay := b "xxabcab"
  let f (needles : Array String) (sp : Span) :=
    (Prefilter.new .leftmostFirst (needles.map b)).bind (·.find hay sp)
  checkEq "automata-prefilter/find"
    #[f #["a"] ⟨0, 7⟩, f #["a"] ⟨3, 7⟩, f #["a"] ⟨3, 5⟩, f #["c", "b"] ⟨0, 7⟩,
      f #["x", "y", "c"] ⟨2, 7⟩, f #["ab"] ⟨3, 7⟩, f #["ab"] ⟨3, 6⟩, f #["d", "c", "b", "q"] ⟨4, 7⟩,
      f #["d", "e", "f", "g"] ⟨0, 7⟩]
    #[some ⟨2, 3⟩, some ⟨5, 6⟩, none, some ⟨3, 4⟩, some ⟨4, 5⟩, some ⟨5, 7⟩, none,
      some ⟨4, 5⟩, none]
  let p (needles : Array String) (sp : Span) :=
    (Prefilter.new .leftmostFirst (needles.map b)).bind (·.«prefix» hay sp)
  checkEq "automata-prefilter/prefix"
    #[p #["a"] ⟨2, 7⟩, p #["a"] ⟨1, 7⟩, p #["a"] ⟨2, 2⟩, p #["ab"] ⟨2, 4⟩, p #["ab"] ⟨2, 3⟩,
      p #["d", "c", "b", "a"] ⟨2, 3⟩, p #["d", "c", "b", "e"] ⟨2, 3⟩, p #["a"] ⟨7, 7⟩]
    #[some ⟨2, 3⟩, none, none, some ⟨2, 4⟩, none, some ⟨2, 3⟩, none, none]

def build (pats : Array String) (config : Config := {}) : Except String Regex :=
  (Regex.builder.configure config |>.buildMany pats).mapError toString

def strategies : TestM Unit := do
  let k (pats : Array String) (exp : String) (config : Config := {}) :=
    checkEq s!"automata-prefilter/strategy/{pats}" ((build pats config).map kind |>.toOption) (some exp)
  k #["foo"] "pre"
  k #["a|b|c"] "pre"
  k #["[abcd]"] "pre"
  k #["foo(?:bar)"] "pre"
  k #["[abc][123]"] "pre" -- nine needles of two bytes: Teddy in Rust, Rabin-Karp here
  k #["foo|bar"] "pre"
  k #["(?i)foo"] "pre"
  k #["(?i)foo\\w"] "core-pre"
  k #["ab|cd"] "pre"
  k #["foo(bar)"] "core-pre"
  k #[r"foo\b"] "core-pre"
  k #[r"\bfoo"] "core-pre"
  k #[r"foo\w+"] "core-pre"
  k #["^foo"] "core"
  k #["a*"] "core"
  k #["a", "b"] "core-pre"
  k #["foo", "foo"] "core-pre"
  k #["foo"] "core-pre" { matchKind := .all }
  k #["foo"] "core" { autoPrefilter := false }
  k #["foo(bar)"] "core" { autoPrefilter := false }
  checkEq "automata-prefilter/is_accelerated"
    (#["foo", "a|b", "[abcd]", "[abcd]\\w+", "foo(bar)", "foo|bar", "^foo"].map fun p =>
      (build #[p]).map Regex.isAccelerated |>.toOption)
    #[some true, some true, some false, some false, some true, some false, some false]

/-- D-026: `Pre` builds no NFA, so the size limit does not apply to it (nor, as the several-needle
shapes are `Pre` too, to `foo|bar`, `(?i)foo` and `[abc][123]`, which rg builds through Teddy). -/
def sizeLimits : TestM Unit := do
  let ok (p : String) (config : Config) := (build #[p] config).toOption.isSome
  let zero : Config := { nfaSizeLimit := some 0 }
  checkEq "automata-prefilter/size_limit/pre"
    (#["foo", "a|b|c", "[abcd]", "foo(?:bar)", "é", "foo|bar", "(?i)foo", "[abc][123]"].map (ok · zero))
    #[true, true, true, true, true, true, true, true]
  checkEq "automata-prefilter/size_limit/core"
    (#["^foo", "foo(bar)", r"foo\b", "fo+", r"\d"].map
      (ok · zero)) #[false, false, false, false, false]
  checkEq "automata-prefilter/size_limit/no-auto-prefilter"
    (ok "foo" { zero with autoPrefilter := false }) false
  checkEq "automata-prefilter/size_limit/all" (ok "foo" { zero with matchKind := .all }) false

/-! ### Fixed-seed comparisons -/

def pick (g : Rng) (xs : Array α) [Inhabited α] : α × Rng :=
  let (i, g) := g.below xs.size
  (xs[i]!, g)

def litAtoms : Array String := #["a", "b", "c", "ab", "abc", "aab", "é", "bé", "x"]
def byteAlts : Array String := #["a|b|c", "a|b", "[abcd]", "[ab]", "[a-c]", "a|b|c|x", "[aé]"]
def tails : Array String :=
  #[r"\w+", "(b)", r"\b", "b*c", "[a-c]+", "$", "(?:x|c)*", "(a|b)c", r"\B", "é?", "."]
def coreOnly : Array String :=
  #["a*", "(?:ab)?", "^ab", "ab|cd", "(?i)ab", "a+", "(?m)^b", r"\bé", "", "[ab]*c?", "b*", "(?:a|b)*", "a*?b*", "x*", "(?:ab)*", "[a-c]*", "a?b?"]

/-- A pattern biased toward each strategy: a plain literal or byte alternation (`Pre`), a
literal followed by something the literals cannot express (prefiltered `Core`), or a shape
with no usable prefixes (plain `Core`). -/
def genPattern (g : Rng) : String × Rng := Id.run do
  let (shape, g) := g.below 6
  match shape with
  | 0 | 1 =>
    let (n, g) := g.below 3
    let mut g := g
    let mut s := ""
    for _ in [0:n + 1] do
      let (a, g') := pick g litAtoms
      s := s ++ a
      g := g'
    return (s, g)
  | 2 => pick g byteAlts
  | 3 | 4 =>
    let (a, g) := pick g (litAtoms ++ byteAlts.map (s!"(?:{·})"))
    let (t, g) := pick g tails
    return (a ++ t, g)
  | _ => pick g coreOnly

/-- Bytes with multi-byte UTF-8 (`é`), an invalid byte, a line terminator and repeats. -/
def genHaystack (g : Rng) : ByteArray × Rng := Id.run do
  let parts : Array ByteArray := #[b "a", b "b", b "c", b "x", b " ", b "é", ⟨#[0xFF]⟩, b "\n", b "ab", b "aab"]
  let (n, g) := g.below 14
  let mut g := g
  let mut hay := ByteArray.empty
  for _ in [0:n] do
    let (p, g') := pick g parts
    hay := hay ++ p
    g := g'
  return (hay, g)

def genInput (g : Rng) (hay : ByteArray) (patterns : Nat) : Input × Rng :=
  let (s, g) := g.below (hay.size + 1)
  let (e, g) := g.below (hay.size + 1)
  let (whole, g) := g.below 3
  let span : Span := if whole == 0 then ⟨0, hay.size⟩ else ⟨min s e, max s e⟩
  let (a, g) := g.below 4
  let (pid, g) := g.below patterns
  let anchored : Anchored := match a with
    | 0 => .yes | 1 => .pattern (PatternID.must pid) | _ => .no
  let (earliest, g) := g.below 4
  ({ haystack := hay, span, anchored, earliest := earliest == 0 }, g)

/-- Everything a search reports, from both builds, in one comparable value. -/
def results (re : Regex) (input : Input) : String :=
  let pid (p : Option PatternID) := p.map (·.asUsize)
  let caps := re.searchCaptures input re.createCaptures
  let slots (n : Nat) := re.searchSlots input (Array.replicate n none)
  let iter := (re.findIter input).toArray.map fun m => (m.pattern.asUsize, m.start, m.end)
  let citer := (re.capturesIter input).toArray.map fun c => (pid c.pid, c.slots)
  toString (repr (re.find input |>.map fun m => (m.pattern.asUsize, m.start, m.end))) ++ " | " ++
  toString (repr (re.searchHalf input |>.map fun h => (h.pattern.asUsize, h.offset))) ++ " | " ++
  toString (re.isMatch input) ++ " | " ++
  toString (repr (pid caps.pid, caps.slots)) ++ " | " ++
  toString (repr ((#[0, 1, 2, caps.slots.size].map slots).map fun (p, s) => (pid p, s))) ++ " | " ++
  toString (repr iter) ++ " | " ++ toString (repr citer)

def compare : TestM Unit := do
  let mut g : Rng := { state := 0x5EED12 }
  let mut counts : Std.HashMap String Nat := {}
  let mut compared := 0
  let mut failures := 0
  let mut tries := 0
  while compared < 2400 && tries < 20000 do
    tries := tries + 1
    let (npats, g1) := g.below 4
    g := g1
    let npats := if npats == 0 then 2 else 1 -- a quarter of the regexes have two patterns
    let mut pats := #[]
    for _ in [0:npats] do
      let (p, g') := genPattern g
      pats := pats.push p
      g := g'
    -- A fifth of the regexes use `MatchKind.all`: `Core` with a prefilter, never `Pre`.
    let (mk, g1) := g.below 5
    g := g1
    let cfg : Config := { matchKind := if mk == 0 then .all else .leftmostFirst }
    let (.ok re, .ok plain) := (build pats cfg, build pats { cfg with autoPrefilter := false })
      | continue
    let k := kind re
    if kind plain != "core" then
      fail "automata-prefilter/compare/plain" s!"{pats}: autoPrefilter false gave {kind plain}"
    for _ in [0:4] do
      let (hay, g') := genHaystack g
      let (input, g') := genInput g' hay npats
      g := g'
      compared := compared + 1
      counts := counts.insert k (counts.getD k 0 + 1)
      -- Where pattern IDs meet the prefilter's skip, and where `allmatches` does.
      if k == "core-pre" && npats == 2 && !input.anchored.isAnchored then
        counts := counts.insert "multi" (counts.getD "multi" 0 + 1)
      if k == "core-pre" && mk == 0 then
        counts := counts.insert "all" (counts.getD "all" 0 + 1)
      let (r1, r2) := (results re input, results plain input)
      if r1 == r2 then pass else
        failures := failures + 1
        if failures ≤ 10 then
          fail "automata-prefilter/compare"
            s!"{pats} ({k}) on {repr hay.data} span {repr input.span} anchored {repr input.anchored} earliest {input.earliest}:\n  {r1}\n  {r2}"
        else modify fun c => { c with failed := c.failed + 1 }
  check "automata-prefilter/compare/count" (compared ≥ 2000) s!"only {compared} comparisons"
  for (k, floor) in [("pre", 300), ("core-pre", 300), ("core", 300), ("multi", 50), ("all", 100)] do
    check s!"automata-prefilter/compare/strategy/{k}" (counts.getD k 0 ≥ floor)
      s!"{counts.getD k 0} comparisons used {k}"

/-! ### Rabin-Karp against a naive search -/

open Leangrep.AhoCorasick.Packed (RabinKarp)

/-- The leftmost-first needle in `hay[pos : stop]`: the first start, then the first ID. -/
def naiveFind (needles : Array ByteArray) (hay : ByteArray) (pos stop : Nat) : Option (Nat × Nat × Nat) := Id.run do
  let stop := min stop hay.size
  for s in [pos:stop] do
    for h : id in [0:needles.size] do
      let n := needles[id]
      if s + n.size ≤ stop && (n.size.all fun j _ => hay[s + j]! == n[j]!) then
        return some (id, s, s + n.size)
  return none

/-- P13.6: the fields of `SkipWF` (P13.7 prints it) as a `Bool`, on a skip table built from the
needles `pats`. Names the first field that fails. -/
def skipWFFields (rk : RabinKarp) (pats : Array ByteArray) (s : RabinKarp.Skip) : Option String := Id.run do
  if !decide (s.k < rk.hashLen) then return some "k_lt"
  for b in [0:256] do
    let has := pats.any fun p => p[s.k]!.toNat == b
    if (s.set[b]! != 0) != has then return some "set_iff"
  if s.groups.size != 256 then return some "groups_size"
  for id in [0:pats.size] do
    if !(s.groups[(pats[id]![s.k]!).toNat]!.toList.contains id) then return some "mem_group"
  for b in [0:256] do
    let g := s.groups[b]!
    for id in g do
      if !(decide (id < pats.size) && (pats[id]![s.k]!).toNat == b) then return some "group_sound"
    if !decide (g.toList.Pairwise (· < ·)) then return some "group_sorted"
  return none

/-- P13.6: `findAtSkip` against `findAt`, with the table as `Skip.new` built it and with `byHash`
forced each way. -/
def skipAgrees (rk : RabinKarp) (sk : RabinKarp.Skip) (hay : ByteArray) (pos stop : Nat) : Bool :=
  let want := rk.findAt hay pos stop
  [sk, { sk with byHash := true }, { sk with byHash := false }].all fun s =>
    rk.findAtSkip s hay pos stop == want

def rabinKarp : TestM Unit := do
  let mut g : Rng := { state := 0xAB1E }
  let mut cases := 0
  let mut failures := 0
  let mut hits := 0
  let mut sharing := 0
  for _ in [0:12000] do
    -- Needles over a small alphabet (so they overlap, share prefixes and repeat), 1 to 8 of
    -- 1 to 5 bytes, or one of the long ones that differ from another past the window.
    let (alpha, g1) := g.below 3
    let letters : Nat := #[2, 3, 4][alpha]!
    let (nn, g1) := g1.below 8
    g := g1
    let mut needles : Array ByteArray := #[]
    for _ in [0:nn + 1] do
      let (len, g1) := g.below 5
      g := g1
      let mut n := ByteArray.empty
      for _ in [0:len + 1] do
        let (c, g1) := g.below letters
        g := g1
        n := n.push (0x61 + c.toUInt8)
      needles := needles.push n
    let (hl, g1) := g.below 40
    g := g1
    let mut hay := ByteArray.empty
    for _ in [0:hl] do
      let (c, g1) := g.below letters
      g := g1
      hay := hay.push (0x61 + c.toUInt8)
    let (s, g1) := g.below (hay.size + 3)
    let (e, g1) := g1.below (hay.size + 3)
    g := g1
    let some rk := RabinKarp.new needles | fail "automata-prefilter/rabin-karp/new" s!"{needles}"; continue
    let want := naiveFind needles hay s e
    let got := (rk.findAt hay s e).map fun m => (m.id, m.start, m.stop)
    let wantAt := naiveFind needles hay s (min e hay.size) |>.filter (·.2.1 == s)
    let gotAt := (rk.matchAt hay s e).map fun m => (m.id, m.start, m.stop)
    -- Through the prefilter: spans, with `end` past the haystack.
    let pre := Choice.rabinKarpNew needles
    let preGot := pre.bind (·.find hay ⟨s, e⟩)
    let prePrefix := pre.bind (·.«prefix» hay ⟨s, e⟩)
    cases := cases + 1
    if want.isSome then hits := hits + 1
    if needles.any (fun n => needles.any fun m => n.size < m.size && m.extract 0 n.size == n) then
      sharing := sharing + 1
    if got != want || gotAt != wantAt || preGot != want.map (fun (_, a, c) => ⟨a, c⟩) ||
        prePrefix != wantAt.map (fun (_, a, c) => ⟨a, c⟩) then
      failures := failures + 1
      if failures ≤ 10 then
        fail "automata-prefilter/rabin-karp"
          s!"{needles.map (·.data)} on {hay.data} [{s}, {e}): got {got} / {gotAt}, want {want} / {wantAt}"
      else modify fun c => { c with failed := c.failed + 1 }
    else pass
    -- P13.6: the skip scan, and its table's fields.
    match RabinKarp.Skip.new rk with
    | none => fail "automata-prefilter/skip/new" s!"none on {needles.map (·.data)}"
    | some sk =>
      if skipAgrees rk sk hay s e && (skipWFFields rk needles sk).isNone then pass
      else
        fail "automata-prefilter/skip"
          s!"{needles.map (·.data)} on {hay.data} [{s}, {e}): {skipWFFields rk needles sk}, want {want}"
  check "automata-prefilter/rabin-karp/count" (cases ≥ 10000) s!"{cases} cases"
  check "automata-prefilter/rabin-karp/hits" (hits ≥ 3000) s!"{hits} cases with a match"
  check "automata-prefilter/rabin-karp/sharing" (sharing ≥ 2000) s!"{sharing} cases with a needle inside another"
  checkEq "automata-prefilter/rabin-karp/new/none"
    ((RabinKarp.new #[]).isNone, (RabinKarp.new #["a".toUTF8, ByteArray.empty]).isNone) (true, true)
  -- P13.6: the skip table exists for 64 needles and not for 65.
  let many (n : Nat) : Array ByteArray := (Array.range n).map fun i =>
    ByteArray.mk #[0x61 + (i / 8).toUInt8, 0x61 + (i % 8).toUInt8]
  checkEq "automata-prefilter/skip/new/64"
    ((RabinKarp.new (many 64)).bind RabinKarp.Skip.new |>.isSome) true
  checkEq "automata-prefilter/skip/new/65"
    ((RabinKarp.new (many 65)).bind RabinKarp.Skip.new |>.isNone) true
  match (RabinKarp.new (many 64)).bind fun rk => (RabinKarp.Skip.new rk).map (rk, ·) with
  | some (rk, sk) => checkEq "automata-prefilter/skip/new/64/wf" (skipWFFields rk (many 64) sk) none
  | none => fail "automata-prefilter/skip/new/64/wf" "no table"

/-- Long windows (P13.1): the hash window is the shortest needle's length, and from 65 bytes it is
longer than a `UInt64` has bits, where `hash2pow` was wrong until P13.1. One check per comparison. -/
def rabinKarpLong : TestM Unit := do
  let mut g : Rng := { state := 0x10C6 }
  let mut shown := 0
  for L in [1, 2, 3, 8, 31, 32, 33, 63, 64, 65, 66, 71, 100] do
    for _ in [0:300] do
      let mut hay := ByteArray.empty
      for _ in [0:400] do
        let (c, g1) := g.below 2
        g := g1
        hay := hay.push (0x61 + c.toUInt8)
      let (p1, g1) := g.below 300
      let (x, g1) := g1.below 5
      let (p2, g1) := g1.below 300
      g := g1
      let mut decoy := ByteArray.empty
      for _ in [0:L + 2] do
        let (c, g1) := g.below 2
        g := g1
        decoy := decoy.push (0x61 + c.toUInt8)
      let needles := #[hay.extract p1 (p1 + L + x), decoy, hay.extract p2 (p2 + L)]
      let some rk := RabinKarp.new needles | fail "automata-prefilter/rabin-karp/long/new" s!"L={L}"; continue
      let some sk := RabinKarp.Skip.new rk | fail "automata-prefilter/skip/long/new" s!"L={L}"; continue
      match skipWFFields rk needles sk with
      | none => pass
      | some f => fail "automata-prefilter/skip/long/wf" s!"L={L}: {f}"
      for (s, e) in [(0, 400), (1, 400), (p2, 400), (0, p1 + L), (7, 390), (p1 + 1, 1000)] do
        let want := naiveFind needles hay s e
        let got := (rk.findAt hay s e).map fun m => (m.id, m.start, m.stop)
        if got == want then pass
        else if shown < 10 then
          shown := shown + 1
          fail "automata-prefilter/rabin-karp/long" s!"L={L} [{s}, {e}): got {got}, want {want}"
        else modify fun c => { c with failed := c.failed + 1 }
        -- P13.6: the skip scan (`byHash` false from a window of 9; both ways here).
        if skipAgrees rk sk hay s e then pass
        else if shown < 10 then
          shown := shown + 1
          fail "automata-prefilter/skip/long" s!"L={L} [{s}, {e}): {(rk.findAtSkip sk hay s e).map (·.id)}, want {want}"
        else modify fun c => { c with failed := c.failed + 1 }

/-- The decidable fields of `WF` (`LeangrepProofs/AhoCorasick/Packed/RabinKarp.lean`, P13.3) on a
built searcher, with the key the buckets are filed by. Names the first field that fails. -/
def wfFields (rk : RabinKarp) (pats : Array ByteArray) (key : ByteArray → UInt64) : Option String := Id.run do
  if rk.patterns.map (·.data) != pats.map (·.data) then return some "patterns"
  if !(0 < pats.size) then return some "size_pos"
  if !(0 < rk.hashLen) then return some "hashLen_pos"
  for id in [0:pats.size] do
    if !(rk.hashLen ≤ pats[id]!.size) then return some "hashLen_le"
  if rk.buckets.size != RabinKarp.numBuckets then return some "buckets_size"
  for id in [0:pats.size] do
    let k := key pats[id]!
    if !((rk.buckets[RabinKarp.bucketIndex k]!).toList.contains (k, id)) then return some "mem_bucket"
  for b in [0:RabinKarp.numBuckets] do
    for (h, id) in rk.buckets[b]!.toList do
      if !(id < pats.size && h == key pats[id]! && RabinKarp.bucketIndex h == b) then
        return some "bucket_sound"
    let ids := rk.buckets[b]!.toList.map (·.2)
    if !((List.range ids.length).all fun i => (List.range ids.length).all fun j =>
        i < j → ids[i]! < ids[j]!) then return some "bucket_sorted"
  return none

/-- P13.5: `prefixIds` (from `new`) and `suffixIds` (from `newSuffix`) against the right-hand sides of
`prefixIds_spec` and `suffixIds_spec`, written out literally (`Occurs` unfolded), on every haystack over
`a` and `b` of 0 to 7 bytes. One check per needle set. -/
def idsCheck (pats : Array ByteArray) : TestM Unit := do
  let some rkP := RabinKarp.new pats
    | fail "automata-prefilter/rabin-karp/ids/new" s!"none on {pats.map (·.data)}"; return
  let some rkS := RabinKarp.newSuffix pats
    | fail "automata-prefilter/rabin-karp/ids/newSuffix" s!"none on {pats.map (·.data)}"; return
  let occurs (pat hay : ByteArray) (pos stop : Nat) : Bool :=
    decide (pos + pat.size ≤ stop ∧ ∀ j, j < pat.size → hay[pos + j]! = pat[j]!)
  for len in [0:8] do
    for bits in [0:2 ^ len] do
      let hay := ByteArray.mk ((Array.range len).map fun i => (0x61 + (bits >>> i) % 2).toUInt8)
      let wantP := ((List.range pats.size).filter fun id => occurs pats[id]! hay 0 hay.size).toArray
      let wantS := ((List.range pats.size).filter fun id =>
        decide (pats[id]!.size ≤ hay.size) && occurs pats[id]! hay (hay.size - pats[id]!.size) hay.size).toArray
      if rkP.prefixIds hay != wantP || rkS.suffixIds hay != wantS then
        fail "automata-prefilter/rabin-karp/ids"
          s!"{pats.map (·.data)} on {hay.data}: got {rkP.prefixIds hay} / {rkS.suffixIds hay}, want {wantP} / {wantS}"
        return
  pass

/-- One check for `new` and one for `newSuffix` on `pats` (`WF`), then `idsCheck` (P13.5). -/
def wfCheck (pats : Array ByteArray) : TestM Unit := do
  match RabinKarp.new pats with
  | none => fail "automata-prefilter/rabin-karp/wf/new" s!"none on {pats.map (·.data)}"
  | some rk =>
    match wfFields rk pats (fun p => RabinKarp.hashRange p 0 rk.hashLen) with
    | none => pass
    | some f => fail "automata-prefilter/rabin-karp/wf/new" s!"{f} on {pats.map (·.data)}"
  match RabinKarp.newSuffix pats with
  | none => fail "automata-prefilter/rabin-karp/wf/newSuffix" s!"none on {pats.map (·.data)}"
  | some rk =>
    match wfFields rk pats (fun p => RabinKarp.hashRange p (p.size - rk.hashLen) rk.hashLen) with
    | none => pass
    | some f => fail "automata-prefilter/rabin-karp/wf/newSuffix" s!"{f} on {pats.map (·.data)}"
  idsCheck pats

/-- P13.3: the invariant `WF` holds of `new` and `newSuffix` on small sets: every set of one or two
needles of 1 to 3 bytes over `a` and `b`, every fifth set of three, and 200 needles over three
letters (it fills buckets). -/
def rabinKarpWF : TestM Unit := do
  let mut all : Array ByteArray := #[]
  for len in [1, 2, 3] do
    for bits in [0:2 ^ len] do
      all := all.push (ByteArray.mk ((Array.range len).map fun i => (0x61 + (bits >>> i) % 2).toUInt8))
  for x in all do wfCheck #[x]
  for x in all do
    for y in all do wfCheck #[x, y]
  let mut k := 0
  for x in all do
    for y in all do
      for z in all do
        if k % 5 == 0 then wfCheck #[x, y, z]
        k := k + 1
  let mut g : Rng := { state := 0x3F }
  let mut big : Array ByteArray := #[]
  for _ in [0:200] do
    let (len, g1) := g.below 3
    g := g1
    let mut n := ByteArray.empty
    for _ in [0:len + 2] do
      let (c, g1) := g.below 3
      g := g1
      n := n.push (0x61 + c.toUInt8)
    big := big.push n
  wfCheck big

/-- One check for `needles`: `findAt` against `naiveFind`, and `matchAt` against the same search
anchored at `pos`, on every haystack over `a` and `b` of 0 to 6 bytes and every `pos` and `stop`
in 0..8. -/
def exhaustiveCheck (needles : Array ByteArray) (hays : Array ByteArray) : TestM Unit := do
  let some rk := RabinKarp.new needles
    | fail "automata-prefilter/rabin-karp/exhaustive/new" s!"none on {needles.map (·.data)}"; return
  for hay in hays do
    for pos in [0:9] do
      for stop in [0:9] do
        let want := naiveFind needles hay pos stop
        let got := (rk.findAt hay pos stop).map fun m => (m.id, m.start, m.stop)
        let wantAt := naiveFind needles hay pos (min stop hay.size) |>.filter (·.2.1 == pos)
        let gotAt := (rk.matchAt hay pos stop).map fun m => (m.id, m.start, m.stop)
        if got != want || gotAt != wantAt then
          fail "automata-prefilter/rabin-karp/exhaustive"
            s!"{needles.map (·.data)} on {hay.data} [{pos}, {stop}): got {got} / {gotAt}, want {want} / {wantAt}"
          return
  pass

/-- P13.4: every set of one or two needles of 1 to 3 bytes over `a` and `b` and every seventh set
of three (602 sets), every haystack over `a` and `b` of 0 to 6 bytes (127), every `pos` and `stop`
in 0..8. One check per needle set. -/
def rabinKarpExhaustive : TestM Unit := do
  let words (maxLen : Nat) : Array ByteArray := Id.run do
    let mut all : Array ByteArray := #[]
    for len in [0:maxLen + 1] do
      for bits in [0:2 ^ len] do
        all := all.push (ByteArray.mk ((Array.range len).map fun i => (0x61 + (bits >>> i) % 2).toUInt8))
    return all
  let hays := words 6
  let all := (words 3).filter (·.size > 0)
  for x in all do exhaustiveCheck #[x] hays
  for x in all do
    for y in all do exhaustiveCheck #[x, y] hays
  let mut k := 0
  for x in all do
    for y in all do
      for z in all do
        if k % 7 == 0 then exhaustiveCheck #[x, y, z] hays
        k := k + 1

/-- One needle set of `skipExhaustive`: the table's fields, then `findAtSkip` with `byHash` true and
with `byHash` false against `findAt` on every haystack, `pos` and `stop` in 0..9. One check for the
fields and one per way. -/
def skipExhaustiveCheck (needles : Array ByteArray) (hays : Array ByteArray) : TestM Unit := do
  let some rk := RabinKarp.new needles
    | fail "automata-prefilter/skip/exhaustive/new" s!"none on {needles.map (·.data)}"; return
  let some sk := RabinKarp.Skip.new rk
    | fail "automata-prefilter/skip/exhaustive/skip" s!"none on {needles.map (·.data)}"; return
  match skipWFFields rk needles sk with
  | none => pass
  | some f => fail "automata-prefilter/skip/exhaustive/wf" s!"{f} on {needles.map (·.data)}"
  for byHash in [true, false] do
    let s := { sk with byHash }
    let mut bad : Option String := none
    for hay in hays do
      for pos in [0:10] do
        for stop in [0:10] do
          if bad.isNone && rk.findAtSkip s hay pos stop != rk.findAt hay pos stop then
            bad := some s!"on {hay.data} [{pos}, {stop}): got {(rk.findAtSkip s hay pos stop).map (·.id)}, want {(rk.findAt hay pos stop).map (·.id)}"
    match bad with
    | none => pass
    | some m => fail "automata-prefilter/skip/exhaustive" s!"byHash={byHash}, {needles.map (·.data)} {m}"

/-- P13.6: every set of one or two needles of 1 to 3 bytes over `a` and `b` and every fifth set of
three (759 sets), every haystack of 0 to 7 bytes (255), every `pos` and `stop` in 0..9. -/
def skipExhaustive : TestM Unit := do
  let words (maxLen : Nat) : Array ByteArray := Id.run do
    let mut all : Array ByteArray := #[]
    for len in [0:maxLen + 1] do
      for bits in [0:2 ^ len] do
        all := all.push (ByteArray.mk ((Array.range len).map fun i => (0x61 + (bits >>> i) % 2).toUInt8))
    return all
  let hays := words 7
  let all := (words 3).filter (·.size > 0)
  for x in all do skipExhaustiveCheck #[x] hays
  for x in all do
    for y in all do skipExhaustiveCheck #[x, y] hays
  let mut k := 0
  for x in all do
    for y in all do
      for z in all do
        if k % 5 == 0 then skipExhaustiveCheck #[x, y, z] hays
        k := k + 1

/-- P13.6: the fields of `SkipWF` on the skip tables of the benchmark's patterns (`scripts/bench.sh`:
`lit`, `alt` and their `-i` forms, the `-i` dense controls of P13.8, `-i` of `the|and`), built through
the regex builder, so that the needles are the ones the prefilter gets; and on the two 60-byte
needles of `one_needles_long` (P13.8), which are built directly. Where the builder gives no
Rabin-Karp prefilter the check says so and does not count it. -/
def skipBenchSets : TestM Unit := do
  let lit := "Utf8Sequences"
  let alt := "Utf8Sequences|LookMatcher|ByteClasses|SparseSet"
  let mut tables := 0
  for pat in [lit, s!"(?i){lit}", alt, s!"(?i){alt}", "fn|fo|fi", "(?i)fn|fo|fi", "the|and", "(?i)the|and"] do
    match build #[pat] with
    | .error e => fail "automata-prefilter/skip/bench" s!"{pat}: {e}"
    | .ok re =>
      let ch : Option Choice := match re.strat with
        | .pre p => some p.pre
        | .core c => c.pre.map (·.pre)
      match ch with
      | some (.rabinKarp rk _) =>
        tables := tables + 1
        match RabinKarp.Skip.new rk with
        | none => fail "automata-prefilter/skip/bench" s!"{pat}: no table"
        | some sk =>
          match skipWFFields rk rk.patterns sk with
          | none => pass
          | some f => fail "automata-prefilter/skip/bench" s!"{pat}: {f}"
      | other => IO.println s!"  skip/bench: {pat} gives {choiceName other}, not counted"
  let e60 := ByteArray.mk (Array.replicate 60 0x65)
  let sp60 := ByteArray.mk (Array.replicate 60 0x20)
  match RabinKarp.new #[e60, sp60] with
  | none => fail "automata-prefilter/skip/bench/long" "no searcher"
  | some rk =>
    match RabinKarp.Skip.new rk with
    | none => fail "automata-prefilter/skip/bench/long" "no table"
    | some sk =>
      tables := tables + 1
      match skipWFFields rk rk.patterns sk with
      | none => pass
      | some f => fail "automata-prefilter/skip/bench/long" f
  IO.println s!"  skip/bench: {tables} tables checked"

/-! ### P13.13: the prefilter contracts, run -/

open Leangrep.RegexAutomata.Util

/-- A needle occurs in `hay` at `p`, inside `span`. -/
def OccursIn (needle hay : ByteArray) (span : Span) (p : Nat) : Prop :=
  span.start ≤ p ∧ p + needle.size ≤ min span.end hay.size ∧ ∀ j, j < needle.size → hay[p + j]! = needle[j]!

instance (needle hay : ByteArray) (span : Span) (p : Nat) : Decidable (OccursIn needle hay span p) := by
  unfold OccursIn; infer_instance

/-- Core finds `Decidable` for `∀ x, x < a → P x` but not for the two nested quantifiers of the
printed statement; this instance is the same proposition through the nested form. -/
instance decidableForall2 (a b : Nat) (Q : Nat → Nat → Prop) [∀ p id, Decidable (Q p id)] :
    Decidable (∀ p id', p < a → id' < b → Q p id') :=
  decidable_of_iff (∀ p, p < a → ∀ id', id' < b → Q p id')
    ⟨fun h p id' hp hid => h p hp id' hid, fun h p hp id' hid => h p id' hp hid⟩

/-- The right side of `Choice.find_exact` (a): the printed text, after the `↔`. -/
def FindExactRhs (needles : Array ByteArray) (hay : ByteArray) (span sp : Span) : Prop :=
  ∃ id, id < needles.size ∧ OccursIn needles[id]! hay span sp.start ∧
    sp.end = sp.start + needles[id]!.size ∧
    (∀ p id', p < sp.start → id' < needles.size → ¬ OccursIn needles[id']! hay span p) ∧
    (∀ id', id' < id → ¬ OccursIn needles[id']! hay span sp.start)

instance (needles : Array ByteArray) (hay : ByteArray) (span sp : Span) :
    Decidable (FindExactRhs needles hay span sp) := by
  unfold FindExactRhs; infer_instance

/-- What `Choice.find_exact` (a) says of one `sp`: `c.find hay span = some sp ↔ FindExactRhs ..`.
`some sp` is compared with `==` on the two fields (`Span` has no `BEq` the statement needs). -/
def findExactHolds (needles : Array ByteArray) (c : Choice) (hay : ByteArray) (span sp : Span) : Bool :=
  let lhs := match c.find hay span with | some r => r.start == sp.start && r.end == sp.end | none => false
  lhs == decide (FindExactRhs needles hay span sp)

/-- `Choice.find_sound_skip` (b), for one `p` and `id` with `id < needles.size`: `none` when its
hypothesis `OccursIn` is false (vacuous), else `some` of whether its conclusion
`∃ sp, c.find hay span = some sp ∧ sp.start ≤ p` holds (the `∃` over the one value `find` returns). -/
def soundSkipHolds (needles : Array ByteArray) (c : Choice) (hay : ByteArray) (span : Span) (p id : Nat) :
    Option Bool :=
  if decide (OccursIn needles[id]! hay span p) then
    some ((c.find hay span).any fun sp => decide (sp.start ≤ p))
  else none

/-- The constructor of a `Choice`, with `rabinKarp` split by whether it holds a skip table. -/
def choiceKind : Choice → String
  | .memchr _ => "memchr" | .memchr2 .. => "memchr2" | .memchr3 .. => "memchr3"
  | .memmem _ => "memmem" | .byteSet _ => "byteSet"
  | .rabinKarp _ (some _) => "rabinKarp" | .rabinKarp _ none => "rabinKarp-noskip"

/-- Needles for the constructor `ctor`: one-byte needles over `a` to `f`, or longer ones over `a` to `c` (`memmem`: two to four bytes over `a` and `b`)
(`rabinKarp-noskip`: 65 to 70 needles of two to three bytes over `a` to `d`, which the skip table refuses). -/
def genNeedles (g : Rng) (ctor : String) : Array ByteArray × Rng := Id.run do
  let mut g := g
  let one (g : Rng) : ByteArray × Rng :=
    let (c, g) := g.below 6; (ByteArray.mk #[0x61 + c.toUInt8], g)
  let long (g : Rng) (maxLen letters : Nat) : ByteArray × Rng := Id.run do
    let (len, g) := g.below maxLen
    let mut g := g
    let mut n := ByteArray.empty
    for _ in [0:len + 1] do
      let (c, g') := g.below letters
      g := g'
      n := n.push (0x61 + c.toUInt8)
    return (n, g)
  let mut out : Array ByteArray := #[]
  match ctor with
  | "memchr" | "memchr2" | "memchr3" | "byteSet" =>
    let (extra, g1) := g.below 4
    g := g1
    let n := match ctor with | "memchr" => 1 | "memchr2" => 2 | "memchr3" => 3 | _ => 4 + extra
    for _ in [0:n] do
      let (x, g1) := one g
      g := g1
      out := out.push x
  | "memmem" =>
    let (x, g1) := long g 3 2
    g := g1
    out := #[x ++ ⟨#[0x61]⟩]
  | "rabinKarp" =>
    let (n, g1) := g.below 4
    g := g1
    for _ in [0:n + 2] do
      let (x, g1) := long g 4 3
      g := g1
      out := out.push x
  | _ =>
    let (extra, g1) := g.below 6
    g := g1
    for _ in [0:65 + extra] do
      let (x, g1) := long g 2 4
      g := g1
      out := out.push (x ++ ⟨#[0x61]⟩)
  return (out, g)

/-- `Choice.find_exact` and `Choice.find_sound_skip`, run exactly as printed (PLAN.md P13.13, the
statements as `FindExactRhs`, `findExactHolds` and `soundSkipHolds` above), for every constructor,
through `Choice.new` (the hypothesis `hc`; the filter `choiceKind c != ctor` is the `hb : c = .memchr b`
of `find_memchr_exact` and its siblings, so `contracts/memchr` is the run of `find_memchr_exact`).
`hay.size < USize.size` holds of every array at run time and cannot be exercised. Per case: 3 haystacks over `a` to `f` of 0 to 12 bytes
(over `a` to `b` for `memmem`, `a` to `d` of 0 to 12 bytes for `rabinKarp` and of 0 to 40 for the 65-needle sets); per haystack: 6 spans that start and end
inside it (`start ≤ end ≤ size`) and 2 that do not (`end` past the haystack, or `start > end`).
`find_exact` is tested for every `sp` with `start ≤ size + 2` and `end - start ≤ 8`, plus `end`
below `start`; `find_sound_skip` for every `p ≤ size + 2` and every `id`. Prints the counts. -/
def prefilterContracts : TestM Unit := do
  let mut g : Rng := { state := 0xC0DE13 }
  let ctors := ["memchr", "memchr2", "memchr3", "memmem", "byteSet", "rabinKarp", "rabinKarp-noskip"]
  for ctor in ctors do
    let mut cases := 0
    let mut exactN := 0
    let mut exactRhsTrue := 0
    let mut exactBad := 0
    let mut skipN := 0
    let mut skipVacuous := 0
    let mut skipBad := 0
    let mut outside := 0
    let mut twN := 0
    let mut twBad := 0
    let mut tries := 0
    while cases < (if ctor == "rabinKarp-noskip" then 30 else 300) && tries < 5000 do
      tries := tries + 1
      let (needles, g1) := genNeedles g ctor
      g := g1
      let (mk, g1) := g.below 2
      g := g1
      let some c := Choice.new (if mk == 0 then .all else .leftmostFirst) needles | continue
      if choiceKind c != ctor then continue
      cases := cases + 1
      for _ in [0:3] do
        let letters := if ctor == "memmem" then 2 else if ctor.startsWith "rabinKarp" then 4 else 6
        let (hl, g1) := g.below (if ctor == "rabinKarp-noskip" then 41 else 13)
        g := g1
        let mut hayBytes : ByteArray := ByteArray.empty
        for _ in [0:hl] do
          let (x, g1) := g.below letters
          g := g1
          hayBytes := hayBytes.push (0x61 + x.toUInt8)
        let hay := hayBytes
        -- The Two-Way hypothesis of `find_exact` for `.memmem` (PR-17): the finder's `find` is the naive
        -- search, for every `start` and `stop` (the span's fields), as a function of `hay`.
        if let .memmem f := c then
          for start in [0:hay.size + 3] do
            for stop in [0:hay.size + 4] do
              twN := twN + 1
              if f.find hay start stop != Leangrep.Memchr.memmem.findNaive hay f.needle start stop then
                twBad := twBad + 1
                if twBad ≤ 5 then
                  fail "automata-prefilter/contracts/memmem/two-way"
                    s!"{f.needle.data} on {hay.data} [{start}, {stop})"
        let mut spans : Array (Span × Bool) := #[]
        for _ in [0:6] do
          let (s, g1) := g.below (hay.size + 1)
          let (e, g1) := g1.below (hay.size + 1)
          g := g1
          spans := spans.push (⟨min s e, max s e⟩, true)
        let (s, g1) := g.below (hay.size + 3)
        let (e, g1) := g1.below 4
        spans := spans.push (⟨min s hay.size, hay.size + e + 1⟩, false)
        let (s, g1) := g1.below (hay.size + 1)
        spans := spans.push (⟨s + 1, s⟩, false)
        g := g1
        for (span, inside) in spans do
          if !inside then outside := outside + 1
          for start in [0:hay.size + 3] do
            let mut ends : Array Nat := #[start - 1]
            for k in [0:9] do ends := ends.push (start + k)
            for e in ends do
              let sp : Span := ⟨start, e⟩
              exactN := exactN + 1
              if decide (FindExactRhs needles hay span sp) then exactRhsTrue := exactRhsTrue + 1
              if !findExactHolds needles c hay span sp then
                exactBad := exactBad + 1
                if exactBad ≤ 5 then
                  fail "automata-prefilter/contracts/find_exact"
                    s!"{ctor} {needles.map (·.data)} on {hay.data} span [{span.start}, {span.end}) sp [{start}, {e}): find = {(c.find hay span).map fun r => (r.start, r.end)}"
          for p in [0:hay.size + 3] do
            for id in [0:needles.size] do
              match soundSkipHolds needles c hay span p id with
              | none => skipVacuous := skipVacuous + 1
              | some true => skipN := skipN + 1
              | some false =>
                skipN := skipN + 1
                skipBad := skipBad + 1
                if skipBad ≤ 5 then
                  fail "automata-prefilter/contracts/find_sound_skip"
                    s!"{ctor} {needles.map (·.data)} on {hay.data} span [{span.start}, {span.end}) p {p} id {id}: find = {(c.find hay span).map fun r => (r.start, r.end)}"
    IO.println s!"  contracts/{ctor}: {cases} needle sets, {outside} spans outside the haystack; find_exact {exactN} comparisons ({exactRhsTrue} with the right side true), {exactBad} mismatches; find_sound_skip {skipN} comparisons ({skipVacuous} vacuous), {skipBad} mismatches{if ctor == "memmem" then s!"; Two-Way hypothesis (`Finder.find = findNaive`) {twN} comparisons, {twBad} mismatches" else ""}"
    check s!"automata-prefilter/contracts/{ctor}/cases" (cases ≥ (if ctor == "rabinKarp-noskip" then 30 else 300)) s!"{cases} cases"
    check s!"automata-prefilter/contracts/{ctor}/find_exact" (exactBad == 0 && exactRhsTrue ≥ 300) s!"{exactBad} mismatches, {exactRhsTrue} true"
    if ctor == "memmem" then
      check "automata-prefilter/contracts/memmem/two-way" (twBad == 0 && twN ≥ 10000) s!"{twBad} mismatches, {twN} comparisons"
    check s!"automata-prefilter/contracts/{ctor}/find_sound_skip" (skipBad == 0 && skipN ≥ 1000) s!"{skipBad} mismatches, {skipN} comparisons"

/-- PLAN.md P18.4a (run first): `RabinKarp.verify`, whose comparison is the machine-word loop
`verifyGo` since P18.4a, gives the answer of its body before P18.4a (`Nat.all` over checked reads,
written out here), for every needle, every position and every `stop` up to the haystack's size.
A `stop` past the haystack is not run: no caller passes one, and where the needle would cross the
end both forms read `hay[i]!` out of bounds, a panic, which this driver counts as a failure.
`verify_eq` (`LeangrepProofs`) covers those inputs: there `verify` still runs the old comparison. -/
def verifyChecks : TestM Unit := do
  let old (rk : RabinKarp) (id : Nat) (hay : ByteArray) (pos stop : Nat) : Bool :=
    let pat := rk.patterns[id]!
    pos + pat.size ≤ stop && pat.size.all fun j _ => hay[pos + j]! == pat[j]!
  let needles : Array ByteArray := #[b "a", b "ab", b "aba", b "ba", b "b\x00", b "\x00", b "abab", b "xabay"]
  let some rk := RabinKarp.new needles | fail "automata-prefilter/verify/new" "no searcher"; return
  let mut comps := 0
  let mut yes := 0
  let mut atEnd := 0
  let mut diffs := 0
  for hay in [b "", b "a", b "ab", b "aba", b "abab", b "ababa", b "b", b "\x00", b "b\x00", b "ab\x00\x00a",
      b "xabay", b "aab", b "abaababab"] do
    for id in [0:needles.size] do
      for pos in [0:hay.size + 3] do
        for stop in [0:hay.size + 1] do
          let fast := rk.verify id hay pos stop
          comps := comps + 1
          if fast then yes := yes + 1
          if fast && pos + needles[id]!.size == hay.size then atEnd := atEnd + 1
          if fast != old rk id hay pos stop then
            diffs := diffs + 1
            if diffs ≤ 10 then
              fail "automata-prefilter/verify" s!"needle {id} on {hay.data} at {pos}, stop {stop}: {fast}"
  IO.println s!"  [verify] {comps} comparisons ({yes} true, {atEnd} of them with the needle ending at the haystack's end)"
  checkEq "automata-prefilter/verify/differences" diffs 0
  check s!"automata-prefilter/verify/covers comparisons: {comps}, at least 3000" (comps ≥ 3000)
  check s!"automata-prefilter/verify/covers true: {yes}, at least 100" (yes ≥ 100)
  check s!"automata-prefilter/verify/covers the haystack's end: {atEnd}, at least 15" (atEnd ≥ 15)

def run : TestM Unit := do
  choices
  rabinKarp
  rabinKarpLong
  rabinKarpWF
  rabinKarpExhaustive
  skipExhaustive
  skipBenchSets
  strategies
  sizeLimits
  compare
  prefilterContracts
  verifyChecks

end Tests.AutomataPrefilter
