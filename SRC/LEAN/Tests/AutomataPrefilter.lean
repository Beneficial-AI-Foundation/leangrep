import CODE.Leangrep.RegexAutomata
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
open Leangrep.RegexAutomata (Input Span Anchored PatternID Config MatchKind)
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
  | some (.byteSet _) => "byteset" | some (.rabinKarp ..) => "rabinkarp"
  | some (.ahoCorasick ..) => "ahocorasick" | none => "none"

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
  | .ahoCorasick .. => "ahocorasick"

/-- A needle longer than `Choice.fromRabinKarp`'s default byte budget (1048576). -/
def paddingNeedle : ByteArray := ⟨Array.replicate 1048577 0x7a⟩

/-- Needles for the constructor `ctor`: one-byte needles over `a` to `f`, or longer ones over `a` to `c` (`memmem`: two to four bytes over `a` and `b`)
(`ahocorasick`: 65 to 70 needles of two to three bytes over `a` to `d`, which the skip table refuses; `rabinKarp-noskip`: the same
and one 1048577-byte needle, which puts the set above the byte budget). -/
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
    -- `rabinKarp-noskip`: one needle of 1048577 `z`s (`Choice.fromRabinKarp`'s default `maxNeedleBytes` is 1048576, so
    -- the choice is the rolling one). It occurs in no haystack of at most 41 bytes over `a` to `d`.
    if ctor == "rabinKarp-noskip" then out := out.push paddingNeedle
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
  let ctors := ["memchr", "memchr2", "memchr3", "memmem", "byteSet", "rabinKarp", "rabinKarp-noskip", "ahocorasick"]
  for ctor in ctors do
    -- P18.6h: `Choice.new` gives the 65 to 70 needle sets `.ahoCorasick` (`ahocorasick`); `rabinKarp-noskip`, the
    -- rolling scan that serves a set above the byte budget, is reached through `Choice.new` too: `genNeedles` adds one
    -- padding needle of 1048577 bytes (over `maxNeedleBytes`) to the same sets.
    let big := ctor == "rabinKarp-noskip" || ctor == "ahocorasick"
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
    while cases < (if big then 30 else 300) && tries < 5000 do
      tries := tries + 1
      let (needles, g1) := genNeedles g ctor
      g := g1
      let (mk, g1) := g.below 2
      g := g1
      let some c := Choice.new (if mk == 0 then .all else .leftmostFirst) needles | continue
      if choiceKind c != ctor then continue
      cases := cases + 1
      for _ in [0:3] do
        let letters := if ctor == "memmem" then 2 else if ctor.startsWith "rabinKarp" || big then 4 else 6
        let (hl, g1) := g.below (if big then 41 else 13)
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
    check s!"automata-prefilter/contracts/{ctor}/cases" (cases ≥ (if big then 30 else 300)) s!"{cases} cases"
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

/-- Which backend `Choice.fromRabinKarp rk ..` returned, each holding (or being) `rk`'s needles:
`rolling` is `.rabinKarp rk none`, `dfa` and `nfa` are `.ahoCorasick` over the DFA and over the
noncontiguous NFA (P18.6h-prep). -/
def backendOf (rk : RabinKarp) : Choice → String
  | .rabinKarp rk' none =>
    if rk'.patterns.map (·.data) == rk.patterns.map (·.data) then "rolling" else "rolling-other-rk"
  | .ahoCorasick (.dfa _) rk' =>
    if rk'.patterns.map (·.data) == rk.patterns.map (·.data) then "dfa" else "dfa-other-rk"
  | .ahoCorasick (.noncontiguous _) rk' =>
    if rk'.patterns.map (·.data) == rk.patterns.map (·.data) then "nfa" else "nfa-other-rk"
  | _ => "other"

/-- `fromRabinKarp`'s DFA test, `nfa.states.size * stride`, computed the same way. -/
def dfaEntries (rk : RabinKarp) : Nat :=
  let nfa := Leangrep.AhoCorasick.Nfa.Noncontiguous.NFA.new rk.patterns
  nfa.states.size * (1 <<< Leangrep.AhoCorasick.Nfa.Noncontiguous.stride2 nfa.byteClasses)

/-- `base` with its last needle lengthened by `z`s to `total` needle bytes in all. -/
def padTo (base : Array ByteArray) (total : Nat) : Array ByteArray :=
  let have_ := base.foldl (fun n x => n + x.size) 0
  base.modify (base.size - 1) fun n => n ++ ⟨Array.replicate (total - have_) 0x7a⟩

/-- `n` bytes of a permutation of the 256 byte values, cut into needles of at most 64 bytes. -/
def wideNeedles (n : Nat) : Array ByteArray := Id.run do
  let bytes := ((List.range n).map fun i => ((i * 167 + 13) % 256).toUInt8).toArray
  let mut out : Array ByteArray := #[]
  for i in [0:(n + 63) / 64] do
    out := out.push ⟨bytes.extract (i * 64) (min n (i * 64 + 64))⟩
  return out

/-- `n` distinct two-byte needles over `a` to `w` (at most 529). -/
def twoByteNeedles (n : Nat) : Array ByteArray :=
  (Array.range n).map fun i => ⟨#[0x61 + (i / 23).toUInt8, 0x61 + (i % 23).toUInt8]⟩

/-- The haystacks one needle set is searched in: empty, the needles run together (start, end),
separated by `x`, in reverse, two pseudo-random strings over the needles' bytes, single needles. -/
def injectedHays (needles : Array ByteArray) (g : Rng) : Array ByteArray := Id.run do
  let cat := needles.foldl (· ++ ·) ByteArray.empty
  let sep := needles.foldl (fun a n => a ++ b "x" ++ n) ByteArray.empty
  let rev := needles.reverse.foldl (· ++ ·) ByteArray.empty
  let alpha := (needles.foldl (fun a n => a ++ n.data) #[]).toList.eraseDups.toArray
  let mut g := g
  let mut rnd : Array ByteArray := #[]
  for len in [40, 25] do
    let mut s := ByteArray.empty
    for _ in [0:len] do
      let (i, g') := g.below alpha.size
      g := g'
      s := s.push alpha[i]!
    rnd := rnd.push s
  return #[ByteArray.empty, cat.extract 0 (min cat.size 300), cat.extract (cat.size - min cat.size 60) cat.size,
    sep.extract 0 (min sep.size 300), rev.extract 0 (min rev.size 300), needles[0]!, needles.back!, b "zzzz",
    needles[0]! ++ b "q"] ++ rnd

/-- `c.find` and `c.prefix` against `rk.findAt` and `rk.matchAt` computed directly, over every start
and end (a sample of them on a long haystack, with starts past the end, ends past the end and empty or
backwards spans). Returns the comparisons, the finds and prefixes that hit, and the mismatches. -/
def compareToRabinKarp (rk : RabinKarp) (c : Choice) (hays : Array ByteArray) :
    Nat × Nat × Nat × Array String := Id.run do
  let mut n := 0
  let mut fh := 0
  let mut ph := 0
  let mut bad : Array String := #[]
  for hay in hays do
    let sz := hay.size
    let pts := if sz ≤ 12 then List.range (sz + 4)
      else [0, 1, 2, 3, sz / 3, sz / 2, sz - 2, sz - 1, sz, sz + 1, sz + 4].eraseDups
    for s in pts do
      for e in pts do
        let stop := min e sz
        let wantF := (rk.findAt hay s stop).map fun m => (m.start, m.stop)
        let gotF := (c.find hay ⟨s, e⟩).map fun r => (r.start, r.end)
        let wantP := (rk.matchAt hay s stop).map fun m => (m.start, m.stop)
        let gotP := (c.«prefix» hay ⟨s, e⟩).map fun r => (r.start, r.end)
        n := n + 2
        if wantF.isSome then fh := fh + 1
        if wantP.isSome then ph := ph + 1
        if wantF != gotF then bad := bad.push s!"find {hay.data} [{s}, {e}): {gotF}, rk.findAt {wantF}"
        if wantP != gotP then bad := bad.push s!"prefix {hay.data} [{s}, {e}): {gotP}, rk.matchAt {wantP}"
  return (n, fh, ph, bad)

/-- `Choice.fromRabinKarp` with injected limits (P18.6h-prep; nothing in production calls it). For each
limit, needle sets whose bytes (`maxNeedleBytes`: set sizes `limit - 1`, `limit`, `limit + 1`) or whose
`nfa.states.size * stride` (`maxDfaEntries`: limits `entries - 1`, `entries`, `entries + 1`, the same
three comparisons with the set held fixed) fall just below, at and just above it, and 500 against 501
needles. Each case asserts which backend came back, and compares its `find` and `prefix` with
`rk.findAt` and `rk.matchAt` on hits and misses, with needles that are prefixes of others in both
orders, duplicates, and the 256 byte values. -/
def injectedLimits : TestM Unit := do
  let huge := 1000000000000
  let pf := #[b "a", b "ab", b "abc", b "abcd"]
  let pr := pf.reverse
  let dup := #[b "ab", b "ba", b "ab", b "abab", b "a"]
  let mix := #[b "foo", b "bar", b "foo", b "foobar", b "fo", b "o"]
  let seventy := (Array.range 70).map fun i =>
    (⟨#[0x61 + (i % 4).toUInt8, 0x61 + (i / 4 % 4).toUInt8, 0x61 + (i / 16 % 4).toUInt8]⟩ : ByteArray)
  let mut cases : Array (String × Array ByteArray × Nat × Nat × String) := #[]
  -- the needle-byte limit: total bytes limit - 1, limit, limit + 1
  for (nm, base) in [("pf", pf), ("pr", pr), ("dup", dup)] do
    for lim in ([17, 40] : List Nat) do
      for (d, exp) in [(-1, "dfa"), (0, "dfa"), (1, "rolling")] do
        cases := cases.push (s!"bytes/{nm}/limit {lim}{if d < 0 then " - 1" else if d == 0 then "" else " + 1"}",
          padTo base (Int.toNat ((lim : Int) + d)), lim, huge, exp)
  for (d, exp) in [(-1, "dfa"), (0, "dfa"), (1, "rolling")] do
    cases := cases.push (s!"bytes/mix/limit 40 {d}", padTo mix (Int.toNat ((40 : Int) + d)), 40, huge, exp)
  for (d, exp) in [(-1, "dfa"), (0, "dfa"), (1, "rolling")] do
    cases := cases.push (s!"bytes/wide/limit 256 {d}", wideNeedles (Int.toNat ((256 : Int) + d)), 256, huge, exp)
  -- the byte limit is tried before the entry limit; at the byte limit the entry limit decides
  cases := cases.push ("bytes-then-entries/rolling", mix, 17, 0, "rolling")
  cases := cases.push ("bytes-then-entries/nfa", mix, 18, 0, "nfa")
  -- the entry limit: entries - 1, entries, entries + 1
  let sets : List (String × Array ByteArray) := [("pf", pf), ("pr", pr), ("dup", dup), ("mix", mix),
    ("wide", wideNeedles 256), ("seventy", seventy), ("500", twoByteNeedles 500)]
  for (nm, needles) in sets do
    match RabinKarp.new needles with
    | none => fail s!"automata-prefilter/injected-limits/{nm}/new" "no searcher"
    | some rk =>
      let e := dfaEntries rk
      for (d, exp) in [(-1, "nfa"), (0, "dfa"), (1, "dfa")] do
        cases := cases.push (s!"entries/{nm}/{e} {d}", needles, huge, Int.toNat ((e : Int) + d), exp)
  -- 500 against 501 needles, with the entry limit out of the way
  cases := cases.push ("count/500", twoByteNeedles 500, huge, huge, "dfa")
  cases := cases.push ("count/501", twoByteNeedles 501, huge, huge, "nfa")
  cases := cases.push ("count/500-duplicates", (twoByteNeedles 250) ++ (twoByteNeedles 250), huge, huge, "dfa")
  cases := cases.push ("count/501-duplicates", (twoByteNeedles 250) ++ (twoByteNeedles 251), huge, huge, "nfa")
  cases := cases.push ("count/501-bytes-1", twoByteNeedles 501, 1001, huge, "rolling")
  cases := cases.push ("count/501-bytes", twoByteNeedles 501, 1002, huge, "nfa")
  cases := cases.push ("count/501-bytes+1", twoByteNeedles 501, 1003, huge, "nfa")
  let mut g : Rng := {}
  let mut configs := 0
  let mut comps := 0
  let mut findHits := 0
  let mut prefixHits := 0
  let mut mism := 0
  for (name, needles, mb, me, exp) in cases do
    let some rk := RabinKarp.new needles | fail s!"automata-prefilter/injected-limits/{name}" "no searcher"; continue
    let c := Choice.fromRabinKarp rk mb me
    checkEq s!"automata-prefilter/injected-limits/{name}" (backendOf rk c) exp
    let (n, fh, ph, bad) := compareToRabinKarp rk c (injectedHays needles g)
    g := (g.next).2
    configs := configs + 1
    comps := comps + n
    findHits := findHits + fh
    prefixHits := prefixHits + ph
    mism := mism + bad.size
    for m in bad.extract 0 3 do
      fail s!"automata-prefilter/injected-limits/{name}" m
  -- the printed default arguments admit the small and the 500-needle set, and not 501 for the DFA
  for (nm, needles, exp) in [("pf", pf, "dfa"), ("500", twoByteNeedles 500, "dfa"), ("501", twoByteNeedles 501, "nfa")] do
    let some rk := RabinKarp.new needles | fail s!"automata-prefilter/injected-limits/default/{nm}" "no searcher"; continue
    checkEq s!"automata-prefilter/injected-limits/default/{nm}" (backendOf rk (Choice.fromRabinKarp rk)) exp
  IO.println s!"  injected-limits: {configs} limit settings, {comps} comparisons ({findHits} finds and {prefixHits} prefixes hit), {mism} mismatches"
  check "automata-prefilter/injected-limits/mismatches" (mism == 0) s!"{mism} mismatches"
  check "automata-prefilter/injected-limits/covers" (configs ≥ 50 && findHits ≥ 5000 && prefixHits ≥ 2000 && comps - findHits - prefixHits ≥ 20000)
    s!"{configs} limit settings, {findHits} finds and {prefixHits} prefixes hit of {comps}"

/-- What `Choice.new` chose, with the Aho-Corasick automaton's kind. -/
def selectionOf (c : Option Choice) : String :=
  match c with
  | some (.ahoCorasick (.dfa _) _) => "ahocorasick-dfa"
  | some (.ahoCorasick (.noncontiguous _) _) => "ahocorasick-nfa"
  | some (.rabinKarp _ (some _)) => "rabinkarp-skip"
  | some (.rabinKarp _ none) => "rabinkarp-rolling"
  | other => choiceName other

/-- `n` pairs of needles, a needle and a longer one it is a prefix of, the shorter first or (`rev`) second;
the pairs differ in their first two bytes (`n` at most 529). -/
def prefixPairs (n : Nat) (rev : Bool) : Array ByteArray := Id.run do
  let mut out : Array ByteArray := #[]
  for i in [0:n] do
    let short : ByteArray := ⟨#[0x61 + (i / 23).toUInt8, 0x61 + (i % 23).toUInt8]⟩
    let long := short ++ b "z"
    out := if rev then out.push long |>.push short else out.push short |>.push long
  return out

/-- P18.6h: `Choice.new` itself, which constructor and which automaton it chooses, and that its `find` and
`prefix` are `rk.findAt` and `rk.matchAt`. 64 needles against 65 (the skip table's limit), 500 against 501
(the DFA's), sets with duplicates, a needle that is a prefix of another in both orders, and one-byte needles
only (`byteset` however many). -/
def selection : TestM Unit := do
  let two := twoByteNeedles
  let dup (n : Nat) := (two (n / 2)) ++ (two (n - n / 2))
  let single (n : Nat) : Array ByteArray := (Array.range n).map fun i => ⟨#[(0x30 + i % 80).toUInt8]⟩
  let cases : Array (String × Array ByteArray × String) := #[
    ("two/1", two 1, "memmem"), ("two/63", two 63, "rabinkarp-skip"), ("two/64", two 64, "rabinkarp-skip"),
    ("two/65", two 65, "ahocorasick-dfa"), ("two/66", two 66, "ahocorasick-dfa"),
    ("two/499", two 499, "ahocorasick-dfa"), ("two/500", two 500, "ahocorasick-dfa"),
    ("two/501", two 501, "ahocorasick-nfa"), ("two/529", two 529, "ahocorasick-nfa"),
    ("dup/64", dup 64, "rabinkarp-skip"), ("dup/65", dup 65, "ahocorasick-dfa"),
    ("dup/500", dup 500, "ahocorasick-dfa"), ("dup/501", dup 501, "ahocorasick-nfa"),
    ("same-needle/65", Array.replicate 65 (b "ab"), "ahocorasick-dfa"),
    ("same-needle/64", Array.replicate 64 (b "ab"), "rabinkarp-skip"),
    ("prefix-first/32", prefixPairs 32 false, "rabinkarp-skip"), ("prefix-first/33", prefixPairs 33 false, "ahocorasick-dfa"),
    ("prefix-second/32", prefixPairs 32 true, "rabinkarp-skip"), ("prefix-second/33", prefixPairs 33 true, "ahocorasick-dfa"),
    ("prefix-first/250", prefixPairs 250 false, "ahocorasick-dfa"), ("prefix-first/251", prefixPairs 251 false, "ahocorasick-nfa"),
    ("prefix-second/250", prefixPairs 250 true, "ahocorasick-dfa"), ("prefix-second/251", prefixPairs 251 true, "ahocorasick-nfa"),
    ("one-byte-and-longer/65", #[b "a"] ++ two 64, "ahocorasick-dfa"),
    ("longer-then-one-byte/65", two 64 ++ #[b "a"], "ahocorasick-dfa"),
    ("over-budget/65", two 65 ++ #[paddingNeedle], "rabinkarp-rolling"),
    ("over-budget/501", two 501 ++ #[paddingNeedle], "rabinkarp-rolling"),
    ("over-budget/70-prefixes", prefixPairs 35 false ++ #[paddingNeedle], "rabinkarp-rolling"),
    ("single/1", single 1, "memchr"), ("single/2", single 2, "memchr2"), ("single/3", single 3, "memchr3"),
    ("single/4", single 4, "byteset"), ("single/64", single 64, "byteset"), ("single/65", single 65, "byteset"),
    ("single/80", single 80, "byteset"), ("single/501", single 501, "byteset"),
    ("single-duplicates/65", Array.replicate 65 (b "q"), "byteset"),
    ("single-duplicates/500", (single 250) ++ (single 250), "byteset")]
  let mut g : Rng := { state := 0x18B6 }
  let mut comps := 0
  let mut findHits := 0
  let mut prefixHits := 0
  let mut mism := 0
  for (name, needles, exp) in cases do
    for kind in [MatchKind.all, .leftmostFirst] do
      let c := Choice.new kind needles
      checkEq s!"automata-prefilter/selection/{name}" (selectionOf c) exp
      let some c := c | fail s!"automata-prefilter/selection/{name}" "no choice"; continue
      let some rk := RabinKarp.new needles | fail s!"automata-prefilter/selection/{name}" "no searcher"; continue
      let (n, fh, ph, bad) := compareToRabinKarp rk c (injectedHays needles g)
      g := (g.next).2
      comps := comps + n
      findHits := findHits + fh
      prefixHits := prefixHits + ph
      mism := mism + bad.size
      for m in bad.extract 0 3 do
        fail s!"automata-prefilter/selection/{name}" m
  IO.println s!"  selection: {cases.size} needle sets, {comps} comparisons ({findHits} finds and {prefixHits} prefixes hit), {mism} mismatches"
  check "automata-prefilter/selection/mismatches" (mism == 0) s!"{mism} mismatches"
  check "automata-prefilter/selection/covers" (findHits ≥ 3000 && prefixHits ≥ 1000 && comps - findHits - prefixHits ≥ 5000)
    s!"{findHits} finds and {prefixHits} prefixes hit of {comps}"

/-- P18.6h, the engine verifying the prefilter's candidates: alternations of more than 64 words (four letters, the
first one changing fastest: no common prefix, and none a prefix of another, or the literal optimizer would drop
the later one; the prefix-related sets are `selection`'s), alone (`Pre`, or `Core` for `MatchKind.all`) and
before `\b` (the engine verifies the candidates), searched with the prefilter and with `autoPrefilter := false`:
every search reports the same. Where the needles reach `Choice.new` whole (pure alternations, and every
`MatchKind.all` one) the prefilter is the Aho-Corasick one; a `MatchKind.leftmostFirst` alternation before `\b`
is trimmed by the literal optimizer to a few bytes (`Seq::optimize_by_preference`), and its prefilter is not
asserted. At most 250 words: the extractor's `limit_total`. -/
def wordBoundaryMany : TestM Unit := do
  let word (i : Nat) : String :=
    String.ofList [Char.ofNat (0x61 + i % 26), Char.ofNat (0x61 + i / 26 % 26), Char.ofNat (0x61 + i / 676), 'x']
  let alt (n : Nat) (tail : String) : String := "(?:" ++ "|".intercalate ((List.range n).map word) ++ ")" ++ tail
  let hays : Array ByteArray := #[b "", b (word 3), b (word 3 ++ "x"), b ("x" ++ word 3), b (word 3 ++ word 4),
    b (word 3 ++ " " ++ word 40 ++ " " ++ word 69), b (word 64 ++ "\n" ++ word 65 ++ "\n" ++ word 66),
    b ((word 64).dropEnd 1 |>.toString), b (word 10 ++ "-" ++ word 11 ++ "_" ++ word 12), b ("é" ++ word 12 ++ "é " ++ word 13),
    b (word 199 ++ " " ++ word 200 ++ " " ++ word 64), b ("z" ++ word 65 ++ " " ++ word 65),
    ⟨(b (word 7)).data ++ #[0xFF] ++ (b (word 8)).data⟩, b (" ".intercalate ((List.range 70).map word))]
  let mut inputs := 0
  let mut mism := 0
  let mut hits := 0
  let mut regexes := 0
  for (n, tail, mk, expKind, expSel) in [(70, "", MatchKind.leftmostFirst, "pre", some "ahocorasick-dfa"),
      (70, r"\b", .leftmostFirst, "core-pre", none), (70, r"\b", .all, "core-pre", some "ahocorasick-dfa"),
      (70, "", .all, "core-pre", some "ahocorasick-dfa"), (65, r"\b", .all, "core-pre", some "ahocorasick-dfa"),
      (65, "", .leftmostFirst, "pre", some "ahocorasick-dfa"), (200, r"\b", .all, "core-pre", some "ahocorasick-dfa"),
      (200, "", .leftmostFirst, "pre", some "ahocorasick-dfa"), (200, r"\b", .leftmostFirst, "core-pre", none),
      (64, r"\b", .all, "core-pre", some "rabinkarp-skip"), (64, "", .leftmostFirst, "pre", some "rabinkarp-skip")] do
    let pat := alt n tail
    let cfg : Config := { matchKind := mk }
    let (.ok re, .ok plain) := (build #[pat] cfg, build #[pat] { cfg with autoPrefilter := false })
      | fail "automata-prefilter/word-boundary/build" s!"{n} words, tail {tail}"; continue
    regexes := regexes + 1
    let label := s!"{n} words{if tail == "" then "" else " then " ++ tail}, {repr mk}"
    checkEq s!"automata-prefilter/word-boundary/{label}/strategy" (kind re) expKind
    let ch : Option Choice := match re.strat with
      | .pre p => some p.pre
      | .core c => c.pre.map (·.pre)
    if let some exp := expSel then
      checkEq s!"automata-prefilter/word-boundary/{label}/choice" (selectionOf ch) exp
    for hay in hays do
      for (s, e) in [(0, hay.size), (1, hay.size), (0, hay.size / 2), (hay.size / 3, hay.size)] do
        for anchored in [Anchored.no, .yes] do
          let input : Input := { haystack := hay, span := ⟨min s e, e⟩, anchored, earliest := false }
          inputs := inputs + 1
          if (re.find input).isSome then hits := hits + 1
          if results re input != results plain input then
            mism := mism + 1
            if mism ≤ 5 then
              fail "automata-prefilter/word-boundary" s!"{label} on {repr hay.data} span {repr input.span} anchored {repr anchored}:\n  {results re input}\n  {results plain input}"
  IO.println s!"  word-boundary: {regexes} regexes of 64 to 200 words, {inputs} searches ({hits} found a match), {mism} mismatches"
  check "automata-prefilter/word-boundary/mismatches" (mism == 0) s!"{mism} mismatches"
  check "automata-prefilter/word-boundary/covers" (regexes == 11 && hits ≥ 100) s!"{regexes} regexes, {hits} searches found a match"

/-- P18.6: a plain alternation of 3,000 literals or more is `Pre` on Aho-Corasick
(`Pre::from_alternation_literals`), one of 2,999 is not, and the `Pre` finds what the regex engine
finds for the same alternation (`Core`: the regex built with `autoPrefilter` off). The literals are
2 to 7 bytes over `a` to `d`, so many are prefixes of others, in both orders, and some are equal. -/
def alternationLiterals : TestM Unit := do
  let mut g : Rng := { state := 0xA1C0 }
  let mut lits : Array ByteArray := #[]
  for _ in [0:3000] do
    let (len, g1) := g.below 6
    g := g1
    let mut p := ByteArray.empty
    for _ in [0:len + 2] do
      let (c, g2) := g.below 4
      g := g2
      p := p.push (0x61 + c.toUInt8)
    lits := lits.push p
  let hir (n : Nat) := Leangrep.RegexSyntax.Hir.alternation ((lits.extract 0 n).map Leangrep.RegexSyntax.Hir.literal)
  let build (cfg : Config) (n : Nat) := (Regex.builder.configure cfg).buildFromHir (hir n)
  match build {} 3000, build {} 2999, build { autoPrefilter := false } 3000 with
  | .ok pre, .ok below, .ok core =>
    let choice := match pre.strat with | .pre p => choiceName (some p.pre) | .core _ => "core"
    checkEq "automata-prefilter/alternation-literals/3000" (kind pre, choice) ("pre", "ahocorasick")
    checkEq "automata-prefilter/alternation-literals/2999" (kind below == "pre") false
    checkEq "automata-prefilter/alternation-literals/no-prefilter" (kind core) "core"
    let mut n := 0
    let mut bad := 0
    let mut hits := 0
    for _ in [0:120] do
      let (hl, g1) := g.below 40
      g := g1
      let mut hay := ByteArray.empty
      for _ in [0:hl] do
        let (c, g2) := g.below 6
        g := g2
        hay := hay.push (0x61 + c.toUInt8)
      for start in [0:hay.size + 1] do
        let input := (Input.new hay).setRange start hay.size
        let got := pre.search input
        n := n + 1
        if got.isSome then hits := hits + 1
        if got != core.search input then bad := bad + 1
    IO.println s!"  alternation-literals: {n} searches ({hits} with a match), {bad} mismatches"
    checkEq "automata-prefilter/alternation-literals/pre-is-core" bad 0
  | _, _, _ => fail "automata-prefilter/alternation-literals" "a regex does not build"

/-! ### P18.6i: directed checks of `Pre.fromAlternationLiterals` (PLAN.md step 5) -/

open Leangrep.RegexSyntax (Hir)
open Leangrep.RegexAutomata.Meta (RegexInfo Pre)

/-- A literal `Hir` of these bytes. -/
def litB (x : ByteArray) : Hir := Hir.literal x

def lit (s : String) : Hir := litB (b s)

/-- A concatenation of literals built by hand: the smart constructor `Hir.concat` fuses them. -/
def rawConcat (parts : Array ByteArray) : Hir :=
  let subs := parts.map litB
  ⟨.concat subs, Hir.Properties.concat subs⟩

/-- An alternation built by hand (`Hir.alternation` may make a class of it or lift a common prefix). -/
def rawAlt (alts : Array Hir) : Hir := ⟨.alternation alts, Hir.Properties.alternation alts⟩

/-- `n` alternates that match no haystack of this suite (`z` and six digits). -/
def padding (n : Nat) : Array Hir := (Array.range n).map fun i => lit s!"z{i + 100000}"

def buildAlt (alts : Array Hir) (cfg : Config := {}) : Except String Regex :=
  ((Regex.builder.configure cfg).buildFromHir (rawAlt alts)).mapError toString

def isConcat (h : Hir) : Bool := match h.kind with | .concat _ => true | _ => false
def isLiteral (h : Hir) : Bool := match h.kind with | .literal _ => true | _ => false

/-- The strategy's backend: `none` for a regex that is not `Pre`. -/
def preChoice (re : Regex) : String :=
  match re.strat with | .pre p => choiceName (some p.pre) | .core _ => "core"

def spanOf (re : Regex) (hay : ByteArray) (s e : Nat) (anchored : Anchored := .no) : Option (Nat × Nat) :=
  (re.find { haystack := hay, span := ⟨s, e⟩, anchored, earliest := false }).map fun m => (m.start, m.end)

/-- What a search reports, as one comparable value: the match, `isMatch`, the group-zero slots of
`searchSlots` and the slots of `searchCaptures`. -/
def snap (re : Regex) (input : Input) : String :=
  let pid (p : Option PatternID) := p.map (·.asUsize)
  let (p, s) := re.searchSlots input (Array.replicate 2 none)
  let caps := re.searchCaptures input re.createCaptures
  toString (repr (re.find input |>.map fun m => (m.pattern.asUsize, m.start, m.end))) ++ " | " ++
  toString (re.isMatch input) ++ " | " ++ toString (repr (pid p, s)) ++ " | " ++
  toString (repr (pid caps.pid, caps.slots))

/-- `re` against `core` on every range of every haystack, unanchored (the `find` path) and anchored
(the `prefix` path): (comparisons, with a match, anchored with a match, mismatches). -/
def againstCore (name : String) (re core : Regex) (hays : Array ByteArray) :
    TestM (Nat × Nat × Nat × Nat) := do
  let mut n := 0
  let mut hits := 0
  let mut ahits := 0
  let mut bad := 0
  for hay in hays do
    for s in [0:hay.size + 1] do
      for e in [s:hay.size + 1] do
        for anchored in [Anchored.no, Anchored.yes] do
          let input : Input := { haystack := hay, span := ⟨s, e⟩, anchored, earliest := false }
          n := n + 1
          if (re.find input).isSome then
            hits := hits + 1
            if anchored.isAnchored then ahits := ahits + 1
          let (r1, r2) := (snap re input, snap core input)
          if r1 != r2 then
            bad := bad + 1
            if bad ≤ 5 then
              fail name s!"on {repr hay.data} span [{s}, {e}) anchored {repr anchored}:\n  {r1}\n  {r2}"
  return (n, hits, ahits, bad)

def randomLits (g : Rng) (n : Nat) : Array ByteArray × Rng := Id.run do
  let mut g := g
  let mut lits := #[]
  for _ in [0:n] do
    let (len, g1) := g.below 6
    g := g1
    let mut p := ByteArray.empty
    for _ in [0:len + 2] do
      let (c, g2) := g.below 4
      g := g2
      p := p.push (0x61 + c.toUInt8)
    lits := lits.push p
  return (lits, g)

def randomHays (g : Rng) (count maxLen alpha : Nat) : Array ByteArray × Rng := Id.run do
  let mut g := g
  let mut hays := #[]
  for _ in [0:count] do
    let (len, g1) := g.below (maxLen + 1)
    g := g1
    let mut h := ByteArray.empty
    for _ in [0:len] do
      let (c, g2) := g.below alpha
      g := g2
      h := h.push (0x61 + c.toUInt8)
    hays := hays.push h
  return (hays, g)

/-- Every third literal becomes a concatenation of two or three literals (by hand: see `rawConcat`). -/
def mixConcat (lits : Array ByteArray) : Array Hir :=
  (lits.mapIdx fun i x =>
    if i % 3 != 0 then litB x
    else if i % 9 == 0 && x.size ≥ 3 then rawConcat #[x.extract 0 1, x.extract 1 2, x.extract 2 x.size]
    else
      let cut := 1 + i % (x.size - 1)
      rawConcat #[x.extract 0 cut, x.extract cut x.size])

def dirName (s : String) : String := s!"automata-prefilter/alternation-directed/{s}"

/-- One set of alternates: it is `Pre` on `ahocorasick`, `alternationLiterals` reads `expected` from
it, and the `Pre` agrees with `Core`. -/
def directedSet (name : String) (alts : Array Hir) (expected : Array ByteArray) (hays : Array ByteArray) :
    TestM Unit := do
  let hirs := #[rawAlt alts]
  let got := (Leangrep.RegexAutomata.Meta.alternationLiterals (RegexInfo.new {} hirs) hirs).map
    (·.map (·.toList))
  checkEq (dirName s!"{name}/extracted") got (some (expected.map (·.toList)))
  match buildAlt alts, buildAlt alts { autoPrefilter := false } with
  | .ok re, .ok core =>
    checkEq (dirName s!"{name}/strategy") (kind re, preChoice re) ("pre", "ahocorasick")
    checkEq (dirName s!"{name}/core-strategy") (kind core) "core"
    let (n, hits, ahits, bad) ← againstCore (dirName name) re core hays
    IO.println s!"  directed {name}: {n} comparisons ({hits} with a match, {ahits} anchored with a match), {bad} mismatches"
    checkEq (dirName s!"{name}/pre-is-core") bad 0
    check (dirName s!"{name}/covers") (ahits > 0 && hits > ahits && n - hits > 0)
      s!"{hits} hits, {ahits} anchored, {n} comparisons"
  | _, _ => fail (dirName name) "a regex does not build"

/-- `abc` and `ab` (in both orders) among 3,000 alternates, on `xabc` and five ranges of it. -/
def directedRanges : TestM Unit := do
  let hay := b "xabc"
  let ranges : List (Nat × Nat) := [(1, 4), (1, 3), (1, 2), (2, 4), (2, 2)]
  for (order, front, expected) in
      [("abc-first", #[lit "abc", lit "ab"], [some (1, 4), some (1, 3), none, none, none]),
       ("ab-first", #[lit "ab", lit "abc"], [some (1, 3), some (1, 3), none, none, none])] do
    let alts := front ++ padding 2998
    match buildAlt alts, buildAlt alts { autoPrefilter := false } with
    | .ok re, .ok core =>
      checkEq (dirName s!"ranges/{order}/strategy") (kind re, preChoice re) ("pre", "ahocorasick")
      let mut bad := 0
      for ((s, e), exp) in ranges.zip expected do
        for anchored in [Anchored.no, Anchored.yes] do
          let got := spanOf re hay s e anchored
          if got != exp || got != spanOf core hay s e anchored then
            bad := bad + 1
            fail (dirName s!"ranges/{order}")
              s!"[{s}, {e}) anchored {repr anchored}: pre {got}, core {spanOf core hay s e anchored}, expected {exp}"
      let withMatch := (expected.filter Option.isSome).length * 2
      IO.println s!"  directed ranges {order}: {ranges.length * 2} searches on `xabc` ({withMatch} with a match), {bad} mismatches"
      checkEq (dirName s!"ranges/{order}/ok") bad 0
    | _, _ => fail (dirName s!"ranges/{order}") "a regex does not build"

def wordPattern (n : Nat) : String :=
  "|".intercalate <| (List.range n).map fun i =>
    let d := toString i
    "w" ++ "".pushn '0' (4 - d.length) ++ d ++ "q"

/-- The shapes the strategy accepts (`Pre` on `ahocorasick`) and the ones it rejects. -/
def directedShapes : TestM Unit := do
  let (lits, _) := randomLits { state := 0x5A9E } 3001
  let plain := lits.map litB
  let three := plain.extract 0 3000
  let accept (name : String) (r : Except String Regex) : TestM Unit :=
    match r with
    | .ok re => checkEq (dirName s!"shape/accept/{name}") (kind re, preChoice re) ("pre", "ahocorasick")
    | .error e => fail (dirName s!"shape/accept/{name}") s!"does not build: {e}"
  let reject (name : String) (r : Except String Regex) : TestM Unit := do
    match r with
    | .ok re =>
      check (dirName s!"shape/reject/{name}") (kind re != "pre" && preChoice re != "ahocorasick")
        s!"strategy {kind re}"
      IO.println s!"  directed shape reject {name}: strategy {kind re}"
    | .error e => fail (dirName s!"shape/reject/{name}") s!"does not build: {e}"
  accept "3000" (buildAlt three)
  accept "3001" (buildAlt plain)
  accept "3000-with-concat" (buildAlt (mixConcat (lits.extract 0 3000)))
  accept "pattern-string" (build #[wordPattern 3000])
  IO.println "  directed shape accept: 3000, 3001, 3000 with concat alternates, a pattern string of 3000 words"
  reject "2999" (buildAlt (three.extract 0 2999))
  reject "look-around" (buildAlt (three.extract 0 2999 ++ #[Hir.concat #[Hir.look .wordAscii, lit "ab"]]))
  reject "capture" (buildAlt (three.extract 0 2999 ++ #[Hir.capture ⟨1, none, lit "ab"⟩]))
  reject "class-alternate" (buildAlt (three.extract 0 2999 ++ #[Hir.«class» (.bytes (.new #[.new 0x61 0x62]))]))
  reject "match-kind-all" (buildAlt three { matchKind := .all })
  reject "two-patterns" ((Regex.builder.buildManyFromHir #[rawAlt three, lit "x"]).mapError toString)
  reject "pattern-string-2999" (build #[wordPattern 2999])
  -- The input shape the concat check relies on.
  check (dirName "shape/smart-constructor-fuses")
    (isLiteral (Hir.concat #[lit "ab", lit "c"])) "Hir.concat no longer fuses adjacent literals"
  check (dirName "shape/raw-concat-is-concat") (isConcat (rawConcat #[b "ab", b "c"])) "rawConcat is not a concat"
  check (dirName "shape/mix-has-concat")
    ((mixConcat (lits.extract 0 3000)).any isConcat) "mixConcat made no concatenation"

/-- When `RabinKarp.new` refuses the literals (an empty one), the strategy is what it was: `Core`, or
`Pre` from the prefixes. -/
def directedValidation : TestM Unit := do
  let empty : Hir := ⟨.literal ⟨ByteArray.empty⟩, Hir.Properties.ofLiteral ⟨ByteArray.empty⟩⟩
  let alts := padding 2999 ++ #[empty]
  let hirs := #[rawAlt alts]
  let info := RegexInfo.new {} hirs
  let lits? := Leangrep.RegexAutomata.Meta.alternationLiterals info hirs
  checkEq (dirName "validation/extracted") (lits?.map (·.size)) (some 3000)
  check (dirName "validation/builder-refuses") ((lits?.bind RabinKarp.new).isNone) "RabinKarp.new accepted an empty needle"
  check (dirName "validation/no-pre") (Pre.fromAlternationLiterals info hirs).isNone "a Pre was built"
  match buildAlt alts, buildAlt alts { autoPrefilter := false } with
  | .ok re, .ok core =>
    let viaPrefixes := (Pre.fromPrefixes info (Prefilter.prefixes .leftmostFirst hirs)).isSome
    checkEq (dirName "validation/strategy-as-before") (kind re == "pre") viaPrefixes
    check (dirName "validation/not-ahocorasick") (preChoice re != "ahocorasick") "ahocorasick chosen"
    let (n, hits, ahits, bad) ← againstCore (dirName "validation")  re core
      #[b "", b "abc", b "z100001 xyz", b "zz"]
    IO.println s!"  directed validation: strategy {kind re}, {n} comparisons ({hits} with a match, {ahits} anchored with a match), {bad} mismatches"
    checkEq (dirName "validation/pre-is-core") bad 0
  | _, _ => fail (dirName "validation") "a regex does not build"

/-- The rolling choice (`Choice.fromRabinKarp rk 0`, the fallback above the byte budget) as the whole
strategy of the same alternation, against `Core`. -/
def directedRolling : TestM Unit := do
  let (lits, g) := randomLits { state := 0x401 } 3000
  let (hitHays, _) := randomHays g 14 12 4
  let hays := hitHays ++ #[b "", b "a", b "e", b "xyz zzz"]
  let alts := mixConcat lits
  let hirs := #[rawAlt alts]
  let info := RegexInfo.new {} hirs
  let some extracted := Leangrep.RegexAutomata.Meta.alternationLiterals info hirs
    | fail (dirName "rolling") "alternationLiterals gave none"
  let some rk := RabinKarp.new extracted | fail (dirName "rolling") "RabinKarp.new gave none"
  let forced := Pre.new (Choice.fromRabinKarp rk 0)
  checkEq (dirName "rolling/backend") (choiceName (some forced.pre)) "rabinkarp"
  match buildAlt alts, buildAlt alts { autoPrefilter := false } with
  | .ok re, .ok core =>
    let reForced : Regex := { re with strat := .pre forced }
    let (n, hits, ahits, bad) ← againstCore (dirName "rolling") reForced core hays
    IO.println s!"  directed rolling: {n} comparisons ({hits} with a match, {ahits} anchored with a match), {bad} mismatches"
    checkEq (dirName "rolling/pre-is-core") bad 0
    check (dirName "rolling/covers") (ahits > 0 && hits > ahits && n - hits > 0)
      s!"{hits} hits, {ahits} anchored, {n} comparisons"
  | _, _ => fail (dirName "rolling") "a regex does not build"

/-- P18.6i2 (A-39): 3,000 distinct literals of `total` needle bytes in all, none a prefix of another: `a`s, then four
digits (the index), the literals of the first `total % 3000` indexes one byte longer. They share a long prefix, so the
automaton stays small. -/
def budgetLiterals (total : Nat) : Array ByteArray := Id.run do
  let base := total / 3000
  let extra := total % 3000
  let mut out : Array ByteArray := #[]
  for i in [0:3000] do
    let len := if i < extra then base + 1 else base
    let digits := (toString (10000 + i)).drop 1
    out := out.push (b ("".pushn 'a' (len - 4) ++ digits))
  return out

/-- P18.6i2: `Pre.ofAhoCorasick` gives none for the rolling choice (`Choice.fromRabinKarp rk 0`) and for a choice of
another constructor, and a `Pre` holding the choice for an Aho-Corasick one. -/
def directedOfAhoCorasick : TestM Unit := do
  let ofAC := Leangrep.RegexAutomata.Meta.Pre.ofAhoCorasick
  let some rk := RabinKarp.new (twoByteNeedles 65) | fail (dirName "ofAhoCorasick") "RabinKarp.new gave none"
  let rolling := Choice.fromRabinKarp rk 0
  let viaNew (n : Nat) : Option Choice := Choice.new .leftmostFirst (twoByteNeedles n)
  let single : Array ByteArray := #[b "a"]
  let others : Array (String × Option Choice) :=
    #[("rolling", some rolling), ("memchr", Choice.new .leftmostFirst single),
      ("memchr2", Choice.new .leftmostFirst (single.push (b "b"))),
      ("memchr3", Choice.new .leftmostFirst ((single.push (b "b")).push (b "c"))),
      ("memmem", viaNew 1), ("byteSet", Choice.new .leftmostFirst ((Array.range 5).map fun i => ⟨#[0x61 + i.toUInt8]⟩)),
      ("rabinkarp-skip", viaNew 63)]
  for (name, c) in others do
    let some c := c | fail (dirName s!"ofAhoCorasick/{name}") "no choice"; continue
    check (dirName s!"ofAhoCorasick/{name}") (ofAC c).isNone s!"a Pre over {choiceKind c}"
  let acs : Array (String × Choice) :=
    #[("dfa", Choice.fromRabinKarp rk), ("nfa", Choice.fromRabinKarp rk 1048576 0)]
  for (name, c) in acs do
    checkEq (dirName s!"ofAhoCorasick/{name}/kind") (choiceKind c) "ahocorasick"
    match ofAC c with
    | some pre => checkEq (dirName s!"ofAhoCorasick/{name}/holds") (choiceName (some pre.pre)) (choiceName (some c))
    | none => fail (dirName s!"ofAhoCorasick/{name}") "none for an Aho-Corasick choice"
  IO.println s!"  directed ofAhoCorasick: none for {others.size} choices of other kinds, a Pre for {acs.size} Aho-Corasick ones"

/-- P18.6i2: `Pre.fromAlternationLiterals` at the byte budget of `Choice.fromRabinKarp` (1,048,576 bytes):
300,000 bytes (between the old budget and the new) and exactly 1,048,576 give a `Pre` over Aho-Corasick,
1,048,577 gives none. -/
def byteBudget : TestM Unit := do
  let build (total : Nat) : Option Leangrep.RegexAutomata.Meta.Pre :=
    let hirs := #[rawAlt ((budgetLiterals total).map litB)]
    Leangrep.RegexAutomata.Meta.Pre.fromAlternationLiterals (RegexInfo.new {} hirs) hirs
  let mut lines : Array String := #[]
  for (total, expected) in [(300000, "ahocorasick"), (1048576, "ahocorasick"), (1048577, "none")] do
    let lits := budgetLiterals total
    checkEq (dirName s!"budget/{total}/bytes") (lits.foldl (fun n l => n + l.size) 0) total
    checkEq (dirName s!"budget/{total}/distinct") (lits.size) 3000
    let got := match build total with
      | some pre => choiceKind pre.pre
      | none => "none"
    checkEq (dirName s!"budget/{total}/choice") got expected
    lines := lines.push s!"{total}: {got}"
  IO.println s!"  directed byte budget: {", ".intercalate lines.toList}"
  directedOfAhoCorasick

def alternationDirected : TestM Unit := do
  let (lits, g) := randomLits { state := 0xD1CE } 3000
  let (hitHays, _) := randomHays g 16 12 4
  let hays := hitHays ++ #[b "", b "a", b "e", b "xyz zzz", b "d"]
  directedSet "plain" (lits.map litB) lits hays
  directedSet "concat" (mixConcat lits) lits hays
  -- Duplicates: the first literal again at the end, and a pair of equal literals in the middle.
  let dups := lits.extract 0 1500 ++ #[b "abab", b "abab", b "ba", b "ba"] ++ lits.extract 1500 3000 ++ lits.extract 0 1
  directedSet "duplicates" (dups.map litB) dups hays
  -- A prefix pair, in both priority orders, in front of the random literals.
  let shortFirst := #[b "ab", b "abc"] ++ lits
  let longFirst := #[b "abc", b "ab"] ++ lits
  directedSet "prefix-short-first" (shortFirst.map litB) shortFirst hays
  directedSet "prefix-long-first" (longFirst.map litB) longFirst hays
  directedRanges
  directedShapes
  directedValidation
  directedRolling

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
  injectedLimits
  selection
  wordBoundaryMany
  alternationDirected
  byteBudget
  verifyChecks
  alternationLiterals

end Tests.AutomataPrefilter
