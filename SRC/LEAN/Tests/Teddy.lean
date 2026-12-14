import CODE.Leangrep.AhoCorasick.Packed.Teddy
import Tests.Harness

/-!
Suite `teddy` (PLAN.md P21.16, DECISIONS.md A-77 and A-78): `Teddy.find` and `Teddy.findWith` are
`extern` (`c/leangrep_teddy.c`), so a call from compiled code runs the C, while `findAtSkip`, their
Lean body, called directly runs Lean. The two are compared, for each searcher (`findWith` 0 to 3: the
scalar scan, slim 128-bit, slim 256-bit, fat; and `find`, the choice), as suite `memchr` compares
`memchr` with its body:
- on the generator of session 477's harness (DECISIONS.md PR-68), ported: alphabets with case pairs
  (bytes with the same low nybble), 1 to 64 needles, needles that are prefixes or extensions of earlier
  ones up to 63 IDs apart, haystacks of 0 to 299 bytes with needles planted, six random ranges and every
  span length 0 to 40 from a random start, and ranges past the haystack;
- on a corpus: the five needle sets of `testdata/teddy/needles.txt`, each planted every 1,009 bytes
  into the files of `testdata/regex/` (in name order), every match of a find-iteration.
A searcher the CPU lacks runs the best it has, so on a machine without AVX2 the fat and 256-bit
widths repeat others.
-/
namespace Tests.Teddy
open Leangrep.AhoCorasick.Packed

/-- Each searcher against the body on `[pos, stop)`: the comparisons made and the first mismatch. -/
def compare (rk : RabinKarp) (s : RabinKarp.Skip) (hay : ByteArray) (pos stop : Nat) :
    Nat × Option String :=
  let want := rk.findAtSkip s hay pos stop
  let got := ([0, 1, 2, 3] : List UInt8).map (fun w => (w.toNat, Teddy.findWith w s.teddy rk s hay pos stop))
    ++ [(4, Teddy.find s.teddy rk s hay pos stop)]
  let bad := got.find? fun (_, m) => m != want
  (got.length, bad.map fun (w, m) =>
    s!"searcher {w} [{pos}, {stop}) of {hay.size} bytes: got {repr m}, want {repr want}")

abbrev Gen := StateM Rng

def rn (n : Nat) : Gen Nat := modifyGet fun g => g.below n

def byte : Gen UInt8 := do return (← rn 256).toUInt8

/-- One round of the harness's generator: the needles, then eight haystacks with their ranges. -/
def genRound : Gen (Array ByteArray × Array (ByteArray × Array (Nat × Nat))) := do
  let na := 2 + (← rn 5)
  let mut alpha : Array UInt8 := #[]
  for _ in [0:na] do
    let x ← if (← rn 4) == 0 then byte else
      (do pure (#[0x61, 0x41, 0x62, 0x42, 0x63, 0x43, 0x01, 0xF1] : Array UInt8)[← rn 8]!)
    alpha := alpha.push x
  let pick : Gen UInt8 := do return alpha[← rn na]!
  let n := 1 + (← if (← rn 4) == 0 then rn 64 else rn 12)
  let maxlen := 1 + (← if (← rn 3) == 0 then rn 16 else rn 5)
  let mut bufs : Array ByteArray := #[]
  let mut pats : Array ByteArray := #[]
  for i in [0:n] do
    let len := 1 + (← rn maxlen)
    let again ← rn 4
    if i > 0 && again == 0 then
      -- a prefix or an extension of an earlier needle
      let j ← rn i
      let len := 1 + (← rn 16)
      bufs := bufs.push bufs[j]!
      pats := pats.push (bufs[j]!.extract 0 len)
    else
      let mut b := ByteArray.empty
      for _ in [0:16] do
        b := b.push (← pick)
      bufs := bufs.push b
      pats := pats.push (b.extract 0 len)
  let mut hays := #[]
  for h in [0:8] do
    let hl ← rn (if h < 4 then 50 else 300)
    let mut hay := ByteArray.empty
    for _ in [0:hl] do
      let x ← if (← rn 10) == 0 then byte else pick
      hay := hay.push x
    for _ in [0:(← rn 4)] do
      if hl > 0 then
        let p := pats[← rn n]!
        let at0 ← rn hl
        for q in [0:p.size] do
          if at0 + q < hl then hay := hay.set! (at0 + q) p[q]!
    let mut ranges : Array (Nat × Nat) := #[]
    for _ in [0:6] do
      let start ← rn (hl + 1)
      let stop := start + (← rn (hl - start + 1))
      ranges := ranges.push (start, stop)
    let st ← rn (hl + 1)
    for len in [0:41] do
      if st + len ≤ hl then ranges := ranges.push (st, st + len)
    -- past the haystack: a stop beyond its size or not a scalar, a start past the stop or not a scalar
    ranges := ranges ++ #[(st, hl + 7), (st, 2 ^ 70), (hl + 1, hl), (2 ^ 70, 2 ^ 70)]
    hays := hays.push (hay, ranges)
  return (pats, hays)

/-- The random half: `rounds` rounds of `genRound`. -/
def randomRun (rounds : Nat) : TestM Unit := do
  let mut g : Rng := { state := 0x7EDD75EED }
  let mut n := 0
  let mut sets := 0
  let mut bad : List String := []
  for _ in [0:rounds] do
    let ((pats, hays), g1) := genRound.run g
    g := g1
    match RabinKarp.new pats with
    | none => bad := s!"RabinKarp.new refused {pats.map (·.data)}" :: bad
    | some rk =>
      match RabinKarp.Skip.new rk with
      | none => bad := s!"Skip.new refused {pats.map (·.data)}" :: bad
      | some s =>
        sets := sets + 1
        for (hay, ranges) in hays do
          for (pos, stop) in ranges do
            let (k, e) := compare rk s hay pos stop
            n := n + k
            if let some e := e then bad := s!"{e}; needles {pats.map (·.data)}; hay {hay.data}" :: bad
  check "teddy random: C = Lean body" (bad.isEmpty && n ≥ 2000000)
    s!"{n} comparisons, {sets} needle sets, mismatches: {bad.reverse.take 3}"
  IO.println s!"teddy random: {sets} needle sets, {n} comparisons, {bad.length} mismatches"

def unhex (s : String) : ByteArray :=
  let d (c : Char) : Nat := if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10
  let cs := s.toList.toArray
  (List.range (cs.size / 2)).foldl (fun b i => b.push (d cs[2 * i]! * 16 + d cs[2 * i + 1]!).toUInt8) .empty

/-- The corpus half: each set of `testdata/teddy/needles.txt` planted into `testdata/regex/`. -/
def corpusRun : TestM Unit := do
  let entries ← System.FilePath.readDir "testdata/regex"
  let names := (entries.map (·.fileName)).qsort (· < ·)
  let mut base := ByteArray.empty
  for name in names do
    base := base ++ (← IO.FS.readBinFile s!"testdata/regex/{name}")
  let lines := (← IO.FS.readFile "testdata/teddy/needles.txt").splitOn "\n"
  let mut sets := 0
  for line in lines do
    if line.startsWith "#" || line.isEmpty then continue
    let words := (line.splitOn " ").filter (!·.isEmpty)
    let name := words.head!
    let pats := (words.drop 1).toArray.map unhex
    let some rk := RabinKarp.new pats | do fail s!"teddy corpus {name}" "RabinKarp.new refused"; continue
    let some s := RabinKarp.Skip.new rk | do fail s!"teddy corpus {name}" "Skip.new refused"; continue
    sets := sets + 1
    let mut hay := base
    let mut k := 0
    let mut at0 := 0
    while at0 < hay.size do
      let p := pats[k % pats.size]!
      for q in [0:p.size] do
        if at0 + q < hay.size then hay := hay.set! (at0 + q) p[q]!
      k := k + 1
      at0 := at0 + 1009
    let mut pos := 0
    let mut found := 0
    let mut n := 0
    let mut bad : Option String := none
    for _ in [0:hay.size + 1] do
      let (c, e) := compare rk s hay pos hay.size
      n := n + c
      if e.isSome then
        bad := e
        break
      match rk.findAtSkip s hay pos hay.size with
      | none => break
      | some m =>
        found := found + 1
        pos := m.start + 1
    check s!"teddy corpus {name}: C = Lean body" (bad.isNone && found ≥ k)
      s!"{found} matches (planted {k}), {n} comparisons, mismatch: {bad}"
    IO.println s!"teddy corpus {name}: {pats.size} needles, {hay.size} bytes, {found} matches, {n} comparisons"
  check "teddy corpus: five needle sets" (sets == 5) s!"{sets}"

def run : TestM Unit := do
  randomRun 3000
  corpusRun

end Tests.Teddy
