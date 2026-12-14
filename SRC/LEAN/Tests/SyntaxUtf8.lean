import Tests.Harness
import CODE.Leangrep.RegexSyntax.Hir
import CODE.Leangrep.RegexSyntax.Utf8

/-!
`syntax-utf8`: the tests of `regex-syntax-0.8.11/src/utf8.rs` and its doc example, plus a
property check: for a scalar range, a scalar's UTF-8 encoding matches exactly one produced
sequence when the scalar is in the range, and none otherwise.
-/
namespace Tests.SyntaxUtf8

open Leangrep.RegexSyntax.Utf8

def rutf8 (s e : UInt8) : Utf8Range := Utf8Range.new s e

def seqs (start «end» : Nat) : Array Utf8Sequence :=
  (Utf8Sequences.new (Char.ofNat start) (Char.ofNat «end»)).toArray

def encodeSurrogate (cp : Nat) : ByteArray :=
  ⟨#[(cp >>> 12 &&& 0x0F).toUInt8 ||| 0xE0, (cp >>> 6 &&& 0x3F).toUInt8 ||| 0x80,
     (cp &&& 0x3F).toUInt8 ||| 0x80]⟩

def neverAcceptsSurrogateCodepoints (start «end» : Nat) : TestM Unit := do
  let ss := seqs start «end»
  let bad := (List.range' 0xD800 0x800).filter fun cp =>
    ss.any (·.matches (encodeSurrogate cp))
  check s!"codepoints_no_surrogates {start}-{«end»}" bad.isEmpty s!"matches {bad.take 3}"

def codepointsNoSurrogates : TestM Unit := do
  neverAcceptsSurrogateCodepoints 0 0xFFFF
  neverAcceptsSurrogateCodepoints 0 0x10FFFF
  neverAcceptsSurrogateCodepoints 0 0x10FFFE
  neverAcceptsSurrogateCodepoints 0x80 0x10FFFF
  neverAcceptsSurrogateCodepoints 0xD7FF 0xE000

def singleCodepointOneSequence : TestM Unit := do
  let bad := (List.range 0x110000).filter fun i =>
    (i < 0xD800 || i ≥ 0xE000) && (seqs i i).size != 1
  check "single_codepoint_one_sequence" bad.isEmpty s!"fails for {bad.take 3}"

def bmp : TestM Unit :=
  checkEq "bmp" (seqs 0 0xFFFF) #[
    .one (rutf8 0x0 0x7F),
    .two (rutf8 0xC2 0xDF) (rutf8 0x80 0xBF),
    .three (rutf8 0xE0 0xE0) (rutf8 0xA0 0xBF) (rutf8 0x80 0xBF),
    .three (rutf8 0xE1 0xEC) (rutf8 0x80 0xBF) (rutf8 0x80 0xBF),
    .three (rutf8 0xED 0xED) (rutf8 0x80 0x9F) (rutf8 0x80 0xBF),
    .three (rutf8 0xEE 0xEF) (rutf8 0x80 0xBF) (rutf8 0x80 0xBF)]

def reverse : TestM Unit := do
  let a := rutf8 0xA 0xB; let b := rutf8 0xB 0xC; let c := rutf8 0xC 0xD; let d := rutf8 0xD 0xE
  checkEq "reverse one" (Utf8Sequence.one a).reverse.asSlice #[a]
  checkEq "reverse two" (Utf8Sequence.two a b).reverse.asSlice #[b, a]
  checkEq "reverse three" (Utf8Sequence.three a b c).reverse.asSlice #[c, b, a]
  checkEq "reverse four" (Utf8Sequence.four a b c d).reverse.asSlice #[d, c, b, a]

/-- The doc example on `Utf8Sequences`, and the module doc's tables printed by `Debug`. -/
def docExamples : TestM Unit := do
  let ss := seqs 0 0xFFFF
  let m (bs : List UInt8) := ss.any (·.matches ⟨bs.toArray⟩)
  check "doc a" (m [0x61])
  check "doc snowman" (m [0xE2, 0x98, 0x83])
  check "doc outside BMP" (!m [0xF0, 0x90, 0x8D, 0x88])
  check "doc surrogate" (!m [0xED, 0xA0, 0x80])
  check "doc invalid" (!m [0xFF, 0xFF])
  checkEq "doc Cyrillic" ((seqs 0x400 0x52F).map toString)
    #["[D0-D3][80-BF]", "[D4][80-AF]"]
  checkEq "doc all of Unicode" ((seqs 0 0x10FFFF).map toString)
    #["[0-7F]", "[C2-DF][80-BF]", "[E0][A0-BF][80-BF]", "[E1-EC][80-BF][80-BF]",
      "[ED][80-9F][80-BF]", "[EE-EF][80-BF][80-BF]", "[F0][90-BF][80-BF][80-BF]",
      "[F1-F3][80-BF][80-BF][80-BF]", "[F4][80-8F][80-BF][80-BF]"]

/-- Scalar values where the encoding changes: lengths, continuation-byte carries, the
surrogates, the ends. -/
def boundaries : List Nat :=
  [0, 1, 0x7E, 0x7F, 0x80, 0x81, 0xBF, 0xC0, 0x7FF, 0x800, 0xFFF, 0x1000, 0xD7FF, 0xE000,
   0xFFFD, 0xFFFF, 0x10000, 0x3FFFF, 0x40000, 0xFFFFF, 0x100000, 0x10FFFE, 0x10FFFF]

def isScalar (n : Nat) : Bool := n < 0xD800 || (0xE000 ≤ n && n ≤ 0x10FFFF)

/-- For `[lo, hi]`, probe scalars at and around the ends, every boundary, and `extra`. -/
def checkRange (lo hi : Nat) (extra : List Nat) : TestM Unit := do
  let ss := seqs lo hi
  let probes := (boundaries ++ extra ++ [lo, lo + 1, hi, hi + 1] ++ [lo - 1, hi - 1]).filter isScalar
  let bad := probes.filter fun cp =>
    let enc : ByteArray := ⟨(String.utf8EncodeChar (Char.ofNat cp)).toArray⟩
    let n := (ss.filter fun s => s.len == enc.size && s.matches enc).size
    n != (if lo ≤ cp && cp ≤ hi then 1 else 0)
  check s!"property [{lo}, {hi}]" bad.isEmpty s!"wrong for {bad.take 3}"

def property : TestM Unit := do
  let mut n := 0
  for lo in boundaries do
    for hi in boundaries do
      if lo ≤ hi && isScalar lo && isScalar hi then
        checkRange lo hi []; n := n + 1
  let mut g : Rng := {}
  for _ in [0:200] do
    let (a, g1) := g.below 0x110000; let (b, g2) := g1.below 0x110000
    let (c, g3) := g2.below 0x110000; let (d, g4) := g3.below 0x110000
    g := g4
    let fix (x : Nat) := if isScalar x then x else 0xE000
    let lo := fix (min a b); let hi := fix (max a b)
    if lo ≤ hi then checkRange lo hi [c, d]; n := n + 1
  check "property range count" (n ≥ 200) s!"only {n} ranges"

/-! ### The statements of PLAN.md P13.16 (UTF-8 sequences), run

`LeangrepProofs/RegexSyntax/Utf8.lean` states `toArray_accepts_iff`, `toArray_ordered`,
`classSequences_ordered` and `byte_covered`. They are run here in the form they are printed in:
`enc`, `classSequences`, `Accepts`, `Step` and `Ordered` below are the printed definitions with
`∃` over a bounded list as `List.any` and `∀ j < k` as `List.all`. The right side of
`toArray_accepts_iff` is `∃ c, lo ≤ c ∧ c ≤ hi ∧ b = enc c`; a byte string is `enc c` for at most
one `c`, which `decodeExact` finds (it is checked on every scalar value that `decodeExact (enc c) =
some c`, and for each decoded `c` that `enc c = b`), so the `∃` is `decodeExact b` in the range. -/

section P1316
open Leangrep.RegexSyntax.Hir

def enc (c : Char) : ByteArray := ⟨(String.utf8EncodeChar c).toArray⟩

/-- The sequence accepts exactly these bytes (`Utf8Sequence.matches` alone tests a prefix). -/
def accepts (s : Utf8Sequence) (b : ByteArray) : Bool := s.len == b.size && s.matches b

/-- The scalar value whose encoding `b` is, if any. -/
def decodeExact (b : ByteArray) : Option Char :=
  match String.fromUTF8? b with
  | some s => match s.toList with | [c] => some c | _ => none
  | none => none

def step (p t : Utf8Sequence) : Bool :=
  (List.range (min p.len t.len)).any fun k =>
    (List.range k).all (fun j => p.asSlice[j]! == t.asSlice[j]!) &&
      p.asSlice[k]!.end < t.asSlice[k]!.start

def ordered (ss : Array Utf8Sequence) : Bool :=
  (List.range (ss.size - 1)).all fun i => step ss[i]! ss[i + 1]!

def classSequences (rs : Array ClassUnicodeRange) : Array Utf8Sequence :=
  rs.foldl (init := #[]) fun acc r => acc ++ (Utf8Sequences.new r.start r.end).toArray

def validU (rs : Array ClassUnicodeRange) : Bool := rs.all fun r => r.start ≤ r.end
def sortedU (rs : Array ClassUnicodeRange) : Bool :=
  validU rs && (List.range (rs.size - 1)).all fun k => rs[k]!.end < rs[k + 1]!.start

def hex (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

/-- Bytes to try on a sequence: every combination of the low end, the high end and the middle of
each of its ranges. -/
def corners (s : Utf8Sequence) : List ByteArray :=
  let per := s.asSlice.toList.map fun r =>
    [r.start, r.end, ((r.start.toNat + r.end.toNat) / 2).toUInt8].eraseDups
  (per.foldr (fun opts acc => opts.flatMap fun b => acc.map (b :: ·)) [[]]).map fun bs => ⟨bs.toArray⟩

def sampleVals : Array Nat := #[0, 1, 0x7E, 0x7F, 0x80, 0x81, 0xBF, 0xC0, 0xFF, 0x100, 0x7FE, 0x7FF,
  0x800, 0x801, 0xFFF, 0x1000, 0x1001, 0x103F, 0x1040, 0x2FBF, 0x2FFE, 0xD7FE, 0xD7FF, 0xE000, 0xE001,
  0xFFFE, 0xFFFF, 0x10000, 0x10001, 0x3FFFF, 0x40000, 0xFFFFF, 0x100000, 0x10FFFE, 0x10FFFF]

/-- `decodeExact` and `enc` agree on every scalar value. -/
def decodeIsEnc : TestM Unit := do
  let bad := (List.range 0x110000).filter fun n =>
    n.isValidChar && (decodeExact (enc (Char.ofNat n)) != some (Char.ofNat n))
  check "decodeExact (enc c) = some c, every scalar value" bad.isEmpty s!"fails for {bad.take 3}"

structure Counter where
  name : String
  held : Nat := 0
  bad : Nat := 0
  first : String := ""

def Counter.add (t : Counter) (hyp : Bool) (concl : Bool) (msg : Unit → String) : Counter :=
  if !hyp then t
  else if concl then { t with held := t.held + 1 }
  else { t with held := t.held + 1, bad := t.bad + 1, first := if t.first == "" then msg () else t.first }

def report (t : Counter) (expectFailures : Bool := false) : TestM Unit := do
  let note := if expectFailures then " (failures expected: this checks that the statement is false)" else ""
  IO.println s!"  [P13.16] {t.name}: {t.held} runs, {t.bad} failures{note}"
  if expectFailures then check t.name (t.bad > 0) "no counterexample found"
  else check t.name (t.bad == 0 && t.held > 0) s!"{t.bad} failures; first: {t.first}"

/-- `toArray_accepts_iff`, `toArray_ordered`, `byte_covered` on one range at a time. -/
def printedOneRange : TestM Unit := do
  let mut accIff : Counter := { name := "toArray_accepts_iff" }
  let mut accCorner : Counter := { name := "toArray_accepts_iff (corner bytes of every sequence)" }
  let mut ord : Counter := { name := "toArray_ordered" }
  let mut cov : Counter := { name := "byte_covered" }
  let mut decodeOk : Counter := { name := "decodeExact b = some c implies b = enc c" }
  let mut g : Rng := {}
  let mut pairs : Array (Nat × Nat) := #[]
  for a in sampleVals do for b in sampleVals do pairs := pairs.push (a, b)   -- includes lo > hi
  for _ in [0:1500] do
    let (a, g1) := g.below 0x110000
    let (b, g2) := g1.below 0x110000
    g := g2
    if a.isValidChar && b.isValidChar then pairs := pairs.push (min a b, max a b)
  let mut probes : Array Char := #[]
  for v in sampleVals do
    for d in [0, 1, 2, 63, 64] do
      if (v + d).isValidChar then probes := probes.push (Char.ofNat (v + d))
      if v ≥ d && (v - d).isValidChar then probes := probes.push (Char.ofNat (v - d))
  for (lo, hi) in pairs do
    if lo.isValidChar && hi.isValidChar then
      let (cl, ch) := (Char.ofNat lo, Char.ofNat hi)
      let ss := (Utf8Sequences.new cl ch).toArray
      let msg := fun (_ : Unit) => s!"[{hex lo},{hex hi}] -> {ss.toList.map toString}"
      ord := ord.add true (ordered ss) msg
      let (r1, g1) := g.below (hi - lo + 1)
      let (r2, g2) := g1.below (hi - lo + 1)
      g := g2
      let inside := if lo ≤ hi then [lo + r1, lo + r2].filter (·.isValidChar) |>.map Char.ofNat else []
      for c in probes.toList ++ inside do
        let b := enc c
        -- the two sides of `toArray_accepts_iff`, for the bytes `b` and for four variations of it
        let cut := b.extract 0 (b.size - 1)
        let bad := cut.push (b[b.size - 1]! ^^^ 0x40)
        for bytes in [b, b.push 0x41, b.push 0x80, cut, bad] do
          let lhs := ss.any (accepts · bytes)
          let rhs := match decodeExact bytes with
            | some d => cl ≤ d && d ≤ ch && enc d == bytes
            | none => false
          accIff := accIff.add true (lhs == rhs) fun _ => s!"{msg ()} bytes={bytes.toList.map (hex ·.toNat)}"
          match decodeExact bytes with
          | some d => decodeOk := decodeOk.add true (enc d == bytes) fun _ => s!"{bytes.toList}"
          | none => pure ()
        -- `byte_covered`: the hypotheses `lo ≤ c`, `c ≤ hi`, and every byte of `enc c`
        for x in b.toList do
          cov := cov.add (cl ≤ c && c ≤ ch) (ss.any fun s => s.asSlice.any fun r => r.start ≤ x && x ≤ r.end)
            fun _ => s!"{msg ()} c={hex c.toNat} b={x}"
      for s in ss do
        for bytes in corners s do
          let rhs := match decodeExact bytes with | some d => cl ≤ d && d ≤ ch && enc d == bytes | none => false
          accCorner := accCorner.add true ((ss.any (accepts · bytes)) == rhs && ss.any (accepts · bytes))
            fun _ => s!"{msg ()} bytes={bytes.toList.map (hex ·.toNat)}"
  for t in [accIff, accCorner, ord, cov, decodeOk] do report t

/-- `classSequences_ordered`, on classes of every shape: the hypothesis `SortedU` is tested, and the
failures of the other shapes are counted as the PLAN.md text says (the statement is not about them). -/
def printedClasses : TestM Unit := do
  let mut canon : Counter := { name := "classSequences_ordered (canonical classes)" }
  let mut adj : Counter := { name := "classSequences_ordered (sorted, adjacent ranges)" }
  let mut neg : Counter := { name := "classSequences_ordered (negations of canonical classes)" }
  let mut negGap : Counter :=
    { name := "classSequences_ordered (negations with a D7FF|E000 pair, sorted not canonical)" }
  let mut unsorted : Counter :=
    { name := "classSequences_ordered (hypothesis SortedU refused: unsorted or overlapping)" }
  let mut g : Rng := {}
  for _ in [0:6000] do
    let (n, g0) := g.below 5
    let (plant, g0) := g0.below 4
    g := g0
    let mut raw : Array ClassUnicodeRange := #[]
    for _ in [0:n] do
      let (i, g1) := g.below sampleVals.size
      let (j, g2) := g1.below sampleVals.size
      g := g2
      raw := raw.push (ClassUnicodeRange.new (Char.ofNat sampleVals[i]!) (Char.ofNat sampleVals[j]!))
    -- a quarter of the classes hold a range ending at U+D7FF and one starting at U+E000
    if plant == 0 then
      raw := (raw.push (.new (Char.ofNat 0xD7FE) (Char.ofNat 0xD7FF))).push
        (.new (Char.ofNat 0xE000) (Char.ofNat 0xE001))
    let a : IntervalSet ClassUnicodeRange := IntervalSet.new raw
    let split := a.ranges.foldl (init := #[]) fun out r =>
      if r.start < r.end && r.start.toNat != 0xD7FF then
        (out.push ⟨r.start, r.start⟩).push ⟨Char.ofNat (r.start.toNat + 1), r.end⟩ else out.push r
    let gap := (List.range (a.ranges.size - 1)).any fun k =>
      a.ranges[k]!.end.toNat == 0xD7FF && a.ranges[k + 1]!.start.toNat == 0xE000
    let m := fun (rs : Array ClassUnicodeRange) (_ : Unit) =>
      toString (rs.map fun r => (hex r.start.toNat, hex r.end.toNat))
    canon := canon.add (sortedU a.ranges) (ordered (classSequences a.ranges)) (m a.ranges)
    adj := adj.add (sortedU split) (ordered (classSequences split)) (m split)
    neg := neg.add (sortedU a.negate.ranges) (ordered (classSequences a.negate.ranges)) (m a.negate.ranges)
    negGap := negGap.add (sortedU a.negate.ranges && gap) (ordered (classSequences a.negate.ranges))
      (m a.negate.ranges)
    -- not covered by the statement: the hypothesis is refused, and the conclusion does fail
    unsorted := unsorted.add (!sortedU raw) (!ordered (classSequences raw)) (m raw)
  for t in [canon, adj, neg, negGap] do report t
  -- the refused shapes: some of them must fail, which is why the hypothesis is there
  IO.println s!"  [P13.16] {unsorted.name}: {unsorted.held} classes, {unsorted.bad} of them are ordered"
  check unsorted.name (unsorted.held > 0 && unsorted.bad < unsorted.held)
    "every unsorted class was ordered anyway: the hypothesis would not be needed"

/-! #### Run first for the tasks that follow P13.16 (UTF-8 sequences)

The statements the tasks after P13.16 print about `next` (its termination weight, which is the
port's `ScalarRange.weight` and `stackWeight` since P13.41, the shape of what it yields, the first
and last sequence of a range) are run here before they are proved. -/

/-- The sequence is single bytes, then one range, then `[80-BF]`s: what `next` yields. -/
def shape (s : Utf8Sequence) : Bool :=
  let rs := s.asSlice
  (List.range rs.size).any fun k =>
    (List.range k).all (fun j => rs[j]!.start == rs[j]!.end) &&
      (List.range rs.size).all (fun j => k ≥ j || (rs[j]!.start == 0x80 && rs[j]!.end == 0xBF)) &&
      rs[k]!.start ≤ rs[k]!.end

/-- The first text of PLAN.md P13.16 gave every empty range weight 1; that fails for an empty range
`split` still splits (both children are empty too, weight 2 against 1). -/
def rangeWeightFirstText (r : ScalarRange) : Nat :=
  if r.start ≤ r.end then 4 * (r.end.toNat - r.start.toNat + 1) - 1 else 1

def weightValues : Array Nat := sampleVals ++ #[0xD7FD, 0xD800, 0xDA00, 0xDFFF, 0xF000, 0x3F, 0x40, 0xFFF, 0x1000, 0x3FFFF, 0x40000,
  0x20FFFF, 0x110000]

def weightAndShape : TestM Unit := do
  let mut w1 : Counter := { name := "weight: split children weigh less than r" }
  let mut w3 : Counter := { name := "weight: length-split children weigh less than r" }
  let mut w4 : Counter := { name := "weight: continuation-split children weigh less than r" }
  let mut w0 : Counter := { name := "weight of the first text (1 for every empty range): split children weigh less" }
  let mut wn : Counter := { name := "weight: next yields a stack that weighs less" }
  let mut sh : Counter := { name := "shape of every yielded sequence" }
  let mut fl : Counter := { name := "first and last sequence of a range accept enc lo and enc hi" }
  let mut g : Rng := {}
  for _ in [0:12000] do
    let (i, g1) := g.below weightValues.size
    let (j, g2) := g1.below weightValues.size
    g := g2
    let r : ScalarRange := ⟨weightValues[i]!.toUInt32, weightValues[j]!.toUInt32⟩
    let msg := fun (_ : Unit) => s!"[{hex r.start.toNat},{hex r.end.toNat}]"
    match r.split with
    | some (r1, r2) =>
      w1 := w1.add true (r1.weight + r2.weight < r.weight) msg
      w0 := w0.add true (rangeWeightFirstText r1 + rangeWeightFirstText r2 < rangeWeightFirstText r) msg
    | none => pure ()
    if r.isValid && r.split.isNone then
      match (List.range' 1 (MAX_UTF8_BYTES - 1)).find? (fun i =>
          let max := maxScalarValue i
          r.start ≤ max && max < r.end) with
      | some i =>
        let max := maxScalarValue i
        w3 := w3.add true ((⟨max + 1, r.end⟩ : ScalarRange).weight + (⟨r.start, max⟩ : ScalarRange).weight < r.weight) msg
      | none =>
        match Utf8Sequences.splitContinuation r with
        | some (p, n) => w4 := w4.add true (p.weight + n.weight < r.weight) msg
        | none => pure ()
  -- `next` on stacks of one to three ranges, valid chars as ends (a larger `u32` makes `encode` panic)
  for _ in [0:4000] do
    let (n, g0) := g.below 3
    g := g0
    let mut st : Array ScalarRange := #[]
    for _ in [0:n + 1] do
      let (i, g1) := g.below sampleVals.size
      let (j, g2) := g1.below sampleVals.size
      g := g2
      st := st.push ⟨sampleVals[i]!.toUInt32, sampleVals[j]!.toUInt32⟩
    let it : Utf8Sequences := ⟨st⟩
    match it.next with
    | some (s, it') =>
      wn := wn.add true (stackWeight it'.rangeStack < stackWeight it.rangeStack)
        fun _ => s!"{st.map fun r => (hex r.start.toNat, hex r.end.toNat)}"
      sh := sh.add true (shape s) fun _ => toString s
    | none => pure ()   -- every range of the stack was empty, or held surrogates only
  for (lo, hi) in sampleVals.toList.flatMap fun a => sampleVals.toList.filterMap fun b =>
      if a ≤ b && a.isValidChar && b.isValidChar then some (a, b) else none do
    let ss := (Utf8Sequences.new (Char.ofNat lo) (Char.ofNat hi)).toArray
    fl := fl.add true (ss.size > 0 && accepts ss[0]! (enc (Char.ofNat lo)) &&
      accepts ss.back! (enc (Char.ofNat hi))) fun _ => s!"[{hex lo},{hex hi}] {ss.toList.map toString}"
    for s in ss do sh := sh.add true (shape s) fun _ => toString s
  for t in [w1, w3, w4, wn, sh, fl] do report t
  report w0 (expectFailures := true)

/-! #### Run first for PLAN.md P18.5a: `toArrayFast` and the three pieces it is written with

The statements of `LeangrepProofs/RegexSyntax/Utf8.lean` (P18.5a), in the form they are printed in:
`find_lengthBoundary`, `contSplit_eq`, `encodeRange_eq` and `toArrayFast_eq`. -/

/-- `encodeRange_eq` is run where its right side does not panic: two scalar values of one encoded
length of 2 to 4 bytes. Elsewhere `fromEncodedRange` panics ("invalid encoded length"), which this
driver counts as a failure, and `encodeRange` is that very expression there; the theorem covers it. -/
def sameLength (a b : Nat) : Bool :=
  a.isValidChar && b.isValidChar && a > 0x7F &&
    (String.utf8EncodeChar (Char.ofNat a)).length == (String.utf8EncodeChar (Char.ofNat b)).length

def toArrayFastChecks : TestM Unit := do
  let mut lb : Counter := { name := "find_lengthBoundary" }
  let mut cs : Counter := { name := "contSplit_eq" }
  let mut er : Counter := { name := "encodeRange_eq (two scalar values of one length of 2 to 4 bytes)" }
  let mut ta : Counter := { name := "toArrayFast_eq (Utf8Sequences.new lo hi)" }
  let mut ts : Counter := { name := "toArrayFast_eq (stacks of one to three ranges)" }
  let mut seqCount := 0
  let mut g : Rng := ⟨1855⟩
  -- every pair of `weightValues` (surrogates and values above U+10FFFF included), then random pairs
  let mut ranges : Array ScalarRange := #[]
  for a in weightValues do for b in weightValues do ranges := ranges.push ⟨a.toUInt32, b.toUInt32⟩
  for _ in [0:20000] do
    let (a, g1) := g.below 0x120000
    let (w, g2) := g1.below 5
    let (d, g3) := g2.below (#[1, 0x40, 0x1000, 0x40000, 0x120000][w]!)
    g := g3
    ranges := ranges.push ⟨a.toUInt32, (a + d).toUInt32⟩
  for r in ranges do
    let msg := fun (_ : Unit) => s!"[{hex r.start.toNat},{hex r.end.toNat}]"
    lb := lb.add true (((List.range' 1 (MAX_UTF8_BYTES - 1)).find? (fun i =>
      let max := maxScalarValue i
      r.start ≤ max && max < r.end)).map maxScalarValue == lengthBoundary r) msg
    cs := cs.add true (contSplit r == Utf8Sequences.splitContinuation r) msg
    -- an `if`, not `Counter.add`'s hypothesis: its conclusion is evaluated either way, and would panic
    if sameLength r.start.toNat r.end.toNat then
      er := er.add true (r.encodeRange == Utf8Sequence.fromEncodedRange r.encode.1 r.encode.2) msg
  -- `toArrayFast` against `toArray`: every pair of `sampleVals` (lo > hi included), random pairs,
  -- and the stacks of `weightAndShape` (valid chars as ends: a larger `u32` makes `encode` panic)
  let mut pairs : Array (Nat × Nat) := #[]
  for a in sampleVals do for b in sampleVals do pairs := pairs.push (a, b)
  for _ in [0:3000] do
    let (a, g1) := g.below 0x110000
    let (b, g2) := g1.below 0x110000
    g := g2
    if a.isValidChar && b.isValidChar then pairs := pairs.push (min a b, max a b)
  for (lo, hi) in pairs do
    let it := Utf8Sequences.new (Char.ofNat lo) (Char.ofNat hi)
    let old := it.toArray
    seqCount := seqCount + old.size
    ta := ta.add true (it.toArrayFast == old) fun _ => s!"[{hex lo},{hex hi}] -> {it.toArrayFast.toList.map toString}"
  for _ in [0:4000] do
    let (n, g0) := g.below 3
    g := g0
    let mut st : Array ScalarRange := #[]
    for _ in [0:n + 1] do
      let (i, g1) := g.below sampleVals.size
      let (j, g2) := g1.below sampleVals.size
      g := g2
      st := st.push ⟨sampleVals[i]!.toUInt32, sampleVals[j]!.toUInt32⟩
    let it : Utf8Sequences := ⟨st⟩
    let old := it.toArray
    seqCount := seqCount + old.size
    ts := ts.add true (it.toArrayFast == old)
      fun _ => s!"{st.map fun r => (hex r.start.toNat, hex r.end.toNat)}"
  for t in [lb, cs, er, ta, ts] do
    IO.println s!"  [P18.5a] {t.name}: {t.held} runs, {t.bad} failures"
    check t.name (t.bad == 0 && t.held > 0) s!"{t.bad} failures; first: {t.first}"
  check s!"toArrayFast: sequences compared ({seqCount}), at least 20000" (seqCount ≥ 20000)
  check s!"encodeRange_eq: ranges in its domain ({er.held}), at least 2000" (er.held ≥ 2000)

end P1316

def run : TestM Unit := do
  codepointsNoSurrogates
  singleCodepointOneSequence
  bmp
  reverse
  docExamples
  property
  decodeIsEnc
  printedOneRange
  printedClasses
  weightAndShape
  toArrayFastChecks

end Tests.SyntaxUtf8
