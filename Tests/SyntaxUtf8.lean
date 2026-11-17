import Tests.Harness
import Leangrep.RegexSyntax.Utf8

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

def run : TestM Unit := do
  codepointsNoSurrogates
  singleCodepointOneSequence
  bmp
  reverse
  docExamples
  property

end Tests.SyntaxUtf8
