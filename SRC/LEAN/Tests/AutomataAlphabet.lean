import CODE.Leangrep.RegexAutomata.Util.Alphabet
import Tests.Harness

/-!
Suite `automata-alphabet` (PLAN.md P15.1): the six tests of
`regex-automata-0.4.15/src/util/alphabet.rs`, `ByteSet` against an `Array Bool` model,
`ByteClasses` and `ByteSet` through `writeTo` and `fromBytes`, and the `Debug` form of
`ByteClasses`. The expected `Debug` strings were printed by the reference (session 83, a
throwaway program printing `NFA::new(p).byte_classes()` for the same class boundaries).
-/
namespace Tests.AutomataAlphabet
open Leangrep.RegexAutomata.Util.Alphabet (ByteClasses ByteClassSet ByteSet)
open Leangrep.RegexAutomata.Util.Wire (DeserializeError SerializeError)

abbrev U := Leangrep.RegexAutomata.Util.Alphabet.Unit

def u8 (c : Char) : U := .u8 c.toUInt8
def b8 (n : Nat) : U := .u8 n.toUInt8
def eoi (n : Nat) : U := .eoi n.toUInt16
def byte (c : Char) : UInt8 := c.toUInt8

instance : Repr ByteClasses := ⟨fun c _ => c.toDebug⟩

instance [BEq ε] [BEq α] : BEq (Except ε α) where
  beq
    | .ok a, .ok b => a == b
    | .error a, .error b => a == b
    | _, _ => false

instance [Repr ε] [Repr α] : Repr (Except ε α) where
  reprPrec
    | .ok a, _ => "ok " ++ repr a
    | .error e, _ => "error " ++ repr e

def setRanges (rs : List (UInt8 × UInt8)) : ByteClassSet :=
  rs.foldl (fun s (a, b) => s.setRange a b) ByteClassSet.empty

def byteClassesTest : TestM Unit := do
  let classes := (setRanges [(byte 'a', byte 'z')]).byteClasses
  for (b, c) in [(0, 0), (1, 0), (2, 0), ('a'.toNat - 1, 0), ('a'.toNat, 1), ('m'.toNat, 1),
      ('z'.toNat, 1), ('z'.toNat + 1, 2), (254, 2), (255, 2)] do
    checkEq s!"byte_classes a-z get {b}" (classes.get b.toUInt8) c.toUInt8
  let classes := (setRanges [(0, 2), (4, 6)]).byteClasses
  for (b, c) in [(0, 0), (1, 0), (2, 0), (3, 1), (4, 2), (5, 2), (6, 2), (7, 3), (255, 3)] do
    checkEq s!"byte_classes 0-2,4-6 get {b}" (classes.get b.toUInt8) c.toUInt8

def fullByteClasses : TestM Unit := do
  let set := (List.range 256).foldl (fun s b => s.setRange b.toUInt8 b.toUInt8) ByteClassSet.empty
  checkEq "full_byte_classes" set.byteClasses.alphabetLen 257

def typical : ByteClasses :=
  (setRanges [(byte 'b', byte 'd'), (byte 'g', byte 'm'), (byte 'z', byte 'z')]).byteClasses

def elementsTypical : TestM Unit := do
  let classes := typical
  checkEq "elements_typical alphabet_len" classes.alphabetLen 8
  let e := classes.elements (b8 0)
  checkEq "elements_typical 0 len" e.size 98
  checkEq "elements_typical 0 first" e[0]! (b8 0)
  checkEq "elements_typical 0 last" e[97]! (u8 'a')
  checkEq "elements_typical 1" (classes.elements (b8 1)) #[u8 'b', u8 'c', u8 'd']
  checkEq "elements_typical 2" (classes.elements (b8 2)) #[u8 'e', u8 'f']
  checkEq "elements_typical 3" (classes.elements (b8 3)) ("ghijklm".toList.toArray.map u8)
  let e := classes.elements (b8 4)
  checkEq "elements_typical 4 len" e.size 12
  checkEq "elements_typical 4 first" e[0]! (u8 'n')
  checkEq "elements_typical 4 last" e[11]! (u8 'y')
  checkEq "elements_typical 5" (classes.elements (b8 5)) #[u8 'z']
  let e := classes.elements (b8 6)
  checkEq "elements_typical 6 len" e.size 133
  checkEq "elements_typical 6 first" e[0]! (b8 0x7B)
  checkEq "elements_typical 6 last" e[132]! (b8 0xFF)
  checkEq "elements_typical eoi" (classes.elements (eoi 7)) #[eoi 256]

def elementsSingletons : TestM Unit := do
  let classes := ByteClasses.singletons
  checkEq "elements_singletons alphabet_len" classes.alphabetLen 257
  checkEq "elements_singletons a" (classes.elements (u8 'a')) #[u8 'a']
  checkEq "elements_singletons eoi" (classes.elements (eoi 5)) #[eoi 256]

def elementsEmpty : TestM Unit := do
  let classes := ByteClasses.empty
  checkEq "elements_empty alphabet_len" classes.alphabetLen 2
  let e := classes.elements (b8 0)
  checkEq "elements_empty 0 len" e.size 256
  checkEq "elements_empty 0 first" e[0]! (b8 0)
  checkEq "elements_empty 0 last" e[255]! (b8 0xFF)
  checkEq "elements_empty eoi" (classes.elements (eoi 1)) #[eoi 256]

def representatives : TestM Unit := do
  let classes := typical
  let all := #[b8 0, u8 'b', u8 'e', u8 'g', u8 'n', u8 'z', b8 0x7B]
  let r (s : Nat) (e : Option Nat) := classes.representatives s e
  checkEq "representatives .." (r 0 none) (all.push (eoi 7))
  checkEq "representatives ..0" (r 0 (some 0)) #[]
  checkEq "representatives 1..1" (r 1 (some 1)) #[]
  checkEq "representatives 255..255" (r 255 (some 255)) #[]
  checkEq "representatives (Excluded(255), Unbounded)" (r 256 none) #[eoi 7]
  checkEq "representatives ..=255" (r 0 (some 256)) all
  checkEq "representatives b..=d" (r 'b'.toNat (some ('d'.toNat + 1))) #[u8 'b']
  checkEq "representatives a..=d" (r 'a'.toNat (some ('d'.toNat + 1))) #[u8 'a', u8 'b']
  checkEq "representatives b..=e" (r 'b'.toNat (some ('e'.toNat + 1))) #[u8 'b', u8 'e']
  checkEq "representatives A..=Z" (r 'A'.toNat (some ('Z'.toNat + 1))) #[u8 'A']
  checkEq "representatives A..=z" (r 'A'.toNat (some ('z'.toNat + 1)))
    #[u8 'A', u8 'b', u8 'e', u8 'g', u8 'n', u8 'z']
  checkEq "representatives z.." (r 'z'.toNat none) #[u8 'z', b8 0x7B, eoi 7]
  checkEq "representatives z..=0xFF" (r 'z'.toNat (some 256)) #[u8 'z', b8 0x7B]

/-- The maximal runs of `true` in `model`, as inclusive ranges. -/
def modelRuns (model : Array Bool) : Array (UInt8 × UInt8) := Id.run do
  let mut out := #[]
  let mut start : Option Nat := none
  for b in [0:257] do
    let on := b < 256 && model[b]!
    match start, on with
    | none, true => start := some b
    | some s, false => out := out.push (s.toUInt8, (b - 1).toUInt8); start := none
    | _, _ => pure ()
  return out

/-- 500 sequences of `add` and `remove` against an `Array Bool` model. Bytes are drawn from
a random window, so that runs form and break. -/
def byteSetModel : TestM Unit := do
  let mut g : Rng := {}
  let mut seen := 0
  for i in [0:500] do
    let (len, g1) := g.below 60; g := g1
    let (lo, g1) := g.below 256; g := g1
    let (width, g1) := g.below 40; g := g1
    let mut set := ByteSet.empty
    let mut model := Array.replicate 256 false
    for _ in [0:len] do
      let (op, g1) := g.below 3; g := g1
      let (d, g1) := g.below (width + 1); g := g1
      let b := (lo + d) % 256
      if op == 0 then set := set.remove b.toUInt8; model := model.set! b false
      else set := set.add b.toUInt8; model := model.set! b true
    let members := (Array.range 256).filter (model[·]!) |>.map (·.toUInt8)
    check s!"byteset {i} contains" ((List.range 256).all fun b => set.contains b.toUInt8 == model[b]!)
    checkEq s!"byteset {i} iter" set.iter members
    checkEq s!"byteset {i} iter_ranges" set.iterRanges (modelRuns model)
    checkEq s!"byteset {i} is_empty" set.isEmpty members.isEmpty
    let (s, g1) := g.below 256; g := g1
    let (e, g1) := g.below 256; g := g1
    let (s, e) := (min s e, max s e)
    checkEq s!"byteset {i} contains_range {s} {e}" (set.containsRange s.toUInt8 e.toUInt8)
      ((List.range' s (e + 1 - s)).all (model[·]!))
    if !members.isEmpty then seen := seen + 1
  check "byteset model: most sets non-empty" (seen > 400) s!"{seen}"

/-- `ByteSet` through bytes: what Rust writes, and Rust's reader, which reads both buckets
at the same offset (D-024). -/
def byteSetWire : TestM Unit := do
  let set := ((ByteSet.empty.add 1).add 0x81).add 0xFF
  match set.writeTo (ByteArray.mk (Array.replicate 40 0xAA)) 3 with
  | .error e => fail "byteset write_to" (toString e)
  | .ok (buf, n) =>
    checkEq "byteset write_to count" n 32
    checkEq "byteset write_to bytes" (buf.extract 3 35).data
      (#[2] ++ Array.replicate 15 0 ++ #[2] ++ Array.replicate 14 0 ++ #[0x80])
    checkEq "byteset write_to leaves the rest" (buf.extract 0 3 ++ buf.extract 35 40).data
      (Array.replicate 8 0xAA)
    match ByteSet.fromBytes buf 3 with
    | .error e => fail "byteset from_bytes" (toString e)
    | .ok (back, n) =>
      checkEq "byteset from_bytes count" n 32
      -- The high bucket is read from the low bucket's offset: {1, 0x81} instead of
      -- {1, 0x81, 0xFF}.
      checkEq "byteset from_bytes high half = low half" back.iter #[1, 0x81]
  let high := (List.range' 0x80 128).foldl (fun s b => s.add b.toUInt8) ByteSet.empty
  match high.writeTo (ByteArray.mk (Array.replicate 32 0)) 0 with
  | .error e => fail "byteset write_to high" (toString e)
  | .ok (buf, _) =>
    checkEq "byteset 0x80..=0xFF forgotten on a round trip"
      ((ByteSet.fromBytes buf 0).map (·.1.isEmpty)) (.ok true)
  checkEq "byteset from_bytes too short" ((ByteSet.fromBytes (ByteArray.mk (Array.replicate 40 0)) 9).map (·.2))
    (.error (.bufferTooSmall "byte set"))
  checkEq "byteset from_bytes too short text"
    (toString (DeserializeError.bufferTooSmall "byte set")) "buffer is too small to read byte set"
  checkEq "byteset write_to too short" ((set.writeTo (ByteArray.mk (Array.replicate 31 0)) 0).map (·.2))
    (.error (.bufferTooSmall "byte set"))
  checkEq "byteset write_to too short text" (toString (SerializeError.bufferTooSmall "byte set"))
    "destination buffer is too small to write byte set"

/-- `ByteClasses` through bytes, for 20 generated maps; and the reader's errors. -/
def byteClassesWire : TestM Unit := do
  let mut g : Rng := ⟨77⟩
  for i in [0:20] do
    let (n, g1) := g.below 12; g := g1
    let mut set := ByteClassSet.empty
    for _ in [0:n] do
      let (a, g1) := g.below 256; g := g1
      let (w, g1) := g.below 30; g := g1
      set := set.setRange a.toUInt8 (min 255 (a + w)).toUInt8
    let classes := set.byteClasses
    match classes.writeTo (ByteArray.mk (Array.replicate 270 0)) 7 with
    | .error e => fail s!"byte classes {i} write_to" (toString e)
    | .ok (buf, nw) =>
      checkEq s!"byte classes {i} write_to count" nw 256
      checkEq s!"byte classes {i} round trip" (ByteClasses.fromBytes buf 7) (.ok (classes, 256))
  let bad := (ByteClasses.empty.set 0 5).classes
  checkEq "byte classes class >= alphabet len" (ByteClasses.fromBytes bad 0)
    (.error (.generic "found equivalence class greater than alphabet len"))
  checkEq "byte classes too short" (ByteClasses.fromBytes ByteClasses.singletons.classes 1)
    (.error (.bufferTooSmall "byte class map"))
  checkEq "byte classes write_to too short"
    ((ByteClasses.singletons.writeTo (ByteArray.mk (Array.replicate 256 0)) 1).map (·.2))
    (.error (.bufferTooSmall "byte class map"))

/-- `Debug` of `ByteClasses`, as the reference prints it. -/
def debugForms : TestM Unit := do
  checkEq "debug singletons" ByteClasses.singletons.toDebug "ByteClasses({singletons})"
  checkEq "debug a-z" (setRanges [(byte 'a', byte 'z')]).byteClasses.toDebug
    "ByteClasses(0 => [\\x00-`], 1 => [a-z], 2 => [{-\\xFF], 3 => [EOI])"
  checkEq "debug 0-2,4-6" (setRanges [(0, 2), (4, 6)]).byteClasses.toDebug
    "ByteClasses(0 => [\\x00-\\x02], 1 => [\\x03], 2 => [\\x04-\\x06], 3 => [\\x07-\\xFF], 4 => [EOI])"
  checkEq "debug space-tilde" (setRanges [(byte ' ', byte '~')]).byteClasses.toDebug
    "ByteClasses(0 => [\\x00-\\x1F], 1 => [' '-~], 2 => [\\x7F-\\xFF], 3 => [EOI])"
  checkEq "debug C3 BF" (setRanges [(0xC3, 0xC3), (0xBF, 0xBF)]).byteClasses.toDebug
    "ByteClasses(0 => [\\x00-\\xBE], 1 => [\\xBF], 2 => [\\xC0-\\xC2], 3 => [\\xC3], 4 => [\\xC4-\\xFF], 5 => [EOI])"

/-- The small methods of `Unit` and `ByteClasses`. -/
def smallMethods : TestM Unit := do
  checkEq "unit as_u8" ((u8 'a').asU8, (eoi 3).asU8) (some (byte 'a'), none)
  checkEq "unit as_eoi" ((u8 'a').asEoi, (eoi 3).asEoi) (none, some 3)
  checkEq "unit as_usize" ((u8 'a').asUsize, (eoi 256).asUsize) (97, 256)
  checkEq "unit is_byte" ((u8 'a').isByte (byte 'a'), (u8 'a').isByte 0, (eoi 97).isByte 97)
    (true, false, false)
  checkEq "unit is_word_byte" ((u8 '_').isWordByte, (u8 '-').isWordByte, (eoi 95).isWordByte)
    (true, false, false)
  checkEq "unit order" (compare (b8 255) (eoi 0), compare (b8 1) (b8 2)) (.lt, .lt)
  checkEq "unit debug" ((u8 ' ').toDebug, (b8 0xAB).toDebug, (eoi 1).toDebug) ("' '", "\\xAB", "EOI")
  checkEq "stride2" ([ByteClasses.empty, typical, ByteClasses.singletons].map (·.stride2)) [1, 3, 9]
  checkEq "is_singleton" (ByteClasses.singletons.isSingleton, typical.isSingleton) (true, false)
  checkEq "eoi" typical.eoi (eoi 7)
  checkEq "get_by_unit" (typical.getByUnit (u8 'h'), typical.getByUnit (eoi 7)) (3, 7)
  checkEq "iter" typical.iter ((Array.range 7).map b8 |>.push (eoi 7))
  checkEq "element_ranges" (typical.elementRanges (b8 3), typical.elementRanges (eoi 7))
    (#[(u8 'g', u8 'm')], #[(eoi 256, eoi 256)])
  let split := ByteClasses.empty.set 5 1
  checkEq "element_ranges, two runs" (split.elementRanges (b8 0)) #[(b8 0, b8 4), (b8 6, b8 255)]
  checkEq "add_set" ((ByteClassSet.empty.addSet (((ByteSet.empty.add 3).add 4).add 9)).byteClasses.toDebug)
    (setRanges [(3, 4), (9, 9)]).byteClasses.toDebug

/-- PLAN.md P18.5b (run first): the statements of `LeangrepProofs/RegexAutomata/Util/Alphabet.lean`, in
the form they are printed in. `ByteSet` is four machine words since P18.5b; until then it was one
`Nat` of 256 bits, which `toNat` gives. Each operation is compared with the operation it was on that
number, written out here: `add` (`|||` with `1 <<< b`), `remove` (minus `1 <<< b` when the bit is
set), `contains` (`testBit`), `isEmpty` (`== 0`), and `ofNat`, `==` and the bound on `toNat`. -/
def byteSetWords : TestM Unit := do
  let mut g : Rng := ⟨185⟩
  let mut ops := 0
  let mut bad := 0
  let mut first := ""
  let mut seenWords : Array Bool := Array.replicate 4 false
  let mut sets : Array ByteSet := #[ByteSet.empty]
  for _ in [0:400] do
    let (len, g1) := g.below 40; g := g1
    let (lo, g1) := g.below 256; g := g1
    let (width, g1) := g.below 256; g := g1
    let mut set := ByteSet.empty
    let mut n : Nat := 0
    for _ in [0:len] do
      let (op, g1) := g.below 3; g := g1
      let (d, g1) := g.below (width + 1); g := g1
      let b := ((lo + d) % 256).toUInt8
      let (set', n') :=
        if op == 0 then (set.remove b, if n.testBit b.toNat then n - (1 <<< b.toNat) else n)
        else (set.add b, n ||| (1 <<< b.toNat))
      ops := ops + 1
      seenWords := seenWords.set! (b.toNat / 64) true
      let ok := set'.toNat == n' && set'.toNat < 2 ^ 256 && set'.isEmpty == (n' == 0)
        && (List.range 256).all (fun c => set'.contains c.toUInt8 == n'.testBit c)
        && ByteSet.ofNat set'.toNat == set'
      if !ok then
        bad := bad + 1
        if first == "" then first := s!"op {op} byte {b} on {n}: toNat {set'.toNat}, expected {n'}"
      set := set'
      n := n'
    sets := sets.push set
  IO.println s!"  [P18.5b] ByteSet in words against the Nat it was: {ops} operations, {bad} differences"
  check "byteset words: every operation is the Nat one" (bad == 0) first
  check s!"byteset words: at least 5000 operations ({ops})" (ops ≥ 5000)
  check "byteset words: every word was written" (seenWords.all id) s!"{seenWords}"
  checkEq "byteset words: empty is 0" ByteSet.empty.toNat 0
  -- `ofNat` keeps the bits below 256 (`toNat_ofNat`), also of a number that has higher ones.
  let mut ofBad := 0
  for i in [0:300] do
    let (a, g1) := g.next; g := g1
    let (b, g1) := g.next; g := g1
    let (c, g1) := g.next; g := g1
    let (d, g1) := g.next; g := g1
    let (e, g1) := g.next; g := g1
    let n := a.toNat ||| (b.toNat <<< 64) ||| (c.toNat <<< 128) ||| (d.toNat <<< 192) |||
      (if i % 3 == 0 then e.toNat <<< 256 else 0)
    if (ByteSet.ofNat n).toNat != n % 2 ^ 256 then ofBad := ofBad + 1
  checkEq "byteset words: (ofNat n).toNat = n % 2^256, 300 numbers" ofBad 0
  -- `==` is equality of the numbers (`toNat_inj`): every pair of the sets built above.
  let mut eqBad := 0
  let mut eqTrue := 0
  for a in sets do
    for b in sets do
      if (a == b) != (a.toNat == b.toNat) then eqBad := eqBad + 1
      if a == b then eqTrue := eqTrue + 1
  checkEq s!"byteset words: == is == of toNat, {sets.size * sets.size} pairs" eqBad 0
  check s!"byteset words: equal pairs seen ({eqTrue})" (eqTrue ≥ sets.size)

def run : TestM Unit := do
  byteClassesTest
  fullByteClasses
  elementsTypical
  elementsSingletons
  elementsEmpty
  representatives
  byteSetModel
  byteSetWords
  byteSetWire
  byteClassesWire
  debugForms
  smallMethods

end Tests.AutomataAlphabet
