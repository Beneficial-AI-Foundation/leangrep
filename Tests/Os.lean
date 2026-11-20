import Leangrep.Os
import Leangrep.Os.IO
import Tests.Harness

/-!
Suite `os` (PLAN.md P11.15a): `Leangrep.Os`, the escape that carries a byte string inside a
`String` (D-008 as amended by A-18, PR-6 part 2a), and the fallback of `Os.IO.argsOs`. Nothing
here is a Rust test: the module ports no Rust file. The properties are the three in its header:

1. `encode (decode b) = b` for every byte string, checked on every one of up to 3 bytes (one
   result for the whole loop: 16,843,009 strings), on 10,000 random ones of up to 64 bytes,
   and on the shapes of 4-byte sequences that three bytes cannot hold;
2. `decode b = String.fromUTF8! b` for valid UTF-8 without U+10FF80 to U+10FFFF;
3. `encode (s ++ t) = encode s ++ encode t`.

`decode` is also checked against a plain model built on `ByteArray.validateUTF8`, since a
`decode` that escaped every byte would pass the first property.

`argsOs` itself reads `/proc/self/cmdline`, which for a test is the driver's own command line,
so only its fallback is tested here; `testdata/diff/later-nonutf8.sh` runs the real thing.
-/
namespace Tests.Os
open Tests
open Leangrep

/-- The byte arrays are equal. -/
def same (a b : ByteArray) : Bool := a.data == b.data

def bytes (l : List UInt8) : ByteArray := ⟨l.toArray⟩

/-- The one-character string of the scalar value `n` (Lean's `\u` takes four digits only). -/
def ch (n : Nat) : String := String.singleton (Char.ofNat n)

/-- The character an escaped byte becomes. -/
def esc (b : UInt8) : Char := Char.ofNat (0x10FF00 + b.toNat)

def escs (l : List UInt8) : String := String.ofList (l.map esc)

def hex (bs : ByteArray) : String :=
  " ".intercalate (bs.toList.map fun b => String.ofList (Nat.toDigits 16 b.toNat))

def checkBytes (name : String) (actual expected : ByteArray) : TestM Unit :=
  check name (same actual expected) s!"expected {hex expected}, got {hex actual}"

/-- `Os.decode`, written the plain way: at each position the longest of 1 to 4 bytes that
`ByteArray.validateUTF8` takes as one character outside U+10FF80 to U+10FFFF is that character,
else the first byte is escaped. -/
partial def model (bs : ByteArray) (i : Nat := 0) (acc : String := "") : String :=
  if i ≥ bs.size then acc else
  let rec try_ (len : Nat) : Option (Char × Nat) :=
    if len > 4 then none else
    let piece := bs.extract i (i + len)
    if piece.size == len && ByteArray.validateUTF8 piece then
      let s := String.fromUTF8! piece
      match s.toList with
      | [c] => if Os.isEscape c then none else some (c, len)
      | _ => try_ (len + 1)
    else try_ (len + 1)
  match try_ 1 with
  | some (c, len) => model bs (i + len) (acc.push c)
  | none => model bs (i + 1) (acc.push (esc bs[i]!))

def roundTrips (bs : ByteArray) : Bool := same (Os.encode (Os.decode bs)) bs

/-- Every byte string of up to 3 bytes: the round trip, and `fromUTF8!` for the valid ones
(none of them can hold a 4-byte scalar value, so none holds U+10FF80 to U+10FFFF). The first
failure of each. -/
def exhaustive : Option String × Option String := Id.run do
  let mut trip : Option String := none
  let mut valid : Option String := none
  let check1 (bs : ByteArray) (trip valid : Option String) : Option String × Option String :=
    let trip := if trip.isNone && !roundTrips bs then some (hex bs) else trip
    let valid := if valid.isNone && ByteArray.validateUTF8 bs && Os.decode bs != String.fromUTF8! bs
      then some (hex bs) else valid
    (trip, valid)
  (trip, valid) := check1 ByteArray.empty trip valid
  for a in [0:256] do
    let b1 := ByteArray.empty.push a.toUInt8
    (trip, valid) := check1 b1 trip valid
    for b in [0:256] do
      let b2 := b1.push b.toUInt8
      (trip, valid) := check1 b2 trip valid
      for c in [0:256] do
        (trip, valid) := check1 (b2.push c.toUInt8) trip valid
  return (trip, valid)

/-- A byte, biased towards the bytes that make UTF-8 interesting. -/
def drawByte (g : Rng) : UInt8 × Rng :=
  let (k, g) := g.below 8
  if k < 2 then let (x, g) := g.below 128; (x.toUInt8, g)
  else if k < 4 then let (x, g) := g.below 128; ((0x80 + x).toUInt8, g)
  else if k < 6 then let (x, g) := g.below 51; ((0xC2 + x).toUInt8, g)     -- C2 to F4
  else if k < 7 then let (x, g) := g.below 64; ((0x80 + x).toUInt8, g)     -- continuation
  else let (x, g) := g.below 3; ((#[0x8F, 0xBF, 0xF4][x]!).toUInt8, g)   -- the edge bytes

def drawBytes (g : Rng) (maxLen : Nat) : ByteArray × Rng := Id.run do
  let (n, g0) := g.below (maxLen + 1)
  let mut g := g0
  let mut out := ByteArray.empty
  for _ in [0:n] do
    let (b, g') := drawByte g
    out := out.push b
    g := g'
  return (out, g)

/-- A string made of escape characters and ordinary ones, whether or not it is a `decode`. -/
def drawString (g : Rng) : String × Rng :=
  let (bs, g) := drawBytes g 12
  let (extra, g) := g.below 3
  let s := Os.decode bs
  (if extra == 0 then s.push (Char.ofNat 0x10FFFF) else if extra == 1 then s.push 'é' else s, g)

def roundTripTests : TestM Unit := do
  let (trip, valid) := exhaustive
  check "encode (decode b) = b, every b up to 3 bytes (16,843,009)" trip.isNone
    s!"first failure: {trip}"
  check "decode b = fromUTF8! b, every valid b up to 3 bytes" valid.isNone
    s!"first failure: {valid}"
  -- Random byte strings, mostly high bytes.
  let mut g : Rng := ⟨110⟩
  let mut badTrip : Option String := none
  let mut badModel : Option String := none
  for _ in [0:10000] do
    let (bs, g') := drawBytes g 64
    g := g'
    if badTrip.isNone && !roundTrips bs then badTrip := some (hex bs)
    if badModel.isNone && Os.decode bs != model bs then badModel := some (hex bs)
  check "encode (decode b) = b, 10,000 random b of up to 64 bytes" badTrip.isNone
    s!"first failure: {badTrip}"
  check "decode b = model b, 10,000 random b of up to 64 bytes" badModel.isNone
    s!"first failure: {badModel}"

/-- The shapes 3 bytes cannot hold: every 4-byte form, valid or not. Each is checked against
the plain model and for the round trip, and the expected text is written out. -/
def fourByteForms : TestM Unit := do
  let cases : List (String × List UInt8 × String) := [
    ("overlong F0 80 80 80", [0xF0, 0x80, 0x80, 0x80], escs [0xF0, 0x80, 0x80, 0x80]),
    ("overlong F0 8F BF BF", [0xF0, 0x8F, 0xBF, 0xBF], escs [0xF0, 0x8F, 0xBF, 0xBF]),
    ("above U+10FFFF F4 90 80 80", [0xF4, 0x90, 0x80, 0x80], escs [0xF4, 0x90, 0x80, 0x80]),
    ("lead F5", [0xF5, 0x80, 0x80, 0x80], escs [0xF5, 0x80, 0x80, 0x80]),
    ("lead F8", [0xF8, 0x88, 0x80, 0x80], escs [0xF8, 0x88, 0x80, 0x80]),
    ("truncated F0 9F 98", [0xF0, 0x9F, 0x98], escs [0xF0, 0x9F, 0x98]),
    ("truncated F0 9F", [0xF0, 0x9F], escs [0xF0, 0x9F]),
    ("truncated F4 8F BF", [0xF4, 0x8F, 0xBF], escs [0xF4, 0x8F, 0xBF]),
    ("truncated then ASCII F0 9F 61", [0xF0, 0x9F, 0x61], escs [0xF0, 0x9F] ++ "a"),
    ("valid astral U+1F600", [0xF0, 0x9F, 0x98, 0x80], ((ch 0x1F600))),
    ("valid astral, then invalid", [0xF0, 0x9F, 0x98, 0x80, 0xFF], ((ch 0x1F600)) ++ escs [0xFF]),
    ("invalid, then valid astral", [0xFF, 0xF0, 0x9F, 0x98, 0x80], escs [0xFF] ++ ((ch 0x1F600))),
    ("U+10FF00, the lowest escape base (valid)", [0xF4, 0x8F, 0xBC, 0x80], ((ch 0x10FF00))),
    ("U+10FF7F, the highest unescaped (valid)", [0xF4, 0x8F, 0xBD, 0xBF], ((ch 0x10FF7F))),
    ("U+10FF80, the lowest escaped scalar", [0xF4, 0x8F, 0xBE, 0x80], escs [0xF4, 0x8F, 0xBE, 0x80]),
    ("U+10FFFF, the highest scalar", [0xF4, 0x8F, 0xBF, 0xBF], escs [0xF4, 0x8F, 0xBF, 0xBF]),
    ("surrogate ED A0 80", [0xED, 0xA0, 0x80], escs [0xED, 0xA0, 0x80]),
    ("U+D7FF, just below the surrogates", [0xED, 0x9F, 0xBF], ((ch 0xD7FF))),
    ("U+E000, just above them", [0xEE, 0x80, 0x80], ((ch 0xE000))),
    ("overlong C0 80", [0xC0, 0x80], escs [0xC0, 0x80]),
    ("lone continuation byte", [0x80], escs [0x80]),
    ("lone FF", [0xFF], escs [0xFF]),
    ("a\\xffb", [0x61, 0xFF, 0x62], "a" ++ escs [0xFF] ++ "b")]
  for (name, l, expected) in cases do
    let bs := bytes l
    checkEq s!"decode {name}" (Os.decode bs) expected
    checkEq s!"model {name}" (model bs) expected
    check s!"round trip {name}" (roundTrips bs) (hex bs)

/-- Every scalar value, on its own: itself, unless it is U+10FF80 to U+10FFFF. And each of
those 128 as its 4 bytes. -/
def scalarValues : TestM Unit := do
  let mut bad : Option Nat := none
  let mut escapedBad : Option Nat := none
  for n in [0:0x110000] do
    if 0xD800 ≤ n && n < 0xE000 then continue
    let c := Char.ofNat n
    let bs := (String.singleton c).toUTF8
    if 0x10FF80 ≤ n then
      if escapedBad.isNone && Os.decode bs != escs bs.toList then escapedBad := some n
    else
      if bad.isNone && Os.decode bs != String.singleton c then bad := some n
    if bad.isNone && escapedBad.isNone && !roundTrips bs then bad := some n
  check "every scalar value below U+10FF80 decodes to itself" bad.isNone s!"first failure: {bad}"
  check "each of U+10FF80 to U+10FFFF decodes to its 4 bytes, escaped" escapedBad.isNone
    s!"first failure: {escapedBad}"
  -- ... and an escape character encodes to its one byte, an ordinary one to its UTF-8.
  checkBytes "encode U+10FF80" (Os.encode ((ch 0x10FF80))) (bytes [0x80])
  checkBytes "encode U+10FFFF" (Os.encode ((ch 0x10FFFF))) (bytes [0xFF])
  checkBytes "encode U+10FF7F (not an escape)" (Os.encode ((ch 0x10FF7F))) (bytes [0xF4, 0x8F, 0xBD, 0xBF])
  checkBytes "encode é" (Os.encode "é") (bytes [0xC3, 0xA9])
  checkBytes "encode empty" (Os.encode "") ByteArray.empty

/-- `decode b = String.fromUTF8! b` for valid UTF-8 without the 128 code points. -/
def validNames : TestM Unit := do
  for s in ["", "a", "foo.txt", "dir/sub/file", "é", "日本語/ファイル", "😀", ((ch 0xFFFD)), ((ch 0xFFFF)),
      ((ch 0x10FF7F)), ((ch 0x10FF00)), ("a" ++ (ch 0x10000) ++ "b")] do
    checkEq s!"valid name {repr s}" (Os.decode s.toUTF8) s
  -- A valid string through `decode` and `encode` is its own UTF-8.
  checkBytes "valid name encode" (Os.encode (Os.decode "日本語".toUTF8)) "日本語".toUTF8

/-- `encode` over `++`, for strings that hold escapes and strings that do not. -/
def concat : TestM Unit := do
  let mut g : Rng := ⟨4242⟩
  let mut bad : Option String := none
  for _ in [0:5000] do
    let (s, g1) := drawString g
    let (t, g2) := drawString g1
    g := g2
    if bad.isNone && !same (Os.encode (s ++ t)) (Os.encode s ++ Os.encode t) then
      bad := some s!"{repr s} ++ {repr t}"
  check "encode (s ++ t) = encode s ++ encode t, 5,000 random pairs" bad.isNone s!"{bad}"
  -- `decode` is not the same over `++` where a split cuts a scalar value, which is why joins
  -- are made on OS strings (`/` and `++`) and never on bytes.
  checkBytes "encode over ++ by hand" (Os.encode (("a" ++ (ch 0x10FFFF)) ++ "/b")) (bytes [0x61, 0xFF, 0x2F, 0x62])
  checkEq "decode of a cut scalar" (Os.decode (bytes [0xC3]) ++ Os.decode (bytes [0xA9]))
    (escs [0xC3, 0xA9])
  checkEq "decode of the whole scalar" (Os.decode (bytes [0xC3, 0xA9])) "é"

/-- `OsStr::to_str`. -/
def toStr : TestM Unit := do
  checkEq "toStr? ascii" (Os.toStr? "abc") (some "abc")
  checkEq "toStr? é" (Os.toStr? "é") (some "é")
  checkEq "toStr? empty" (Os.toStr? "") (some "")
  -- A byte that is not UTF-8, as it arrives (`a\xff`).
  checkEq "toStr? a\\xff" (Os.toStr? (Os.decode (bytes [0x61, 0xFF]))) none
  checkEq "toStr? lone continuation" (Os.toStr? (Os.decode (bytes [0x80]))) none
  checkEq "toStr? overlong" (Os.toStr? (Os.decode (bytes [0xC0, 0x80]))) none
  checkEq "toStr? surrogate" (Os.toStr? (Os.decode (bytes [0xED, 0xA0, 0x80]))) none
  -- The text of a valid argument with U+10FFFF in it is that one character: the value that
  -- arrives is four escape characters, and `toStr?` is not the identity on it.
  let arrived := Os.decode (bytes [0x61, 0xF4, 0x8F, 0xBF, 0xBF, 0x62])
  checkEq "arrived U+10FFFF is four escapes" arrived ("a" ++ escs [0xF4, 0x8F, 0xBF, 0xBF] ++ "b")
  checkEq "toStr? of arrived U+10FFFF" (Os.toStr? arrived) (some ("a" ++ (ch 0x10FFFF) ++ "b"))
  -- A raw U+10FFFF in a `String` is the byte FF, which is not UTF-8.
  checkEq "toStr? of a raw U+10FFFF" (Os.toStr? ("a" ++ (ch 0x10FFFF) ++ "b")) none
  checkEq "toStr? valid UTF-8 in an escape of its own" (Os.toStr? (escs [0xC3, 0xA9])) (some "é")

/-- `argsOs`'s fallback: `/proc/self/cmdline` is the driver's, with another number of arguments
(1,000 here, and the driver never has so many), so the list `main` got is decoded. -/
def argsFallback : TestM Unit := do
  let argv := List.replicate 1000 "x"
  checkEq "argsOs fallback, count differs" (← Os.IO.argsOs argv) argv
  let argv := ["é", ((ch 0xFFFD)), ("a" ++ (ch 0x10FFFF)), ""] ++ List.replicate 1000 "y"
  let got ← Os.IO.argsOs argv
  checkEq "argsOs fallback decodes each element"
    (got.take 4) ["é", ((ch 0xFFFD)), "a" ++ escs [0xF4, 0x8F, 0xBF, 0xBF], ""]
  checkEq "argsOs fallback keeps the count" got.length argv.length

def run : TestM Unit := do
  roundTripTests
  fourByteForms
  scalarValues
  validNames
  concat
  toStr
  argsFallback

end Tests.Os
