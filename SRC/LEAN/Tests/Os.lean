import CODE.Leangrep.Os
import CODE.Leangrep.Os.IO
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

P11.15b adds the OS layer's file functions (`Os.IO.readDir`, `openRead`, `metadata`,
`symlinkMetadata`, `realPath`, over the C shim `c/leangrep_os.c`), tested on a temporary
directory that a shell script fills with names the standard library cannot create: `foo\xffbar`,
a directory `d\x80`, a link to it, and a file whose name is U+10FFFF (four escape characters).
Wherever the standard library can do the same on an ordinary name (`ok`), it is the oracle:
`metadata`, `symlinkMetadata`, `realPath` and the names `readDir` lists must agree with it.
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

/-! ### The OS layer's file functions (P11.15b) -/

def nameFoo : String := Os.decode (bytes [0x66, 0x6F, 0x6F, 0xFF, 0x62, 0x61, 0x72])  -- foo\xffbar
def nameD : String := Os.decode (bytes [0x64, 0x80])                                  -- d\x80
def nameAstral : String := Os.decode (bytes [0xF4, 0x8F, 0xBF, 0xBF])                 -- U+10FFFF
/-- A name the fixture does not hold (`m\xff`). -/
def nameMissing : String := Os.decode (bytes [0x6D, 0xFF])

/-- The fixture, made by `/bin/sh` (`printf` octal escapes make the bytes; `sh`'s command
substitution only strips trailing newlines, and none of the names ends in one). -/
def fixtureScript : String := String.intercalate "\n" [
  "set -e",
  "cd \"$1\"",
  "printf 'foo\\n' > \"$(printf 'foo\\377bar')\"",
  "printf 'ok\\n' > ok",
  "mkdir \"$(printf 'd\\200')\"",
  "printf 'inner\\n' > \"$(printf 'd\\200')/in\"",
  "ln -s \"$(printf 'd\\200')\" lnk",
  "printf 'astral\\n' > \"$(printf '\\364\\217\\277\\277')\"",
  "ln -s ok oklink",
  "ln -s nowhere dangling",
  "mkdir big empty",
  "i=0; while [ $i -lt 1000 ]; do : > \"big/a-long-file-name-that-fills-the-buffer-$i\"; i=$((i+1)); done"]

def sh (script dir : String) : IO Unit := do
  let _ ← IO.Process.run { cmd := "/bin/sh", args := #["-c", script, "sh", dir] }

def withFixture (k : String → TestM Unit) : TestM Unit := do
  let dir := (← IO.FS.createTempDir).toString
  try
    sh fixtureScript dir
    k dir
  finally
    -- `removeDirAll` cannot unlink the names that are not UTF-8.
    sh "rm -rf -- \"$1\"" dir

def at_ (dir name : String) : String := dir ++ "/" ++ name

def sortedByName (a : Array (String × IO.FS.FileType)) : Array (String × IO.FS.FileType) :=
  a.qsort fun x y => x.1 < y.1

def failsWith (act : IO α) (p : IO.Error → Bool) : IO Bool := do
  match ← act.toBaseIO with
  | .ok _ => return false
  | .error e => return p e

def isNoEnt : IO.Error → Bool
  | .noFileOrDirectory .. => true
  | _ => false

def isInvalid : IO.Error → Bool
  | .invalidArgument .. => true
  | _ => false

def anyError (_ : IO.Error) : Bool := true

def sameMeta (a b : IO.FS.Metadata) : Bool :=
  a.accessed == b.accessed && a.modified == b.modified && a.byteSize == b.byteSize &&
    a.type == b.type && a.numLinks == b.numLinks

def readAll (h : IO.FS.Handle) : IO String := h.readToEnd

def listing (dir : String) : TestM Unit := do
  let got ← Os.IO.readDir dir
  let expected : Array (String × IO.FS.FileType) := #[
    (nameFoo, .file), ("ok", .file), (nameD, .dir), ("lnk", .symlink), (nameAstral, .file),
    ("oklink", .symlink), ("dangling", .symlink), ("big", .dir), ("empty", .dir)]
  checkEq "readDir lists every name with its type, links not followed"
    (sortedByName got) (sortedByName expected)
  -- The names are the OS strings of the bytes the shell wrote, so `encode` gives them back.
  let names := got.map (·.1)
  check "readDir: foo\\xffbar is listed, escaped" (names.contains nameFoo) s!"{repr names}"
  checkBytes "encode of the listed foo\\xffbar" (Os.encode nameFoo)
    (bytes [0x66, 0x6F, 0x6F, 0xFF, 0x62, 0x61, 0x72])
  checkBytes "encode of the listed d\\x80" (Os.encode nameD) (bytes [0x64, 0x80])
  checkBytes "encode of the listed U+10FFFF name" (Os.encode nameAstral) (bytes [0xF4, 0x8F, 0xBF, 0xBF])
  checkEq "the U+10FFFF name is four escape characters" nameAstral (escs [0xF4, 0x8F, 0xBF, 0xBF])
  checkEq "foo\\xffbar is 3 characters, 1 escape, 3 characters" nameFoo ("foo" ++ escs [0xFF] ++ "bar")
  -- Through the link to a directory whose name is not UTF-8, and through that directory.
  checkEq "readDir through a link to d\\x80" (← Os.IO.readDir (at_ dir "lnk")) #[("in", .file)]
  checkEq "readDir of d\\x80 itself" (← Os.IO.readDir (at_ dir nameD)) #[("in", .file)]
  checkEq "readDir of an empty directory" (← Os.IO.readDir (at_ dir "empty")) #[]
  -- 1,000 names of 40 bytes each: more than the C buffer's first 4,096 bytes.
  let big ← Os.IO.readDir (at_ dir "big")
  let wanted := (List.range 1000).map fun i => s!"a-long-file-name-that-fills-the-buffer-{i}"
  checkEq "readDir of a directory of 1,000 files: the names"
    (big.toList.map (·.1) |>.toArray.qsort (· < ·)) (wanted.toArray.qsort (· < ·))
  check "readDir of a directory of 1,000 files: all are files" (big.all (·.2 == .file)) ""
  -- The standard library as the oracle, on the names it can read: the same set, and the type
  -- `readDir` gives is the one `lstat` gives (`symlinkMetadata`).
  let std ← System.FilePath.readDir dir
  let stdNames := (std.map (·.fileName)).filter (fun n => !n.any fun c => c.toNat == 0xFFFD || Os.isEscape c)
  checkEq "readDir agrees with the standard library on the names it reads"
    (names.filter (fun n => !n.any Os.isEscape) |>.qsort (· < ·)) (stdNames.qsort (· < ·))
  for (n, t) in got do
    if !n.any Os.isEscape then
      let md ← (at_ dir n : System.FilePath).symlinkMetadata
      check s!"readDir's type of {n} is lstat's" (md.type == t) s!"{repr t} {repr md.type}"
  -- Errors: a name that is not there (with and without escapes), a file, a NUL.
  check "readDir of a missing directory is no such file or directory"
    (← failsWith (Os.IO.readDir (at_ dir "missing")) isNoEnt) ""
  check "readDir of a missing directory with an escaped name"
    (← failsWith (Os.IO.readDir (at_ dir nameMissing)) isNoEnt) ""
  check "readDir of a file is an error" (← failsWith (Os.IO.readDir (at_ dir "ok")) anyError) ""
  check "readDir of a path with a NUL is invalid, not cut short"
    (← failsWith (Os.IO.readDir (at_ dir "big\x00x")) isInvalid) ""

def opening (dir : String) : TestM Unit := do
  checkEq "openRead foo\\xffbar" (← readAll (← Os.IO.openRead (at_ dir nameFoo))) "foo\n"
  checkEq "openRead ok (an ordinary name: the standard library)" (← readAll (← Os.IO.openRead (at_ dir "ok"))) "ok\n"
  checkEq "openReadShim ok (the shim on an ordinary name)" (← readAll (← Os.IO.openReadShim (at_ dir "ok"))) "ok\n"
  checkEq "openRead the file named U+10FFFF" (← readAll (← Os.IO.openRead (at_ dir nameAstral))) "astral\n"
  checkEq "openRead through a directory that is not UTF-8" (← readAll (← Os.IO.openRead (at_ (at_ dir nameD) "in"))) "inner\n"
  checkEq "openRead through a link to it" (← readAll (← Os.IO.openRead (at_ (at_ dir "lnk") "in"))) "inner\n"
  checkEq "openRead through a link to a file" (← readAll (← Os.IO.openRead (at_ dir "oklink"))) "ok\n"
  -- Every listed file opens, and holds its own name's text.
  let mut allOpen := true
  for (n, t) in ← Os.IO.readDir dir do
    if t == .file then
      match ← (Os.IO.openRead (at_ dir n)).toBaseIO with
      | .ok h => if (← readAll h).isEmpty then allOpen := false
      | .error _ => allOpen := false
  check "every file readDir lists opens" allOpen ""
  -- The handle is an ordinary one: `read` in pieces, then the end of the file.
  let h ← Os.IO.openRead (at_ dir nameFoo)
  let a ← h.read 2
  let b ← h.read 100
  let c ← h.read 100
  checkEq "the handle reads in pieces" (a.size, b.size, c.size) (2, 2, 0)
  -- The shim's descriptor is closed: the descriptors this process holds are the same after
  -- 200 opens as before (counted in `/proc/self/fd`, so the limit on descriptors, which is
  -- large on some systems, does not matter). Every listing of it holds the descriptor of its own
  -- `opendir`, so both counts include one.
  -- (`readDirEntries`, not `readDir`: the entry of the listing's own descriptor is gone by the
  -- time an unknown `d_type` would be `lstat`ed, and that is an error of that entry alone.)
  let before := (← Os.IO.readDirEntries "/proc/self/fd").size
  for _ in [0:200] do
    let _ ← Os.IO.openReadShim (at_ dir nameFoo)
  let after := (← Os.IO.readDirEntries "/proc/self/fd").size
  checkEq "200 opens through the shim leave no descriptor open" after before
  -- A directory opens (as it does for Rust's `File::open`) and fails on the first read, by the
  -- shim and by the standard library alike.
  for p in [at_ dir "empty", at_ dir nameD] do
    check s!"reading an opened directory is an error ({repr p})"
      (← failsWith (do let h ← Os.IO.openRead p; let _ ← h.read 10) anyError) ""
  -- Errors.
  check "openRead of a missing file (ordinary name)" (← failsWith (Os.IO.openRead (at_ dir "missing")) isNoEnt) ""
  check "openRead of a missing file (escaped name)"
    (← failsWith (Os.IO.openRead (at_ dir nameMissing)) isNoEnt) ""
  check "openRead of a missing file in a directory that is not UTF-8"
    (← failsWith (Os.IO.openRead (at_ (at_ dir nameD) "missing")) isNoEnt) ""
  check "openRead of a path with a NUL is invalid, not cut short"
    (← failsWith (Os.IO.openRead (at_ dir "ok\x00x")) isInvalid) ""
  check "openReadShim of a path with a NUL" (← failsWith (Os.IO.openReadShim (at_ dir "ok\x00x")) isInvalid) ""

def metadataTests (dir : String) : TestM Unit := do
  -- The standard library as the oracle on ordinary names, field by field.
  for n in ["ok", "oklink", "big", "empty", "lnk"] do
    let p := at_ dir n
    check s!"metadata {n} = std metadata" (sameMeta (← Os.IO.metadata p) (← (p : System.FilePath).metadata)) ""
  for n in ["ok", "oklink", "big", "empty", "dangling", "lnk"] do
    let p := at_ dir n
    check s!"symlinkMetadata {n} = std symlinkMetadata"
      (sameMeta (← Os.IO.symlinkMetadata p) (← (p : System.FilePath).symlinkMetadata)) ""
  -- The names that are not UTF-8.
  let foo ← Os.IO.metadata (at_ dir nameFoo)
  checkEq "metadata foo\\xffbar: a file of 4 bytes" (foo.type, foo.byteSize, foo.numLinks) (.file, (4 : UInt64), (1 : UInt64))
  let d ← Os.IO.metadata (at_ dir nameD)
  checkEq "metadata d\\x80: a directory" d.type .dir
  checkEq "metadata of the file named U+10FFFF: a file of 7 bytes"
    ((← Os.IO.metadata (at_ dir nameAstral)).type, (← Os.IO.metadata (at_ dir nameAstral)).byteSize) (.file, (7 : UInt64))
  checkEq "metadata through the link to d\\x80 is a directory" (← Os.IO.metadata (at_ dir "lnk")).type .dir
  checkEq "symlinkMetadata of the link to d\\x80 is a symlink" (← Os.IO.symlinkMetadata (at_ dir "lnk")).type .symlink
  checkEq "symlinkMetadata of d\\x80 is a directory" (← Os.IO.symlinkMetadata (at_ dir nameD)).type .dir
  checkEq "symlinkMetadata of foo\\xffbar is a file" (← Os.IO.symlinkMetadata (at_ dir nameFoo)).type .file
  checkEq "metadata of a link to a file is a file" (← Os.IO.metadata (at_ dir "oklink")).type .file
  checkEq "symlinkMetadata of a link to a file is a symlink" (← Os.IO.symlinkMetadata (at_ dir "oklink")).type .symlink
  checkEq "symlinkMetadata of a dangling link is a symlink" (← Os.IO.symlinkMetadata (at_ dir "dangling")).type .symlink
  checkEq "metadata of a file in d\\x80 (through the link)" (← Os.IO.metadata (at_ (at_ dir "lnk") "in")).byteSize (6 : UInt64)
  -- A link is 2 bytes long ("ok" is its target) when it is not followed.
  checkEq "symlinkMetadata byteSize of oklink is its target's length" (← Os.IO.symlinkMetadata (at_ dir "oklink")).byteSize (2 : UInt64)
  -- Times are the file's own: two stats of one file agree, and a file made just now is recent.
  let t1 := (← Os.IO.metadata (at_ dir nameFoo)).modified
  let t2 := (← Os.IO.metadata (at_ dir nameFoo)).modified
  check "modified is stable" (t1 == t2) ""
  check "modified is after 2020" (t1.sec > 1577836800) s!"{repr t1}"
  -- Errors.
  check "metadata of a dangling link is no such file or directory"
    (← failsWith (Os.IO.metadata (at_ dir "dangling")) isNoEnt) ""
  check "metadata of a missing name (escaped)"
    (← failsWith (Os.IO.metadata (at_ dir nameMissing)) isNoEnt) ""
  check "symlinkMetadata of a missing name" (← failsWith (Os.IO.symlinkMetadata (at_ dir "missing")) isNoEnt) ""
  check "metadata of a path with a NUL" (← failsWith (Os.IO.metadata (at_ dir "ok\x00x")) isInvalid) ""
  check "symlinkMetadata of a path with a NUL" (← failsWith (Os.IO.symlinkMetadata (at_ dir "ok\x00x")) isInvalid) ""

def realPathTests (dir : String) : TestM Unit := do
  let root := (← IO.FS.realPath dir).toString
  -- (not `lnk`: the standard library gives its target's name with U+FFFD.)
  for n in ["ok", "oklink", "big"] do
    let p := at_ dir n
    checkEq s!"realPath {n} = std realPath" (← Os.IO.realPath p) (← IO.FS.realPath p).toString
  checkEq "realPath of the link to d\\x80 is d\\x80" (← Os.IO.realPath (at_ dir "lnk")) (at_ root nameD)
  checkEq "realPath through the link to d\\x80" (← Os.IO.realPath (at_ (at_ dir "lnk") "in")) (at_ (at_ root nameD) "in")
  checkEq "realPath of foo\\xffbar" (← Os.IO.realPath (at_ dir nameFoo)) (at_ root nameFoo)
  checkEq "realPath of the file named U+10FFFF" (← Os.IO.realPath (at_ dir nameAstral)) (at_ root nameAstral)
  checkEq "realPath of oklink is ok" (← Os.IO.realPath (at_ dir "oklink")) (at_ root "ok")
  checkEq "realPath with .. and ." (← Os.IO.realPath (at_ (at_ (at_ dir nameD) "..") "./ok")) (at_ root "ok")
  checkBytes "encode of a realPath through d\\x80" (Os.encode (← Os.IO.realPath (at_ dir "lnk")))
    ((Os.encode root) ++ bytes [0x2F, 0x64, 0x80])
  check "realPath of a dangling link" (← failsWith (Os.IO.realPath (at_ dir "dangling")) isNoEnt) ""
  check "realPath of a missing name (escaped)"
    (← failsWith (Os.IO.realPath (at_ dir nameMissing)) isNoEnt) ""
  check "realPath of a path with a NUL" (← failsWith (Os.IO.realPath (at_ dir "ok\x00x")) isInvalid) ""

/-- `Path::is_dir`: true for a directory and for a link to one, whatever the name; false for a
file, a dangling link, a missing name and the empty path. -/
def isDirTests (dir : String) : TestM Unit := do
  for (n, expected) in [(nameD, true), ("lnk", true), ("big", true), ("empty", true),
      ("ok", false), (nameFoo, false), (nameAstral, false), ("oklink", false),
      ("dangling", false), ("missing", false), ("", false)] do
    let p := if n.isEmpty then "" else at_ dir n
    checkEq s!"isDir {repr n}" (← Os.IO.isDir p) expected
  checkEq "isDir through the link to d\\x80" (← Os.IO.isDir (at_ (at_ dir "lnk") "in")) false
  checkEq "isDir of a path with a NUL" (← Os.IO.isDir (at_ dir "big\x00x")) false
  checkEq "isDir of a missing name (escaped)" (← Os.IO.isDir (at_ dir nameMissing)) false

def osLayer : TestM Unit := do
  withFixture fun dir => do
    listing dir
    opening dir
    metadataTests dir
    realPathTests dir
    isDirTests dir

/-! ### Environment variables as OS strings (P11.15c) -/

/-- An environment block: the entries, each ended by a NUL. -/
def environ (entries : List ByteArray) : ByteArray :=
  entries.foldl (fun acc e => acc ++ e ++ bytes [0]) .empty

/-- `Os.environLookup`: the first entry of the name, its value as an OS string, `=` required, the
name matched whole, and a last entry that has no NUL. -/
def environLookupTests : TestM Unit := do
  let n := "RIPGREP_CONFIG_PATH"
  let e := fun (s : String) => s.toUTF8
  let env := environ [e "A=1", e "RIPGREP_CONFIG_PATHX=nope", e "RIPGREP_CONFIG_PATH",
    e "XRIPGREP_CONFIG_PATH=nope", e "B=", bytes ([0x52, 0x49, 0x50, 0x47, 0x52, 0x45, 0x50]),
    e (n ++ "=a") ++ bytes [0xFF, 0x62], e (n ++ "=second")]
  checkEq "environLookup: the first entry of the name, bytes escaped" (Os.environLookup env n)
    (some ("a" ++ escs [0xFF] ++ "b"))
  checkEq "environLookup: an empty value is some empty" (Os.environLookup env "B") (some "")
  checkEq "environLookup: a name with no entry" (Os.environLookup env "C") none
  checkEq "environLookup: a name that is only a prefix" (Os.environLookup env "RIPGREP_CONFIG") none
  checkEq "environLookup: an entry with no `=`" (Os.environLookup (environ [e "NOEQ"]) "NOEQ") none
  checkEq "environLookup: an entry that is the name and `=` only"
    (Os.environLookup (environ [e "X="]) "X") (some "")
  checkEq "environLookup: last entry without a NUL" (Os.environLookup (e "A=1\x00B=22") "B") (some "22")
  checkEq "environLookup: an empty block" (Os.environLookup .empty "A") none
  checkEq "environLookup: empty entries between NULs" (Os.environLookup (e "\x00\x00A=3\x00") "A") (some "3")
  -- A value holding U+10FFFF as UTF-8 is four escapes (an OS string), as `decode` makes it.
  checkEq "environLookup: valid U+10FFFF is four escapes"
    (Os.environLookup (environ [e "P=" ++ bytes [0xF4, 0x8F, 0xBF, 0xBF]]) "P")
    (some (escs [0xF4, 0x8F, 0xBF, 0xBF]))
  -- `=` inside the value belongs to the value; a later duplicate is not seen.
  checkEq "environLookup: `=` in the value" (Os.environLookup (environ [e "K=a=b"]) "K") (some "a=b")
  checkEq "environLookup: a duplicate gives the first"
    (Os.environLookup (environ [e "K=1", e "K=2"]) "K") (some "1")

/-- `getEnvOs` reads `/proc/self/environ`, which for a test is the driver's own environment:
ASCII values agree with `IO.getEnv`, and an unset name is `none`. -/
def getEnvOsTests : TestM Unit := do
  for name in ["PATH", "HOME", "LEANGREP_SURELY_UNSET_VARIABLE", "PWD"] do
    let os : Option String ← Os.IO.getEnvOs name
    match ← IO.getEnv name with
    | none => checkEq s!"getEnvOs {name} (unset)" os (none : Option String)
    | some s =>
      -- A value that is not ASCII could differ in U+FFFD; the ones here are paths of this machine.
      if s.all (fun (c : Char) => c.toNat < 128) then checkEq s!"getEnvOs {name} = IO.getEnv" os (some s)
      else check s!"getEnvOs {name} is set" os.isSome ""

/-! ### Names read from directories (P11.15d) -/

/-- The order of two byte strings, written out: the first byte that differs, else the shorter
first (`OsStr`'s `Ord`). -/
def byteOrder (a b : ByteArray) : Ordering := Id.run do
  for i in [0:min a.size b.size] do
    if a[i]! != b[i]! then return compare a[i]! b[i]!
  return compare a.size b.size

/-- `Os.cmp` is the order of the bytes, not `String`'s order. The pairs are the ones where the two
differ: the escape of 0x80 is above `é` as a character and below it as a byte (0x80 < 0xC3). -/
def cmpTests : TestM Unit := do
  let e80 := escs [0x80]
  let pairs : List (String × String × Ordering) := [
    ("x" ++ e80, "xé", .lt), ("xé", "x" ++ e80, .gt),
    -- U+10FFFF is F4 8F BF BF: below the byte 0xFF, above 0xF0 alone (a prefix of F0 9F 98 80).
    (escs [0xF4, 0x8F, 0xBF, 0xBF], escs [0xFF], .lt), (escs [0xFF], escs [0xF4, 0x8F, 0xBF, 0xBF], .gt),
    (escs [0xF0], "😀", .lt), ("😀", escs [0xF0], .gt), (escs [0xF1], "😀", .gt),
    (escs [0xF0], escs [0xF0, 0x9F], .lt), (escs [0xFF], "z", .gt), ("z", escs [0xFF], .lt),
    (e80, "\x7f", .gt), (e80, "", .gt), ("", e80, .lt), (e80 ++ "a", e80, .gt), (e80, e80, .eq),
    -- No escape on either side: `String`'s own order, which is the bytes' order.
    ("a", "b", .lt), ("é", "z", .gt), ("é", "é", .eq), ("😀", "é", .gt), ("", "", .eq),
    ("ab", "a", .gt)]
  for (a, b, want) in pairs do
    checkEq s!"Os.cmp {repr a} {repr b}" (Os.cmp a b) want
  -- A random pair of byte strings: the order of their OS strings is the order of the bytes.
  let mut g : Rng := ⟨1115⟩
  let mut bad : Option String := none
  for _ in [0:5000] do
    let (x, g1) := drawBytes g 6
    let (y, g2) := drawBytes g1 6
    g := g2
    if bad.isNone && Os.cmp (Os.decode x) (Os.decode y) != byteOrder x y then
      bad := some s!"{hex x} | {hex y}"
  check "Os.cmp is the byte order, 5,000 random pairs of up to 6 bytes" bad.isNone s!"first failure: {bad}"
  -- Sorting names: `x\x80`, `xé` and `x<U+10FFFF>` by bytes.
  let names := #["x" ++ escs [0xFF], "xé", "x" ++ escs [0xF4, 0x8F, 0xBF, 0xBF], "x" ++ e80, "xa"]
  checkEq "sorting names with Os.cmp gives the byte order"
    (names.qsort fun a b => Os.cmp a b == .lt)
    #["xa", "x" ++ e80, "xé", "x" ++ escs [0xF4, 0x8F, 0xBF, 0xBF], "x" ++ escs [0xFF]]

/-- `parseDirEntries`: each entry is a kind byte, the name, a NUL. -/
def parseTests : TestM Unit := do
  checkEq "parseDirEntries of nothing" (Os.IO.parseDirEntries .empty) #[]
  let raw := bytes [1, 0x61, 0, 4, 0x62, 0xFF, 0, 2, 0xF4, 0x8F, 0xBF, 0xBF, 0, 0, 0x64, 0x80, 0, 3, 0]
  checkEq "parseDirEntries: kinds and names, bytes escaped, an empty name"
    (Os.IO.parseDirEntries raw)
    #[("a", 1), ("b" ++ escs [0xFF], 4), (escs [0xF4, 0x8F, 0xBF, 0xBF], 2), ("d" ++ escs [0x80], 0), ("", 3)]

/-- `resolveEntries`: a kind other than 4 is the file type as it stands, and a 4 (`d_type` unknown) is
`lstat` of the entry: the type of a link, not its target's, and an entry that cannot be `lstat`ed is
an error of that entry alone. The shim reports 4 only for a file system that leaves `d_type`
unknown, which this machine's does not, so the branch is driven by hand here. -/
def resolveTests (dir : String) : TestM Unit := do
  let isErr (r : Except IO.Error IO.FS.FileType) (p : IO.Error → Bool) : Bool :=
    match r with | .error e => p e | .ok _ => false
  let isTy (r : Except IO.Error IO.FS.FileType) (t : IO.FS.FileType) : Bool :=
    match r with | .ok x => x == t | .error _ => false
  let entries := #[("ok", 4), (nameD, 4), ("lnk", 4), ("dangling", 4), (nameFoo, 4), (nameAstral, 4),
    ("missing", 4), (nameMissing, 4), ("ok", 0), ("nothere", 1), ("nothere", 2), ("nothere", 3)]
  let got ← Os.IO.resolveEntries dir entries
  checkEq "resolveEntries keeps the names and their order" (got.map (·.1)) (entries.map (·.1))
  let ty (i : Nat) := got[i]!.2
  check "resolveEntries: unknown, a file" (isTy (ty 0) .file) ""
  check "resolveEntries: unknown, a directory with an escaped name" (isTy (ty 1) .dir) ""
  check "resolveEntries: unknown, a link to a directory is a link" (isTy (ty 2) .symlink) ""
  check "resolveEntries: unknown, a dangling link is a link" (isTy (ty 3) .symlink) ""
  check "resolveEntries: unknown, foo\\xffbar" (isTy (ty 4) .file) ""
  check "resolveEntries: unknown, a file named U+10FFFF" (isTy (ty 5) .file) ""
  check "resolveEntries: unknown, a name that vanished is that entry's error" (isErr (ty 6) isNoEnt) ""
  check "resolveEntries: unknown, a vanished escaped name" (isErr (ty 7) isNoEnt) ""
  check "resolveEntries: kind 0 is a directory, whatever the name" (isTy (ty 8) .dir) ""
  check "resolveEntries: kind 1 is a file with no lstat (the name is not there)" (isTy (ty 9) .file) ""
  check "resolveEntries: kind 2 is a link with no lstat" (isTy (ty 10) .symlink) ""
  check "resolveEntries: kind 3 is other with no lstat" (isTy (ty 11) .other) ""
  -- A directory path that ends in `/` is joined as Rust's `Path::join` does.
  let slash ← Os.IO.resolveEntries (dir ++ "/") #[("ok", 4)]
  check "resolveEntries: a directory path ending in a slash" (isTy slash[0]!.2 .file) ""
  -- The error is the one `lstat` gives: the vanished entry's `IO.Error` names its path (in the
  -- error's file name; its text is Rust's `io::Error`, which has none: A-94).
  match (got[6]!).2 with
  | .error e@(.noFileOrDirectory fn _ _) =>
    check "resolveEntries: the error names the entry's path" (fn.contains "missing") (toString e)
  | .error e => check "resolveEntries: the error names the entry's path" false (toString e)
  | .ok _ => check "resolveEntries: the error names the entry's path" false ""

/-- `readDirEntries` over the fixture: the same names and types as `readDir`, every type found. -/
def entriesTests (dir : String) : TestM Unit := do
  let entries ← Os.IO.readDirEntries dir
  let plain ← Os.IO.readDir dir
  checkEq "readDirEntries: the same names, in the same order, as readDir"
    (entries.map (·.1)) (plain.map (·.1))
  check "readDirEntries: every type found, the types of readDir"
    (entries.zip plain |>.all fun ((_, a), (_, b)) => match a with | .ok t => t == b | .error _ => false) ""
  check "readDirEntries of a missing directory fails as a whole"
    (← failsWith (Os.IO.readDirEntries (at_ dir "missing")) isNoEnt) ""
  checkEq "readDirEntries of a directory whose name is not UTF-8"
    (← Os.IO.readDirEntries (at_ dir nameD)).size 1

/-- `currentDirOs` is `getcwd`'s directory, here one with an ordinary name: the same string as
`IO.currentDir` (the difference is a name with a byte that is not UTF-8, which
`later-nonutf8.sh` runs in). -/
def currentDirTests : TestM Unit := do
  let std := (← IO.currentDir).toString
  checkEq "currentDirOs is IO.currentDir for an ordinary name" (← Os.IO.currentDirOs) std
  check "currentDirOs is absolute" ((← Os.IO.currentDirOs).startsWith "/") ""


def run : TestM Unit := do
  roundTripTests
  fourByteForms
  scalarValues
  validNames
  concat
  toStr
  argsFallback
  osLayer
  environLookupTests
  getEnvOsTests
  cmpTests
  parseTests
  withFixture fun dir => do
    entriesTests dir
    resolveTests dir
  currentDirTests

end Tests.Os
