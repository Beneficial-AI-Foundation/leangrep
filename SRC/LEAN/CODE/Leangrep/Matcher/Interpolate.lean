import CODE.Leangrep.Memchr

/-!
Port of `ripgrep/crates/matcher/src/interpolate.rs`: `$N`, `$name`, `${N}` and `${name}`
capture references in a replacement.

Deliberate differences from Rust:
- `dst` is passed in and returned (Rust's `&mut Vec<u8>`), and so is it for `append`.
- `append` and `nameToIndex` are pure functions; Rust's `FnMut` closures need no state in any
  caller (`Captures::interpolate` and the printer resolve groups from values they hold).
-/
namespace Leangrep.Matcher.Interpolate

/-- A reference to a capture group: `$2`, `$foo`, `${foo}`. -/
inductive Ref where
  | named (name : String)
  | number (i : Nat)
  deriving BEq, Repr

/-- A capture reference and the position just past it. -/
structure CaptureRef where
  cap : Ref
  «end» : Nat
  deriving BEq, Repr

/-- Is `b` allowed in a capture name? -/
def isValidCapLetter (b : UInt8) : Bool :=
  ('0'.toUInt8 ≤ b && b ≤ '9'.toUInt8) || ('a'.toUInt8 ≤ b && b ≤ 'z'.toUInt8) ||
    ('A'.toUInt8 ≤ b && b ≤ 'Z'.toUInt8) || b == '_'.toUInt8

/-- Rust's `str::parse::<u32>` on a non-empty run of capture letters: a number if all are
digits and the value fits in 32 bits. -/
private def parseU32 (s : String) : Option Nat :=
  -- `toNat?` alone also takes `1_0`, which is a group name here.
  if s.all Char.isDigit then s.toNat?.filter (· < 2 ^ 32) else none

/-- A capture reference at the start of `replacement`, if there is a valid one. -/
def findCapRef (replacement : ByteArray) : Option CaptureRef := Id.run do
  if replacement.size ≤ 1 || replacement[0]! != '$'.toUInt8 then return none
  let mut brace := false
  let mut i := 1
  if replacement[i]! == '{'.toUInt8 then
    brace := true
    i := i + 1
  let mut capEnd := i
  while capEnd < replacement.size && isValidCapLetter replacement[capEnd]! do
    capEnd := capEnd + 1
  if capEnd == i then return none
  -- The bytes are ASCII capture letters, so they decode.
  let cap := String.fromUTF8! (replacement.extract i capEnd)
  if brace then
    if !(capEnd < replacement.size && replacement[capEnd]! == '}'.toUInt8) then return none
    capEnd := capEnd + 1
  return some {
    cap := match parseU32 cap with
      | some n => .number n
      | none => .named cap
    «end» := capEnd }

/-- Append `replacement` to `dst` with every capture reference replaced: `append i dst` writes
group `i` (nothing if it did not match), `nameToIndex` resolves names. `$$` is a literal `$`;
a `$` that starts no valid reference is copied. -/
def interpolate (replacement : ByteArray) (append : Nat → ByteArray → ByteArray)
    (nameToIndex : String → Option Nat) (dst : ByteArray) : ByteArray :=
  go replacement dst
where
  go (replacement dst : ByteArray) : ByteArray :=
    if replacement.isEmpty then dst else
    -- Each call below is on what follows the `$` that `memchr` found (at least one byte
    -- further; `findCapRef`'s end is at least 2), so `next` always takes `go`.
    let next (rest dst : ByteArray) : ByteArray :=
      if rest.size < replacement.size then go rest dst else dst
    match Memchr.memchr '$'.toUInt8 replacement with
    | none => dst ++ replacement
    | some i =>
      let dst := dst ++ replacement.extract 0 i
      let replacement := replacement.extract i replacement.size
      if replacement[1]? == some '$'.toUInt8 then
        next (replacement.extract 2 replacement.size) (dst.push '$'.toUInt8)
      else match findCapRef replacement with
        | none => next (replacement.extract 1 replacement.size) (dst.push '$'.toUInt8)
        | some capRef =>
          let rest := replacement.extract capRef.end replacement.size
          match capRef.cap with
          | .number i => next rest (append i dst)
          | .named name =>
            match nameToIndex name with
            | some i => next rest (append i dst)
            | none => next rest dst
  termination_by replacement.size

end Leangrep.Matcher.Interpolate
