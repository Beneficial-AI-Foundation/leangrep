import CODE.Leangrep.RegexSyntax.Hir
import CODE.Leangrep.RegexSyntax.Unicode
import CODE.Leangrep.RegexAutomata.Util.Utf8
import CODE.Leangrep.RegexAutomata.Util.Alphabet

/-!
Port of `regex-automata-0.4.15/src/util/look.rs`: `LookMatcher`, which decides whether a
look-around assertion holds at a position of a haystack. The namespace is the module's
(`Util.Look.LookMatcher`), like `Util.Utf8`.

Deliberate differences from Rust:
- The module's `Look` and `LookSet` are regex-syntax's `Hir.Look` and `Hir.LookSet`, not
  copies, and keep those names (an `abbrev` here would break `Look.start`, `LookSet.empty`).
  Rust copies them only so that regex-automata builds without regex-syntax (the
  "LAMENTATION" comment at the top of `look.rs`); here regex-syntax is always present. The two
  Rust types have the same variants, bits, characters and methods, so the compiler's `c_look`
  conversion becomes the identity.
- `is_word_byte` is regex-syntax's `isWordByte`; Rust's copy in `util/utf8.rs` is the same set.
- `matches_inline` and `matches_set_inline` are `matches` and `matchesSet`: Rust's `_inline`
  variants differ only in an inlining attribute.
- The Unicode word assertions return `Bool`, not `Result<bool, UnicodeWordBoundaryError>`: the
  error exists only when the `unicode-word-boundary` feature is off, and here the tables are
  always there. So neither `UnicodeWordBoundaryError` nor `LookSet::available` is ported.
- Of Rust's four `is_word_char` modules, the one built with regex-syntax's tables is ported
  (`IsWordChar`, via `RegexSyntax.Unicode.isWordCharacter`); the other three are commented out
  or apply only to builds without those tables. It comes before `LookMatcher`, since Lean
  needs a definition before its use.
- `isWordUnicodeNegate` and the two Unicode half assertions use the scalar value their
  validity check already decoded, where Rust decodes it a second time through `is_word_char`
  (its "Ouch" comment). Same answer.
- `IsWordChar.after` and `before` (P12.9) answer all the Unicode word assertions: a word, not a
  word, or not decodable, as a `UInt8` (no allocation). An ASCII byte next to `pos` is tested
  with `isWordByte` without decoding; Rust decodes it (same answer: `decode` and `decodeLast`
  return an ASCII byte as it is, whatever surrounds it). Suite `automata-look` compares them
  with the decoding code at every position of fixed-seed haystacks.
- `add_to_byteset` takes the set and returns it (Rust's `&mut`). Its loop over the runs of
  word and non-word bytes is Rust's, `u16` counters as `Nat`.
- `LookSet::read_repr` and `write_repr` (P15.7) are defined at the end, in regex-syntax's
  `LookSet` namespace so dot notation finds them; they take a buffer and an offset (Rust's
  `slice[off..]`), little-endian (D-024). Not ported: the `set_*` in-place variants of the
  `LookSet` operations.
- The assertions that look before `pos` take `start` (default 0), the logical haystack's
  start: `\A`, `^` and the word assertions treat it as the start of the haystack and never
  read before it. Rust has no such argument: it searches the sub-slice `&haystack[start..]`;
  here the searcher's haystack windows (`Input.haystackStart`, P12.8b) avoid that copy.
- As in Rust, a position past the end of the haystack may panic (`get!`); the end itself never
  does.
-/
namespace Leangrep.RegexAutomata.Util.Look
open RegexSyntax.Hir (Look LookSet)

/-- Decides whether look-around assertions hold. Only `(?m:^)` and `(?m:$)` depend on its
configuration, the line terminator; the CRLF-aware anchors always use `\r` and `\n`. -/
structure LookMatcher where
  lineterm : UInt8 := '\n'.toUInt8
  deriving BEq, Repr

-- Rust's `is_word_char`: is there a word scalar value just after (`fwd`) or just before
-- (`rev`) a position? Invalid UTF-8 is not a word.
namespace IsWordChar
open RegexSyntax (isWordByte)
open RegexSyntax.Unicode (isWordCharacter)

/-- The scalar value just after `pos`: 1 a word, 0 not a word or the end, 2 it does not decode.
An ASCII byte is answered without decoding (`decode` returns it as it is). Not Rust's: shared
by `fwd` and the assertions that inline Rust's `utf8::decode` (P12.9). -/
@[inline] def after (haystack : ByteArray) (pos : Nat) : UInt8 :=
  if h : pos < haystack.size then
    let b := haystack[pos]
    if b < 0x80 then (if isWordByte b then 1 else 0) else
    match Utf8.decode haystack pos with
    | some (.ok ch) => if isWordCharacter ch then 1 else 0
    | _ => 2
  else 0

/-- The scalar value just before `pos`, as `after`: 0 also at `start`. An ASCII byte before
`pos` is answered without decoding (`decodeLast` stops at it, since it is not a continuation
byte). -/
@[inline] def before (haystack : ByteArray) (pos : Nat) (start : Nat := 0) : UInt8 :=
  if pos == start then 0
  else if pos > start && pos ≤ haystack.size && haystack[pos - 1]! < 0x80 then
    if isWordByte haystack[pos - 1]! then 1 else 0
  else match Utf8.decodeLast haystack start pos with
    | some (.ok ch) => if isWordCharacter ch then 1 else 0
    | _ => 2

def fwd (haystack : ByteArray) (pos : Nat) : Bool := after haystack pos == 1

def rev (haystack : ByteArray) (pos : Nat) (start : Nat := 0) : Bool :=
  before haystack pos start == 1

end IsWordChar

namespace LookMatcher
open RegexSyntax (isWordByte)

/-- The default matcher: the line terminator is `\n`. -/
def new : LookMatcher := {}

/-- Use `byte` instead of `\n` for `(?m:^)` and `(?m:$)`. -/
def setLineTerminator (self : LookMatcher) (byte : UInt8) : LookMatcher :=
  { self with lineterm := byte }

def getLineTerminator (self : LookMatcher) : UInt8 := self.lineterm

/-- `Look.start`: `pos` is the start of the haystack. -/
def isStart (_ : LookMatcher) (_ : ByteArray) (pos : Nat) (start : Nat := 0) : Bool := pos == start

/-- `Look.end`: `pos` is the end of the haystack. -/
def isEnd (_ : LookMatcher) (haystack : ByteArray) (pos : Nat) : Bool := pos == haystack.size

/-- `Look.startLF`: the start, or just after the line terminator. -/
def isStartLf (self : LookMatcher) (haystack : ByteArray) (pos : Nat) (start : Nat := 0) : Bool :=
  self.isStart haystack pos start || haystack[pos - 1]! == self.lineterm

/-- `Look.endLF`: the end, or just before the line terminator. -/
def isEndLf (self : LookMatcher) (haystack : ByteArray) (pos : Nat) : Bool :=
  self.isEnd haystack pos || haystack[pos]! == self.lineterm

/-- `Look.startCRLF`: the start, after `\n`, or after a `\r` not followed by `\n`. -/
def isStartCrlf (self : LookMatcher) (haystack : ByteArray) (pos : Nat) (start : Nat := 0) : Bool :=
  self.isStart haystack pos start
    || haystack[pos - 1]! == '\n'.toUInt8
    || (haystack[pos - 1]! == '\r'.toUInt8
        && (pos ≥ haystack.size || haystack[pos]! != '\n'.toUInt8))

/-- `Look.endCRLF`: the end, before `\r`, or before a `\n` not preceded by `\r`. -/
def isEndCrlf (self : LookMatcher) (haystack : ByteArray) (pos : Nat) (start : Nat := 0) : Bool :=
  self.isEnd haystack pos
    || haystack[pos]! == '\r'.toUInt8
    || (haystack[pos]! == '\n'.toUInt8
        && (pos == start || haystack[pos - 1]! != '\r'.toUInt8))

/-- `Look.wordAscii`: exactly one side of `pos` is an ASCII word byte. -/
def isWordAscii (_ : LookMatcher) (haystack : ByteArray) (pos : Nat) (start : Nat := 0) : Bool :=
  let wordBefore := pos > start && isWordByte haystack[pos - 1]!
  let wordAfter := pos < haystack.size && isWordByte haystack[pos]!
  wordBefore != wordAfter

/-- `Look.wordAsciiNegate`: not `isWordAscii`. -/
def isWordAsciiNegate (self : LookMatcher) (haystack : ByteArray) (pos : Nat)
    (start : Nat := 0) : Bool :=
  !self.isWordAscii haystack pos start

/-- `Look.wordUnicode`: exactly one side of `pos` is a Unicode word scalar value. -/
def isWordUnicode (_ : LookMatcher) (haystack : ByteArray) (pos : Nat) (start : Nat := 0) : Bool :=
  let wordBefore := IsWordChar.rev haystack pos start
  let wordAfter := IsWordChar.fwd haystack pos
  wordBefore != wordAfter

/-- `Look.wordUnicodeNegate`: both sides are word scalar values, or neither is. Unlike the
ASCII case this is not the negation of `isWordUnicode`: it fails wherever a side that is not
the haystack's edge does not decode, so `\B` never splits a scalar value's encoding and holds
nowhere inside invalid UTF-8. (`\b` needs no such check: one side must be a word scalar value,
so the position is a boundary.) -/
def isWordUnicodeNegate (_ : LookMatcher) (haystack : ByteArray) (pos : Nat)
    (start : Nat := 0) : Bool :=
  -- 2: that side does not decode, so `\B` fails (Rust's early `return Ok(false)`).
  let wordBefore := IsWordChar.before haystack pos start
  let wordAfter := IsWordChar.after haystack pos
  wordBefore != 2 && wordAfter != 2 && wordBefore == wordAfter

/-- `Look.wordStartAscii`: a non-word byte (or the start) before, a word byte after. -/
def isWordStartAscii (_ : LookMatcher) (haystack : ByteArray) (pos : Nat)
    (start : Nat := 0) : Bool :=
  let wordBefore := pos > start && isWordByte haystack[pos - 1]!
  let wordAfter := pos < haystack.size && isWordByte haystack[pos]!
  !wordBefore && wordAfter

/-- `Look.wordEndAscii`: a word byte before, a non-word byte (or the end) after. -/
def isWordEndAscii (_ : LookMatcher) (haystack : ByteArray) (pos : Nat) (start : Nat := 0) : Bool :=
  let wordBefore := pos > start && isWordByte haystack[pos - 1]!
  let wordAfter := pos < haystack.size && isWordByte haystack[pos]!
  wordBefore && !wordAfter

/-- `Look.wordStartUnicode`: no word scalar value before `pos`, one after. -/
def isWordStartUnicode (_ : LookMatcher) (haystack : ByteArray) (pos : Nat)
    (start : Nat := 0) : Bool :=
  let wordBefore := IsWordChar.rev haystack pos start
  let wordAfter := IsWordChar.fwd haystack pos
  !wordBefore && wordAfter

/-- `Look.wordEndUnicode`: a word scalar value before `pos`, none after. -/
def isWordEndUnicode (_ : LookMatcher) (haystack : ByteArray) (pos : Nat)
    (start : Nat := 0) : Bool :=
  let wordBefore := IsWordChar.rev haystack pos start
  let wordAfter := IsWordChar.fwd haystack pos
  wordBefore && !wordAfter

/-- `Look.wordStartHalfAscii`: no word byte before `pos`. -/
def isWordStartHalfAscii (_ : LookMatcher) (haystack : ByteArray) (pos : Nat)
    (start : Nat := 0) : Bool :=
  let wordBefore := pos > start && isWordByte haystack[pos - 1]!
  !wordBefore

/-- `Look.wordEndHalfAscii`: no word byte after `pos`. -/
def isWordEndHalfAscii (_ : LookMatcher) (haystack : ByteArray) (pos : Nat) : Bool :=
  let wordAfter := pos < haystack.size && isWordByte haystack[pos]!
  !wordAfter

/-- `Look.wordStartHalfUnicode`: no word scalar value before `pos`, and the bytes before it
decode (as in `isWordUnicodeNegate`). -/
def isWordStartHalfUnicode (_ : LookMatcher) (haystack : ByteArray) (pos : Nat)
    (start : Nat := 0) : Bool :=
  IsWordChar.before haystack pos start == 0

/-- `Look.wordEndHalfUnicode`: no word scalar value after `pos`, and the bytes after it decode
(as in `isWordUnicodeNegate`). -/
def isWordEndHalfUnicode (_ : LookMatcher) (haystack : ByteArray) (pos : Nat) : Bool :=
  IsWordChar.after haystack pos == 0

/-- Does `look` hold at `pos` in `haystack`? `pos` may be `haystack.size`. -/
def «matches» (self : LookMatcher) (look : Look) (haystack : ByteArray) (pos : Nat)
    (start : Nat := 0) : Bool :=
  match look with
  | .start => self.isStart haystack pos start
  | .end => self.isEnd haystack pos
  | .startLF => self.isStartLf haystack pos start
  | .endLF => self.isEndLf haystack pos
  | .startCRLF => self.isStartCrlf haystack pos start
  | .endCRLF => self.isEndCrlf haystack pos start
  | .wordAscii => self.isWordAscii haystack pos start
  | .wordAsciiNegate => self.isWordAsciiNegate haystack pos start
  | .wordUnicode => self.isWordUnicode haystack pos start
  | .wordUnicodeNegate => self.isWordUnicodeNegate haystack pos start
  | .wordStartAscii => self.isWordStartAscii haystack pos start
  | .wordEndAscii => self.isWordEndAscii haystack pos start
  | .wordStartUnicode => self.isWordStartUnicode haystack pos start
  | .wordEndUnicode => self.isWordEndUnicode haystack pos start
  | .wordStartHalfAscii => self.isWordStartHalfAscii haystack pos start
  | .wordEndHalfAscii => self.isWordEndHalfAscii haystack pos
  | .wordStartHalfUnicode => self.isWordStartHalfUnicode haystack pos start
  | .wordEndHalfUnicode => self.isWordEndHalfUnicode haystack pos

/-- Does every assertion in `set` hold at `pos`? Checked in bit order, as Rust does. -/
def matchesSet (self : LookMatcher) (set : LookSet) (haystack : ByteArray) (pos : Nat)
    (start : Nat := 0) : Bool :=
  -- ponytail: walks all 18 assertions per call; Rust unrolls one `if` per assertion for
  -- speed (same answer). Unroll if the PikeVM's profile shows it.
  RegexSyntax.Hir.Look.all.all fun look =>
    !set.contains look || self.matches look haystack pos start

/-- Split the byte classes in `set` so that no class mixes bytes this assertion tells apart.
Every word assertion splits on the runs of word bytes, as in Rust (which notes this is only
an approximation for the Unicode ones, which DFAs do not support anyway). -/
def addToByteset (self : LookMatcher) (look : Look) (set : Alphabet.ByteClassSet) :
    Alphabet.ByteClassSet := Id.run do
  match look with
  | .start | .end => return set
  | .startLF | .endLF => return set.setRange self.lineterm self.lineterm
  | .startCRLF | .endCRLF =>
    return set.setRange '\r'.toUInt8 '\r'.toUInt8 |>.setRange '\n'.toUInt8 '\n'.toUInt8
  | _ =>
    let iswb (b : Nat) : Bool := isWordByte b.toUInt8
    let mut set := set
    let mut b1 := 0
    while b1 ≤ 255 do
      let mut b2 := b1 + 1
      while b2 ≤ 255 && iswb b1 == iswb b2 do
        b2 := b2 + 1
      set := set.setRange b1.toUInt8 (b2 - 1).toUInt8
      b1 := b2
    return set

end LookMatcher

/-- Rust's `Default` is `new`. -/
instance : Inhabited LookMatcher := ⟨LookMatcher.new⟩

/-- `LookSet::read_repr`: the set stored as a `u32` at `off`. The caller checked the length. -/
def _root_.Leangrep.RegexSyntax.Hir.LookSet.readRepr (slice : ByteArray) (off : Nat) : LookSet :=
  ⟨Wire.readU32 slice off⟩

/-- `LookSet::write_repr`: the set as a `u32` written over the four bytes at `off`. -/
def _root_.Leangrep.RegexSyntax.Hir.LookSet.writeRepr (self : LookSet) (slice : ByteArray)
    (off : Nat) : ByteArray := Id.run do
  let mut slice := slice
  for i in [0:4] do
    slice := slice.set! (off + i) (self.bits >>> (8 * i).toUInt32).toUInt8
  return slice

end Leangrep.RegexAutomata.Util.Look
