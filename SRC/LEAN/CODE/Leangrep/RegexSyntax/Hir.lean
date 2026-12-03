import CODE.Leangrep.RegexSyntax.Ast
import CODE.Leangrep.RegexSyntax.Hir.Interval
import CODE.Leangrep.Bstr.Utf8

/-!
Port of `regex-syntax-0.8.11/src/hir/mod.rs`: the types with their small methods
(P1.3): `Hir`, `HirKind`, `Literal`, `Class`, `ClassUnicode`, `ClassBytes`, the range types,
`Look`, `LookSet`, `Repetition`, `Capture`, `Dot`, `Properties`, and the HIR error type; and
the class operations with the ranges' `Interval` impls (P2.6). Unicode case folding
(`ClassUnicodeRange`'s `case_fold_simple`, `ClassUnicode::case_fold_simple`,
`Class::case_fold_simple`) needs `SimpleCaseFolder`, whose module imports this one, so it is
at the end of `Unicode.lean` (P2.7). The `Properties` constructors and the smart constructors
with their helpers (`class_chars`, `class_bytes`, `singleton_chars`, `singleton_bytes`,
`lift_common_prefix`) are at the end (P2.9).

Names: the HIR type is `Leangrep.RegexSyntax.Hir`, and the other types of Rust's `hir`
module live in its namespace (`Hir.HirKind`, `Hir.Look`, `Hir.ClassUnicode`, ...). Rust names
that are Lean keywords are declared with `«»` (`Look.end`, `HirKind.class`,
`Repetition.with`) and used without them.

Deliberate differences from Rust:
- `Hir`'s fields are public. Build values with the smart constructors (P2.9) only, which
  keep the invariants (no `concat` or `alternation` with fewer than two members, and so on).
- `Properties` is a plain structure; Rust boxes it and exposes it through accessors.
- `u32` fields are `UInt32`, `usize` fields are `Nat`.
- Class operations return a new class instead of updating `self` in place; `literal` returns
  a `ByteArray`. No `iter` methods: use `ranges`.
- The `Properties` constructors come before the smart constructors that call them (Rust has
  them after). `Properties::literal` is `Properties.ofLiteral`, since `literal` is a field.
  Lengths and counts saturate at `usizeMax` (2^64 - 1) where Rust's `usize` arithmetic
  saturates, and become `none` where Rust's `checked_*` does.
- `lift_common_prefix` returns `Option Hir`: on failure the caller still has the branches.
- Not ported: the `Drop` impl, `Debug` formats other than `LookSet`'s, `memory_usage`.
- `alternation` and `liftCommonPrefix` go through `alternationGo` and `liftCommonPrefixGo`, which
  take fuel, the branches' `nodeCount` (PLAN.md P19.10): the lifting recurs on suffixes that
  `concat` rebuilds, so it has no measure without lemmas about `concat`. The fuel never runs out;
  if it did, the prefix would only not be lifted.
- `liftCommonPrefixGo` compares branches with `eqb`, the derived `==` written out (PLAN.md P20.6,
  DECISIONS.md PR-30): Lean derives `BEq` for this nested type as an `opaque` function, which no proof
  can read. The answers are the same (suite `regex-spec`, check `Hir.eqb`).
-/
namespace Leangrep.RegexSyntax

/-- The type of an error that occurred while building an HIR. -/
inductive Hir.ErrorKind where
  /-- A Unicode feature was used with Unicode mode disabled, `(?-u:\pL)`. -/
  | unicodeNotAllowed
  /-- The pattern could match invalid UTF-8 while `utf8` is enabled. -/
  | invalidUtf8
  /-- A non-ASCII line terminator with Unicode on and UTF-8 off. -/
  | invalidLineTerminator
  | unicodePropertyNotFound
  | unicodePropertyValueNotFound
  | unicodePerlClassNotFound
  | unicodeCaseUnavailable
  deriving BEq, Repr, Inhabited

/-- Rust's `Display for ErrorKind`. -/
def Hir.ErrorKind.toString : ErrorKind → String
  | .unicodeNotAllowed => "Unicode not allowed here"
  | .invalidUtf8 => "pattern can match invalid UTF-8"
  | .invalidLineTerminator => "invalid line terminator, must be ASCII"
  | .unicodePropertyNotFound => "Unicode property not found"
  | .unicodePropertyValueNotFound => "Unicode property value not found"
  | .unicodePerlClassNotFound =>
    "Unicode-aware Perl class not found (make sure the unicode-perl feature is enabled)"
  | .unicodeCaseUnavailable =>
    "Unicode-aware case insensitivity matching is not available \
    (make sure the unicode-case feature is enabled)"

instance : ToString Hir.ErrorKind := ⟨Hir.ErrorKind.toString⟩

/-- An error from translating an AST to an HIR. -/
structure Hir.Error where
  kind : ErrorKind
  /-- The pattern the AST was parsed from; the span indexes into it. -/
  pattern : String
  span : Ast.Span
  deriving BEq, Repr, Inhabited

/-- A literal: zero or more bytes matched exactly. -/
structure Hir.Literal where
  bytes : ByteArray
  deriving BEq, Inhabited

instance : Repr Hir.Literal := ⟨fun l _ => s!"Hir.Literal {l.bytes.toList}"⟩

/-- A closed range of scalar values; `new` keeps `start ≤ end`. Ordered by start, then end. -/
structure Hir.ClassUnicodeRange where
  start : Char
  «end» : Char
  deriving BEq, Repr, Ord

/-- Rust's `Default`: the range `'\0'..='\0'`. -/
instance : Inhabited Hir.ClassUnicodeRange := ⟨⟨'\x00', '\x00'⟩⟩

namespace Hir.ClassUnicodeRange

def new (start «end» : Char) : ClassUnicodeRange :=
  if start ≤ «end» then { start, «end» } else { start := «end», «end» := start }

/-- The number of code points in the range. -/
def len (self : ClassUnicodeRange) : Nat := self.end.toNat - self.start.toNat + 1

instance : Interval ClassUnicodeRange Char := ⟨(·.start), (·.end), fun start «end» => { start, «end» }⟩

end Hir.ClassUnicodeRange

/-- A closed range of bytes; `new` keeps `start ≤ end`. Ordered by start, then end. -/
structure Hir.ClassBytesRange where
  start : UInt8
  «end» : UInt8
  deriving BEq, Repr, Ord, Inhabited

namespace Hir.ClassBytesRange

def new (start «end» : UInt8) : ClassBytesRange :=
  if start ≤ «end» then { start, «end» } else { start := «end», «end» := start }

/-- The number of bytes in the range. -/
def len (self : ClassBytesRange) : Nat := self.end.toNat - self.start.toNat + 1

instance : Interval ClassBytesRange UInt8 := ⟨(·.start), (·.end), fun start «end» => { start, «end» }⟩

/-- Append the ASCII case variants of the range's letters to `ranges` (Rust's
`Interval::case_fold_simple` for bytes: only `a-z` and `A-Z` are mapped). -/
def caseFoldSimple (self : ClassBytesRange) (ranges : Array ClassBytesRange) :
    Array ClassBytesRange :=
  let ranges :=
    if !Interval.isIntersectionEmpty (new 'a'.toUInt8 'z'.toUInt8) self then
      ranges.push (new (max self.start 'a'.toUInt8 - 32) (min self.end 'z'.toUInt8 - 32))
    else ranges
  if !Interval.isIntersectionEmpty (new 'A'.toUInt8 'Z'.toUInt8) self then
    ranges.push (new (max self.start 'A'.toUInt8 + 32) (min self.end 'Z'.toUInt8 + 32))
  else ranges

end Hir.ClassBytesRange

/-- A set of scalar values. -/
structure Hir.ClassUnicode where
  set : IntervalSet ClassUnicodeRange
  deriving BEq, Repr, Inhabited

def Hir.ClassUnicode.ranges (self : ClassUnicode) : Array ClassUnicodeRange := self.set.ranges

/-- A set of bytes. -/
structure Hir.ClassBytes where
  set : IntervalSet ClassBytesRange
  deriving BEq, Repr, Inhabited

def Hir.ClassBytes.ranges (self : ClassBytes) : Array ClassBytesRange := self.set.ranges

/-- A character class, over scalar values or over bytes. May be empty (matches nothing). -/
inductive Hir.Class where
  | unicode (cls : ClassUnicode)
  | bytes (cls : ClassBytes)
  deriving BEq, Repr, Inhabited

namespace Hir.ClassUnicode

/-- A class from ranges in any order, possibly overlapping. -/
def new (ranges : Array ClassUnicodeRange) : ClassUnicode := ⟨IntervalSet.new ranges⟩

/-- The class with no members; it matches nothing. -/
def empty : ClassUnicode := new #[]

def push (self : ClassUnicode) (range : ClassUnicodeRange) : ClassUnicode := ⟨self.set.push range⟩
def negate (self : ClassUnicode) : ClassUnicode := ⟨self.set.negate⟩
def union (self other : ClassUnicode) : ClassUnicode := ⟨self.set.union other.set⟩
def intersect (self other : ClassUnicode) : ClassUnicode := ⟨self.set.intersect other.set⟩
def difference (self other : ClassUnicode) : ClassUnicode := ⟨self.set.difference other.set⟩
def symmetricDifference (self other : ClassUnicode) : ClassUnicode :=
  ⟨self.set.symmetricDifference other.set⟩

/-- True if the class is empty or has only ASCII members. -/
def isAscii (self : ClassUnicode) : Bool := self.ranges.back?.all (·.end.val ≤ 0x7F)

/-- The UTF-8 length of the smallest member; `none` if the class is empty. -/
def minimumLen (self : ClassUnicode) : Option Nat := self.ranges[0]?.map (·.start.utf8Size)

/-- The UTF-8 length of the largest member; `none` if the class is empty. -/
def maximumLen (self : ClassUnicode) : Option Nat := self.ranges.back?.map (·.end.utf8Size)

/-- The UTF-8 encoding of the only member, if the class has exactly one. -/
def literal (self : ClassUnicode) : Option ByteArray :=
  match self.ranges with
  | #[r] => if r.start == r.end then some (String.singleton r.start).toUTF8 else none
  | _ => none

/-- The same class over bytes, if every member is ASCII. -/
def toByteClass (self : ClassUnicode) : Option ClassBytes :=
  if !self.isAscii then none
  else some ⟨IntervalSet.new (self.ranges.map fun r => ⟨r.start.toUInt8, r.end.toUInt8⟩)⟩

end Hir.ClassUnicode

namespace Hir.ClassBytes

/-- A class from ranges in any order, possibly overlapping. -/
def new (ranges : Array ClassBytesRange) : ClassBytes := ⟨IntervalSet.new ranges⟩

/-- The class with no members; it matches nothing. -/
def empty : ClassBytes := new #[]

def push (self : ClassBytes) (range : ClassBytesRange) : ClassBytes := ⟨self.set.push range⟩

/-- Add the other case of every ASCII letter in the class. -/
def caseFoldSimple (self : ClassBytes) : ClassBytes :=
  ⟨self.set.caseFoldSimple ClassBytesRange.caseFoldSimple⟩

def negate (self : ClassBytes) : ClassBytes := ⟨self.set.negate⟩
def union (self other : ClassBytes) : ClassBytes := ⟨self.set.union other.set⟩
def intersect (self other : ClassBytes) : ClassBytes := ⟨self.set.intersect other.set⟩
def difference (self other : ClassBytes) : ClassBytes := ⟨self.set.difference other.set⟩
def symmetricDifference (self other : ClassBytes) : ClassBytes :=
  ⟨self.set.symmetricDifference other.set⟩

/-- True if the class is empty or has only ASCII members. -/
def isAscii (self : ClassBytes) : Bool := self.ranges.back?.all (·.end ≤ 0x7F)

def minimumLen (self : ClassBytes) : Option Nat := if self.ranges.isEmpty then none else some 1
def maximumLen (self : ClassBytes) : Option Nat := if self.ranges.isEmpty then none else some 1

/-- The only member, if the class has exactly one. -/
def literal (self : ClassBytes) : Option ByteArray :=
  match self.ranges with
  | #[r] => if r.start == r.end then some ⟨#[r.start]⟩ else none
  | _ => none

/-- The same class over scalar values, if every member is ASCII. -/
def toUnicodeClass (self : ClassBytes) : Option ClassUnicode :=
  if !self.isAscii then none
  else some (.new (self.ranges.map fun r =>
    ⟨Char.ofNat r.start.toNat, Char.ofNat r.end.toNat⟩))

end Hir.ClassBytes

namespace Hir.Class

def negate : Class → Class
  | .unicode x => .unicode x.negate
  | .bytes x => .bytes x.negate

/-- True if the class only ever matches valid UTF-8. -/
def isUtf8 : Class → Bool
  | .unicode _ => true
  | .bytes x => x.isAscii

def minimumLen : Class → Option Nat
  | .unicode x => x.minimumLen
  | .bytes x => x.minimumLen

def maximumLen : Class → Option Nat
  | .unicode x => x.maximumLen
  | .bytes x => x.maximumLen

/-- True if the class has no members, so it matches nothing, not even the empty string. -/
def isEmpty : Class → Bool
  | .unicode x => x.ranges.isEmpty
  | .bytes x => x.ranges.isEmpty

def literal : Class → Option ByteArray
  | .unicode x => x.literal
  | .bytes x => x.literal

end Hir.Class

/-- A look-around assertion. Each has a distinct bit, given by `asRepr`. -/
inductive Hir.Look where
  /-- Start of the haystack. -/
  | start
  /-- End of the haystack. -/
  | «end»
  /-- Start of a line (after `\n`) or of the haystack. -/
  | startLF
  /-- End of a line (before `\n`) or of the haystack. -/
  | endLF
  /-- Start of a line, CRLF-aware. -/
  | startCRLF
  /-- End of a line, CRLF-aware. -/
  | endCRLF
  | wordAscii
  | wordAsciiNegate
  | wordUnicode
  | wordUnicodeNegate
  | wordStartAscii
  | wordEndAscii
  | wordStartUnicode
  | wordEndUnicode
  | wordStartHalfAscii
  | wordEndHalfAscii
  | wordStartHalfUnicode
  | wordEndHalfUnicode
  deriving BEq, Repr, Inhabited

namespace Hir.Look

/-- Every assertion, in bit order. -/
def all : Array Look := #[.start, .end, .startLF, .endLF, .startCRLF, .endCRLF, .wordAscii,
  .wordAsciiNegate, .wordUnicode, .wordUnicodeNegate, .wordStartAscii, .wordEndAscii,
  .wordStartUnicode, .wordEndUnicode, .wordStartHalfAscii, .wordEndHalfAscii,
  .wordStartHalfUnicode, .wordEndHalfUnicode]

/-- The equivalent assertion for a reverse search. -/
def reversed : Look → Look
  | .start => .end
  | .end => .start
  | .startLF => .endLF
  | .endLF => .startLF
  | .startCRLF => .endCRLF
  | .endCRLF => .startCRLF
  | .wordAscii => .wordAscii
  | .wordAsciiNegate => .wordAsciiNegate
  | .wordUnicode => .wordUnicode
  | .wordUnicodeNegate => .wordUnicodeNegate
  | .wordStartAscii => .wordEndAscii
  | .wordEndAscii => .wordStartAscii
  | .wordStartUnicode => .wordEndUnicode
  | .wordEndUnicode => .wordStartUnicode
  | .wordStartHalfAscii => .wordEndHalfAscii
  | .wordEndHalfAscii => .wordStartHalfAscii
  | .wordStartHalfUnicode => .wordEndHalfUnicode
  | .wordEndHalfUnicode => .wordStartHalfUnicode

/-- The assertion's bit: `1 <<< i` for the `i`th variant (the Rust discriminant). -/
def asRepr : Look → UInt32
  | .start => 0x1
  | .end => 0x2
  | .startLF => 0x4
  | .endLF => 0x8
  | .startCRLF => 0x10
  | .endCRLF => 0x20
  | .wordAscii => 0x40
  | .wordAsciiNegate => 0x80
  | .wordUnicode => 0x100
  | .wordUnicodeNegate => 0x200
  | .wordStartAscii => 0x400
  | .wordEndAscii => 0x800
  | .wordStartUnicode => 0x1000
  | .wordEndUnicode => 0x2000
  | .wordStartHalfAscii => 0x4000
  | .wordEndHalfAscii => 0x8000
  | .wordStartHalfUnicode => 0x10000
  | .wordEndHalfUnicode => 0x20000

/-- The assertion with this bit, if any. -/
def fromRepr (repr : UInt32) : Option Look := all.find? (·.asRepr == repr)

/-- A distinct character for each assertion, used in debug output. -/
def asChar : Look → Char
  | .start => 'A'
  | .end => 'z'
  | .startLF => '^'
  | .endLF => '$'
  | .startCRLF => 'r'
  | .endCRLF => 'R'
  | .wordAscii => 'b'
  | .wordAsciiNegate => 'B'
  | .wordUnicode => '𝛃'
  | .wordUnicodeNegate => '𝚩'
  | .wordStartAscii => '<'
  | .wordEndAscii => '>'
  | .wordStartUnicode => '〈'
  | .wordEndUnicode => '〉'
  | .wordStartHalfAscii => '◁'
  | .wordEndHalfAscii => '▷'
  | .wordStartHalfUnicode => '◀'
  | .wordEndHalfUnicode => '▶'

end Hir.Look

/-- A set of look-around assertions, as a bitset indexed by `Look.asRepr`. -/
structure Hir.LookSet where
  bits : UInt32
  deriving BEq, Repr, Inhabited

namespace Hir.LookSet

def empty : LookSet := ⟨0⟩
def full : LookSet := ⟨0xFFFFFFFF⟩
def insert (self : LookSet) (look : Look) : LookSet := ⟨self.bits ||| look.asRepr⟩
def singleton (look : Look) : LookSet := empty.insert look
def remove (self : LookSet) (look : Look) : LookSet := ⟨self.bits &&& ~~~look.asRepr⟩
def subtract (self other : LookSet) : LookSet := ⟨self.bits &&& ~~~other.bits⟩
def union (self other : LookSet) : LookSet := ⟨self.bits ||| other.bits⟩
def intersect (self other : LookSet) : LookSet := ⟨self.bits &&& other.bits⟩

/-- The number of bits set (Rust `count_ones`). -/
def len (self : LookSet) : Nat :=
  (List.range 32).countP fun i => (self.bits >>> i.toUInt32) &&& 1 != 0

@[inline]
def isEmpty (self : LookSet) : Bool := self.bits == 0
def contains (self : LookSet) (look : Look) : Bool := self.bits &&& look.asRepr != 0

def containsAnchorHaystack (self : LookSet) : Bool :=
  self.contains .start || self.contains .end
def containsAnchorLine (self : LookSet) : Bool :=
  self.contains .startLF || self.contains .endLF || self.contains .startCRLF
    || self.contains .endCRLF
def containsAnchor (self : LookSet) : Bool :=
  self.containsAnchorHaystack || self.containsAnchorLine
def containsAnchorLf (self : LookSet) : Bool :=
  self.contains .startLF || self.contains .endLF
def containsAnchorCrlf (self : LookSet) : Bool :=
  self.contains .startCRLF || self.contains .endCRLF
def containsWordUnicode (self : LookSet) : Bool :=
  self.contains .wordUnicode || self.contains .wordUnicodeNegate
    || self.contains .wordStartUnicode || self.contains .wordEndUnicode
    || self.contains .wordStartHalfUnicode || self.contains .wordEndHalfUnicode
def containsWordAscii (self : LookSet) : Bool :=
  self.contains .wordAscii || self.contains .wordAsciiNegate
    || self.contains .wordStartAscii || self.contains .wordEndAscii
    || self.contains .wordStartHalfAscii || self.contains .wordEndHalfAscii
def containsWord (self : LookSet) : Bool := self.containsWordUnicode || self.containsWordAscii

/-- The assertions in the set, lowest bit first (Rust `LookSetIter`). Like Rust, this stops at
the first set bit that is not an assertion. -/
def iter (self : LookSet) : List Look := Id.run do
  let mut out := #[]
  for i in [0:32] do
    if (self.bits >>> i.toUInt32) &&& 1 != 0 then
      match Look.fromRepr ((1 : UInt32) <<< i.toUInt32) with
      | some look => out := out.push look
      | none => break
  return out.toList

/-- Rust's `Debug` format: `∅`, or the `asChar` of each member. -/
instance : ToString LookSet :=
  ⟨fun s => if s.isEmpty then "∅" else String.ofList (s.iter.map Look.asChar)⟩

end Hir.LookSet

/-- Facts about an HIR computed when it is built (Rust `PropertiesI`). -/
structure Hir.Properties where
  /-- Length in bytes of the shortest match; `none` if nothing matches. -/
  minimumLen : Option Nat
  /-- Length in bytes of the longest match; `none` if unbounded or nothing matches. -/
  maximumLen : Option Nat
  lookSet : LookSet
  lookSetPrefix : LookSet
  lookSetSuffix : LookSet
  lookSetPrefixAny : LookSet
  lookSetSuffixAny : LookSet
  utf8 : Bool
  explicitCapturesLen : Nat
  staticExplicitCapturesLen : Option Nat
  literal : Bool
  alternationLiteral : Bool
  deriving BEq, Repr, Inhabited

namespace Hir.Properties
def isUtf8 (self : Properties) : Bool := self.utf8
def isLiteral (self : Properties) : Bool := self.literal
def isAlternationLiteral (self : Properties) : Bool := self.alternationLiteral
end Hir.Properties

/-- The flavours of `.` (Rust `Dot`), for `Hir.dot`. -/
inductive Hir.Dot where
  /-- Any scalar value, `(?su:.)` -/
  | anyChar
  /-- Any byte, `(?s-u:.)` -/
  | anyByte
  /-- Any scalar value except this (ASCII) line terminator -/
  | anyCharExcept (c : Char)
  /-- Any scalar value except `\n`, `(?u-s:.)` -/
  | anyCharExceptLF
  /-- Any scalar value except `\r` and `\n`, `(?uR-s:.)` -/
  | anyCharExceptCRLF
  /-- Any byte except this line terminator -/
  | anyByteExcept (b : UInt8)
  /-- Any byte except `\n`, `(?-su:.)` -/
  | anyByteExceptLF
  /-- Any byte except `\r` and `\n`, `(?R-su:.)` -/
  | anyByteExceptCRLF
  deriving BEq, Repr, Inhabited

open Hir in
mutual

/-- A high-level intermediate representation of a regex: a kind plus its properties. -/
structure Hir where
  kind : Hir.HirKind
  props : Properties
  deriving BEq, Repr

/-- What kind of expression an `Hir` is. -/
inductive Hir.HirKind where
  /-- Matches the empty string, and so everything. -/
  | empty
  | literal (lit : Literal)
  | «class» (cls : Class)
  | look (look : Look)
  | repetition (rep : Hir.Repetition)
  | capture (cap : Hir.Capture)
  /-- At least two sub-expressions, matched one after the other. -/
  | concat (subs : Array Hir)
  /-- At least two sub-expressions; the leftmost match is preferred. -/
  | alternation (subs : Array Hir)
  deriving BEq, Repr

/-- A repetition. `?`, `*` and `+` become `{0,1}`, `{0,}` and `{1,}`; `max = none` means no
upper bound. -/
structure Hir.Repetition where
  min : UInt32
  max : Option UInt32
  greedy : Bool
  sub : Hir
  deriving BEq, Repr

/-- A capturing group. -/
structure Hir.Capture where
  index : UInt32
  name : Option String
  sub : Hir
  deriving BEq, Repr

end

namespace Hir

def properties (self : Hir) : Properties := self.props

/-- The sub-expressions of this kind, if any. -/
def HirKind.subs : HirKind → Array Hir
  | .empty | .literal _ | .class _ | .look _ => #[]
  | .repetition rep => #[rep.sub]
  | .capture cap => #[cap.sub]
  | .concat subs | .alternation subs => subs

/-- The same repetition operator around a different sub-expression. -/
def Repetition.«with» (self : Repetition) (sub : Hir) : Repetition := { self with sub }

end Hir

/-! ### Properties of each kind of expression (Rust's private `Properties` constructors) -/

namespace Hir.Properties

/-- `usize::MAX` on a 64-bit target: lengths and counts saturate here, as in Rust. -/
def usizeMax : Nat := 2 ^ 64 - 1

private def satAdd (a b : Nat) : Nat := min (a + b) usizeMax
private def satMul (a b : Nat) : Nat := min (a * b) usizeMax
private def checkedAdd (a b : Nat) : Option Nat := if a + b ≤ usizeMax then some (a + b) else none
private def checkedMul (a b : Nat) : Option Nat := if a * b ≤ usizeMax then some (a * b) else none

/-- The union of the properties of alternatives (Rust `Properties::union`). -/
def union (props : Array Properties) : Properties := Id.run do
  let fix := if props.isEmpty then LookSet.empty else LookSet.full
  let mut out : Properties := {
    minimumLen := none, maximumLen := none, lookSet := .empty,
    lookSetPrefix := fix, lookSetSuffix := fix,
    lookSetPrefixAny := .empty, lookSetSuffixAny := .empty,
    utf8 := true, explicitCapturesLen := 0,
    staticExplicitCapturesLen := props[0]?.bind (·.staticExplicitCapturesLen),
    literal := false, alternationLiteral := true }
  let mut minPoisoned := false
  let mut maxPoisoned := false
  for p in props do
    out := { out with
      lookSet := out.lookSet.union p.lookSet
      lookSetPrefix := out.lookSetPrefix.intersect p.lookSetPrefix
      lookSetSuffix := out.lookSetSuffix.intersect p.lookSetSuffix
      lookSetPrefixAny := out.lookSetPrefixAny.union p.lookSetPrefixAny
      lookSetSuffixAny := out.lookSetSuffixAny.union p.lookSetSuffixAny
      utf8 := out.utf8 && p.utf8
      explicitCapturesLen := satAdd out.explicitCapturesLen p.explicitCapturesLen
      alternationLiteral := out.alternationLiteral && p.literal }
    if out.staticExplicitCapturesLen != p.staticExplicitCapturesLen then
      out := { out with staticExplicitCapturesLen := none }
    if !minPoisoned then
      match p.minimumLen with
      | some xmin =>
        if out.minimumLen.all (xmin < ·) then out := { out with minimumLen := some xmin }
      | none => out := { out with minimumLen := none }; minPoisoned := true
    if !maxPoisoned then
      match p.maximumLen with
      | some xmax =>
        if out.maximumLen.all (xmax > ·) then out := { out with maximumLen := some xmax }
      | none => out := { out with maximumLen := none }; maxPoisoned := true
  return out

/-- An empty regex. -/
def empty : Properties := {
  minimumLen := some 0, maximumLen := some 0, lookSet := .empty, lookSetPrefix := .empty,
  lookSetSuffix := .empty, lookSetPrefixAny := .empty, lookSetSuffixAny := .empty,
  utf8 := true, explicitCapturesLen := 0, staticExplicitCapturesLen := some 0,
  literal := false, alternationLiteral := false }

/-- A literal. Rust's `Properties::literal`; renamed because `literal` is a field here. -/
def ofLiteral (lit : Literal) : Properties := { empty with
  minimumLen := some lit.bytes.size, maximumLen := some lit.bytes.size,
  utf8 := (Bstr.Utf8.validate lit.bytes).isOk, literal := true, alternationLiteral := true }

/-- A character class. -/
def «class» (cls : Class) : Properties := { empty with
  minimumLen := cls.minimumLen, maximumLen := cls.maximumLen, utf8 := cls.isUtf8 }

/-- A look-around assertion. -/
def look (look : Look) : Properties :=
  let s := LookSet.singleton look
  { empty with lookSet := s, lookSetPrefix := s, lookSetSuffix := s, lookSetPrefixAny := s,
               lookSetSuffixAny := s }

/-- A repetition. -/
def repetition (rep : Repetition) : Properties := Id.run do
  let p := rep.sub.props
  let mut out : Properties := {
    minimumLen := p.minimumLen.map (satMul · rep.min.toNat)
    maximumLen := rep.max.bind fun repMax => p.maximumLen.bind (checkedMul · repMax.toNat)
    lookSet := p.lookSet, lookSetPrefix := .empty, lookSetSuffix := .empty,
    lookSetPrefixAny := p.lookSetPrefixAny, lookSetSuffixAny := p.lookSetSuffixAny,
    utf8 := p.utf8, explicitCapturesLen := p.explicitCapturesLen,
    staticExplicitCapturesLen := p.staticExplicitCapturesLen,
    literal := false, alternationLiteral := false }
  -- A repetition that can match zero times does not require its sub-expression's looks.
  if rep.min > 0 then
    out := { out with lookSetPrefix := p.lookSetPrefix, lookSetSuffix := p.lookSetSuffix }
  if rep.min == 0 && out.staticExplicitCapturesLen.any (· > 0) then
    out := { out with staticExplicitCapturesLen := if rep.max == some 0 then some 0 else none }
  return out

/-- A capture group. -/
def capture (cap : Capture) : Properties :=
  let p := cap.sub.props
  { p with explicitCapturesLen := satAdd p.explicitCapturesLen 1,
           staticExplicitCapturesLen := p.staticExplicitCapturesLen.map (satAdd · 1),
           literal := false, alternationLiteral := false }

/-- A concatenation. -/
def concat (subs : Array Hir) : Properties := Id.run do
  let mut out : Properties := { empty with literal := true, alternationLiteral := true }
  for x in subs do
    let p := x.props
    out := { out with
      lookSet := out.lookSet.union p.lookSet
      utf8 := out.utf8 && p.utf8
      explicitCapturesLen := satAdd out.explicitCapturesLen p.explicitCapturesLen
      staticExplicitCapturesLen := do
        let len1 ← p.staticExplicitCapturesLen
        let len2 ← out.staticExplicitCapturesLen
        pure (satAdd len1 len2)
      literal := out.literal && p.literal
      alternationLiteral := out.alternationLiteral && p.alternationLiteral }
    if let some minimumLen := out.minimumLen then
      out := { out with minimumLen := p.minimumLen.map (satAdd minimumLen ·) }
    if let some maximumLen := out.maximumLen then
      out := { out with maximumLen := p.maximumLen.bind (checkedAdd maximumLen ·) }
  -- The prefix looks: every sub-expression up to the first that can match a non-empty string.
  for x in subs do
    out := { out with lookSetPrefix := out.lookSetPrefix.union x.props.lookSetPrefix,
                      lookSetPrefixAny := out.lookSetPrefixAny.union x.props.lookSetPrefixAny }
    if x.props.maximumLen.all (· > 0) then break
  -- The same for the suffix, from the end.
  for x in subs.reverse do
    out := { out with lookSetSuffix := out.lookSetSuffix.union x.props.lookSetSuffix,
                      lookSetSuffixAny := out.lookSetSuffixAny.union x.props.lookSetSuffixAny }
    if x.props.maximumLen.all (· > 0) then break
  return out

/-- An alternation. -/
def alternation (alts : Array Hir) : Properties := union (alts.map (·.props))

end Hir.Properties

/-! ### Smart constructors (Rust `impl Hir`) -/

namespace Hir

/-- The empty regex: matches the empty string, and so everywhere. -/
def empty : Hir := ⟨.empty, Properties.empty⟩

instance : Inhabited Hir := ⟨empty⟩

/-- A regex that never matches: always the empty byte class. -/
def fail : Hir :=
  let cls := Class.bytes ClassBytes.empty
  ⟨.class cls, Properties.class cls⟩

/-- A literal; the empty literal is `empty`. -/
def literal (bytes : ByteArray) : Hir :=
  if bytes.isEmpty then empty
  else let lit : Literal := ⟨bytes⟩; ⟨.literal lit, Properties.ofLiteral lit⟩

/-- A class. An empty class is `fail`, a one-member class a literal. -/
def «class» (cls : Class) : Hir :=
  if cls.isEmpty then fail
  else match cls.literal with
    | some bytes => literal bytes
    | none => ⟨.class cls, Properties.class cls⟩

def look (look : Look) : Hir := ⟨.look look, Properties.look look⟩

/-- A repetition. `e{0}` is `empty`, `e{1}` is `e`, and a sub-expression that only matches
the empty string is repeated at most once. -/
def repetition (rep : Repetition) : Hir :=
  let rep := if rep.sub.props.maximumLen == some 0 then
      { rep with min := min rep.min 1, max := some (match rep.max with
                                                      | some n => min n 1
                                                      | none => 1) }
    else rep
  if rep.min == 0 && rep.max == some 0 then empty
  else if rep.min == 1 && rep.max == some 1 then rep.sub
  else ⟨.repetition rep, Properties.repetition rep⟩

def capture (cap : Capture) : Hir := ⟨.capture cap, Properties.capture cap⟩

/-- A concatenation: nested concatenations are flattened, adjacent literals merged, empty
expressions dropped; zero members give `empty`, one gives that member. -/
def concat (subs : Array Hir) : Hir := Id.run do
  let mut new : Array Hir := #[]
  let mut priorLit : Option ByteArray := none
  for sub in subs do
    match sub.kind with
    | .literal ⟨bytes⟩ => priorLit := some ((priorLit.getD .empty) ++ bytes)
    | .concat subs2 =>
      for sub2 in subs2 do
        match sub2.kind with
        | .literal ⟨bytes⟩ => priorLit := some ((priorLit.getD .empty) ++ bytes)
        | _ =>
          if let some prior := priorLit then
            new := new.push (literal prior)
            priorLit := none
          new := new.push sub2
    | .empty => pure ()
    | _ =>
      if let some prior := priorLit then
        new := new.push (literal prior)
        priorLit := none
      new := new.push sub
  if let some prior := priorLit then
    new := new.push (literal prior)
  match new with
  | #[] => return empty
  | #[x] => return x
  | _ => return ⟨.concat new, Properties.concat new⟩

/-- The union of classes, as a Unicode class, if every expression is a Unicode class or an
ASCII byte class. -/
def classChars (hirs : Array Hir) : Option Class := do
  let mut cls := ClassUnicode.new #[]
  for hir in hirs do
    match hir.kind with
    | .class (.unicode cls2) => cls := cls.union cls2
    | .class (.bytes cls2) => cls := cls.union (← cls2.toUnicodeClass)
    | _ => failure
  return .unicode cls

/-- The union of classes, as a byte class, if every expression is a byte class or an ASCII
Unicode class. -/
def classBytes (hirs : Array Hir) : Option Class := do
  let mut cls := ClassBytes.new #[]
  for hir in hirs do
    match hir.kind with
    | .class (.unicode cls2) => cls := cls.union (← cls2.toByteClass)
    | .class (.bytes cls2) => cls := cls.union cls2
    | _ => failure
  return .bytes cls

/-- The scalar values, if every expression is a literal of exactly one scalar value. -/
def singletonChars (hirs : Array Hir) : Option (Array Char) :=
  hirs.mapM fun hir => do
    let .literal ⟨bytes⟩ := hir.kind | failure
    let (some ch, _) := Bstr.Utf8.decode bytes | failure
    if bytes.size != ch.utf8Size then failure
    return ch

/-- The bytes, if every expression is a literal of exactly one byte. -/
def singletonBytes (hirs : Array Hir) : Option (Array UInt8) :=
  hirs.mapM fun hir => do
    let .literal ⟨bytes⟩ := hir.kind | failure
    if bytes.size != 1 then failure
    return bytes[0]!

/-- The number of nodes of an HIR, its properties not counted. Lean only: the fuel of
`alternation` (each level of `liftCommonPrefix` takes at least one node from every branch, and
`concat` and the flattening of nested alternations add none). -/
def nodeCount : Hir → Nat
  | ⟨.repetition ⟨_, _, _, sub⟩, _⟩ | ⟨.capture ⟨_, _, sub⟩, _⟩ => sub.nodeCount + 1
  | ⟨.concat subs, _⟩ | ⟨.alternation subs, _⟩ => subs.foldl (fun n h => n + h.nodeCount) 1
  | _ => 1

/-! ### `eqb`: the derived `==`, total (PLAN.md P20.6) -/

deriving instance DecidableEq for ClassUnicodeRange
deriving instance DecidableEq for ClassBytesRange
deriving instance DecidableEq for Look
deriving instance DecidableEq for LookSet
deriving instance DecidableEq for Properties

/-- The derived `==` on classes: the ranges only, as `IntervalSet`'s `BEq` compares them. -/
def Class.eqb : Class → Class → Bool
  | .unicode a, .unicode b => decide (a.set.ranges = b.set.ranges)
  | .bytes a, .bytes b => decide (a.set.ranges = b.set.ranges)
  | _, _ => false

mutual
/-- The derived `==` on `Hir`, written out so that it is total and proofs can read it: the
derived one is `opaque` (PLAN.md P20.6). `liftCommonPrefixGo` compares with it. -/
def eqb : Hir → Hir → Bool
  | ⟨k1, p1⟩, ⟨k2, p2⟩ => HirKind.eqb k1 k2 && decide (p1 = p2)
/-- `eqb` on kinds. -/
def HirKind.eqb : HirKind → HirKind → Bool
  | .empty, .empty => true
  | .literal a, .literal b => decide (a.bytes = b.bytes)
  | .class a, .class b => a.eqb b
  | .look a, .look b => decide (a = b)
  | .repetition ⟨m1, x1, g1, s1⟩, .repetition ⟨m2, x2, g2, s2⟩ =>
    decide (m1 = m2) && decide (x1 = x2) && g1 == g2 && eqb s1 s2
  | .capture ⟨i1, n1, s1⟩, .capture ⟨i2, n2, s2⟩ => decide (i1 = i2) && decide (n1 = n2) && eqb s1 s2
  | .concat a, .concat b => eqbList a.toList b.toList
  | .alternation a, .alternation b => eqbList a.toList b.toList
  | _, _ => false
/-- `eqb` on lists, member by member. -/
def eqbList : List Hir → List Hir → Bool
  | [], [] => true
  | x :: xs, y :: ys => eqb x y && eqbList xs ys
  | _, _ => false
end

mutual

/-- `alternation` with its fuel (`nodeCount`); `fuel = 0` only stops the lifting of a common
prefix, which leaves an alternation that matches the same. -/
def alternationGo (fuel : Nat) (subs : Array Hir) : Hir := Id.run do
  let mut new : Array Hir := #[]
  for sub in subs do
    match sub.kind with
    | .alternation subs2 => new := new ++ subs2
    | _ => new := new.push sub
  -- Not `match new with | #[] | #[x]`: Lean derives no equation for that match here.
  if new.size == 0 then return fail
  if new.size == 1 then return new[0]!
  if let some singletons := singletonChars new then
    return «class» (.unicode (.new (singletons.map fun ch => ⟨ch, ch⟩)))
  if let some singletons := singletonBytes new then
    return «class» (.bytes (.new (singletons.map fun b => ⟨b, b⟩)))
  if let some cls := classChars new then return «class» cls
  if let some cls := classBytes new then return «class» cls
  if let some hir := liftCommonPrefixGo fuel new then return hir
  return ⟨.alternation new, Properties.alternation new⟩
termination_by (fuel, 1)

/-- `liftCommonPrefix` with its fuel. -/
def liftCommonPrefixGo (fuel : Nat) (hirs : Array Hir) : Option Hir := do
  let fuel + 1 := fuel | failure
  if hirs.size ≤ 1 then failure
  let .concat first := hirs[0]!.kind | failure
  if first.isEmpty then failure
  let mut len := first.size
  for h in hirs[1:] do
    let .concat xs := h.kind | failure
    let mut common := 0
    while common < len && common < xs.size && eqb first[common]! xs[common]! do
      common := common + 1
    len := common
    if len == 0 then failure
  let suffixAlts := hirs.map fun h => match h.kind with
    | .concat xs => concat (xs.extract len xs.size)
    | _ => panic! "lift_common_prefix: not a concat" -- unreachable: every branch was checked above
  return concat ((first.extract 0 len).push (alternationGo fuel suffixAlts))
termination_by (fuel, 0)

end

/-- An alternation: nested alternations are flattened; zero members give `fail`, one gives
that member; alternations of one-scalar literals, one-byte literals or classes become one
class; a common prefix of concatenations is factored out. -/
def alternation (subs : Array Hir) : Hir :=
  -- ponytail: fuel in place of a measure; it cannot run out (see `nodeCount`). The upgrade is
  -- a proof that `liftCommonPrefix` lowers the branches' total `nodeCount`.
  alternationGo (subs.foldl (fun n h => n + h.nodeCount) 1) subs

/-- If every branch is a concatenation and they share a non-empty prefix, the equivalent
`prefix(?:suffix1|suffix2|...)`. Rust returns the unchanged branches on failure; here the
caller still has them, so failure is `none`. -/
def liftCommonPrefix (hirs : Array Hir) : Option Hir :=
  liftCommonPrefixGo (hirs.foldl (fun n h => n + h.nodeCount) 1) hirs

/-- The class for a flavour of `.`. -/
def dot : Dot → Hir
  | .anyChar => «class» (.unicode (.new #[.new '\x00' (Char.ofNat 0x10FFFF)]))
  | .anyByte => «class» (.bytes (.new #[.new 0 0xFF]))
  | .anyCharExcept ch => «class» (.unicode (ClassUnicode.new #[.new ch ch]).negate)
  | .anyCharExceptLF =>
    «class» (.unicode (.new #[.new '\x00' '\x09', .new '\x0B' (Char.ofNat 0x10FFFF)]))
  | .anyCharExceptCRLF =>
    «class» (.unicode (.new #[.new '\x00' '\x09', .new '\x0B' '\x0C',
      .new '\x0E' (Char.ofNat 0x10FFFF)]))
  | .anyByteExcept b => «class» (.bytes (ClassBytes.new #[.new b b]).negate)
  | .anyByteExceptLF => «class» (.bytes (.new #[.new 0 0x09, .new 0x0B 0xFF]))
  | .anyByteExceptCRLF => «class» (.bytes (.new #[.new 0 0x09, .new 0x0B 0x0C, .new 0x0E 0xFF]))

end Hir

end Leangrep.RegexSyntax
