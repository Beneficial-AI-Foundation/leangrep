import Leangrep.RegexSyntax.Ast
import Leangrep.RegexSyntax.Hir.Interval

/-!
Port of `regex-syntax-0.8.11/src/hir/mod.rs`. So far (P1.3) the types with their small
methods: `Hir`, `HirKind`, `Literal`, `Class`, `ClassUnicode`, `ClassBytes`, the range types,
`Look`, `LookSet`, `Repetition`, `Capture`, `Dot`, `Properties`, and the HIR error type. The
class operations (P2.6), the smart constructors (P2.9) and the computation of `Properties`
(P2.10) come later.

Names: the HIR type is `Leangrep.RegexSyntax.Hir`, and the other types of Rust's `hir`
module live in its namespace (`Hir.HirKind`, `Hir.Look`, `Hir.ClassUnicode`, ...). Rust names
that are Lean keywords are declared with `«»` (`Look.end`, `HirKind.class`,
`Repetition.with`) and used without them.

Deliberate differences from Rust:
- `Hir`'s fields are public. Build values with the smart constructors (P2.9) only, which
  keep the invariants (no `concat` or `alternation` with fewer than two members, and so on).
- `Properties` is a plain structure; Rust boxes it and exposes it through accessors.
- `u32` fields are `UInt32`, `usize` fields are `Nat`.
- Not ported: the `Drop` impl, `Debug` formats other than `LookSet`'s, `memory_usage`.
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

instance : Inhabited Hir := ⟨⟨.empty, default⟩⟩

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

end Leangrep.RegexSyntax
