import CODE.Leangrep.RegexSyntax.Hir
import CODE.Leangrep.RegexSyntax.Rank

/-!
Port of `regex-syntax-0.8.11/src/hir/literal.rs`: `Seq`, `Literal`, `PreferenceTrie` and
`rank` (lines 669 to 2322, P12.4a), and `Extractor` and `ExtractKind` (lines 1 to 668,
P12.4b).

Names. Rust's `hir::literal::Literal` and `hir::literal::Seq` live in the namespace
`Leangrep.RegexSyntax.Hir.Literal`, the module's path. That is also the namespace of the HIR
node `Hir.Literal` (Rust's `hir::Literal`), so the extracted literal is written
`Hir.Literal.Literal` from outside. Inside the namespace, `Literal` is the extracted one.
Rust's constructor `Literal::exact` clashes with the field `exact` (Rust's private field,
read by `is_exact`), so by D-021 it is `Literal.exact?`; `Literal::inexact` is
`Literal.inexact`. `From<u8>` and `From<char>` are `Literal.ofByte` and `Literal.ofChar`;
`Seq::from_iter` is `Seq.fromIter`. Rust's `Seq::literals()` is the field `literals`.

Deliberate differences from Rust:
- Every operation returns the new value instead of updating `self` in place. Rust's
  `cross_forward`, `cross_reverse`, `union` and `union_into_empty` also drain `other`, whose
  literals no caller reads afterwards (checked at each call in `hir/literal.rs`,
  `util/prefilter/mod.rs`, `meta/reverse_inner.rs` and grep-regex's `literal.rs`; the last
  reads only its own `TSeq.prefix` flag of `other` after `union`), so here
  `other` is an ordinary argument and the drain is not modelled; the doc examples' checks
  that `other` is empty afterwards are not ported. `cross_preamble` returns the finished
  sequence or both literal arrays.
- `Literal`'s bytes are a `ByteArray`; its order (Rust's derived `Ord`) is the bytes'
  lexicographic order, then `exact` (`false` first), as `Literal.lt`.
- `optimize_by_preference`'s `assert_eq!(Some(1), self.len())` is not checked: it holds by
  the definition of a common prefix, and a pure function has nowhere to report it.
- `optimize_by_preference`'s `prefix` parameter is `forPrefix` (`prefix` is a Lean keyword;
  the trie's field `matches` is written `«matches»` where it is declared, D-021).
- Declarations run `rank`, `Literal`, `PreferenceTrie`, `Seq`, `ExtractKind`, `Extractor`,
  the reverse of Rust's order, because Lean needs each defined before use.
- `Extractor` is a structure whose field defaults are `Extractor::new()`; Rust's setters
  (`kind`, `limit_class`, ...) are its fields. `ExtractKind::Prefix` is `ExtractKind.«prefix»`
  (D-021). The `assert!`s in `cross` and `union` (the result has at most `limit_total`
  literals) are not checked, as in `optimize_by_preference`. `class_over_limit_*` sums the
  range lengths without Rust's early exit (same result). A Unicode class's literals skip the
  surrogates, as Rust's `char` range does; its length counts them, as Rust's does.
- `PreferenceTrie.insert` finds a transition by a linear scan of the sorted transitions,
  where Rust binary-searches; the insertion point and result are the same.

Entry points the later tasks use (from a scan of the reference):
- P12.4b (`hir/literal.rs`'s `Extractor`): `Seq.empty`, `Seq.infinite`, `Seq.singleton`,
  `Literal.exact?`, `Literal.ofByte`, `Literal.ofChar`, `Seq.push`, `Seq.makeInexact`,
  `Seq.makeInfinite`, `Seq.isInexact`, `Seq.isFinite`, `Seq.len`, `Seq.maxCrossLen`,
  `Seq.maxUnionLen`, `Seq.crossForward`, `Seq.crossReverse`, `Seq.union`, `Seq.dedup`,
  `Seq.keepFirstBytes`, `Seq.keepLastBytes`.
- `regex-automata`'s `util/prefilter/mod.rs`: `Seq.empty`, `Seq.union`, `Seq.sort`,
  `Seq.dedup`, `Seq.literals`, `Seq.len`, `Seq.isEmpty`, `Seq.isExact`,
  `Seq.optimizeForPrefixByPreference`, `Seq.optimizeForSuffixByPreference`,
  `Literal.asBytes`, `Literal.isExact`; its `memchr.rs`, `memmem.rs`, `byteset.rs` read
  `Seq.len` and the literals' bytes.
- `meta/strategy.rs`: `Seq.literals`, `Seq.len`, `Seq.isEmpty`, `Seq.isExact`,
  `Seq.longestCommonSuffix`; `meta/reverse_inner.rs`: `Seq.literals`, `Seq.len`,
  `Seq.makeInexact`, `Seq.optimizeForPrefixByPreference`.
- grep-regex's `literal.rs`: `Seq.empty`, `Seq.infinite`, `Seq.singleton`, `Seq.new`,
  `Seq.fromIter`, `Literal.exact?`, `Literal.inexact`, `Literal.ofByte`, `Seq.push`,
  `Seq.literals`, `Seq.len`, `Seq.isEmpty`, `Seq.isFinite`, `Seq.isExact`, `Seq.isInexact`,
  `Seq.makeInexact`, `Seq.makeInfinite`, `Seq.crossForward`, `Seq.union`, `Seq.dedup`,
  `Seq.sort`, `Seq.keepFirstBytes`, `Seq.maxCrossLen`, `Seq.maxUnionLen`,
  `Seq.minLiteralLen`, `Seq.maxLiteralLen`, `Seq.optimizeForPrefixByPreference`,
  `Literal.asBytes`, `rank`.
-/
namespace Leangrep.RegexSyntax.Hir.Literal

/-- `rank`: the background frequency rank of `byte` (0 = rarest, 255 = most common). -/
def rank (byte : UInt8) : UInt8 :=
  Rank.BYTE_FREQUENCIES.get! byte.toNat

/-- A single literal extracted from an HIR: its bytes, and whether it is exact (untrimmed,
so it may still be extended, and leads to a match state if exact after the whole HIR). -/
structure Literal where
  bytes : ByteArray
  exact : Bool
  deriving Inhabited

namespace Literal

instance : BEq Literal := ⟨fun a b => a.exact == b.exact && a.bytes.data == b.bytes.data⟩

/-- Rust's derived `Ord`: the bytes lexicographically, then `exact` (`false` first). -/
def lt (a b : Literal) : Bool :=
  go 0
where
  go (i : Nat) : Bool :=
    if h : i < a.bytes.size then
      if h' : i < b.bytes.size then
        let x := a.bytes[i]
        let y := b.bytes[i]
        if x < y then true else if y < x then false else go (i + 1)
      else false
    else if i < b.bytes.size then true
    else !a.exact && b.exact
  termination_by a.bytes.size - i

/-- The `Debug` form: `E("foo")` or `I("foo")`, bytes outside printable ASCII as `\xNN`. -/
instance : Repr Literal where
  reprPrec l _ :=
    let hex (n : Nat) := String.ofList (Nat.toDigits 16 n)
    let body := l.bytes.foldl (init := "") fun s b =>
      if b == 0x22 || b == 0x5C then s ++ "\\" ++ (Char.ofNat b.toNat).toString
      else if 0x20 ≤ b && b < 0x7F then s.push (Char.ofNat b.toNat)
      else s ++ "\\x" ++ (if b < 16 then "0" else "") ++ hex b.toNat
    s!"{if l.exact then "E" else "I"}(\"{body}\")"

/-- `Literal::exact`. -/
def exact? (bytes : ByteArray) : Literal := { bytes, exact := true }

/-- `Literal::inexact`. -/
def inexact (bytes : ByteArray) : Literal := { bytes, exact := false }

/-- `From<u8>`. -/
def ofByte (byte : UInt8) : Literal := exact? ⟨#[byte]⟩

/-- `From<char>`: the character's UTF-8 encoding. -/
def ofChar (ch : Char) : Literal := exact? (String.singleton ch).toUTF8

def asBytes (self : Literal) : ByteArray := self.bytes
def intoBytes (self : Literal) : ByteArray := self.bytes
def len (self : Literal) : Nat := self.bytes.size
def isEmpty (self : Literal) : Bool := self.len == 0
def isExact (self : Literal) : Bool := self.exact
def makeInexact (self : Literal) : Literal := { self with exact := false }

def reverse (self : Literal) : Literal := { self with bytes := ⟨self.bytes.data.reverse⟩ }

/-- Append `lit`'s bytes; a no-op on an inexact literal. -/
def extend (self lit : Literal) : Literal :=
  if !self.isExact then self else { self with bytes := self.bytes ++ lit.bytes }

/-- Keep the first `len` bytes; a trimmed literal becomes inexact. -/
def keepFirstBytes (self : Literal) (len : Nat) : Literal :=
  if len ≥ self.len then self
  else { bytes := self.bytes.extract 0 len, exact := false }

/-- Keep the last `len` bytes; a trimmed literal becomes inexact. -/
def keepLastBytes (self : Literal) (len : Nat) : Literal :=
  if len ≥ self.len then self
  else { bytes := self.bytes.extract (self.len - len) self.len, exact := false }

/-- Whether this literal is likely to match so often that it makes a poor prefilter. -/
def isPoisonous (self : Literal) : Bool :=
  self.isEmpty || (self.len == 1 && rank self.bytes[0]! ≥ 250)

end Literal

/-- A "preference" trie: rejects a literal that can never match in a leftmost-first search
because a literal inserted earlier is a prefix of it. Each state is its sorted sparse
transitions. `matches[sid]` is the 1-based index of the literal ending at `sid`. -/
structure PreferenceTrie where
  states : Array (Array (UInt8 × Nat)) := #[]
  «matches» : Array (Option Nat) := #[]
  nextLiteralIndex : Nat := 1

namespace PreferenceTrie

/-- Create a new empty state and return its id. -/
def createState (self : PreferenceTrie) : Nat × PreferenceTrie :=
  (self.states.size, { self with states := self.states.push #[], «matches» := self.matches.push none })

/-- The root state's id, creating it if needed. -/
def root (self : PreferenceTrie) : Nat × PreferenceTrie :=
  if !self.states.isEmpty then (0, self) else self.createState

/-- `.ok idx` if `bytes` is accepted (its literal index), `.error idx` with the index of the
literal already in the trie that is a prefix of `bytes`. -/
def insert (self : PreferenceTrie) (bytes : ByteArray) : Except Nat Nat × PreferenceTrie := Id.run do
  let (root, trie) := self.root
  let mut trie := trie
  let mut prev := root
  if let some idx := trie.matches[prev]! then return (.error idx, trie)
  for b in bytes do
    let trans := trie.states[prev]!
    -- ponytail: linear scan where Rust binary-searches, O(fan-out) per byte; binary-search
    -- `trans` by byte if a profile ever shows it (extraction limits keep tries small)
    match trans.findIdx? (·.1 ≥ b) with
    | some i =>
      if trans[i]!.1 == b then
        prev := trans[i]!.2
        if let some idx := trie.matches[prev]! then return (.error idx, trie)
        continue
      let (next, t) := trie.createState
      trie := { t with states := t.states.set! prev (trans.insertIdx! i (b, next)) }
      prev := next
    | none =>
      let (next, t) := trie.createState
      trie := { t with states := t.states.set! prev (trans.push (b, next)) }
      prev := next
  let idx := trie.nextLiteralIndex
  trie := { trie with nextLiteralIndex := idx + 1, «matches» := trie.matches.set! prev (some idx) }
  return (.ok idx, trie)

/-- Minimize `literals` while preserving preference order. Unless `keepExact`, a literal
that rejected a later one becomes inexact. -/
def minimize (literals : Array Literal) (keepExact : Bool) : Array Literal := Id.run do
  let mut trie : PreferenceTrie := {}
  let mut kept := #[]
  let mut makeInexact := #[]
  for lit in literals do
    let (r, t) := trie.insert lit.asBytes
    trie := t
    match r with
    | .ok _ => kept := kept.push lit
    | .error i => if !keepExact then makeInexact := makeInexact.push (i - 1)
  for i in makeInexact do
    kept := kept.modify i Literal.makeInexact
  return kept

end PreferenceTrie

/-- A sequence of literals: a union in which order matters (preference order). `none` is
the infinite sequence (any literal); `some #[]` the empty one (never matches), distinct from
`some #[E("")]` (matches everywhere). -/
structure Seq where
  literals : Option (Array Literal)
  deriving BEq, Inhabited

namespace Seq

instance : Repr Seq where
  reprPrec s _ := match s.literals with
    | none => "Seq[∞]"
    | some lits => "Seq[" ++ ", ".intercalate (lits.toList.map (toString ∘ repr)) ++ "]"

def empty : Seq := ⟨some #[]⟩
def infinite : Seq := ⟨none⟩
def singleton (lit : Literal) : Seq := ⟨some #[lit]⟩

/-- Push `lit` at the end, unless the sequence is infinite or ends with `lit` already. -/
def push (self : Seq) (lit : Literal) : Seq :=
  match self.literals with
  | none => self
  | some lits => if lits.back? == some lit then self else ⟨some (lits.push lit)⟩

/-- `FromIterator<Literal>`: push each literal onto the empty sequence. -/
def fromIter (lits : Array Literal) : Seq := lits.foldl push empty

/-- `Seq::new`: exact literals of the given byte strings. -/
def new (bytes : Array ByteArray) : Seq := fromIter (bytes.map Literal.exact?)

def makeInexact (self : Seq) : Seq := ⟨self.literals.map (·.map Literal.makeInexact)⟩
def makeInfinite (_ : Seq) : Seq := infinite

def isFinite (self : Seq) : Bool := self.literals.isSome
def len (self : Seq) : Option Nat := self.literals.map (·.size)
def isEmpty (self : Seq) : Bool := self.len == some 0
def isExact (self : Seq) : Bool := self.literals.any (·.all Literal.isExact)
def isInexact (self : Seq) : Bool := self.literals.all (·.all (!·.isExact))

def maxUnionLen (self other : Seq) : Option Nat := do
  return (← self.len) + (← other.len)

def maxCrossLen (self other : Seq) : Option Nat := do
  return (← self.len) * (← other.len)

def minLiteralLen (self : Seq) : Option Nat := do
  let lits ← self.literals
  lits.foldl (fun m l => some (m.elim l.len (min · l.len))) none

def maxLiteralLen (self : Seq) : Option Nat := do
  let lits ← self.literals
  lits.foldl (fun m l => some (m.elim l.len (max · l.len))) none

/-- Merge adjacent literals with equal bytes; the one kept is inexact if either was. -/
def dedup (self : Seq) : Seq :=
  ⟨self.literals.map fun lits => lits.foldl (init := #[]) fun out lit =>
    match out.back? with
    | some prev =>
      if prev.bytes.data == lit.bytes.data then
        out.set! (out.size - 1) { prev with exact := prev.exact && lit.exact }
      else out.push lit
    | none => out.push lit⟩

/-- `cross_preamble`: the infinite cases of both crosses. `.inl` is the finished result;
`.inr` the two literal arrays to cross. -/
def crossPreamble (self other : Seq) : Seq ⊕ (Array Literal × Array Literal) :=
  match other.literals with
  | none =>
    -- A sequence with the empty string crossed with "any literal" is "any literal".
    .inl (if self.minLiteralLen == some 0 then infinite else self.makeInexact)
  | some lits2 =>
    match self.literals with
    | none => .inl self
    | some lits1 => .inr (lits1, lits2)

/-- The cross product with `other` appended to each exact literal of `self`. -/
def crossForward (self other : Seq) : Seq :=
  match self.crossPreamble other with
  | .inl s => s
  | .inr (lits1, lits2) =>
    let out := lits1.foldl (init := Array.mkEmpty (lits1.size * lits2.size)) fun out selflit =>
      if !selflit.isExact then out.push selflit
      else lits2.foldl (init := out) fun out otherlit =>
        let newlit := ((Literal.exact? .empty).extend selflit).extend otherlit
        out.push (if !otherlit.isExact then newlit.makeInexact else newlit)
    dedup ⟨some out⟩

/-- The cross product with `other` prepended to each exact literal of `self` (suffixes).
The outer loop is `other`; an inexact literal of `self` is kept once, on the first pass. -/
def crossReverse (self other : Seq) : Seq :=
  match self.crossPreamble other with
  | .inl s => s
  | .inr (selflits, lits2) => Id.run do
    let mut out := Array.mkEmpty (selflits.size * lits2.size)
    for h : i in [0:lits2.size] do
      let otherlit := lits2[i]
      for selflit in selflits do
        if !selflit.isExact then
          if i == 0 then out := out.push selflit
          continue
        let newlit := ((Literal.exact? .empty).extend otherlit).extend selflit
        out := out.push (if !otherlit.isExact then newlit.makeInexact else newlit)
    return dedup ⟨some out⟩

/-- Union `other` into this sequence, at the end. -/
def union (self other : Seq) : Seq :=
  match other.literals with
  | none => infinite
  | some lits2 =>
    match self.literals with
    | none => self
    | some lits1 => dedup ⟨some (lits1 ++ lits2)⟩

/-- Union `other` into this sequence at the position of its first empty literal, removing
the empty literals. A no-op without an empty literal. -/
def unionIntoEmpty (self other : Seq) : Seq :=
  match self.literals with
  | none => self
  | some lits1 =>
    match lits1.findIdx? Literal.isEmpty with
    | none => self
    | some firstEmpty =>
      match other.literals with
      | none => infinite
      | some lits2 =>
        -- Removing the empties first keeps `firstEmpty` right: none comes before it.
        let rest := lits1.filter (!·.isEmpty)
        dedup ⟨some (rest.extract 0 firstEmpty ++ lits2 ++ rest.extract firstEmpty rest.size)⟩

/-- Sort the literals in `Literal`'s order. Equal literals are identical, so stability
does not matter. -/
def sort (self : Seq) : Seq := ⟨self.literals.map (·.qsort Literal.lt)⟩

/-- Reverse the bytes of every literal; the order of the sequence is kept. -/
def reverseLiterals (self : Seq) : Seq := ⟨self.literals.map (·.map Literal.reverse)⟩

/-- Remove duplicates and literals that can never match in a preference-order search; a
literal kept in place of another becomes inexact. -/
def minimizeByPreference (self : Seq) : Seq :=
  ⟨self.literals.map (PreferenceTrie.minimize · false)⟩

def keepFirstBytes (self : Seq) (len : Nat) : Seq :=
  ⟨self.literals.map (·.map (·.keepFirstBytes len))⟩

def keepLastBytes (self : Seq) (len : Nat) : Seq :=
  ⟨self.literals.map (·.map (·.keepLastBytes len))⟩

/-- The longest common prefix, or `none` if the sequence is infinite or empty. -/
def longestCommonPrefix (self : Seq) : Option ByteArray := do
  let lits ← self.literals
  let base ← lits[0]? |>.map (·.asBytes)
  let mut len := base.size
  for m in lits.extract 1 lits.size do
    let b := m.asBytes
    let mut n := 0
    while n < len && n < b.size && b[n]! == base[n]! do n := n + 1
    len := n
    if len == 0 then return .empty
  return base.extract 0 len

/-- The longest common suffix, or `none` if the sequence is infinite or empty. -/
def longestCommonSuffix (self : Seq) : Option ByteArray := do
  let lits ← self.literals
  let base ← lits[0]? |>.map (·.asBytes)
  let mut len := base.size
  for m in lits.extract 1 lits.size do
    let b := m.asBytes
    let mut n := 0
    while n < len && n < b.size && b[b.size - 1 - n]! == base[base.size - 1 - n]! do n := n + 1
    len := n
    if len == 0 then return .empty
  return base.extract (base.size - len) base.size

/-- The heuristics shared by both `optimize_for_*_by_preference`. Run once extraction is
complete. -/
def optimizeByPreference (self : Seq) (forPrefix : Bool) : Seq := Id.run do
  let some origlen := self.len | return self
  -- An empty string matches everywhere: no prefilter can help.
  if self.minLiteralLen == some 0 then return infinite
  let mut self := self
  -- Start from the smallest sequence, keeping exactness (extraction is over).
  if forPrefix then
    self := ⟨self.literals.map (PreferenceTrie.minimize · true)⟩
  let fix := if forPrefix then self.longestCommonPrefix else self.longestCommonSuffix
  if let some fix := fix then
    -- A short common prefix starting with a rare byte: keep that byte only (memchr).
    if forPrefix && origlen > 1 && fix.size ≥ 1 && fix.size ≤ 3 && rank fix[0]! < 200 then
      return (self.keepFirstBytes 1).dedup
    let isfast := self.isExact && self.len.any (· ≤ 16)
    let usefix := fix.size > 4 || (fix.size > 1 && !isfast)
    if usefix then
      self := (if forPrefix then self.keepFirstBytes fix.size else self.keepLastBytes fix.size).dedup
  -- Keep the exact sequence to fall back on if the shrinking below turns out poorly.
  let exact : Option Seq := if self.isExact then some self else none
  -- (keep, limit): above `limit` literals, keep `keep` bytes of each and minimize.
  for (keep, limit) in [(5, 10), (4, 10), (3, 64), (2, 64), (1, 10)] do
    let some len := self.len | break
    if len ≤ limit then break
    self := if forPrefix then self.keepFirstBytes keep else self.keepLastBytes keep
    if forPrefix then
      self := ⟨self.literals.map (PreferenceTrie.minimize · true)⟩
  -- A poisonous literal (short and common) makes a prefilter with many false positives.
  if let some lits := self.literals then
    if lits.any Literal.isPoisonous then self := infinite
  if let some exact := exact then
    if !self.isFinite then return exact
    if self.minLiteralLen.all (· ≤ 2) then return exact
    if self.len.all (· > 64) then return exact
  return self

def optimizeForPrefixByPreference (self : Seq) : Seq := self.optimizeByPreference true
def optimizeForSuffixByPreference (self : Seq) : Seq := self.optimizeByPreference false

end Seq

/-- `ExtractKind`: extract prefix or suffix literals. -/
inductive ExtractKind where
  | «prefix»
  | suffix
  deriving BEq, Repr, Inhabited

def ExtractKind.isPrefix (self : ExtractKind) : Bool := self == .prefix
def ExtractKind.isSuffix (self : ExtractKind) : Bool := self == .suffix

/-- `Extractor`: pulls a `Seq` of prefix or suffix literals out of an `Hir`, within limits on
class size, repetition, literal length and the number of literals. -/
structure Extractor where
  kind : ExtractKind := .prefix
  limitClass : Nat := 10
  limitRepeat : Nat := 10
  limitLiteralLen : Nat := 100
  limitTotal : Nat := 250
  deriving Repr, Inhabited

namespace Extractor

def new : Extractor := {}

def enforceLiteralLen (self : Extractor) (seq : Seq) : Seq :=
  match self.kind with
  | .prefix => seq.keepFirstBytes self.limitLiteralLen
  | .suffix => seq.keepLastBytes self.limitLiteralLen

def cross (self : Extractor) (seq1 seq2 : Seq) : Seq :=
  let seq2 := if (seq1.maxCrossLen seq2).any (· > self.limitTotal) then seq2.makeInfinite
    else seq2
  let seq1 := match self.kind with
    | .suffix => seq1.crossReverse seq2
    | .prefix => seq1.crossForward seq2
  self.enforceLiteralLen seq1

def union (self : Extractor) (seq1 seq2 : Seq) : Seq := Id.run do
  let mut seq1 := seq1
  let mut seq2 := seq2
  if (seq1.maxUnionLen seq2).any (· > self.limitTotal) then
    -- Trim to 4 bytes (Teddy's longest literal) to make room before giving up.
    match self.kind with
    | .prefix =>
      seq1 := seq1.keepFirstBytes 4
      seq2 := seq2.keepFirstBytes 4
    | .suffix =>
      seq1 := seq1.keepLastBytes 4
      seq2 := seq2.keepLastBytes 4
    seq1 := seq1.dedup
    seq2 := seq2.dedup
    if (seq1.maxUnionLen seq2).any (· > self.limitTotal) then
      seq2 := seq2.makeInfinite
  return seq1.union seq2

def classOverLimitUnicode (self : Extractor) (cls : Hir.ClassUnicode) : Bool :=
  cls.ranges.foldl (· + ·.len) 0 > self.limitClass

def classOverLimitBytes (self : Extractor) (cls : Hir.ClassBytes) : Bool :=
  cls.ranges.foldl (· + ·.len) 0 > self.limitClass

def extractClassUnicode (self : Extractor) (cls : Hir.ClassUnicode) : Seq := Id.run do
  if self.classOverLimitUnicode cls then return Seq.infinite
  let mut seq := Seq.empty
  for r in cls.ranges do
    for c in [r.start.toNat:r.end.toNat + 1] do
      if c < 0xD800 || 0xDFFF < c then
        seq := seq.push (Literal.ofChar (Char.ofNat c))
  return self.enforceLiteralLen seq

def extractClassBytes (self : Extractor) (cls : Hir.ClassBytes) : Seq := Id.run do
  if self.classOverLimitBytes cls then return Seq.infinite
  let mut seq := Seq.empty
  for r in cls.ranges do
    for b in [r.start.toNat:r.end.toNat + 1] do
      seq := seq.push (Literal.ofByte b.toUInt8)
  return self.enforceLiteralLen seq

/-- Reversing an array keeps its size measure: the termination of `extract`, which reads a
concatenation backwards for a suffix extractor. -/
private theorem sizeOf_reverse {α : Type} [SizeOf α] (xs : Array α) :
    sizeOf xs.reverse = sizeOf xs := by
  have aux : ∀ (l acc : List α), sizeOf (l.reverseAux acc) + 1 = sizeOf l + sizeOf acc := by
    intro l
    induction l with
    | nil => intro acc; simp; omega
    | cons a l ih => intro acc; simp only [List.reverseAux, ih]; simp; omega
  rcases xs with ⟨l⟩
  have h := aux l []
  have e : l.reverse = l.reverseAux [] := rfl
  have one : sizeOf ([] : List α) = 1 := rfl
  rw [List.reverse_toArray, Array.mk.sizeOf_spec, Array.mk.sizeOf_spec, e]
  omega

mutual

/-- `Extractor::extract`. -/
def extract (self : Extractor) (hir : Hir) : Seq :=
  match hir with
  | ⟨.empty, _⟩ | ⟨.look _, _⟩ => Seq.singleton (Literal.exact? .empty)
  | ⟨.literal lit, _⟩ => self.enforceLiteralLen (Seq.singleton (Literal.exact? lit.bytes))
  | ⟨.class (.unicode cls), _⟩ => self.extractClassUnicode cls
  | ⟨.class (.bytes cls), _⟩ => self.extractClassBytes cls
  | ⟨.repetition rep, _⟩ => self.extractRepetition rep
  | ⟨.capture ⟨_, _, sub⟩, _⟩ => self.extract sub
  | ⟨.concat hirs, _⟩ => match self.kind with
    | .prefix => self.extractConcat hirs
    | .suffix => self.extractConcat hirs.reverse
  -- Alternation unions from the first branch in both directions: it is the most preferred.
  | ⟨.alternation hirs, _⟩ => self.extractAlternation hirs
termination_by sizeOf hir
decreasing_by all_goals first | (simp only [sizeOf_reverse]; simp_wf; omega) | decreasing_tactic

def extractConcat (self : Extractor) (hirs : Array Hir) : Seq := Id.run do
  let mut seq := Seq.singleton (Literal.exact? .empty)
  for hir in hirs do
    -- An all-inexact (or infinite) sequence cannot grow by a cross product.
    if seq.isInexact then break
    seq := self.cross seq (self.extract hir)
  return seq
termination_by sizeOf hirs

def extractAlternation (self : Extractor) (hirs : Array Hir) : Seq := Id.run do
  let mut seq := Seq.empty
  for hir in hirs do
    -- A union with an infinite sequence stays infinite.
    if !seq.isFinite then break
    seq := self.union seq (self.extract hir)
  return seq
termination_by sizeOf hirs

def extractRepetition (self : Extractor) (rep : Hir.Repetition) : Seq := Id.run do
  let ⟨_, _, _, sub⟩ := rep
  let subseq := self.extract sub
  if rep.min == 0 then
    -- `a?` is `a|` and `a??` is `|a`, so `max = 1` keeps exactness.
    let subseq := if rep.max != some 1 then subseq.makeInexact else subseq
    let empty := Seq.singleton (Literal.exact? .empty)
    return if rep.greedy then self.union subseq empty else self.union empty subseq
  -- `u32::try_from(self.limit_repeat).unwrap_or(u32::MAX)`
  let limit := min self.limitRepeat (UInt32.size - 1)
  let mut seq := Seq.singleton (Literal.exact? .empty)
  for _ in [0:min rep.min.toNat limit] do
    if seq.isInexact then break
    seq := self.cross seq subseq
  if rep.max == some rep.min && rep.min.toNat ≤ limit then return seq
  return seq.makeInexact
termination_by sizeOf rep

end

end Extractor

end Leangrep.RegexSyntax.Hir.Literal
