import CODE.Leangrep.GrepRegex.Config
import CODE.Leangrep.RegexSyntax.Hir.Literal

/-!
Port of `ripgrep/crates/regex/src/literal.rs`: `InnerLiterals`, grep-regex's own inner-literal
`Extractor` and its tagged sequence `TSeq`.

This extractor is not regex-syntax's (`Hir.Literal.Extractor`): it extracts prefixes only,
its total limit is 64, a concatenation keeps the best sequence seen so far (`choose`) instead
of stopping at the first inexact one, and a sequence tagged "not a prefix" cannot be crossed
onto another.

Deliberate differences from Rust:
- Operations return the new value (as in `Hir/Literal.lean`). `union` returns the two
  sequences' `prefix` flags combined, which is the only thing Rust reads of `seq2` afterwards.
- The `assert!`s on `limit_total` and on `other.prefix` are not checked; `TSeq.choose` takes
  `Seq.len` with a fallback where Rust unwraps (both sequences are finite there).
- `TSeq`'s forwarding methods are not ported one by one: callers use the `seq` field.
- `InnerLiterals.new` runs here as in Rust, but `isAccelerated` is false for several needles
  longer than a byte (no Teddy, D-013), so extraction also runs for shapes rg leaves to the
  regex engine (`-i foo`, `foo|bar`); the candidates are confirmed, so only the speed differs.
- Declarations run `isPoisonous`, `TSeq`, `Extractor`, `InnerLiterals`, the reverse of Rust's
  order, because Lean needs each defined before use.
- The `log::trace!` and `log::debug!` calls are dropped.
-/
namespace Leangrep.GrepRegex

open Leangrep.RegexSyntax
open Leangrep.RegexSyntax.Hir.Literal (Literal Seq)

/-- `is_poisonous`: a literal likely to match very often (no exactness check, unlike
regex-syntax's). -/
def isPoisonous (lit : Literal) : Bool :=
  lit.isEmpty || (lit.len == 1 && Hir.Literal.rank lit.bytes[0]! ≥ 250)

/-- A sequence of literals, tagged with whether it can be crossed onto another as a prefix. -/
structure TSeq where
  seq : Seq
  «prefix» : Bool := true
  deriving Inhabited

namespace TSeq

def empty : TSeq := { seq := Seq.empty }
def infinite : TSeq := { seq := Seq.infinite }
def singleton (lit : Literal) : TSeq := { seq := Seq.singleton lit }

def makeInexact (self : TSeq) : TSeq := { self with seq := self.seq.makeInexact }
def makeInfinite (self : TSeq) : TSeq := { self with seq := self.seq.makeInfinite }
def makeNotPrefix (self : TSeq) : TSeq := { self with «prefix» := false }

def hasPoisonousLiteral (self : TSeq) : Bool := self.seq.literals.any (·.any isPoisonous)

/-- `is_good`: does the sequence have any shot of being fast? -/
def isGood (self : TSeq) : Bool := Id.run do
  if self.hasPoisonousLiteral then return false
  let some min := self.seq.minLiteralLen | return false
  let some len := self.seq.len | return false
  -- Very short literals: require a very small sequence.
  if min ≤ 1 then return len ≤ 3
  return min ≥ 2 && len ≤ 64

/-- `is_really_good`: good enough to stop extracting. -/
def isReallyGood (self : TSeq) : Bool := Id.run do
  if self.hasPoisonousLiteral then return false
  let some min := self.seq.minLiteralLen | return false
  let some len := self.seq.len | return false
  return min ≥ 3 && len ≤ 8

/-- `choose`: the better of two sequences by a hodge podge of heuristics. Either way the other
is dropped, so the result is inexact. -/
def choose (self other : TSeq) : TSeq := Id.run do
  let seq1 := self.makeInexact
  let seq2 := other.makeInexact
  if !seq1.seq.isFinite then return seq2
  if !seq2.seq.isFinite then return seq1
  if seq1.hasPoisonousLiteral then return seq2
  if seq2.hasPoisonousLiteral then return seq1
  let some min1 := seq1.seq.minLiteralLen | return seq2
  let some min2 := seq2.seq.minLiteralLen | return seq1
  if min1 < min2 then return seq2
  if min2 < min1 then return seq1
  let len1 := seq1.seq.len.getD 0
  let len2 := seq2.seq.len.getD 0
  if len1 < len2 then return seq2
  if len2 < len1 then return seq1
  return seq1

end TSeq

/-- The inner-literal extractor: a stripped-down regex-syntax extractor that picks a "best"
set of required literals while it walks the HIR. -/
structure Extractor where
  limitClass : Nat := 10
  limitRepeat : Nat := 10
  limitLiteralLen : Nat := 100
  limitTotal : Nat := 64
  deriving Inhabited

namespace Extractor

def new : Extractor := {}

def enforceLiteralLen (self : Extractor) (seq : TSeq) : TSeq :=
  { seq with seq := seq.seq.keepFirstBytes self.limitLiteralLen }

/-- `cross`: the cross product within limits; else `seq2` becomes infinite first. A `seq2`
that is not a prefix cannot be crossed, so the better of the two is kept. -/
def cross (self : Extractor) (seq1 seq2 : TSeq) : TSeq :=
  if !seq2.prefix then seq1.choose seq2 else
  let seq2 := if (seq1.seq.maxCrossLen seq2.seq).any (· > self.limitTotal) then seq2.makeInfinite
    else seq2
  self.enforceLiteralLen { seq1 with seq := seq1.seq.crossForward seq2.seq }

/-- `union`: the union within limits, trimming both to 4 bytes to make room before making
`seq2` infinite. -/
def union (self : Extractor) (seq1 seq2 : TSeq) : TSeq := Id.run do
  let mut s1 := seq1.seq
  let mut s2 := seq2.seq
  if (s1.maxUnionLen s2).any (· > self.limitTotal) then
    -- 4 bytes: the longest literal Teddy searches for.
    s1 := (s1.keepFirstBytes 4).dedup
    s2 := (s2.keepFirstBytes 4).dedup
    if (s1.maxUnionLen s2).any (· > self.limitTotal) then
      s2 := s2.makeInfinite
  return { seq := s1.union s2, «prefix» := seq1.prefix && seq2.prefix }

def classOverLimitUnicode (self : Extractor) (cls : Hir.ClassUnicode) : Bool :=
  cls.ranges.foldl (· + ·.len) 0 > self.limitClass

def classOverLimitBytes (self : Extractor) (cls : Hir.ClassBytes) : Bool :=
  cls.ranges.foldl (· + ·.len) 0 > self.limitClass

def extractClassUnicode (self : Extractor) (cls : Hir.ClassUnicode) : TSeq := Id.run do
  if self.classOverLimitUnicode cls then return TSeq.infinite
  let mut seq := Seq.empty
  for r in cls.ranges do
    for c in [r.start.toNat:r.end.toNat + 1] do
      if c < 0xD800 || 0xDFFF < c then
        seq := seq.push (Literal.ofChar (Char.ofNat c))
  return self.enforceLiteralLen { seq }

def extractClassBytes (self : Extractor) (cls : Hir.ClassBytes) : TSeq := Id.run do
  if self.classOverLimitBytes cls then return TSeq.infinite
  let mut seq := Seq.empty
  for r in cls.ranges do
    for b in [r.start.toNat:r.end.toNat + 1] do
      seq := seq.push (Literal.ofByte b.toUInt8)
  return self.enforceLiteralLen { seq }

mutual

/-- `extract` -/
def extract (self : Extractor) (hir : Hir) : TSeq :=
  match hir with
  | ⟨.empty, _⟩ | ⟨.look _, _⟩ => TSeq.singleton (Literal.exact? .empty)
  | ⟨.literal lit, _⟩ => self.enforceLiteralLen (TSeq.singleton (Literal.exact? lit.bytes))
  | ⟨.class (.unicode cls), _⟩ => self.extractClassUnicode cls
  | ⟨.class (.bytes cls), _⟩ => self.extractClassBytes cls
  | ⟨.repetition rep, _⟩ => self.extractRepetition rep
  | ⟨.capture ⟨_, _, sub⟩, _⟩ => self.extract sub
  | ⟨.concat hirs, _⟩ => self.extractConcat hirs
  | ⟨.alternation hirs, _⟩ => self.extractAlternation hirs

/-- `extract_concat`: the cross product of the children. Once the product is all inexact it
cannot grow, so it is set aside (keeping the better of it and any earlier one) and a new,
non-prefix product starts. -/
def extractConcat (self : Extractor) (hirs : Array Hir) : TSeq := Id.run do
  let mut seq := TSeq.singleton (Literal.exact? .empty)
  let mut prev : Option TSeq := none
  for hir in hirs do
    if seq.seq.isInexact then
      -- An empty sequence in a concatenation can never match.
      if seq.seq.isEmpty then return seq
      if seq.isReallyGood then return seq
      prev := some (match prev with
        | none => seq
        | some p => p.choose seq)
      seq := (TSeq.singleton (Literal.exact? .empty)).makeNotPrefix
    seq := self.cross seq (self.extract hir)
  return match prev with
    | some p => p.choose seq
    | none => seq

/-- `extract_alternation`: the union of the branches, until it is infinite. -/
def extractAlternation (self : Extractor) (hirs : Array Hir) : TSeq := Id.run do
  let mut seq := TSeq.empty
  for hir in hirs do
    if !seq.seq.isFinite then break
    seq := self.union seq (self.extract hir)
  return seq

/-- `extract_repetition`: `a*` gives `[inexact(a), exact("")]`, `a+` `[inexact(a)]`, `a{3}`
`[exact(aaa)]`, `a{3,5}` `[inexact(aaa)]`. -/
def extractRepetition (self : Extractor) (rep : Hir.Repetition) : TSeq := Id.run do
  let ⟨_, _, _, sub⟩ := rep
  let subseq := self.extract sub
  if rep.min == 0 then
    -- `a?` is `a|` and `a??` is `|a`, so `max = 1` keeps exactness.
    let subseq := if rep.max != some 1 then subseq.makeInexact else subseq
    let empty := TSeq.singleton (Literal.exact? .empty)
    return if rep.greedy then self.union subseq empty else self.union empty subseq
  match rep.max with
  | none => return subseq.makeInexact
  | some max =>
    -- `u32::try_from(self.limit_repeat).unwrap_or(u32::MAX)`
    let limit := min self.limitRepeat (UInt32.size - 1)
    let mut seq := TSeq.singleton (Literal.exact? .empty)
    for _ in [0:min rep.min.toNat limit] do
      if seq.seq.isInexact then break
      seq := self.cross seq subseq
    if rep.min == max && rep.min.toNat ≤ limit then return seq
    return seq.makeInexact

end

/-- `extract_untagged`: extract, optimize for a prefilter, and give up (an infinite sequence)
on a sequence that might be slow. -/
def extractUntagged (self : Extractor) (hir : Hir) : Seq :=
  let seq := self.extract hir
  let seq := { seq with seq := seq.seq.optimizeForPrefixByPreference }
  if seq.isGood then seq.seq else Seq.infinite

end Extractor

/-- Inner literals of a regex, whose alternation finds candidate lines faster than the regex
when matches never span lines. -/
structure InnerLiterals where
  seq : Seq

namespace InnerLiterals

/-- `none`: an infinite sequence, which never produces a matcher. -/
def none : InnerLiterals := ⟨Seq.infinite⟩

/-- `InnerLiterals::new`: declines without a line terminator (the optimization needs one),
when the regex is already accelerated and has no Unicode word boundary, and for an
alternation of literals (the regex engine handles it). -/
def new (chir : ConfiguredHIR) (re : RegexAutomata.Meta.Regex) : InnerLiterals :=
  if chir.config.lineTerminator.isNone then none
  else if re.isAccelerated && !chir.hir.properties.lookSet.containsWordUnicode then none
  else if chir.hir.properties.isAlternationLiteral then none
  else ⟨Extractor.new.extractUntagged chir.hir⟩

/-- `one_regex`: a regex for the alternation of the literals, if there are any. -/
def oneRegex (self : InnerLiterals) : Except Error (Option RegexAutomata.Meta.Regex) := do
  let some lits := self.seq.literals | return Option.none
  if lits.isEmpty then return Option.none
  let hir := Hir.alternation (lits.map (Hir.literal ·.bytes))
  let re ← (RegexAutomata.Meta.Regex.builder.configure { utf8Empty := false }
    |>.buildFromHir hir).mapError Error.regex
  return some re

end InnerLiterals

end Leangrep.GrepRegex
