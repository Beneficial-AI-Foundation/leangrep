import CODE.Leangrep.RegexSyntax.Hir.Literal
import CODE.Leangrep.RegexAutomata.Util.Search
import CODE.Leangrep.Memchr
import CODE.Leangrep.AhoCorasick.Packed.Teddy
import CODE.Leangrep.AhoCorasick.Ahocorasick

/-!
Port of `regex-automata-0.4.15/src/util/prefilter/mod.rs` with `memchr.rs`, `memmem.rs` and
`byteset.rs`: a prefilter finds candidate spans where a regex could match, by searching for
the literals extracted from it (`Hir/Literal.lean`).

Deliberate differences from Rust:
- `PrefilterI` is not a trait and the prefilters are not separate types: `Choice` has one
  constructor per prefilter, holding what Rust's struct holds, and `find`, `prefix` and
  `isFast` match on it. `Prefilter` holds a `Choice` where Rust holds an `Arc<dyn PrefilterI>`.
- Teddy is not ported. For more than 64 needles (no skip table) `Choice.new` chooses Aho-Corasick
  (P18.6h, A-37, A-38): the constructor `Choice.ahoCorasick ac rk`, built by the checked builder
  `Choice.fromRabinKarp` (the DFA of `AhoCorasick/` for at most 500 needles within an entry budget, else the
  noncontiguous NFA, where rg builds the contiguous NFA above 500, which is not ported; `rk` answering
  `prefix`), or, above the builder's byte budget, the rolling scan. P18.6i is the builder's other caller.
  `ByteSet` is enabled on its own (in Rust it shares the `perf-literal-multisubstring` feature
  with Teddy, and rg's build has both). A set of four or more single bytes therefore gets a
  `ByteSet` where rg gets Teddy: the same spans, and `isFast` is false for both (Teddy is fast
  only when every needle has 3 or more bytes). Several needles with any longer than a byte get
  `RabinKarp` (PR-9, A-20: aho-corasick's packed Rabin-Karp, `AhoCorasick/Packed/RabinKarp.lean`)
  where rg gets Teddy or Aho-Corasick: the same spans (leftmost-first over the needles in
  order, for `MatchKind.all` too, as `Teddy::new` does), but `isFast` is false, so grep-regex
  still extracts inner literals for these shapes (D-013, session 126). Since P13.8, `find` runs
  the skip scan (`RabinKarp.findAtSkip`, A-24: a byte-set skip, then the packed search's
  verification; proved equal to `findAt` by `findAtSkip_eq`, P13.7) when `Skip.new` builds its
  table, and for more than 64 needles Aho-Corasick finds (`find_ahoCorasick_eq_rabinKarp`: the same spans as
  the rolling scan `findAt`, which it replaced and which remains above the byte budget). Since P21.16
  (A-78) the skip scan is the Lean body of `Teddy.find`, whose compiled code is Teddy in C
  (`AhoCorasick/Packed/Teddy.lean`): `find` is the same function, and the binary runs Teddy.
- `prefix` of the single-byte prefilters also checks that the span is not empty. Rust reads
  `haystack.get(span.start)` and ignores `span.end`; `meta::Regex` never asks with a span
  shorter than the needle (`RegexInfo.isImpossible`), so only direct calls can tell.
- `prefix` is a Lean keyword, so the method is `«prefix»` (D-021).
- `Memmem` holds a `Memchr.memmem.Finder` (Two-Way behind the packed-pair prefilter, P12.7),
  built once in `Choice.new`, as Rust's `memmem::Finder`.
- Not ported: `Prefilter::new`'s public builder from `Hir`s (`from_hir_prefix`,
  `from_hirs_prefix`; nothing in ripgrep uses them) and `memory_usage`.
-/
namespace Leangrep.RegexAutomata.Util

namespace Prefilter

/-- The prefilter chosen for a set of needles. -/
inductive Choice where
  /-- `Memchr`: one needle of one byte. -/
  | memchr (b1 : UInt8)
  /-- `Memchr2`: two needles of one byte. -/
  | memchr2 (b1 b2 : UInt8)
  /-- `Memchr3`: three needles of one byte. -/
  | memchr3 (b1 b2 b3 : UInt8)
  /-- `Memmem`: one needle. -/
  | memmem (finder : Memchr.memmem.Finder)
  /-- `ByteSet`: any number of needles of one byte; `set[b]` is 1 for each needle byte. -/
  | byteSet (set : ByteArray)
  /-- Several needles, one longer than a byte: Rabin-Karp over the shortest needle's length.
  `skip` is the skip scan's table (P13.8): `find` uses it when it is there. -/
  | rabinKarp (rk : AhoCorasick.Packed.RabinKarp) (skip : Option AhoCorasick.Packed.RabinKarp.Skip)
  /-- Several needles searched by Aho-Corasick (P18.6h-prep): `ac` finds, `rk` (the Rabin-Karp built from
  the same needles) answers `prefix`, as it does for `.rabinKarp`. Only `Choice.fromRabinKarp` builds it. -/
  | ahoCorasick (ac : AhoCorasick.AhoCorasick) (rk : AhoCorasick.Packed.RabinKarp)
  deriving Inhabited

namespace Choice

def memchrNew (needles : Array ByteArray) : Option Choice := do
  guard (needles.size == 1 && needles[0]!.size == 1)
  return .memchr needles[0]![0]!

def memchr2New (needles : Array ByteArray) : Option Choice := do
  guard (needles.size == 2 && needles.all (·.size == 1))
  return .memchr2 needles[0]![0]! needles[1]![0]!

def memchr3New (needles : Array ByteArray) : Option Choice := do
  guard (needles.size == 3 && needles.all (·.size == 1))
  return .memchr3 needles[0]![0]! needles[1]![0]! needles[2]![0]!

def memmemNew (needles : Array ByteArray) : Option Choice := do
  guard (needles.size == 1)
  return .memmem (.new needles[0]!)

def byteSetNew (needles : Array ByteArray) : Option Choice := do
  guard (needles.all (·.size == 1))
  return .byteSet (needles.foldl (fun set n => set.set! n[0]!.toNat 1) (ByteArray.mk (.replicate 256 0)))

open Leangrep.AhoCorasick in
/-- The Aho-Corasick searcher for the needles of an already built `rk` (P18.6h-prep; no Rust
counterpart: regex-automata's `aho_corasick.rs` builds from the needles). The two limits are
allocation guards for this optional construction only; above `maxNeedleBytes` (total needle bytes) the
choice is the rolling `.rabinKarp rk none`. The noncontiguous NFA is built once; the DFA is built only
for at most 500 needles whose `states * stride` fits `maxDfaEntries`, and otherwise the NFA itself is
searched. The defaults, 1 MiB and 4 million entries, come from the calibration of P18.6h-prep
(PROGRESS.md session 251; the byte budget was 256 KiB until P18.6i2, A-39): the largest construction
they admit peaks near 188 MB and takes about 0.5 s (`weak-1048576`), and the needle sets of the four
benchmark targets are well inside them. Every result searches and
answers `prefix` as `rk` does (`LeangrepProofs`, `Choice.fromRabinKarp_find`). `rabinKarpNew` calls it
for more than 64 needles (P18.6h). -/
def fromRabinKarp (rk : Packed.RabinKarp)
    (maxNeedleBytes : Nat := 1048576) (maxDfaEntries : Nat := 4000000) : Choice :=
  if rk.patterns.foldl (fun n p => n + p.size) 0 > maxNeedleBytes then
    .rabinKarp rk none
  else
    let nfa := Nfa.Noncontiguous.NFA.new rk.patterns
    let stride := 1 <<< Nfa.Noncontiguous.stride2 nfa.byteClasses
    if rk.patterns.size ≤ 500 && nfa.states.size * stride ≤ maxDfaEntries then
      .ahoCorasick (.dfa (DFA.fromNoncontiguous nfa)) rk
    else
      .ahoCorasick (.noncontiguous nfa) rk

/-- The last choice (P18.6h): the packed Rabin-Karp searcher, built once. With a skip table (at most 64
needles) it is `.rabinKarp rk (some table)`; without one, `fromRabinKarp rk` (Aho-Corasick, or the rolling
`.rabinKarp rk none` above the byte budget). -/
def rabinKarpNew (needles : Array ByteArray) : Option Choice :=
  (AhoCorasick.Packed.RabinKarp.new needles).map fun rk =>
    match AhoCorasick.Packed.RabinKarp.Skip.new rk with
    | some table => .rabinKarp rk (some table)
    | none => fromRabinKarp rk

-- ponytail: Teddy (C, P21.16) for at most 64 needles, and above that Aho-Corasick (the DFA up to 500
-- needles within the entry budget, else the noncontiguous NFA; rg builds the contiguous NFA above 500, not ported),
-- with the rolling hash on the shortest needle's length above the byte budget.

/-- `Choice::new`: the first prefilter that applies, in Rust's order; `none` for no needles
or an empty needle. The match kind is unused, as in every prefilter Rust tries here. -/
def new (_kind : MatchKind) (needles : Array ByteArray) : Option Choice :=
  if needles.isEmpty || needles.any (·.isEmpty) then none else
  memchrNew needles <|> memchr2New needles <|> memchr3New needles <|> memmemNew needles
    <|> byteSetNew needles
    <|> rabinKarpNew needles

/-- The first byte in `hay[start:stop]` that is in `set`. -/
def byteSetFind (set hay : @& ByteArray) (start stop : Nat) : Option Nat :=
  if start < stop then
    if set[hay[start]!.toNat]! != 0 then some start else byteSetFind set hay (start + 1) stop
  else none
termination_by stop - start

/-- A candidate span in `span` of `haystack`: the leftmost occurrence of a needle. -/
def find (self : Choice) (haystack : ByteArray) (span : Span) : Option Span :=
  let one (i : Option Nat) := i.map fun start => ⟨start, start + 1⟩
  match self with
  | .memchr b1 => one (Memchr.memchr b1 haystack span.start span.end)
  | .memchr2 b1 b2 => one (Memchr.memchr2 b1 b2 haystack span.start span.end)
  | .memchr3 b1 b2 b3 => one (Memchr.memchr3 b1 b2 b3 haystack span.start span.end)
  | .memmem finder =>
    (finder.find haystack span.start span.end).map fun start =>
      ⟨start, start + finder.needle.size⟩
  | .byteSet set => one (byteSetFind set haystack span.start (min span.end haystack.size))
  | .rabinKarp rk skip =>
    let stop := min span.end haystack.size
    let m : Option AhoCorasick.Packed.Match := match skip with
      | some s => AhoCorasick.Packed.Teddy.find s.teddy rk s haystack span.start stop
      | none => rk.findAt haystack span.start stop
    m.map fun m => ⟨m.start, m.stop⟩
  | .ahoCorasick ac _ =>
    (ac.find haystack span.start (min span.end haystack.size)).map fun m => ⟨m.start, m.stop⟩

/-- A needle at the start of `span`, as a span. -/
def «prefix» (self : Choice) (haystack : ByteArray) (span : Span) : Option Span :=
  let one (p : UInt8 → Bool) : Option Span :=
    if span.start < span.end && span.start < haystack.size && p haystack[span.start]! then
      some ⟨span.start, span.start + 1⟩
    else none
  match self with
  | .memchr b1 => one (· == b1)
  | .memchr2 b1 b2 => one fun b => b == b1 || b == b2
  | .memchr3 b1 b2 b3 => one fun b => b == b1 || b == b2 || b == b3
  | .byteSet set => one fun b => set[b.toNat]! != 0
  | .rabinKarp rk _ | .ahoCorasick _ rk =>
    (rk.matchAt haystack span.start (min span.end haystack.size)).map fun m => ⟨m.start, m.stop⟩
  | .memmem finder =>
    let needle := finder.needle
    let stop := span.start + needle.size
    if stop ≤ span.end && stop ≤ haystack.size &&
        (needle.size.all fun j _ => haystack[span.start + j]! == needle[j]!) then
      some ⟨span.start, stop⟩
    else none

/-- Is this prefilter expected to be fast? `ByteSet` and `RabinKarp` are plain loops over
every byte (rg's Teddy is fast with every needle of 3 or more bytes: a known difference). -/
def isFast : Choice → Bool
  | .byteSet _ | .rabinKarp .. | .ahoCorasick .. => false
  | _ => true

/-- Whether `find` reads only the span it is given, so that its search of `haystack` up to an end answers what its
search of the copy cut there answers (`LeangrepProofs/GrepRegex/PrefilterCut.lean`, `Choice.find_extract`). False
only for a memmem finder whose Two-Way critical position is not inside its needle, and for a Rabin-Karp skip table
whose offset is not below the hash length: those would read past the end.
`Skip.new` builds no such table (`Skip.new_wf`, `SkipWF.k_lt`); that `Finder.new` builds no such finder is checked by
suite `printer-util`, not proved. False too for a haystack of `USize.size` bytes or more (it cannot be indexed by a
`USize`). Constant time. Not Rust's (PLAN.md P21.20; `GrepRegex.RegexMatcher.preLocal`
before). -/
def isLocal (self : Choice) (haystack : ByteArray) : Bool :=
  haystack.usize.toNat == haystack.size &&
  match self with
  | .memmem f =>
    match f.kind with
    | .twoWay tw _ => tw.criticalPos < f.needle.size
    | _ => true
  | .rabinKarp rk (some s) => s.k < rk.hashLen
  | _ => true

end Choice

end Prefilter

/-- A prefilter: the chosen literal search, whether it is fast, and its longest needle. -/
structure Prefilter where
  pre : Prefilter.Choice
  isFast : Bool
  maxNeedleLen : Nat
  deriving Inhabited

namespace Prefilter
open RegexSyntax.Hir.Literal (Seq Extractor ExtractKind)

def fromChoice (choice : Choice) (maxNeedleLen : Nat) : Prefilter :=
  { pre := choice, isFast := choice.isFast, maxNeedleLen }

/-- `Prefilter::new`: a prefilter for the needles, if one applies. -/
def new (kind : MatchKind) (needles : Array ByteArray) : Option Prefilter :=
  (Choice.new kind needles).map fun choice =>
    fromChoice choice (needles.foldl (fun m n => max m n.size) 0)

def find (self : Prefilter) (haystack : ByteArray) (span : Span) : Option Span :=
  self.pre.find haystack span

def «prefix» (self : Prefilter) (haystack : ByteArray) (span : Span) : Option Span :=
  self.pre.«prefix» haystack span

/-- `Choice.isLocal` of an optional prefilter (none reads nothing). -/
def isLocalOpt (pre : Option Prefilter) (haystack : ByteArray) : Bool :=
  match pre with
  | none => true
  | some p => p.pre.isLocal haystack

/-- The literals of a sequence as byte arrays (Rust: `Seq::literals` given to `Prefilter::new`). -/
def needles (lits : Array RegexSyntax.Hir.Literal.Literal) : Array ByteArray :=
  lits.map (·.asBytes)

/-- `prefixes`: the prefix literals of all the patterns, unioned, then sorted and deduplicated
(`MatchKind.all`) or optimized by preference (leftmost-first). -/
def prefixes (kind : MatchKind) (hirs : Array RegexSyntax.Hir) : Seq :=
  let extractor : Extractor := { kind := .«prefix» }
  let seq := hirs.foldl (fun seq hir => seq.union (extractor.extract hir)) Seq.empty
  match kind with
  | .all => seq.sort.dedup
  | .leftmostFirst => seq.optimizeForPrefixByPreference

/-- `suffixes`: as `prefixes`, from the end of the patterns. -/
def suffixes (kind : MatchKind) (hirs : Array RegexSyntax.Hir) : Seq :=
  let extractor : Extractor := { kind := .suffix }
  let seq := hirs.foldl (fun seq hir => seq.union (extractor.extract hir)) Seq.empty
  match kind with
  | .all => seq.sort.dedup
  | .leftmostFirst => seq.optimizeForSuffixByPreference

end Prefilter

end Leangrep.RegexAutomata.Util
