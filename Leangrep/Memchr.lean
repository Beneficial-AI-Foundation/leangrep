import Leangrep.RegexSyntax.Rank

/-!
Port of `memchr-2.8.3`: `src/memchr.rs` (the six `memchr`-family functions), with the
algorithm of the portable fallback `src/arch/all/memchr.rs` reduced to a plain byte loop, and
`src/memmem/` (`find`, `rfind`, `Finder`, `FinderRev`) on the portable, SIMD-free path of
`memmem/searcher.rs`: Two-Way (`arch/all/twoway.rs`) behind the scalar "packed pair" prefilter
(`arch/all/packedpair/mod.rs`, `Prefilter::fallback`, `PrefilterState`).

This is the one module for hot primitives (DECISIONS.md, FFI policy): it is the only place
(with the module of the C shim for files) that has `@[extern]` implementations, each keeping
the definition here as its body. P13.12 (A-26): `memchr` and `memrchr` call libc's through `c/leangrep_memchr.c`.

Deliberate differences from Rust:
- Rust takes a slice `&haystack[start..stop]` and returns offsets relative to it. Here every
  function takes the whole `ByteArray` plus `start` and `stop` (defaulting to the whole array)
  and returns an absolute offset. Out-of-range bounds are clamped (`stop` to the size, `start`
  to `stop`), where Rust slicing would panic. Inside Two-Way and the prefilter, Rust's
  `&haystack[pos..]` is the bound `[pos, stop)`: a prefilter candidate that would start before
  `pos` is skipped, as Rust skips one before the slice.
- No SIMD and no word-at-a-time tricks in Lean: the byte loops read one byte at a time. Only
  `memchr` and `memrchr` run C (libc's, which has its own vector paths); the Lean loop is their
  specification and the compiled code of the other four.
- No Rabin-Karp: Rust uses it for haystacks under 64 bytes (`memmem::find`) or 16 bytes
  (inside a searcher) because it is quicker to set up than Two-Way. Its answers are the same,
  so the port always uses Two-Way.
- The packed-pair rank table is regex-syntax's `BYTE_FREQUENCIES` (`RegexSyntax/Rank.lean`):
  `default_rank.rs`'s `RANK` holds the same 256 values.
- `PrefilterState`'s `u32` counters are `Nat`: Rust saturates them, which only matters after
  4 GiB skipped in one search.
- No iterators, no `Finder` builder or `PrefilterConfig` (the default, `Auto`, is the only one).
- `memmem.findNaive` and `memmem.rfindNaive` are the searches of P1.1, kept as the oracles of
  suite `memchr`.
-/
namespace Leangrep.Memchr

/-- Clamp `[start, stop)` to the haystack. -/
@[inline] protected def clamp (hay : ByteArray) (start stop : Nat) : Nat × Nat :=
  let stop := min stop hay.size
  (min start stop, stop)

/-- The first `i` in `[i, stop)` with `p hay[i]`, or `stop`. A `USize` loop: the caller checks
`stop ≤ hay.size` once, and `uget` needs no further bounds check. -/
@[specialize] protected def findByteFrom (p : UInt8 → Bool) (hay : @& ByteArray)
    (i stop : USize) (h : stop.toNat ≤ hay.size) : USize :=
  if hi : i < stop then
    if p (hay.uget i (Nat.lt_of_lt_of_le ((USize.lt_iff_toNat_lt).mp hi) h)) then i
    else Memchr.findByteFrom p hay (i + 1) stop h
  else stop
termination_by stop.toNat - i.toNat
decreasing_by
  have hlt := USize.lt_iff_toNat_lt.mp hi
  have hs := stop.toNat_lt_size
  have : (i + 1).toNat = i.toNat + 1 := by
    rw [USize.toNat_add]
    have h1 : (1 : USize).toNat = 1 := by simp
    rw [h1]
    exact Nat.mod_eq_of_lt (by have := USize.size_eq_two_pow; omega)
  omega

/-- The last `i` in `[start, stop)` with `p hay[i]`, or `stop` (the original one) if none. -/
@[specialize] protected def rfindByteFrom (p : UInt8 → Bool) (hay : @& ByteArray)
    (start stop none : USize) (h : stop.toNat ≤ hay.size) : USize :=
  if hi : start < stop then
    let i := stop - 1
    have hi' : i.toNat < hay.size := by
      have a := USize.lt_iff_toNat_lt.mp hi
      have h1 : (1 : USize) ≤ stop := USize.le_iff_toNat_le.mpr (by simp; omega)
      rw [USize.toNat_sub_of_le _ _ h1]
      simp
      omega
    if p (hay.uget i hi') then i
    else Memchr.rfindByteFrom p hay start i none (Nat.le_of_lt hi')
  else none
termination_by stop.toNat
decreasing_by
  have a := USize.lt_iff_toNat_lt.mp hi
  have h1 : (1 : USize) ≤ stop := USize.le_iff_toNat_le.mpr (by simp; omega)
  show (stop - 1).toNat < stop.toNat
  rw [USize.toNat_sub_of_le _ _ h1]
  simp
  omega

@[inline] protected def findByte (p : UInt8 → Bool) (hay : ByteArray) (start stop : Nat) :
    Option Nat :=
  let (start, stop) := Memchr.clamp hay start stop
  let stopU := stop.toUSize
  if h : stopU.toNat ≤ hay.size then
    let i := Memchr.findByteFrom p hay start.toUSize stopU h
    if i < stopU then some i.toNat else none
  else none -- unreachable: a `ByteArray`'s size fits in a `USize`

@[inline] protected def rfindByte (p : UInt8 → Bool) (hay : ByteArray) (start stop : Nat) :
    Option Nat :=
  let (start, stop) := Memchr.clamp hay start stop
  let stopU := stop.toUSize
  if h : stopU.toNat ≤ hay.size then
    let i := Memchr.rfindByteFrom p hay start.toUSize stopU stopU h
    if i < stopU then some i.toNat else none
  else none -- unreachable: a `ByteArray`'s size fits in a `USize`

-- P13.12: `memchr` and `memrchr` are `@[extern]` over libc (`c/leangrep_memchr.c`); each keeps
-- its Lean body as the definition, which the kernel and `LeangrepProofs` see, and the C returns
-- what the body returns (suite `memchr` compares them). The other four stay byte loops:
-- ponytail: byte-at-a-time `USize` loops, at most 10 ms of a 15.6 MB miss (P12.7); P13.12b
-- measures whether hand-written C pays for them.

/-- The first occurrence of `n1` in `hay[start:stop]`. -/
@[extern "leangrep_memchr"]
def memchr (n1 : UInt8) (hay : @& ByteArray) (start : @& Nat := 0) (stop : @& Nat := hay.size) :
    Option Nat :=
  Memchr.findByte (· == n1) hay start stop

/-- The last occurrence of `n1` in `hay[start:stop]`. -/
@[extern "leangrep_memrchr"]
def memrchr (n1 : UInt8) (hay : @& ByteArray) (start : @& Nat := 0) (stop : @& Nat := hay.size) :
    Option Nat :=
  Memchr.rfindByte (· == n1) hay start stop

/-- The first occurrence of `n1` or `n2` in `hay[start:stop]`. -/
def memchr2 (n1 n2 : UInt8) (hay : ByteArray) (start : Nat := 0) (stop : Nat := hay.size) :
    Option Nat :=
  Memchr.findByte (fun b => b == n1 || b == n2) hay start stop

/-- The last occurrence of `n1` or `n2` in `hay[start:stop]`. -/
def memrchr2 (n1 n2 : UInt8) (hay : ByteArray) (start : Nat := 0) (stop : Nat := hay.size) :
    Option Nat :=
  Memchr.rfindByte (fun b => b == n1 || b == n2) hay start stop

/-- The first occurrence of `n1`, `n2` or `n3` in `hay[start:stop]`. -/
def memchr3 (n1 n2 n3 : UInt8) (hay : ByteArray) (start : Nat := 0)
    (stop : Nat := hay.size) : Option Nat :=
  Memchr.findByte (fun b => b == n1 || b == n2 || b == n3) hay start stop

/-- The last occurrence of `n1`, `n2` or `n3` in `hay[start:stop]`. -/
def memrchr3 (n1 n2 n3 : UInt8) (hay : ByteArray) (start : Nat := 0)
    (stop : Nat := hay.size) : Option Nat :=
  Memchr.rfindByte (fun b => b == n1 || b == n2 || b == n3) hay start stop

namespace memmem

/-- Does `needle` occur in `hay` at offset `i`? The caller ensures `i + needle.size` is in
bounds. -/
@[inline] private def matchesAt (hay needle : ByteArray) (i : Nat) : Bool :=
  needle.size.all fun j _ => hay[i + j]! == needle[j]!

/-- The naive forward search: the oracle for `find`. An empty needle matches at `start`. -/
def findNaive (hay needle : ByteArray) (start : Nat := 0) (stop : Nat := hay.size) :
    Option Nat :=
  let (start, stop) := Memchr.clamp hay start stop
  if stop - start < needle.size then none else
  -- Candidates are `start ..= stop - needle.size`.
  let last := stop - needle.size
  let rec go : Nat → Option Nat
    | 0 => none
    | k + 1 => let i := last + 1 - (k + 1); if matchesAt hay needle i then some i else go k
  go (last + 1 - start)

/-- The naive reverse search: the oracle for `rfind`. An empty needle matches at `stop`. -/
def rfindNaive (hay needle : ByteArray) (start : Nat := 0) (stop : Nat := hay.size) :
    Option Nat :=
  let (start, stop) := Memchr.clamp hay start stop
  if stop - start < needle.size then none else
  let rec go : Nat → Option Nat
    | 0 => none
    | k + 1 => let i := start + k; if matchesAt hay needle i then some i else go k
  go (stop - needle.size + 1 - start)

/-! ### Two-Way (`arch/all/twoway.rs`) -/

/-- `ApproximateByteSet`: bit `b % 64` set for each byte `b` of the needle. -/
structure ApproximateByteSet where
  bits : UInt64
  deriving Inhabited

namespace ApproximateByteSet

def new (needle : ByteArray) : ApproximateByteSet :=
  ⟨needle.foldl (fun bits b => bits ||| ((1 : UInt64) <<< (b % 64).toUInt64)) 0⟩

@[inline] def contains (self : ApproximateByteSet) (byte : UInt8) : Bool :=
  self.bits &&& ((1 : UInt64) <<< (byte % 64).toUInt64) != 0

end ApproximateByteSet

inductive SuffixKind where
  | minimal
  | maximal

inductive SuffixOrdering where
  | accept
  | skip
  | push

/-- `SuffixKind::cmp`. -/
def SuffixKind.cmp : SuffixKind → UInt8 → UInt8 → SuffixOrdering
  | .minimal, current, candidate =>
    if candidate < current then .accept else if candidate > current then .skip else .push
  | .maximal, current, candidate =>
    if candidate > current then .accept else if candidate < current then .skip else .push

/-- A critical factorization's suffix: where it starts and its period. -/
structure Suffix where
  pos : Nat
  period : Nat
  deriving Repr, BEq

private partial def Suffix.forwardGo (needle : ByteArray) (kind : SuffixKind) (suffix : Suffix)
    (candidateStart offset : Nat) : Suffix :=
  if candidateStart + offset < needle.size then
    let current := needle[suffix.pos + offset]!
    let candidate := needle[candidateStart + offset]!
    match kind.cmp current candidate with
    | .accept => forwardGo needle kind ⟨candidateStart, 1⟩ (candidateStart + 1) 0
    | .skip =>
      let candidateStart := candidateStart + offset + 1
      forwardGo needle kind { suffix with period := candidateStart - suffix.pos } candidateStart 0
    | .push =>
      if offset + 1 == suffix.period then
        forwardGo needle kind suffix (candidateStart + suffix.period) 0
      else forwardGo needle kind suffix candidateStart (offset + 1)
  else suffix

/-- `Suffix::forward`. -/
def Suffix.forward (needle : ByteArray) (kind : SuffixKind) : Suffix :=
  Suffix.forwardGo needle kind ⟨0, 1⟩ 1 0

private partial def Suffix.reverseGo (needle : ByteArray) (kind : SuffixKind) (suffix : Suffix)
    (candidateStart offset : Nat) : Suffix :=
  if offset < candidateStart then
    let current := needle[suffix.pos - offset - 1]!
    let candidate := needle[candidateStart - offset - 1]!
    match kind.cmp current candidate with
    | .accept => reverseGo needle kind ⟨candidateStart, 1⟩ (candidateStart - 1) 0
    | .skip =>
      let candidateStart := candidateStart - (offset + 1)
      reverseGo needle kind { suffix with period := suffix.pos - candidateStart } candidateStart 0
    | .push =>
      if offset + 1 == suffix.period then
        reverseGo needle kind suffix (candidateStart - suffix.period) 0
      else reverseGo needle kind suffix candidateStart (offset + 1)
  else suffix

/-- `Suffix::reverse`. -/
def Suffix.reverse (needle : ByteArray) (kind : SuffixKind) : Suffix :=
  let suffix : Suffix := ⟨needle.size, 1⟩
  if needle.size ≤ 1 then suffix else Suffix.reverseGo needle kind suffix (needle.size - 1) 0

/-- How far Two-Way moves after a mismatch in the left half. -/
inductive Shift where
  | small (period : Nat)
  | large (shift : Nat)
  deriving Inhabited

/-- `is_suffix(&v[..p], u)` of `Shift::forward`, with `(u, v) = needle.split_at(cp)`: is `u` a
suffix of `v[..p]`, that is `needle[p + j] = needle[j]` for every `j < cp`? Rust's slicing would
panic where `p` exceeds `v`. -/
private def forwardPeriodic (needle : ByteArray) (cp p : Nat) : Bool :=
  cp ≤ p && cp + p ≤ needle.size && cp.all fun j _ => needle[p + j]! == needle[j]!

/-- `is_prefix(&v[v.len() - p..], u)` of `Shift::reverse`, with `(v, u) = needle.split_at(cp)`:
is `u` a prefix of the last `p` bytes of `v`, that is `needle[cp - p + j] = needle[cp + j]` for
every `j < needle.size - cp`? -/
private def reversePeriodic (needle : ByteArray) (cp p : Nat) : Bool :=
  needle.size - cp ≤ p && p ≤ cp &&
    (needle.size - cp).all fun j _ => needle[cp - p + j]! == needle[cp + j]!

/-- `Shift::forward`. -/
def Shift.forward (needle : ByteArray) (periodLowerBound criticalPos : Nat) : Shift :=
  let large := max criticalPos (needle.size - criticalPos)
  if criticalPos * 2 ≥ needle.size then .large large
  else if !forwardPeriodic needle criticalPos periodLowerBound then .large large
  else .small periodLowerBound

/-- `Shift::reverse`. -/
def Shift.reverse (needle : ByteArray) (periodLowerBound criticalPos : Nat) : Shift :=
  let large := max criticalPos (needle.size - criticalPos)
  if (needle.size - criticalPos) * 2 ≥ needle.size then .large large
  else if !reversePeriodic needle criticalPos periodLowerBound then .large large
  else .small periodLowerBound

/-- `TwoWay`: the needle's critical position, the shift, and the byte set. -/
structure TwoWay where
  byteset : ApproximateByteSet
  criticalPos : Nat
  shift : Shift
  deriving Inhabited

/-! ### The packed-pair prefilter (`arch/all/packedpair/mod.rs`, `memmem/searcher.rs`) -/

/-- `DefaultFrequencyRank`. -/
@[inline] def rank (b : UInt8) : UInt8 := RegexSyntax.Rank.BYTE_FREQUENCIES[b.toNat]!

/-- `Pair`: the offsets of the needle's two rarest bytes (`index1` the rarer). -/
structure Pair where
  index1 : Nat
  index2 : Nat
  deriving Repr, BEq

/-- `Pair::with_ranker` with the default rank; `none` for a needle shorter than 2. -/
def Pair.new (needle : ByteArray) : Option Pair := Id.run do
  if needle.size ≤ 1 then return none
  let mut rare1 := needle[0]!
  let mut index1 := 0
  let mut rare2 := needle[1]!
  let mut index2 := 1
  if rank rare2 < rank rare1 then
    (rare1, rare2) := (rare2, rare1)
    (index1, index2) := (index2, index1)
  for i in [2:min needle.size 255] do
    let b := needle[i]!
    if rank b < rank rare1 then
      rare2 := rare1; index2 := index1
      rare1 := b; index1 := i
    else if b != rare1 && rank b < rank rare2 then
      rare2 := b; index2 := i
  return some ⟨index1, index2⟩

/-- `Prefilter` with the `fallback` kind: `packedpair::Finder`'s two bytes and offsets. -/
structure Prefilter where
  byte1 : UInt8
  byte2 : UInt8
  index1 : Nat
  index2 : Nat
  deriving Repr

/-- `Prefilter::fallback`: none when even the rarest byte is too common. -/
def Prefilter.fallback (pair : Pair) (needle : ByteArray) : Option Prefilter :=
  let MAX_FALLBACK_RANK : UInt8 := 250
  let byte1 := needle[pair.index1]!
  if rank byte1 > MAX_FALLBACK_RANK then none
  else some ⟨byte1, needle[pair.index2]!, pair.index1, pair.index2⟩

/-- `packedpair::Finder::find_prefilter` on `hay[pos:stop]`: the start of the first candidate
at or after `pos` whose two rare bytes are in place. -/
def Prefilter.find (self : Prefilter) (hay : ByteArray) (pos stop : Nat) : Option Nat :=
  let rec go (i : Nat) : Option Nat :=
    if i < stop then
      match memchr self.byte1 hay i stop with
      | none => none
      | some found =>
        let next := max (found + 1) (i + 1)
        if found < pos + self.index1 then go next else
        let aligned1 := found - self.index1
        let aligned2 := aligned1 + self.index2
        if aligned2 < stop && hay[aligned2]! == self.byte2 then some aligned1 else go next
    else none
  termination_by stop - i
  decreasing_by all_goals omega
  go pos

/-- `PrefilterState`: how often the prefilter ran and how far it skipped, to switch it off
when it does not pay. `skips = 0` means switched off. -/
structure PrefilterState where
  skips : Nat := 1
  skipped : Nat := 0

namespace PrefilterState

def MIN_SKIPS : Nat := 50
def MIN_SKIP_BYTES : Nat := 8

@[inline] def update (self : PrefilterState) (skipped : Nat) : PrefilterState :=
  { skips := self.skips + 1, skipped := self.skipped + skipped }

/-- `is_effective`, with its side effect: an ineffective prefilter is switched off. -/
@[inline] def isEffective (self : PrefilterState) : Bool × PrefilterState :=
  if self.skips == 0 then (false, self)
  else if self.skips - 1 < MIN_SKIPS then (true, self)
  else if self.skipped ≥ MIN_SKIP_BYTES * (self.skips - 1) then (true, self)
  else (false, { self with skips := 0 })

end PrefilterState

/-- `Pre::find`: the prefilter's candidate in `[pos, stop)`, recording how far it skipped. -/
@[inline] private def preFind (pre : Prefilter) (ps : PrefilterState) (hay : ByteArray)
    (pos stop : Nat) : Option Nat × PrefilterState :=
  let r := pre.find hay pos stop
  (r, ps.update ((r.map (· - pos)).getD (stop - pos)))

/-! ### Two-Way searches -/

namespace TwoWay

/-- `Finder::new`. -/
def forward (needle : ByteArray) : TwoWay :=
  let minSuffix := Suffix.forward needle .minimal
  let maxSuffix := Suffix.forward needle .maximal
  let (periodLowerBound, criticalPos) :=
    if minSuffix.pos > maxSuffix.pos then (minSuffix.period, minSuffix.pos)
    else (maxSuffix.period, maxSuffix.pos)
  { byteset := .new needle, criticalPos,
    shift := Shift.forward needle periodLowerBound criticalPos }

/-- `FinderRev::new`. -/
def reverse (needle : ByteArray) : TwoWay :=
  let minSuffix := Suffix.reverse needle .minimal
  let maxSuffix := Suffix.reverse needle .maximal
  let (periodLowerBound, criticalPos) :=
    if minSuffix.pos < maxSuffix.pos then (minSuffix.period, minSuffix.pos)
    else (maxSuffix.period, maxSuffix.pos)
  { byteset := .new needle, criticalPos,
    shift := Shift.reverse needle periodLowerBound criticalPos }

/-- `needle[i..]` against `hay[pos + i..]`: the first `i` that differs, or the needle's size. -/
private partial def matchRight (hay needle : ByteArray) (pos i : Nat) : Nat :=
  if i < needle.size && needle[i]! == hay[pos + i]! then matchRight hay needle pos (i + 1) else i

/-- `find_small_imp` on `[pos, stop)`; `needle` has at least one byte. -/
private partial def findSmall (self : TwoWay) (pre : Option Prefilter) (hay needle : ByteArray)
    (stop period : Nat) (pos shift : Nat) (ps : PrefilterState) : Option Nat :=
  let n := needle.size
  if pos + n ≤ stop then
    -- The prefilter, while it pays.
    let (eff, ps) := if pre.isSome then ps.isEffective else (false, ps)
    let step : Option (Nat × Nat × Nat × PrefilterState) :=
      match pre, eff with
      | some p, true =>
        match preFind p ps hay pos stop with
        | (none, _) => none
        | (some pos, ps) => some (pos, 0, self.criticalPos, ps)
      | _, _ => some (pos, shift, max self.criticalPos shift, ps)
    match step with
    | none => none
    | some (pos, shift, i, ps) =>
      if pos + n > stop then none
      else if !self.byteset.contains hay[pos + n - 1]! then
        findSmall self pre hay needle stop period (pos + n) 0 ps
      else
        let i := matchRight hay needle pos i
        if i < n then
          findSmall self pre hay needle stop period (pos + i - self.criticalPos + 1) 0 ps
        else
          let rec left (j : Nat) : Nat :=
            if j > shift && needle[j]! == hay[pos + j]! then left (j - 1) else j
          let j := left self.criticalPos
          if j ≤ shift && needle[shift]! == hay[pos + shift]! then some pos
          else findSmall self pre hay needle stop period (pos + period) (n - period) ps
  else none

/-- `find_large_imp` on `[pos, stop)`; `needle` has at least one byte. -/
private partial def findLarge (self : TwoWay) (pre : Option Prefilter) (hay needle : ByteArray)
    (stop shift : Nat) (pos : Nat) (ps : PrefilterState) : Option Nat :=
  let n := needle.size
  if pos + n ≤ stop then
    let (eff, ps) := if pre.isSome then ps.isEffective else (false, ps)
    let step : Option (Nat × PrefilterState) :=
      match pre, eff with
      | some p, true =>
        match preFind p ps hay pos stop with
        | (none, _) => none
        | (some pos, ps) => some (pos, ps)
      | _, _ => some (pos, ps)
    match step with
    | none => none
    | some (pos, ps) =>
      if pos + n > stop then none
      else if !self.byteset.contains hay[pos + n - 1]! then
        findLarge self pre hay needle stop shift (pos + n) ps
      else
        let i := matchRight hay needle pos self.criticalPos
        if i < n then findLarge self pre hay needle stop shift (pos + i - self.criticalPos + 1) ps
        else
          -- `needle[0, criticalPos)` against the haystack, right to left.
          let rec leftOk : Nat → Bool
            | 0 => true
            | j + 1 => needle[j]! == hay[pos + j]! && leftOk j
          if leftOk self.criticalPos then some pos
          else findLarge self pre hay needle stop shift (pos + shift) ps
  else none

/-- `Finder::find_with_prefilter` on `hay[start:stop]` (already clamped). -/
def find (self : TwoWay) (pre : Option Prefilter) (hay needle : ByteArray) (start stop : Nat) :
    Option Nat :=
  if needle.size == 0 then some start else
  match self.shift with
  | .small period => findSmall self pre hay needle stop period start 0 {}
  | .large shift => findLarge self pre hay needle stop shift start {}

/-- `needle[0, i)` against the window ending at `pos`, right to left: the `i` where it stops. -/
private partial def matchLeftRev (hay needle : ByteArray) (base i : Nat) : Nat :=
  if i > 0 && needle[i - 1]! == hay[base + i - 1]! then matchLeftRev hay needle base (i - 1) else i

/-- `rfind_small_imp` on `[start, pos)`: windows are `[pos - n, pos)`. -/
private partial def rfindSmall (self : TwoWay) (hay needle : ByteArray) (start period : Nat)
    (pos shift : Nat) : Option Nat :=
  let n := needle.size
  if pos ≥ start + n then
    let base := pos - n
    if !self.byteset.contains hay[base]! then rfindSmall self hay needle start period (pos - n) n
    else
      let i := matchLeftRev hay needle base (min self.criticalPos shift)
      if i > 0 || needle[0]! != hay[base]! then
        rfindSmall self hay needle start period (pos - (self.criticalPos - i + 1)) n
      else
        let rec right (j : Nat) : Nat :=
          if j < shift && needle[j]! == hay[base + j]! then right (j + 1) else j
        if right self.criticalPos ≥ shift then some base
        else rfindSmall self hay needle start period (pos - period) period
  else none

/-- `rfind_large_imp` on `[start, pos)`. -/
private partial def rfindLarge (self : TwoWay) (hay needle : ByteArray) (start shift : Nat)
    (pos : Nat) : Option Nat :=
  let n := needle.size
  if pos ≥ start + n then
    let base := pos - n
    if !self.byteset.contains hay[base]! then rfindLarge self hay needle start shift (pos - n)
    else
      let i := matchLeftRev hay needle base self.criticalPos
      if i > 0 || needle[0]! != hay[base]! then
        rfindLarge self hay needle start shift (pos - (self.criticalPos - i + 1))
      else if matchRight hay needle base self.criticalPos == n then some base
      else rfindLarge self hay needle start shift (pos - shift)
  else none

/-- `FinderRev::rfind` on `hay[start:stop]` (already clamped). -/
def rfind (self : TwoWay) (hay needle : ByteArray) (start stop : Nat) : Option Nat :=
  if needle.size == 0 then some stop else
  match self.shift with
  | .small period => rfindSmall self hay needle start period stop needle.size
  | .large shift => rfindLarge self hay needle start shift stop

end TwoWay

/-! ### `Finder` and `FinderRev` (`memmem/mod.rs`, `memmem/searcher.rs`) -/

/-- `SearcherKind` on the portable path. -/
inductive SearcherKind where
  | empty
  | oneByte (b : UInt8)
  | twoWay (tw : TwoWay) (pre : Option Prefilter)
  deriving Inhabited

/-- A forward searcher for one needle, built once and used for many searches. -/
structure Finder where
  needle : ByteArray
  kind : SearcherKind
  deriving Inhabited

/-- `Finder::new` (`Searcher::new` with the default prefilter configuration and rank). -/
def Finder.new (needle : ByteArray) : Finder :=
  { needle, kind :=
      if needle.size == 0 then .empty
      else if needle.size == 1 then .oneByte needle[0]!
      else .twoWay (TwoWay.forward needle) ((Pair.new needle).bind (Prefilter.fallback · needle)) }

/-- The first occurrence of the needle in `hay[start:stop]`. A fresh `PrefilterState` per
search, as `Finder::find`. -/
def Finder.find (self : Finder) (hay : ByteArray) (start : Nat := 0) (stop : Nat := hay.size) :
    Option Nat :=
  let (start, stop) := Memchr.clamp hay start stop
  if stop - start < self.needle.size then none else
  match self.kind with
  | .empty => some start
  | .oneByte b => memchr b hay start stop
  | .twoWay tw pre => tw.find pre hay self.needle start stop

/-- `SearcherRevKind`. -/
inductive SearcherRevKind where
  | empty
  | oneByte (b : UInt8)
  | twoWay (tw : TwoWay)
  deriving Inhabited

/-- A reverse searcher for one needle. -/
structure FinderRev where
  needle : ByteArray
  kind : SearcherRevKind
  deriving Inhabited

/-- `FinderRev::new`. -/
def FinderRev.new (needle : ByteArray) : FinderRev :=
  { needle, kind :=
      if needle.size == 0 then .empty
      else if needle.size == 1 then .oneByte needle[0]!
      else .twoWay (TwoWay.reverse needle) }

/-- The last occurrence of the needle in `hay[start:stop]`. -/
def FinderRev.rfind (self : FinderRev) (hay : ByteArray) (start : Nat := 0)
    (stop : Nat := hay.size) : Option Nat :=
  let (start, stop) := Memchr.clamp hay start stop
  if stop - start < self.needle.size then none else
  match self.kind with
  | .empty => some stop
  | .oneByte b => memrchr b hay start stop
  | .twoWay tw => tw.rfind hay self.needle start stop

/-- The first occurrence of `needle` in `hay[start:stop]`. An empty needle matches at `start`,
as in Rust (`memmem::find` reports empty matches at every position). Builds a `Finder`; build
one with `Finder.new` to search for the same needle many times. -/
def find (hay needle : ByteArray) (start : Nat := 0) (stop : Nat := hay.size) : Option Nat :=
  (Finder.new needle).find hay start stop

/-- The last occurrence of `needle` in `hay[start:stop]`. An empty needle matches at `stop`,
as in Rust. -/
def rfind (hay needle : ByteArray) (start : Nat := 0) (stop : Nat := hay.size) : Option Nat :=
  (FinderRev.new needle).rfind hay start stop

end memmem

end Leangrep.Memchr
