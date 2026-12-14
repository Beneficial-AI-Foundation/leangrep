/-!
Port of the building half of `aho-corasick-1.1.4/src/packed/teddy/`: `Teddy::new`'s bucket
assignment (`generic.rs`), `SlimMaskBuilder::add` and `FatMaskBuilder::add` (`generic.rs`), and the
pattern limit of `Builder::build_imp` (`builder.rs`). PLAN.md P21.16, DECISIONS.md A-77 and A-78.

The searcher is `Teddy.find` (`Packed/Teddy.lean`), C behind an `extern` attribute (`c/leangrep_teddy.c`).
This module builds, in Lean, everything that C reads besides the needles: one `ByteArray`, the
*blob*, laid out byte by byte below, so that the C relies on no struct layout. `Teddy` holds the
needles and their blob with a proof that the blob is `build` of the needles: the C never sees a blob
that does not belong to its needles.

Deliberate differences from Rust:
- Rust builds one searcher, slim or fat, 128-bit or 256-bit, chosen by the CPU (`builder.rs`). The
  choice needs the CPU, so it is made in C, once (`leangrep_teddy.c`); the blob holds the masks and
  buckets of both slim (8 buckets) and fat (16 buckets) Teddy, for every choice.
- Rust stores the masks of `BYTES = min 4 (shortest needle)` bytes; the blob always has four rows,
  the rows from `maskLen` on zero.
- `Teddy::new` asserts at least one needle and none empty; `build` returns the empty blob there and
  for more than 64 needles (Rust's `heuristic_pattern_limits`), and the C then scans without Teddy.
  `RabinKarp.new` refuses the first two and `Skip.new` the third, so no searcher reaches it.

The blob, 704 bytes (offsets in bytes; every multi-byte number little-endian):

| Offset | Size | Holds |
|---|---|---|
| 0 | 1 | `maskLen`: `min 4 minLen` |
| 1 | 1 | the number of needles, 1 to 64 |
| 2 | 6 | zero |
| 8 | 8 | `minLen`: the shortest needle's length |
| 16 | 9 | slim: bucket `b`'s IDs are `slimIds[bstart[b] .. bstart[b+1])` |
| 25 | 7 | zero |
| 32 | 17 | fat: the same for 16 buckets |
| 49 | 15 | zero |
| 64 | 64 | slim IDs, bucket by bucket, in ID order within a bucket |
| 128 | 64 | fat IDs, the same |
| 192 | 128 | slim low-nybble masks: row `i` (32 bytes) for the needles' byte `i` |
| 320 | 128 | slim high-nybble masks |
| 448 | 128 | fat low-nybble masks |
| 576 | 128 | fat high-nybble masks |
-/
namespace Leangrep.AhoCorasick.Packed

namespace Teddy

/-- The blob's size. -/
def blobSize : Nat := 704

/-- `Teddy::new`'s bucket of each needle, for `nb` buckets (8 slim, 16 fat): needles whose first
`maskLen` bytes have the same low nybbles share a bucket (so every needle that matches at one position
is in one bucket); a new key gets bucket `nb - 1 - id % nb`. -/
def buckets (pats : Array ByteArray) (maskLen nb : Nat) : Array Nat := Id.run do
  -- the low nybbles of the first `maskLen` bytes, as one number (Rust: `Pattern::low_nybbles`)
  let key (p : ByteArray) : Nat := (List.range maskLen).foldl (fun k i => 16 * k + (p[i]! &&& 0xF).toNat) 0
  let mut seen : List (Nat × Nat) := []
  let mut out : Array Nat := #[]
  for id in [0:pats.size] do
    let k := key pats[id]!
    match seen.lookup k with
    | some b => out := out.push b
    | none =>
      let b := nb - 1 - id % nb
      out := out.push b
      seen := (k, b) :: seen
  return out

/-- Write the bucket lists of `bucketOf` (`nb` buckets) at `starts` (`nb + 1` bytes) and `ids`. -/
def putBuckets (blob : ByteArray) (bucketOf : Array Nat) (nb starts ids : Nat) : ByteArray := Id.run do
  let mut blob := blob
  let mut q := 0
  for b in [0:nb] do
    blob := blob.set! (starts + b) q.toUInt8
    for id in [0:bucketOf.size] do
      if bucketOf[id]! == b then
        blob := blob.set! (ids + q) id.toUInt8
        q := q + 1
  blob.set! (starts + nb) q.toUInt8

/-- `blob[i] |= bit`. -/
@[inline] def orAt (blob : ByteArray) (i : Nat) (bit : UInt8) : ByteArray :=
  blob.set! i (blob[i]! ||| bit)

/-- The blob for the needles `pats` (the table in the module header), or empty when Teddy does not
apply: no needle, an empty needle, or more than 64. -/
def build (pats : Array ByteArray) : ByteArray := Id.run do
  if pats.size == 0 || pats.size > 64 || pats.any (·.isEmpty) then return .empty
  let minLen := pats.foldl (fun m p => min m p.size) pats[0]!.size
  let maskLen := min 4 minLen
  let slim := buckets pats maskLen 8
  let fat := buckets pats maskLen 16
  let mut blob := ByteArray.mk (.replicate blobSize 0)
  blob := blob.set! 0 maskLen.toUInt8
  blob := blob.set! 1 pats.size.toUInt8
  for i in [0:8] do
    blob := blob.set! (8 + i) (minLen >>> (8 * i)).toUInt8
  blob := putBuckets blob slim 8 16 64
  blob := putBuckets blob fat 16 32 128
  for id in [0:pats.size] do
    for i in [0:maskLen] do
      let byte := pats[id]![i]!
      let lo := (byte &&& 0xF).toNat
      let hi := (byte >>> 4).toNat
      -- `SlimMaskBuilder::add`: the bucket's bit, in both 16-byte halves
      let bit : UInt8 := 1 <<< slim[id]!.toUInt8
      blob := orAt blob (192 + 32 * i + lo) bit
      blob := orAt blob (192 + 32 * i + lo + 16) bit
      blob := orAt blob (320 + 32 * i + hi) bit
      blob := orAt blob (320 + 32 * i + hi + 16) bit
      -- `FatMaskBuilder::add`: buckets 0 to 7 in the low half, 8 to 15 in the high half
      let b := fat[id]!
      let off := if b < 8 then 0 else 16
      let fbit : UInt8 := 1 <<< (b % 8).toUInt8
      blob := orAt blob (448 + 32 * i + lo + off) fbit
      blob := orAt blob (576 + 32 * i + hi + off) fbit
  return blob

end Teddy

/-- A Teddy searcher: the needles, in ID order, and their blob. `h` ties the blob to the needles, so
the C of `Teddy.find` only ever reads a blob that `build` made from the needles it is given. -/
structure Teddy where
  patterns : Array ByteArray
  blob : ByteArray
  h : blob = Teddy.build patterns

/-- The searcher for `patterns`. -/
def Teddy.new (patterns : Array ByteArray) : Teddy := ⟨patterns, Teddy.build patterns, rfl⟩

end Leangrep.AhoCorasick.Packed
