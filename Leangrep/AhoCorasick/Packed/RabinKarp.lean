/-!
Port of `aho-corasick-1.1.4/src/packed/rabinkarp.rs` with the parts of `packed/pattern.rs` it
reads (`Patterns`: the needles by ID, and their minimum length). PR-9, accepted as A-20; the
rest of the aho-corasick crate is skipped (D-013).

A rolling hash over a window of the shortest needle's length, 64 buckets of `(hash, id)`
pairs, and a verification of each hash hit as a prefix of the haystack. Needles are in ID
order, so the first verified entry of a bucket is the leftmost-first match at a position
(every needle that matches at a position has the window's hash, hence is in one bucket).

Deliberate differences from Rust:
- `new` returns `none` for no needles or an empty needle, where Rust asserts.
- `Hash` is `UInt64` (Rust: `usize`, 64 bits on Linux), with the same wrapping arithmetic.
- The search takes its end as an argument (`stop`, clamped to the haystack's length) where Rust
  slices the haystack, so a needle must end by `stop`; `matchAt` (the first needle that is a prefix at one position) and
  `bucketOf`/`verify` are public: P12.10b builds globset's prefix and suffix strategies on them.
- Beyond Rust (P12.10b): `newSuffix`, `prefixIds` and `suffixIds` find *every* needle that starts
  at 0 (ends at the end) of a haystack, as globset's `PrefixStrategy`/`SuffixStrategy` get from
  Aho-Corasick's overlapping iteration. A suffix table hashes each needle's last `hashLen` bytes.
- Not ported: `memory_usage`, and the packed searcher's 128-pattern limit (it belongs to
  Teddy's builder, not to this module).
-/
namespace Leangrep.AhoCorasick.Packed

/-- A needle found: its ID (its index in the needles) and its span. -/
structure Match where
  id : Nat
  start : Nat
  stop : Nat
  deriving Repr, BEq, Inhabited

structure RabinKarp where
  patterns : Array ByteArray
  buckets : Array (Array (UInt64 × Nat))
  hashLen : Nat
  hash2pow : UInt64
  deriving Inhabited

namespace RabinKarp

def numBuckets : Nat := 64

/-- The hash of `hay[pos : pos + len]`. -/
def hashRange (hay : @& ByteArray) (pos len : Nat) : UInt64 :=
  go 0 0
where
  go (i : Nat) (h : UInt64) : UInt64 :=
    if i < len then go (i + 1) ((h <<< 1) + (hay[pos + i]!).toUInt64) else h
  termination_by len - i

def bucketIndex (h : UInt64) : Nat := (h % numBuckets.toUInt64).toNat

/-- `RabinKarp::new`. -/
def new (patterns : Array ByteArray) : Option RabinKarp := do
  guard (!patterns.isEmpty && patterns.all (!·.isEmpty))
  let hashLen := patterns.foldl (fun m p => min m p.size) patterns[0]!.size
  -- Rust: `hash_2pow = 1`, then `wrapping_shl(1)` `hash_len - 1` times: 0 from 65 on. One
  -- shift by `hashLen - 1` is not the same: Lean takes a `UInt64` shift count modulo 64.
  let hash2pow := Nat.repeat (fun h : UInt64 => h <<< 1) (hashLen - 1) 1
  let mut buckets : Array (Array (UInt64 × Nat)) := .replicate numBuckets #[]
  for id in [0:patterns.size] do
    let hash := hashRange patterns[id]! 0 hashLen
    buckets := buckets.modify (bucketIndex hash) (·.push (hash, id))
  return { patterns, buckets, hashLen, hash2pow }

/-- `RabinKarp::update_hash`: slide the window one byte. -/
@[inline] def updateHash (self : RabinKarp) (prev : UInt64) (old new : UInt8) : UInt64 :=
  ((prev - old.toUInt64 * self.hash2pow) <<< 1) + new.toUInt64

/-- `RabinKarp::verify`: is needle `id` a prefix of `hay[pos : stop]`? -/
def verify (self : RabinKarp) (id : Nat) (hay : @& ByteArray) (pos stop : Nat) : Bool :=
  let pat := self.patterns[id]!
  pos + pat.size ≤ stop && pat.size.all fun j _ => hay[pos + j]! == pat[j]!

/-- The first needle (in ID order) in `bucket` whose hash is `hash` and that is a prefix of
`hay[pos : stop]`. -/
def checkBucket (self : RabinKarp) (hash : UInt64) (hay : @& ByteArray) (pos stop : Nat) :
    Option Match :=
  go (self.buckets[bucketIndex hash]!) 0
where
  go (bucket : @& Array (UInt64 × Nat)) (i : Nat) : Option Match :=
    if h : i < bucket.size then
      let (phash, id) := bucket[i]
      if phash == hash && self.verify id hay pos stop then
        some ⟨id, pos, pos + self.patterns[id]!.size⟩
      else go bucket (i + 1)
    else none
  termination_by bucket.size - i

/-- The leftmost-first needle that starts at `pos` and ends by `stop` (an anchored search). -/
def matchAt (self : RabinKarp) (hay : @& ByteArray) (pos stop : Nat) : Option Match :=
  let stop := min stop hay.size
  if pos + self.hashLen > stop then none
  else self.checkBucket (hashRange hay pos self.hashLen) hay pos stop

/-- The scan of `findAt`: `stop` is already within the haystack. -/
def findFrom (self : RabinKarp) (hay : @& ByteArray) (stop pos : Nat) (hash : UInt64) :
    Option Match :=
  match self.checkBucket hash hay pos stop with
  | some m => some m
  | none =>
    if pos + self.hashLen ≥ stop then none
    else findFrom self hay stop (pos + 1) (self.updateHash hash hay[pos]! hay[pos + self.hashLen]!)
termination_by stop - pos
decreasing_by omega

/-- `RabinKarp::find_at`: the leftmost-first needle in `hay[pos : stop]`. -/
def findAt (self : RabinKarp) (hay : @& ByteArray) (pos stop : Nat) : Option Match :=
  let stop := min stop hay.size
  if pos + self.hashLen > stop then none
  else self.findFrom hay stop pos (hashRange hay pos self.hashLen)

/-- `new`, but each needle is bucketed by the hash of its *last* `hashLen` bytes, for
`suffixIds`. -/
def newSuffix (patterns : Array ByteArray) : Option RabinKarp := do
  let rk ← new patterns
  let mut buckets : Array (Array (UInt64 × Nat)) := .replicate numBuckets #[]
  for id in [0:patterns.size] do
    let p := patterns[id]!
    let hash := hashRange p (p.size - rk.hashLen) rk.hashLen
    buckets := buckets.modify (bucketIndex hash) (·.push (hash, id))
  return { rk with buckets }

/-- The IDs, in order, of the bucket entries with hash `hash` that pass `ok`. -/
private def idsWhere (self : RabinKarp) (hash : UInt64) (ok : Nat → Bool) : Array Nat :=
  (self.buckets[bucketIndex hash]!).foldl (init := #[]) fun out (h, id) =>
    if h == hash && ok id then out.push id else out

/-- Every needle that is a prefix of `hay` (an overlapping search anchored at 0). -/
def prefixIds (self : RabinKarp) (hay : @& ByteArray) : Array Nat :=
  if hay.size < self.hashLen then #[]
  else self.idsWhere (hashRange hay 0 self.hashLen) fun id => self.verify id hay 0 hay.size

/-- Every needle that is a suffix of `hay`; `self` is from `newSuffix`. -/
def suffixIds (self : RabinKarp) (hay : @& ByteArray) : Array Nat :=
  if hay.size < self.hashLen then #[]
  else self.idsWhere (hashRange hay (hay.size - self.hashLen) self.hashLen) fun id =>
    let n := (self.patterns[id]!).size
    n ≤ hay.size && (self.verify id hay (hay.size - n) hay.size)

end RabinKarp

end Leangrep.AhoCorasick.Packed
