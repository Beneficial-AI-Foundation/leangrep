import CODE.Leangrep.RegexSyntax.Rank
import CODE.Leangrep.AhoCorasick.Packed.Teddy.Builder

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
- Beyond Rust (P13.6, A-24): `Skip` and `findAtSkip` (the skip scan) are not Rust's. Rust searches
  many needles with Teddy, which is SIMD and out of scope here; the skip scan tests one byte offset
  of each window against a 256-entry table in a tight loop and verifies only the positions that
  pass. A-24 accepts the deviation. Nothing calls them until P13.8; P13.7 proves `findAtSkip` equals
  `findAt`. Since P21.16 (A-78) a `Skip` also holds the Teddy searcher of its needles
  (`Teddy/Builder.lean`), and the prefilter searches with `Teddy.find` (`Packed/Teddy.lean`, C), whose
  Lean body is `findAtSkip`.
- Not ported: `memory_usage`, and the packed searcher's 128-pattern limit (it belongs to
  Teddy's builder, not to this module).
- `verify` compares through `verifyGo` (P18.4a): a loop over machine-word indices whose reads are
  not checked, since the needle is known to lie inside the haystack. Rust's `Pattern::is_prefix`
  compares the two slices four bytes at a time. The port's first form (`Nat.all` over checked
  reads) is kept as the branch for a `stop` past the haystack, so `verify` is that form on every
  input (`verify_eq`, `LeangrepProofs/AhoCorasick/Packed/RabinKarp.lean`).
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

/-- `i + 1` does not wrap below a bound (for the termination proofs below). -/
private theorem toNat_succ_of_lt (i lim : USize) (hi : i < lim) : (i + 1).toNat = i.toNat + 1 := by
  have hlt := USize.lt_iff_toNat_lt.mp hi
  have hsz := lim.toNat_lt_size
  rw [USize.toNat_add]
  have h1 : (1 : USize).toNat = 1 := by simp
  rw [h1]
  exact Nat.mod_eq_of_lt (by have := USize.size_eq_two_pow; omega)

/-- The loop of `verify`: is `hay[pos + i] = pat[i]` for every `i` from `j` on? The needle lies
inside the haystack (`h`), so no read is checked, and the indices are machine words. -/
def verifyGo (pat hay : @& ByteArray) (pos j : USize) (h : pos.toNat + pat.size ≤ hay.size) : Bool :=
  if hj : j < pat.usize then
    have hj' : j.toNat < pat.size :=
      Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hj) (by simpa [ByteArray.usize] using Nat.mod_le _ _)
    have hi : (pos + j).toNat < hay.size := by
      have : (pos + j).toNat ≤ pos.toNat + j.toNat := by rw [USize.toNat_add]; exact Nat.mod_le _ _
      omega
    if hay.uget (pos + j) hi == pat.uget j hj' then verifyGo pat hay pos (j + 1) h else false
  else true
termination_by pat.usize.toNat - j.toNat
decreasing_by
  have := toNat_succ_of_lt j pat.usize hj
  have := USize.lt_iff_toNat_lt.mp hj
  omega

/-- `RabinKarp::verify`: is needle `id` a prefix of `hay[pos : stop]`? When that range lies inside
the haystack, the comparison is `verifyGo`. The other branch is the function as it was before
P18.4a: it runs only for a `stop` past the haystack, which no caller passes, or for a haystack of
`USize.size` bytes or more, which cannot exist at run time. So the function is equal to its first
form with no hypothesis (`verify_eq`, `LeangrepProofs`). -/
def verify (self : RabinKarp) (id : Nat) (hay : @& ByteArray) (pos stop : Nat) : Bool :=
  let pat := self.patterns[id]!
  if h : pos + pat.size ≤ stop ∧ stop ≤ hay.size ∧ hay.usize.toNat = hay.size then
    verifyGo pat hay pos.toUSize 0 (by
      have : pos.toUSize.toNat ≤ pos := by simpa [Nat.toUSize] using Nat.mod_le _ _
      omega)
  else pos + pat.size ≤ stop && pat.size.all fun j _ => hay[pos + j]! == pat[j]!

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

/-- A skip table for a needle set: one byte offset `k` below the hash length, and the needles
filed by their byte at `k`. A position whose byte at `k` is not in `set` starts no needle. -/
structure Skip where
  /-- The offset whose byte is tested, below `hashLen`. -/
  k : Nat
  /-- `set[b] ≠ 0` iff some needle has byte `b` at offset `k`. -/
  set : ByteArray
  hs : set.size = 256
  /-- `groups[b]`: the needles with byte `b` at offset `k`, in ID order. -/
  groups : Array (Array Nat)
  /-- Verify a candidate by its window hash (short windows) and not needle by needle. -/
  byHash : Bool
  /-- The Teddy searcher of the same needles (P21.16): what the C of `Teddy.find` reads. -/
  teddy : Teddy

def offsetSet (patterns : Array ByteArray) (k : Nat) : ByteArray :=
  patterns.foldl (fun set p => set.set! p[k]!.toNat 1) (ByteArray.mk (.replicate 256 0))

def offsetGroups (patterns : Array ByteArray) (k : Nat) : Array (Array Nat) :=
  (List.range patterns.size).foldl (fun g id => g.modify (patterns[id]![k]!).toNat (·.push id))
    (.replicate 256 #[])

/-- How common the bytes at offset `k` are: the sum of their ranks (plus one each). Only a
heuristic: every `k` below `hashLen` gives the same answers. -/
def offsetCost (patterns : Array ByteArray) (k : Nat) : Nat :=
  let set := offsetSet patterns k
  (List.range 256).foldl
    (fun c b => if set[b]! != 0 then c + (RegexSyntax.Rank.BYTE_FREQUENCIES[b]!).toNat + 1 else c) 0

/-- The skip table of a searcher, or `none` for more than 64 needles (the rolling scan stays). -/
def Skip.new (rk : RabinKarp) : Option Skip :=
  if rk.patterns.size > 64 then none else
  let k := (List.range rk.hashLen).foldl
    (fun best k => if offsetCost rk.patterns k < offsetCost rk.patterns best then k else best) 0
  let set := offsetSet rk.patterns k
  if hs : set.size = 256 then
    some { k, set, hs, groups := offsetGroups rk.patterns k, byHash := rk.hashLen ≤ 8,
           teddy := .new rk.patterns }
  else none

/-- The first `j` in `[i, lim)` whose byte is in `set`, or `lim`. -/
def scanSet (set hay : @& ByteArray) (i lim : USize) (hs : set.size = 256)
    (h : lim.toNat ≤ hay.size) : USize :=
  if hi : i < lim then
    let b := hay.uget i (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hi) h)
    if set.uget b.toUSize (by rw [hs]; simpa using UInt8.toNat_lt b) != 0 then i
    else scanSet set hay (i + 1) lim hs h
  else lim
termination_by lim.toNat - i.toNat
decreasing_by
  have := toNat_succ_of_lt i lim hi
  have := USize.lt_iff_toNat_lt.mp hi
  omega

/-- The first needle of `group` (IDs in order) that is a prefix of `hay[pos : stop]`. -/
def checkGroup (self : RabinKarp) (group : @& Array Nat) (hay : @& ByteArray) (pos stop : Nat)
    (i : Nat) : Option Match :=
  if h : i < group.size then
    let id := group[i]
    if self.verify id hay pos stop then some ⟨id, pos, pos + self.patterns[id]!.size⟩
    else self.checkGroup group hay pos stop (i + 1)
  else none
termination_by group.size - i

/-- The first needle (by ID) at `pos` that ends by `stop`; `b` is the byte at `pos + s.k`. -/
@[inline] def candidate (self : RabinKarp) (s : Skip) (hay : @& ByteArray) (pos stop : Nat)
    (b : UInt8) : Option Match :=
  if s.byHash then self.checkBucket (hashRange hay pos self.hashLen) hay pos stop
  else self.checkGroup s.groups[b.toNat]! hay pos stop 0

/-- The scan of `findAtSkip` from the byte index `i` (a position plus `s.k`). The test `i ≤ j`
always holds (`scanSet` never goes back); it is there so that termination needs no lemma. -/
def findSkipFrom (self : RabinKarp) (s : Skip) (hay : @& ByteArray) (stop : Nat) (lim : USize)
    (h : lim.toNat ≤ hay.size) (i : USize) : Option Match :=
  let j := scanSet s.set hay i lim s.hs h
  if _hj : i ≤ j ∧ j < lim then
    match self.candidate s hay (j.toNat - s.k) stop hay[j.toNat]! with
    | some m => some m
    | none => self.findSkipFrom s hay stop lim h (j + 1)
  else none
termination_by lim.toNat - i.toNat
decreasing_by
  -- the goal names the scan's result by its definition: restate it with `j`
  show lim.toNat - (j + 1).toNat < lim.toNat - i.toNat
  have := toNat_succ_of_lt j lim _hj.2
  have := USize.le_iff_toNat_le.mp _hj.1
  have := USize.lt_iff_toNat_lt.mp _hj.2
  omega

/-- `findAt` by the skip. A haystack of `USize.size` bytes or more cannot exist at run time; the
test sends it to `findAt`, so that the two functions are equal with no hypothesis on the size. -/
def findAtSkip (self : RabinKarp) (s : Skip) (hay : @& ByteArray) (pos stop : Nat) : Option Match :=
  if hay.size < USize.size then
    let stop := min stop hay.size
    if pos + self.hashLen > stop then none else
    let lim := (stop - self.hashLen + s.k + 1).toUSize
    if h : lim.toNat ≤ hay.size then self.findSkipFrom s hay stop lim h (pos + s.k).toUSize
    else self.findAt hay pos stop
  else self.findAt hay pos stop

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
def idsWhere (self : RabinKarp) (hash : UInt64) (ok : Nat → Bool) : Array Nat :=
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
