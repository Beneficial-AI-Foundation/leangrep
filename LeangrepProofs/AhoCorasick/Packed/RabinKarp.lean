import Leangrep.AhoCorasick.Packed.RabinKarp
import LeangrepProofs.Basic

/-!
# The packed Rabin-Karp: the rolling hash

Proofs about `Leangrep/AhoCorasick/Packed/RabinKarp.lean`. In plain words:

* `updateHash_hashRange`: when `hash2pow` is `2^(hashLen-1)` (what `new` establishes after
  P13.1), the rolling update of the hash of one window gives the hash of the next window.
* `verify_iff`: `verify` is true exactly when the needle occurs at that position.
* `hashRange_congr`: the hash of a window depends only on its bytes.

The specification (`Occurs`, `IsLeftmostFirst`, `NoOccurrence`, `pow2`, `prefixKey`, `suffixKey`,
`WF`) is what P13.3 to P13.5 prove `new`, `newSuffix`, `findAt` and `matchAt` against.
-/

namespace Leangrep.AhoCorasick.Packed
open RabinKarp Leangrep.Proofs

/-- `pat` occurs in `hay` at `pos` and ends by `stop`. -/
def Occurs (pat hay : ByteArray) (pos stop : Nat) : Prop :=
  pos + pat.size ≤ stop ∧ ∀ j, j < pat.size → hay[pos + j]! = pat[j]!

instance (pat hay : ByteArray) (pos stop : Nat) : Decidable (Occurs pat hay pos stop) := by
  unfold Occurs; exact inferInstance

/-- `m` is the leftmost-first match of `pats` in `hay[pos:stop]`: the smallest start, then the
smallest needle index, the needle ending by `stop`. -/
structure IsLeftmostFirst (pats : Array ByteArray) (hay : ByteArray) (pos stop : Nat) (m : Match) :
    Prop where
  id_lt : m.id < pats.size
  start_ge : pos ≤ m.start
  stop_eq : m.stop = m.start + pats[m.id]!.size
  occurs : Occurs pats[m.id]! hay m.start stop
  leftmost : ∀ p id, pos ≤ p → p < m.start → id < pats.size → ¬ Occurs pats[id]! hay p stop
  first : ∀ id, id < m.id → ¬ Occurs pats[id]! hay m.start stop

/-- No needle occurs in `hay[pos:stop]`. -/
def NoOccurrence (pats : Array ByteArray) (hay : ByteArray) (pos stop : Nat) : Prop :=
  ∀ p id, pos ≤ p → id < pats.size → ¬ Occurs pats[id]! hay p stop

/-- `2^n` in `UInt64`, wrapping: what Rust's loop of `wrapping_shl(1)` computes. -/
def pow2 : Nat → UInt64
  | 0 => 1
  | n + 1 => pow2 n * 2

/-- The hash `new` files a needle under: of its first `hashLen` bytes. -/
def prefixKey (hashLen : Nat) (p : ByteArray) : UInt64 := hashRange p 0 hashLen
/-- The hash `newSuffix` files a needle under: of its last `hashLen` bytes. -/
def suffixKey (hashLen : Nat) (p : ByteArray) : UInt64 := hashRange p (p.size - hashLen) hashLen

/-- What `new` (with `key := prefixKey rk.hashLen`) and `newSuffix` (with `suffixKey`) establish. -/
structure WF (rk : RabinKarp) (pats : Array ByteArray) (key : ByteArray → UInt64) : Prop where
  patterns_eq : rk.patterns = pats
  size_pos : 0 < pats.size
  hashLen_pos : 0 < rk.hashLen
  hashLen_le : ∀ id, id < pats.size → rk.hashLen ≤ pats[id]!.size
  hash2pow_eq : rk.hash2pow = pow2 (rk.hashLen - 1)
  buckets_size : rk.buckets.size = numBuckets
  /-- Every needle is in the bucket of its key. -/
  mem_bucket : ∀ id, id < pats.size →
    (key pats[id]!, id) ∈ rk.buckets[bucketIndex (key pats[id]!)]!.toList
  /-- A bucket holds nothing else. -/
  bucket_sound : ∀ b h id, b < numBuckets → (h, id) ∈ rk.buckets[b]!.toList →
    id < pats.size ∧ h = key pats[id]! ∧ bucketIndex h = b
  /-- A bucket lists its needles in ID order. -/
  bucket_sorted : ∀ b, b < numBuckets → (rk.buckets[b]!.toList.map (·.2)).Pairwise (· < ·)

theorem go_step (hay : ByteArray) (pos len i : Nat) (h : UInt64) (hi : i < len) :
    hashRange.go hay pos len i h =
      hashRange.go hay pos len (i + 1) ((h <<< 1) + (hay[pos + i]!).toUInt64) := by
  rw [hashRange.go]; simp [hi]

theorem go_done (hay : ByteArray) (pos len i : Nat) (h : UInt64) (hi : ¬ i < len) :
    hashRange.go hay pos len i h = h := by
  rw [hashRange.go]; simp [hi]

theorem go_succ (hay : ByteArray) (pos n : Nat) : ∀ (k i : Nat) (h : UInt64), i + k = n →
    hashRange.go hay pos (n + 1) i h =
      hashRange.go hay pos n i h * 2 + (hay[pos + n]!).toUInt64 := by
  intro k
  induction k with
  | zero =>
    intro i h hik
    have : i = n := by omega
    subst this
    rw [go_step _ _ _ _ _ (by omega), go_done _ _ _ _ _ (by omega), go_done _ _ _ _ _ (by omega)]
    grind
  | succ k ih =>
    intro i h hik
    rw [go_step _ _ (n + 1) _ _ (by omega), go_step _ _ n _ _ (by omega)]
    exact ih (i + 1) _ (by omega)

theorem hashRange_zero (hay : ByteArray) (pos : Nat) : hashRange hay pos 0 = 0 := by
  unfold hashRange; rw [go_done _ _ _ _ _ (by omega)]

/-- Peel the last byte. -/
theorem hashRange_succ (hay : ByteArray) (pos n : Nat) :
    hashRange hay pos (n + 1) = hashRange hay pos n * 2 + (hay[pos + n]!).toUInt64 := by
  unfold hashRange; exact go_succ hay pos n n 0 0 (by omega)

/-- Peel the first byte. -/
theorem hashRange_succ_left (hay : ByteArray) (pos : Nat) : ∀ n,
    hashRange hay pos (n + 1) = (hay[pos]!).toUInt64 * pow2 n + hashRange hay (pos + 1) n := by
  intro n
  induction n with
  | zero => rw [hashRange_succ, hashRange_zero, hashRange_zero]; simp [pow2]
  | succ n ih =>
    rw [hashRange_succ, ih, hashRange_succ hay (pos + 1) n]
    have : pos + 1 + n = pos + (n + 1) := by omega
    rw [this]; simp only [pow2]; grind

/-- The rolling update is the hash of the next window, when `hash2pow = 2^(hashLen-1)`. -/
theorem updateHash_hashRange (rk : RabinKarp) (hay : ByteArray) (pos : Nat)
    (hpos : 0 < rk.hashLen) (h2 : rk.hash2pow = pow2 (rk.hashLen - 1)) :
    rk.updateHash (hashRange hay pos rk.hashLen) hay[pos]! hay[pos + rk.hashLen]!
      = hashRange hay (pos + 1) rk.hashLen := by
  obtain ⟨n, hn⟩ : ∃ n, rk.hashLen = n + 1 := ⟨rk.hashLen - 1, by omega⟩
  unfold updateHash
  rw [h2, hn]
  simp only [Nat.add_sub_cancel]
  rw [hashRange_succ_left, hashRange_succ hay (pos + 1) n]
  have : pos + 1 + n = pos + (n + 1) := by omega
  rw [this]; grind

/-- info: 'Leangrep.AhoCorasick.Packed.updateHash_hashRange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms updateHash_hashRange

/-- P13.1's `hash2pow` is `pow2`. -/
theorem repeat_shift_eq_pow2 (n : Nat) : Nat.repeat (fun h : UInt64 => h <<< 1) n 1 = pow2 n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Nat.repeat, ih, pow2]; grind

theorem verify_iff (rk : RabinKarp) (id : Nat) (hay : ByteArray) (pos stop : Nat) :
    rk.verify id hay pos stop = true ↔ Occurs rk.patterns[id]! hay pos stop := by
  unfold RabinKarp.verify Occurs
  simp [nat_all_eq_true]

/-- info: 'Leangrep.AhoCorasick.Packed.verify_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms verify_iff

/-- The hash of a window depends only on its bytes. -/
theorem hashRange_congr (a b : ByteArray) (pa pb len : Nat)
    (h : ∀ j, j < len → a[pa + j]! = b[pb + j]!) : hashRange a pa len = hashRange b pb len := by
  induction len with
  | zero => rw [hashRange_zero, hashRange_zero]
  | succ n ih => rw [hashRange_succ, hashRange_succ, ih (fun j hj => h j (by omega)), h n (by omega)]

/-- info: 'Leangrep.AhoCorasick.Packed.hashRange_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hashRange_congr

end Leangrep.AhoCorasick.Packed
