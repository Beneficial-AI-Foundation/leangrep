import CODE.Leangrep.AhoCorasick.Packed.RabinKarp
import PROOF.LeangrepProofs.Basic

/-!
# The packed Rabin-Karp: the rolling hash

Proofs about `Leangrep/AhoCorasick/Packed/RabinKarp.lean`. In plain words:

* `updateHash_hashRange`: when `hash2pow` is `2^(hashLen-1)` (what `new` establishes after
  P13.1), the rolling update of the hash of one window gives the hash of the next window.
* `verify_iff`: `verify` is true exactly when the needle occurs at that position.
* `verifyGo_iff`, `verify_eq` (P18.4a): the machine-word loop that `verify` runs since P18.4a is true
  exactly when every byte of the needle is the haystack's, and `verify` is the function it was before,
  on every input. `verify_iff` is proved from `verify_eq`; its statement is P13.2's.
* `hashRange_congr`: the hash of a window depends only on its bytes.
* `bucketsOf_spec`: the bucket loop of `new` and `newSuffix`, as a fold, files each needle `id < n` under
  its key and nothing else, in ID order.
* `new_wf`, `newSuffix_wf` (P13.3): a searcher `new` (or `newSuffix`) returns satisfies `WF`: the needles
  kept, the hash length positive and at most every needle's length, `hash2pow` right, 64 buckets, each
  holding exactly the needles of its key, in ID order.
* `checkBucket_eq_some_iff` (P13.4): with the window's true hash, the bucket check finds the first needle
  (by ID) that occurs at that position.
* `findFrom_eq_some_iff`, `findAt_eq_some_iff`, `findAt_eq_none_iff`, `matchAt_eq_some_iff` (P13.4): for a
  searcher with `WF`, `findAt` returns exactly the leftmost-first occurrence (`IsLeftmostFirst`: smallest start
  at or after `pos`, then smallest needle index, ending by `min stop hay.size`) and `none` exactly when no needle
  occurs; `matchAt` is the same anchored at `pos`. `findAt_spec`, `findAt_none_spec` and `matchAt_spec` say it
  of a searcher `new` returns, with no invariant in the hypotheses.
* `prefixIds_spec`, `suffixIds_spec` (P13.5): for a searcher `new` (`newSuffix`) returns, `prefixIds`
  (`suffixIds`) returns, in ID order, exactly the needles that are a prefix (a suffix) of the haystack.
  Both go through `idsWhere_spec` (the fold of `idsWhere` as a filter of one bucket) and
  `eq_of_pairwise_lt_of_mem_iff` (two strictly increasing lists with the same members are equal).
* `Skip.new_wf`, `set_of_occurs`, `findAtSkip_eq` (P13.7): the skip table `Skip.new` builds satisfies `SkipWF`
  (an offset `k` below the hash length, a 256-entry set that holds exactly the bytes at offset `k` of some
  needle, and 256 groups that file each needle under that byte, in ID order); where a needle occurs, the
  byte at offset `k` is in the set; and `findAtSkip` equals `findAt` for the searcher `new` returns and the
  table `Skip.new` returns, with no condition on the haystack or the range. The pieces: `offsetSet_spec` and
  `groupsOf_spec` (the two table folds), `scanSet_spec` (the loop returns the first index in `[i, lim)`
  whose byte is in the set, or `lim`; the pattern of `findByteFrom_spec`), `checkGroup_eq` (a `find?` on
  the group), `candidate_some_facts` and `candidate_isSome` (the first needle at a position, both branches),
  `findSkipFrom_spec` (by induction on `lim - i`: the result is the leftmost-first match from position
  `i - k`, or `NoOccurrence`).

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

/-- The loop of `verify` (P18.4a) from `j` on: true exactly when every byte of the needle from `j` on
is the haystack's. By induction on the bytes left; `hsz` (true of every array at run time) is what
makes the machine-word index `pos + j` the number `pos.toNat + j.toNat`. -/
theorem verifyGo_iff (pat hay : ByteArray) (pos : USize) (h : pos.toNat + pat.size ≤ hay.size)
    (hsz : hay.size < USize.size) : ∀ (n : Nat) (j : USize), pat.size - j.toNat = n →
      (verifyGo pat hay pos j h = true ↔
        ∀ i, j.toNat ≤ i → i < pat.size → hay[pos.toNat + i]! = pat[i]!) := by
  have hus : pat.usize.toNat = pat.size := by
    simp [ByteArray.usize, Nat.toUSize, Nat.mod_eq_of_lt (show pat.size < USize.size by omega)]
  intro n
  induction n with
  | zero =>
    intro j hn
    rw [verifyGo]
    have hj : ¬ j < pat.usize := by rw [USize.lt_iff_toNat_lt, hus]; omega
    simp only [hj, dite_false, true_iff]
    intro i h1 h2
    omega
  | succ n ih =>
    intro j hn
    rw [verifyGo]
    have hjn : j.toNat < pat.size := by omega
    have hj : j < pat.usize := by rw [USize.lt_iff_toNat_lt, hus]; exact hjn
    have hadd : (pos + j).toNat = pos.toNat + j.toNat := by
      rw [USize.toNat_add]; exact Nat.mod_eq_of_lt (by have := USize.size_eq_two_pow; omega)
    have hsucc : (j + 1).toNat = j.toNat + 1 := toNat_succ_of_lt j pat.usize hj
    simp only [hj, dite_true, uget_eq, hadd]
    by_cases hb : hay[pos.toNat + j.toNat]! = pat[j.toNat]!
    · simp only [hb, beq_self_eq_true, ite_true]
      rw [ih (j + 1) (by omega), hsucc]
      constructor
      · intro hall i h1 h2
        by_cases hij : i = j.toNat
        · subst hij; exact hb
        · exact hall i (by omega) h2
      · intro hall i h1 h2
        exact hall i (by omega) h2
    · have hne : (hay[pos.toNat + j.toNat]! == pat[j.toNat]!) = false := by simpa using hb
      simp only [hne, Bool.false_eq_true, ite_false, false_iff]
      intro hall
      exact hb (hall j.toNat (Nat.le_refl _) hjn)

/-- info: 'Leangrep.AhoCorasick.Packed.verifyGo_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms verifyGo_iff

/-- `verify` is the function it was before P18.4a: its body with the comparison written as
`Nat.all` over checked reads. No hypothesis: outside the loop's domain the function still is that
body. -/
theorem verify_eq (rk : RabinKarp) (id : Nat) (hay : ByteArray) (pos stop : Nat) :
    rk.verify id hay pos stop =
      (pos + rk.patterns[id]!.size ≤ stop &&
        rk.patterns[id]!.size.all fun j _ => hay[pos + j]! == rk.patterns[id]![j]!) := by
  unfold RabinKarp.verify
  dsimp only
  split
  · rename_i h
    obtain ⟨hle, hstop, hu⟩ := h
    have hsz : hay.size < USize.size := by rw [← hu]; exact hay.usize.toNat_lt_size
    have hpos : pos.toUSize.toNat = pos := by
      simp [Nat.toUSize, Nat.mod_eq_of_lt (show pos < USize.size by omega)]
    rw [Bool.eq_iff_iff, verifyGo_iff _ hay pos.toUSize (by omega) hsz _ 0 rfl, Bool.and_eq_true,
      decide_eq_true_eq, nat_all_eq_true]
    simp only [hpos, beq_iff_eq, hle, true_and]
    constructor
    · intro hall i hi; exact hall i (by simp) hi
    · intro hall i _ hi; exact hall i hi
  · rfl

/-- info: 'Leangrep.AhoCorasick.Packed.verify_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms verify_eq

theorem verify_iff (rk : RabinKarp) (id : Nat) (hay : ByteArray) (pos stop : Nat) :
    rk.verify id hay pos stop = true ↔ Occurs rk.patterns[id]! hay pos stop := by
  rw [verify_eq]
  unfold Occurs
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

/-- The bucket loop of `new` and `newSuffix` as a fold: what the `for` unfolds to. -/
def bucketsOf (patterns : Array ByteArray) (key : ByteArray → UInt64) (n : Nat) :
    Array (Array (UInt64 × Nat)) :=
  (List.range' 0 n).foldl
    (fun buckets id => buckets.modify (bucketIndex (key patterns[id]!)) (·.push (key patterns[id]!, id)))
    (.replicate numBuckets #[])

theorem bucketIndex_lt (h : UInt64) : bucketIndex h < numBuckets := by
  unfold bucketIndex numBuckets
  rw [UInt64.toNat_mod]
  have : (Nat.toUInt64 64).toNat = 64 := by decide
  rw [this]
  exact Nat.mod_lt _ (by omega)

/-- info: 'Leangrep.AhoCorasick.Packed.bucketIndex_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms bucketIndex_lt

theorem bucketsOf_zero (patterns : Array ByteArray) (key : ByteArray → UInt64) :
    bucketsOf patterns key 0 = .replicate numBuckets #[] := rfl

theorem bucketsOf_succ (patterns : Array ByteArray) (key : ByteArray → UInt64) (n : Nat) :
    bucketsOf patterns key (n + 1) =
      (bucketsOf patterns key n).modify (bucketIndex (key patterns[n]!)) (·.push (key patterns[n]!, n)) := by
  unfold bucketsOf
  rw [List.range'_concat, List.foldl_append]
  simp

theorem modify_get! {α : Type} [Inhabited α] (xs : Array α) (f : α → α) (j b : Nat) (hb : b < xs.size) :
    (xs.modify j f)[b]! = if j = b then f xs[b]! else xs[b]! := by
  have h2 : b < (xs.modify j f).size := by rw [Array.size_modify]; exact hb
  rw [getElem!_pos (xs.modify j f) b h2, Array.getElem_modify, getElem!_pos xs b hb]

/-- The invariant of the fold, by induction on `n` (`List.range'_concat`, `List.foldl_append`). -/
theorem bucketsOf_spec (patterns : Array ByteArray) (key : ByteArray → UInt64) :
    ∀ n, n ≤ patterns.size →
      (bucketsOf patterns key n).size = numBuckets ∧
      (∀ id, id < n →
        (key patterns[id]!, id) ∈ (bucketsOf patterns key n)[bucketIndex (key patterns[id]!)]!.toList) ∧
      (∀ b h id, b < numBuckets → (h, id) ∈ (bucketsOf patterns key n)[b]!.toList →
        id < n ∧ h = key patterns[id]! ∧ bucketIndex h = b) ∧
      (∀ b, b < numBuckets → ((bucketsOf patterns key n)[b]!.toList.map (·.2)).Pairwise (· < ·)) := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨by simp [bucketsOf_zero], fun id h => by omega, ?_, ?_⟩
    · intro b h id hb hm
      rw [bucketsOf_zero, getElem!_pos _ _ (by simpa using hb)] at hm
      simp at hm
    · intro b hb
      rw [bucketsOf_zero, getElem!_pos _ _ (by simpa using hb)]
      simp
  | succ n ih =>
    intro hn
    obtain ⟨hsz, hmem, hsound, hsort⟩ := ih (by omega)
    rw [bucketsOf_succ]
    generalize hB : bucketsOf patterns key n = B at *
    generalize hk : key patterns[n]! = k
    have hget : ∀ b, b < numBuckets →
        (B.modify (bucketIndex k) (·.push (k, n)))[b]!.toList =
          if bucketIndex k = b then B[b]!.toList ++ [(k, n)] else B[b]!.toList := by
      intro b hb
      rw [modify_get! _ _ _ _ (by omega)]
      split <;> simp [Array.toList_push]
    refine ⟨by rw [Array.size_modify]; exact hsz, ?_, ?_, ?_⟩
    · intro id hid
      rw [hget _ (bucketIndex_lt _)]
      by_cases hidn : id = n
      · subst hidn; rw [hk]; simp
      · have := hmem id (by omega)
        split <;> simp_all
    · intro b h id hb hm
      rw [hget b hb] at hm
      split at hm
      · next hbi =>
        simp only [List.mem_append, List.mem_singleton] at hm
        rcases hm with hm | hm
        · obtain ⟨a1, a2, a3⟩ := hsound b h id hb hm
          exact ⟨by omega, a2, a3⟩
        · simp only [Prod.mk.injEq] at hm
          obtain ⟨h1, h2⟩ := hm
          refine ⟨by omega, ?_, ?_⟩
          · rw [h1, h2]; exact hk.symm
          · rw [h1]; exact hbi
      · obtain ⟨a1, a2, a3⟩ := hsound b h id hb hm
        exact ⟨by omega, a2, a3⟩
    · intro b hb
      rw [hget b hb]
      split
      · rw [List.map_append, List.pairwise_append]
        refine ⟨hsort b hb, by simp, ?_⟩
        intro a ha c hc
        simp only [List.map_singleton, List.mem_singleton] at hc
        subst hc
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
        have := (hsound b x.1 x.2 hb (by simpa using hx)).1
        simpa using this
      · exact hsort b hb

/-- info: 'Leangrep.AhoCorasick.Packed.bucketsOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bucketsOf_spec

/-- What `new` returns: the loop is `bucketsOf`, and the guard held. -/
theorem new_eq (pats : Array ByteArray) (rk : RabinKarp) (h : RabinKarp.new pats = some rk) :
    (!pats.isEmpty && pats.all fun x => !x.isEmpty) = true ∧
    rk = { patterns := pats,
           buckets := bucketsOf pats
             (fun p => hashRange p 0 (pats.foldl (fun m p => min m p.size) pats[0]!.size)) pats.size,
           hashLen := pats.foldl (fun m p => min m p.size) pats[0]!.size,
           hash2pow := Nat.repeat (fun h : UInt64 => h <<< 1)
             (pats.foldl (fun m p => min m p.size) pats[0]!.size - 1) 1 } := by
  simp only [RabinKarp.new, guard, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    List.forIn_pure_yield_eq_foldl, bind_pure_comp] at h
  split at h
  · next hg =>
    simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.map_eq_map, Option.map_some,
      Option.some.injEq, Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one] at h
    exact ⟨hg, by rw [← h]; rfl⟩
  · simp [failure, Alternative.failure] at h

/-- What `newSuffix` returns: `new`'s searcher with the buckets keyed by each needle's last bytes. -/
theorem newSuffix_eq (pats : Array ByteArray) (rk : RabinKarp) (h : RabinKarp.newSuffix pats = some rk) :
    ∃ rk0, RabinKarp.new pats = some rk0 ∧
      rk = { rk0 with
        buckets := (bucketsOf pats (fun p => hashRange p (p.size - rk0.hashLen) rk0.hashLen) pats.size) } := by
  simp only [RabinKarp.newSuffix, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    List.forIn_pure_yield_eq_foldl, bind_pure_comp] at h
  cases h0 : RabinKarp.new pats with
  | none => simp [h0] at h
  | some rk0 =>
    simp only [h0, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.map_eq_map, Option.map_some,
      Option.some.injEq, Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one] at h
    exact ⟨rk0, rfl, by rw [← h]; rfl⟩

/-- The running minimum of the needle sizes: at most the start and every size, positive if all are. -/
theorem foldl_min_size (l : List ByteArray) : ∀ m : Nat,
    l.foldl (fun m p => min m p.size) m ≤ m ∧
    (∀ p ∈ l, l.foldl (fun m p => min m p.size) m ≤ p.size) ∧
    (0 < m → (∀ p ∈ l, 0 < p.size) → 0 < l.foldl (fun m p => min m p.size) m) := by
  induction l with
  | nil => intro m; simp
  | cons a l ih =>
    intro m
    obtain ⟨h1, h2, h3⟩ := ih (min m a.size)
    simp only [List.foldl_cons]
    refine ⟨by omega, ?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · omega
      · exact h2 p hp
    · intro hm hp
      have := hp a (by simp)
      exact h3 (by omega) (fun p hp' => hp p (List.mem_cons_of_mem _ hp'))

theorem guard_facts (pats : Array ByteArray) (hg : (!pats.isEmpty && pats.all fun x => !x.isEmpty) = true) :
    0 < pats.size ∧ ∀ id, id < pats.size → 0 < pats[id]!.size := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', Array.all_eq_true] at hg
  obtain ⟨h1, h2⟩ := hg
  refine ⟨?_, fun id hid => ?_⟩
  · cases pats with
    | mk l => cases l with
      | nil => simp at h1
      | cons a l => simp
  · rw [getElem!_pos pats id hid]
    have := h2 id hid
    simp only [ByteArray.isEmpty, beq_eq_false_iff_ne, ne_eq] at this
    omega

theorem hashLen_facts (pats : Array ByteArray)
    (hg : (!pats.isEmpty && pats.all fun x => !x.isEmpty) = true) :
    0 < pats.foldl (fun m p => min m p.size) pats[0]!.size ∧
    ∀ id, id < pats.size → pats.foldl (fun m p => min m p.size) pats[0]!.size ≤ pats[id]!.size := by
  obtain ⟨hpos, hne⟩ := guard_facts pats hg
  rw [← Array.foldl_toList]
  obtain ⟨_, h2, h3⟩ := foldl_min_size pats.toList pats[0]!.size
  have hmem : ∀ id, id < pats.size → pats[id]! ∈ pats.toList := by
    intro id hid
    rw [getElem!_pos pats id hid]
    exact Array.getElem_mem_toList hid
  refine ⟨h3 (hne 0 hpos) fun p hp => ?_, fun id hid => h2 _ (hmem id hid)⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  have := hne i (by simpa using hi)
  rw [getElem!_pos pats i (by simpa using hi)] at this
  simpa using this

theorem new_wf (pats : Array ByteArray) (rk : RabinKarp) (h : RabinKarp.new pats = some rk) :
    WF rk pats (prefixKey rk.hashLen) := by
  obtain ⟨hg, hrk⟩ := new_eq pats rk h
  obtain ⟨hpos, hne⟩ := guard_facts pats hg
  obtain ⟨hl1, hl2⟩ := hashLen_facts pats hg
  subst hrk
  obtain ⟨b1, b2, b3, b4⟩ := bucketsOf_spec pats (prefixKey (pats.foldl (fun m p => min m p.size) pats[0]!.size))
    pats.size (Nat.le_refl _)
  exact ⟨rfl, hpos, hl1, hl2, (repeat_shift_eq_pow2 _), b1, b2, b3, b4⟩

/-- info: 'Leangrep.AhoCorasick.Packed.new_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms new_wf

theorem newSuffix_wf (pats : Array ByteArray) (rk : RabinKarp) (h : RabinKarp.newSuffix pats = some rk) :
    WF rk pats (suffixKey rk.hashLen) := by
  obtain ⟨rk0, h0, hrk⟩ := newSuffix_eq pats rk h
  have hw := new_wf pats rk0 h0
  subst hrk
  obtain ⟨b1, b2, b3, b4⟩ := bucketsOf_spec pats (suffixKey rk0.hashLen) pats.size (Nat.le_refl _)
  exact ⟨hw.patterns_eq, hw.size_pos, hw.hashLen_pos, hw.hashLen_le, hw.hash2pow_eq, b1, b2, b3, b4⟩

/-- info: 'Leangrep.AhoCorasick.Packed.newSuffix_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms newSuffix_wf

/-! ### P13.4: `findAt` and `matchAt` -/

/-- The bucket loop from index `i` is `find?` on the rest of the bucket. -/
theorem checkBucket_go_eq (rk : RabinKarp) (hash : UInt64) (hay : ByteArray) (pos stop : Nat)
    (bucket : Array (UInt64 × Nat)) : ∀ (n i : Nat), bucket.size - i = n →
    RabinKarp.checkBucket.go rk hash hay pos stop bucket i =
      ((bucket.toList.drop i).find? (fun e => e.1 == hash && rk.verify e.2 hay pos stop)).map
        (fun e => (⟨e.2, pos, pos + rk.patterns[e.2]!.size⟩ : Match)) := by
  intro n
  induction n with
  | zero =>
    intro i hn
    rw [RabinKarp.checkBucket.go]
    have hi : ¬ i < bucket.size := by omega
    have : bucket.toList.drop i = [] := List.drop_eq_nil_of_le (by simp; omega)
    simp [hi, this]
  | succ n ih =>
    intro i hn
    rw [RabinKarp.checkBucket.go]
    have hi : i < bucket.size := by omega
    have hd : bucket.toList.drop i = bucket[i] :: bucket.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hi)]; simp
    simp only [hi, dite_true, hd, List.find?_cons]
    rcases hb : bucket[i] with ⟨ph, id⟩
    by_cases hp : (ph == hash && rk.verify id hay pos stop) = true
    · simp [hp]
    · simp only [hp]
      simp only [Bool.not_eq_true] at hp
      simp
      exact ih (i + 1) (by omega)

/-- `checkBucket` is `find?` on the bucket of the hash. -/
theorem checkBucket_eq (rk : RabinKarp) (hash : UInt64) (hay : ByteArray) (pos stop : Nat) :
    rk.checkBucket hash hay pos stop =
      ((rk.buckets[bucketIndex hash]!).toList.find? (fun e => e.1 == hash && rk.verify e.2 hay pos stop)).map
        (fun e => (⟨e.2, pos, pos + rk.patterns[e.2]!.size⟩ : Match)) := by
  unfold RabinKarp.checkBucket
  rw [checkBucket_go_eq _ _ _ _ _ _ _ _ rfl]
  simp

/-- A needle that occurs at `pos` has the window's hash. -/
theorem prefixKey_of_occurs (rk : RabinKarp) (pats : Array ByteArray)
    (wf : WF rk pats (prefixKey rk.hashLen)) (hay : ByteArray) (pos stop : Nat)
    (id : Nat) (hid : id < pats.size)
    (hocc : Occurs pats[id]! hay pos stop) :
    prefixKey rk.hashLen pats[id]! = hashRange hay pos rk.hashLen := by
  unfold prefixKey
  apply hashRange_congr
  intro j hj
  have := hocc.2 j (by have := wf.hashLen_le id hid; omega)
  simpa using this.symm

/-- If a needle occurs at `pos`, the bucket check finds some needle (the first by ID). -/
theorem checkBucket_isSome_of_occurs (rk : RabinKarp) (pats : Array ByteArray)
    (wf : WF rk pats (prefixKey rk.hashLen)) (hay : ByteArray) (pos stop : Nat)
    (id : Nat) (hid : id < pats.size)
    (hocc : Occurs pats[id]! hay pos stop) :
    ∃ m, rk.checkBucket (hashRange hay pos rk.hashLen) hay pos stop = some m := by
  have hk := prefixKey_of_occurs rk pats wf hay pos stop id hid hocc
  have hmem := wf.mem_bucket id hid
  rw [hk] at hmem
  rw [checkBucket_eq]
  have hv : rk.verify id hay pos stop = true := by
    rw [verify_iff, wf.patterns_eq]; exact hocc
  have hfind : ((rk.buckets[bucketIndex (hashRange hay pos rk.hashLen)]!).toList.find?
      (fun e => e.1 == hashRange hay pos rk.hashLen && rk.verify e.2 hay pos stop)).isSome = true := by
    rw [List.find?_isSome]
    exact ⟨_, hmem, by simp [hv]⟩
  cases hf : (rk.buckets[bucketIndex (hashRange hay pos rk.hashLen)]!).toList.find?
      (fun e => e.1 == hashRange hay pos rk.hashLen && rk.verify e.2 hay pos stop) with
  | none => rw [hf] at hfind; simp at hfind
  | some e => exact ⟨_, rfl⟩

/-- What a bucket check that finds `m` says: the left to right half of `checkBucket_eq_some_iff`. -/
theorem checkBucket_some_facts (rk : RabinKarp) (pats : Array ByteArray)
    (wf : WF rk pats (prefixKey rk.hashLen)) (hay : ByteArray) (pos stop : Nat) (m : Match)
    (h : rk.checkBucket (hashRange hay pos rk.hashLen) hay pos stop = some m) :
    m.start = pos ∧ m.id < pats.size ∧ m.stop = pos + pats[m.id]!.size ∧
      Occurs pats[m.id]! hay pos stop ∧ ∀ id, id < m.id → ¬ Occurs pats[id]! hay pos stop := by
  rw [checkBucket_eq] at h
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hpe, as, bs, hsplit, hbefore⟩ := List.find?_eq_some_iff_append.mp he
  have hmem : e ∈ (rk.buckets[bucketIndex (hashRange hay pos rk.hashLen)]!).toList := by
    rw [hsplit]; simp
  simp only [Bool.and_eq_true, beq_iff_eq] at hpe
  obtain ⟨hh, hv⟩ := hpe
  obtain ⟨hid, hkey, hbi⟩ := wf.bucket_sound _ e.1 e.2 (bucketIndex_lt _) hmem
  rw [verify_iff, wf.patterns_eq] at hv
  refine ⟨rfl, hid, by simp [wf.patterns_eq], hv, ?_⟩
  intro id hlt hocc
  simp only at hlt
  have hid' : id < pats.size := by omega
  have hk := prefixKey_of_occurs rk pats wf hay pos stop id hid' hocc
  have hmem' := wf.mem_bucket id hid'
  rw [hk] at hmem'
  have hv' : rk.verify id hay pos stop = true := by
    rw [verify_iff, wf.patterns_eq]; exact hocc
  have hsorted := wf.bucket_sorted _ (bucketIndex_lt (hashRange hay pos rk.hashLen))
  rw [hsplit] at hmem' hsorted
  simp only [List.mem_append, List.mem_cons] at hmem'
  rcases hmem' with hm | hm | hm
  · have := hbefore _ hm
    simp [hv'] at this
  · have := congrArg Prod.snd hm
    simp only at this
    omega
  · rw [List.map_append, List.map_cons, List.pairwise_append, List.pairwise_cons] at hsorted
    have := hsorted.2.1.1 id (List.mem_map.mpr ⟨_, hm, rfl⟩)
    omega

/-- With the window's true hash, the bucket check finds the first needle (by ID) at `pos`. -/
theorem checkBucket_eq_some_iff (rk : RabinKarp) (pats : Array ByteArray)
    (wf : WF rk pats (prefixKey rk.hashLen)) (hay : ByteArray) (pos stop : Nat)
    (hstop : pos + rk.hashLen ≤ stop) (hsz : stop ≤ hay.size) (m : Match) :
    rk.checkBucket (hashRange hay pos rk.hashLen) hay pos stop = some m ↔
      (m.start = pos ∧ m.id < pats.size ∧ m.stop = pos + pats[m.id]!.size ∧
        Occurs pats[m.id]! hay pos stop ∧ ∀ id, id < m.id → ¬ Occurs pats[id]! hay pos stop) := by
  have _ := hsz
  have _ := hstop
  constructor
  · exact checkBucket_some_facts rk pats wf hay pos stop m
  · rintro ⟨hs, hid, hst, hocc, hfirst⟩
    obtain ⟨m0, hm0⟩ := checkBucket_isSome_of_occurs rk pats wf hay pos stop m.id hid hocc
    obtain ⟨s0, hid0, hst0, hocc0, hfirst0⟩ := checkBucket_some_facts rk pats wf hay pos stop m0 hm0
    have hideq : m0.id = m.id := by
      rcases Nat.lt_trichotomy m0.id m.id with hlt | heq | hgt
      · exact absurd hocc0 (hfirst _ hlt)
      · exact heq
      · exact absurd hocc (hfirst0 _ hgt)
    have : m0 = m := by
      cases m; cases m0
      simp_all
    rw [← this]; exact hm0

/-- info: 'Leangrep.AhoCorasick.Packed.checkBucket_eq_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms checkBucket_eq_some_iff

/-- The leftmost-first match is unique. -/
theorem IsLeftmostFirst.unique {pats : Array ByteArray} {hay : ByteArray} {pos stop : Nat} {m m' : Match}
    (h : IsLeftmostFirst pats hay pos stop m) (h' : IsLeftmostFirst pats hay pos stop m') : m = m' := by
  have hs : m.start = m'.start := by
    rcases Nat.lt_trichotomy m.start m'.start with hlt | heq | hgt
    · exact absurd h.occurs (h'.leftmost _ _ h.start_ge hlt h.id_lt)
    · exact heq
    · exact absurd h'.occurs (h.leftmost _ _ h'.start_ge hgt h'.id_lt)
  have hi : m.id = m'.id := by
    rcases Nat.lt_trichotomy m.id m'.id with hlt | heq | hgt
    · have hocc := h.occurs; rw [hs] at hocc; exact absurd hocc (h'.first _ hlt)
    · exact heq
    · have hocc := h'.occurs; rw [← hs] at hocc; exact absurd hocc (h.first _ hgt)
  have h1 := h.stop_eq
  have h2 := h'.stop_eq
  cases m; cases m'
  simp_all

/-- Moving the start one to the right, when no needle occurs at `pos`. -/
theorem IsLeftmostFirst.of_succ {pats : Array ByteArray} {hay : ByteArray} {pos stop : Nat} {m : Match}
    (h : IsLeftmostFirst pats hay (pos + 1) stop m)
    (hno : ∀ id, id < pats.size → ¬ Occurs pats[id]! hay pos stop) :
    IsLeftmostFirst pats hay pos stop m where
  id_lt := h.id_lt
  start_ge := by have := h.start_ge; omega
  stop_eq := h.stop_eq
  occurs := h.occurs
  leftmost := fun p id hp hlt hid => by
    by_cases hpp : p = pos
    · subst hpp; exact hno id hid
    · exact h.leftmost p id (by omega) hlt hid
  first := h.first

theorem NoOccurrence.of_succ {pats : Array ByteArray} {hay : ByteArray} {pos stop : Nat}
    (h : NoOccurrence pats hay (pos + 1) stop)
    (hno : ∀ id, id < pats.size → ¬ Occurs pats[id]! hay pos stop) :
    NoOccurrence pats hay pos stop := by
  intro p id hp hid
  by_cases hpp : p = pos
  · subst hpp; exact hno id hid
  · exact h p id (by omega) hid

/-- The scan, in two halves at once (what `findFrom_eq_some_iff` and `findAt_eq_none_iff` use). -/
theorem findFrom_aux (rk : RabinKarp) (pats : Array ByteArray)
    (wf : WF rk pats (prefixKey rk.hashLen)) (hay : ByteArray) (stop : Nat) (hsz : stop ≤ hay.size) :
    ∀ (n pos : Nat), stop - pos = n → pos + rk.hashLen ≤ stop →
      (∀ m, rk.findFrom hay stop pos (hashRange hay pos rk.hashLen) = some m →
        IsLeftmostFirst pats hay pos stop m) ∧
      (rk.findFrom hay stop pos (hashRange hay pos rk.hashLen) = none →
        NoOccurrence pats hay pos stop) := by
  have hpos := wf.hashLen_pos
  intro n
  induction n with
  | zero => intro pos hn hp; omega
  | succ n ih =>
    intro pos hn hp
    have hcb := checkBucket_eq_some_iff rk pats wf hay pos stop hp hsz
    rw [RabinKarp.findFrom]
    cases hc : rk.checkBucket (hashRange hay pos rk.hashLen) hay pos stop with
    | some m0 =>
      obtain ⟨s0, hid0, hst0, hocc0, hfirst0⟩ := (hcb m0).mp hc
      simp only
      refine ⟨fun m1 h => ?_, fun h => by simp at h⟩
      cases h
      exact ⟨hid0, by omega, by omega, by rw [s0]; exact hocc0, fun p id hp hlt _ => by omega,
        by rw [s0]; exact hfirst0⟩
    | none =>
      have hno : ∀ id, id < pats.size → ¬ Occurs pats[id]! hay pos stop := by
        intro id hid hocc
        obtain ⟨m, hm⟩ := checkBucket_isSome_of_occurs rk pats wf hay pos stop id hid hocc
        rw [hc] at hm; simp at hm
      simp only
      by_cases hlast : pos + rk.hashLen ≥ stop
      · simp only [hlast, ↓reduceIte]
        refine ⟨fun m h => by simp at h, fun _ p id hp hid hocc => ?_⟩
        have h1 := hocc.1
        have h2 := wf.hashLen_le id hid
        have : p = pos := by omega
        subst this
        exact hno id hid hocc
      · simp only [hlast, ↓reduceIte]
        rw [updateHash_hashRange rk hay pos hpos wf.hash2pow_eq]
        obtain ⟨ih1, ih2⟩ := ih (pos + 1) (by omega) (by omega)
        exact ⟨fun m h => (ih1 m h).of_succ hno, fun h => (ih2 h).of_succ hno⟩

/-- The scan, by induction on `stop - pos`, with the invariant that `hash` is the window's hash. -/
theorem findFrom_eq_some_iff (rk : RabinKarp) (pats : Array ByteArray)
    (wf : WF rk pats (prefixKey rk.hashLen)) (hay : ByteArray) (stop : Nat) (hsz : stop ≤ hay.size)
    (m : Match) : ∀ (n pos : Nat), stop - pos = n → pos + rk.hashLen ≤ stop →
      (rk.findFrom hay stop pos (hashRange hay pos rk.hashLen) = some m ↔
        IsLeftmostFirst pats hay pos stop m) := by
  intro n pos hn hp
  obtain ⟨h1, h2⟩ := findFrom_aux rk pats wf hay stop hsz n pos hn hp
  constructor
  · exact h1 m
  · intro hm
    cases hf : rk.findFrom hay stop pos (hashRange hay pos rk.hashLen) with
    | some m0 => rw [(h1 m0 hf).unique hm]
    | none => exact absurd hm.occurs (h2 hf _ _ hm.start_ge hm.id_lt)

/-- info: 'Leangrep.AhoCorasick.Packed.findFrom_eq_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms findFrom_eq_some_iff

/-- A needle that occurs in `hay[pos:stop]` at `p ≥ pos` leaves room for the window at `pos`. -/
theorem Occurs.room {rk : RabinKarp} {pats : Array ByteArray}
    (wf : WF rk pats (prefixKey rk.hashLen)) {hay : ByteArray} {pos stop p id : Nat}
    (hp : pos ≤ p) (hid : id < pats.size) (hocc : Occurs pats[id]! hay p stop) :
    pos + rk.hashLen ≤ stop := by
  have h1 := hocc.1
  have h2 := wf.hashLen_le id hid
  omega

theorem findAt_eq_some_iff (rk : RabinKarp) (pats : Array ByteArray)
    (wf : WF rk pats (prefixKey rk.hashLen)) (hay : ByteArray) (pos stop : Nat) (m : Match) :
    rk.findAt hay pos stop = some m ↔ IsLeftmostFirst pats hay pos (min stop hay.size) m := by
  unfold RabinKarp.findAt
  dsimp only
  by_cases hg : pos + rk.hashLen > min stop hay.size
  · simp only [hg, ↓reduceIte]
    constructor
    · intro h; simp at h
    · intro h
      exact absurd (Occurs.room wf h.start_ge h.id_lt h.occurs) (by omega)
  · simp only [hg, ↓reduceIte]
    exact findFrom_eq_some_iff rk pats wf hay _ (Nat.min_le_right _ _) m _ pos rfl (by omega)

/-- info: 'Leangrep.AhoCorasick.Packed.findAt_eq_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms findAt_eq_some_iff

theorem findAt_eq_none_iff (rk : RabinKarp) (pats : Array ByteArray)
    (wf : WF rk pats (prefixKey rk.hashLen)) (hay : ByteArray) (pos stop : Nat) :
    rk.findAt hay pos stop = none ↔ NoOccurrence pats hay pos (min stop hay.size) := by
  unfold RabinKarp.findAt
  dsimp only
  by_cases hg : pos + rk.hashLen > min stop hay.size
  · simp only [hg, ↓reduceIte, true_iff]
    intro p id hp hid hocc
    exact absurd (Occurs.room wf hp hid hocc) (by omega)
  · simp only [hg, ↓reduceIte]
    obtain ⟨h1, h2⟩ := findFrom_aux rk pats wf hay (min stop hay.size) (Nat.min_le_right _ _) _ pos rfl (by omega)
    constructor
    · exact h2
    · intro hno
      cases hf : rk.findFrom hay (min stop hay.size) pos (hashRange hay pos rk.hashLen) with
      | none => rfl
      | some m0 =>
        have := h1 m0 hf
        exact absurd this.occurs (hno _ _ this.start_ge this.id_lt)

/-- info: 'Leangrep.AhoCorasick.Packed.findAt_eq_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms findAt_eq_none_iff

theorem matchAt_eq_some_iff (rk : RabinKarp) (pats : Array ByteArray)
    (wf : WF rk pats (prefixKey rk.hashLen)) (hay : ByteArray) (pos stop : Nat) (m : Match) :
    rk.matchAt hay pos stop = some m ↔
      (m.start = pos ∧ IsLeftmostFirst pats hay pos (min stop hay.size) m) := by
  unfold RabinKarp.matchAt
  dsimp only
  by_cases hg : pos + rk.hashLen > min stop hay.size
  · simp only [hg, ↓reduceIte]
    constructor
    · intro h; simp at h
    · rintro ⟨_, h⟩
      exact absurd (Occurs.room wf h.start_ge h.id_lt h.occurs) (by omega)
  · simp only [hg, ↓reduceIte]
    rw [checkBucket_eq_some_iff rk pats wf hay pos _ (by omega) (Nat.min_le_right _ _)]
    constructor
    · rintro ⟨hs, hid, hst, hocc, hfirst⟩
      refine ⟨hs, hid, by omega, by omega, by rw [hs]; exact hocc, fun p id hp hlt _ => by omega,
        by rw [hs]; exact hfirst⟩
    · rintro ⟨hs, h⟩
      exact ⟨hs, h.id_lt, by have := h.stop_eq; omega, by have := h.occurs; rw [hs] at this; exact this,
        by have := h.first; rw [hs] at this; exact this⟩

/-- info: 'Leangrep.AhoCorasick.Packed.matchAt_eq_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms matchAt_eq_some_iff

/-- End to end, with no invariant in the hypotheses: what a caller of `new` gets. -/
theorem findAt_spec (pats : Array ByteArray) (rk : RabinKarp) (h : RabinKarp.new pats = some rk)
    (hay : ByteArray) (pos stop : Nat) (m : Match) :
    rk.findAt hay pos stop = some m ↔ IsLeftmostFirst pats hay pos (min stop hay.size) m :=
  findAt_eq_some_iff rk pats (new_wf pats rk h) hay pos stop m

/-- info: 'Leangrep.AhoCorasick.Packed.findAt_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms findAt_spec

theorem findAt_none_spec (pats : Array ByteArray) (rk : RabinKarp) (h : RabinKarp.new pats = some rk)
    (hay : ByteArray) (pos stop : Nat) :
    rk.findAt hay pos stop = none ↔ NoOccurrence pats hay pos (min stop hay.size) :=
  findAt_eq_none_iff rk pats (new_wf pats rk h) hay pos stop

/-- info: 'Leangrep.AhoCorasick.Packed.findAt_none_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms findAt_none_spec

theorem matchAt_spec (pats : Array ByteArray) (rk : RabinKarp) (h : RabinKarp.new pats = some rk)
    (hay : ByteArray) (pos stop : Nat) (m : Match) :
    rk.matchAt hay pos stop = some m ↔
      (m.start = pos ∧ IsLeftmostFirst pats hay pos (min stop hay.size) m) :=
  matchAt_eq_some_iff rk pats (new_wf pats rk h) hay pos stop m

/-- info: 'Leangrep.AhoCorasick.Packed.matchAt_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms matchAt_spec

/-! ### P13.5: `prefixIds` and `suffixIds` -/

/-- Two strictly increasing lists with the same members are equal (proved once; used twice). -/
theorem eq_of_pairwise_lt_of_mem_iff : ∀ (l₁ l₂ : List Nat), l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
    (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂ := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ _ _ h
    cases l₂ with
    | nil => rfl
    | cons b l₂ => exact absurd ((h b).mpr (by simp)) (by simp)
  | cons a l₁ ih =>
    intro l₂ h₁ h₂ h
    cases l₂ with
    | nil => exact absurd ((h a).mp (by simp)) (by simp)
    | cons b l₂ =>
      rw [List.pairwise_cons] at h₁ h₂
      have hab : a = b := by
        have ha := (h a).mp (by simp)
        have hb := (h b).mpr (by simp)
        simp only [List.mem_cons] at ha hb
        rcases ha with ha | ha
        · exact ha
        · rcases hb with hb | hb
          · exact hb.symm
          · have := h₂.1 a ha
            have := h₁.1 b hb
            omega
      subst hab
      congr 1
      apply ih l₂ h₁.2 h₂.2
      intro x
      constructor
      · intro hx
        have := (h x).mp (List.mem_cons_of_mem _ hx)
        simp only [List.mem_cons] at this
        rcases this with rfl | this
        · exact absurd hx (by have := h₁.1 x hx; omega)
        · exact this
      · intro hx
        have := (h x).mpr (List.mem_cons_of_mem _ hx)
        simp only [List.mem_cons] at this
        rcases this with rfl | this
        · exact absurd hx (by have := h₂.1 x hx; omega)
        · exact this

/-- The fold of `idsWhere` over a list of bucket entries keeps the IDs of the entries that pass. -/
theorem idsWhere_foldl (hash : UInt64) (ok : Nat → Bool) (l : List (UInt64 × Nat)) :
    ∀ out : Array Nat,
    l.foldl (fun out (e : UInt64 × Nat) => if e.1 == hash && ok e.2 then out.push e.2 else out) out =
      out ++ ((l.filter fun e => e.1 == hash && ok e.2).map (·.2)).toArray := by
  induction l with
  | nil => intro out; simp
  | cons e l ih =>
    intro out
    by_cases h : (e.1 == hash && ok e.2) = true
    · simp only [List.foldl_cons, h, ite_true, ih, List.filter_cons_of_pos, List.map_cons]
      simp
    · simp only [List.foldl_cons, h, ih]
      simp only [Bool.not_eq_true] at h
      simp [h]

/-- `idsWhere` is the IDs of the entries of the hash's bucket that have the hash and pass `ok`. -/
theorem idsWhere_eq (rk : RabinKarp) (hash : UInt64) (ok : Nat → Bool) :
    rk.idsWhere hash ok =
      (((rk.buckets[bucketIndex hash]!).toList.filter fun e => e.1 == hash && ok e.2).map (·.2)).toArray := by
  unfold RabinKarp.idsWhere
  rw [← Array.foldl_toList]
  have := idsWhere_foldl hash ok (rk.buckets[bucketIndex hash]!).toList #[]
  simpa using this

/-- What `prefixIds` and `suffixIds` share: with `WF`, `idsWhere` returns every needle that passes
(`P`), when `ok` decides `P` and every needle that satisfies `P` has the key `hash`. -/
theorem idsWhere_spec (rk : RabinKarp) (pats : Array ByteArray) (key : ByteArray → UInt64)
    (wf : WF rk pats key) (hash : UInt64) (ok : Nat → Bool) (P : Nat → Prop) [DecidablePred P]
    (hok : ∀ id, id < pats.size → (ok id = true ↔ P id))
    (hhash : ∀ id, id < pats.size → P id → key pats[id]! = hash) :
    rk.idsWhere hash ok = ((List.range pats.size).filter fun id => decide (P id)).toArray := by
  rw [idsWhere_eq]
  congr 1
  apply eq_of_pairwise_lt_of_mem_iff
  · exact (wf.bucket_sorted _ (bucketIndex_lt hash)).sublist
      (List.Sublist.map _ (List.filter_sublist))
  · exact (List.pairwise_lt_range).sublist (List.filter_sublist)
  · intro x
    simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq, Bool.and_eq_true,
      beq_iff_eq]
    constructor
    · rintro ⟨e, ⟨hmem, hh, hokx⟩, rfl⟩
      obtain ⟨hid, _, _⟩ := wf.bucket_sound _ e.1 e.2 (bucketIndex_lt hash) hmem
      exact ⟨hid, (hok _ hid).mp hokx⟩
    · rintro ⟨hx, hP⟩
      have hk := hhash x hx hP
      have hmem := wf.mem_bucket x hx
      rw [hk] at hmem
      exact ⟨(hash, x), ⟨hmem, rfl, (hok x hx).mpr hP⟩, rfl⟩

theorem prefixIds_spec (pats : Array ByteArray) (rk : RabinKarp) (h : RabinKarp.new pats = some rk)
    (hay : ByteArray) :
    rk.prefixIds hay =
      ((List.range pats.size).filter fun id => decide (Occurs pats[id]! hay 0 hay.size)).toArray := by
  have wf := new_wf pats rk h
  unfold RabinKarp.prefixIds
  split
  · rename_i hlt
    have : (List.range pats.size).filter (fun id => decide (Occurs pats[id]! hay 0 hay.size)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro id hid
      have hid := List.mem_range.mp hid
      have := wf.hashLen_le id hid
      simp only [Occurs, decide_eq_true_eq]
      omega
    rw [this]
  · apply idsWhere_spec rk pats _ wf _ _ (fun id => Occurs pats[id]! hay 0 hay.size)
    · intro id hid
      rw [verify_iff, wf.patterns_eq]
    · intro id hid hocc
      exact prefixKey_of_occurs rk pats wf hay 0 hay.size id hid hocc

/-- info: 'Leangrep.AhoCorasick.Packed.prefixIds_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prefixIds_spec

theorem suffixIds_spec (pats : Array ByteArray) (rk : RabinKarp)
    (h : RabinKarp.newSuffix pats = some rk) (hay : ByteArray) :
    rk.suffixIds hay =
      ((List.range pats.size).filter fun id =>
        decide (pats[id]!.size ≤ hay.size ∧
          Occurs pats[id]! hay (hay.size - pats[id]!.size) hay.size)).toArray := by
  have wf := newSuffix_wf pats rk h
  unfold RabinKarp.suffixIds
  split
  · rename_i hlt
    have : (List.range pats.size).filter (fun id => decide (pats[id]!.size ≤ hay.size ∧
          Occurs pats[id]! hay (hay.size - pats[id]!.size) hay.size)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro id hid
      have hid := List.mem_range.mp hid
      have := wf.hashLen_le id hid
      simp only [decide_eq_true_eq]
      omega
    rw [this]
  · rename_i hge
    apply idsWhere_spec rk pats _ wf _ _
      (fun id => pats[id]!.size ≤ hay.size ∧ Occurs pats[id]! hay (hay.size - pats[id]!.size) hay.size)
    · intro id hid
      simp only [Bool.and_eq_true, decide_eq_true_eq, verify_iff, wf.patterns_eq]
    · rintro id hid ⟨hle, hocc⟩
      have hl := wf.hashLen_le id hid
      unfold suffixKey
      apply hashRange_congr
      intro j hj
      have := hocc.2 (pats[id]!.size - rk.hashLen + j) (by omega)
      have e : hay.size - pats[id]!.size + (pats[id]!.size - rk.hashLen + j) = hay.size - rk.hashLen + j := by
        omega
      rw [e] at this
      exact this.symm

/-- info: 'Leangrep.AhoCorasick.Packed.suffixIds_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms suffixIds_spec

/-! ### P13.7: the skip scan -/

/-- What `Skip.new` establishes. -/
structure SkipWF (rk : RabinKarp) (pats : Array ByteArray) (s : Skip) : Prop where
  k_lt : s.k < rk.hashLen
  /-- The safe skip: a byte outside the set is at offset `k` of no needle. -/
  set_iff : ∀ b : UInt8, s.set[b.toNat]! ≠ 0 ↔ ∃ id, id < pats.size ∧ pats[id]![s.k]! = b
  groups_size : s.groups.size = 256
  mem_group : ∀ id, id < pats.size → id ∈ s.groups[(pats[id]![s.k]!).toNat]!.toList
  group_sound : ∀ b id, b < 256 → id ∈ s.groups[b]!.toList →
    id < pats.size ∧ (pats[id]![s.k]!).toNat = b
  group_sorted : ∀ b, b < 256 → s.groups[b]!.toList.Pairwise (· < ·)

theorem ba_set!_get (ba : ByteArray) (i b : Nat) (v : UInt8) (hb : b < ba.size) :
    (ba.set! i v)[b]! = if i = b then v else ba[b]! := by
  have h2 : b < (ba.set! i v).size := by rw [ByteArray.size_set!]; exact hb
  rw [getElem!_pos (ba.set! i v) b h2, getElem!_pos ba b hb]
  cases ba with
  | mk d =>
    simp only [ByteArray.set!, ByteArray.getElem_eq_getElem_data]
    simp only [Array.set!]
    exact Array.getElem_setIfInBounds (by simpa [ByteArray.size] using hb)

/-- The fold of `offsetSet` over a list: the size stays, and a slot is nonzero when it was or a needle
of the list has that byte at `k`. -/
theorem offsetSet_foldl (k : Nat) (l : List ByteArray) : ∀ init : ByteArray,
    (l.foldl (fun set p => set.set! p[k]!.toNat 1) init).size = init.size ∧
    ∀ b, b < init.size →
      ((l.foldl (fun set p => set.set! p[k]!.toNat 1) init)[b]! ≠ 0 ↔
        (init[b]! ≠ 0 ∨ ∃ p ∈ l, (p[k]!).toNat = b)) := by
  induction l with
  | nil => intro init; simp
  | cons a l ih =>
    intro init
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (init.set! a[k]!.toNat 1)
    refine ⟨by rw [h1, ByteArray.size_set!], fun b hb => ?_⟩
    rw [h2 b (by rw [ByteArray.size_set!]; exact hb), ba_set!_get _ _ _ _ hb]
    by_cases hab : a[k]!.toNat = b
    · simp [hab]
    · simp only [hab, ite_false, List.mem_cons]
      constructor
      · rintro (h | ⟨p, hp, hpb⟩)
        · exact Or.inl h
        · exact Or.inr ⟨p, Or.inr hp, hpb⟩
      · rintro (h | ⟨p, hp | hp, hpb⟩)
        · exact Or.inl h
        · subst hp; exact absurd hpb hab
        · exact Or.inr ⟨p, hp, hpb⟩

theorem mem_toList_iff (pats : Array ByteArray) (P : ByteArray → Prop) :
    (∃ p ∈ pats.toList, P p) ↔ ∃ id, id < pats.size ∧ P pats[id]! := by
  constructor
  · rintro ⟨p, hp, hP⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    have hi' : i < pats.size := by simpa using hi
    exact ⟨i, hi', by rw [getElem!_pos pats i hi']; simpa using hP⟩
  · rintro ⟨id, hid, hP⟩
    rw [getElem!_pos pats id hid] at hP
    exact ⟨pats[id], Array.getElem_mem_toList hid, hP⟩

theorem offsetSet_spec (pats : Array ByteArray) (k : Nat) :
    (offsetSet pats k).size = 256 ∧ ∀ b, b < 256 →
      ((offsetSet pats k)[b]! ≠ 0 ↔ ∃ id, id < pats.size ∧ (pats[id]![k]!).toNat = b) := by
  unfold offsetSet
  rw [← Array.foldl_toList]
  have hinit : (ByteArray.mk (Array.replicate 256 0)).size = 256 := by simp [ByteArray.size]
  obtain ⟨h1, h2⟩ := offsetSet_foldl k pats.toList (ByteArray.mk (Array.replicate 256 0))
  refine ⟨by rw [h1, hinit], fun b hb => ?_⟩
  rw [h2 b (by rw [hinit]; exact hb), mem_toList_iff pats (fun p => (p[k]!).toNat = b)]
  have : (ByteArray.mk (Array.replicate 256 0))[b]! = 0 := by
    rw [getElem!_pos _ _ (by rw [hinit]; exact hb)]
    simp [ByteArray.getElem_eq_getElem_data]
  rw [this]
  simp

/-- The fold of `offsetGroups`, as a function of the number of needles filed. -/
def groupsOf (patterns : Array ByteArray) (k n : Nat) : Array (Array Nat) :=
  (List.range n).foldl (fun g id => g.modify (patterns[id]![k]!).toNat (·.push id)) (.replicate 256 #[])

theorem groupsOf_succ (patterns : Array ByteArray) (k n : Nat) :
    groupsOf patterns k (n + 1) =
      (groupsOf patterns k n).modify (patterns[n]![k]!).toNat (·.push n) := by
  unfold groupsOf
  rw [List.range_succ, List.foldl_append]
  simp

theorem groupsOf_spec (patterns : Array ByteArray) (k : Nat) :
    ∀ n, n ≤ patterns.size →
      (groupsOf patterns k n).size = 256 ∧
      (∀ id, id < n → id ∈ (groupsOf patterns k n)[(patterns[id]![k]!).toNat]!.toList) ∧
      (∀ b id, b < 256 → id ∈ (groupsOf patterns k n)[b]!.toList →
        id < n ∧ (patterns[id]![k]!).toNat = b) ∧
      (∀ b, b < 256 → (groupsOf patterns k n)[b]!.toList.Pairwise (· < ·)) := by
  intro n
  induction n with
  | zero =>
    intro _
    have h0 : groupsOf patterns k 0 = .replicate 256 #[] := rfl
    refine ⟨by simp [h0], fun id h => by omega, ?_, ?_⟩
    · intro b id hb hm
      rw [h0, getElem!_pos _ _ (by simpa using hb)] at hm
      simp at hm
    · intro b hb
      rw [h0, getElem!_pos _ _ (by simpa using hb)]
      simp
  | succ n ih =>
    intro hn
    obtain ⟨hsz, hmem, hsound, hsort⟩ := ih (by omega)
    rw [groupsOf_succ]
    generalize hB : groupsOf patterns k n = B at *
    generalize hk : (patterns[n]![k]!).toNat = c
    have hget : ∀ b, b < 256 →
        (B.modify c (·.push n))[b]!.toList =
          if c = b then B[b]!.toList ++ [n] else B[b]!.toList := by
      intro b hb
      rw [modify_get! _ _ _ _ (by omega)]
      split <;> simp [Array.toList_push]
    have hc : c < 256 := by rw [← hk]; exact UInt8.toNat_lt _
    refine ⟨by rw [Array.size_modify]; exact hsz, ?_, ?_, ?_⟩
    · intro id hid
      rw [hget _ (UInt8.toNat_lt _)]
      by_cases hidn : id = n
      · subst hidn; rw [hk]; simp
      · have := hmem id (by omega)
        split <;> simp_all
    · intro b id hb hm
      rw [hget b hb] at hm
      split at hm
      · next hbi =>
        simp only [List.mem_append, List.mem_singleton] at hm
        rcases hm with hm | hm
        · obtain ⟨a1, a2⟩ := hsound b id hb hm
          exact ⟨by omega, a2⟩
        · subst hm
          exact ⟨by omega, by rw [hk]; exact hbi⟩
      · obtain ⟨a1, a2⟩ := hsound b id hb hm
        exact ⟨by omega, a2⟩
    · intro b hb
      rw [hget b hb]
      split
      · rw [List.pairwise_append]
        refine ⟨hsort b hb, by simp, ?_⟩
        intro a ha c' hc'
        simp only [List.mem_singleton] at hc'
        subst hc'
        have := (hsound b a hb ha).1
        exact this
      · exact hsort b hb

theorem offsetGroups_eq (patterns : Array ByteArray) (k : Nat) :
    offsetGroups patterns k = groupsOf patterns k patterns.size := rfl

theorem foldl_pick_lt (step : Nat → Nat → Nat) (hstep : ∀ best x, step best x = best ∨ step best x = x)
    (n : Nat) : ∀ (l : List Nat) (b : Nat), b < n → (∀ x ∈ l, x < n) → l.foldl step b < n := by
  intro l
  induction l with
  | nil => intro b hb _; simpa using hb
  | cons a l ih =>
    intro b hb hl
    simp only [List.foldl_cons]
    apply ih
    · rcases hstep b a with h | h
      · rw [h]; exact hb
      · rw [h]; exact hl a (by simp)
    · intro x hx; exact hl x (List.mem_cons_of_mem _ hx)

theorem Skip.new_wf (pats : Array ByteArray) (rk : RabinKarp) (h : RabinKarp.new pats = some rk)
    (s : Skip) (hs : Skip.new rk = some s) : SkipWF rk pats s := by
  have wf := Leangrep.AhoCorasick.Packed.new_wf pats rk h
  unfold Skip.new at hs
  split at hs
  · simp at hs
  · simp only at hs
    split at hs
    · next hs256 =>
      injection hs with hs
      subst hs
      have hp := wf.patterns_eq
      have hk : (List.foldl (fun best k => if offsetCost rk.patterns k < offsetCost rk.patterns best then k
          else best) 0 (List.range rk.hashLen)) < rk.hashLen :=
        foldl_pick_lt _ (fun best x => by split <;> simp) _ _ 0 wf.hashLen_pos
          (fun x hx => List.mem_range.mp hx)
      generalize (List.foldl (fun best k => if offsetCost rk.patterns k < offsetCost rk.patterns best then k
          else best) 0 (List.range rk.hashLen)) = k at *
      generalize rk.patterns = P at *
      subst P
      obtain ⟨oss, osi⟩ := offsetSet_spec pats k
      obtain ⟨gs, gm, gsound, gsort⟩ := groupsOf_spec pats k pats.size (Nat.le_refl _)
      refine ⟨hk, fun b => ?_, gs, gm, gsound, gsort⟩
      show (offsetSet pats k)[b.toNat]! ≠ 0 ↔ _
      rw [osi b.toNat (UInt8.toNat_lt b)]
      simp only [UInt8.toNat_inj]
    · simp at hs

/-- info: 'Leangrep.AhoCorasick.Packed.Skip.new_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Skip.new_wf


/-- The safe skip bound: where a needle occurs, the byte at offset `k` is in the set. -/
theorem set_of_occurs (pats : Array ByteArray) (rk : RabinKarp) (s : Skip) (wf : SkipWF rk pats s)
    (hk : ∀ id, id < pats.size → rk.hashLen ≤ pats[id]!.size)
    (hay : ByteArray) (p stop id : Nat) (hid : id < pats.size) (h : Occurs pats[id]! hay p stop) :
    s.set[(hay[p + s.k]!).toNat]! ≠ 0 := by
  rw [wf.set_iff]
  refine ⟨id, hid, ?_⟩
  have := h.2 s.k (by have := hk id hid; have := wf.k_lt; omega)
  exact this.symm

/-- info: 'Leangrep.AhoCorasick.Packed.set_of_occurs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms set_of_occurs


/-- The skip scan loop: the first index in `[i, lim)` whose byte is in the set, or `lim`. -/
theorem scanSet_spec (set hay : ByteArray) (lim : USize) (hs : set.size = 256)
    (h : lim.toNat ≤ hay.size) : ∀ (n : Nat) (i : USize), lim.toNat - i.toNat = n →
      i.toNat ≤ lim.toNat →
      let r := scanSet set hay i lim hs h
      i.toNat ≤ r.toNat ∧ r.toNat ≤ lim.toNat ∧
        (r.toNat < lim.toNat → set[(hay[r.toNat]!).toNat]! ≠ 0) ∧
        ∀ j, i.toNat ≤ j → j < r.toNat → set[(hay[j]!).toNat]! = 0 := by
  intro n
  induction n with
  | zero =>
    intro i hn hle
    have hi : ¬ i < lim := by rw [USize.lt_iff_toNat_lt]; omega
    rw [scanSet]; simp only [hi, dite_false]
    refine ⟨hle, Nat.le_refl _, fun h => absurd h (Nat.lt_irrefl _), fun j h1 h2 => by omega⟩
  | succ n ih =>
    intro i hn hle
    have hi : i < lim := by rw [USize.lt_iff_toNat_lt]; omega
    have hlt := USize.lt_iff_toNat_lt.mp hi
    rw [scanSet]; simp only [hi, dite_true]
    have hs1 := toNat_succ_of_lt i lim hi
    have hu := uget_eq hay i (Nat.lt_of_lt_of_le hlt h)
    have e : ∀ pf, set.uget (hay.uget i (Nat.lt_of_lt_of_le hlt h)).toUSize pf =
        set[(hay[i.toNat]!).toNat]! := by
      intro pf
      rw [uget_eq]
      simp [UInt8.toNat_toUSize, hu]
    simp only [e]
    split
    · next hp =>
      refine ⟨Nat.le_refl _, hle, fun _ => by simpa using hp, fun j h1 h2 => by omega⟩
    · next hp =>
      have hp0 : set[(hay[i.toNat]!).toNat]! = 0 := by simpa using hp
      obtain ⟨a, b, c, d⟩ := ih (i + 1) (by omega) (by omega)
      refine ⟨by omega, b, c, fun j h1 h2 => ?_⟩
      by_cases hj : j = i.toNat
      · subst hj; exact hp0
      · exact d j (by omega) h2

/-- The group loop from index `i` is `find?` on the rest of the group. -/
theorem checkGroup_eq (rk : RabinKarp) (group : Array Nat) (hay : ByteArray) (pos stop : Nat) :
    ∀ (n i : Nat), group.size - i = n →
    rk.checkGroup group hay pos stop i =
      ((group.toList.drop i).find? (fun id => rk.verify id hay pos stop)).map
        (fun id => (⟨id, pos, pos + rk.patterns[id]!.size⟩ : Match)) := by
  intro n
  induction n with
  | zero =>
    intro i hn
    rw [RabinKarp.checkGroup]
    have hi : ¬ i < group.size := by omega
    have : group.toList.drop i = [] := List.drop_eq_nil_of_le (by simp; omega)
    simp [hi, this]
  | succ n ih =>
    intro i hn
    rw [RabinKarp.checkGroup]
    have hi : i < group.size := by omega
    have hd : group.toList.drop i = group[i] :: group.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hi)]; simp
    simp only [hi, dite_true, hd, List.find?_cons]
    by_cases hp : rk.verify group[i] hay pos stop = true
    · simp [hp]
    · simp only [hp]
      simp only [Bool.not_eq_true] at hp
      simp
      exact ih (i + 1) (by omega)

/-- What a candidate that finds `m` says (the group case is the bucket case, by `mem_group`). -/
theorem candidate_some_facts (rk : RabinKarp) (pats : Array ByteArray) (s : Skip)
    (wf : WF rk pats (prefixKey rk.hashLen)) (swf : SkipWF rk pats s) (hay : ByteArray) (p stop : Nat)
    (b : UInt8) (hb : b = hay[p + s.k]!) (m : Match)
    (h : rk.candidate s hay p stop b = some m) :
    m.start = p ∧ m.id < pats.size ∧ m.stop = p + pats[m.id]!.size ∧
      Occurs pats[m.id]! hay p stop ∧ ∀ id, id < m.id → ¬ Occurs pats[id]! hay p stop := by
  unfold RabinKarp.candidate at h
  split at h
  · exact checkBucket_some_facts rk pats wf hay p stop m h
  · rw [checkGroup_eq _ _ _ _ _ _ _ rfl] at h
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [List.drop_zero] at hi
    obtain ⟨hpe, as, bs, hsplit, hbefore⟩ := List.find?_eq_some_iff_append.mp hi
    have hmem : i ∈ (s.groups[b.toNat]!).toList := by rw [hsplit]; simp
    obtain ⟨hid, hkb⟩ := swf.group_sound b.toNat i (UInt8.toNat_lt b) hmem
    rw [verify_iff, wf.patterns_eq] at hpe
    refine ⟨rfl, hid, by simp [wf.patterns_eq], hpe, ?_⟩
    intro id hlt hocc
    simp only at hlt
    have hid' : id < pats.size := by omega
    have hkid : s.k < pats[id]!.size := by
      have := wf.hashLen_le id hid'; have := swf.k_lt; omega
    have hbk : (pats[id]![s.k]!) = b := by rw [hb]; exact (hocc.2 s.k hkid).symm
    have hmem' := swf.mem_group id hid'
    rw [hbk] at hmem'
    have hv' : rk.verify id hay p stop = true := by
      rw [verify_iff, wf.patterns_eq]; exact hocc
    have hsorted := swf.group_sorted b.toNat (UInt8.toNat_lt b)
    rw [hsplit] at hmem' hsorted
    simp only [List.mem_append, List.mem_cons] at hmem'
    rcases hmem' with hm | hm | hm
    · have := hbefore _ hm
      simp [hv'] at this
    · omega
    · rw [List.pairwise_append, List.pairwise_cons] at hsorted
      have := hsorted.2.1.1 id hm
      omega

/-- If a needle occurs at `p`, the candidate finds some needle. -/
theorem candidate_isSome (rk : RabinKarp) (pats : Array ByteArray) (s : Skip)
    (wf : WF rk pats (prefixKey rk.hashLen)) (swf : SkipWF rk pats s) (hay : ByteArray) (p stop : Nat)
    (b : UInt8) (hb : b = hay[p + s.k]!) (id : Nat) (hid : id < pats.size)
    (hocc : Occurs pats[id]! hay p stop) :
    ∃ m, rk.candidate s hay p stop b = some m := by
  unfold RabinKarp.candidate
  split
  · exact checkBucket_isSome_of_occurs rk pats wf hay p stop id hid hocc
  · rw [checkGroup_eq _ _ _ _ _ _ _ rfl]
    have hkid : s.k < pats[id]!.size := by
      have := wf.hashLen_le id hid; have := swf.k_lt; omega
    have hbk : (pats[id]![s.k]!) = b := by rw [hb]; exact (hocc.2 s.k hkid).symm
    have hmem := swf.mem_group id hid
    rw [hbk] at hmem
    have hv : rk.verify id hay p stop = true := by
      rw [verify_iff, wf.patterns_eq]; exact hocc
    have hfind : (List.find? (fun id => rk.verify id hay p stop)
        ((s.groups[b.toNat]!).toList.drop 0)).isSome = true := by
      rw [List.drop_zero, List.find?_isSome]
      exact ⟨id, hmem, hv⟩
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hfind
    rw [he]
    exact ⟨_, rfl⟩

/-- Moving the start to the left over positions where no needle occurs. -/
theorem IsLeftmostFirst.of_le {pats : Array ByteArray} {hay : ByteArray} {q q' stop : Nat} {m : Match}
    (h : IsLeftmostFirst pats hay q' stop m) (hq : q ≤ q')
    (hno : ∀ p id, q ≤ p → p < q' → id < pats.size → ¬ Occurs pats[id]! hay p stop) :
    IsLeftmostFirst pats hay q stop m where
  id_lt := h.id_lt
  start_ge := by have := h.start_ge; omega
  stop_eq := h.stop_eq
  occurs := h.occurs
  leftmost := fun p id hp hlt hid => by
    by_cases hpp : p < q'
    · exact hno p id hp hpp hid
    · exact h.leftmost p id (by omega) hlt hid
  first := h.first

theorem NoOccurrence.of_le {pats : Array ByteArray} {hay : ByteArray} {q q' stop : Nat}
    (h : NoOccurrence pats hay q' stop)
    (hno : ∀ p id, q ≤ p → p < q' → id < pats.size → ¬ Occurs pats[id]! hay p stop) :
    NoOccurrence pats hay q stop := by
  intro p id hp hid
  by_cases hpp : p < q'
  · exact hno p id hp hpp hid
  · exact h p id (by omega) hid

/-- What `findSkipFrom` from the byte index `i` returns: the leftmost-first match from position
`i - k`, or none. -/
def SkipFromSpec (rk : RabinKarp) (pats : Array ByteArray) (s : Skip) (hay : ByteArray) (stop : Nat)
    (lim : USize) (h : lim.toNat ≤ hay.size) (i : USize) : Prop :=
  (∀ m, rk.findSkipFrom s hay stop lim h i = some m → IsLeftmostFirst pats hay (i.toNat - s.k) stop m) ∧
  (rk.findSkipFrom s hay stop lim h i = none → NoOccurrence pats hay (i.toNat - s.k) stop)

theorem findSkipFrom_spec (rk : RabinKarp) (pats : Array ByteArray) (s : Skip)
    (wf : WF rk pats (prefixKey rk.hashLen)) (swf : SkipWF rk pats s) (hay : ByteArray) (stop : Nat)
    (lim : USize) (h : lim.toNat ≤ hay.size)
    (hlim : lim.toNat + rk.hashLen = stop + s.k + 1) :
    ∀ (n : Nat) (i : USize), lim.toNat - i.toNat ≤ n → s.k ≤ i.toNat →
      SkipFromSpec rk pats s hay stop lim h i := by
  have hk := wf.hashLen_le
  have hkk := swf.k_lt
  -- a position at or after `i - k` that a needle occupies has its byte in `[i, lim)`
  have hroom : ∀ (i : USize) (p id : Nat), s.k ≤ i.toNat → i.toNat - s.k ≤ p → id < pats.size →
      Occurs pats[id]! hay p stop → i.toNat ≤ p + s.k ∧ p + s.k < lim.toNat := by
    intro i p id hi hp hid hocc
    have h1 := hocc.1
    have h2 := hk id hid
    omega
  have hdone : ∀ i : USize, s.k ≤ i.toNat → ¬ i < lim → SkipFromSpec rk pats s hay stop lim h i := by
    intro i hi hlt
    have hle : lim.toNat ≤ i.toNat := by
      rcases Nat.lt_or_ge i.toNat lim.toNat with h1 | h1
      · exact absurd (USize.lt_iff_toNat_lt.mpr h1) hlt
      · exact h1
    have hs0 : scanSet s.set hay i lim s.hs h = lim := by rw [scanSet]; simp [hlt]
    have hnone : rk.findSkipFrom s hay stop lim h i = none := by
      rw [RabinKarp.findSkipFrom]
      rw [hs0]
      simp
    refine ⟨fun m hm => by rw [hnone] at hm; simp at hm, fun _ p id hp hid hocc => ?_⟩
    have := hroom i p id hi hp hid hocc
    omega
  intro n
  induction n with
  | zero =>
    intro i hn hi
    exact hdone i hi (by rw [USize.lt_iff_toNat_lt]; omega)
  | succ n ih =>
    intro i hn hik
    by_cases hi : i < lim
    · have hle : i.toNat ≤ lim.toNat := by have := USize.lt_iff_toNat_lt.mp hi; omega
      obtain ⟨a, b, c, d⟩ := scanSet_spec s.set hay lim s.hs h _ i rfl hle
      unfold SkipFromSpec
      rw [RabinKarp.findSkipFrom]
      generalize scanSet s.set hay i lim s.hs h = j at a b c d
      by_cases hjl : j < lim
      · have hj2 : i ≤ j ∧ j < lim := ⟨USize.le_iff_toNat_le.mpr a, hjl⟩
        have hjl' := USize.lt_iff_toNat_lt.mp hjl
        simp only [hj2, and_self, dite_true]
        have hkj : s.k ≤ j.toNat := by omega
        have hpj : j.toNat - s.k + s.k = j.toNat := by omega
        have hskip : ∀ p id, i.toNat - s.k ≤ p → p < j.toNat - s.k → id < pats.size →
            ¬ Occurs pats[id]! hay p stop := by
          intro p id hp hlt hid hocc
          have := hroom i p id hik hp hid hocc
          have h0 := d (p + s.k) this.1 (by omega)
          have h1 := set_of_occurs pats rk s swf hk hay p stop id hid hocc
          exact h1 h0
        have hbd : j.toNat - s.k + rk.hashLen ≤ stop := by omega
        have hb : hay[j.toNat]! = hay[j.toNat - s.k + s.k]! := by rw [hpj]
        cases hc : rk.candidate s hay (j.toNat - s.k) stop hay[j.toNat]! with
        | some m0 =>
          obtain ⟨s0, hid0, hst0, hocc0, hfirst0⟩ :=
            candidate_some_facts rk pats s wf swf hay _ stop _ hb m0 hc
          simp only
          refine ⟨fun m1 hm => ?_, fun hm => by simp at hm⟩
          cases hm
          exact ⟨hid0, by omega, by omega, by rw [s0]; exact hocc0,
            fun p id hp hlt hid => hskip p id hp (by omega) hid, by rw [s0]; exact hfirst0⟩
        | none =>
          simp only
          have hno : ∀ id, id < pats.size → ¬ Occurs pats[id]! hay (j.toNat - s.k) stop := by
            intro id hid hocc
            obtain ⟨m, hm⟩ := candidate_isSome rk pats s wf swf hay _ stop _ hb id hid hocc
            rw [hc] at hm; simp at hm
          have hsucc := toNat_succ_of_lt j lim hjl
          obtain ⟨ih1, ih2⟩ := ih (j + 1) (by omega) (by omega)
          have e : (j + 1).toNat - s.k = j.toNat - s.k + 1 := by omega
          rw [e] at ih1 ih2
          have hno' : ∀ p id, i.toNat - s.k ≤ p → p < j.toNat - s.k + 1 → id < pats.size →
              ¬ Occurs pats[id]! hay p stop := by
            intro p id hp hlt hid
            by_cases hpp : p < j.toNat - s.k
            · exact hskip p id hp hpp hid
            · have : p = j.toNat - s.k := by omega
              subst this
              exact hno id hid
          exact ⟨fun m hm => (ih1 m hm).of_le (by omega) hno',
            fun hm => (ih2 hm).of_le hno'⟩
      · have hjeq : j.toNat = lim.toNat := by
          have : ¬ j.toNat < lim.toNat := fun hh => hjl (USize.lt_iff_toNat_lt.mpr hh)
          omega
        have hj2 : ¬ (i ≤ j ∧ j < lim) := fun hh => hjl hh.2
        simp only [hj2, dite_false]
        refine ⟨fun m hm => by simp at hm, fun _ p id hp hid hocc => ?_⟩
        have := hroom i p id hik hp hid hocc
        have h0 := d (p + s.k) this.1 (by omega)
        have h1 := set_of_occurs pats rk s swf hk hay p stop id hid hocc
        exact h1 h0
    · exact hdone i hik hi

theorem findAt_min (rk : RabinKarp) (hay : ByteArray) (pos stop : Nat) :
    rk.findAt hay pos (min stop hay.size) = rk.findAt hay pos stop := by
  unfold RabinKarp.findAt
  simp only [Nat.min_assoc, Nat.min_self]

/-- The theorem that licenses the optimization: the skip scan is `findAt`. -/
theorem findAtSkip_eq (pats : Array ByteArray) (rk : RabinKarp) (h : RabinKarp.new pats = some rk)
    (s : Skip) (hs : Skip.new rk = some s) (hay : ByteArray) (pos stop : Nat) :
    rk.findAtSkip s hay pos stop = rk.findAt hay pos stop := by
  have wf := Leangrep.AhoCorasick.Packed.new_wf pats rk h
  have swf := Skip.new_wf pats rk h s hs
  unfold RabinKarp.findAtSkip
  by_cases hsz : hay.size < USize.size
  · simp only [hsz, ite_true]
    by_cases hg : pos + rk.hashLen > min stop hay.size
    · have : rk.findAt hay pos stop = none := by
        unfold RabinKarp.findAt; dsimp only; simp [hg]
      simp [hg, this]
    · simp only [hg, ite_false]
      have hst : min stop hay.size ≤ hay.size := Nat.min_le_right _ _
      have hkk := swf.k_lt
      have hlimv : (min stop hay.size - rk.hashLen + s.k + 1).toUSize.toNat =
          min stop hay.size - rk.hashLen + s.k + 1 := by
        have : min stop hay.size - rk.hashLen + s.k + 1 < USize.size := by omega
        simp [Nat.toUSize, Nat.mod_eq_of_lt this]
      have hi0 : (pos + s.k).toUSize.toNat = pos + s.k := by
        have : pos + s.k < USize.size := by omega
        simp [Nat.toUSize, Nat.mod_eq_of_lt this]
      by_cases hl : (min stop hay.size - rk.hashLen + s.k + 1).toUSize.toNat ≤ hay.size
      · simp only [hl, dite_true]
        obtain ⟨h1, h2⟩ := findSkipFrom_spec rk pats s wf swf hay (min stop hay.size) _ hl
          (by rw [hlimv]; omega) _ _ (Nat.le_refl _) (by rw [hi0]; omega)
        have e : (pos + s.k).toUSize.toNat - s.k = pos := by omega
        rw [e] at h1 h2
        cases hf : rk.findSkipFrom s hay (min stop hay.size)
            (min stop hay.size - rk.hashLen + s.k + 1).toUSize hl (pos + s.k).toUSize with
        | some m =>
          rw [hf] at h1
          exact ((findAt_spec pats rk h hay pos stop m).mpr (h1 m rfl)).symm
        | none =>
          rw [hf] at h2
          exact ((findAt_none_spec pats rk h hay pos stop).mpr (h2 rfl)).symm
      · simp only [hl, dite_false]
        exact findAt_min rk hay pos stop
  · simp [hsz]

/-- info: 'Leangrep.AhoCorasick.Packed.findAtSkip_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms findAtSkip_eq

end Leangrep.AhoCorasick.Packed
