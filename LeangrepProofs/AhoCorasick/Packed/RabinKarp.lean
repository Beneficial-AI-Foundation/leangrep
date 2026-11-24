import Leangrep.AhoCorasick.Packed.RabinKarp
import LeangrepProofs.Basic

/-!
# The packed Rabin-Karp: the rolling hash

Proofs about `Leangrep/AhoCorasick/Packed/RabinKarp.lean`. In plain words:

* `updateHash_hashRange`: when `hash2pow` is `2^(hashLen-1)` (what `new` establishes after
  P13.1), the rolling update of the hash of one window gives the hash of the next window.
* `verify_iff`: `verify` is true exactly when the needle occurs at that position.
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

end Leangrep.AhoCorasick.Packed
