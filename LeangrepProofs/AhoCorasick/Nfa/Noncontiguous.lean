import LeangrepProofs.RegexAutomata.Util.Alphabet
import Leangrep.AhoCorasick.Nfa.Noncontiguous
import LeangrepProofs.AhoCorasick.Automaton

/-!
# Aho-Corasick: the noncontiguous NFA

Proofs about `Leangrep/AhoCorasick/Nfa/Noncontiguous.lean` (PLAN.md P18.6c to P18.6f). In plain words:

* `NFA.Edge`, `NFA.Lab`: a state is labelled by the bytes that lead to it from the unanchored start
  state along the transitions of the trie.
* `TransWF`: what every stage of `NFA.new` keeps. The labelled states are the prefixes of the live
  needles, each once; a byte leads from a labelled state to a state of the trie or nowhere (from the
  start state: or back to it); a state's transitions are sorted and its dense row, when it has one,
  agrees with them; two bytes of one byte class have the same transition everywhere; every ID a
  state holds is a state.
* `byteClasses_eq_foldl`: regex-automata's `ByteClassSet.byteClasses`, which numbers the classes, is a
  fold over the 256 bytes (its `for` loop, unfolded).
* `TrieWF`, `trie_wf` (P18.6c): `NFA.trie` has `TransWF`; a state's matches are the live needles
  that are its label, in order; every state but the start state fails to the start state.
-/

namespace Leangrep.AhoCorasick.Nfa.Noncontiguous
open Leangrep.AhoCorasick Leangrep.AhoCorasick.Packed

/-- A trie edge: `t` is where `s` goes on `b`, and `t` is a state of the trie proper (not the fail
state, the dead state, or the start state, which the start state returns to on a byte no needle
starts with). -/
def NFA.Edge (nfa : NFA) (s : Nat) (b : UInt8) (t : Nat) : Prop :=
  nfa.followTransition s b = t ∧ t ≠ FAIL ∧ t ≠ DEAD ∧ t ≠ nfa.special.startUnanchoredId

/-- `nfa.Lab s buf lo hi`: the bytes `buf[lo:hi]` lead from the unanchored start state to `s` along
trie edges. -/
inductive NFA.Lab (nfa : NFA) : Nat → ByteArray → Nat → Nat → Prop where
  | start (buf : ByteArray) (lo : Nat) : NFA.Lab nfa nfa.special.startUnanchoredId buf lo lo
  | step {s t : Nat} {buf : ByteArray} {lo hi : Nat} :
      NFA.Lab nfa s buf lo hi → NFA.Edge nfa s buf[hi]! t → NFA.Lab nfa t buf lo (hi + 1)

/-- What every stage of the compilation keeps: the transitions are the trie of the live needles. -/
structure TransWF (nfa : NFA) (pats : Array ByteArray) : Prop where
  start_ne : nfa.special.startUnanchoredId ≠ DEAD ∧ nfa.special.startUnanchoredId ≠ FAIL
  dead_loop : ∀ b, nfa.followTransition DEAD b = DEAD
  /-- The dead state has no match (so a state that fails to it copies none). -/
  dead_matches : nfa.states[DEAD]!.«matches» = #[]
  start_loop : ∀ b, nfa.followTransition nfa.special.startUnanchoredId b ≠ FAIL
  /-- From the start state a byte leads to a state of the trie, or back to the start state. -/
  start_edge : ∀ b, nfa.followTransition nfa.special.startUnanchoredId b = nfa.special.startUnanchoredId ∨
    nfa.Edge nfa.special.startUnanchoredId b (nfa.followTransition nfa.special.startUnanchoredId b)
  /-- From any other labelled state a byte leads to a state of the trie, or nowhere. -/
  step_edge : ∀ s buf lo hi, nfa.Lab s buf lo hi → lo < hi → ∀ b,
    nfa.followTransition s b = FAIL ∨ nfa.Edge s b (nfa.followTransition s b)
  /-- A labelled state is a state, and its label is in the trie. -/
  lab_lt : ∀ s buf lo hi, nfa.Lab s buf lo hi → s < nfa.states.size
  inT : ∀ s buf lo hi, nfa.Lab s buf lo hi → InT pats buf lo hi
  /-- Every string of the trie has a state. -/
  complete : ∀ buf lo hi, lo ≤ hi → InT pats buf lo hi → ∃ s, nfa.Lab s buf lo hi
  /-- A state has one label. -/
  inj : ∀ s buf lo hi buf' lo' hi', nfa.Lab s buf lo hi → nfa.Lab s buf' lo' hi' →
    hi - lo = hi' - lo' ∧ ∀ x, x < hi - lo → buf[lo + x]! = buf'[lo' + x]!
  /-- A state's transitions are sorted by byte, and `followTransition` is the lookup in them (a dense
  row agrees with them). -/
  sparse_sorted : ∀ s : Nat, (nfa.states[s]!.sparse.toList.map (·.byte)).Pairwise (· < ·)
  follow_sparse : ∀ (s : Nat) (b : UInt8),
    nfa.followTransition s b = followTransitionSparse nfa.states[s]!.sparse b
  /-- Two bytes of one class go to the same state from every state. -/
  class_eq : ∀ (s : Nat) (b b' : UInt8), nfa.byteClasses.get b = nfa.byteClasses.get b' →
    nfa.followTransition s b = nfa.followTransition s b'
  /-- Every state ID a state holds is a state: its failure state, its transitions' targets, and the
  entries of the dense rows. -/
  fail_lt : ∀ s, s < nfa.states.size → nfa.states[s]!.fail < nfa.states.size
  next_lt : ∀ s t, s < nfa.states.size → t ∈ nfa.states[s]!.sparse.toList → t.next < nfa.states.size
  dense_lt : ∀ i, i < nfa.dense.size → nfa.dense[i]! < nfa.states.size
  lens : ∀ i, i < pats.size → nfa.patternLens[i]! = pats[i]!.size
  maxLen : ∀ i, i < pats.size → pats[i]!.size ≤ nfa.maxPatternLen

/-- What `NFA.trie` establishes. -/
structure TrieWF (nfa : NFA) (pats : Array ByteArray) : Prop where
  trans : TransWF nfa pats
  /-- A state's matches are the live needles that are its label. -/
  own : ∀ s buf lo hi, nfa.Lab s buf lo hi → ∀ i, i ∈ nfa.states[s]!.«matches».toList ↔
    (i < pats.size ∧ Live pats i ∧ pats[i]!.size = hi - lo ∧
      ∀ x, x < hi - lo → buf[lo + x]! = pats[i]![x]!)
  sorted : ∀ s : Nat, (nfa.states[s]!.«matches».toList).Pairwise (· < ·)
  /-- No failure transition is computed yet: every state but the start state fails to it. -/
  fail_start : ∀ s buf lo hi, nfa.Lab s buf lo hi → lo < hi →
    nfa.states[s]!.fail = nfa.special.startUnanchoredId

/-- A `forIn` in `Id` whose body always yields is a fold (the body may branch before it yields). -/
theorem forIn_yield_eq_foldl {α β : Type} (l : List α) (f : β → α → β) (init : β)
    (body : α → β → Id (ForInStep β)) (h : ∀ a b, body a b = pure (ForInStep.yield (f b a))) :
    forIn (m := Id) l init body = pure (l.foldl f init) := by
  induction l generalizing init with
  | nil => rfl
  | cons a l ih => simp [h, ih]

/-- `ByteClassSet.byteClasses` as a fold over the 256 bytes: the classes so far, and the class of the
next byte, which is one more after each member of the set but 255. -/
theorem byteClasses_eq_foldl (s : RegexAutomata.Util.Alphabet.ByteClassSet) :
    s.byteClasses = ((List.range' 0 256).foldl
      (fun (acc : RegexAutomata.Util.Alphabet.ByteClasses × UInt8) b =>
        (acc.1.set b.toUInt8 acc.2,
          if (decide (b < 255) && s.set.contains b.toUInt8) = true then acc.2 + 1 else acc.2))
      (RegexAutomata.Util.Alphabet.ByteClasses.empty, 0)).1 := by
  simp only [RegexAutomata.Util.Alphabet.ByteClassSet.byteClasses,
    Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, bind_pure_comp]
  have key := forIn_yield_eq_foldl (List.range' 0 ((256 - 0 + 1 - 1) / 1))
    (fun (acc : RegexAutomata.Util.Alphabet.ByteClasses × UInt8) b =>
      (acc.1.set b.toUInt8 acc.2,
        if (decide (b < 255) && s.set.contains b.toUInt8) = true then acc.2 + 1 else acc.2))
    (RegexAutomata.Util.Alphabet.ByteClasses.empty, 0)
    (fun b __s =>
      if (decide (b < 255) && s.set.contains b.toUInt8) = true then
        pure (ForInStep.yield (__s.fst.set b.toUInt8 __s.snd, __s.snd + 1))
      else pure (ForInStep.yield (__s.fst.set b.toUInt8 __s.snd, __s.snd)))
    (by intro a b; split <;> rfl)
  simp only [key]
  rfl

open Leangrep.RegexAutomata.Util.Alphabet (ByteClasses ByteClassSet ByteSet)
open Leangrep.RegexAutomata.Util.Alphabet.ByteSet (contains_eq testBit_add)

/-! plumbing: `[·]!` on modified arrays -/

theorem ite_pos' {c : Prop} [Decidable c] {α : Type _} {a b : α} (h : c) : (if c then a else b) = a := by
  simp [h]

theorem ite_neg' {c : Prop} [Decidable c] {α : Type _} {a b : α} (h : ¬ c) : (if c then a else b) = b := by
  simp [h]

theorem arr_get!_modify {α : Type} [Inhabited α] (xs : Array α) (i : Nat) (f : α → α) (j : Nat) :
    (xs.modify i f)[j]! = if i = j ∧ i < xs.size then f xs[i]! else xs[j]! := by
  by_cases hj : j < xs.size
  · have h2 : j < (xs.modify i f).size := by simpa using hj
    rw [getElem!_pos (xs.modify i f) j h2, Array.getElem_modify h2, getElem!_pos xs j hj]
    by_cases hij : i = j
    · subst hij; simp [hj]
    · simp [hij]
  · have h2 : ¬ j < (xs.modify i f).size := by simpa using hj
    rw [getElem!_neg (xs.modify i f) j h2, getElem!_neg xs j hj]
    have : ¬ (i = j ∧ i < xs.size) := by omega
    simp [this]

theorem arr_get!_set! {α : Type} [Inhabited α] (xs : Array α) (i : Nat) (v : α) (j : Nat) :
    (xs.set! i v)[j]! = if i = j ∧ i < xs.size then v else xs[j]! := by
  by_cases hj : j < xs.size
  · have h2 : j < (xs.set! i v).size := by simpa using hj
    rw [getElem!_pos (xs.set! i v) j h2, getElem!_pos xs j hj]
    simp only [Array.set!_eq_setIfInBounds]
    by_cases hij : i = j
    · subst hij; simp [Array.getElem_setIfInBounds hj, hj]
    · simp [Array.getElem_setIfInBounds hj, hij]
  · have h2 : ¬ j < (xs.set! i v).size := by simpa using hj
    rw [getElem!_neg (xs.set! i v) j h2, getElem!_neg xs j hj]
    have : ¬ (i = j ∧ i < xs.size) := by omega
    simp [this]

theorem arr_get!_push {α : Type} [Inhabited α] (xs : Array α) (x : α) (j : Nat) :
    (xs.push x)[j]! = if j < xs.size then xs[j]! else if j = xs.size then x else default := by
  by_cases hj : j < xs.size
  · have h2 : j < (xs.push x).size := by simp; omega
    rw [getElem!_pos (xs.push x) j h2, Array.getElem_push, getElem!_pos xs j hj]
    simp [hj]
  · by_cases hje : j = xs.size
    · have h2 : j < (xs.push x).size := by simp; omega
      rw [getElem!_pos (xs.push x) j h2, Array.getElem_push]
      simp [hje]
    · have h2 : ¬ j < (xs.push x).size := by simp; omega
      rw [getElem!_neg (xs.push x) j h2]
      simp [hj, hje]

theorem arr_get!_append_replicate {α : Type} [Inhabited α] (xs : Array α) (k : Nat) (v : α) (j : Nat) :
    (xs ++ Array.replicate k v)[j]! = if j < xs.size then xs[j]! else if j < xs.size + k then v else default := by
  by_cases hj : j < xs.size
  · have h2 : j < (xs ++ Array.replicate k v).size := by simp; omega
    rw [getElem!_pos (xs ++ Array.replicate k v) j h2, Array.getElem_append_left hj, getElem!_pos xs j hj]
    simp [hj]
  · by_cases hk : j < xs.size + k
    · have h2 : j < (xs ++ Array.replicate k v).size := by simp; omega
      rw [getElem!_pos (xs ++ Array.replicate k v) j h2, Array.getElem_append_right (by omega)]
      simp [hj, hk]
    · have h2 : ¬ j < (xs ++ Array.replicate k v).size := by simp; omega
      rw [getElem!_neg (xs ++ Array.replicate k v) j h2]
      simp [hj, hk]

/-! Point 1: sorted lists of transitions -/

/-- `followTransitionSparse` on a list. -/
def lk (b : UInt8) : List Transition → Nat
  | [] => FAIL
  | t :: l => if b ≤ t.byte then (if b == t.byte then t.next else FAIL) else lk b l

/-- `insertTransition` on a list. -/
def insL (b : UInt8) (n : Nat) : List Transition → List Transition
  | [] => [⟨b, n⟩]
  | t :: l => if b < t.byte then ⟨b, n⟩ :: t :: l else if b == t.byte then ⟨b, n⟩ :: l else t :: insL b n l

/-- A list of transitions sorted by byte. -/
def Srt (l : List Transition) : Prop := (l.map (·.byte)).Pairwise (· < ·)

theorem drop_cons_of_lt (sp : Array Transition) (x : Nat) (h : x < sp.size) :
    sp.toList.drop x = sp[x] :: sp.toList.drop (x + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using h)]; simp

theorem ftsp_eq_lk (sp : Array Transition) (b : UInt8) (i : Nat) :
    followTransitionSparse sp b i = lk b (sp.toList.drop i) := by
  refine followTransitionSparse.induct sp b (fun i => followTransitionSparse sp b i = lk b (sp.toList.drop i))
    ?_ ?_ ?_ ?_ i
  · intro x h
    dsimp only
    intro h1 h2
    rw [followTransitionSparse, drop_cons_of_lt sp x h]
    simp [lk, h1, h2, h]
  · intro x h
    dsimp only
    intro h1 h2
    rw [followTransitionSparse, drop_cons_of_lt sp x h]
    simp [lk, h1, h2, h]
  · intro x h
    dsimp only
    intro h1 ih
    rw [followTransitionSparse, drop_cons_of_lt sp x h]
    simp only [lk, h1, h, ↓reduceDIte, ↓reduceIte]
    exact ih
  · intro x h
    rw [followTransitionSparse, List.drop_of_length_le (by simpa using h)]
    simp [h]
    rfl

theorem lk_mem {l : List Transition} (hs : Srt l) {t : Transition} (ht : t ∈ l) :
    lk t.byte l = t.next := by
  induction l with
  | nil => cases ht
  | cons t0 l ih =>
    unfold Srt at hs
    rw [List.map_cons, List.pairwise_cons] at hs
    simp only [lk]
    rcases List.mem_cons.mp ht with rfl | ht'
    · simp
    · have hlt : t0.byte < t.byte := hs.1 _ (List.mem_map_of_mem ht')
      have h1 : ¬ t.byte ≤ t0.byte := by
        intro h; exact absurd (UInt8.lt_iff_toNat_lt.mp hlt) (by have := UInt8.le_iff_toNat_le.mp h; omega)
      simp only [h1, ite_false]
      exact ih hs.2 ht'

theorem lk_none {l : List Transition} {b : UInt8} (h : ∀ t ∈ l, t.byte ≠ b) : lk b l = FAIL := by
  induction l with
  | nil => rfl
  | cons t0 l ih =>
    simp only [lk]
    have h0 : t0.byte ≠ b := h t0 (List.mem_cons_self ..)
    by_cases hb : b ≤ t0.byte
    · have : (b == t0.byte) = false := by simp; exact fun e => h0 e.symm
      simp [hb, this]
    · simp only [hb, ite_false]
      exact ih (fun t ht => h t (List.mem_cons_of_mem _ ht))

theorem lk_cases {l : List Transition} (hs : Srt l) (b : UInt8) :
    (∃ t ∈ l, t.byte = b ∧ lk b l = t.next) ∨ ((∀ t ∈ l, t.byte ≠ b) ∧ lk b l = FAIL) := by
  by_cases h : ∃ t ∈ l, t.byte = b
  · obtain ⟨t, ht, hb⟩ := h
    left; exact ⟨t, ht, hb, by rw [← hb]; exact lk_mem hs ht⟩
  · right
    have : ∀ t ∈ l, t.byte ≠ b := fun t ht hb => h ⟨t, ht, hb⟩
    exact ⟨this, lk_none this⟩

theorem insertIdx_eq_take_drop {α : Type} (x : α) :
    ∀ (i : Nat) (l : List α), i ≤ l.length → l.insertIdx i x = l.take i ++ x :: l.drop i
  | 0, l, _ => by simp [List.insertIdx_zero]
  | i+1, [], h => by simp at h
  | i+1, a :: l, h => by
    rw [List.insertIdx_succ_cons, insertIdx_eq_take_drop x i l (by simpa using h)]
    simp

theorem take_succ_arr (sp : Array Transition) (x : Nat) (h : x < sp.size) :
    sp.toList.take (x + 1) = sp.toList.take x ++ [sp[x]] := by
  rw [List.take_add_one]; simp [h]

theorem insTrans_toList (sp : Array Transition) (b : UInt8) (n : Nat) (i : Nat) :
    (insertTransition sp b n i).toList = sp.toList.take i ++ insL b n (sp.toList.drop i) := by
  refine insertTransition.induct sp b
    (fun i => (insertTransition sp b n i).toList = sp.toList.take i ++ insL b n (sp.toList.drop i))
    ?_ ?_ ?_ ?_ i
  · intro x h
    dsimp only
    intro h1
    rw [insertTransition, drop_cons_of_lt sp x h]
    simp only [h, ↓reduceDIte, h1, ↓reduceIte, Array.toList_insertIdx, insL]
    rw [insertIdx_eq_take_drop _ _ _ (by simp; omega), drop_cons_of_lt sp x h]
  · intro x h
    dsimp only
    intro h1 h2
    rw [insertTransition, drop_cons_of_lt sp x h]
    simp only [h, ↓reduceDIte, h1, h2, ↓reduceIte, Array.toList_set, insL]
    rw [List.set_eq_take_append_cons_drop]
    simp [h]
  · intro x h
    dsimp only
    intro h1 h2 ih
    rw [insertTransition, drop_cons_of_lt sp x h]
    simp only [h, ↓reduceDIte, h1, h2, Bool.false_eq_true, ↓reduceIte, insL]
    rw [ih, take_succ_arr sp x h]
    simp
  · intro x h
    rw [insertTransition, List.take_of_length_le (by simpa using h), List.drop_of_length_le (by simpa using h)]
    simp [h, insL]

theorem insTrans_toList0 (sp : Array Transition) (b : UInt8) (n : Nat) :
    (insertTransition sp b n).toList = insL b n sp.toList := by
  have := insTrans_toList sp b n 0
  simpa using this

theorem u8lt_trans {a b c : UInt8} (h1 : a < b) (h2 : b < c) : a < c := by
  have := UInt8.lt_iff_toNat_lt.mp h1; have := UInt8.lt_iff_toNat_lt.mp h2
  exact UInt8.lt_iff_toNat_lt.mpr (by omega)

theorem mem_insL' {b : UInt8} {n : Nat} {t : Transition} :
    ∀ {l : List Transition}, t ∈ insL b n l → t = ⟨b, n⟩ ∨ t ∈ l
  | [], h => by simp [insL] at h; exact Or.inl h
  | t0 :: l, h => by
    simp only [insL] at h
    split at h
    · simp at h; rcases h with h | h | h
      · exact Or.inl h
      · exact Or.inr (by simp [h])
      · exact Or.inr (by simp [h])
    · split at h
      · simp at h; rcases h with h | h
        · exact Or.inl h
        · exact Or.inr (by simp [h])
      · simp at h; rcases h with h | h
        · exact Or.inr (by simp [h])
        · rcases mem_insL' h with h | h
          · exact Or.inl h
          · exact Or.inr (by simp [h])

theorem insL_srt {b : UInt8} {n : Nat} : ∀ {l : List Transition}, Srt l → Srt (insL b n l)
  | [], _ => by simp [insL, Srt]
  | t0 :: l, hs => by
    have hs' := hs
    unfold Srt at hs'
    rw [List.map_cons, List.pairwise_cons] at hs'
    simp only [insL]
    split
    · rename_i hlt
      unfold Srt
      rw [List.map_cons, List.pairwise_cons, List.map_cons]
      refine ⟨?_, hs⟩
      intro a ha
      rw [List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact hlt
      · exact u8lt_trans hlt (hs'.1 a ha)
    · split
      · rename_i hnl heq
        have heq' : b = t0.byte := by simpa using heq
        unfold Srt
        rw [List.map_cons, List.pairwise_cons]
        refine ⟨?_, hs'.2⟩
        intro a ha
        rw [heq']; exact hs'.1 a ha
      · rename_i hnl heq
        have hlt : t0.byte < b := by
          have h1 : ¬ b < t0.byte := hnl
          have h2 : b ≠ t0.byte := by simpa using heq
          have := UInt8.lt_iff_toNat_lt (a := b) (b := t0.byte)
          have h3 : b.toNat ≠ t0.byte.toNat := fun e => h2 (UInt8.toNat_inj.mp e)
          exact UInt8.lt_iff_toNat_lt.mpr (by
            have : ¬ b.toNat < t0.byte.toNat := fun e => h1 (UInt8.lt_iff_toNat_lt.mpr e)
            omega)
        unfold Srt
        rw [List.map_cons, List.pairwise_cons]
        refine ⟨?_, insL_srt hs'.2⟩
        intro a ha
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
        rcases mem_insL' ht with rfl | ht
        · exact hlt
        · exact hs'.1 _ (List.mem_map_of_mem ht)

theorem mem_insL_new (b : UInt8) (n : Nat) : ∀ l : List Transition, (⟨b, n⟩ : Transition) ∈ insL b n l
  | [] => by simp [insL]
  | t0 :: l => by
    simp only [insL]; split
    · simp
    · split
      · simp
      · simp [mem_insL_new b n l]

theorem mem_insL_of_ne {b : UInt8} {n : Nat} {t : Transition} :
    ∀ {l : List Transition}, t ∈ l → t.byte ≠ b → t ∈ insL b n l
  | [], h, _ => by simp at h
  | t0 :: l, h, hne => by
    simp only [insL]; split
    · simp at h ⊢; right; exact h
    · split
      · rename_i heq
        simp at h; rcases h with rfl | h
        · exact absurd (beq_iff_eq.mp heq).symm hne
        · simp [h]
      · simp at h ⊢; rcases h with h | h
        · exact Or.inl h
        · exact Or.inr (mem_insL_of_ne h hne)

theorem lk_insL {b : UInt8} {n : Nat} {l : List Transition} (hs : Srt l) (b' : UInt8) :
    lk b' (insL b n l) = if b' = b then n else lk b' l := by
  have hs' : Srt (insL b n l) := insL_srt hs
  by_cases hb : b' = b
  · subst hb
    have := lk_mem hs' (mem_insL_new b' n l)
    simpa using this
  · simp only [hb, ite_false]
    rcases lk_cases hs b' with ⟨t, ht, htb, hl⟩ | ⟨hn, hl⟩
    · have hm := mem_insL_of_ne (b := b) (n := n) ht (by rw [htb]; exact hb)
      have := lk_mem hs' hm
      rw [htb] at this; rw [this, hl]
    · rw [hl]
      apply lk_none
      intro t ht
      rcases mem_insL' ht with rfl | ht
      · exact fun e => hb e.symm
      · exact hn t ht

/-- A list with every byte once, all leading to `n`. -/
def fullSp (n : Nat) : Array Transition := Array.ofFn (n := 256) fun i => ⟨i.val.toUInt8, n⟩

theorem fullSp_next (n : Nat) : ∀ t ∈ (fullSp n).toList, t.next = n := by
  intro t ht
  simp only [fullSp, Array.toList_ofFn, List.mem_ofFn] at ht
  obtain ⟨i, rfl⟩ := ht
  rfl

theorem fullSp_mem (n : Nat) (b : UInt8) : ∃ t ∈ (fullSp n).toList, t.byte = b := by
  refine ⟨⟨b, n⟩, ?_, rfl⟩
  simp only [fullSp, Array.toList_ofFn, List.mem_ofFn]
  exact ⟨⟨b.toNat, by have := b.toNat_lt; omega⟩, by simp⟩

theorem fullSp_srt (n : Nat) : Srt (fullSp n).toList := by
  unfold Srt
  simp only [fullSp, Array.toList_ofFn, List.map_ofFn]
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.getElem_ofFn, Function.comp]
  apply UInt8.lt_iff_toNat_lt.mpr
  simp only [Nat.toUInt8, UInt8.toNat_ofNat']
  simp only [List.length_ofFn] at hi hj
  have hi' : i % 256 = i := Nat.mod_eq_of_lt hi
  have hj' : j % 256 = j := Nat.mod_eq_of_lt hj
  omega

theorem lk_fullSp (n : Nat) (b : UInt8) : lk b (fullSp n).toList = n := by
  obtain ⟨t, ht, hb⟩ := fullSp_mem n b
  have := lk_mem (fullSp_srt n) ht
  rw [hb] at this; rw [this]; exact fullSp_next n t ht

/-- The NFA of `NFA.trie` before `buildTrie`: four states and the start states' transitions. -/
def nfa0 : NFA :=
  let nfa : NFA := { dense := #[DEAD] }
  let (nfa, _) := nfa.allocState 0
  let (nfa, _) := nfa.allocState 0
  let (nfa, uid) := nfa.allocState 0
  let nfa := { nfa with special := { nfa.special with startUnanchoredId := uid } }
  let (nfa, aid) := nfa.allocState 0
  let nfa := { nfa with special := { nfa.special with startAnchoredId := aid } }
  addDeadStateLoop (initUnanchoredStartState nfa)

theorem trie_eq (pats : Array ByteArray) : NFA.trie pats =
    densify (addUnanchoredStartStateLoop (setAnchoredStartState
      { (buildTrie nfa0 pats).1 with byteClasses := (buildTrie nfa0 pats).2.byteClasses })) := rfl

theorem nfa0_special : nfa0.special.startUnanchoredId = 2 ∧ nfa0.special.startAnchoredId = 3 := by
  constructor <;> rfl
theorem nfa0_size : nfa0.states.size = 4 := rfl

theorem nfa0_dense : nfa0.dense = #[0] := rfl

theorem nfa0_st0 : nfa0.states[0]! = { sparse := fullSp 0 } := rfl
theorem nfa0_st1 : nfa0.states[1]! = {} := rfl
theorem nfa0_st2 : nfa0.states[2]! = { sparse := fullSp FAIL } := rfl
theorem nfa0_st3 : nfa0.states[3]! = { sparse := fullSp FAIL, fail := 2 } := rfl

/-! labels -/

theorem NFA.Lab.le {nfa : NFA} {s : Nat} {buf : ByteArray} {lo hi : Nat}
    (h : nfa.Lab s buf lo hi) : lo ≤ hi := by
  induction h with
  | start => exact Nat.le_refl _
  | step _ _ ih => omega

theorem NFA.Lab.eq_start {nfa : NFA} {s : Nat} {buf : ByteArray} {lo : Nat}
    (h : nfa.Lab s buf lo lo) : s = nfa.special.startUnanchoredId := by
  cases h with
  | start => rfl
  | step h1 _ => have := h1.le; omega

theorem NFA.Lab.inv_step {nfa : NFA} {t : Nat} {buf : ByteArray} {lo hi : Nat}
    (h : nfa.Lab t buf lo (hi + 1)) (hlo : lo ≤ hi) : ∃ s, nfa.Lab s buf lo hi ∧ nfa.Edge s buf[hi]! t := by
  cases h with
  | start => omega
  | step h1 h2 => exact ⟨_, h1, h2⟩

theorem NFA.Lab.det {nfa : NFA} {s s' : Nat} {buf : ByteArray} {lo hi : Nat}
    (h : nfa.Lab s buf lo hi) (h' : nfa.Lab s' buf lo hi) : s = s' := by
  induction h generalizing s' with
  | start =>
    exact (h'.eq_start).symm
  | step h1 h2 ih =>
    cases h' with
    | start => have := h1.le; omega
    | step h1' h2' =>
      have := ih h1'
      subst this
      exact h2.1.symm.trans h2'.1

/-- A label read from another buffer (same bytes). -/
theorem NFA.Lab.transfer {nfa : NFA} {s : Nat} {buf : ByteArray} {lo hi : Nat}
    (h : nfa.Lab s buf lo hi) (buf' : ByteArray) (lo' : Nat)
    (hb : ∀ x, x < hi - lo → buf'[lo' + x]! = buf[lo + x]!) :
    nfa.Lab s buf' lo' (lo' + (hi - lo)) := by
  induction h with
  | start buf0 lo0 =>
    have : lo' + (lo0 - lo0) = lo' := by omega
    rw [this]; exact NFA.Lab.start _ _
  | @step s t buf lo hi h1 h2 ih =>
    have hle := h1.le
    have ih' := ih (fun x hx => hb x (by omega))
    have e := hb (hi - lo) (by omega)
    have e2 : lo + (hi - lo) = hi := by omega
    rw [e2] at e
    have : lo' + (hi + 1 - lo) = lo' + (hi - lo) + 1 := by omega
    rw [this]
    exact NFA.Lab.step ih' (by rw [e]; exact h2)

/-- `Lab` depends on the automaton only through `followTransition` and the start state. -/
theorem NFA.Lab.congr {nfa nfa' : NFA} {s : Nat} {buf : ByteArray} {lo hi : Nat}
    (h : nfa.Lab s buf lo hi)
    (hft : ∀ s b, nfa'.followTransition s b = nfa.followTransition s b)
    (hst : nfa'.special.startUnanchoredId = nfa.special.startUnanchoredId) :
    nfa'.Lab s buf lo hi := by
  induction h with
  | start => rw [← hst]; exact NFA.Lab.start _ _
  | step _ h2 ih =>
    refine NFA.Lab.step ih ?_
    obtain ⟨e1, e2, e3, e4⟩ := h2
    exact ⟨by rw [hft]; exact e1, e2, e3, by rw [hst]; exact e4⟩

/-- `c` and the byte before it are in the set: `setRange c c` has been done. -/
def InSet (bs : ByteClassSet) (c : UInt8) : Prop :=
  bs.set.contains c = true ∧ (0 < c.toNat → bs.set.contains (c - 1) = true)

/-- The shape every NFA of the build keeps (no dense row yet, the four first states, the entries). -/
structure Shape (nfa : NFA) (bs : ByteClassSet) : Prop where
  uid : nfa.special.startUnanchoredId = 2
  aid : nfa.special.startAnchoredId = 3
  size4 : 4 ≤ nfa.states.size
  dense_arr : nfa.dense = #[DEAD]
  dense0 : ∀ s : Nat, nfa.states[s]!.dense = 0
  srt : ∀ s : Nat, Srt nfa.states[s]!.sparse.toList
  st0 : nfa.states[0]!.sparse = fullSp 0
  st1 : nfa.states[1]!.sparse = #[]
  st3 : nfa.states[3]!.sparse = fullSp FAIL
  cov2 : ∀ b, ∃ t ∈ nfa.states[2]!.sparse.toList, t.byte = b
  nxt : ∀ s : Nat, 2 ≤ s → ∀ t ∈ nfa.states[s]!.sparse.toList,
    t.next = FAIL ∨ (4 ≤ t.next ∧ t.next < nfa.states.size)
  failv : ∀ s : Nat, 4 ≤ s → s < nfa.states.size → nfa.states[s]!.fail = 2
  fail_lt : ∀ s : Nat, s < nfa.states.size → nfa.states[s]!.fail < nfa.states.size
  bset : ∀ s : Nat, 2 ≤ s → ∀ t ∈ nfa.states[s]!.sparse.toList, t.next ≠ FAIL → InSet bs t.byte

/-- The labels: `P` is the set of strings that have a state. -/
structure Lbl (nfa : NFA) (P : ByteArray → Nat → Nat → Prop) : Prop where
  lab_lt : ∀ (s : Nat) buf lo hi, nfa.Lab s buf lo hi → s < nfa.states.size
  lab_P : ∀ (s : Nat) buf lo hi, nfa.Lab s buf lo hi → P buf lo hi
  cmpl : ∀ buf lo hi, lo ≤ hi → P buf lo hi → ∃ s, nfa.Lab s buf lo hi
  pinj : ∀ s s' b b' t, (∃ buf lo hi, nfa.Lab s buf lo hi) → (∃ buf lo hi, nfa.Lab s' buf lo hi) →
    nfa.Edge s b t → nfa.Edge s' b' t → s = s' ∧ b = b'

/-- The matches of the first `n` needles. -/
structure Mat (nfa : NFA) (pats : Array ByteArray) (n : Nat) : Prop where
  own : ∀ (s : Nat) buf lo hi, nfa.Lab s buf lo hi → ∀ i, i ∈ nfa.states[s]!.«matches».toList ↔
    (i < n ∧ i < pats.size ∧ Live pats i ∧ pats[i]!.size = hi - lo ∧
      ∀ x, x < hi - lo → buf[lo + x]! = pats[i]![x]!)
  srtm : ∀ s : Nat, (nfa.states[s]!.«matches».toList).Pairwise (· < ·)
  mt0 : nfa.states[0]!.«matches» = #[]
  mt3 : nfa.states[3]!.«matches» = #[]

/-- `buf[lo:hi]` is a prefix of a live needle among the first `n`. -/
def InTn (pats : Array ByteArray) (n : Nat) (buf : ByteArray) (lo hi : Nat) : Prop :=
  ∃ i, i < n ∧ i < pats.size ∧ Live pats i ∧ hi - lo ≤ pats[i]!.size ∧
    ∀ x, x < hi - lo → buf[lo + x]! = pats[i]![x]!

/-- The strings of the trie of the first `n` needles, and the empty string. -/
def Pn (pats : Array ByteArray) (n : Nat) (buf : ByteArray) (lo hi : Nat) : Prop :=
  hi ≤ lo ∨ InTn pats n buf lo hi

/-- A prefix of `pat` of length at most `d`. -/
def Pre (pat : ByteArray) (d : Nat) (buf : ByteArray) (lo hi : Nat) : Prop :=
  d ≤ pat.size ∧ hi - lo ≤ d ∧ ∀ x, x < hi - lo → buf[lo + x]! = pat[x]!

/-- The strings during the walk of a needle: the trie of the first `n` needles and the first `d`
bytes of `pat`. -/
def Pw (pats : Array ByteArray) (n : Nat) (pat : ByteArray) (d : Nat) (buf : ByteArray) (lo hi : Nat) : Prop :=
  Pn pats n buf lo hi ∨ Pre pat d buf lo hi

/-! what `Shape` gives -/

theorem Shape.ft_eq {nfa : NFA} {bs : ByteClassSet} (h : Shape nfa bs) (s : Nat) (b : UInt8) :
    nfa.followTransition s b = lk b nfa.states[s]!.sparse.toList := by
  have hd := h.dense0 s
  simp only [NFA.followTransition, hd, beq_self_eq_true, ↓reduceIte, ftsp_eq_lk, List.drop_zero]

theorem Shape.ft_cases {nfa : NFA} {bs : ByteClassSet} (h : Shape nfa bs) (s : Nat) (b : UInt8) :
    (∃ t ∈ nfa.states[s]!.sparse.toList, t.byte = b ∧ nfa.followTransition s b = t.next) ∨
      (nfa.followTransition s b = FAIL ∧ ∀ t ∈ nfa.states[s]!.sparse.toList, t.byte ≠ b) := by
  rw [h.ft_eq]
  rcases lk_cases (h.srt s) b with ⟨t, ht, hb, hl⟩ | ⟨hn, hl⟩
  · exact Or.inl ⟨t, ht, hb, hl⟩
  · exact Or.inr ⟨hl, hn⟩

theorem Shape.ft_ge4 {nfa : NFA} {bs : ByteClassSet} (h : Shape nfa bs) {s : Nat} (hs : 2 ≤ s) (b : UInt8) :
    nfa.followTransition s b = FAIL ∨
      (4 ≤ nfa.followTransition s b ∧ nfa.followTransition s b < nfa.states.size) := by
  rcases h.ft_cases s b with ⟨t, ht, _, hf⟩ | ⟨hf, _⟩
  · rw [hf]; exact h.nxt s hs t ht
  · exact Or.inl hf

theorem Shape.edge {nfa : NFA} {bs : ByteClassSet} (h : Shape nfa bs) {s : Nat} (hs : 2 ≤ s) {b : UInt8}
    (hne : nfa.followTransition s b ≠ FAIL) : nfa.Edge s b (nfa.followTransition s b) := by
  rcases h.ft_ge4 hs b with h1 | ⟨h1, _⟩
  · exact absurd h1 hne
  · refine ⟨rfl, ?_, ?_, ?_⟩
    · unfold FAIL; omega
    · unfold DEAD; omega
    · rw [h.uid]; omega

theorem Shape.lab_cases {nfa : NFA} {bs : ByteClassSet} (h : Shape nfa bs) {s : Nat} {buf : ByteArray}
    {lo hi : Nat} (hl : nfa.Lab s buf lo hi) : (s = 2 ∧ lo = hi) ∨ (4 ≤ s ∧ lo < hi) := by
  induction hl with
  | start => left; exact ⟨h.uid, rfl⟩
  | @step s0 t buf lo hi h1 he ih =>
    right
    have hle := h1.le
    obtain ⟨e1, e2, e3, e4⟩ := he
    have h2 : 2 ≤ s0 := by rcases ih with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    rcases h.ft_ge4 h2 buf[hi]! with h3 | ⟨h3, _⟩
    · exact absurd (e1.symm.trans h3) e2
    · rw [e1] at h3; exact ⟨h3, by omega⟩

theorem nfa0_get (s : Nat) (h : 4 ≤ s) : nfa0.states[s]! = ({} : State) :=
  getElem!_neg nfa0.states s (by rw [nfa0_size]; omega)

theorem emptyState_sparse : ({} : State).sparse = #[] := rfl
theorem emptyState_matches : ({} : State).«matches» = #[] := rfl
theorem emptyState_dense : ({} : State).dense = 0 := rfl

theorem nfa0_cases (s : Nat) : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ 4 ≤ s := by omega

theorem bs_empty_contains (c : UInt8) : ByteClassSet.empty.set.contains c = false := by
  rw [Leangrep.RegexAutomata.Util.Alphabet.ByteSet.contains_eq]
  rw [show ByteClassSet.empty.set = Leangrep.RegexAutomata.Util.Alphabet.ByteSet.empty from rfl]
  rw [Leangrep.RegexAutomata.Util.Alphabet.ByteSet.toNat_empty]
  simp

theorem nfa0_shape : Shape nfa0 ByteClassSet.empty where
  uid := rfl
  aid := rfl
  size4 := by rw [nfa0_size]; exact Nat.le_refl _
  dense_arr := rfl
  dense0 := by
    intro s
    rcases nfa0_cases s with rfl | rfl | rfl | rfl | h
    · rfl
    · rfl
    · rfl
    · rfl
    · rw [nfa0_get s h]
  srt := by
    intro s
    rcases nfa0_cases s with rfl | rfl | rfl | rfl | h
    · rw [nfa0_st0]; exact fullSp_srt 0
    · rw [nfa0_st1]; simp [Srt]
    · rw [nfa0_st2]; exact fullSp_srt FAIL
    · rw [nfa0_st3]; exact fullSp_srt FAIL
    · rw [nfa0_get s h]; simp [Srt]
  st0 := by rw [nfa0_st0]
  st1 := by rw [nfa0_st1]
  st3 := by rw [nfa0_st3]
  cov2 := by intro b; rw [nfa0_st2]; exact fullSp_mem FAIL b
  nxt := by
    intro s hs t ht
    rcases nfa0_cases s with rfl | rfl | rfl | rfl | h
    · omega
    · omega
    · rw [nfa0_st2] at ht; exact Or.inl (fullSp_next FAIL t ht)
    · rw [nfa0_st3] at ht; exact Or.inl (fullSp_next FAIL t ht)
    · rw [nfa0_get s h, emptyState_sparse] at ht; simp at ht
  failv := by intro s hs hlt; rw [nfa0_size] at hlt; omega
  fail_lt := by
    intro s hs
    rw [nfa0_size] at hs
    have : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
    rw [nfa0_size]
    rcases this with rfl | rfl | rfl | rfl <;> (try rw [nfa0_st0]) <;> (try rw [nfa0_st1]) <;> (try rw [nfa0_st2]) <;>
      (try rw [nfa0_st3]) <;> decide
  bset := by
    intro s hs t ht hne
    rcases nfa0_cases s with rfl | rfl | rfl | rfl | h
    · omega
    · omega
    · rw [nfa0_st2] at ht; exact absurd (fullSp_next FAIL t ht) hne
    · rw [nfa0_st3] at ht; exact absurd (fullSp_next FAIL t ht) hne
    · rw [nfa0_get s h, emptyState_sparse] at ht; simp at ht

theorem nfa0_ft2 (b : UInt8) : nfa0.followTransition 2 b = FAIL := by
  rw [nfa0_shape.ft_eq, nfa0_st2]; exact lk_fullSp FAIL b

theorem nfa0_lab {s : Nat} {buf : ByteArray} {lo hi : Nat} (h : nfa0.Lab s buf lo hi) :
    s = 2 ∧ lo = hi := by
  induction h with
  | start => exact ⟨rfl, rfl⟩
  | step h1 h2 ih =>
    obtain ⟨e1, e2, _, _⟩ := h2
    obtain ⟨rfl, _⟩ := ih
    rw [nfa0_ft2] at e1
    exact absurd e1.symm e2

theorem nfa0_lbl (pats : Array ByteArray) : Lbl nfa0 (Pn pats 0) where
  lab_lt := by
    intro s buf lo hi h
    obtain ⟨rfl, _⟩ := nfa0_lab h
    rw [nfa0_size]; omega
  lab_P := by
    intro s buf lo hi h
    obtain ⟨_, rfl⟩ := nfa0_lab h
    exact Or.inl (Nat.le_refl _)
  cmpl := by
    intro buf lo hi hle hp
    rcases hp with hp | ⟨i, hi, _⟩
    · have : lo = hi := by omega
      subst this
      exact ⟨_, NFA.Lab.start _ _⟩
    · omega
  pinj := by
    intro s s' b b' t ⟨buf, lo, hi, h⟩ _ he _
    obtain ⟨rfl, _⟩ := nfa0_lab h
    obtain ⟨e1, e2, _, _⟩ := he
    rw [nfa0_ft2] at e1
    exact absurd e1.symm e2

theorem nfa0_mat (pats : Array ByteArray) : Mat nfa0 pats 0 where
  own := by
    intro s buf lo hi h i
    obtain ⟨rfl, _⟩ := nfa0_lab h
    rw [nfa0_st2]
    simp
  srtm := by
    intro s
    rcases nfa0_cases s with rfl | rfl | rfl | rfl | h
    · rw [nfa0_st0]; simp
    · rw [nfa0_st1]; simp
    · rw [nfa0_st2]; simp
    · rw [nfa0_st3]; simp
    · rw [nfa0_get s h]; simp
  mt0 := by rw [nfa0_st0]
  mt3 := by rw [nfa0_st3]

/-- The automaton after the walk allocates a state (of depth `dep`) for byte `b` of `prev`. -/
def stepNfa (nfa : NFA) (dep prev : Nat) (b : UInt8) : NFA :=
  ((nfa.allocState dep).1).addTransition prev b (nfa.allocState dep).2

/-- Its states: the new state at the end, the transition inserted in `prev`. -/
def stepStates (nfa : NFA) (dep prev : Nat) (b : UInt8) : Array State :=
  Array.modify (nfa.states.push { fail := nfa.special.startUnanchoredId, depth := dep }) prev
    (fun s => { s with sparse := insertTransition s.sparse b nfa.states.size })

theorem stepNfa_eq (nfa : NFA) (dep prev : Nat) (b : UInt8) (hp : prev < nfa.states.size)
    (hd : nfa.states[prev]!.dense = 0) :
    stepNfa nfa dep prev b = { nfa with states := stepStates nfa dep prev b } := by
  have hd' : (nfa.states.push { fail := nfa.special.startUnanchoredId, depth := dep : State })[prev]!.dense = 0 := by
    rw [arr_get!_push, ite_pos' hp]; exact hd
  simp [stepNfa, stepStates, NFA.allocState, NFA.addTransition, hd']

theorem stepStates_size (nfa : NFA) (dep prev : Nat) (b : UInt8) :
    (stepStates nfa dep prev b).size = nfa.states.size + 1 := by
  simp [stepStates]

theorem stepStates_get (nfa : NFA) (dep prev : Nat) (b : UInt8) (hp : prev < nfa.states.size) (j : Nat) :
    (stepStates nfa dep prev b)[j]! =
      if prev = j then { nfa.states[prev]! with sparse := insertTransition nfa.states[prev]!.sparse b nfa.states.size }
      else if j = nfa.states.size then { fail := nfa.special.startUnanchoredId, depth := dep }
      else nfa.states[j]! := by
  unfold stepStates
  rw [arr_get!_modify]
  have hp' : prev < (nfa.states.push { fail := nfa.special.startUnanchoredId, depth := dep : State }).size := by
    simp; omega
  by_cases hpj : prev = j
  · subst hpj
    rw [ite_pos' ⟨rfl, hp'⟩, ite_pos' rfl, arr_get!_push, ite_pos' hp]
  · rw [ite_neg' (fun h => hpj h.1), ite_neg' hpj, arr_get!_push]
    by_cases hj : j < nfa.states.size
    · rw [ite_pos' hj, ite_neg' (by omega)]
    · rw [ite_neg' hj]
      by_cases hje : j = nfa.states.size
      · rw [ite_pos' hje, ite_pos' hje]
      · rw [ite_neg' hje, ite_neg' hje, getElem!_neg nfa.states j hj]

theorem contains_add (s : Leangrep.RegexAutomata.Util.Alphabet.ByteSet) (a c : UInt8) :
    (s.add a).contains c = (s.contains c || decide (a = c)) := by
  rw [contains_eq, contains_eq, testBit_add]
  have : decide (a.toNat = c.toNat) = decide (a = c) := by
    by_cases h : a = c
    · simp [h]
    · have : a.toNat ≠ c.toNat := fun e => h (UInt8.toNat_inj.mp e)
      simp [h, this]
  rw [this]

theorem inSet_mono {bs : ByteClassSet} {c : UInt8} (b : UInt8) (h : InSet bs c) :
    InSet (bs.setRange b b) c := by
  obtain ⟨h1, h2⟩ := h
  have key : ∀ x, bs.set.contains x = true → (bs.setRange b b).set.contains x = true := by
    intro x hx
    unfold ByteClassSet.setRange
    simp only
    rw [contains_add]
    split
    · rw [contains_add]; simp [hx]
    · simp [hx]
  exact ⟨key _ h1, fun h => key _ (h2 h)⟩

theorem inSet_setRange (bs : ByteClassSet) (b : UInt8) : InSet (bs.setRange b b) b := by
  constructor
  · unfold ByteClassSet.setRange
    simp only
    rw [contains_add]; simp
  · intro hb
    unfold ByteClassSet.setRange
    simp only
    have : 0 < b := by
      rw [UInt8.lt_iff_toNat_lt]; simpa using hb
    rw [ite_pos' this, contains_add, contains_add]
    simp

section step
variable {nfa : NFA} {bs : ByteClassSet} {dep prev : Nat} {b : UInt8}

theorem step_special (hp : prev < nfa.states.size) (hd : nfa.states[prev]!.dense = 0) :
    (stepNfa nfa dep prev b).special = nfa.special := by
  rw [stepNfa_eq nfa dep prev b hp hd]

theorem step_dense (hp : prev < nfa.states.size) (hd : nfa.states[prev]!.dense = 0) :
    (stepNfa nfa dep prev b).dense = nfa.dense := by
  rw [stepNfa_eq nfa dep prev b hp hd]

theorem step_size (hp : prev < nfa.states.size) (hd : nfa.states[prev]!.dense = 0) :
    (stepNfa nfa dep prev b).states.size = nfa.states.size + 1 := by
  rw [stepNfa_eq nfa dep prev b hp hd]
  exact stepStates_size nfa dep prev b

theorem step_get (hp : prev < nfa.states.size) (hd : nfa.states[prev]!.dense = 0) (j : Nat) :
    (stepNfa nfa dep prev b).states[j]! =
      if prev = j then { nfa.states[prev]! with sparse := insertTransition nfa.states[prev]!.sparse b nfa.states.size }
      else if j = nfa.states.size then { fail := nfa.special.startUnanchoredId, depth := dep }
      else nfa.states[j]! := by
  rw [stepNfa_eq nfa dep prev b hp hd]
  exact stepStates_get nfa dep prev b hp j

theorem step_dense0 (hsh : Shape nfa bs) (hp : prev < nfa.states.size) (j : Nat) :
    (stepNfa nfa dep prev b).states[j]!.dense = 0 := by
  have hd := hsh.dense0 prev
  rw [step_get hp hd]
  by_cases h1 : prev = j
  · rw [ite_pos' h1]; exact hd
  · rw [ite_neg' h1]
    by_cases h2 : j = nfa.states.size
    · rw [ite_pos' h2]
    · rw [ite_neg' h2]; exact hsh.dense0 j

theorem step_ft (hsh : Shape nfa bs) (hp : prev < nfa.states.size) (s : Nat) (c : UInt8) :
    (stepNfa nfa dep prev b).followTransition s c =
      if s = prev ∧ c = b then nfa.states.size else nfa.followTransition s c := by
  have hd := hsh.dense0 prev
  have e2 : (stepNfa nfa dep prev b).followTransition s c =
      lk c (stepNfa nfa dep prev b).states[s]!.sparse.toList := by
    have h0 := step_dense0 (dep := dep) (b := b) hsh hp s
    simp only [NFA.followTransition, h0, beq_self_eq_true, ↓reduceIte, ftsp_eq_lk, List.drop_zero]
  rw [e2, hsh.ft_eq, step_get hp hd]
  by_cases h1 : prev = s
  · subst h1
    rw [ite_pos' rfl]
    simp only [insTrans_toList0]
    rw [lk_insL (hsh.srt prev) c]
    by_cases hc : c = b
    · simp [hc]
    · simp [hc]
  · rw [ite_neg' h1]
    by_cases h2 : s = nfa.states.size
    · rw [ite_pos' h2]
      have : nfa.states[s]! = ({} : State) := by
        rw [h2]; exact getElem!_neg nfa.states _ (by omega)
      rw [this]
      have h3 : ¬ (s = prev ∧ c = b) := fun h => h1 h.1.symm
      rw [ite_neg' h3]
    · rw [ite_neg' h2]
      have h3 : ¬ (s = prev ∧ c = b) := fun h => h1 h.1.symm
      rw [ite_neg' h3]

theorem Shape.ft_oob {nfa : NFA} {bs : ByteClassSet} (hsh : Shape nfa bs) {s : Nat}
    (hs : nfa.states.size ≤ s) (c : UInt8) : nfa.followTransition s c = FAIL := by
  rw [hsh.ft_eq, getElem!_neg nfa.states s (by omega)]
  rfl

theorem step_lab_of_old (hsh : Shape nfa bs) (hp : prev < nfa.states.size)
    (hft : nfa.followTransition prev b = FAIL) {s : Nat} {buf : ByteArray} {lo hi : Nat}
    (h : nfa.Lab s buf lo hi) : (stepNfa nfa dep prev b).Lab s buf lo hi := by
  have hd := hsh.dense0 prev
  induction h with
  | start buf lo =>
    have := NFA.Lab.start (nfa := stepNfa nfa dep prev b) buf lo
    rw [step_special hp hd] at this; exact this
  | @step s0 t buf lo hi h1 he ih =>
    obtain ⟨e1, e2, e3, e4⟩ := he
    refine NFA.Lab.step ih ⟨?_, e2, e3, ?_⟩
    · rw [step_ft hsh hp]
      have : ¬ (s0 = prev ∧ buf[hi]! = b) := by
        rintro ⟨rfl, hc⟩
        rw [hc, hft] at e1
        exact e2 e1.symm
      rw [ite_neg' this]; exact e1
    · rw [step_special hp hd]; exact e4

theorem step_lab_iff (hsh : Shape nfa bs) (hp : prev < nfa.states.size)
    (hft : nfa.followTransition prev b = FAIL) {s : Nat} {buf : ByteArray} {lo hi : Nat} :
    (stepNfa nfa dep prev b).Lab s buf lo hi ↔
      nfa.Lab s buf lo hi ∨
        (s = nfa.states.size ∧ ∃ hi', hi = hi' + 1 ∧ nfa.Lab prev buf lo hi' ∧ buf[hi']! = b) := by
  have hd := hsh.dense0 prev
  have h4 := hsh.size4
  constructor
  · intro h
    induction h with
    | start buf lo =>
      rw [step_special hp hd]; exact Or.inl (NFA.Lab.start _ _)
    | @step s0 t buf lo hi h1 he ih =>
      obtain ⟨e1, e2, e3, e4⟩ := he
      rw [step_ft hsh hp] at e1
      rw [step_special hp hd] at e4
      rcases ih with ih | ⟨hs0, _⟩
      · by_cases hc : s0 = prev ∧ buf[hi]! = b
        · rw [ite_pos' hc] at e1
          right
          refine ⟨e1.symm, hi, rfl, ?_, hc.2⟩
          rw [← hc.1]; exact ih
        · rw [ite_neg' hc] at e1
          left
          exact NFA.Lab.step ih ⟨e1, e2, e3, e4⟩
      · exfalso
        have h3 : ¬ (s0 = prev ∧ buf[hi]! = b) := fun h => by rw [h.1] at hs0; omega
        rw [ite_neg' h3, hs0, hsh.ft_oob (Nat.le_refl _)] at e1
        exact e2 e1.symm
  · rintro (h | ⟨rfl, hi', rfl, h2, hb⟩)
    · exact step_lab_of_old hsh hp hft h
    · refine NFA.Lab.step (step_lab_of_old hsh hp hft h2) ⟨?_, ?_, ?_, ?_⟩
      · rw [step_ft hsh hp, hb, ite_pos' ⟨rfl, rfl⟩]
      · unfold FAIL; omega
      · unfold DEAD; omega
      · rw [step_special hp hd, hsh.uid]; omega

end step

section step2
variable {nfa : NFA} {bs : ByteClassSet} {dep prev : Nat} {b : UInt8}

theorem step_shape (hsh : Shape nfa bs) (hp : prev < nfa.states.size) (hpr : prev = 2 ∨ 4 ≤ prev) :
    Shape (stepNfa nfa dep prev b) (bs.setRange b b) := by
  have hd := hsh.dense0 prev
  have h4 := hsh.size4
  have hsz := step_size (dep := dep) (b := b) hp hd
  have hg := step_get (dep := dep) (b := b) hp hd
  constructor
  · rw [step_special hp hd]; exact hsh.uid
  · rw [step_special hp hd]; exact hsh.aid
  · rw [hsz]; omega
  · rw [step_dense hp hd]; exact hsh.dense_arr
  · exact step_dense0 hsh hp
  · intro s
    rw [hg s]
    by_cases h1 : prev = s
    · rw [ite_pos' h1]
      show Srt (insertTransition nfa.states[prev]!.sparse b nfa.states.size).toList
      rw [insTrans_toList0]
      exact insL_srt (hsh.srt prev)
    · rw [ite_neg' h1]
      by_cases h2 : s = nfa.states.size
      · rw [ite_pos' h2]; simp [Srt]
      · rw [ite_neg' h2]; exact hsh.srt s
  · rw [hg 0, ite_neg' (by omega), ite_neg' (by omega)]; exact hsh.st0
  · rw [hg 1, ite_neg' (by omega), ite_neg' (by omega)]; exact hsh.st1
  · rw [hg 3, ite_neg' (by omega), ite_neg' (by omega)]; exact hsh.st3
  · intro c
    rw [hg 2]
    by_cases h1 : prev = 2
    · rw [ite_pos' h1]
      show ∃ t ∈ (insertTransition nfa.states[prev]!.sparse b nfa.states.size).toList, t.byte = c
      rw [insTrans_toList0]
      by_cases hc : c = b
      · exact ⟨⟨b, nfa.states.size⟩, mem_insL_new _ _ _, hc.symm⟩
      · obtain ⟨t, ht, htc⟩ := hsh.cov2 c
        rw [← h1] at ht
        exact ⟨t, mem_insL_of_ne ht (by rw [htc]; exact hc), htc⟩
    · rw [ite_neg' h1, ite_neg' (by omega)]; exact hsh.cov2 c
  · intro s hs t ht
    rw [hsz]
    rw [hg s] at ht
    by_cases h1 : prev = s
    · rw [ite_pos' h1] at ht
      change t ∈ (insertTransition nfa.states[prev]!.sparse b nfa.states.size).toList at ht
      rw [insTrans_toList0] at ht
      rcases mem_insL' ht with rfl | ht
      · right; dsimp only; omega
      · rcases hsh.nxt prev (by omega) t ht with h | ⟨h, h'⟩
        · exact Or.inl h
        · right; omega
    · rw [ite_neg' h1] at ht
      by_cases h2 : s = nfa.states.size
      · rw [ite_pos' h2] at ht; simp at ht
      · rw [ite_neg' h2] at ht
        rcases hsh.nxt s hs t ht with h | ⟨h, h'⟩
        · exact Or.inl h
        · right; omega
  · intro s hs hlt
    rw [hsz] at hlt
    rw [hg s]
    by_cases h1 : prev = s
    · rw [ite_pos' h1]
      show nfa.states[prev]!.fail = 2
      exact hsh.failv prev (by omega) hp
    · rw [ite_neg' h1]
      by_cases h2 : s = nfa.states.size
      · rw [ite_pos' h2]; exact hsh.uid
      · rw [ite_neg' h2]; exact hsh.failv s hs (by omega)
  · intro s hs
    rw [hsz] at hs
    rw [hg s, hsz]
    by_cases h1 : prev = s
    · rw [ite_pos' h1]
      show nfa.states[prev]!.fail < nfa.states.size + 1
      have := hsh.fail_lt prev hp; omega
    · rw [ite_neg' h1]
      by_cases h2 : s = nfa.states.size
      · rw [ite_pos' h2]
        show nfa.special.startUnanchoredId < nfa.states.size + 1
        rw [hsh.uid]; omega
      · rw [ite_neg' h2]
        have := hsh.fail_lt s (by omega); omega
  · intro s hs t ht hne
    rw [hg s] at ht
    by_cases h1 : prev = s
    · rw [ite_pos' h1] at ht
      change t ∈ (insertTransition nfa.states[prev]!.sparse b nfa.states.size).toList at ht
      rw [insTrans_toList0] at ht
      rcases mem_insL' ht with rfl | ht
      · exact inSet_setRange bs _
      · exact inSet_mono b (hsh.bset prev (by omega) t ht hne)
    · rw [ite_neg' h1] at ht
      by_cases h2 : s = nfa.states.size
      · rw [ite_pos' h2] at ht; simp at ht
      · rw [ite_neg' h2] at ht
        exact inSet_mono b (hsh.bset s hs t ht hne)

end step2

/-- A state has one label. -/
theorem Lbl.inj {nfa : NFA} {P : ByteArray → Nat → Nat → Prop} (hl : Lbl nfa P) {s : Nat} {buf : ByteArray}
    {lo hi : Nat} (h : nfa.Lab s buf lo hi) {buf' : ByteArray} {lo' hi' : Nat}
    (h' : nfa.Lab s buf' lo' hi') :
    hi - lo = hi' - lo' ∧ ∀ x, x < hi - lo → buf[lo + x]! = buf'[lo' + x]! := by
  induction h generalizing buf' lo' hi' with
  | start buf lo =>
    cases h' with
    | start => exact ⟨by omega, fun x hx => by omega⟩
    | step _ he => exact absurd rfl he.2.2.2
  | @step s0 t buf lo hi h1 he ih =>
    cases h' with
    | start => exact absurd rfl he.2.2.2
    | @step s0' _ buf2 lo2 hi2 h1' he' =>
      have hp := hl.pinj s0 s0' buf[hi]! buf'[hi2]! t ⟨_, _, _, h1⟩ ⟨_, _, _, h1'⟩ he he'
      obtain ⟨rfl, hbb⟩ := hp
      obtain ⟨hlen, hby⟩ := ih h1'
      have hle := h1.le
      have hle' := h1'.le
      refine ⟨by omega, fun x hx => ?_⟩
      by_cases hx' : x < hi - lo
      · exact hby x hx'
      · have : x = hi - lo := by omega
        subst this
        have e1 : lo + (hi - lo) = hi := by omega
        have e2 : lo' + (hi - lo) = hi2 := by omega
        rw [e1, e2]; exact hbb

section step3
variable {nfa : NFA} {bs : ByteClassSet} {pats : Array ByteArray} {n : Nat} {pat : ByteArray}
  {d prev : Nat} {b : UInt8}

theorem step_matches_get (hsh : Shape nfa bs) (hp : prev < nfa.states.size) (j : Nat) :
    (stepNfa nfa d prev b).states[j]!.«matches» =
      if j = nfa.states.size then #[] else nfa.states[j]!.«matches» := by
  rw [step_get hp (hsh.dense0 prev)]
  by_cases h1 : prev = j
  · subst h1
    rw [ite_pos' rfl, ite_neg' (by omega)]
  · rw [ite_neg' h1]
    by_cases h2 : j = nfa.states.size
    · rw [ite_pos' h2, ite_pos' h2]
    · rw [ite_neg' h2, ite_neg' h2]

theorem step_lbl (hsh : Shape nfa bs) (hl : Lbl nfa (Pw pats n pat d)) (hprev : nfa.Lab prev pat 0 d)
    (hb : pat[d]! = b) (hft : nfa.followTransition prev b = FAIL) (hdl : d < pat.size) :
    Lbl (stepNfa nfa d prev b) (Pw pats n pat (d + 1)) := by
  have hp : prev < nfa.states.size := hl.lab_lt _ _ _ _ hprev
  have hd := hsh.dense0 prev
  have hnew : (stepNfa nfa d prev b).Lab nfa.states.size pat 0 (d + 1) :=
    (step_lab_iff hsh hp hft).mpr (Or.inr ⟨rfl, d, rfl, hprev, hb⟩)
  have hpre : ∀ buf lo hi, Pre pat d buf lo hi → Pre pat (d + 1) buf lo hi := by
    intro buf lo hi ⟨h1, h2, h3⟩; exact ⟨by omega, by omega, h3⟩
  -- the strings of the new state
  have hnewP : ∀ buf lo hi', hi' + 1 - lo = d + 1 → nfa.Lab prev buf lo hi' → buf[hi']! = b →
      Pre pat (d + 1) buf lo (hi' + 1) := by
    intro buf lo hi' hlen h2 hbuf
    obtain ⟨hl1, hl2⟩ := hl.inj h2 hprev
    have hle := h2.le
    refine ⟨by omega, by omega, fun x hx => ?_⟩
    by_cases hx' : x < d
    · have := hl2 x (by omega); simpa using this
    · have hxd : x = d := by omega
      have e : lo + x = hi' := by omega
      rw [e, hbuf, ← hb, hxd]
  constructor
  · intro s buf lo hi h
    rw [step_size hp hd]
    rcases (step_lab_iff hsh hp hft).mp h with h | ⟨rfl, _⟩
    · have := hl.lab_lt _ _ _ _ h; omega
    · omega
  · intro s buf lo hi h
    rcases (step_lab_iff hsh hp hft).mp h with h | ⟨rfl, hi', rfl, h2, hbuf⟩
    · rcases hl.lab_P _ _ _ _ h with h | h
      · exact Or.inl h
      · exact Or.inr (hpre _ _ _ h)
    · have hle := h2.le
      obtain ⟨hl1, _⟩ := hl.inj h2 hprev
      exact Or.inr (hnewP buf lo hi' (by omega) h2 hbuf)
  · intro buf lo hi hle hP
    by_cases hold : Pw pats n pat d buf lo hi
    · obtain ⟨s, hs⟩ := hl.cmpl buf lo hi hle hold
      exact ⟨s, step_lab_of_old hsh hp hft hs⟩
    · rcases hP with h | ⟨h1, h2, h3⟩
      · exact absurd (Or.inl h) hold
      · by_cases hlen : hi - lo ≤ d
        · exact absurd (Or.inr ⟨by omega, hlen, h3⟩) hold
        · have e : hi = lo + (d + 1 - 0) := by omega
          have := hnew.transfer buf lo (fun x hx => by simpa using h3 x (by omega))
          rw [← e] at this
          exact ⟨_, this⟩
  · intro s s' c c' t ⟨buf1, lo1, hi1, h1⟩ ⟨buf2, lo2, hi2, h2⟩ he he'
    have hgen : ∀ (s c : Nat) , True := fun _ _ => trivial
    -- classify each edge
    have cls : ∀ (s : Nat) (c : UInt8) (buf : ByteArray) (lo hi : Nat),
        (stepNfa nfa d prev b).Lab s buf lo hi → (stepNfa nfa d prev b).Edge s c t →
        (s = prev ∧ c = b ∧ t = nfa.states.size) ∨
          (nfa.Edge s c t ∧ ∃ buf lo hi, nfa.Lab s buf lo hi) := by
      intro s c buf lo hi hs he
      obtain ⟨e1, e2, e3, e4⟩ := he
      rw [step_ft hsh hp] at e1
      rw [step_special hp hd] at e4
      by_cases hc : s = prev ∧ c = b
      · rw [ite_pos' hc] at e1
        exact Or.inl ⟨hc.1, hc.2, e1.symm⟩
      · rw [ite_neg' hc] at e1
        right
        rcases (step_lab_iff hsh hp hft).mp hs with hs | ⟨rfl, _⟩
        · exact ⟨⟨e1, e2, e3, e4⟩, _, _, _, hs⟩
        · rw [hsh.ft_oob (Nat.le_refl _)] at e1
          exact absurd e1.symm e2
    have hlt : ∀ (s : Nat) (c : UInt8), (∃ buf lo hi, nfa.Lab s buf lo hi) → nfa.Edge s c t → t < nfa.states.size := by
      intro s c ⟨buf, lo, hi, hs⟩ ⟨e1, e2, _, _⟩
      have hs2 : 2 ≤ s := by rcases hsh.lab_cases hs with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      rcases hsh.ft_ge4 hs2 c with h | ⟨_, h⟩
      · exact absurd (e1.symm.trans h) e2
      · rw [e1] at h; exact h
    rcases cls s c buf1 lo1 hi1 h1 he with ⟨rfl, rfl, ht⟩ | ⟨he1, hs1⟩ <;>
      rcases cls s' c' buf2 lo2 hi2 h2 he' with ⟨rfl, rfl, ht'⟩ | ⟨he2, hs2⟩
    · exact ⟨rfl, rfl⟩
    · have := hlt _ _ hs2 he2; omega
    · have := hlt _ _ hs1 he1; omega
    · exact hl.pinj s s' c c' t hs1 hs2 he1 he2

theorem step_mat (hsh : Shape nfa bs) (hl : Lbl nfa (Pw pats n pat d)) (hm : Mat nfa pats n)
    (hprev : nfa.Lab prev pat 0 d) (hb : pat[d]! = b) (hft : nfa.followTransition prev b = FAIL)
    (hdl : d < pat.size) (hnot : ¬ InTn pats n pat 0 (d + 1)) :
    Mat (stepNfa nfa d prev b) pats n := by
  have hp : prev < nfa.states.size := hl.lab_lt _ _ _ _ hprev
  have hd := hsh.dense0 prev
  have hmg := step_matches_get (d := d) (b := b) hsh hp
  have h4 := hsh.size4
  constructor
  · intro s buf lo hi h i
    rcases (step_lab_iff hsh hp hft).mp h with h | ⟨rfl, hi', rfl, h2, hbuf⟩
    · have hs := hl.lab_lt _ _ _ _ h
      rw [hmg, ite_neg' (by omega)]
      exact hm.own s buf lo hi h i
    · rw [hmg, ite_pos' rfl]
      simp only [List.not_mem_nil, false_iff]
      rintro ⟨hin, his, hlive, hsize, hbytes⟩
      apply hnot
      obtain ⟨hl1, hl2⟩ := hl.inj h2 hprev
      have hle := h2.le
      refine ⟨i, hin, his, hlive, by omega, fun x hx => ?_⟩
      have e1 := hbytes x (by omega)
      by_cases hx' : x < d
      · have := hl2 x (by omega)
        simp only [Nat.zero_add] at this ⊢
        rw [← e1, ← this]
      · have : x = d := by omega
        subst this
        have e : lo + x = hi' := by omega
        rw [e] at e1
        simp only [Nat.zero_add]
        rw [← e1, hbuf, hb]
  · intro s
    rw [hmg]
    by_cases h : s = nfa.states.size
    · rw [ite_pos' h]; simp
    · rw [ite_neg' h]; exact hm.srtm s
  · rw [hmg, ite_neg' (by omega)]; exact hm.mt0
  · rw [hmg, ite_neg' (by omega)]; exact hm.mt3

end step3

theorem Lbl.of_iff {nfa : NFA} {P P' : ByteArray → Nat → Nat → Prop} (hl : Lbl nfa P)
    (h : ∀ buf lo hi, lo ≤ hi → (P buf lo hi ↔ P' buf lo hi)) : Lbl nfa P' where
  lab_lt := hl.lab_lt
  lab_P := fun s buf lo hi hs => (h buf lo hi hs.le).mp (hl.lab_P s buf lo hi hs)
  cmpl := fun buf lo hi hle hp => hl.cmpl buf lo hi hle ((h buf lo hi hle).mpr hp)
  pinj := hl.pinj

theorem Shape.setRange {nfa : NFA} {bs : ByteClassSet} (hsh : Shape nfa bs) (b : UInt8) :
    Shape nfa (bs.setRange b b) :=
  { hsh with bset := fun s hs t ht hne => inSet_mono b (hsh.bset s hs t ht hne) }

theorem Lbl.of_fields {nfa nfa' : NFA} {P : ByteArray → Nat → Nat → Prop} (hl : Lbl nfa P)
    (hs : nfa'.states = nfa.states) (hd : nfa'.dense = nfa.dense) (hsp : nfa'.special = nfa.special)
    (hc : nfa'.byteClasses = nfa.byteClasses) : Lbl nfa' P := by
  have hft : ∀ s b, nfa'.followTransition s b = nfa.followTransition s b := by
    intro s b; simp [NFA.followTransition, hs, hd, hc]
  have hst : nfa'.special.startUnanchoredId = nfa.special.startUnanchoredId := by rw [hsp]
  have hE : ∀ s c t, nfa'.Edge s c t ↔ nfa.Edge s c t := by
    intro s c t; unfold NFA.Edge; rw [hft, hst]
  have hLab : ∀ s buf lo hi, nfa'.Lab s buf lo hi ↔ nfa.Lab s buf lo hi := by
    intro s buf lo hi
    constructor
    · intro h
      induction h with
      | start => rw [hst]; exact NFA.Lab.start _ _
      | step _ he ih => exact NFA.Lab.step ih ((hE _ _ _).mp he)
    · intro h
      exact h.congr hft hst
  exact
    { lab_lt := fun s buf lo hi h => by rw [hs]; exact hl.lab_lt s buf lo hi ((hLab _ _ _ _).mp h)
      lab_P := fun s buf lo hi h => hl.lab_P s buf lo hi ((hLab _ _ _ _).mp h)
      cmpl := fun buf lo hi hle hp => by
        obtain ⟨s, h⟩ := hl.cmpl buf lo hi hle hp
        exact ⟨s, (hLab _ _ _ _).mpr h⟩
      pinj := fun s s' b b' t ⟨b1, l1, h1, hh1⟩ ⟨b2, l2, h2, hh2⟩ he he' =>
        hl.pinj s s' b b' t ⟨b1, l1, h1, (hLab _ _ _ _).mp hh1⟩ ⟨b2, l2, h2, (hLab _ _ _ _).mp hh2⟩
          ((hE _ _ _).mp he) ((hE _ _ _).mp he') }

theorem Mat.of_fields {nfa nfa' : NFA} {pats : Array ByteArray} {n : Nat} (hm : Mat nfa pats n)
    (hs : nfa'.states = nfa.states) (hd : nfa'.dense = nfa.dense)
    (hsp : nfa'.special = nfa.special) (hc : nfa'.byteClasses = nfa.byteClasses) : Mat nfa' pats n := by
  have hft : ∀ s b, nfa'.followTransition s b = nfa.followTransition s b := by
    intro s b; simp [NFA.followTransition, hs, hd, hc]
  have hst : nfa'.special.startUnanchoredId = nfa.special.startUnanchoredId := by rw [hsp]
  have hLab : ∀ s buf lo hi, nfa'.Lab s buf lo hi ↔ nfa.Lab s buf lo hi := by
    intro s buf lo hi
    constructor
    · intro h
      induction h with
      | start => rw [hst]; exact NFA.Lab.start _ _
      | step _ he ih =>
        refine NFA.Lab.step ih ?_
        obtain ⟨e1, e2, e3, e4⟩ := he
        exact ⟨by rw [← hft]; exact e1, e2, e3, by rw [← hst]; exact e4⟩
    · intro h
      exact h.congr hft hst
  refine ⟨fun s buf lo hi h i => ?_, fun s => ?_, ?_, ?_⟩
  · rw [hs]; exact hm.own s buf lo hi ((hLab _ _ _ _).mp h) i
  · rw [hs]; exact hm.srtm s
  · rw [hs]; exact hm.mt0
  · rw [hs]; exact hm.mt3

section
variable {nfa : NFA} {bs : ByteClassSet} {pats : Array ByteArray} {n : Nat} {pat : ByteArray}
  {d prev : Nat} {b : UInt8}

theorem step_fields (hp : prev < nfa.states.size) (hd : nfa.states[prev]!.dense = 0) :
    (stepNfa nfa d prev b).patternLens = nfa.patternLens ∧
    (stepNfa nfa d prev b).maxPatternLen = nfa.maxPatternLen ∧
    (stepNfa nfa d prev b).byteClasses = nfa.byteClasses := by
  rw [stepNfa_eq nfa d prev b hp hd]
  exact ⟨rfl, rfl, rfl⟩

/-- A string that has no state with the transition missing is not in the trie. -/
theorem not_inTn_of_ft_fail (hl : Lbl nfa (Pw pats n pat d)) (hprev : nfa.Lab prev pat 0 d)
    (hft : nfa.followTransition prev pat[d]! = FAIL) : ¬ InTn pats n pat 0 (d + 1) := by
  intro h
  obtain ⟨s, hs⟩ := hl.cmpl pat 0 (d + 1) (by omega) (Or.inl (Or.inr h))
  obtain ⟨s0, hs0, he⟩ := hs.inv_step (by omega)
  have := hs0.det hprev
  subst this
  exact he.2.1 (he.1.symm.trans hft)

end

/-- No live earlier needle shorter than `d` is a prefix of `pat`. -/
def NMB (pats : Array ByteArray) (n : Nat) (pat : ByteArray) (d : Nat) : Prop :=
  ∀ i, i < n → Live pats i → pats[i]!.size < d → ¬ Occurs pats[i]! pat 0 pat.size

/-- What the walk of one needle leaves. -/
structure WalkPost (pats : Array ByteArray) (n : Nat) (pat : ByteArray) (nfa nfa' : NFA)
    (bs' : ByteClassSet) (r : Option Nat) : Prop where
  shape : Shape nfa' bs'
  mat : Mat nfa' pats n
  pl : nfa'.patternLens = nfa.patternLens
  mx : nfa'.maxPatternLen = nfa.maxPatternLen
  sp : nfa'.special = nfa.special
  dn : nfa'.dense = nfa.dense
  bc : nfa'.byteClasses = nfa.byteClasses
  res : (r = none ∧ Lbl nfa' (Pn pats n) ∧ ¬ Live pats n) ∨
    (∃ p, r = some p ∧ Lbl nfa' (Pw pats n pat pat.size) ∧ nfa'.Lab p pat 0 pat.size ∧
      NMB pats n pat pat.size)

theorem isMatch_iff (s : State) : s.isMatch = true ↔ s.«matches» ≠ #[] := by
  simp [State.isMatch]

section walk
variable {pats : Array ByteArray} {n : Nat} {pat : ByteArray}

theorem pre_of_match {nfa : NFA} {prev depth : Nat}
    (hm : Mat nfa pats n) (hlab : nfa.Lab prev pat 0 depth)
    (hmatch : nfa.states[prev]!.isMatch = true) :
    ∃ i, i < n ∧ i < pats.size ∧ Live pats i ∧ pats[i]!.size = depth ∧
      ∀ x, x < depth → pat[x]! = pats[i]![x]! := by
  have hne := (isMatch_iff _).mp hmatch
  have : ∃ i, i ∈ nfa.states[prev]!.«matches».toList := by
    cases hms : nfa.states[prev]!.«matches» with
    | mk l =>
      cases l with
      | nil => exact absurd (by rw [hms]) hne
      | cons a l => exact ⟨a, by simp⟩
  obtain ⟨i, hi⟩ := this
  obtain ⟨h1, h2, h3, h4, h5⟩ := (hm.own prev pat 0 depth hlab i).mp hi
  exact ⟨i, h1, h2, h3, by omega, fun x hx => by simpa using h5 x (by omega)⟩

theorem nmb_succ {nfa : NFA} {prev depth : Nat} (hm : Mat nfa pats n) (hlab : nfa.Lab prev pat 0 depth)
    (hn : n < pats.size) (hmt : nfa.states[prev]!.isMatch = false) (hnmb : NMB pats n pat depth) : NMB pats n pat (depth + 1) := by
  intro i hi hlive hsz hocc
  by_cases hlt : pats[i]!.size < depth
  · exact hnmb i hi hlive hlt hocc
  · have hs : pats[i]!.size = depth := by omega
    have hmem : i ∈ nfa.states[prev]!.«matches».toList := by
      refine (hm.own prev pat 0 depth hlab i).mpr ⟨hi, by omega, hlive, by omega, fun x hx => ?_⟩
      have := hocc.2 x (by omega)
      simpa using this
    have hne : nfa.states[prev]!.«matches» ≠ #[] := by
      intro h; rw [h] at hmem; simp at hmem
    exact absurd ((isMatch_iff _).mpr hne) (by rw [hmt]; simp)

theorem walk (hpat : pat = pats[n]!) (hn : n < pats.size) :
    ∀ (k depth : Nat) (nfa : NFA) (bs : ByteClassSet) (prev : Nat), pat.size - depth = k →
      depth ≤ pat.size → Shape nfa bs → Lbl nfa (Pw pats n pat depth) → Mat nfa pats n →
      nfa.Lab prev pat 0 depth → NMB pats n pat depth →
      ∀ nfa' bs' r, buildTrieGo pat nfa bs depth prev = (nfa', bs', r) →
        WalkPost pats n pat nfa nfa' bs' r := by
  intro k
  induction k with
  | zero =>
    intro depth nfa bs prev hk hd hsh hl hm hlab hnmb nfa' bs' r heq
    have hds : depth = pat.size := by omega
    rw [buildTrieGo] at heq
    have hnl : ¬ depth < pat.size := by omega
    simp only [hnl, ↓reduceDIte, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    subst hds
    exact ⟨hsh, hm, rfl, rfl, rfl, rfl, rfl, Or.inr ⟨prev, rfl, hl, hlab, hnmb⟩⟩
  | succ k ih =>
    intro depth nfa bs prev hk hd hsh hl hm hlab hnmb nfa' bs' r heq
    have hdl : depth < pat.size := by omega
    have hp : prev < nfa.states.size := hl.lab_lt _ _ _ _ hlab
    have hpr : prev = 2 ∨ 4 ≤ prev := by
      rcases hsh.lab_cases hlab with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    have hb : pat[depth]! = pat[depth] := getElem!_pos pat depth hdl
    rw [buildTrieGo] at heq
    simp only [hdl, ↓reduceDIte] at heq
    by_cases hmt : nfa.states[prev]!.isMatch = true
    · simp only [hmt, ↓reduceIte, Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      obtain ⟨i, hi1, hi2, hi3, hi4, hi5⟩ := pre_of_match hm hlab hmt
      have hnl : ¬ Live pats n := by
        intro hlive
        refine hlive i hi1 (by rw [← hpat]; omega) ⟨by rw [← hpat]; omega, fun x hx => ?_⟩
        have := hi5 x (by omega)
        rw [← hpat]; simpa using this
      refine ⟨hsh, hm, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨rfl, ?_, hnl⟩⟩
      refine hl.of_iff (fun buf lo hi hle => ⟨fun h => ?_, fun h => Or.inl h⟩)
      rcases h with h | ⟨h1, h2, h3⟩
      · exact h
      · refine Or.inr ⟨i, hi1, hi2, hi3, by omega, fun x hx => ?_⟩
        rw [h3 x hx]; exact hi5 x (by omega)
    · have hmt' : nfa.states[prev]!.isMatch = false := by simpa using hmt
      simp only [hmt', Bool.false_eq_true, ↓reduceIte] at heq
      have hnmb' := nmb_succ hm hlab hn hmt' hnmb
      by_cases hnf : nfa.followTransition prev pat[depth] = FAIL
      · have hne : (nfa.followTransition prev pat[depth] != FAIL) = false := by simp [hnf]
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at heq
        change buildTrieGo pat (stepNfa nfa depth prev pat[depth]) (bs.setRange pat[depth] pat[depth])
          (depth + 1) nfa.states.size = _ at heq
        have hnf' : nfa.followTransition prev pat[depth]! = FAIL := by rw [hb]; exact hnf
        have hsh2 := step_shape (dep := depth) (b := pat[depth]) hsh hp hpr
        have hl2 := step_lbl hsh hl hlab hb hnf hdl
        have hm2 := step_mat hsh hl hm hlab hb hnf hdl (not_inTn_of_ft_fail hl hlab hnf')
        have hlab2 : (stepNfa nfa depth prev pat[depth]).Lab nfa.states.size pat 0 (depth + 1) :=
          (step_lab_iff hsh hp hnf).mpr (Or.inr ⟨rfl, depth, rfl, hlab, hb⟩)
        have hd0 := hsh.dense0 prev
        have hnmb2 : NMB pats n pat (depth + 1) := hnmb'
        obtain ⟨f1, f2, f3⟩ := step_fields (d := depth) (b := pat[depth]) hp hd0
        have post := ih (depth + 1) _ _ _ (by omega) (by omega) hsh2 hl2 hm2 hlab2 hnmb2 nfa' bs' r heq
        exact ⟨post.shape, post.mat, post.pl.trans f1, post.mx.trans f2,
          post.sp.trans (step_special hp hd0), post.dn.trans (step_dense hp hd0), post.bc.trans f3, post.res⟩
      · have hne : (nfa.followTransition prev pat[depth] != FAIL) = true := by simpa using hnf
        simp only [hne, ↓reduceIte] at heq
        have hedge := hsh.edge (by omega) hnf
        have hlab2 : nfa.Lab (nfa.followTransition prev pat[depth]) pat 0 (depth + 1) :=
          NFA.Lab.step hlab (by rw [hb]; exact hedge)
        have hl2 : Lbl nfa (Pw pats n pat (depth + 1)) := by
          refine hl.of_iff (fun buf lo hi hle => ⟨fun h => ?_, fun h => ?_⟩)
          · rcases h with h | ⟨h1, h2, h3⟩
            · exact Or.inl h
            · exact Or.inr ⟨by omega, by omega, h3⟩
          · rcases h with h | ⟨h1, h2, h3⟩
            · exact Or.inl h
            · by_cases hlen : hi - lo ≤ depth
              · exact Or.inr ⟨hd, hlen, h3⟩
              · rcases hl.lab_P _ _ _ _ hlab2 with h' | ⟨h1', h2', _⟩
                · rcases h' with h' | ⟨i, hi1, hi2, hi3, hi4, hi5⟩
                  · omega
                  · refine Or.inl (Or.inr ⟨i, hi1, hi2, hi3, by omega, fun x hx => ?_⟩)
                    rw [h3 x hx]; simpa using hi5 x (by omega)
                · omega
        have post := ih (depth + 1) _ _ _ (by omega) (by omega) (hsh.setRange pat[depth]) hl2 hm hlab2
          hnmb' nfa' bs' r heq
        exact post

end walk

/-- One needle of `buildTrie`. -/
def buildStep (patterns : Array ByteArray) : NFA × ByteClassSet → Nat → NFA × ByteClassSet :=
  fun (nfa, byteset) pid =>
    let pat := patterns[pid]!
    let nfa := { nfa with
      maxPatternLen := max nfa.maxPatternLen pat.size
      patternLens := nfa.patternLens.push pat.size }
    match buildTrieGo pat nfa byteset 0 nfa.special.startUnanchoredId with
    | (nfa, byteset, none) => (nfa, byteset)
    | (nfa, byteset, some prev) => (nfa.addMatch prev pid, byteset)

theorem buildTrie_eq (nfa : NFA) (patterns : Array ByteArray) :
    buildTrie nfa patterns = (List.range patterns.size).foldl (buildStep patterns) (nfa, ByteClassSet.empty) := rfl

/-- What the build keeps after `k` needles. -/
structure FInv (pats : Array ByteArray) (k : Nat) (nfa : NFA) (bs : ByteClassSet) : Prop where
  shape : Shape nfa bs
  lbl : Lbl nfa (Pn pats k)
  mat : Mat nfa pats k
  plsz : nfa.patternLens.size = k
  pl : ∀ i, i < k → nfa.patternLens[i]! = pats[i]!.size
  mx : ∀ i, i < k → pats[i]!.size ≤ nfa.maxPatternLen

theorem nfa0_finv (pats : Array ByteArray) : FInv pats 0 nfa0 ByteClassSet.empty :=
  ⟨nfa0_shape, nfa0_lbl pats, nfa0_mat pats, rfl, fun i h => by omega, fun i h => by omega⟩

theorem Mat.succ_of_not_live {nfa : NFA} {pats : Array ByteArray} {k : Nat} (hm : Mat nfa pats k)
    (hnl : ¬ Live pats k) : Mat nfa pats (k + 1) := by
  refine ⟨fun s buf lo hi h i => ?_, hm.srtm, hm.mt0, hm.mt3⟩
  rw [hm.own s buf lo hi h i]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  · rintro ⟨h1, h2, h3, h4⟩
    by_cases hik : i = k
    · subst hik; exact absurd h3 hnl
    · exact ⟨by omega, h2, h3, h4⟩

theorem live_of_nmb {pats : Array ByteArray} {k : Nat} (hk : k < pats.size)
    (h : NMB pats k pats[k]! pats[k]!.size) : Live pats k := by
  intro j hj hsz hocc
  obtain ⟨i', hle, hlive, ho, hs⟩ := live_witness pats pats[k]! 0 pats[k]!.size j (by omega) hocc
  exact h i' (by omega) hlive (by omega) ho

theorem Shape.of_fields {nfa nfa' : NFA} {bs : ByteClassSet} (h : Shape nfa bs)
    (hs : nfa'.states = nfa.states) (hd : nfa'.dense = nfa.dense) (hsp : nfa'.special = nfa.special) :
    Shape nfa' bs where
  uid := by rw [hsp]; exact h.uid
  aid := by rw [hsp]; exact h.aid
  size4 := by rw [hs]; exact h.size4
  dense_arr := by rw [hd]; exact h.dense_arr
  dense0 := by intro s; rw [hs]; exact h.dense0 s
  srt := by intro s; rw [hs]; exact h.srt s
  st0 := by rw [hs]; exact h.st0
  st1 := by rw [hs]; exact h.st1
  st3 := by rw [hs]; exact h.st3
  cov2 := by intro b; rw [hs]; exact h.cov2 b
  nxt := by intro s h2 t ht; rw [hs] at ht ⊢; exact h.nxt s h2 t ht
  failv := by intro s h2 h3; rw [hs] at h3 ⊢; exact h.failv s h2 h3
  fail_lt := by intro s h2; rw [hs] at h2 ⊢; exact h.fail_lt s h2
  bset := by intro s h2 t ht hne; rw [hs] at ht; exact h.bset s h2 t ht hne

theorem Lbl.of_ft {nfa nfa' : NFA} {P : ByteArray → Nat → Nat → Prop} (hl : Lbl nfa P)
    (hft : ∀ s b, nfa'.followTransition s b = nfa.followTransition s b)
    (hsp : nfa'.special = nfa.special) (hsz : nfa'.states.size = nfa.states.size) : Lbl nfa' P := by
  have hst : nfa'.special.startUnanchoredId = nfa.special.startUnanchoredId := by rw [hsp]
  have hE : ∀ s c t, nfa'.Edge s c t ↔ nfa.Edge s c t := by
    intro s c t; unfold NFA.Edge; rw [hft, hst]
  have hLab : ∀ s buf lo hi, nfa'.Lab s buf lo hi ↔ nfa.Lab s buf lo hi := by
    intro s buf lo hi
    constructor
    · intro h
      induction h with
      | start => rw [hst]; exact NFA.Lab.start _ _
      | step _ he ih => exact NFA.Lab.step ih ((hE _ _ _).mp he)
    · intro h
      exact h.congr hft hst
  exact
    { lab_lt := fun s buf lo hi h => by rw [hsz]; exact hl.lab_lt s buf lo hi ((hLab _ _ _ _).mp h)
      lab_P := fun s buf lo hi h => hl.lab_P s buf lo hi ((hLab _ _ _ _).mp h)
      cmpl := fun buf lo hi hle hp => by
        obtain ⟨s, h⟩ := hl.cmpl buf lo hi hle hp
        exact ⟨s, (hLab _ _ _ _).mpr h⟩
      pinj := fun s s' b b' t ⟨b1, l1, h1, hh1⟩ ⟨b2, l2, h2, hh2⟩ he he' =>
        hl.pinj s s' b b' t ⟨b1, l1, h1, (hLab _ _ _ _).mp hh1⟩ ⟨b2, l2, h2, (hLab _ _ _ _).mp hh2⟩
          ((hE _ _ _).mp he) ((hE _ _ _).mp he') }

theorem Lab_iff_of_ft {nfa nfa' : NFA}
    (hft : ∀ s b, nfa'.followTransition s b = nfa.followTransition s b)
    (hsp : nfa'.special = nfa.special) (s : Nat) (buf : ByteArray) (lo hi : Nat) :
    nfa'.Lab s buf lo hi ↔ nfa.Lab s buf lo hi := by
  have hst : nfa'.special.startUnanchoredId = nfa.special.startUnanchoredId := by rw [hsp]
  constructor
  · intro h
    induction h with
    | start => rw [hst]; exact NFA.Lab.start _ _
    | step _ he ih =>
      refine NFA.Lab.step ih ?_
      obtain ⟨e1, e2, e3, e4⟩ := he
      exact ⟨by rw [← hft]; exact e1, e2, e3, by rw [← hst]; exact e4⟩
  · intro h
    exact h.congr hft hst

/-! `addMatch` -/

theorem addMatch_get (nfa : NFA) (p k j : Nat) :
    (nfa.addMatch p k).states[j]! =
      if p = j ∧ p < nfa.states.size then
        { nfa.states[p]! with «matches» := nfa.states[p]!.«matches».push k }
      else nfa.states[j]! := by
  unfold NFA.addMatch
  exact arr_get!_modify nfa.states p _ j

theorem addMatch_proj (nfa : NFA) (p k j : Nat) :
    (nfa.addMatch p k).states[j]!.sparse = nfa.states[j]!.sparse ∧
    (nfa.addMatch p k).states[j]!.dense = nfa.states[j]!.dense ∧
    (nfa.addMatch p k).states[j]!.fail = nfa.states[j]!.fail := by
  rw [addMatch_get]
  by_cases h : p = j ∧ p < nfa.states.size
  · rw [ite_pos' h, ← h.1]; exact ⟨rfl, rfl, rfl⟩
  · rw [ite_neg' h]; exact ⟨rfl, rfl, rfl⟩

theorem addMatch_size (nfa : NFA) (p k : Nat) : (nfa.addMatch p k).states.size = nfa.states.size := by
  simp [NFA.addMatch]

theorem addMatch_ft (nfa : NFA) (p k s : Nat) (b : UInt8) :
    (nfa.addMatch p k).followTransition s b = nfa.followTransition s b := by
  have h := addMatch_proj nfa p k s
  simp only [NFA.followTransition]
  show (let st := (nfa.addMatch p k).states[s]!; if st.dense == 0 then _ else _) = _
  simp only [h.1, h.2.1]
  rfl

theorem Shape.of_addMatch {nfa : NFA} {bs : ByteClassSet} (h : Shape nfa bs) (p k : Nat) :
    Shape (nfa.addMatch p k) bs where
  uid := h.uid
  aid := h.aid
  size4 := by rw [addMatch_size]; exact h.size4
  dense_arr := h.dense_arr
  dense0 := by intro s; rw [(addMatch_proj nfa p k s).2.1]; exact h.dense0 s
  srt := by intro s; rw [(addMatch_proj nfa p k s).1]; exact h.srt s
  st0 := by rw [(addMatch_proj nfa p k 0).1]; exact h.st0
  st1 := by rw [(addMatch_proj nfa p k 1).1]; exact h.st1
  st3 := by rw [(addMatch_proj nfa p k 3).1]; exact h.st3
  cov2 := by intro b; rw [(addMatch_proj nfa p k 2).1]; exact h.cov2 b
  nxt := by
    intro s h2 t ht
    rw [(addMatch_proj nfa p k s).1] at ht; rw [addMatch_size]; exact h.nxt s h2 t ht
  failv := by
    intro s h2 h3
    rw [addMatch_size] at h3; rw [(addMatch_proj nfa p k s).2.2]; exact h.failv s h2 h3
  fail_lt := by
    intro s h2
    rw [addMatch_size] at h2; rw [(addMatch_proj nfa p k s).2.2, addMatch_size]; exact h.fail_lt s h2
  bset := by
    intro s h2 t ht hne
    rw [(addMatch_proj nfa p k s).1] at ht; exact h.bset s h2 t ht hne

theorem Pn_succ_of_not_live {pats : Array ByteArray} {k : Nat} (hnl : ¬ Live pats k)
    (buf : ByteArray) (lo hi : Nat) : Pn pats (k + 1) buf lo hi ↔ Pn pats k buf lo hi := by
  constructor
  · rintro (h | ⟨i, h1, h2, h3, h4, h5⟩)
    · exact Or.inl h
    · by_cases hik : i = k
      · subst hik; exact absurd h3 hnl
      · exact Or.inr ⟨i, by omega, h2, h3, h4, h5⟩
  · rintro (h | ⟨i, h1, h2, h3, h4, h5⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, by omega, h2, h3, h4, h5⟩

theorem fold_step (pats : Array ByteArray) (hne : ∀ i, i < pats.size → 0 < pats[i]!.size) {k : Nat}
    (hk : k < pats.size) {nfa : NFA} {bs : ByteClassSet} (h : FInv pats k nfa bs) :
    FInv pats (k + 1) (buildStep pats (nfa, bs) k).1 (buildStep pats (nfa, bs) k).2 := by
  have hpat : pats[k]! = pats[k]! := rfl
  -- the automaton with the needle's length recorded
  let nfa₁ : NFA := { nfa with
    maxPatternLen := max nfa.maxPatternLen pats[k]!.size
    patternLens := nfa.patternLens.push pats[k]!.size }
  have e1 : nfa₁.states = nfa.states := rfl
  have e2 : nfa₁.dense = nfa.dense := rfl
  have e3 : nfa₁.special = nfa.special := rfl
  have e4 : nfa₁.byteClasses = nfa.byteClasses := rfl
  have hsh₁ : Shape nfa₁ bs := h.shape.of_fields e1 e2 e3
  have hl₁ : Lbl nfa₁ (Pn pats k) := h.lbl.of_fields e1 e2 e3 e4
  have hm₁ : Mat nfa₁ pats k := h.mat.of_fields e1 e2 e3 e4
  have hl₁' : Lbl nfa₁ (Pw pats k pats[k]! 0) := by
    refine hl₁.of_iff (fun buf lo hi hle => ⟨fun h => Or.inl h, fun h => ?_⟩)
    rcases h with h | ⟨h1, h2, h3⟩
    · exact h
    · exact Or.inl (by omega)
  have hlab₁ : nfa₁.Lab nfa₁.special.startUnanchoredId pats[k]! 0 0 := NFA.Lab.start _ _
  have hnmb₁ : NMB pats k pats[k]! 0 := fun i _ _ hlt => by omega
  have show_eq : buildStep pats (nfa, bs) k =
      match buildTrieGo pats[k]! nfa₁ bs 0 nfa₁.special.startUnanchoredId with
      | (nfa, byteset, none) => (nfa, byteset)
      | (nfa, byteset, some prev) => (nfa.addMatch prev k, byteset) := rfl
  rw [show_eq]
  rcases hres : buildTrieGo pats[k]! nfa₁ bs 0 nfa₁.special.startUnanchoredId with ⟨nfa', bs', r⟩
  have post := walk rfl hk pats[k]!.size 0 nfa₁ bs nfa₁.special.startUnanchoredId (by omega) (by omega) hsh₁ hl₁' hm₁ hlab₁ hnmb₁ nfa' bs' r hres
  have hplsz : nfa'.patternLens.size = k + 1 := by rw [post.pl]; simp [nfa₁, h.plsz]
  have hpl : ∀ i, i < k + 1 → nfa'.patternLens[i]! = pats[i]!.size := by
    intro i hi
    rw [post.pl]
    show (nfa.patternLens.push pats[k]!.size)[i]! = _
    rw [arr_get!_push]
    by_cases hik : i < k
    · rw [ite_pos' (by rw [h.plsz]; exact hik)]; exact h.pl i hik
    · have : i = k := by omega
      subst this
      rw [ite_neg' (by rw [h.plsz]; omega), ite_pos' (by rw [h.plsz])]
  have hmx : ∀ i, i < k + 1 → pats[i]!.size ≤ nfa'.maxPatternLen := by
    intro i hi
    rw [post.mx]
    show pats[i]!.size ≤ max nfa.maxPatternLen pats[k]!.size
    by_cases hik : i < k
    · have := h.mx i hik; omega
    · have : i = k := by omega
      subst this; omega
  rcases post.res with ⟨rfl, hl', hnl⟩ | ⟨p, rfl, hl', hlab', hnmb'⟩
  · -- the needle is not live: the automaton is as it was
    exact ⟨post.shape, hl'.of_iff (fun buf lo hi _ => (Pn_succ_of_not_live hnl buf lo hi).symm),
      post.mat.succ_of_not_live hnl, hplsz, hpl, hmx⟩
  · have hlive : Live pats k := live_of_nmb hk hnmb'
    have hlp : nfa'.states.size > p := hl'.lab_lt _ _ _ _ hlab'
    have hp4 : 4 ≤ p := by
      rcases post.shape.lab_cases hlab' with ⟨_, h2⟩ | ⟨h1, _⟩
      · have := hne k hk; omega
      · exact h1
    have hft : ∀ s b, (nfa'.addMatch p k).followTransition s b = nfa'.followTransition s b :=
      fun s b => addMatch_ft nfa' p k s b
    have hsp : (nfa'.addMatch p k).special = nfa'.special := rfl
    have hsz := addMatch_size nfa' p k
    have hl'' : Lbl (nfa'.addMatch p k) (Pn pats (k + 1)) := by
      have := hl'.of_ft hft hsp hsz
      refine this.of_iff (fun buf lo hi hle => ⟨fun h => ?_, fun h => ?_⟩)
      · rcases h with (h | ⟨i, h1, h2, h3, h4, h5⟩) | ⟨h1, h2, h3⟩
        · exact Or.inl h
        · exact Or.inr ⟨i, by omega, h2, h3, h4, h5⟩
        · exact Or.inr ⟨k, by omega, hk, hlive, h2, h3⟩
      · rcases h with h | ⟨i, h1, h2, h3, h4, h5⟩
        · exact Or.inl (Or.inl h)
        · by_cases hik : i < k
          · exact Or.inl (Or.inr ⟨i, hik, h2, h3, h4, h5⟩)
          · have : i = k := by omega
            subst this
            exact Or.inr ⟨Nat.le_refl _, h4, h5⟩
    have hLab := Lab_iff_of_ft hft hsp
    have hmg : ∀ j, (nfa'.addMatch p k).states[j]!.«matches» =
        if j = p then nfa'.states[p]!.«matches».push k else nfa'.states[j]!.«matches» := by
      intro j
      rw [addMatch_get]
      by_cases hjp : p = j
      · subst hjp
        rw [ite_pos' ⟨rfl, hlp⟩, ite_pos' rfl]
      · rw [ite_neg' (fun h => hjp h.1), ite_neg' (fun h => hjp h.symm)]
    have hmat : Mat (nfa'.addMatch p k) pats (k + 1) := by
      refine ⟨fun s buf lo hi hs i => ?_, fun s => ?_, ?_, ?_⟩
      · have hs' := (hLab s buf lo hi).mp hs
        rw [hmg s]
        by_cases hsp' : s = p
        · subst hsp'
          rw [ite_pos' rfl, Array.toList_push, List.mem_append, List.mem_singleton,
            post.mat.own s buf lo hi hs' i]
          obtain ⟨hl1, hl2⟩ := hl'.inj hs' hlab'
          constructor
          · rintro (⟨h1, h2⟩ | rfl)
            · exact ⟨by omega, h2⟩
            · refine ⟨by omega, hk, hlive, by omega, fun x hx => ?_⟩
              have := hl2 x (by omega)
              simpa using this
          · rintro ⟨h1, h2, h3, h4, h5⟩
            by_cases hik : i < k
            · exact Or.inl ⟨hik, h2, h3, h4, h5⟩
            · exact Or.inr (by omega)
        · rw [ite_neg' hsp', post.mat.own s buf lo hi hs' i]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
          · rintro ⟨h1, h2, h3, h4, h5⟩
            by_cases hik : i < k
            · exact ⟨hik, h2, h3, h4, h5⟩
            · exfalso
              have hik' : i = k := by omega
              subst hik'
              have hle := hs'.le
              have h6 := hs'.transfer pats[i]! 0 (fun x hx => by simpa using (h5 x hx).symm)
              have h7 : 0 + (hi - lo) = pats[i]!.size := by omega
              rw [h7] at h6
              exact hsp' (h6.det hlab')
      · rw [hmg s]
        by_cases hsp' : s = p
        · subst hsp'
          rw [ite_pos' rfl, Array.toList_push, List.pairwise_append]
          refine ⟨post.mat.srtm s, by simp, fun a ha b hb => ?_⟩
          rw [List.mem_singleton] at hb
          have := (post.mat.own s pats[k]! 0 pats[k]!.size hlab' a).mp ha
          rw [hb]; exact this.1
        · rw [ite_neg' hsp']; exact post.mat.srtm s
      · rw [hmg 0, ite_neg' (by omega)]; exact post.mat.mt0
      · rw [hmg 3, ite_neg' (by omega)]; exact post.mat.mt3
    exact ⟨post.shape.of_addMatch p k, hl'', hmat, hplsz, hpl, hmx⟩

theorem buildTrie_inv_aux (pats : Array ByteArray) (hne : ∀ i, i < pats.size → 0 < pats[i]!.size) :
    ∀ k, k ≤ pats.size →
      FInv pats k ((List.range k).foldl (buildStep pats) (nfa0, ByteClassSet.empty)).1
        ((List.range k).foldl (buildStep pats) (nfa0, ByteClassSet.empty)).2 := by
  intro k
  induction k with
  | zero => intro _; exact nfa0_finv pats
  | succ k ih =>
    intro hk
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact fold_step pats hne (by omega) (ih (by omega))

theorem buildTrie_inv (pats : Array ByteArray) (hne : ∀ i, i < pats.size → 0 < pats[i]!.size) :
    FInv pats pats.size (buildTrie nfa0 pats).1 (buildTrie nfa0 pats).2 := by
  rw [buildTrie_eq]
  exact buildTrie_inv_aux pats hne pats.size (Nat.le_refl _)

/-! Point 3: the byte classes -/

/-- Number of members of the set below `k` (but 255). -/
def cnt (s : ByteSet) : Nat → Nat
  | 0 => 0
  | k + 1 => cnt s k + (if k < 255 ∧ s.contains k.toUInt8 = true then 1 else 0)

theorem cnt_le (s : ByteSet) : ∀ k, cnt s k ≤ min k 255
  | 0 => by simp [cnt]
  | k + 1 => by
    have := cnt_le s k
    simp only [cnt]
    split <;> omega

theorem cnt_mono (s : ByteSet) {j k : Nat} (h : j ≤ k) : cnt s j ≤ cnt s k := by
  induction k with
  | zero => have : j = 0 := by omega
            subst this; exact Nat.le_refl _
  | succ k ih =>
    by_cases hj : j ≤ k
    · have := ih hj
      simp only [cnt]; omega
    · have : j = k + 1 := by omega
      subst this; exact Nat.le_refl _

theorem cnt_succ (s : ByteSet) {j : Nat} (hj : j < 255) (hc : s.contains j.toUInt8 = true) :
    cnt s (j + 1) = cnt s j + 1 := by
  simp only [cnt]; rw [ite_pos' ⟨hj, hc⟩]

/-- The loop of `ByteClassSet.byteClasses`, one byte. -/
def bcStep (s : ByteClassSet) (acc : ByteClasses × UInt8) (b : Nat) : ByteClasses × UInt8 :=
  (acc.1.set b.toUInt8 acc.2,
    if (decide (b < 255) && s.set.contains b.toUInt8) = true then acc.2 + 1 else acc.2)

theorem byteClasses_eq (s : ByteClassSet) :
    s.byteClasses = ((List.range' 0 256).foldl (bcStep s) (ByteClasses.empty, 0)).1 :=
  byteClasses_eq_foldl s

theorem empty_classes_size : ByteClasses.empty.classes.size = 256 := by
  simp [ByteClasses.empty, ByteArray.size]

theorem set_classes_size (c : ByteClasses) (b v : UInt8) : (c.set b v).classes.size = c.classes.size := by
  simp [ByteClasses.set]

theorem get_set (c : ByteClasses) (b b' v : UInt8) (hs : c.classes.size = 256) :
    (c.set b v).get b' = if b = b' then v else c.get b' := by
  unfold ByteClasses.set ByteClasses.get
  simp only
  have hb : b.toNat < c.classes.size := by rw [hs]; exact b.toNat_lt
  rw [ByteArray.getElem!_set! _ _ _ _ hb]
  by_cases h : b = b'
  · subst h; simp
  · have : b.toNat ≠ b'.toNat := fun e => h (UInt8.toNat_inj.mp e)
    simp [h, this]

theorem bc_fold (s : ByteClassSet) : ∀ k, k ≤ 256 →
    ((List.range' 0 k).foldl (bcStep s) (ByteClasses.empty, 0)).2 = (cnt s.set k).toUInt8 ∧
    ((List.range' 0 k).foldl (bcStep s) (ByteClasses.empty, 0)).1.classes.size = 256 ∧
    ∀ j, j < k → ((List.range' 0 k).foldl (bcStep s) (ByteClasses.empty, 0)).1.get j.toUInt8 =
      (cnt s.set j).toUInt8 := by
  intro k
  induction k with
  | zero => intro _; exact ⟨rfl, empty_classes_size, fun j hj => by omega⟩
  | succ k ih =>
    intro hk
    obtain ⟨i1, i2, i3⟩ := ih (by omega)
    rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [Nat.zero_add, Nat.one_mul]
    generalize (List.range' 0 k).foldl (bcStep s) (ByteClasses.empty, 0) = acc at i1 i2 i3 ⊢
    refine ⟨?_, ?_, fun j hj => ?_⟩
    · simp only [bcStep, cnt]
      by_cases hc : k < 255 ∧ s.set.contains k.toUInt8 = true
      · have : (decide (k < 255) && s.set.contains k.toUInt8) = true := by simp [hc.1, hc.2]
        rw [ite_pos' this, ite_pos' hc, i1]
        simp
      · have : ¬ (decide (k < 255) && s.set.contains k.toUInt8) = true := by
          intro h; apply hc; simpa using h
        rw [ite_neg' this, ite_neg' hc, i1]; rfl
    · simp only [bcStep]; rw [set_classes_size]; exact i2
    · simp only [bcStep]
      rw [get_set _ _ _ _ i2]
      by_cases hjk : j = k
      · subst hjk
        rw [ite_pos' rfl, i1]
      · have hne : ¬ (k.toUInt8 = j.toUInt8) := by
          intro e
          have := congrArg UInt8.toNat e
          simp only [Nat.toUInt8, UInt8.toNat_ofNat'] at this
          have : k % 256 = k := Nat.mod_eq_of_lt (by omega)
          have : j % 256 = j := Nat.mod_eq_of_lt (by omega)
          omega
        rw [ite_neg' hne]
        exact i3 j (by omega)

theorem bc_get (s : ByteClassSet) (b : UInt8) :
    s.byteClasses.get b = (cnt s.set b.toNat).toUInt8 := by
  rw [byteClasses_eq]
  have := (bc_fold s 256 (Nat.le_refl _)).2.2 b.toNat b.toNat_lt
  rw [Nat.toUInt8_eq, UInt8.ofNat_toNat] at this
  exact this

theorem bc_toNat (s : ByteClassSet) (b : UInt8) : (s.byteClasses.get b).toNat = cnt s.set b.toNat := by
  rw [bc_get]
  have := cnt_le s.set b.toNat
  simp only [Nat.toUInt8, UInt8.toNat_ofNat']
  omega

theorem bc_mono (s : ByteClassSet) {b b' : UInt8} (h : b.toNat ≤ b'.toNat) :
    (s.byteClasses.get b).toNat ≤ (s.byteClasses.get b').toNat := by
  rw [bc_toNat, bc_toNat]; exact cnt_mono _ h

theorem toNat_sub_one (c : UInt8) (h : 0 < c.toNat) : (c - 1).toNat = c.toNat - 1 := by
  rw [UInt8.toNat_sub]
  have := c.toNat_lt
  simp
  omega

/-- A byte whose `setRange` was done is alone in its class. -/
theorem bc_distinct (s : ByteClassSet) {c b : UInt8} (hc : InSet s c) (hb : b ≠ c) :
    s.byteClasses.get b ≠ s.byteClasses.get c := by
  intro e
  have e' : cnt s.set b.toNat = cnt s.set c.toNat := by
    rw [← bc_toNat, ← bc_toNat, e]
  have hbc : b.toNat ≠ c.toNat := fun h => hb (UInt8.toNat_inj.mp h)
  rcases Nat.lt_or_gt_of_ne hbc with hlt | hgt
  · -- b < c: the member `c - 1` lies at or after `b`
    have hc0 : 0 < c.toNat := by omega
    have hm := hc.2 hc0
    have hsub := toNat_sub_one c hc0
    have h1 : cnt s.set c.toNat = cnt s.set (c.toNat - 1) + 1 := by
      have hmem : s.set.contains (c.toNat - 1).toUInt8 = true := by
        have : (c.toNat - 1).toUInt8 = c - 1 := by
          apply UInt8.toNat_inj.mp
          simp only [Nat.toUInt8, UInt8.toNat_ofNat']
          rw [hsub]; have := c.toNat_lt; omega
        rw [this]; exact hm
      have e2 : c.toNat = (c.toNat - 1) + 1 := by omega
      have := cnt_succ s.set (j := c.toNat - 1) (by have := c.toNat_lt; omega) hmem
      rw [← e2] at this
      exact this
    have h2 := cnt_mono s.set (show b.toNat ≤ c.toNat - 1 by omega)
    omega
  · -- c < b: `c` itself is a member
    have hc255 : c.toNat < 255 := by have := b.toNat_lt; omega
    have h1 : cnt s.set (c.toNat + 1) = cnt s.set c.toNat + 1 := by
      apply cnt_succ s.set hc255
      have : c.toNat.toUInt8 = c := UInt8.ofNat_toNat
      rw [this]; exact hc.1
    have h2 := cnt_mono s.set (show c.toNat + 1 ≤ b.toNat by omega)
    omega

/-! Point 4: the last three functions -/

/-- `addUnanchoredStartStateLoop`'s map on the root's transitions. -/
def loopMap (uid : Nat) (sp : Array Transition) : Array Transition :=
  sp.map fun t => if t.next == FAIL then { t with next := uid } else t

theorem sas_get (nfa : NFA) (hu : nfa.special.startUnanchoredId = 2) (ha : nfa.special.startAnchoredId = 3)
    (hm2 : nfa.states[2]!.«matches» = #[]) (hsz : 3 < nfa.states.size) (j : Nat) :
    (setAnchoredStartState nfa).states[j]! =
      if j = 3 then { nfa.states[3]! with sparse := nfa.states[2]!.sparse, fail := DEAD }
      else nfa.states[j]! := by
  unfold setAnchoredStartState NFA.copyMatches NFA.setFail
  simp only [hu, ha]
  have e : ({ nfa with states := nfa.states.modify 3 fun s => { s with sparse := nfa.states[2]!.sparse } } : NFA).states[2]!.«matches» = #[] := by
    simp only [arr_get!_modify]
    rw [ite_neg' (by omega)]; exact hm2
  simp only [e, Array.isEmpty_empty, ↓reduceIte]
  simp only [arr_get!_modify, Array.size_modify]
  by_cases hj : j = 3
  · subst hj
    simp [hsz]
  · have : ¬ (3 = j) := fun h => hj h.symm
    simp [hj, this]

theorem loop_get (nfa : NFA) (hu : nfa.special.startUnanchoredId = 2) (hsz : 2 < nfa.states.size) (j : Nat) :
    (addUnanchoredStartStateLoop nfa).states[j]! =
      if j = 2 then { nfa.states[2]! with sparse := loopMap 2 nfa.states[2]!.sparse }
      else nfa.states[j]! := by
  unfold addUnanchoredStartStateLoop
  simp only [hu, arr_get!_modify]
  by_cases hj : j = 2
  · subst hj
    simp [hsz, loopMap]
  · have : ¬ (2 = j) := fun h => hj h.symm
    simp [hj, this]

theorem loopMap_toList (uid : Nat) (sp : Array Transition) :
    (loopMap uid sp).toList = sp.toList.map fun t => if t.next == FAIL then { t with next := uid } else t := by
  simp [loopMap]

theorem loopMap_byte (uid : Nat) (t : Transition) :
    ((fun t : Transition => if t.next == FAIL then { t with next := uid } else t) t).byte = t.byte := by
  by_cases h : t.next == FAIL <;> simp [h]

theorem loopMap_srt {uid : Nat} {sp : Array Transition} (h : Srt sp.toList) : Srt (loopMap uid sp).toList := by
  unfold Srt at h ⊢
  rw [loopMap_toList, List.map_map]
  have : ((fun t : Transition => t.byte) ∘ fun t : Transition => if t.next == FAIL then { t with next := uid } else t)
      = fun t => t.byte := by
    funext t; exact loopMap_byte uid t
  rw [this]; exact h

theorem mem_loopMap {uid : Nat} {sp : Array Transition} {t : Transition} (h : t ∈ (loopMap uid sp).toList) :
    ∃ t0 ∈ sp.toList, t.byte = t0.byte ∧ (t.next = t0.next ∨ (t0.next = FAIL ∧ t.next = uid)) := by
  rw [loopMap_toList] at h
  obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp h
  refine ⟨t0, ht0, loopMap_byte uid t0, ?_⟩
  by_cases hf : t0.next == FAIL
  · right; refine ⟨by simpa using hf, ?_⟩; simp [hf]
  · left; simp [hf]

theorem lk_loopMap {uid : Nat} {sp : Array Transition} (hs : Srt sp.toList)
    (hcov : ∀ b, ∃ t ∈ sp.toList, t.byte = b) (b : UInt8) :
    lk b (loopMap uid sp).toList = if lk b sp.toList = FAIL then uid else lk b sp.toList := by
  obtain ⟨t, ht, hb⟩ := hcov b
  have hl := lk_mem hs ht
  rw [hb] at hl
  have hmem : (if t.next == FAIL then { t with next := uid } else t) ∈ (loopMap uid sp).toList := by
    rw [loopMap_toList]; exact List.mem_map_of_mem ht
  have := lk_mem (loopMap_srt (uid := uid) hs) hmem
  rw [loopMap_byte, hb] at this
  rw [this, hl]
  by_cases hf : t.next = FAIL <;> simp [hf]

theorem loopMap_cov {uid : Nat} {sp : Array Transition} (hcov : ∀ b, ∃ t ∈ sp.toList, t.byte = b) :
    ∀ b, ∃ t ∈ (loopMap uid sp).toList, t.byte = b := by
  intro b
  obtain ⟨t, ht, hb⟩ := hcov b
  refine ⟨(if t.next == FAIL then { t with next := uid } else t), ?_, by rw [loopMap_byte, hb]⟩
  rw [loopMap_toList]; exact List.mem_map_of_mem ht

/-- The first three of the last four functions. -/
def stg (p : NFA × ByteClassSet) : NFA :=
  addUnanchoredStartStateLoop (setAnchoredStartState { p.1 with byteClasses := p.2.byteClasses })

theorem trie_eq' (pats : Array ByteArray) :
    NFA.trie pats = densify (stg (buildTrie nfa0 pats)) := rfl

/-- A class holds one byte or none of the bytes of the transitions. -/
theorem cls_eq_of_bset {bs : ByteClassSet} {sp : List Transition} (hs : Srt sp)
    (hb : ∀ t ∈ sp, t.next ≠ FAIL → InSet bs t.byte) {b b' : UInt8}
    (h : bs.byteClasses.get b = bs.byteClasses.get b') : lk b sp = lk b' sp := by
  by_cases hbb : b = b'
  · rw [hbb]
  · have hf : ∀ c c', c ≠ c' → bs.byteClasses.get c = bs.byteClasses.get c' → lk c sp = FAIL := by
      intro c c' hcc hcls
      rcases lk_cases hs c with ⟨t, ht, htb, hl⟩ | ⟨_, hl⟩
      · refine Classical.byContradiction (fun hne => ?_)
        rw [hl] at hne
        have hin := hb t ht hne
        rw [htb] at hin
        exact bc_distinct bs hin hcc.symm hcls.symm
      · exact hl
    rw [hf b b' hbb h, hf b' b (Ne.symm hbb) h.symm]

theorem Shape.mt2 {nfa : NFA} {bs : ByteClassSet} {pats : Array ByteArray} {n : Nat}
    (hsh : Shape nfa bs) (hm : Mat nfa pats n) (hne : ∀ i, i < pats.size → 0 < pats[i]!.size) : nfa.states[2]!.«matches» = #[] := by
  have hl0 : nfa.Lab 2 ByteArray.empty 0 0 := by
    have := NFA.Lab.start (nfa := nfa) ByteArray.empty 0
    rwa [hsh.uid] at this
  have key : ∀ i, i ∉ nfa.states[2]!.«matches».toList := by
    intro i hi
    obtain ⟨_, h2, _, h4, _⟩ := (hm.own 2 _ 0 0 hl0 i).mp hi
    have := hne i h2
    omega
  cases hms : nfa.states[2]!.«matches» with
  | mk l =>
    cases l with
    | nil => rfl
    | cons a l => exact absurd (by rw [hms]; simp) (key a)

theorem sas_fields (nfa : NFA) :
    (setAnchoredStartState nfa).special = nfa.special ∧ (setAnchoredStartState nfa).dense = nfa.dense ∧
    (setAnchoredStartState nfa).byteClasses = nfa.byteClasses ∧
    (setAnchoredStartState nfa).states.size = nfa.states.size := by
  unfold setAnchoredStartState NFA.copyMatches NFA.setFail
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> split <;> simp

theorem stg_get {B : NFA} {bsB : ByteClassSet} (hsh : Shape B bsB)
    (hm2 : B.states[2]!.«matches» = #[]) (j : Nat) :
    (stg (B, bsB)).states[j]! =
      if j = 2 then { B.states[2]! with sparse := loopMap 2 B.states[2]!.sparse }
      else if j = 3 then { B.states[3]! with sparse := B.states[2]!.sparse, fail := DEAD }
      else B.states[j]! := by
  have hsz3 : 3 < B.states.size := by have := hsh.size4; omega
  have hu1 : ({ B with byteClasses := bsB.byteClasses } : NFA).special.startUnanchoredId = 2 := hsh.uid
  have ha1 : ({ B with byteClasses := bsB.byteClasses } : NFA).special.startAnchoredId = 3 := hsh.aid
  have hg2 := sas_get { B with byteClasses := bsB.byteClasses } hu1 ha1 hm2 hsz3
  obtain ⟨f1, f2, f3, f4⟩ := sas_fields { B with byteClasses := bsB.byteClasses }
  unfold stg
  rw [loop_get _ (by rw [f1]; exact hsh.uid) (by rw [f4]; simp; omega) j, hg2 2]
  by_cases hj2 : j = 2
  · subst hj2; simp
  · rw [ite_neg' hj2, hg2 j]
    simp [hj2]

/-- What `densify` starts from. -/
structure S3 (pats : Array ByteArray) (B : NFA) (bsB : ByteClassSet) (N : NFA) : Prop where
  special : N.special = B.special
  dense_arr : N.dense = #[DEAD]
  bc : N.byteClasses = bsB.byteClasses
  size : N.states.size = B.states.size
  dense0 : ∀ j : Nat, N.states[j]!.dense = 0
  srt : ∀ j : Nat, Srt N.states[j]!.sparse.toList
  st0 : N.states[0]!.sparse = fullSp 0
  root_ne : ∀ b, lk b N.states[2]!.sparse.toList ≠ FAIL
  root_val : ∀ b, lk b N.states[2]!.sparse.toList = 2 ∨
    (4 ≤ lk b N.states[2]!.sparse.toList ∧ lk b N.states[2]!.sparse.toList < N.states.size)
  nxt4 : ∀ s : Nat, 4 ≤ s → ∀ t ∈ N.states[s]!.sparse.toList,
    t.next = FAIL ∨ (4 ≤ t.next ∧ t.next < N.states.size)
  nlt : ∀ (s : Nat) (t : Transition), t ∈ N.states[s]!.sparse.toList → t.next < N.states.size
  cls : ∀ (s : Nat) (b b' : UInt8), N.byteClasses.get b = N.byteClasses.get b' →
    lk b N.states[s]!.sparse.toList = lk b' N.states[s]!.sparse.toList
  failv : ∀ s : Nat, 4 ≤ s → s < N.states.size → N.states[s]!.fail = 2
  fail_lt : ∀ s : Nat, s < N.states.size → N.states[s]!.fail < N.states.size
  lab : ∀ s buf lo hi, N.Lab s buf lo hi ↔ B.Lab s buf lo hi
  mat : Mat N pats pats.size

theorem stg_s3 (pats : Array ByteArray) (hne : ∀ i, i < pats.size → 0 < pats[i]!.size)
    {B : NFA} {bsB : ByteClassSet} (hF : FInv pats pats.size B bsB) : S3 pats B bsB (stg (B, bsB)) := by
  have hsh := hF.shape
  have hm2 := hsh.mt2 hF.mat hne
  have hg := stg_get hsh hm2
  have h4 := hsh.size4
  obtain ⟨f1, f2, f3, f4⟩ := sas_fields ({ B with byteClasses := bsB.byteClasses } : NFA)
  have hspec : (stg (B, bsB)).special = B.special := by unfold stg; exact f1
  have hsize : (stg (B, bsB)).states.size = B.states.size := by
    unfold stg; simp only [addUnanchoredStartStateLoop, Array.size_modify, f4]
  -- projections
  have hsp : ∀ j : Nat, (stg (B, bsB)).states[j]!.sparse =
      if j = 2 then loopMap 2 B.states[2]!.sparse else if j = 3 then B.states[2]!.sparse else B.states[j]!.sparse := by
    intro j; rw [hg j]; by_cases h2 : j = 2
    · simp [h2]
    · by_cases h3 : j = 3 <;> simp [h2, h3]
  have hother : ∀ j : Nat, (stg (B, bsB)).states[j]!.dense = B.states[j]!.dense ∧
      (stg (B, bsB)).states[j]!.«matches» = B.states[j]!.«matches» ∧
      (stg (B, bsB)).states[j]!.fail = if j = 3 then DEAD else B.states[j]!.fail := by
    intro j; rw [hg j]; by_cases h2 : j = 2
    · simp [h2]
    · by_cases h3 : j = 3 <;> simp [h2, h3]
  have hdense0 : ∀ j : Nat, (stg (B, bsB)).states[j]!.dense = 0 := by
    intro j; rw [(hother j).1]; exact hsh.dense0 j
  have hsrt : ∀ j : Nat, Srt (stg (B, bsB)).states[j]!.sparse.toList := by
    intro j; rw [hsp j]
    by_cases h2 : j = 2
    · rw [ite_pos' h2]; exact loopMap_srt (hsh.srt 2)
    · rw [ite_neg' h2]
      by_cases h3 : j = 3
      · rw [ite_pos' h3]; exact hsh.srt 2
      · rw [ite_neg' h3]; exact hsh.srt j
  have hroot : ∀ b : UInt8, lk b (stg (B, bsB)).states[2]!.sparse.toList =
      if lk b B.states[2]!.sparse.toList = FAIL then 2 else lk b B.states[2]!.sparse.toList := by
    intro b
    rw [hsp 2, ite_pos' rfl]
    exact lk_loopMap (hsh.srt 2) hsh.cov2 b
  have hbc : (stg (B, bsB)).byteClasses = bsB.byteClasses := by unfold stg; exact f3
  have hold : ∀ s : Nat, 2 ≤ s → ∀ t ∈ B.states[s]!.sparse.toList, t.next < B.states.size := by
    intro s hs t ht
    rcases hsh.nxt s hs t ht with h | ⟨_, h⟩
    · rw [h]; unfold FAIL; omega
    · exact h
  have hftN : ∀ (s : Nat) (c : UInt8), (stg (B, bsB)).followTransition s c =
      lk c (stg (B, bsB)).states[s]!.sparse.toList := by
    intro s c
    simp only [NFA.followTransition, hdense0 s, beq_self_eq_true, ↓reduceIte, ftsp_eq_lk, List.drop_zero]
  have hsp4 : ∀ s : Nat, 4 ≤ s → (stg (B, bsB)).states[s]!.sparse = B.states[s]!.sparse := by
    intro s hs; rw [hsp s, ite_neg' (by omega), ite_neg' (by omega)]
  have edgeN : ∀ (s : Nat) (c : UInt8) (t : Nat), (s = 2 ∨ 4 ≤ s) →
      ((stg (B, bsB)).Edge s c t ↔ B.Edge s c t) := by
    intro s c t hs
    unfold NFA.Edge
    rw [hspec]
    rcases hs with rfl | hs
    · rw [hftN, hroot, hsh.ft_eq]
      by_cases hf : lk c B.states[2]!.sparse.toList = FAIL
      · rw [ite_pos' hf, hsh.uid]
        constructor
        · rintro ⟨h1, _, _, h4⟩; exact absurd h1.symm h4
        · rintro ⟨h1, h2, _⟩; exact absurd (h1.symm.trans hf) h2
      · rw [ite_neg' hf]
    · rw [hftN, hsp4 s hs, hsh.ft_eq]
  have hlab : ∀ (s : Nat) (buf : ByteArray) (lo hi : Nat),
      (stg (B, bsB)).Lab s buf lo hi ↔ B.Lab s buf lo hi := by
    intro s buf lo hi
    constructor
    · intro h
      induction h with
      | start => rw [hspec]; exact NFA.Lab.start _ _
      | step h1 he ih =>
        refine NFA.Lab.step ih ((edgeN _ _ _ ?_).mp he)
        rcases hsh.lab_cases ih with ⟨h, _⟩ | ⟨h, _⟩
        · exact Or.inl h
        · exact Or.inr h
    · intro h
      induction h with
      | start => rw [← hspec]; exact NFA.Lab.start _ _
      | step h1 he ih =>
        refine NFA.Lab.step ih ((edgeN _ _ _ ?_).mpr he)
        rcases hsh.lab_cases h1 with ⟨h, _⟩ | ⟨h, _⟩
        · exact Or.inl h
        · exact Or.inr h
  refine ⟨hspec, ?_, hbc, hsize, hdense0, hsrt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hlab, ?_⟩
  · unfold stg; exact f2.trans hsh.dense_arr
  · rw [hsp 0, ite_neg' (by omega), ite_neg' (by omega)]; exact hsh.st0
  · intro b
    rw [hroot b]
    by_cases h : lk b B.states[2]!.sparse.toList = FAIL
    · rw [ite_pos' h]; unfold FAIL; omega
    · rw [ite_neg' h]; exact h
  · intro b
    rw [hroot b, hsize]
    by_cases h : lk b B.states[2]!.sparse.toList = FAIL
    · rw [ite_pos' h]; exact Or.inl rfl
    · rw [ite_neg' h]
      right
      rcases lk_cases (hsh.srt 2) b with ⟨t, ht, _, hl⟩ | ⟨_, hl⟩
      · rw [hl]
        rcases hsh.nxt 2 (by omega) t ht with h' | h'
        · rw [hl] at h; exact absurd h' h
        · exact h'
      · exact absurd hl h
  · intro s hs t ht
    rw [hsp4 s hs] at ht; rw [hsize]
    exact hsh.nxt s (by omega) t ht
  · intro s t ht
    rw [hsize]
    rw [hsp s] at ht
    by_cases h2 : s = 2
    · rw [ite_pos' h2] at ht
      obtain ⟨t0, ht0, _, hn⟩ := mem_loopMap ht
      rcases hn with hn | ⟨_, hn⟩
      · rw [hn]; exact hold 2 (by omega) t0 ht0
      · rw [hn]; omega
    · rw [ite_neg' h2] at ht
      by_cases h3 : s = 3
      · rw [ite_pos' h3] at ht; exact hold 2 (by omega) t ht
      · rw [ite_neg' h3] at ht
        by_cases h0 : s = 0
        · subst h0
          rw [hsh.st0] at ht
          rw [fullSp_next 0 t ht]; omega
        · by_cases h1 : s = 1
          · subst h1
            rw [hsh.st1] at ht; simp at ht
          · exact hold s (by omega) t ht
  · intro s b b' h
    rw [hbc] at h
    have hB2 : lk b B.states[2]!.sparse.toList = lk b' B.states[2]!.sparse.toList :=
      cls_eq_of_bset (hsh.srt 2) (hsh.bset 2 (by omega)) h
    by_cases h2 : s = 2
    · subst h2; rw [hroot b, hroot b', hB2]
    · rw [hsp s, ite_neg' h2]
      by_cases h3 : s = 3
      · rw [ite_pos' h3]; exact hB2
      · rw [ite_neg' h3]
        by_cases h0 : s = 0
        · subst h0; rw [hsh.st0, lk_fullSp, lk_fullSp]
        · by_cases h1 : s = 1
          · subst h1; rw [hsh.st1]; rfl
          · exact cls_eq_of_bset (hsh.srt s) (hsh.bset s (by omega)) h
  · intro s hs hlt
    rw [hsize] at hlt
    rw [(hother s).2.2, ite_neg' (by omega)]
    exact hsh.failv s hs hlt
  · intro s hs
    rw [hsize] at hs ⊢
    rw [(hother s).2.2]
    by_cases h3 : s = 3
    · rw [ite_pos' h3]; unfold DEAD; omega
    · rw [ite_neg' h3]; exact hsh.fail_lt s hs
  · refine ⟨fun s buf lo hi h i => ?_, fun s => ?_, ?_, ?_⟩
    · rw [(hother s).2.1]; exact hF.mat.own s buf lo hi ((hlab _ _ _ _).mp h) i
    · rw [(hother s).2.1]; exact hF.mat.srtm s
    · rw [(hother 0).2.1]; exact hF.mat.mt0
    · rw [(hother 3).2.1]; exact hF.mat.mt3

theorem foldl_set_size (l : List Transition) (f : Transition → Nat) (init : Array Nat) :
    (l.foldl (fun row t => row.set! (f t) t.next) init).size = init.size := by
  induction l generalizing init with
  | nil => rfl
  | cons t l ih => simp only [List.foldl_cons]; rw [ih]; simp

theorem foldl_set_miss (l : List Transition) (f : Transition → Nat) (init : Array Nat) (p : Nat)
    (hmiss : ∀ t ∈ l, f t ≠ p) :
    (l.foldl (fun row t => row.set! (f t) t.next) init)[p]! = init[p]! := by
  induction l generalizing init with
  | nil => rfl
  | cons t l ih =>
    simp only [List.foldl_cons]
    rw [ih _ (fun t' ht' => hmiss t' (List.mem_cons_of_mem _ ht')), arr_get!_set!]
    have := hmiss t (List.mem_cons_self ..)
    rw [ite_neg' (fun h => this h.1)]

theorem foldl_set_hit (l : List Transition) (f : Transition → Nat) (init : Array Nat) (p v : Nat)
    (hb : ∀ t ∈ l, f t < init.size) (hv : ∀ t ∈ l, f t = p → t.next = v)
    (hex : ∃ t ∈ l, f t = p) :
    (l.foldl (fun row t => row.set! (f t) t.next) init)[p]! = v := by
  induction l generalizing init with
  | nil => obtain ⟨t, ht, _⟩ := hex; cases ht
  | cons t l ih =>
    simp only [List.foldl_cons]
    have hb' : ∀ t' ∈ l, f t' < (init.set! (f t) t.next).size := by
      intro t' ht'; rw [Array.size_set!]; exact hb t' (List.mem_cons_of_mem _ ht')
    by_cases hex' : ∃ t' ∈ l, f t' = p
    · exact ih _ hb' (fun t' ht' => hv t' (List.mem_cons_of_mem _ ht')) hex'
    · obtain ⟨t', ht', hfp⟩ := hex
      rcases List.mem_cons.mp ht' with rfl | ht''
      · have hmiss : ∀ t'' ∈ l, f t'' ≠ p := fun t'' h h2 => hex' ⟨t'', h, h2⟩
        rw [foldl_set_miss l f _ p hmiss, arr_get!_set!]
        have hlt := hb t' (List.mem_cons_self ..)
        rw [ite_pos' ⟨hfp, hlt⟩]
        exact hv t' (List.mem_cons_self ..) hfp
      · exact absurd ⟨t', ht'', hfp⟩ hex'

theorem foldl_set_cases (l : List Transition) (f : Transition → Nat) (init : Array Nat) (p : Nat) :
    (l.foldl (fun row t => row.set! (f t) t.next) init)[p]! = init[p]! ∨
      ∃ t ∈ l, (l.foldl (fun row t => row.set! (f t) t.next) init)[p]! = t.next := by
  induction l generalizing init with
  | nil => exact Or.inl rfl
  | cons t l ih =>
    simp only [List.foldl_cons]
    rcases ih (init.set! (f t) t.next) with h | ⟨t', ht', h⟩
    · rw [h, arr_get!_set!]
      by_cases hc : f t = p ∧ f t < init.size
      · rw [ite_pos' hc]; exact Or.inr ⟨t, List.mem_cons_self .., rfl⟩
      · rw [ite_neg' hc]; exact Or.inl rfl
    · exact Or.inr ⟨t', List.mem_cons_of_mem _ ht', h⟩

/-- `densify`'s loop, one state. -/
def densStep (nfa : NFA) (sid : Nat) : NFA :=
  if sid == DEAD || sid == FAIL then nfa
  else if nfa.states[sid]!.depth ≥ denseDepth then nfa
  else
    let (nfa, dense) := nfa.allocDenseState
    let sparse := nfa.states[sid]!.sparse
    let classes := nfa.byteClasses
    let nfa := { nfa with states := nfa.states.modify sid fun s => { s with dense } }
    { nfa with dense := sparse.foldl (init := nfa.dense) fun row t =>
        row.set! (dense + (classes.get t.byte).toNat) t.next }

theorem densify_eq (nfa : NFA) : densify nfa = (List.range nfa.states.size).foldl densStep nfa := rfl

/-- What `densify` needs of the automaton it starts from. -/
structure DH (N : NFA) : Prop where
  dense_arr : N.dense = #[DEAD]
  dense0 : ∀ j : Nat, N.states[j]!.dense = 0
  srt : ∀ j : Nat, Srt N.states[j]!.sparse.toList
  cls : ∀ (s : Nat) (b b' : UInt8), N.byteClasses.get b = N.byteClasses.get b' →
    lk b N.states[s]!.sparse.toList = lk b' N.states[s]!.sparse.toList
  nlt : ∀ (s : Nat) (t : Transition), t ∈ N.states[s]!.sparse.toList → t.next < N.states.size
  mono : ∀ b : UInt8, (N.byteClasses.get b).toNat < alphabetLen N.byteClasses
  size4 : 4 ≤ N.states.size

/-- The loop's invariant. -/
structure DI (N D : NFA) : Prop where
  size : D.states.size = N.states.size
  special : D.special = N.special
  bc : D.byteClasses = N.byteClasses
  pl : D.patternLens = N.patternLens
  mx : D.maxPatternLen = N.maxPatternLen
  proj : ∀ j : Nat, D.states[j]!.sparse = N.states[j]!.sparse ∧
    D.states[j]!.«matches» = N.states[j]!.«matches» ∧ D.states[j]!.fail = N.states[j]!.fail ∧
    D.states[j]!.depth = N.states[j]!.depth
  dsz : 1 ≤ D.dense.size
  dlt : ∀ i, i < D.dense.size → D.dense[i]! < N.states.size
  row : ∀ j : Nat, D.states[j]!.dense = 0 ∨
    (1 ≤ D.states[j]!.dense ∧ D.states[j]!.dense + alphabetLen D.byteClasses ≤ D.dense.size ∧
      ∀ b : UInt8, D.dense[D.states[j]!.dense + (D.byteClasses.get b).toNat]! = lk b N.states[j]!.sparse.toList)

theorem DI.base {N : NFA} (h : DH N) : DI N N where
  size := rfl
  special := rfl
  bc := rfl
  pl := rfl
  mx := rfl
  proj := fun j => ⟨rfl, rfl, rfl, rfl⟩
  dsz := by rw [h.dense_arr]; simp
  dlt := by
    intro i hi
    rw [h.dense_arr] at hi ⊢
    have : i = 0 := by simpa using hi
    subst this
    have := h.size4
    simp [DEAD]; omega
  row := fun j => Or.inl (h.dense0 j)

/-- The result of `densStep` on a state that gets a row. -/
def densE (D : NFA) (sid : Nat) : NFA :=
  { D with
    states := D.states.modify sid (fun s => { s with dense := D.dense.size })
    dense := D.states[sid]!.sparse.toList.foldl
      (fun row t => row.set! (D.dense.size + (D.byteClasses.get t.byte).toNat) t.next)
      (D.dense ++ Array.replicate (alphabetLen D.byteClasses) FAIL) }

theorem densStep_eq (D : NFA) (sid : Nat) (h1 : ¬ (sid == DEAD || sid == FAIL) = true)
    (h2 : ¬ D.states[sid]!.depth ≥ denseDepth) : densStep D sid = densE D sid := by
  unfold densStep
  rw [ite_neg' h1, ite_neg' h2]
  simp only [NFA.allocDenseState, densE, ← Array.foldl_toList]

theorem DI.step {N D : NFA} (hN : DH N) (hD : DI N D) {sid : Nat} (hsid : sid < N.states.size) :
    DI N (densStep D sid) := by
  by_cases h1 : (sid == DEAD || sid == FAIL) = true
  · unfold densStep; rw [ite_pos' h1]; exact hD
  by_cases h2 : D.states[sid]!.depth ≥ denseDepth
  · unfold densStep; rw [ite_neg' h1, ite_pos' h2]; exact hD
  rw [densStep_eq D sid h1 h2]
  have hsidD : sid < D.states.size := by rw [hD.size]; exact hsid
  have hmono : ∀ b : UInt8, (D.byteClasses.get b).toNat < alphabetLen D.byteClasses := by
    rw [hD.bc]; exact hN.mono
  have hstate : ∀ j : Nat, (densE D sid).states[j]! =
      if sid = j then { D.states[sid]! with dense := D.dense.size } else D.states[j]! := by
    intro j
    unfold densE
    show (D.states.modify sid (fun s => { s with dense := D.dense.size }))[j]! = _
    rw [arr_get!_modify]
    by_cases hj : sid = j
    · rw [ite_pos' ⟨hj, hsidD⟩, ite_pos' hj]
    · rw [ite_neg' (fun h => hj h.1), ite_neg' hj]
  have hsp : D.states[sid]!.sparse = N.states[sid]!.sparse := (hD.proj sid).1
  have hdense : (densE D sid).dense =
      N.states[sid]!.sparse.toList.foldl
        (fun row t => row.set! (D.dense.size + (D.byteClasses.get t.byte).toNat) t.next)
        (D.dense ++ Array.replicate (alphabetLen D.byteClasses) FAIL) := by
    unfold densE; simp only; rw [hsp]
  have hsz' : (densE D sid).dense.size = D.dense.size + alphabetLen D.byteClasses := by
    rw [hdense, foldl_set_size]; simp
  have hinitsz : (D.dense ++ Array.replicate (alphabetLen D.byteClasses) FAIL).size
      = D.dense.size + alphabetLen D.byteClasses := by simp
  have hd1 := hD.dsz
  -- entries below the old size are untouched
  have hold : ∀ i, i < D.dense.size → (densE D sid).dense[i]! = D.dense[i]! := by
    intro i hi
    rw [hdense, foldl_set_miss _ _ _ i (fun t _ => by omega), arr_get!_append_replicate, ite_pos' hi]
  refine ⟨?_, hD.special, hD.bc, hD.pl, hD.mx, ?_, ?_, ?_, ?_⟩
  · unfold densE; simp [hD.size]
  · intro j
    rw [hstate j]
    by_cases hj : sid = j
    · rw [ite_pos' hj, ← hj]; exact hD.proj sid
    · rw [ite_neg' hj]; exact hD.proj j
  · rw [hsz']; omega
  · intro i hi
    rw [hsz'] at hi
    by_cases hlt : i < D.dense.size
    · rw [hold i hlt]; exact hD.dlt i hlt
    · rw [hdense]
      rcases foldl_set_cases N.states[sid]!.sparse.toList
          (fun t => D.dense.size + (D.byteClasses.get t.byte).toNat)
          (D.dense ++ Array.replicate (alphabetLen D.byteClasses) FAIL) i with h | ⟨t, ht, h⟩
      · rw [h, arr_get!_append_replicate, ite_neg' hlt, ite_pos' (by omega)]
        have := hN.size4; unfold FAIL; omega
      · rw [h]; exact hN.nlt sid t ht
  · intro j
    by_cases hj : sid = j
    · subst hj
      have hrow : (densE D sid).states[sid]!.dense = D.dense.size := by
        rw [hstate sid, ite_pos' rfl]
      rw [hrow]
      right
      refine ⟨hd1, ?_, fun b => ?_⟩
      · show D.dense.size + alphabetLen D.byteClasses ≤ (densE D sid).dense.size
        rw [hsz']; exact Nat.le_refl _
      · show (densE D sid).dense[D.dense.size + (D.byteClasses.get b).toNat]! = _
        rw [hdense]
        have hsrt : Srt N.states[sid]!.sparse.toList := hN.srt sid
        by_cases hex : ∃ t ∈ N.states[sid]!.sparse.toList, D.dense.size + (D.byteClasses.get t.byte).toNat =
            D.dense.size + (D.byteClasses.get b).toNat
        · refine foldl_set_hit N.states[sid]!.sparse.toList _ _ _ (lk b N.states[sid]!.sparse.toList)
            (fun t _ => ?_) (fun t ht he => ?_) hex
          · rw [hinitsz]; have := hmono t.byte; omega
          · have hc : D.byteClasses.get t.byte = D.byteClasses.get b := by
              apply UInt8.toNat_inj.mp; omega
            have := lk_mem hsrt ht
            rw [← this]
            have := hN.cls sid t.byte b (by rw [← hD.bc]; exact hc)
            exact this
        · rw [foldl_set_miss _ _ _ _ (fun t ht he => hex ⟨t, ht, he⟩), arr_get!_append_replicate]
          have hn : lk b N.states[sid]!.sparse.toList = FAIL := by
            rcases lk_cases hsrt b with ⟨t, ht, htb, _⟩ | ⟨_, hl'⟩
            · exact absurd ⟨t, ht, by rw [htb]⟩ hex
            · exact hl'
          rw [hn, ite_neg' (by omega), ite_pos' (by have := hmono b; omega)]
    · have hrow : (densE D sid).states[j]!.dense = D.states[j]!.dense := by
        rw [hstate j, ite_neg' hj]
      rw [hrow]
      rcases hD.row j with h | ⟨h1', h2', h3'⟩
      · exact Or.inl h
      · right
        refine ⟨h1', ?_, fun b => ?_⟩
        · show D.states[j]!.dense + alphabetLen D.byteClasses ≤ (densE D sid).dense.size
          rw [hsz']; omega
        · have hlt : D.states[j]!.dense + (D.byteClasses.get b).toNat < D.dense.size := by
            have := hmono b; omega
          show (densE D sid).dense[D.states[j]!.dense + (D.byteClasses.get b).toNat]! = _
          rw [hold _ hlt]; exact h3' b

theorem DI.fold {N : NFA} (hN : DH N) : ∀ k, k ≤ N.states.size → DI N ((List.range k).foldl densStep N) := by
  intro k
  induction k with
  | zero => intro _; exact DI.base hN
  | succ k ih =>
    intro hk
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact DI.step hN (ih (by omega)) (by omega)

theorem densify_di {N : NFA} (hN : DH N) : DI N (densify N) := by
  rw [densify_eq]
  exact DI.fold hN _ (Nat.le_refl _)

theorem sas_pl (nfa : NFA) : (setAnchoredStartState nfa).patternLens = nfa.patternLens ∧
    (setAnchoredStartState nfa).maxPatternLen = nfa.maxPatternLen := by
  unfold setAnchoredStartState NFA.copyMatches NFA.setFail
  dsimp only
  refine ⟨?_, ?_⟩ <;> split <;> simp

theorem stg_pl (B : NFA) (bs : ByteClassSet) : (stg (B, bs)).patternLens = B.patternLens ∧
    (stg (B, bs)).maxPatternLen = B.maxPatternLen := by
  unfold stg
  exact sas_pl { B with byteClasses := bs.byteClasses }

theorem dh_of_s3 {pats : Array ByteArray} {B : NFA} {bsB : ByteClassSet} {N : NFA}
    (hB : Shape B bsB) (hS : S3 pats B bsB N) : DH N where
  dense_arr := hS.dense_arr
  dense0 := hS.dense0
  srt := hS.srt
  cls := hS.cls
  nlt := hS.nlt
  mono := by
    intro b
    rw [hS.bc]
    have h := bc_mono bsB (b := b) (b' := 255) (by have := b.toNat_lt; simp; omega)
    unfold alphabetLen
    omega
  size4 := by rw [hS.size]; exact hB.size4

theorem ft_dense0 (N : NFA) (s : Nat) (h : N.states[s]!.dense = 0) (b : UInt8) :
    N.followTransition s b = lk b N.states[s]!.sparse.toList := by
  simp only [NFA.followTransition, h, beq_self_eq_true, ↓reduceIte, ftsp_eq_lk, List.drop_zero]

theorem trieWF_aux (pats : Array ByteArray) (hpos : 0 < pats.size) {B : NFA} {bsB : ByteClassSet}
    (hF : FInv pats pats.size B bsB) {N D : NFA} (hS : S3 pats B bsB N) (hDI : DI N D)
    (hpl : N.patternLens = B.patternLens ∧ N.maxPatternLen = B.maxPatternLen) : TrieWF D pats := by
  have hsh := hF.shape
  have hspD : D.special = B.special := hDI.special.trans hS.special
  have hsizeD : D.states.size = B.states.size := hDI.size.trans hS.size
  -- the transitions of `D` are the sparse lookups
  have hft : ∀ (s : Nat) (b : UInt8), D.followTransition s b = lk b N.states[s]!.sparse.toList := by
    intro s b
    unfold NFA.followTransition
    rcases hDI.row s with h | ⟨h1, h2, h3⟩
    · simp only [h, beq_self_eq_true, ↓reduceIte, ftsp_eq_lk, List.drop_zero, (hDI.proj s).1]
    · have : (D.states[s]!.dense == 0) = false := by simp; omega
      simp only [this, Bool.false_eq_true, ↓reduceIte]
      rw [hDI.bc]; rw [hDI.bc] at h3
      exact h3 b
  have hftN : ∀ (s : Nat) (b : UInt8), N.followTransition s b = lk b N.states[s]!.sparse.toList :=
    fun s b => ft_dense0 N s (hS.dense0 s) b
  have hftDN : ∀ s b, D.followTransition s b = N.followTransition s b := by
    intro s b; rw [hft, hftN]
  have hlabD : ∀ (s : Nat) (buf : ByteArray) (lo hi : Nat), D.Lab s buf lo hi ↔ B.Lab s buf lo hi :=
    fun s buf lo hi => (Lab_iff_of_ft hftDN hDI.special s buf lo hi).trans (hS.lab s buf lo hi)
  have hu : D.special.startUnanchoredId = 2 := by rw [hspD]; exact hsh.uid
  have live0 : Live pats 0 := fun j hj => by omega
  have htrans : TransWF D pats := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hu]; unfold DEAD FAIL; omega
    · intro b; unfold DEAD; rw [hft, hS.st0, lk_fullSp]
    · unfold DEAD; rw [(hDI.proj 0).2.1]; exact hS.mat.mt0
    · intro b; rw [hu, hft]; exact hS.root_ne b
    · intro b
      rw [hu]
      rcases hS.root_val b with h1 | ⟨h1, h2⟩
      · left; rw [hft 2 b]; exact h1
      · right
        refine ⟨rfl, ?_, ?_, ?_⟩
        · rw [hft 2 b]; unfold FAIL; omega
        · rw [hft 2 b]; unfold DEAD; omega
        · rw [hft 2 b, hu]; omega
    · intro s buf lo hi h hlt b
      have hB := (hlabD _ _ _ _).mp h
      rcases hsh.lab_cases hB with ⟨_, e⟩ | ⟨h4, _⟩
      · omega
      · rcases lk_cases (hS.srt s) b with ⟨t, ht, _, hl⟩ | ⟨_, hl⟩
        · rcases hS.nxt4 s h4 t ht with h5 | ⟨h5, h6⟩
          · left; rw [hft, hl]; exact h5
          · right
            refine ⟨rfl, ?_, ?_, ?_⟩
            · rw [hft, hl]; unfold FAIL; omega
            · rw [hft, hl]; unfold DEAD; omega
            · rw [hft, hl, hu]; omega
        · left; rw [hft]; exact hl
    · intro s buf lo hi h
      rw [hsizeD]; exact hF.lbl.lab_lt s buf lo hi ((hlabD _ _ _ _).mp h)
    · intro s buf lo hi h
      rcases hF.lbl.lab_P s buf lo hi ((hlabD _ _ _ _).mp h) with h' | ⟨i, h1, h2, h3, h4, h5⟩
      · exact ⟨0, hpos, live0, by omega, fun x hx => by omega⟩
      · exact ⟨i, h2, h3, h4, h5⟩
    · intro buf lo hi hle ⟨i, h1, h2, h3, h4⟩
      obtain ⟨s, hs⟩ := hF.lbl.cmpl buf lo hi hle (Or.inr ⟨i, h1, h1, h2, h3, h4⟩)
      exact ⟨s, (hlabD _ _ _ _).mpr hs⟩
    · intro s buf lo hi buf' lo' hi' h h'
      exact hF.lbl.inj ((hlabD _ _ _ _).mp h) ((hlabD _ _ _ _).mp h')
    · intro s; rw [(hDI.proj s).1]; exact hS.srt s
    · intro s b; rw [hft, ftsp_eq_lk, List.drop_zero, (hDI.proj s).1]
    · intro s b b' h
      rw [hft, hft]
      rw [hDI.bc] at h
      exact hS.cls s b b' h
    · intro s hs
      rw [hsizeD] at hs ⊢
      rw [(hDI.proj s).2.2.1]
      have := hS.fail_lt s (by rw [hS.size]; exact hs)
      rw [hS.size] at this; exact this
    · intro s t hs ht
      rw [(hDI.proj s).1] at ht
      have := hS.nlt s t ht
      rw [hsizeD]; rw [hS.size] at this; exact this
    · intro i hi
      rw [hDI.size]; exact hDI.dlt i hi
    · intro i hi; rw [hDI.pl, hpl.1]; exact hF.pl i (by omega)
    · intro i hi; rw [hDI.mx, hpl.2]; exact hF.mx i hi
  refine ⟨htrans, ?_, ?_, ?_⟩
  · intro s buf lo hi h i
    rw [(hDI.proj s).2.1]
    have := hS.mat.own s buf lo hi ((hS.lab _ _ _ _).mpr ((hlabD _ _ _ _).mp h)) i
    rw [this]
    constructor
    · rintro ⟨a, b, c, d, e⟩; exact ⟨b, c, d, e⟩
    · rintro ⟨b, c, d, e⟩; exact ⟨b, b, c, d, e⟩
  · intro s; rw [(hDI.proj s).2.1]; exact hS.mat.srtm s
  · intro s buf lo hi h hlt
    have hB := (hlabD _ _ _ _).mp h
    rcases hsh.lab_cases hB with ⟨_, e⟩ | ⟨h4, _⟩
    · omega
    · rw [(hDI.proj s).2.2.1, hu]
      exact hS.failv s h4 (by rw [hS.size]; exact hF.lbl.lab_lt s buf lo hi hB)

theorem trieWF_densify (pats : Array ByteArray) (hpos : 0 < pats.size)
    (hne : ∀ i, i < pats.size → 0 < pats[i]!.size) :
    TrieWF (densify (stg (buildTrie nfa0 pats))) pats := by
  have hF := buildTrie_inv pats hne
  generalize buildTrie nfa0 pats = bt at hF ⊢
  obtain ⟨B, bsB⟩ := bt
  have hF' : FInv pats pats.size B bsB := hF
  have hS := stg_s3 pats hne hF'
  have hDH := dh_of_s3 hF'.shape hS
  exact trieWF_aux pats hpos hF' hS (densify_di hDH) (stg_pl B bsB)

/-- P18.6c: the trie of the needles. -/
theorem trie_wf (pats : Array ByteArray) (hpos : 0 < pats.size)
    (hne : ∀ i, i < pats.size → 0 < pats[i]!.size) : TrieWF (NFA.trie pats) pats := by
  rw [trie_eq']; exact trieWF_densify pats hpos hne

/-- info: 'Leangrep.AhoCorasick.Nfa.Noncontiguous.trie_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms trie_wf


/-- The failure transition of the state of `buf[lo:hi]`, a string that is not empty. `k` is where the
longest proper suffix of the label that is in the trie starts: the state fails to that suffix's state,
unless a needle occurs in the label starting before `k`, and then it fails to the dead state. -/
def FailSpec (nfa : NFA) (pats : Array ByteArray) (s : Nat) (buf : ByteArray) (lo hi : Nat) : Prop :=
  ∃ k, lo < k ∧ k ≤ hi ∧ InT pats buf k hi ∧ (∀ j, lo < j → j < k → ¬ InT pats buf j hi) ∧
    (NoOccBefore pats buf lo k hi → nfa.Lab nfa.states[s]!.fail buf k hi) ∧
    (¬ NoOccBefore pats buf lo k hi → nfa.states[s]!.fail = DEAD)

/-- What `nextState` returns from the state of `buf[lo:hi]` on the byte `buf[hi]`. `k` is where the
longest suffix of `buf[lo:hi+1]` that is in the trie starts: the result is that suffix's state, unless
a needle occurs in `buf[lo:hi]` starting before `k`, and then it is the dead state. -/
def NextSpec (nfa : NFA) (pats : Array ByteArray) (s : Nat) (buf : ByteArray) (lo hi : Nat) : Prop :=
  ∃ k, lo ≤ k ∧ k ≤ hi + 1 ∧ (∀ j, lo ≤ j → j < k → ¬ InT pats buf j (hi + 1)) ∧
    (NoOccBefore pats buf lo k hi → nfa.Lab (nfa.nextState false s buf[hi]!) buf k (hi + 1)) ∧
    (¬ NoOccBefore pats buf lo k hi → nfa.nextState false s buf[hi]! = DEAD)

/-! P18.6d helpers -/

theorem go_follow (nfa : NFA) (b : UInt8) (f s : Nat) (h : nfa.followTransition s b ≠ FAIL) :
    nfa.nextStateGo false b f s = nfa.followTransition s b := by
  rw [NFA.nextStateGo.eq_def]; simp [h]

theorem go_fail (nfa : NFA) (b : UInt8) (f s : Nat) (h : nfa.followTransition s b = FAIL) :
    nfa.nextStateGo false b (f + 1) s = nfa.nextStateGo false b f nfa.states[s]!.fail := by
  rw [NFA.nextStateGo.eq_def]; simp [h]

/-- The least `k` in `[lo, m]` with `P k`, or `m`. -/
theorem exists_least (P : Nat → Prop) : ∀ d lo m, m - lo = d → lo ≤ m →
    ∃ k, lo ≤ k ∧ k ≤ m ∧ (∀ j, lo ≤ j → j < k → ¬ P j) ∧ (k < m → P k) := by
  intro d
  induction d with
  | zero => intro lo m hd hle; exact ⟨lo, Nat.le_refl _, by omega, fun j h1 h2 => by omega, fun h => by omega⟩
  | succ d ih =>
    intro lo m hd hle
    by_cases hp : P lo
    · exact ⟨lo, Nat.le_refl _, hle, fun j h1 h2 => by omega, fun _ => hp⟩
    · obtain ⟨k, h1, h2, h3, h4⟩ := ih (lo + 1) m (by omega) (by omega)
      refine ⟨k, by omega, h2, fun j hj hjk => ?_, h4⟩
      by_cases hj0 : j = lo
      · subst hj0; exact hp
      · exact h3 j (by omega) hjk

theorem NoOccBefore.mono_k {pats : Array ByteArray} {buf : ByteArray} {lo k k' hi : Nat}
    (h : NoOccBefore pats buf lo k hi) (hk : k' ≤ k) : NoOccBefore pats buf lo k' hi :=
  fun i p hi' hp hpk => h i p hi' hp (by omega)

theorem NoOccBefore.mono_lo {pats : Array ByteArray} {buf : ByteArray} {lo lo' k hi : Nat}
    (h : NoOccBefore pats buf lo k hi) (hl : lo ≤ lo') : NoOccBefore pats buf lo' k hi :=
  fun i p hi' hp hpk => h i p hi' (by omega) hpk

theorem NoOccBefore.empty {pats : Array ByteArray} {buf : ByteArray} {lo hi : Nat} :
    NoOccBefore pats buf lo lo hi :=
  fun _ _ _ hp hpk => by omega

/-- A state whose transition on `b` is not a trie edge has no label that goes on with `b`. -/
theorem not_inT_of_not_edge (nfa : NFA) (pats : Array ByteArray) (tw : TransWF nfa pats)
    {s : Nat} {buf : ByteArray} {lo hi : Nat} (hlab : nfa.Lab s buf lo hi)
    (hft : ¬ nfa.Edge s buf[hi]! (nfa.followTransition s buf[hi]!)) : ¬ InT pats buf lo (hi + 1) := by
  intro hin
  obtain ⟨s', hs'⟩ := tw.complete buf lo (hi + 1) (by have := hlab.le; omega) hin
  obtain ⟨s0, h0, he⟩ := hs'.inv_step hlab.le
  have := h0.det hlab
  subst this
  obtain ⟨e1, e2, e3, e4⟩ := he
  exact hft ⟨rfl, by rw [e1]; exact e2, by rw [e1]; exact e3, by rw [e1]; exact e4⟩

theorem go_dead {pats : Array ByteArray} (nfa : NFA) (tw : TransWF nfa pats) (b : UInt8) (f : Nat) :
    nfa.nextStateGo false b f DEAD = DEAD := by
  have hd : nfa.followTransition DEAD b = DEAD := tw.dead_loop _
  rw [go_follow nfa b f DEAD (by rw [hd]; simp [DEAD, FAIL]), hd]

theorem nextStateGo_spec (nfa : NFA) (pats : Array ByteArray) (tw : TransWF nfa pats)
    (hne : ∀ i, i < pats.size → 0 < pats[i]!.size) (n : Nat)
    (hfail : ∀ s buf lo hi, nfa.Lab s buf lo hi → lo < hi → hi - lo ≤ n → FailSpec nfa pats s buf lo hi)
    (buf : ByteArray) (hi : Nat) : ∀ (f s lo : Nat), nfa.Lab s buf lo hi → lo ≤ hi → hi - lo ≤ n → hi - lo < f →
    ∃ k, lo ≤ k ∧ k ≤ hi + 1 ∧ (∀ j, lo ≤ j → j < k → ¬ InT pats buf j (hi + 1)) ∧
    (NoOccBefore pats buf lo k hi → nfa.Lab (nfa.nextStateGo false buf[hi]! f s) buf k (hi + 1)) ∧
    (¬ NoOccBefore pats buf lo k hi → nfa.nextStateGo false buf[hi]! f s = DEAD) := by
  intro f
  induction f with
  | zero => intro s lo _ _ _ h; omega
  | succ f ih =>
    intro s lo hlab hle hn hf
    by_cases hft : nfa.followTransition s buf[hi]! = FAIL
    · -- no transition: follow the failure transition
      have hlt : lo < hi := by
        rcases Nat.eq_or_lt_of_le hle with h | h
        · subst h
          have := hlab.eq_start
          subst this
          exact absurd hft (tw.start_loop _)
        · exact h
      have hnot := not_inT_of_not_edge nfa pats tw hlab (fun he => he.2.1 hft)
      rw [go_fail nfa _ f s hft]
      obtain ⟨k0, hk0a, hk0b, hk0c, hk0d, hk0e, hk0f⟩ := hfail s buf lo hi hlab hlt hn
      by_cases hno : NoOccBefore pats buf lo k0 hi
      · obtain ⟨k1, h1a, h1b, h1c, h1d, h1e⟩ :=
          ih nfa.states[s]!.fail k0 (hk0e hno) hk0b (by omega) (by omega)
        refine ⟨k1, by omega, h1b, fun j hj hjk => ?_, fun hn1 => h1d (NoOccBefore.mono_lo hn1 (Nat.le_of_lt hk0a)), fun hn1 => h1e ?_⟩
        · by_cases hj0 : j = lo
          · subst hj0; exact hnot
          · by_cases hjk0 : j < k0
            · exact fun hin => hk0d j (by omega) hjk0 (hin.shorten (by omega))
            · exact h1c j (by omega) hjk
        · intro hall
          apply hn1
          intro i p hi' hp hpk
          by_cases hpk0 : p < k0
          · exact hno i p hi' hp hpk0
          · exact hall i p hi' (by omega) hpk
      · rw [hk0f hno]
        obtain ⟨k, ka, kb, kc, kd⟩ := exists_least (fun j => InT pats buf j (hi + 1)) _ lo (hi + 1) rfl (by omega)
        have hkk : k0 ≤ k := by
          apply Classical.byContradiction
          intro hlt'
          have hkh : k < hi + 1 := by omega
          have hp := kd hkh
          by_cases hk : k = lo
          · subst hk; exact hnot hp
          · exact hk0d k (by omega) (by omega) (hp.shorten (by omega))
        have hnk : ¬ NoOccBefore pats buf lo k hi := fun h => hno (NoOccBefore.mono_k h hkk)
        refine ⟨k, ka, kb, kc, fun h => absurd h hnk, fun _ => ?_⟩
        exact go_dead nfa tw _ _
    · -- a transition
      rw [go_follow nfa _ (f + 1) s hft]
      rcases Nat.eq_or_lt_of_le hle with h | h
      · have hlab' : nfa.Lab s buf hi hi := h ▸ hlab
        have hst := hlab'.eq_start
        subst hst
        rcases tw.start_edge buf[hi]! with h1 | h1
        · rw [h1]
          have hnot : ¬ InT pats buf hi (hi + 1) := by
            refine not_inT_of_not_edge nfa pats tw hlab' ?_
            rw [h1]; exact fun he => he.2.2.2 rfl
          refine ⟨hi + 1, by omega, Nat.le_refl _, fun j hj hjk => ?_, fun _ => NFA.Lab.start _ _, fun h => absurd ?_ h⟩
          · have : j = hi := by omega
            subst this; exact hnot
          · intro i p hi' hp hpk ho
            have := hne i hi'
            have := ho.1
            omega
        · exact ⟨lo, Nat.le_refl _, by omega, fun j hj hjk => by omega, fun _ => NFA.Lab.step hlab h1, fun h => absurd NoOccBefore.empty h⟩
      · have hedge : nfa.Edge s buf[hi]! (nfa.followTransition s buf[hi]!) := by
          rcases tw.step_edge s buf lo hi hlab h buf[hi]! with h1 | h1
          · exact absurd h1 hft
          · exact h1
        exact ⟨lo, Nat.le_refl _, by omega, fun j hj hjk => by omega, fun _ => NFA.Lab.step hlab hedge, fun h => absurd NoOccBefore.empty h⟩

/-- P18.6d: `nextState` is right from every state whose label has at most `n` bytes, when the failure
transitions of the states with such labels are right. (The bound on the failure transitions followed
is never reached.) The failure fill (P18.6e) uses it with the label length it has reached. -/
theorem nextState_spec_of (nfa : NFA) (pats : Array ByteArray) (tw : TransWF nfa pats)
    (hne : ∀ i, i < pats.size → 0 < pats[i]!.size) (n : Nat)
    (hfail : ∀ s buf lo hi, nfa.Lab s buf lo hi → lo < hi → hi - lo ≤ n → FailSpec nfa pats s buf lo hi)
    (s : Nat) (buf : ByteArray) (lo hi : Nat) (hlab : nfa.Lab s buf lo hi) (hle : lo ≤ hi)
    (hn : hi - lo ≤ n) : NextSpec nfa pats s buf lo hi := by
  obtain ⟨i, hi1, _, hsz, _⟩ := tw.inT s buf lo hi hlab
  have hmax := tw.maxLen i hi1
  exact nextStateGo_spec nfa pats tw hne n hfail buf hi (nfa.maxPatternLen + 1) s lo hlab hle hn (by omega)

/-- info: 'Leangrep.AhoCorasick.Nfa.Noncontiguous.nextState_spec_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nextState_spec_of

/-- What `NFA.unshuffled` establishes, and `NFA.new` keeps: the failure transition and the matches of
every labelled state. The matches are the live needles that end the label and start where no needle of
the label starts before, in order. -/
structure FailWF (nfa : NFA) (pats : Array ByteArray) : Prop where
  trans : TransWF nfa pats
  fail : ∀ s buf lo hi, nfa.Lab s buf lo hi → lo < hi → FailSpec nfa pats s buf lo hi
  «matches» : ∀ s buf lo hi, nfa.Lab s buf lo hi → ∀ i, i ∈ nfa.states[s]!.«matches».toList ↔
    (i < pats.size ∧ Live pats i ∧ ∃ c, lo ≤ c ∧ c + pats[i]!.size = hi ∧
      Occurs pats[i]! buf c hi ∧ NoOccBefore pats buf lo c hi)
  sorted : ∀ s : Nat, (nfa.states[s]!.«matches».toList).Pairwise (· < ·)

/-- P18.6d: `nextState` on an automaton with `FailWF`. -/
theorem nextState_spec (nfa : NFA) (pats : Array ByteArray) (wf : FailWF nfa pats)
    (hne : ∀ i, i < pats.size → 0 < pats[i]!.size)
    (s : Nat) (buf : ByteArray) (lo hi : Nat) (hlab : nfa.Lab s buf lo hi) (hle : lo ≤ hi) :
    NextSpec nfa pats s buf lo hi :=
  nextState_spec_of nfa pats wf.trans hne (hi - lo) (fun s buf lo hi h1 h2 _ => wf.fail s buf lo hi h1 h2)
    s buf lo hi hlab hle (Nat.le_refl _)

/-- info: 'Leangrep.AhoCorasick.Nfa.Noncontiguous.nextState_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nextState_spec

end Leangrep.AhoCorasick.Nfa.Noncontiguous
