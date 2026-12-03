import PROOF.LeangrepProofs.RegexAutomata.Util.Alphabet
import CODE.Leangrep.AhoCorasick.Nfa.Noncontiguous
import PROOF.LeangrepProofs.AhoCorasick.Automaton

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
* `FailWF`, `unshuffled_wf` (P18.6d, P18.6e): `NFA.unshuffled` has the failure transitions and the
  matches of the leftmost-first automaton.
* `new_failWF`, `new_isMatch`, `new_sem` (P18.6f): `shuffle` renames the states (`Ren`: a permutation
  `π` of the IDs with `π 0 = 0` and `π 1 = 1`, every ID held by a state and every entry of a dense row
  renamed), so `NFA.new` keeps `FailWF` and has `Sem`; what the shuffle needs of its input is `Lay`.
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
  /-- A labelled state that is not the start state has no transition to the fail state in its `sparse`:
  every entry is a trie edge (P18.6e: the failure fill visits each entry). -/
  sparse_edge : ∀ s buf lo hi, nfa.Lab s buf lo hi → lo < hi → ∀ t ∈ nfa.states[s]!.sparse.toList,
    t.next ≠ FAIL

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
  /-- A state from 4 on has no transition to the fail state (the two start states do, for a while). -/
  nxt_ne : ∀ s : Nat, 4 ≤ s → ∀ t ∈ nfa.states[s]!.sparse.toList, t.next ≠ FAIL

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
  nxt_ne := by
    intro s hs t ht
    rw [nfa0_get s hs, emptyState_sparse] at ht; simp at ht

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
  · intro s hs t ht
    rw [hg s] at ht
    by_cases h1 : prev = s
    · rw [ite_pos' h1] at ht
      change t ∈ (insertTransition nfa.states[prev]!.sparse b nfa.states.size).toList at ht
      rw [insTrans_toList0] at ht
      rcases mem_insL' ht with rfl | ht
      · show nfa.states.size ≠ FAIL
        unfold FAIL; omega
      · exact hsh.nxt_ne prev (by omega) t ht
    · rw [ite_neg' h1] at ht
      by_cases h2 : s = nfa.states.size
      · rw [ite_pos' h2] at ht; simp at ht
      · rw [ite_neg' h2] at ht
        exact hsh.nxt_ne s hs t ht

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
  nxt_ne := by intro s h2 t ht; rw [hs] at ht; exact h.nxt_ne s h2 t ht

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
  nxt_ne := by
    intro s h2 t ht
    rw [(addMatch_proj nfa p k s).1] at ht; exact h.nxt_ne s h2 t ht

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
  nxt_ne : ∀ s : Nat, 4 ≤ s → ∀ t ∈ N.states[s]!.sparse.toList, t.next ≠ FAIL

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
  refine ⟨hspec, ?_, hbc, hsize, hdense0, hsrt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hlab, ?_, ?_⟩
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
  · intro s hs t ht
    rw [hsp4 s hs] at ht
    exact hsh.nxt_ne s hs t ht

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
  refine ⟨htrans, ?_, ?_, ?_, ?_⟩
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
  · intro s buf lo hi h hlt t ht
    have hB := (hlabD _ _ _ _).mp h
    rcases hsh.lab_cases hB with ⟨_, e⟩ | ⟨h4, _⟩
    · omega
    · rw [(hDI.proj s).1] at ht
      exact hS.nxt_ne s h4 t ht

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


/-! P18.6e: the failure transitions and the matches. -/


/-! P18.6e helpers, part 1: strings of the trie and needles that end them -/

theorem inT_empty {pats : Array ByteArray} (hpos : 0 < pats.size) (buf : ByteArray) (j : Nat) :
    InT pats buf j j :=
  ⟨0, hpos, fun j hj => by omega, by omega, fun x hx => by omega⟩

/-- Needle `i` is the label `buf[lo:hi]`. -/
def OwnP (pats : Array ByteArray) (buf : ByteArray) (lo hi : Nat) (i : Nat) : Prop :=
  i < pats.size ∧ Live pats i ∧ pats[i]!.size = hi - lo ∧ ∀ x, x < hi - lo → buf[lo + x]! = pats[i]![x]!

/-- The matches of a state of the label `buf[lo:hi]` after the failure fill (the condition of `FailWF`). -/
def FW (pats : Array ByteArray) (buf : ByteArray) (lo hi : Nat) (i : Nat) : Prop :=
  i < pats.size ∧ Live pats i ∧ ∃ c, lo ≤ c ∧ c + pats[i]!.size = hi ∧
    Occurs pats[i]! buf c hi ∧ NoOccBefore pats buf lo c hi

theorem ownP_of_occurs {pats : Array ByteArray} {buf : ByteArray} {lo hi i : Nat} (hi_ : i < pats.size)
    (hl : Live pats i) (hocc : Occurs pats[i]! buf lo hi) (hsz : pats[i]!.size = hi - lo) :
    OwnP pats buf lo hi i :=
  ⟨hi_, hl, hsz, fun x hx => hocc.2 x (by omega)⟩

theorem occurs_of_ownP {pats : Array ByteArray} {buf : ByteArray} {lo hi i : Nat} (hle : lo ≤ hi)
    (h : OwnP pats buf lo hi i) : Occurs pats[i]! buf lo hi :=
  ⟨by have := h.2.2.1; omega, fun x hx => h.2.2.2 x (by have := h.2.2.1; omega)⟩

/-- The least start `K` after `lo` of a string of the trie that ends at `hi`. -/
theorem exists_K {pats : Array ByteArray} (hpos : 0 < pats.size) (buf : ByteArray) {lo hi : Nat}
    (hlt : lo < hi) :
    ∃ K, lo < K ∧ K ≤ hi ∧ InT pats buf K hi ∧ (∀ j, lo < j → j < K → ¬ InT pats buf j hi) := by
  obtain ⟨k, ka, kb, kc, kd⟩ := exists_least (fun j => InT pats buf j hi) _ (lo + 1) hi rfl (by omega)
  refine ⟨k, by omega, kb, ?_, fun j hj hjk => kc j (by omega) hjk⟩
  by_cases h : k < hi
  · exact kd h
  · have : k = hi := by omega
    subst this; exact inT_empty hpos buf k

/-- No live needle that ends at `hi'` starts at `c` in `[lo, K)`, when no needle is the label and `K` is
the least start of a string of the trie that ends at `hi'`. -/
theorem no_end_before {pats : Array ByteArray} {buf : ByteArray} {lo K hi' : Nat}
    (hK : ∀ j, lo < j → j < K → ¬ InT pats buf j hi')
    (hown : ∀ i, ¬ OwnP pats buf lo hi' i)
    {i c : Nat} (hi : i < pats.size) (hl : Live pats i) (hlo : lo ≤ c) (hcK : c < K)
    (hocc : Occurs pats[i]! buf c hi') (hend : c + pats[i]!.size = hi') : False := by
  by_cases hc : c = lo
  · subst hc
    exact hown i (ownP_of_occurs hi hl hocc (by omega))
  · exact hK c (by omega) hcK (inT_of_occurs hi hl hocc (by omega))

/-- No needle occurs in `buf[lo:hi+1]` starting before `K`, when none occurs in `buf[lo:hi]` starting
there (the one case left is a needle that ends at `hi + 1`: `no_end_before`). -/
theorem noOcc_of_inner {pats : Array ByteArray} {buf : ByteArray} {lo K hi : Nat}
    (hK : ∀ j, lo < j → j < K → ¬ InT pats buf j (hi + 1))
    (hown : ∀ i, ¬ OwnP pats buf lo (hi + 1) i)
    (hinner : ∀ i p, i < pats.size → lo ≤ p → p < K → ¬ Occurs pats[i]! buf p hi) :
    NoOccBefore pats buf lo K (hi + 1) := by
  intro i p hi_ hp hpK hocc
  obtain ⟨i', hi'le, hlive', hocc', hsz'⟩ := live_witness pats buf p (hi + 1) i hi_ hocc
  have hi'lt : i' < pats.size := by omega
  have he := hocc'.1
  by_cases hle : p + pats[i']!.size ≤ hi
  · exact hinner i' p hi'lt hp hpK ⟨hle, hocc'.2⟩
  · exact no_end_before hK hown hi'lt hlive' hp hpK hocc' (by omega)

/-- The matches from `K` are the matches from `lo`, when nothing occurs before `K`. -/
theorem fw_lift {pats : Array ByteArray} {buf : ByteArray} {lo K hi' : Nat} (hlo : lo ≤ K)
    (hK : ∀ j, lo < j → j < K → ¬ InT pats buf j hi')
    (hown : ∀ i, ¬ OwnP pats buf lo hi' i)
    (hNO : NoOccBefore pats buf lo K hi') (i : Nat) :
    FW pats buf K hi' i ↔ FW pats buf lo hi' i := by
  constructor
  · rintro ⟨h1, h2, c, hc1, hc2, hc3, hc4⟩
    refine ⟨h1, h2, c, by omega, hc2, hc3, ?_⟩
    intro i' p hi'' hp hpc hocc
    by_cases hpK : p < K
    · exact hNO i' p hi'' hp hpK hocc
    · exact hc4 i' p hi'' (by omega) hpc hocc
  · rintro ⟨h1, h2, c, hc1, hc2, hc3, hc4⟩
    have hcK : K ≤ c := by
      apply Classical.byContradiction
      intro hlt
      exact no_end_before hK hown h1 h2 hc1 (by omega) hc3 hc2
    exact ⟨h1, h2, c, hcK, hc2, hc3, fun i' p hi'' hp hpc => hc4 i' p hi'' (by omega) hpc⟩

/-- Nothing ends the label, when a needle occurs before `K`. -/
theorem fw_none {pats : Array ByteArray} {buf : ByteArray} {lo K hi' : Nat}
    (hK : ∀ j, lo < j → j < K → ¬ InT pats buf j hi')
    (hown : ∀ i, ¬ OwnP pats buf lo hi' i)
    (hNO : ¬ NoOccBefore pats buf lo K hi') (i : Nat) : ¬ FW pats buf lo hi' i := by
  rintro ⟨h1, h2, c, hc1, hc2, hc3, hc4⟩
  by_cases hcK : c < K
  · exact no_end_before hK hown h1 h2 hc1 hcK hc3 hc2
  · exact hNO (fun i' p hi'' hp hpK => hc4 i' p hi'' hp (by omega))

/-- When a needle is the label, the matches are the needles that are the label. -/
theorem fw_of_own {pats : Array ByteArray} {buf : ByteArray} {lo hi' : Nat} (hle : lo ≤ hi')
    {i0 : Nat} (h0 : OwnP pats buf lo hi' i0) (i : Nat) :
    OwnP pats buf lo hi' i ↔ FW pats buf lo hi' i := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1, lo, Nat.le_refl _, by have := h.2.2.1; omega, occurs_of_ownP hle h, NoOccBefore.empty⟩
  · rintro ⟨h1, h2, c, hc1, hc2, hc3, hc4⟩
    have hc : c = lo := by
      apply Classical.byContradiction
      intro hne
      exact hc4 i0 lo h0.1 (Nat.le_refl _) (by omega) (occurs_of_ownP hle h0)
    subst hc
    exact ownP_of_occurs h1 h2 hc3 (by omega)



/-! part 2: the failure state of a child -/

theorem fill_spec (nfa : NFA) (pats : Array ByteArray) (tw : TransWF nfa pats)
    (hpos : 0 < pats.size) (hne : ∀ i, i < pats.size → 0 < pats[i]!.size) (n : Nat)
    (hfail : ∀ s buf lo hi, nfa.Lab s buf lo hi → lo < hi → hi - lo ≤ n → FailSpec nfa pats s buf lo hi)
    {p : Nat} {buf : ByteArray} {lo hi : Nat} (hlab : nfa.Lab p buf lo hi) (hlt : lo < hi) (hn : hi - lo ≤ n)
    (hown : ∀ i, ¬ OwnP pats buf lo (hi + 1) i) :
    ∃ K, lo < K ∧ K ≤ hi + 1 ∧ InT pats buf K (hi + 1) ∧
      (∀ j, lo < j → j < K → ¬ InT pats buf j (hi + 1)) ∧
      (NoOccBefore pats buf lo K (hi + 1) →
        nfa.Lab (nfa.nextState false nfa.states[p]!.fail buf[hi]!) buf K (hi + 1)) ∧
      (¬ NoOccBefore pats buf lo K (hi + 1) →
        nfa.nextState false nfa.states[p]!.fail buf[hi]! = DEAD) := by
  obtain ⟨k0, hk0a, hk0b, hk0c, hk0d, hk0e, hk0f⟩ := hfail p buf lo hi hlab hlt hn
  obtain ⟨K, hKa, hKb, hKc, hKd⟩ := exists_K hpos buf (lo := lo) (hi := hi + 1) (by omega)
  have hkK : k0 ≤ K := by
    apply Classical.byContradiction
    intro hlt'
    exact hk0d K hKa (by omega) (InT.shorten hKc (by omega))
  refine ⟨K, hKa, hKb, hKc, hKd, ?_⟩
  by_cases hno : NoOccBefore pats buf lo k0 hi
  · have hlabF := hk0e hno
    obtain ⟨k1, h1a, h1b, h1c, h1d, h1e⟩ :=
      nextState_spec_of nfa pats tw hne n hfail _ buf k0 hi hlabF (by omega) (by omega)
    have hk1K : k1 ≤ K := by
      apply Classical.byContradiction
      intro hlt'
      exact h1c K hkK (by omega) hKc
    by_cases hno2 : NoOccBefore pats buf k0 k1 hi
    · have hlabr := h1d hno2
      have hin1 := tw.inT _ _ _ _ hlabr
      have hKk1 : K ≤ k1 := by
        apply Classical.byContradiction
        intro hlt'
        exact hKd k1 (by omega) (by omega) hin1
      have hKeq : K = k1 := by omega
      subst hKeq
      have hNO : NoOccBefore pats buf lo K (hi + 1) := by
        apply noOcc_of_inner hKd hown
        intro i p hi_ hp hpK hocc
        by_cases hpk0 : p < k0
        · exact hno i p hi_ hp hpk0 hocc
        · exact hno2 i p hi_ (by omega) hpK hocc
      exact ⟨fun _ => hlabr, fun h => absurd hNO h⟩
    · have hNO : ¬ NoOccBefore pats buf lo K (hi + 1) := by
        intro h
        apply hno2
        intro i p hi_ hp hpk1 hocc
        exact h i p hi_ (by omega) (by omega) (Occurs.mono hocc (by omega))
      exact ⟨fun h => absurd h hNO, fun _ => h1e hno2⟩
  · rw [hk0f hno]
    have hNO : ¬ NoOccBefore pats buf lo K (hi + 1) := by
      intro h
      apply hno
      intro i p hi_ hp hpk hocc
      exact h i p hi_ hp (by omega) (Occurs.mono hocc (by omega))
    exact ⟨fun h => absurd h hNO, fun _ => go_dead nfa tw _ _⟩

/-! part 3: what the failure fill leaves alone -/

/-- `N` has the transitions, the dense rows, the byte classes and the pattern lengths of `N0`. -/
structure Frame (N0 N : NFA) : Prop where
  size : N.states.size = N0.states.size
  sparse : ∀ s : Nat, N.states[s]!.sparse = N0.states[s]!.sparse
  dense : ∀ s : Nat, N.states[s]!.dense = N0.states[s]!.dense
  denseArr : N.dense = N0.dense
  bc : N.byteClasses = N0.byteClasses
  special : N.special = N0.special
  pl : N.patternLens = N0.patternLens
  mx : N.maxPatternLen = N0.maxPatternLen

theorem Frame.refl (N : NFA) : Frame N N := ⟨rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Frame.ft {N0 N : NFA} (h : Frame N0 N) (s : Nat) (b : UInt8) :
    N.followTransition s b = N0.followTransition s b := by
  simp only [NFA.followTransition, h.dense, h.sparse, h.denseArr, h.bc]

theorem Frame.lab {N0 N : NFA} (h : Frame N0 N) (s : Nat) (buf : ByteArray) (lo hi : Nat) :
    N.Lab s buf lo hi ↔ N0.Lab s buf lo hi := Lab_iff_of_ft h.ft h.special s buf lo hi

theorem Frame.edge {N0 N : NFA} (h : Frame N0 N) (s : Nat) (b : UInt8) (t : Nat) :
    N.Edge s b t ↔ N0.Edge s b t := by
  unfold NFA.Edge; rw [h.ft, h.special]

theorem TransWF.of_frame {N0 N : NFA} {pats : Array ByteArray} (tw : TransWF N0 pats) (fr : Frame N0 N)
    (hfl : ∀ s, s < N.states.size → N.states[s]!.fail < N.states.size)
    (hdm : N.states[DEAD]!.«matches» = #[]) : TransWF N pats := by
  have hst : N.special.startUnanchoredId = N0.special.startUnanchoredId := by rw [fr.special]
  refine ⟨?_, ?_, hdm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hfl, ?_, ?_, ?_, ?_⟩
  · rw [hst]; exact tw.start_ne
  · intro b; rw [fr.ft]; exact tw.dead_loop b
  · intro b; rw [hst, fr.ft]; exact tw.start_loop b
  · intro b; rw [hst, fr.ft]
    rcases tw.start_edge b with h | h
    · exact Or.inl h
    · exact Or.inr ((fr.edge _ _ _).mpr h)
  · intro s buf lo hi h hlt b
    rw [fr.ft]
    rcases tw.step_edge s buf lo hi ((fr.lab _ _ _ _).mp h) hlt b with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ((fr.edge _ _ _).mpr h1)
  · intro s buf lo hi h; rw [fr.size]; exact tw.lab_lt s buf lo hi ((fr.lab _ _ _ _).mp h)
  · intro s buf lo hi h; exact tw.inT s buf lo hi ((fr.lab _ _ _ _).mp h)
  · intro buf lo hi hle hin
    obtain ⟨s, hs⟩ := tw.complete buf lo hi hle hin
    exact ⟨s, (fr.lab _ _ _ _).mpr hs⟩
  · intro s buf lo hi buf' lo' hi' h h'
    exact tw.inj s buf lo hi buf' lo' hi' ((fr.lab _ _ _ _).mp h) ((fr.lab _ _ _ _).mp h')
  · intro s; rw [fr.sparse]; exact tw.sparse_sorted s
  · intro s b; rw [fr.ft, fr.sparse]; exact tw.follow_sparse s b
  · intro s b b' h; rw [fr.ft, fr.ft]; rw [fr.bc] at h; exact tw.class_eq s b b' h
  · intro s t hs ht
    rw [fr.sparse] at ht; rw [fr.size]
    exact tw.next_lt s t (by rwa [fr.size] at hs) ht
  · intro i hi
    rw [fr.denseArr] at hi; rw [fr.size, fr.denseArr]; exact tw.dense_lt i hi
  · intro i hi; rw [fr.pl]; exact tw.lens i hi
  · intro i hi; rw [fr.mx]; exact tw.maxLen i hi

theorem setFail_get (N : NFA) (c f j : Nat) :
    (N.setFail c f).states[j]! =
      if c = j ∧ c < N.states.size then { N.states[c]! with fail := f } else N.states[j]! := by
  unfold NFA.setFail
  exact arr_get!_modify N.states c _ j

theorem copyMatches_get (N : NFA) (src dst j : Nat) :
    (N.copyMatches src dst).states[j]! =
      if dst = j ∧ dst < N.states.size then
        { N.states[dst]! with «matches» := N.states[dst]!.«matches» ++ N.states[src]!.«matches» }
      else N.states[j]! := by
  unfold NFA.copyMatches
  by_cases hms : N.states[src]!.«matches».isEmpty = true
  · rw [ite_pos' hms]
    have : N.states[src]!.«matches» = #[] := Array.isEmpty_iff.mp hms
    rw [this]
    split
    · rename_i h
      obtain ⟨rfl, _⟩ := h
      simp
    · rfl
  · rw [ite_neg' hms]
    exact arr_get!_modify N.states dst _ j

theorem fillChild_get_own (N : NFA) (id : Nat) (t : Transition) (h : N.states[t.next]!.isMatch = true) (j : Nat) :
    (fillChild N id t).states[j]! =
      if t.next = j ∧ t.next < N.states.size then { N.states[t.next]! with fail := DEAD } else N.states[j]! := by
  unfold fillChild
  rw [ite_pos' h, setFail_get]

theorem fillChild_get_other (N : NFA) (id : Nat) (t : Transition) (h : N.states[t.next]!.isMatch = false)
    (j : Nat) :
    (fillChild N id t).states[j]! =
      if t.next = j ∧ t.next < N.states.size then
        { N.states[t.next]! with
          fail := N.nextState false N.states[id]!.fail t.byte,
          «matches» := N.states[t.next]!.«matches» ++
            N.states[N.nextState false N.states[id]!.fail t.byte]!.«matches» }
      else N.states[j]! := by
  unfold fillChild
  rw [ite_neg' (by simp [h]), copyMatches_get]
  have hsz : (N.setFail t.next (N.nextState false N.states[id]!.fail t.byte)).states.size = N.states.size := by
    simp [NFA.setFail]
  rw [hsz]
  by_cases hc : t.next = j ∧ t.next < N.states.size
  · rw [ite_pos' hc, ite_pos' hc, setFail_get, ite_pos' ⟨rfl, hc.2⟩, setFail_get]
    by_cases hr : t.next = N.nextState false N.states[id]!.fail t.byte ∧ t.next < N.states.size
    · rw [ite_pos' hr]
      obtain ⟨hr1, _⟩ := hr
      rw [← hr1]
    · rw [ite_neg' hr]
  · rw [ite_neg' hc, ite_neg' hc, setFail_get, ite_neg' hc]

theorem setFail_fields (N : NFA) (c f : Nat) :
    (N.setFail c f).states.size = N.states.size ∧ (N.setFail c f).dense = N.dense ∧
    (N.setFail c f).byteClasses = N.byteClasses ∧ (N.setFail c f).special = N.special ∧
    (N.setFail c f).patternLens = N.patternLens ∧ (N.setFail c f).maxPatternLen = N.maxPatternLen := by
  simp [NFA.setFail]

theorem copyMatches_fields (N : NFA) (src dst : Nat) :
    (N.copyMatches src dst).states.size = N.states.size ∧ (N.copyMatches src dst).dense = N.dense ∧
    (N.copyMatches src dst).byteClasses = N.byteClasses ∧ (N.copyMatches src dst).special = N.special ∧
    (N.copyMatches src dst).patternLens = N.patternLens ∧
    (N.copyMatches src dst).maxPatternLen = N.maxPatternLen := by
  unfold NFA.copyMatches
  dsimp only
  split <;> simp

theorem fillChild_fields (N : NFA) (id : Nat) (t : Transition) :
    (fillChild N id t).states.size = N.states.size ∧ (fillChild N id t).dense = N.dense ∧
    (fillChild N id t).byteClasses = N.byteClasses ∧ (fillChild N id t).special = N.special ∧
    (fillChild N id t).patternLens = N.patternLens ∧ (fillChild N id t).maxPatternLen = N.maxPatternLen := by
  unfold fillChild
  split
  · exact setFail_fields N _ _
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := setFail_fields N t.next (N.nextState false N.states[id]!.fail t.byte)
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := copyMatches_fields
      (N.setFail t.next (N.nextState false N.states[id]!.fail t.byte))
      (N.nextState false N.states[id]!.fail t.byte) t.next
    exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6⟩

theorem fillChild_proj (N : NFA) (id : Nat) (t : Transition) (j : Nat) :
    (fillChild N id t).states[j]!.sparse = N.states[j]!.sparse ∧
    (fillChild N id t).states[j]!.dense = N.states[j]!.dense := by
  by_cases h : N.states[t.next]!.isMatch = true
  · rw [fillChild_get_own N id t h]
    split
    · rename_i hc
      obtain ⟨rfl, _⟩ := hc
      exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  · have h' : N.states[t.next]!.isMatch = false := by simpa using h
    rw [fillChild_get_other N id t h']
    split
    · rename_i hc
      obtain ⟨rfl, _⟩ := hc
      exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩

theorem Frame.fillChild {N0 N : NFA} (h : Frame N0 N) (id : Nat) (t : Transition) :
    Frame N0 (fillChild N id t) := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := fillChild_fields N id t
  exact ⟨f1.trans h.size, fun s => (fillChild_proj N id t s).1.trans (h.sparse s),
    fun s => (fillChild_proj N id t s).2.trans (h.dense s), f2.trans h.denseArr, f3.trans h.bc,
    f4.trans h.special, f5.trans h.pl, f6.trans h.mx⟩



/-! part 4: buffers, the parent of a child, and the invariant of the fill -/

/-- A buffer that reads `f 0, ..., f (n-1)` and then `b`. -/
def mkBuf (f : Nat → UInt8) (n : Nat) (b : UInt8) : ByteArray :=
  ⟨(Array.ofFn (n := n) fun x => f x.val).push b⟩

theorem mkBuf_lt (f : Nat → UInt8) (n : Nat) (b : UInt8) (x : Nat) (hx : x < n) :
    (mkBuf f n b)[x]! = f x := by
  have h : x < (mkBuf f n b).size := by simp [mkBuf, ByteArray.size]; omega
  rw [getElem!_pos (mkBuf f n b) x h]
  show ((Array.ofFn fun x => f x.val).push b)[x]'(by simp [mkBuf, ByteArray.size] at h ⊢; omega) = f x
  simp [Array.getElem_push, hx]

theorem mkBuf_eq (f : Nat → UInt8) (n : Nat) (b : UInt8) : (mkBuf f n b)[n]! = b := by
  have h : n < (mkBuf f n b).size := by simp [mkBuf, ByteArray.size]
  rw [getElem!_pos (mkBuf f n b) n h]
  show ((Array.ofFn fun x => f x.val).push b)[n]'(by simp [mkBuf, ByteArray.size] at h ⊢) = b
  simp [Array.getElem_push]

theorem TransWF.ft_mem {nfa : NFA} {pats : Array ByteArray} (tw : TransWF nfa pats) {s : Nat}
    {t : Transition} (ht : t ∈ nfa.states[s]!.sparse.toList) : nfa.followTransition s t.byte = t.next := by
  rw [tw.follow_sparse, ftsp_eq_lk, List.drop_zero]; exact lk_mem (tw.sparse_sorted s) ht

theorem TransWF.ft_entry {nfa : NFA} {pats : Array ByteArray} (tw : TransWF nfa pats) {s : Nat} {b : UInt8}
    {c : Nat} (h : nfa.followTransition s b = c) (hc : c ≠ FAIL) :
    ∃ t ∈ nfa.states[s]!.sparse.toList, t.byte = b ∧ t.next = c := by
  rw [tw.follow_sparse, ftsp_eq_lk, List.drop_zero] at h
  rcases lk_cases (tw.sparse_sorted s) b with ⟨t, ht, hb, hl⟩ | ⟨_, hl⟩
  · exact ⟨t, ht, hb, hl.symm.trans h⟩
  · exact absurd (h.symm.trans hl) hc

theorem NFA.Lab.pos_ne {nfa : NFA} {s : Nat} {buf : ByteArray} {lo hi : Nat} (h : nfa.Lab s buf lo hi)
    (hlt : lo < hi) : s ≠ DEAD ∧ s ≠ FAIL ∧ s ≠ nfa.special.startUnanchoredId := by
  cases h with
  | start => omega
  | step _ he => exact ⟨he.2.2.1, he.2.1, he.2.2.2⟩

/-- A child's label: from a label of the parent `p` and an edge `p -b-> c`, every label of `c` is the
parent's label and `b`. -/
theorem parent_label {N0 : NFA} {pats : Array ByteArray} (tw : TransWF N0 pats) {p : Nat}
    {buf0 : ByteArray} {lo0 hi0 : Nat} (hp : N0.Lab p buf0 lo0 hi0) {b : UInt8} {c : Nat}
    (he : N0.Edge p b c) {buf : ByteArray} {lo hi : Nat} (hc : N0.Lab c buf lo hi) :
    hi - lo = (hi0 - lo0) + 1 ∧ N0.Lab p buf lo (hi - 1) ∧ buf[hi - 1]! = b := by
  have hle := hp.le
  let buf2 := mkBuf (fun x => buf0[lo0 + x]!) (hi0 - lo0) b
  have hb2 : ∀ x, x < hi0 - lo0 → buf2[0 + x]! = buf0[lo0 + x]! := by
    intro x hx; rw [Nat.zero_add]; exact mkBuf_lt _ _ _ x hx
  have hp2 : N0.Lab p buf2 0 (hi0 - lo0) := by
    have := hp.transfer buf2 0 hb2
    rwa [Nat.zero_add] at this
  have hc2 : N0.Lab c buf2 0 (hi0 - lo0 + 1) :=
    NFA.Lab.step hp2 (by rw [mkBuf_eq]; exact he)
  obtain ⟨hlen, hbytes⟩ := tw.inj c buf lo hi buf2 0 (hi0 - lo0 + 1) hc hc2
  have hhi : hi - lo = hi0 - lo0 + 1 := by omega
  refine ⟨hhi, ?_, ?_⟩
  · have hp3 := hp2.transfer buf lo (fun x hx => by
      have := hbytes x (by omega)
      rw [this])
    have : lo + (hi0 - lo0 - 0) = hi - 1 := by omega
    rwa [this] at hp3
  · have := hbytes (hi0 - lo0) (by omega)
    rw [Nat.zero_add, mkBuf_eq] at this
    have e : lo + (hi0 - lo0) = hi - 1 := by omega
    rw [e] at this; exact this

def MatSpec (nfa : NFA) (pats : Array ByteArray) (s : Nat) (buf : ByteArray) (lo hi : Nat) : Prop :=
  ∀ i, i ∈ nfa.states[s]!.«matches».toList ↔ FW pats buf lo hi i

/-- `s` is labelled by `d` bytes or fewer (and at least one). -/
def Wl (N0 : NFA) (d : Nat) (s : Nat) : Prop :=
  ∃ buf lo hi, N0.Lab s buf lo hi ∧ lo < hi ∧ hi - lo ≤ d

/-- A label that is done: of at most `d` bytes, or of `d + 1` and in `W`. -/
def Dn (d : Nat) (W : Nat → Prop) (s lo hi : Nat) : Prop :=
  lo < hi ∧ (hi - lo ≤ d ∨ (hi - lo = d + 1 ∧ W s))

/-- The invariant of the failure fill: `N` is `N0` with the failure transitions and the matches of the
states labelled by at most `d` bytes, and those of the states in `W` (labelled by `d + 1`), computed;
every other state is as in `N0`. -/
structure FI (pats : Array ByteArray) (N0 : NFA) (d : Nat) (W : Nat → Prop) (N : NFA) : Prop where
  frame : Frame N0 N
  rest : ∀ s, ¬ (Wl N0 d s ∨ W s) → N.states[s]! = N0.states[s]!
  right : ∀ s buf lo hi, N0.Lab s buf lo hi → Dn d W s lo hi →
    FailSpec N pats s buf lo hi ∧ MatSpec N pats s buf lo hi
  sorted : ∀ s : Nat, (N.states[s]!.«matches».toList).Pairwise (· < ·)
  fl : ∀ s, s < N.states.size → N.states[s]!.fail < N.states.size
  wne : ∀ s, W s → s ≠ DEAD ∧ s ≠ N0.special.startUnanchoredId

theorem FailSpec.of_eq {N N' : NFA} {pats : Array ByteArray} {s : Nat} {buf : ByteArray} {lo hi : Nat}
    (hL : ∀ x buf lo hi, N'.Lab x buf lo hi ↔ N.Lab x buf lo hi)
    (hf : N'.states[s]!.fail = N.states[s]!.fail) (h : FailSpec N pats s buf lo hi) :
    FailSpec N' pats s buf lo hi := by
  obtain ⟨k, k1, k2, k3, k4, k5, k6⟩ := h
  refine ⟨k, k1, k2, k3, k4, fun h1 => ?_, fun h1 => ?_⟩
  · rw [hf]; exact (hL _ _ _ _).mpr (k5 h1)
  · rw [hf]; exact k6 h1

theorem FI.not_wr {pats : Array ByteArray} {N0 : NFA} {d : Nat} {W : Nat → Prop} {N : NFA}
    (fi : FI pats N0 d W N) {s : Nat} (hs : s = DEAD ∨ s = N0.special.startUnanchoredId) :
    ¬ (Wl N0 d s ∨ W s) := by
  rintro (⟨buf, lo, hi, hl, hlt, _⟩ | hw)
  · have := hl.pos_ne hlt
    rcases hs with rfl | rfl
    · exact this.1 rfl
    · exact this.2.2 rfl
  · have := fi.wne s hw
    rcases hs with rfl | rfl
    · exact this.1 rfl
    · exact this.2 rfl

theorem FI.dead_matches {pats : Array ByteArray} {N0 : NFA} {d : Nat} {W : Nat → Prop} {N : NFA}
    (tw : TransWF N0 pats) (fi : FI pats N0 d W N) : N.states[DEAD]!.«matches» = #[] := by
  rw [fi.rest DEAD (fi.not_wr (Or.inl rfl))]; exact tw.dead_matches

theorem FI.transWF {pats : Array ByteArray} {N0 : NFA} {d : Nat} {W : Nat → Prop} {N : NFA}
    (tw : TransWF N0 pats) (fi : FI pats N0 d W N) : TransWF N pats :=
  tw.of_frame fi.frame fi.fl (fi.dead_matches tw)

theorem fillChild_get_ne (N : NFA) (id : Nat) (t : Transition) {s : Nat} (hs : s ≠ t.next) :
    (fillChild N id t).states[s]! = N.states[s]! := by
  by_cases h : N.states[t.next]!.isMatch = true
  · rw [fillChild_get_own N id t h, ite_neg' (fun h' => hs h'.1.symm)]
  · have h' : N.states[t.next]!.isMatch = false := by simpa using h
    rw [fillChild_get_other N id t h', ite_neg' (fun h' => hs h'.1.symm)]

theorem fillChild_own (N : NFA) (id : Nat) (t : Transition) (h : N.states[t.next]!.isMatch = true)
    (hsz : t.next < N.states.size) :
    (fillChild N id t).states[t.next]!.fail = DEAD ∧
    (fillChild N id t).states[t.next]!.«matches» = N.states[t.next]!.«matches» := by
  rw [fillChild_get_own N id t h, ite_pos' ⟨rfl, hsz⟩]; exact ⟨rfl, rfl⟩

theorem fillChild_other (N : NFA) (id : Nat) (t : Transition) (h : N.states[t.next]!.isMatch = false)
    (hsz : t.next < N.states.size) :
    (fillChild N id t).states[t.next]!.fail = N.nextState false N.states[id]!.fail t.byte ∧
    (fillChild N id t).states[t.next]!.«matches» = N.states[t.next]!.«matches» ++
      N.states[N.nextState false N.states[id]!.fail t.byte]!.«matches» := by
  rw [fillChild_get_other N id t h, ite_pos' ⟨rfl, hsz⟩]; exact ⟨rfl, rfl⟩

theorem ok_own {N' : NFA} {pats : Array ByteArray} (hpos : 0 < pats.size) {c : Nat} {buf : ByteArray}
    {lo hi : Nat} (hlt : lo < hi) (hfc : N'.states[c]!.fail = DEAD)
    (hm : ∀ i, i ∈ N'.states[c]!.«matches».toList ↔ OwnP pats buf lo hi i)
    (h0 : ∃ i0, OwnP pats buf lo hi i0) :
    FailSpec N' pats c buf lo hi ∧ MatSpec N' pats c buf lo hi := by
  obtain ⟨i0, h0⟩ := h0
  obtain ⟨K, hKa, hKb, hKc, hKd⟩ := exists_K hpos buf hlt
  have hn : ¬ NoOccBefore pats buf lo K hi := fun h =>
    h i0 lo h0.1 (Nat.le_refl _) hKa (occurs_of_ownP (Nat.le_of_lt hlt) h0)
  exact ⟨⟨K, hKa, hKb, hKc, hKd, fun h => absurd h hn, fun _ => hfc⟩,
    fun i => (hm i).trans (fw_of_own (Nat.le_of_lt hlt) h0 i)⟩

theorem ok_root {N' : NFA} {pats : Array ByteArray} (hpos : 0 < pats.size)
    (hne : ∀ i, i < pats.size → 0 < pats[i]!.size) {c : Nat} {buf : ByteArray} {lo : Nat}
    (hfc : N'.states[c]!.fail = N'.special.startUnanchoredId)
    (hm : ∀ i, i ∈ N'.states[c]!.«matches».toList ↔ OwnP pats buf lo (lo + 1) i)
    (h0 : ∀ i, ¬ OwnP pats buf lo (lo + 1) i) :
    FailSpec N' pats c buf lo (lo + 1) ∧ MatSpec N' pats c buf lo (lo + 1) := by
  refine ⟨⟨lo + 1, by omega, Nat.le_refl _, inT_empty hpos buf _, fun j h1 h2 => by exfalso; omega,
    fun _ => ?_, fun h => absurd ?_ h⟩, fun i => ?_⟩
  · rw [hfc]; exact NFA.Lab.start _ _
  · apply noOcc_of_inner (K := lo + 1) (hi := lo) (hK := fun j h1 h2 => by exfalso; omega) h0
    intro i p hi_ hp hpK ho
    have := hne i hi_
    have := ho.1
    omega
  · constructor
    · intro hi_; exact absurd ((hm i).mp hi_) (h0 i)
    · rintro ⟨h1, h2, c', hc1, hc2, hc3, hc4⟩
      have := hne i h1
      exact (no_end_before (K := lo + 1) (fun j h1 h2 => by exfalso; omega) h0 h1 h2 hc1 (by omega) hc3 hc2).elim

theorem FI.matSpec_le {pats : Array ByteArray} {N0 : NFA} {d : Nat} {W : Nat → Prop} {N : NFA}
    (tw0 : TrieWF N0 pats) (hne : ∀ i, i < pats.size → 0 < pats[i]!.size) (fi : FI pats N0 d W N)
    {s : Nat} {buf : ByteArray} {lo hi : Nat} (hl : N0.Lab s buf lo hi) (hn : hi - lo ≤ d) :
    MatSpec N pats s buf lo hi := by
  by_cases hlt : lo < hi
  · exact (fi.right s buf lo hi hl ⟨hlt, Or.inl hn⟩).2
  · have he : lo = hi := by have := hl.le; omega
    subst he
    have hs := hl.eq_start
    intro i
    rw [fi.rest s (fi.not_wr (Or.inr hs))]
    constructor
    · intro hi_
      have := (tw0.own s buf lo lo hl i).mp hi_
      have := hne i this.1
      have := (tw0.own s buf lo lo hl i).mp hi_
      omega
    · rintro ⟨h1, h2, c, hc1, hc2, hc3, hc4⟩
      have := hne i h1
      omega



/-! part 5: one child of a state of the level -/

/-- A child has a label: the parent's, and the byte of the edge. -/
theorem child_label {N0 : NFA} {p : Nat} {buf0 : ByteArray} {lo0 hi0 : Nat} (hp : N0.Lab p buf0 lo0 hi0)
    {b : UInt8} {c : Nat} (he : N0.Edge p b c) : ∃ buf, N0.Lab c buf 0 (hi0 - lo0 + 1) := by
  have hle := hp.le
  have hb2 : ∀ x, x < hi0 - lo0 → (mkBuf (fun x => buf0[lo0 + x]!) (hi0 - lo0) b)[0 + x]! = buf0[lo0 + x]! := by
    intro x hx; rw [Nat.zero_add]; exact mkBuf_lt _ _ _ x hx
  have hp2 : N0.Lab p (mkBuf (fun x => buf0[lo0 + x]!) (hi0 - lo0) b) 0 (hi0 - lo0) := by
    have := hp.transfer _ 0 hb2
    rwa [Nat.zero_add] at this
  exact ⟨_, NFA.Lab.step hp2 (by rw [mkBuf_eq]; exact he)⟩

theorem fi_step {pats : Array ByteArray} {N0 : NFA} (tw0 : TrieWF N0 pats) (hpos : 0 < pats.size)
    (hne : ∀ i, i < pats.size → 0 < pats[i]!.size) {d : Nat} (hd : 1 ≤ d) {W : Nat → Prop} {N : NFA}
    (fi : FI pats N0 d W N) {p : Nat} {buf0 : ByteArray} {lo0 hi0 : Nat} (hp : N0.Lab p buf0 lo0 hi0)
    (hpd : hi0 - lo0 = d) {t : Transition} (ht : t ∈ N0.states[p]!.sparse.toList) (hnw : ¬ W t.next) :
    FI pats N0 d (fun s => W s ∨ s = t.next) (fillChild N p t) := by
  have tw := tw0.trans
  have hlt0 : lo0 < hi0 := by omega
  have hcF : t.next ≠ FAIL := tw0.sparse_edge p buf0 lo0 hi0 hp hlt0 t ht
  have hedge : N0.Edge p t.byte t.next := by
    rcases tw.step_edge p buf0 lo0 hi0 hp hlt0 t.byte with h | h
    · rw [tw.ft_mem ht] at h; exact absurd h hcF
    · rw [tw.ft_mem ht] at h; exact h
  have hnWl : ¬ Wl N0 d t.next := by
    rintro ⟨buf, lo, hi, hl, hlt, hle⟩
    have := (parent_label tw hp hedge hl).1
    omega
  have hcnw : ¬ (Wl N0 d t.next ∨ W t.next) := fun h => h.elim hnWl hnw
  have hN0c : N.states[t.next]! = N0.states[t.next]! := fi.rest _ hcnw
  have hLab : ∀ x buf lo hi, (fillChild N p t).Lab x buf lo hi ↔ N.Lab x buf lo hi := fun x buf lo hi =>
    ((fi.frame.fillChild p t).lab x buf lo hi).trans (fi.frame.lab x buf lo hi).symm
  have hsz : t.next < N.states.size := by
    rw [fi.frame.size]; exact tw.next_lt p t (tw.lab_lt _ _ _ _ hp) ht
  have hdm : N.states[DEAD]!.«matches» = #[] := fi.dead_matches tw
  have twN : TransWF N pats := fi.transWF tw
  have hD : (0 : Nat) < N.states.size := by omega
  -- the invariant for a label of the child
  have key : ∀ {buf : ByteArray} {lo hi' : Nat}, N0.Lab t.next buf lo (hi' + 1) →
      FailSpec (fillChild N p t) pats t.next buf lo (hi' + 1) ∧
      MatSpec (fillChild N p t) pats t.next buf lo (hi' + 1) ∧
      (fillChild N p t).states[t.next]!.fail < N.states.size := by
    intro buf lo hi' hl
    obtain ⟨hlen, hlabp, hbyte⟩ := parent_label tw hp hedge hl
    simp only [Nat.add_sub_cancel] at hlabp hbyte
    have hlt' : lo < hi' := by omega
    by_cases hm : N.states[t.next]!.isMatch = true
    · have hown : ∀ i, i ∈ (fillChild N p t).states[t.next]!.«matches».toList ↔ OwnP pats buf lo (hi' + 1) i := by
        intro i
        rw [(fillChild_own N p t hm hsz).2, hN0c]
        exact tw0.own _ buf lo (hi' + 1) hl i
      have h0 : ∃ i0, OwnP pats buf lo (hi' + 1) i0 := by
        have hne' : N0.states[t.next]!.«matches» ≠ #[] := by
          rw [← hN0c]; exact (isMatch_iff _).mp hm
        obtain ⟨i0, hi0⟩ : ∃ i0, i0 ∈ N0.states[t.next]!.«matches».toList := by
          cases hh : N0.states[t.next]!.«matches» with
          | mk l =>
            cases l with
            | nil => rw [hh] at hne'; exact absurd rfl hne'
            | cons a l => exact ⟨a, by simp⟩
        exact ⟨i0, (tw0.own _ buf lo (hi' + 1) hl i0).mp hi0⟩
      obtain ⟨hf, hmm⟩ := ok_own hpos (by omega) (fillChild_own N p t hm hsz).1 hown h0
      exact ⟨hf, hmm, by rw [(fillChild_own N p t hm hsz).1]; exact hD⟩
    · have hm' : N.states[t.next]!.isMatch = false := by simpa using hm
      have hM0 : N.states[t.next]!.«matches» = #[] := by
        have : ¬ N.states[t.next]!.«matches» ≠ #[] := fun h => hm ((isMatch_iff _).mpr h)
        exact Classical.not_not.mp this
      have hown : ∀ i, ¬ OwnP pats buf lo (hi' + 1) i := by
        intro i hi_
        have := (tw0.own _ buf lo (hi' + 1) hl i).mpr hi_
        rw [← hN0c, hM0] at this
        simp at this
      have hfailN : ∀ s buf lo hi, N.Lab s buf lo hi → lo < hi → hi - lo ≤ d → FailSpec N pats s buf lo hi :=
        fun s buf lo hi h h1 h2 => (fi.right s buf lo hi ((fi.frame.lab _ _ _ _).mp h) ⟨h1, Or.inl h2⟩).1
      have hlabpN : N.Lab p buf lo hi' := (fi.frame.lab _ _ _ _).mpr hlabp
      obtain ⟨K, hKa, hKb, hKc, hKd, hK5, hK6⟩ :=
        fill_spec N pats twN hpos hne d hfailN hlabpN hlt' (by omega) hown
      rw [hbyte] at hK5 hK6
      obtain ⟨hf1, hf2⟩ := fillChild_other N p t hm' hsz
      have hr : N.nextState false N.states[p]!.fail t.byte < N.states.size := by
        by_cases hNO : NoOccBefore pats buf lo K (hi' + 1)
        · have := hK5 hNO
          rw [fi.frame.size]
          exact tw.lab_lt _ _ _ _ ((fi.frame.lab _ _ _ _).mp this)
        · rw [hK6 hNO]; exact hD
      refine ⟨⟨K, hKa, hKb, hKc, hKd, fun h => ?_, fun h => ?_⟩, fun i => ?_, by rw [hf1]; exact hr⟩
      · rw [hf1]; exact (hLab _ _ _ _).mpr (hK5 h)
      · rw [hf1]; exact hK6 h
      · rw [hf2, hM0, Array.empty_append]
        by_cases hNO : NoOccBefore pats buf lo K (hi' + 1)
        · have hlabr := hK5 hNO
          have := fi.matSpec_le tw0 hne ((fi.frame.lab _ _ _ _).mp hlabr) (d := d) (by omega) i
          exact this.trans (fw_lift (Nat.le_of_lt hKa) hKd hown hNO i)
        · rw [hK6 hNO, hdm]
          simp only [List.not_mem_nil, false_iff]
          exact fw_none hKd hown hNO i
  refine ⟨fi.frame.fillChild p t, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    have hsc : s ≠ t.next := fun e => hs (Or.inr (Or.inr e))
    have hs' : ¬ (Wl N0 d s ∨ W s) := fun h => hs (h.elim Or.inl (fun h => Or.inr (Or.inl h)))
    rw [fillChild_get_ne N p t hsc]
    exact fi.rest s hs'
  · intro s buf lo hi hl ⟨hlt, hdn⟩
    by_cases hsc : s = t.next
    · subst hsc
      obtain ⟨hlen, _, _⟩ := parent_label tw hp hedge hl
      obtain ⟨hi', rfl⟩ : ∃ hi', hi = hi' + 1 := ⟨hi - 1, by omega⟩
      obtain ⟨a, b, _⟩ := key hl
      exact ⟨a, b⟩
    · have hdn' : Dn d W s lo hi := by
        refine ⟨hlt, ?_⟩
        rcases hdn with h | ⟨h1, h2 | h2⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, h2⟩
        · exact absurd h2 hsc
      obtain ⟨hf, hmm⟩ := fi.right s buf lo hi hl hdn'
      have hne' := fillChild_get_ne N p t hsc
      exact ⟨FailSpec.of_eq hLab (by rw [hne']) hf, fun i => by rw [hne']; exact hmm i⟩
  · intro s
    by_cases hsc : s = t.next
    · subst hsc
      -- the matches of the child: the own matches, or those of the failure state
      by_cases hm : N.states[t.next]!.isMatch = true
      · rw [(fillChild_own N p t hm hsz).2]; exact fi.sorted _
      · have hm' : N.states[t.next]!.isMatch = false := by simpa using hm
        have hM0 : N.states[t.next]!.«matches» = #[] := by
          have : ¬ N.states[t.next]!.«matches» ≠ #[] := fun h => hm ((isMatch_iff _).mpr h)
          exact Classical.not_not.mp this
        rw [(fillChild_other N p t hm' hsz).2, hM0, Array.empty_append]
        exact fi.sorted _
    · rw [fillChild_get_ne N p t hsc]; exact fi.sorted s
  · intro s hs
    have hsz' : s < N.states.size := by rw [(fillChild_fields N p t).1] at hs; exact hs
    by_cases hsc : s = t.next
    · subst hsc
      obtain ⟨buf, hl⟩ := child_label hp hedge
      have := (key (hi' := hi0 - lo0) hl).2.2
      rw [(fillChild_fields N p t).1]; exact this
    · rw [fillChild_get_ne N p t hsc, (fillChild_fields N p t).1]; exact fi.fl s hsz'
  · intro s hs
    rcases hs with hs | rfl
    · exact fi.wne s hs
    · exact ⟨hedge.2.2.1, hedge.2.2.2⟩



/-! part 6: the loops as folds over lists -/

/-- The body of the first fold of `fillFailureTransitions`. -/
def rootStep (uid : Nat) (acc : NFA × Array Nat) (t : Transition) : NFA × Array Nat :=
  if t.next == uid then acc
  else ((if acc.1.states[t.next]!.isMatch then acc.1.setFail t.next DEAD else acc.1), acc.2.push t.next)

/-- One child of one state of the level: the body of the inner fold of `fillLevels`. -/
def childStep (id : Nat) (acc : NFA × Array Nat) (t : Transition) : NFA × Array Nat :=
  (fillChild acc.1 id t, acc.2.push t.next)

/-- One state of the level: the body of the outer fold of `fillLevels`. -/
def parentStep (acc : NFA × Array Nat) (id : Nat) : NFA × Array Nat :=
  acc.1.states[id]!.sparse.toList.foldl (childStep id) acc

theorem fillFailureTransitions_eq (nfa : NFA) : fillFailureTransitions nfa =
    fillLevels (nfa.states[nfa.special.startUnanchoredId]!.sparse.toList.foldl
        (rootStep nfa.special.startUnanchoredId) (nfa, #[])).1
      (nfa.states[nfa.special.startUnanchoredId]!.sparse.toList.foldl
        (rootStep nfa.special.startUnanchoredId) (nfa, #[])).2
      (nfa.states[nfa.special.startUnanchoredId]!.sparse.toList.foldl
        (rootStep nfa.special.startUnanchoredId) (nfa, #[])).1.maxPatternLen := by
  unfold fillFailureTransitions
  simp only [← Array.foldl_toList]
  rfl

theorem fillLevels_zero (nfa : NFA) (level : Array Nat) : fillLevels nfa level 0 = nfa := by
  rw [fillLevels]

theorem fillLevels_succ (nfa : NFA) (level : Array Nat) (fuel : Nat) :
    fillLevels nfa level (fuel + 1) =
      if level.isEmpty then nfa
      else fillLevels (level.toList.foldl parentStep (nfa, #[])).1
        (level.toList.foldl parentStep (nfa, #[])).2 fuel := by
  rw [fillLevels]
  split
  · rfl
  · simp only [← Array.foldl_toList]
    rfl



/-! part 7: the first level (the children of the start state) -/

theorem Frame.setFail {N0 N : NFA} (h : Frame N0 N) (c f : Nat) : Frame N0 (N.setFail c f) := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := setFail_fields N c f
  refine ⟨f1.trans h.size, fun s => ?_, fun s => ?_, f2.trans h.denseArr, f3.trans h.bc, f4.trans h.special,
    f5.trans h.pl, f6.trans h.mx⟩
  · rw [setFail_get]
    split
    · rename_i hc; obtain ⟨rfl, _⟩ := hc; exact h.sparse _
    · exact h.sparse s
  · rw [setFail_get]
    split
    · rename_i hc; obtain ⟨rfl, _⟩ := hc; exact h.dense _
    · exact h.dense s

theorem setFail_matches (N : NFA) (c f j : Nat) :
    (N.setFail c f).states[j]!.«matches» = N.states[j]!.«matches» := by
  rw [setFail_get]
  split
  · rename_i h; obtain ⟨rfl, _⟩ := h; rfl
  · rfl

theorem FI.congrW {pats : Array ByteArray} {N0 : NFA} {d : Nat} {W W' : Nat → Prop} {N : NFA}
    (h : ∀ s, W s ↔ W' s) (fi : FI pats N0 d W N) : FI pats N0 d W' N where
  frame := fi.frame
  rest := fun s hs => fi.rest s (fun h' => hs (h'.elim Or.inl (fun hw => Or.inr ((h s).mp hw))))
  right := fun s buf lo hi hl hdn => by
    obtain ⟨hlt, hdn⟩ := hdn
    refine fi.right s buf lo hi hl ⟨hlt, ?_⟩
    rcases hdn with h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h1, (h s).mpr h2⟩
  sorted := fi.sorted
  fl := fi.fl
  wne := fun s hs => fi.wne s ((h s).mpr hs)

theorem FI.congr_d {pats : Array ByteArray} {N0 : NFA} {d d' : Nat} {W W' : Nat → Prop} {N : NFA}
    (hD : ∀ s, (Wl N0 d s ∨ W s) ↔ (Wl N0 d' s ∨ W' s))
    (hn : ∀ s buf lo hi, N0.Lab s buf lo hi → (Dn d W s lo hi ↔ Dn d' W' s lo hi))
    (hw : ∀ s, W' s → s ≠ DEAD ∧ s ≠ N0.special.startUnanchoredId) (fi : FI pats N0 d W N) :
    FI pats N0 d' W' N where
  frame := fi.frame
  rest := fun s hs => fi.rest s (fun h => hs ((hD s).mp h))
  right := fun s buf lo hi hl h => fi.right s buf lo hi hl ((hn s buf lo hi hl).mpr h)
  sorted := fi.sorted
  fl := fi.fl
  wne := hw

/-- Add one written state `c` to an invariant, when `N'` differs from `N` only at `c`. -/
theorem fi_extend {pats : Array ByteArray} {N0 : NFA} {d : Nat} {W : Nat → Prop} {N N' : NFA}
    (fi : FI pats N0 d W N) {c : Nat} (hframe : Frame N0 N') (hne : ∀ s, s ≠ c → N'.states[s]! = N.states[s]!)
    (hcw : c ≠ DEAD ∧ c ≠ N0.special.startUnanchoredId)
    (hnew : ∀ buf lo hi, N0.Lab c buf lo hi → Dn d (fun s => W s ∨ s = c) c lo hi →
      FailSpec N' pats c buf lo hi ∧ MatSpec N' pats c buf lo hi)
    (hsorted : (N'.states[c]!.«matches».toList).Pairwise (· < ·))
    (hfl : c < N'.states.size → N'.states[c]!.fail < N'.states.size) :
    FI pats N0 d (fun s => W s ∨ s = c) N' where
  frame := hframe
  rest := fun s hs => by
    have hsc : s ≠ c := fun e => hs (Or.inr (Or.inr e))
    rw [hne s hsc]
    exact fi.rest s (fun h => hs (h.elim Or.inl (fun h => Or.inr (Or.inl h))))
  right := fun s buf lo hi hl hdn => by
    by_cases hsc : s = c
    · subst hsc; exact hnew buf lo hi hl hdn
    · obtain ⟨hlt, hdn⟩ := hdn
      have hdn' : Dn d W s lo hi := by
        refine ⟨hlt, ?_⟩
        rcases hdn with h | ⟨h1, h2 | h2⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, h2⟩
        · exact absurd h2 hsc
      obtain ⟨hf, hmm⟩ := fi.right s buf lo hi hl hdn'
      have hL : ∀ x buf lo hi, N'.Lab x buf lo hi ↔ N.Lab x buf lo hi := fun x buf lo hi =>
        (hframe.lab x buf lo hi).trans (fi.frame.lab x buf lo hi).symm
      exact ⟨FailSpec.of_eq hL (by rw [hne s hsc]) hf, fun i => by rw [hne s hsc]; exact hmm i⟩
  sorted := fun s => by
    by_cases hsc : s = c
    · subst hsc; exact hsorted
    · rw [hne s hsc]; exact fi.sorted s
  fl := fun s hs => by
    by_cases hsc : s = c
    · subst hsc; exact hfl hs
    · rw [hne s hsc]
      have := fi.fl s (by rw [fi.frame.size, ← hframe.size]; exact hs)
      rw [hframe.size, ← fi.frame.size]; exact this
  wne := fun s hs => by
    rcases hs with hs | rfl
    · exact fi.wne s hs
    · exact hcw

theorem own_exists {pats : Array ByteArray} {N0 : NFA} (tw0 : TrieWF N0 pats) {c : Nat} {buf : ByteArray}
    {lo hi : Nat} (hl : N0.Lab c buf lo hi) (hm : N0.states[c]!.«matches» ≠ #[]) :
    ∃ i0, OwnP pats buf lo hi i0 := by
  obtain ⟨i0, hi0⟩ : ∃ i0, i0 ∈ N0.states[c]!.«matches».toList := by
    cases hh : N0.states[c]!.«matches» with
    | mk l =>
      cases l with
      | nil => rw [hh] at hm; exact absurd rfl hm
      | cons a l => exact ⟨a, by simp⟩
  exact ⟨i0, (tw0.own _ buf lo hi hl i0).mp hi0⟩

theorem no_own {pats : Array ByteArray} {N0 : NFA} (tw0 : TrieWF N0 pats) {c : Nat} {buf : ByteArray}
    {lo hi : Nat} (hl : N0.Lab c buf lo hi) (hm : N0.states[c]!.«matches» = #[]) :
    ∀ i, ¬ OwnP pats buf lo hi i := by
  intro i hi_
  have := (tw0.own _ buf lo hi hl i).mpr hi_
  rw [hm] at this
  simp at this

/-- One child of the start state. -/
theorem fi_step_root {pats : Array ByteArray} {N0 : NFA} (tw0 : TrieWF N0 pats) (hpos : 0 < pats.size)
    (hne : ∀ i, i < pats.size → 0 < pats[i]!.size) {W : Nat → Prop} {N : NFA} (fi : FI pats N0 0 W N)
    {t : Transition} (ht : t ∈ N0.states[N0.special.startUnanchoredId]!.sparse.toList)
    (hnu : t.next ≠ N0.special.startUnanchoredId) (hnw : ¬ W t.next) :
    FI pats N0 0 (fun s => W s ∨ s = t.next)
      (if N.states[t.next]!.isMatch then N.setFail t.next DEAD else N) := by
  have tw := tw0.trans
  have hedge : N0.Edge N0.special.startUnanchoredId t.byte t.next := by
    rcases tw.start_edge t.byte with h | h
    · rw [tw.ft_mem ht] at h; exact absurd h hnu
    · rw [tw.ft_mem ht] at h; exact h
  have hu : N0.special.startUnanchoredId < N0.states.size := tw.lab_lt _ ByteArray.empty 0 0 (NFA.Lab.start _ _)
  have hsz : t.next < N.states.size := by
    rw [fi.frame.size]; exact tw.next_lt _ t hu ht
  have hnWl : ¬ Wl N0 0 t.next := by
    rintro ⟨buf, lo, hi, _, hlt, hle⟩; omega
  have hcnw : ¬ (Wl N0 0 t.next ∨ W t.next) := fun h => h.elim hnWl hnw
  have hN0c : N.states[t.next]! = N0.states[t.next]! := fi.rest _ hcnw
  have lab1 : ∀ {buf : ByteArray} {lo hi : Nat}, N0.Lab t.next buf lo hi →
      Dn 0 (fun s => W s ∨ s = t.next) t.next lo hi → hi = lo + 1 := by
    intro buf lo hi _ hdn
    obtain ⟨h1, h2 | ⟨h2, _⟩⟩ := hdn <;> omega
  have hD : (0 : Nat) < N.states.size := by omega
  by_cases hm : N.states[t.next]!.isMatch = true
  · rw [ite_pos' hm]
    refine fi_extend fi (fi.frame.setFail _ _) (fun s hs => ?_) ⟨hedge.2.2.1, hedge.2.2.2⟩ ?_ ?_ ?_
    · rw [setFail_get, ite_neg' (fun h => hs h.1.symm)]
    · intro buf lo hi hl hdn
      obtain rfl := lab1 hl hdn
      refine ok_own hpos (by omega) (by rw [setFail_get, ite_pos' ⟨rfl, hsz⟩]) (fun i => ?_) ?_
      · rw [setFail_matches, hN0c]; exact tw0.own _ buf lo (lo + 1) hl i
      · exact own_exists tw0 hl (by rw [← hN0c]; exact (isMatch_iff _).mp hm)
    · rw [setFail_matches]; exact fi.sorted _
    · intro hs
      rw [setFail_get, ite_pos' ⟨rfl, hsz⟩]
      show DEAD < _
      rw [(setFail_fields N _ _).1]; exact hD
  · rw [ite_neg' hm]
    have hM0 : N0.states[t.next]!.«matches» = #[] := by
      have : ¬ N0.states[t.next]!.«matches» ≠ #[] := fun h => hm (by rw [hN0c]; exact (isMatch_iff _).mpr h)
      exact Classical.not_not.mp this
    refine fi_extend fi fi.frame (fun s _ => rfl) ⟨hedge.2.2.1, hedge.2.2.2⟩ ?_ (fi.sorted _)
      (fun hs => fi.fl _ hs)
    intro buf lo hi hl hdn
    obtain rfl := lab1 hl hdn
    refine ok_root hpos hne ?_ (fun i => ?_) (no_own tw0 hl hM0)
    · rw [hN0c, tw0.fail_start _ buf lo (lo + 1) hl (by omega), fi.frame.special]
    · rw [hN0c]; exact tw0.own _ buf lo (lo + 1) hl i



/-! part 8: the children of a level, each once -/

/-- `s` is labelled by exactly `d` bytes. -/
def PL (N0 : NFA) (d : Nat) (s : Nat) : Prop := ∃ buf lo hi, N0.Lab s buf lo hi ∧ hi - lo = d

/-- The targets of a state's transitions. -/
def kids (N0 : NFA) (p : Nat) : List Nat := (N0.states[p]!.sparse.toList).map (·.next)

theorem entry_edge_pos {pats : Array ByteArray} {N0 : NFA} (tw0 : TrieWF N0 pats) {p : Nat}
    {buf : ByteArray} {lo hi : Nat} (hp : N0.Lab p buf lo hi) (hlt : lo < hi) {t : Transition}
    (ht : t ∈ N0.states[p]!.sparse.toList) : N0.Edge p t.byte t.next := by
  have tw := tw0.trans
  have hcF : t.next ≠ FAIL := tw0.sparse_edge p buf lo hi hp hlt t ht
  rcases tw.step_edge p buf lo hi hp hlt t.byte with h | h
  · rw [tw.ft_mem ht] at h; exact absurd h hcF
  · rw [tw.ft_mem ht] at h; exact h

theorem entry_edge_root {pats : Array ByteArray} {N0 : NFA} (tw0 : TrieWF N0 pats) {t : Transition}
    (ht : t ∈ N0.states[N0.special.startUnanchoredId]!.sparse.toList)
    (hnu : t.next ≠ N0.special.startUnanchoredId) : N0.Edge N0.special.startUnanchoredId t.byte t.next := by
  have tw := tw0.trans
  rcases tw.start_edge t.byte with h | h
  · rw [tw.ft_mem ht] at h; exact absurd h hnu
  · rw [tw.ft_mem ht] at h; exact h

theorem edge_unique {pats : Array ByteArray} {N0 : NFA} (tw : TransWF N0 pats) {p p' : Nat} {b b' : UInt8}
    {c : Nat} (hp : ∃ buf lo hi, N0.Lab p buf lo hi) (hp' : ∃ buf lo hi, N0.Lab p' buf lo hi)
    (he : N0.Edge p b c) (he' : N0.Edge p' b' c) : p = p' ∧ b = b' := by
  obtain ⟨buf0, lo0, hi0, hl⟩ := hp
  obtain ⟨buf0', lo0', hi0', hl'⟩ := hp'
  obtain ⟨buf, hc⟩ := child_label hl he
  obtain ⟨_, h1, h2⟩ := parent_label tw hl he hc
  obtain ⟨_, h1', h2'⟩ := parent_label tw hl' he' hc
  exact ⟨h1.det h1', h2.symm.trans h2'⟩

/-- The targets of a sorted list of transitions are distinct, when two transitions with one target have one
byte (restricted to those the predicate holds of). -/
theorem nodup_next {P : Transition → Bool} : ∀ l : List Transition, Srt l →
    (∀ t1 ∈ l, ∀ t2 ∈ l, P t1 = true → P t2 = true → t1.next = t2.next → t1.byte = t2.byte) →
    ((l.filter P).map (·.next)).Nodup := by
  intro l
  induction l with
  | nil => intro _ _; simp
  | cons t l ih =>
    intro hs hinj
    unfold Srt at hs
    rw [List.map_cons, List.pairwise_cons] at hs
    have ih' := ih hs.2 (fun t1 h1 t2 h2 => hinj t1 (List.mem_cons_of_mem _ h1) t2 (List.mem_cons_of_mem _ h2))
    rw [List.filter_cons]
    by_cases hP : P t = true
    · rw [ite_pos' hP, List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => ?_, ih'⟩
      obtain ⟨t', ht', hn⟩ := List.mem_map.mp hmem
      obtain ⟨ht'l, hPt'⟩ := List.mem_filter.mp ht'
      have hb := hinj t (List.mem_cons_self ..) t' (List.mem_cons_of_mem _ ht'l) hP hPt' hn.symm
      have hlt := hs.1 t'.byte (List.mem_map_of_mem ht'l)
      rw [hb] at hlt
      exact UInt8.lt_irrefl _ hlt
    · rw [ite_neg' hP]; exact ih'

theorem kids_nodup {pats : Array ByteArray} {N0 : NFA} (tw0 : TrieWF N0 pats) {p : Nat} {buf : ByteArray}
    {lo hi : Nat} (hp : N0.Lab p buf lo hi) (hlt : lo < hi) : (kids N0 p).Nodup := by
  have tw := tw0.trans
  have := nodup_next (P := fun _ => true) N0.states[p]!.sparse.toList (tw.sparse_sorted p) (by
    intro t1 h1 t2 h2 _ _ hn
    have e1 := entry_edge_pos tw0 hp hlt h1
    have e2 := entry_edge_pos tw0 hp hlt h2
    rw [hn] at e1
    exact (edge_unique tw ⟨buf, lo, hi, hp⟩ ⟨buf, lo, hi, hp⟩ e1 e2).2)
  have h2 : N0.states[p]!.sparse.toList.filter (fun _ => true) = N0.states[p]!.sparse.toList :=
    List.filter_eq_self.mpr (fun _ _ => rfl)
  rw [h2] at this
  exact this

theorem kids_pl {pats : Array ByteArray} {N0 : NFA} (tw0 : TrieWF N0 pats) {d p : Nat} (hp : PL N0 d p)
    (hd : 1 ≤ d) : ∀ x ∈ kids N0 p, PL N0 (d + 1) x := by
  obtain ⟨buf, lo, hi, hl, hlen⟩ := hp
  intro x hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
  have he := entry_edge_pos tw0 hl (by omega) ht
  obtain ⟨buf', hc⟩ := child_label hl he
  exact ⟨buf', 0, hi - lo + 1, hc, by omega⟩

theorem pl_mem_kids {pats : Array ByteArray} {N0 : NFA} (tw0 : TrieWF N0 pats) {d x : Nat}
    (hx : PL N0 (d + 1) x) : ∃ p, PL N0 d p ∧ x ∈ kids N0 p := by
  have tw := tw0.trans
  obtain ⟨buf, lo, hi, hl, hlen⟩ := hx
  obtain ⟨hi', rfl⟩ : ∃ hi', hi = hi' + 1 := ⟨hi - 1, by omega⟩
  obtain ⟨s0, hs0, he⟩ := hl.inv_step (by omega)
  refine ⟨s0, ⟨buf, lo, hi', hs0, by omega⟩, ?_⟩
  obtain ⟨t, ht, _, hn⟩ := tw.ft_entry he.1 he.2.1
  exact List.mem_map.mpr ⟨t, ht, hn⟩

theorem kids_disjoint {pats : Array ByteArray} {N0 : NFA} (tw0 : TrieWF N0 pats) {d p q : Nat}
    (hd : 1 ≤ d) (hp : PL N0 d p) (hq : PL N0 d q) (hpq : p ≠ q) : ∀ x ∈ kids N0 p, x ∉ kids N0 q := by
  intro x hx hx'
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
  obtain ⟨t', ht', hn⟩ := List.mem_map.mp hx'
  obtain ⟨buf, lo, hi, hl, hlen⟩ := hp
  obtain ⟨buf', lo', hi', hl', hlen'⟩ := hq
  have e1 := entry_edge_pos tw0 hl (by omega) ht
  have e2 := entry_edge_pos tw0 hl' (by omega) ht'
  rw [hn] at e2
  exact hpq (edge_unique tw0.trans ⟨buf, lo, hi, hl⟩ ⟨buf', lo', hi', hl'⟩ e1 e2).1

theorem flat_nodup {pats : Array ByteArray} {N0 : NFA} (tw0 : TrieWF N0 pats) {d : Nat} (hd : 1 ≤ d) :
    ∀ ps : List Nat, ps.Nodup → (∀ p ∈ ps, PL N0 d p) → (ps.flatMap (kids N0)).Nodup := by
  intro ps
  induction ps with
  | nil => intro _ _; simp
  | cons p ps ih =>
    intro hnd hpl
    rw [List.flatMap_cons, List.nodup_append]
    rw [List.nodup_cons] at hnd
    refine ⟨?_, ih hnd.2 (fun q hq => hpl q (List.mem_cons_of_mem _ hq)), ?_⟩
    · obtain ⟨buf, lo, hi, hl, hlen⟩ := hpl p (List.mem_cons_self ..)
      exact kids_nodup tw0 hl (by omega)
    · intro a ha b hb hab
      subst hab
      obtain ⟨q, hq, hbq⟩ := List.mem_flatMap.mp hb
      exact kids_disjoint tw0 hd (hpl p (List.mem_cons_self ..)) (hpl q (List.mem_cons_of_mem _ hq))
        (fun e => hnd.1 (e ▸ hq)) a ha hbq

theorem level_char {pats : Array ByteArray} {N0 : NFA} (tw0 : TrieWF N0 pats) {d : Nat} (hd : 1 ≤ d)
    {ps : List Nat} (hps : ∀ q, q ∈ ps ↔ PL N0 d q) : ∀ x, x ∈ ps.flatMap (kids N0) ↔ PL N0 (d + 1) x := by
  intro x
  constructor
  · intro hx
    obtain ⟨p, hp, hxp⟩ := List.mem_flatMap.mp hx
    exact kids_pl tw0 ((hps p).mp hp) hd x hxp
  · intro hx
    obtain ⟨p, hp, hxp⟩ := pl_mem_kids tw0 hx
    exact List.mem_flatMap.mpr ⟨p, (hps p).mpr hp, hxp⟩

/-- The children of the start state, in the order of its transitions. -/
def rootKids (N0 : NFA) : List Nat :=
  ((N0.states[N0.special.startUnanchoredId]!.sparse.toList).filter
    (fun t => t.next != N0.special.startUnanchoredId)).map (·.next)

theorem rootKids_nodup {pats : Array ByteArray} {N0 : NFA} (tw0 : TrieWF N0 pats) : (rootKids N0).Nodup := by
  have tw := tw0.trans
  have hl : N0.Lab N0.special.startUnanchoredId ByteArray.empty 0 0 := NFA.Lab.start _ _
  refine nodup_next _ (tw.sparse_sorted _) ?_
  intro t1 h1 t2 h2 p1 p2 hn
  have n1 : t1.next ≠ N0.special.startUnanchoredId := by simpa using p1
  have n2 : t2.next ≠ N0.special.startUnanchoredId := by simpa using p2
  have e1 := entry_edge_root tw0 h1 n1
  have e2 := entry_edge_root tw0 h2 n2
  rw [hn] at e1
  exact (edge_unique tw ⟨_, _, _, hl⟩ ⟨_, _, _, hl⟩ e1 e2).2

theorem rootKids_char {pats : Array ByteArray} {N0 : NFA} (tw0 : TrieWF N0 pats) :
    ∀ x, x ∈ rootKids N0 ↔ PL N0 1 x := by
  have tw := tw0.trans
  have hl : N0.Lab N0.special.startUnanchoredId ByteArray.empty 0 0 := NFA.Lab.start _ _
  intro x
  constructor
  · intro hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    obtain ⟨htl, hP⟩ := List.mem_filter.mp ht
    have hnu : t.next ≠ N0.special.startUnanchoredId := by simpa using hP
    obtain ⟨buf', hc⟩ := child_label hl (entry_edge_root tw0 htl hnu)
    exact ⟨buf', 0, 0 - 0 + 1, hc, by omega⟩
  · rintro ⟨buf, lo, hi, hlx, hlen⟩
    obtain ⟨hi', rfl⟩ : ∃ hi', hi = hi' + 1 := ⟨hi - 1, by omega⟩
    obtain ⟨s0, hs0, he⟩ := hlx.inv_step (by omega)
    have hs0u : s0 = N0.special.startUnanchoredId := by
      have : hi' = lo := by omega
      subst this; exact hs0.eq_start
    subst hs0u
    obtain ⟨t, ht, _, hn⟩ := tw.ft_entry he.1 he.2.1
    refine List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, ?_⟩, hn⟩
    simp only [bne_iff_ne, ne_eq]
    rw [hn]; exact he.2.2.2



/-! part 9: the folds -/

theorem inner_fold {pats : Array ByteArray} {N0 : NFA} (tw0 : TrieWF N0 pats) (hpos : 0 < pats.size)
    (hne : ∀ i, i < pats.size → 0 < pats[i]!.size) {d : Nat} (hd : 1 ≤ d) {p : Nat} {buf0 : ByteArray}
    {lo0 hi0 : Nat} (hp : N0.Lab p buf0 lo0 hi0) (hpd : hi0 - lo0 = d) :
    ∀ (ts : List Transition) (N : NFA) (next : Array Nat),
      (∀ t ∈ ts, t ∈ N0.states[p]!.sparse.toList) → (ts.map (·.next)).Nodup →
      (∀ t ∈ ts, t.next ∉ next.toList) → FI pats N0 d (fun s => s ∈ next.toList) N →
      FI pats N0 d (fun s => s ∈ (ts.foldl (childStep p) (N, next)).2.toList)
        (ts.foldl (childStep p) (N, next)).1 ∧
      (ts.foldl (childStep p) (N, next)).2.toList = next.toList ++ ts.map (·.next) := by
  intro ts
  induction ts with
  | nil => intro N next _ _ _ fi; exact ⟨fi, by simp⟩
  | cons t ts ih =>
    intro N next hsub hnd hnot fi
    rw [List.map_cons, List.nodup_cons] at hnd
    have fi1 := fi_step tw0 hpos hne hd fi hp hpd (hsub t (List.mem_cons_self ..))
      (hnot t (List.mem_cons_self ..))
    have fi2 : FI pats N0 d (fun s => s ∈ (next.push t.next).toList) (fillChild N p t) :=
      fi1.congrW (fun s => by simp [Array.toList_push])
    obtain ⟨h1, h2⟩ := ih (fillChild N p t) (next.push t.next)
      (fun t' h => hsub t' (List.mem_cons_of_mem _ h)) hnd.2 (fun t' h hmem => by
        rw [Array.toList_push] at hmem
        rcases List.mem_append.mp hmem with h' | h'
        · exact hnot t' (List.mem_cons_of_mem _ h) h'
        · have := List.mem_singleton.mp h'
          exact hnd.1 (List.mem_map.mpr ⟨t', h, this⟩)) fi2
    refine ⟨h1, ?_⟩
    rw [List.foldl_cons]
    have h2' := h2
    rw [Array.toList_push] at h2'
    show (List.foldl (childStep p) (fillChild N p t, next.push t.next) ts).2.toList = _
    rw [h2']
    simp

theorem outer_fold {pats : Array ByteArray} {N0 : NFA} (tw0 : TrieWF N0 pats) (hpos : 0 < pats.size)
    (hne : ∀ i, i < pats.size → 0 < pats[i]!.size) {d : Nat} (hd : 1 ≤ d) :
    ∀ (ps : List Nat) (N : NFA) (next : Array Nat),
      (∀ p ∈ ps, PL N0 d p) → (ps.flatMap (kids N0)).Nodup →
      (∀ x ∈ ps.flatMap (kids N0), x ∉ next.toList) →
      FI pats N0 d (fun s => s ∈ next.toList) N →
      FI pats N0 d (fun s => s ∈ (ps.foldl parentStep (N, next)).2.toList)
        (ps.foldl parentStep (N, next)).1 ∧
      (ps.foldl parentStep (N, next)).2.toList = next.toList ++ ps.flatMap (kids N0) := by
  intro ps
  induction ps with
  | nil => intro N next _ _ _ fi; exact ⟨fi, by simp⟩
  | cons p ps ih =>
    intro N next hpl hnd hnot fi
    rw [List.flatMap_cons, List.nodup_append] at hnd
    obtain ⟨buf, lo, hi, hl, hlen⟩ := hpl p (List.mem_cons_self ..)
    have hps : parentStep (N, next) p = (N0.states[p]!.sparse.toList).foldl (childStep p) (N, next) := by
      show (N.states[p]!.sparse.toList).foldl (childStep p) (N, next) = _
      rw [fi.frame.sparse p]
    obtain ⟨h1, h2⟩ := inner_fold tw0 hpos hne hd hl hlen (N0.states[p]!.sparse.toList) N next
      (fun t ht => ht) hnd.1 (fun t ht hmem => by
        refine hnot t.next ?_ hmem
        rw [List.flatMap_cons]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩)) fi
    obtain ⟨h3, h4⟩ := ih _ _ (fun q hq => hpl q (List.mem_cons_of_mem _ hq)) hnd.2.1
      (fun x hx hmem => by
        rw [h2] at hmem
        rcases List.mem_append.mp hmem with h' | h'
        · exact hnot x (by rw [List.flatMap_cons]; exact List.mem_append_right _ hx) h'
        · exact hnd.2.2 x h' x hx rfl) h1
    rw [List.foldl_cons, hps]
    refine ⟨h3, ?_⟩
    rw [h4, h2, List.flatMap_cons]
    simp [kids]

theorem root_fold {pats : Array ByteArray} {N0 : NFA} (tw0 : TrieWF N0 pats) (hpos : 0 < pats.size)
    (hne : ∀ i, i < pats.size → 0 < pats[i]!.size) :
    ∀ (ts : List Transition) (N : NFA) (next : Array Nat),
      (∀ t ∈ ts, t ∈ N0.states[N0.special.startUnanchoredId]!.sparse.toList) →
      ((ts.filter (fun t => t.next != N0.special.startUnanchoredId)).map (·.next)).Nodup →
      (∀ t ∈ ts, t.next ≠ N0.special.startUnanchoredId → t.next ∉ next.toList) →
      FI pats N0 0 (fun s => s ∈ next.toList) N →
      FI pats N0 0 (fun s => s ∈ (ts.foldl (rootStep N0.special.startUnanchoredId) (N, next)).2.toList)
        (ts.foldl (rootStep N0.special.startUnanchoredId) (N, next)).1 ∧
      (ts.foldl (rootStep N0.special.startUnanchoredId) (N, next)).2.toList =
        next.toList ++ (ts.filter (fun t => t.next != N0.special.startUnanchoredId)).map (·.next) := by
  intro ts
  induction ts with
  | nil => intro N next _ _ _ fi; exact ⟨fi, by simp⟩
  | cons t ts ih =>
    intro N next hsub hnd hnot fi
    by_cases h : t.next = N0.special.startUnanchoredId
    · have hstep : rootStep N0.special.startUnanchoredId (N, next) t = (N, next) := by
        simp [rootStep, h]
      have hf : (t :: ts).filter (fun t => t.next != N0.special.startUnanchoredId) =
          ts.filter (fun t => t.next != N0.special.startUnanchoredId) := by
        rw [List.filter_cons]; simp [h]
      rw [hf] at hnd ⊢
      rw [List.foldl_cons, hstep]
      exact ih N next (fun t' ht' => hsub t' (List.mem_cons_of_mem _ ht')) hnd
        (fun t' ht' => hnot t' (List.mem_cons_of_mem _ ht')) fi
    · have hstep : rootStep N0.special.startUnanchoredId (N, next) t =
          ((if N.states[t.next]!.isMatch then N.setFail t.next DEAD else N), next.push t.next) := by
        simp [rootStep, h]
      have hf : (t :: ts).filter (fun t => t.next != N0.special.startUnanchoredId) =
          t :: ts.filter (fun t => t.next != N0.special.startUnanchoredId) := by
        rw [List.filter_cons]; simp [h]
      rw [hf, List.map_cons, List.nodup_cons] at hnd
      have fi1 := fi_step_root tw0 hpos hne fi (hsub t (List.mem_cons_self ..)) h
        (hnot t (List.mem_cons_self ..) h)
      have fi2 : FI pats N0 0 (fun s => s ∈ (next.push t.next).toList)
          (if N.states[t.next]!.isMatch then N.setFail t.next DEAD else N) :=
        fi1.congrW (fun s => by simp [Array.toList_push])
      obtain ⟨h1, h2⟩ := ih _ (next.push t.next) (fun t' ht' => hsub t' (List.mem_cons_of_mem _ ht')) hnd.2
        (fun t' ht' hne' hmem => by
          rw [Array.toList_push] at hmem
          rcases List.mem_append.mp hmem with h' | h'
          · exact hnot t' (List.mem_cons_of_mem _ ht') hne' h'
          · have := List.mem_singleton.mp h'
            refine hnd.1 (List.mem_map.mpr ⟨t', List.mem_filter.mpr ⟨ht', ?_⟩, this⟩)
            simpa using hne') fi2
      rw [List.foldl_cons, hstep, hf]
      refine ⟨h1, ?_⟩
      rw [h2, Array.toList_push]
      simp

theorem lab_len_le {pats : Array ByteArray} {N0 : NFA} (tw : TransWF N0 pats) {s : Nat} {buf : ByteArray}
    {lo hi : Nat} (h : N0.Lab s buf lo hi) : hi - lo ≤ N0.maxPatternLen := by
  obtain ⟨i, hi1, _, hsz, _⟩ := tw.inT s buf lo hi h
  have := tw.maxLen i hi1
  omega

theorem NFA.Lab.prefix {N0 : NFA} {s : Nat} {buf : ByteArray} {lo hi : Nat} (h : N0.Lab s buf lo hi) :
    ∀ m, m ≤ hi - lo → ∃ s', N0.Lab s' buf lo (lo + m) := by
  induction h with
  | start =>
    intro m hm
    have : m = 0 := by omega
    subst this
    exact ⟨_, NFA.Lab.start _ _⟩
  | @step s t buf lo hi h1 he ih =>
    intro m hm
    by_cases hmm : m ≤ hi - lo
    · exact ih m hmm
    · have e : lo + m = hi + 1 := by have := h1.le; omega
      exact ⟨t, by rw [e]; exact NFA.Lab.step h1 he⟩

theorem FI.congr_len {pats : Array ByteArray} {N0 : NFA} {d d' : Nat} {N : NFA}
    (h : ∀ s buf lo hi, N0.Lab s buf lo hi → lo < hi → (hi - lo ≤ d ↔ hi - lo ≤ d'))
    (fi : FI pats N0 d (fun _ => False) N) : FI pats N0 d' (fun _ => False) N := by
  refine fi.congr_d (fun s => ?_) (fun s buf lo hi hl => ?_) (fun s hs => hs.elim)
  · constructor
    · rintro (⟨buf, lo, hi, hl, hlt, hle⟩ | hf)
      · exact Or.inl ⟨buf, lo, hi, hl, hlt, (h _ _ _ _ hl hlt).mp hle⟩
      · exact Or.inr hf
    · rintro (⟨buf, lo, hi, hl, hlt, hle⟩ | hf)
      · exact Or.inl ⟨buf, lo, hi, hl, hlt, (h _ _ _ _ hl hlt).mpr hle⟩
      · exact Or.inr hf
  · constructor
    · rintro ⟨hlt, h1 | ⟨_, hf⟩⟩
      · exact ⟨hlt, Or.inl ((h _ _ _ _ hl hlt).mp h1)⟩
      · exact hf.elim
    · rintro ⟨hlt, h1 | ⟨_, hf⟩⟩
      · exact ⟨hlt, Or.inl ((h _ _ _ _ hl hlt).mpr h1)⟩
      · exact hf.elim

/-- When the states of `d + 1` bytes are exactly `next`, the states of `next` are done. -/
theorem FI.advance {pats : Array ByteArray} {N0 : NFA} {d : Nat} {N : NFA} {next : Array Nat}
    (hchar : ∀ q, q ∈ next.toList ↔ PL N0 (d + 1) q) (fi : FI pats N0 d (fun s => s ∈ next.toList) N) :
    FI pats N0 (d + 1) (fun _ => False) N := by
  refine fi.congr_d (fun s => ?_) (fun s buf lo hi hl => ?_) (fun s hs => hs.elim)
  · constructor
    · rintro (⟨buf, lo, hi, hl, hlt, hle⟩ | hmem)
      · exact Or.inl ⟨buf, lo, hi, hl, hlt, by omega⟩
      · obtain ⟨buf, lo, hi, hl, hlen⟩ := (hchar s).mp hmem
        exact Or.inl ⟨buf, lo, hi, hl, by omega, by omega⟩
    · rintro (⟨buf, lo, hi, hl, hlt, hle⟩ | hf)
      · by_cases hh : hi - lo ≤ d
        · exact Or.inl ⟨buf, lo, hi, hl, hlt, hh⟩
        · exact Or.inr ((hchar s).mpr ⟨buf, lo, hi, hl, by omega⟩)
      · exact hf.elim
  · constructor
    · rintro ⟨hlt, h1 | ⟨h1, _⟩⟩
      · exact ⟨hlt, Or.inl (by omega)⟩
      · exact ⟨hlt, Or.inl (by omega)⟩
    · rintro ⟨hlt, h1 | ⟨_, hf⟩⟩
      · by_cases hh : hi - lo ≤ d
        · exact ⟨hlt, Or.inl hh⟩
        · exact ⟨hlt, Or.inr ⟨by omega, (hchar s).mpr ⟨buf, lo, hi, hl, by omega⟩⟩⟩
      · exact hf.elim



/-! part 10: the levels, and `unshuffled_wf` -/

theorem fillLevels_spec {pats : Array ByteArray} {N0 : NFA} (tw0 : TrieWF N0 pats) (hpos : 0 < pats.size)
    (hne : ∀ i, i < pats.size → 0 < pats[i]!.size) :
    ∀ (fuel d : Nat) (N : NFA) (level : Array Nat), 1 ≤ d → N0.maxPatternLen ≤ d + fuel →
      (∀ q, q ∈ level.toList ↔ PL N0 d q) → level.toList.Nodup →
      FI pats N0 d (fun _ => False) N →
      FI pats N0 N0.maxPatternLen (fun _ => False) (fillLevels N level fuel) := by
  have tw := tw0.trans
  intro fuel
  induction fuel with
  | zero =>
    intro d N level hd hM _ _ fi
    rw [fillLevels_zero]
    refine fi.congr_len (fun s buf lo hi hl hlt => ⟨fun _ => lab_len_le tw hl, fun _ => by omega⟩)
  | succ fuel ih =>
    intro d N level hd hM hchar hnd fi
    rw [fillLevels_succ]
    by_cases hemp : level.isEmpty = true
    · rw [ite_pos' hemp]
      have hnil : level.toList = [] := by
        have : level.toList.isEmpty = true := by simpa using hemp
        exact List.isEmpty_iff.mp this
      refine fi.congr_len (fun s buf lo hi hl hlt => ⟨fun _ => lab_len_le tw hl, fun _ => ?_⟩)
      apply Classical.byContradiction
      intro hgt
      obtain ⟨s', hs'⟩ := hl.prefix d (by omega)
      have := (hchar s').mpr ⟨buf, lo, lo + d, hs', by omega⟩
      rw [hnil] at this
      simp at this
    · rw [ite_neg' hemp]
      have hflat := flat_nodup tw0 hd level.toList hnd (fun p hp => (hchar p).mp hp)
      obtain ⟨h1, h2⟩ := outer_fold tw0 hpos hne hd level.toList N #[]
        (fun p hp => (hchar p).mp hp) hflat (fun x _ hx => by simp at hx)
        (fi.congrW (fun s => by simp))
      generalize hacc : level.toList.foldl parentStep (N, #[]) = acc at h1 h2 ⊢
      obtain ⟨N1, nx⟩ := acc
      dsimp only at h1 h2 ⊢
      rw [List.nil_append] at h2
      have hchar' : ∀ q, q ∈ nx.toList ↔ PL N0 (d + 1) q := by
        intro q; rw [h2]; exact level_char tw0 hd hchar q
      exact ih (d + 1) N1 nx (by omega) (by omega) hchar' (by rw [h2]; exact hflat) (h1.advance hchar')

theorem fill_fi {pats : Array ByteArray} {N0 : NFA} (tw0 : TrieWF N0 pats) (hpos : 0 < pats.size)
    (hne : ∀ i, i < pats.size → 0 < pats[i]!.size) :
    FI pats N0 N0.maxPatternLen (fun _ => False) (fillFailureTransitions N0) := by
  have tw := tw0.trans
  rw [fillFailureTransitions_eq]
  have hfi0 : FI pats N0 0 (fun s => s ∈ (#[] : Array Nat).toList) N0 :=
    ⟨Frame.refl N0, fun s _ => rfl, fun s buf lo hi hl hdn => by
      obtain ⟨hlt, h | ⟨_, h⟩⟩ := hdn
      · omega
      · simp at h, tw0.sorted, tw.fail_lt, fun s hs => by simp at hs⟩
  obtain ⟨h1, h2⟩ := root_fold tw0 hpos hne _ N0 #[] (fun t ht => ht) (rootKids_nodup tw0)
    (fun t _ _ hx => by simp at hx) hfi0
  generalize hacc : N0.states[N0.special.startUnanchoredId]!.sparse.toList.foldl
    (rootStep N0.special.startUnanchoredId) (N0, #[]) = acc at h1 h2 ⊢
  obtain ⟨N1, lv⟩ := acc
  dsimp only at h1 h2 ⊢
  rw [List.nil_append] at h2
  have hchar : ∀ q, q ∈ lv.toList ↔ PL N0 1 q := by
    intro q; rw [h2]; exact rootKids_char tw0 q
  have hnd : lv.toList.Nodup := by rw [h2]; exact rootKids_nodup tw0
  have hmx : N1.maxPatternLen = N0.maxPatternLen := h1.frame.mx
  have := fillLevels_spec tw0 hpos hne N1.maxPatternLen 1 N1 lv (Nat.le_refl _) (by omega) hchar hnd
    (h1.advance (d := 0) hchar)
  exact this

theorem unshuffled_wf_of {pats : Array ByteArray} {N0 : NFA} (tw0 : TrieWF N0 pats) (hpos : 0 < pats.size)
    (hne : ∀ i, i < pats.size → 0 < pats[i]!.size) :
    FailWF (closeStartStateLoopForLeftmost (fillFailureTransitions N0)) pats := by
  have tw := tw0.trans
  have fi := fill_fi tw0 hpos hne
  generalize fillFailureTransitions N0 = Nf at fi
  have hlab0 : N0.Lab N0.special.startUnanchoredId ByteArray.empty 0 0 := NFA.Lab.start _ _
  have hroot : Nf.states[Nf.special.startUnanchoredId]!.«matches» = #[] := by
    rw [fi.frame.special]
    have hm := fi.matSpec_le tw0 hne hlab0 (d := N0.maxPatternLen) (by omega)
    cases hh : Nf.states[N0.special.startUnanchoredId]!.«matches» with
    | mk l =>
      cases l with
      | nil => rfl
      | cons a l =>
        have := (hm a).mp (by rw [hh]; simp)
        obtain ⟨h1, _, c, hc1, hc2, _⟩ := this
        have := hne a h1
        omega
  have hclose : closeStartStateLoopForLeftmost Nf = Nf := by
    unfold closeStartStateLoopForLeftmost
    dsimp only
    have : Nf.states[Nf.special.startUnanchoredId]!.isMatch = false := by
      simp [State.isMatch, hroot]
    simp [this]
  rw [hclose]
  exact
    { trans := fi.transWF tw
      fail := fun s buf lo hi hl hlt =>
        (fi.right s buf lo hi ((fi.frame.lab _ _ _ _).mp hl)
          ⟨hlt, Or.inl (lab_len_le tw ((fi.frame.lab _ _ _ _).mp hl))⟩).1
      «matches» := fun s buf lo hi hl i =>
        fi.matSpec_le tw0 hne ((fi.frame.lab _ _ _ _).mp hl) (lab_len_le tw ((fi.frame.lab _ _ _ _).mp hl)) i
      sorted := fi.sorted }

/-- P18.6e: the failure transitions. -/
theorem unshuffled_wf (pats : Array ByteArray) (hpos : 0 < pats.size)
    (hne : ∀ i, i < pats.size → 0 < pats[i]!.size) : FailWF (NFA.unshuffled pats) pats := by
  unfold NFA.unshuffled
  exact unshuffled_wf_of (trie_wf pats hpos hne) hpos hne

/-- info: 'Leangrep.AhoCorasick.Nfa.Noncontiguous.unshuffled_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms unshuffled_wf


/-! P18.6f helpers, part 1: the swaps -/

theorem arr_get!_swap {α : Type} [Inhabited α] (xs : Array α) (i j k : Nat) (hi : i < xs.size)
    (hj : j < xs.size) :
    (xs.swapIfInBounds i j)[k]! = if k = i then xs[j]! else if k = j then xs[i]! else xs[k]! := by
  by_cases hk : k < xs.size
  · have h2 : k < (xs.swapIfInBounds i j).size := by simpa using hk
    rw [getElem!_pos _ k h2, Array.getElem_swapIfInBounds h2]
    by_cases h1 : k = i
    · simp [h1, hj]
    · by_cases h2' : k = j
      · subst h2'
        by_cases hji : k = i
        · exact absurd hji h1
        · simp [hji, hi]
      · simp [h1, h2', getElem!_pos xs k hk]
  · have h2 : ¬ k < (xs.swapIfInBounds i j).size := by simpa using hk
    rw [getElem!_neg _ k h2]
    have h3 : k ≠ i := by omega
    have h4 : k ≠ j := by omega
    rw [ite_neg' h3, ite_neg' h4, getElem!_neg xs k hk]

/-- `M` is a permutation of `[0, n)` with inverse `σ`. -/
structure PI (n : Nat) (M : Array Nat) (σ : Nat → Nat) : Prop where
  size : M.size = n
  fwd : ∀ i, i < n → M[i]! < n ∧ σ M[i]! = i
  bwd : ∀ s, s < n → σ s < n ∧ M[σ s]! = s

theorem PI.swap {n : Nat} {M : Array Nat} {σ : Nat → Nat} (h : PI n M σ) {p q : Nat} (hp : p < n)
    (hq : q < n) :
    PI n (M.swapIfInBounds p q) (fun s => if σ s = p then q else if σ s = q then p else σ s) := by
  have hM : ∀ k, (M.swapIfInBounds p q)[k]! = if k = p then M[q]! else if k = q then M[p]! else M[k]! :=
    fun k => arr_get!_swap M p q k (by have := h.size; omega) (by have := h.size; omega)
  refine ⟨by simp [h.size], fun i hi => ?_, fun s hs => ?_⟩
  · rw [hM i]
    have hfp := h.fwd p hp
    have hfq := h.fwd q hq
    have hfi := h.fwd i hi
    by_cases h1 : i = p
    · rw [ite_pos' h1]
      refine ⟨hfq.1, ?_⟩
      simp only [hfq.2]
      by_cases h3 : q = p <;> simp [h3] <;> omega
    · rw [ite_neg' h1]
      by_cases h2 : i = q
      · rw [ite_pos' h2]
        refine ⟨hfp.1, ?_⟩
        simp only [hfp.2]
        by_cases h3 : p = q <;> simp <;> omega
      · rw [ite_neg' h2]
        refine ⟨hfi.1, ?_⟩
        simp only [hfi.2]
        simp [h1, h2]
  · have hb := h.bwd s hs
    by_cases h1 : σ s = p
    · simp only [h1, ite_true]
      refine ⟨hq, ?_⟩
      rw [hM q]
      by_cases h3 : q = p
      · rw [ite_pos' h3, h3, ← h1]; exact hb.2
      · rw [ite_neg' h3, ite_pos' rfl, ← h1]; exact hb.2
    · simp only [h1, ite_false]
      by_cases h2 : σ s = q
      · simp only [h2, ite_true]
        refine ⟨hp, ?_⟩
        rw [hM p, ite_pos' rfl, ← h2]; exact hb.2
      · simp only [h2, ite_false]
        refine ⟨hb.1, ?_⟩
        rw [hM, ite_neg' h1, ite_neg' h2]; exact hb.2

/-! P18.6f helpers, part 2: the swap phase of `shuffle` -/

/-- One step of the first loop of `shuffle`. -/
def shStep (acc : Remapper × NFA × Nat) (sid : Nat) : Remapper × NFA × Nat :=
  match acc with
  | (remapper, nfa, nextAvail) =>
    if sid < 4 || !nfa.states[sid]!.isMatch then (remapper, nfa, nextAvail)
    else
      let (remapper, nfa) := remapper.swap nfa sid nextAvail
      (remapper, nfa, nextAvail + 1)

/-- The two swaps that put the start states last. -/
def sw2 (oldUid oldAid : Nat) (R1 : Remapper) (C1 : NFA) (a : Nat) : Remapper × NFA :=
  let s1 := R1.swap C1 oldAid (a - 1)
  s1.1.swap s1.2 oldUid (a - 2)

/-- What `shuffle` does after its first loop. -/
def shTail (oldUid oldAid : Nat) (acc : Remapper × NFA × Nat) : NFA :=
  let a := acc.2.2
  let s2 := sw2 oldUid oldAid acc.1 acc.2.1 a
  let C4 := { s2.2 with special := { s2.2.special with
      maxMatchId := if s2.2.states[a - 1]!.isMatch then a - 1 else a - 3,
      startUnanchoredId := a - 2, startAnchoredId := a - 1 } }
  s2.1.remap C4

theorem shuffle_eq (N : NFA) :
    shuffle N = shTail N.special.startUnanchoredId N.special.startAnchoredId
      ((List.range N.states.size).foldl shStep (Remapper.new N, N, 4)) := rfl

/-- `C` is `N` with some states swapped, `R` remembers how. -/
structure RI (N : NFA) (R : Remapper) (C : NFA) (σ : Nat → Nat) : Prop where
  perm : PI N.states.size R.map σ
  size : C.states.size = N.states.size
  dense : C.dense = N.dense
  pl : C.patternLens = N.patternLens
  mx : C.maxPatternLen = N.maxPatternLen
  bc : C.byteClasses = N.byteClasses
  special : C.special = N.special
  rel : ∀ i, i < N.states.size → C.states[i]! = N.states[R.map[i]!]!

theorem RI.swap {N : NFA} {R : Remapper} {C : NFA} {σ : Nat → Nat} (h : RI N R C σ) {p q : Nat}
    (hp : p < N.states.size) (hq : q < N.states.size) :
    (∃ σ', RI N (R.swap C p q).1 (R.swap C p q).2 σ') ∧
    (∀ i, (R.swap C p q).1.map[i]! =
      if i = p then R.map[q]! else if i = q then R.map[p]! else R.map[i]!) ∧
    (∀ i, (R.swap C p q).2.states[i]! =
      if i = p then C.states[q]! else if i = q then C.states[p]! else C.states[i]!) := by
  have hRs := h.perm.size
  have hCp : p < C.states.size := by rw [h.size]; exact hp
  have hCq : q < C.states.size := by rw [h.size]; exact hq
  by_cases hpq : p = q
  · subst hpq
    have e : R.swap C p p = (R, C) := by simp [Remapper.swap]
    rw [e]
    refine ⟨⟨σ, h⟩, fun i => ?_, fun i => ?_⟩
    · by_cases hi : i = p <;> simp [hi]
    · by_cases hi : i = p <;> simp [hi]
  · have e : R.swap C p q = (⟨R.map.swapIfInBounds p q⟩, C.swapStates p q) := by
      simp [Remapper.swap, hpq]
    rw [e]
    have hps := h.perm.swap hp hq
    have hM : ∀ i, (R.map.swapIfInBounds p q)[i]! =
        if i = p then R.map[q]! else if i = q then R.map[p]! else R.map[i]! :=
      fun i => arr_get!_swap R.map p q i (by omega) (by omega)
    have hS : ∀ i, (C.swapStates p q).states[i]! =
        if i = p then C.states[q]! else if i = q then C.states[p]! else C.states[i]! :=
      fun i => arr_get!_swap C.states p q i hCp hCq
    refine ⟨⟨_, ⟨hps, ?_, h.dense, h.pl, h.mx, h.bc, h.special, ?_⟩⟩, hM, hS⟩
    · simp [NFA.swapStates, h.size]
    · intro i hi
      rw [hS i]
      show _ = N.states[(R.map.swapIfInBounds p q)[i]!]!
      rw [hM i]
      by_cases h1 : i = p
      · simp only [h1, ite_true]; exact h.rel q hq
      · by_cases h2 : i = q
        · have hqp : ¬ q = p := fun e => hpq e.symm
          simp only [h2, hqp, ite_true, ite_false]; exact h.rel p hp
        · simp only [h1, h2, ite_false]; exact h.rel i hi

/-- The first loop after `k` states. -/
structure Q (N : NFA) (k : Nat) (R : Remapper) (C : NFA) (a : Nat) : Prop where
  ri : ∃ σ, RI N R C σ
  fix : ∀ i, (i < 4 ∨ k ≤ i) → i < N.states.size → R.map[i]! = i
  a4 : 4 ≤ a
  ale : a ≤ max 4 k
  mt : ∀ i, 4 ≤ i → i < a → C.states[i]!.isMatch = true
  nm : ∀ i, a ≤ i → i < k → C.states[i]!.isMatch = false

theorem range_get! {n i : Nat} (hi : i < n) : (Array.range n)[i]! = i := by
  rw [getElem!_pos _ i (by simpa using hi)]; simp

theorem shStep_skip (R : Remapper) (C : NFA) (a k : Nat)
    (hc : (decide (k < 4) || !C.states[k]!.isMatch) = true) : shStep (R, C, a) k = (R, C, a) := by
  simp only [shStep, hc, ite_true]

theorem shStep_swap (R : Remapper) (C : NFA) (a k : Nat)
    (hc : ¬ (decide (k < 4) || !C.states[k]!.isMatch) = true) :
    shStep (R, C, a) k = ((R.swap C k a).1, (R.swap C k a).2, a + 1) := by
  have hc' : (decide (k < 4) || !C.states[k]!.isMatch) = false := by simpa using hc
  simp only [shStep, hc']
  rfl

theorem Q.zero (N : NFA) : Q N 0 (Remapper.new N) N 4 := by
  refine ⟨⟨fun s => s, ⟨?_, ?_, ?_⟩, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩, ?_, Nat.le_refl _, by simp, ?_, ?_⟩
  · simp [Remapper.new]
  · intro i hi
    have : (Remapper.new N).map[i]! = i := range_get! hi
    simp [this, hi]
  · intro s hs
    have : (Remapper.new N).map[s]! = s := range_get! hs
    simp [this, hs]
  · intro i hi
    show N.states[i]! = N.states[(Array.range N.states.size)[i]!]!
    rw [range_get! hi]
  · intro i _ hi'
    show (Array.range N.states.size)[i]! = i
    exact range_get! hi'
  · intro i h1 h2; omega
  · intro i h1 h2; omega

theorem Q.skip {N : NFA} {k : Nat} {R : Remapper} {C : NFA} {a : Nat} (h : Q N k R C a)
    (hc : (decide (k < 4) || !C.states[k]!.isMatch) = true) : Q N (k + 1) R C a := by
  refine ⟨h.ri, fun i h1 h2 => h.fix i (by omega) h2, h.a4, by have := h.ale; omega, h.mt,
    fun i h1 h2 => ?_⟩
  by_cases hik : i = k
  · subst hik
    have := h.a4
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
    rcases hc with hc | hc
    · omega
    · exact hc
  · exact h.nm i h1 (by omega)

theorem Q.swap {N : NFA} {k : Nat} {R : Remapper} {C : NFA} {a : Nat} (h : Q N k R C a)
    (hk : k < N.states.size)
    (hc : ¬ (decide (k < 4) || !C.states[k]!.isMatch) = true) :
    Q N (k + 1) (R.swap C k a).1 (R.swap C k a).2 (a + 1) := by
  obtain ⟨⟨σ, hri⟩, hfix, ha4, hale, hmt, hnm⟩ := h
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or, Nat.not_lt] at hc
  obtain ⟨hk4, hcm⟩ := hc
  have hmatch : C.states[k]!.isMatch = true := by simpa using hcm
  have han : a < N.states.size := by omega
  obtain ⟨⟨σ', hri'⟩, hM, hS⟩ := hri.swap hk han
  refine ⟨⟨σ', hri'⟩, fun i h1 h2 => ?_, by omega, by omega, fun i h1 h2 => ?_, fun i h1 h2 => ?_⟩
  · rw [hM i]
    have h3 : i ≠ k := by omega
    have h4 : i ≠ a := by omega
    rw [ite_neg' h3, ite_neg' h4]
    exact hfix i (by omega) h2
  · rw [hS i]
    by_cases h3 : i = k
    · simp only [h3, ite_true]
      have : k = a := by omega
      subst this
      exact hmatch
    · rw [ite_neg' h3]
      by_cases h4 : i = a
      · simp only [h4, ite_true]; subst h4; exact hmatch
      · rw [ite_neg' h4]; exact hmt i h1 (by omega)
  · rw [hS i]
    by_cases h3 : i = k
    · simp only [h3, ite_true]
      exact hnm a (Nat.le_refl _) (by omega)
    · rw [ite_neg' h3]
      have h4 : i ≠ a := by omega
      rw [ite_neg' h4]; exact hnm i (by omega) (by omega)

theorem Q.fold {N : NFA} :
    ∀ k, k ≤ N.states.size → Q N k ((List.range k).foldl shStep (Remapper.new N, N, 4)).1
      ((List.range k).foldl shStep (Remapper.new N, N, 4)).2.1
      ((List.range k).foldl shStep (Remapper.new N, N, 4)).2.2 := by
  intro k
  induction k with
  | zero => intro _; exact Q.zero N
  | succ k ih =>
    intro hk
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have ih' := ih (by omega)
    generalize (List.range k).foldl shStep (Remapper.new N, N, 4) = acc at ih' ⊢
    obtain ⟨R, C, a⟩ := acc
    by_cases hc : (decide (k < 4) || !C.states[k]!.isMatch) = true
    · rw [shStep_skip R C a k hc]; exact ih'.skip hc
    · rw [shStep_swap R C a k hc]; exact ih'.swap (by omega) hc

/-- the swap of two positions as a map of positions -/
def gsw (p q i : Nat) : Nat := if i = p then q else if i = q then p else i

theorem ga (a n i : Nat) (h4 : 4 ≤ a) (han : a ≤ n) (h2 : 2 ≤ i) (hin : i < n) :
    2 ≤ gsw 3 (a - 1) (gsw 2 (a - 2) i) ∧ gsw 3 (a - 1) (gsw 2 (a - 2) i) < n ∧
    ((4 ≤ gsw 3 (a - 1) (gsw 2 (a - 2) i) ∧ gsw 3 (a - 1) (gsw 2 (a - 2) i) < a) ↔ i < a - 2) := by
  simp only [gsw]
  repeat' split
  all_goals omega

theorem ite_gsw {α : Type} (f : Nat → α) (p q i : Nat) :
    (if i = p then f q else if i = q then f p else f i) = f (gsw p q i) := by
  unfold gsw
  by_cases hp' : i = p
  · simp [hp']
  · by_cases hq' : i = q
    · subst hq'; simp [hp']
    · simp [hp', hq']

theorem RI.swap' {N : NFA} {R : Remapper} {C : NFA} {σ : Nat → Nat} (h : RI N R C σ) {p q : Nat}
    (hp : p < N.states.size) (hq : q < N.states.size) :
    (∃ σ', RI N (R.swap C p q).1 (R.swap C p q).2 σ') ∧
    (∀ i, (R.swap C p q).1.map[i]! = R.map[gsw p q i]!) ∧
    (∀ i, (R.swap C p q).2.states[i]! = C.states[gsw p q i]!) := by
  obtain ⟨h1, h2, h3⟩ := h.swap hp hq
  refine ⟨h1, fun i => ?_, fun i => ?_⟩
  · rw [h2 i]; exact ite_gsw (fun j => R.map[j]!) p q i
  · rw [h3 i]; exact ite_gsw (fun j => C.states[j]!) p q i

/-- What the two last swaps of `shuffle` do. -/
theorem tail_swaps {N : NFA} {R1 : Remapper} {C1 : NFA} {a : Nat} (hQ : Q N N.states.size R1 C1 a)
    (hn : 4 ≤ N.states.size) (hnm2 : N.states[2]!.isMatch = false)
    (hnm3 : N.states[3]!.isMatch = false) :
    (∃ σ, RI N (sw2 2 3 R1 C1 a).1 (sw2 2 3 R1 C1 a).2 σ) ∧ a ≤ N.states.size ∧
      (sw2 2 3 R1 C1 a).1.map[0]! = 0 ∧ (sw2 2 3 R1 C1 a).1.map[1]! = 1 ∧
      (sw2 2 3 R1 C1 a).1.map[a - 2]! = 2 ∧ (sw2 2 3 R1 C1 a).1.map[a - 1]! = 3 ∧
      (∀ i, 2 ≤ i → i < N.states.size →
        (sw2 2 3 R1 C1 a).2.states[i]!.isMatch = decide (i < a - 2)) := by
  unfold sw2
  obtain ⟨⟨σ, hri⟩, hfix, ha4, hale, hmt, hnm⟩ := hQ
  have han : a ≤ N.states.size := by have := hale; omega
  obtain ⟨⟨σ1, hri1⟩, hM1, hS1⟩ := hri.swap' (p := 3) (q := a - 1) (by omega) (by omega)
  obtain ⟨⟨σ2, hri2⟩, hM2, hS2⟩ := hri1.swap' (p := 2) (q := a - 2) (by omega) (by omega)
  have hm1 : ∀ j, 2 ≤ j → j < N.states.size → C1.states[j]!.isMatch = decide (4 ≤ j ∧ j < a) := by
    intro j h2 hj
    by_cases h4 : 4 ≤ j
    · by_cases hja : j < a
      · rw [hmt j h4 hja]; simp [h4, hja]
      · rw [hnm j (by omega) (by omega)]; simp [h4, hja]
    · have : j = 2 ∨ j = 3 := by omega
      have hf : j < 4 := by omega
      rw [hri.rel j hj, hfix j (Or.inl hf) hj]
      rcases this with rfl | rfl
      · rw [hnm2]; simp
      · rw [hnm3]; simp
  have e0 : gsw 3 (a - 1) (gsw 2 (a - 2) 0) = 0 := by
    simp only [gsw]; repeat' split
    all_goals first | omega | (simp_all; done) | (simp_all; omega)
  have e1 : gsw 3 (a - 1) (gsw 2 (a - 2) 1) = 1 := by
    simp only [gsw]; repeat' split
    all_goals first | omega | (simp_all; done) | (simp_all; omega)
  have e2 : gsw 3 (a - 1) (gsw 2 (a - 2) (a - 2)) = 2 := by
    simp only [gsw]; repeat' split
    all_goals first | omega | (simp_all; done) | (simp_all; omega)
  have e3 : gsw 3 (a - 1) (gsw 2 (a - 2) (a - 1)) = 3 := by
    simp only [gsw]; repeat' split
    all_goals first | omega | (simp_all; done) | (simp_all; omega)
  refine ⟨⟨σ2, hri2⟩, han, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hM2 0, hM1, e0]; exact hfix 0 (Or.inl (by omega)) (by omega)
  · rw [hM2 1, hM1, e1]; exact hfix 1 (Or.inl (by omega)) (by omega)
  · rw [hM2 (a - 2), hM1, e2]; exact hfix 2 (Or.inl (by omega)) (by omega)
  · rw [hM2 (a - 1), hM1, e3]; exact hfix 3 (Or.inl (by omega)) (by omega)
  · intro i h2 hi
    rw [hS2 i, hS1]
    obtain ⟨g1, g2, g3⟩ := ga a N.states.size i ha4 han h2 hi
    rw [hm1 _ g1 g2]
    exact decide_eq_decide.mpr g3

/-! P18.6f helpers, part 3: the rewrite of every ID (`Remapper.remap`, `NFA.remap`) -/

/-- A state with its failure state and its transitions' targets renamed. -/
def renSt (f : Nat → Nat) (s : State) : State :=
  { s with fail := f s.fail, sparse := s.sparse.map fun t => { t with next := f t.next } }

/-- One state of `NFA.remap`'s loop. -/
def remStep (alen : Nat) (f : Nat → Nat) (acc : Array State × Array Nat) (i : Nat) :
    Array State × Array Nat :=
  (acc.1.modify i (renSt f),
    if acc.1[i]!.dense != 0 then
      (List.range alen).foldl (fun dense c => dense.modify (acc.1[i]!.dense + c) f) acc.2
    else acc.2)

theorem remap_eq (X : NFA) (f : Nat → Nat) :
    X.remap f = { X with
      states := ((List.range X.states.size).foldl (remStep (alphabetLen X.byteClasses) f)
        (X.states, X.dense)).1,
      dense := ((List.range X.states.size).foldl (remStep (alphabetLen X.byteClasses) f)
        (X.states, X.dense)).2 } := rfl

theorem remapper_remap_eq (R : Remapper) (X : NFA) :
    R.remap X = X.remap (fun sid =>
      ((List.range R.map.size).foldl (fun inv i => inv.set! R.map[i]! i)
        (Array.replicate R.map.size 0))[sid]!) := rfl

theorem inv_fold {n : Nat} {M : Array Nat} {σ : Nat → Nat} (h : PI n M σ) :
    ∀ k, k ≤ n → ((List.range k).foldl (fun inv i => inv.set! M[i]! i) (Array.replicate n 0)).size = n ∧
      ∀ i, i < k → ((List.range k).foldl (fun inv i => inv.set! M[i]! i)
        (Array.replicate n 0))[M[i]!]! = i := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    obtain ⟨h1, h2⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range k).foldl (fun inv i => inv.set! M[i]! i) (Array.replicate n 0) = inv at h1 h2 ⊢
    have hk' := h.fwd k (by omega)
    refine ⟨by simp [h1], fun i hi => ?_⟩
    rw [arr_get!_set!]
    by_cases hik : i = k
    · subst hik; rw [ite_pos' ⟨rfl, by omega⟩]
    · have hne : M[k]! ≠ M[i]! := by
        intro e
        have := (h.fwd i (by omega)).2
        rw [← e, hk'.2] at this
        omega
      rw [ite_neg' (fun e => hne e.1)]
      exact h2 i (by omega)

theorem inv_spec {n : Nat} {M : Array Nat} {σ : Nat → Nat} (h : PI n M σ) (s : Nat) (hs : s < n) :
    ((List.range M.size).foldl (fun inv i => inv.set! M[i]! i)
      (Array.replicate M.size 0))[s]! = σ s := by
  have hsz := h.size
  have := (inv_fold h n (Nat.le_refl _)).2 (σ s) (h.bwd s hs).1
  rw [(h.bwd s hs).2] at this
  rw [hsz]; exact this

theorem row_fold (f : Nat → Nat) (hf0 : f 0 = 0) (d : Nat) :
    ∀ (alen : Nat) (D : Array Nat),
      ((List.range alen).foldl (fun dense c => dense.modify (d + c) f) D).size = D.size ∧
      ∀ x, ((List.range alen).foldl (fun dense c => dense.modify (d + c) f) D)[x]! =
        if d ≤ x ∧ x < d + alen then f D[x]! else D[x]! := by
  intro alen
  induction alen with
  | zero => intro D; exact ⟨by simp, fun x => by simp only [List.range_zero, List.foldl_nil]; rw [ite_neg' (by omega)]⟩
  | succ alen ih =>
    intro D
    obtain ⟨h1, h2⟩ := ih D
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range alen).foldl (fun dense c => dense.modify (d + c) f) D = G at h1 h2 ⊢
    refine ⟨by simp [h1], fun x => ?_⟩
    rw [arr_get!_modify]
    by_cases hx : d + alen = x
    · subst hx
      by_cases hs : d + alen < G.size
      · rw [ite_pos' ⟨rfl, hs⟩, h2, ite_neg' (by omega), ite_pos' ⟨by omega, by omega⟩]
      · rw [ite_neg' (fun e => hs e.2), h2, ite_neg' (by omega), ite_pos' ⟨by omega, by omega⟩]
        have : ¬ d + alen < D.size := by omega
        rw [getElem!_neg D _ this]
        simp [hf0]
    · rw [ite_neg' (fun e => hx e.1), h2]
      by_cases hr : d ≤ x ∧ x < d + alen
      · rw [ite_pos' hr, ite_pos' ⟨hr.1, by omega⟩]
      · rw [ite_neg' hr, ite_neg' (by omega)]

/-- The loop of `NFA.remap` after `k` states. -/
structure RF (X : NFA) (f : Nat → Nat) (k : Nat) (acc : Array State × Array Nat) : Prop where
  ssz : acc.1.size = X.states.size
  st : ∀ i, acc.1[i]! = if i < k then renSt f X.states[i]! else X.states[i]!
  dsz : acc.2.size = X.dense.size
  dn : ∀ x, acc.2[x]! =
    if (∃ s, s < k ∧ X.states[s]!.dense ≠ 0 ∧ X.states[s]!.dense ≤ x ∧
        x < X.states[s]!.dense + alphabetLen X.byteClasses)
    then f X.dense[x]! else X.dense[x]!

theorem RF.zero (X : NFA) (f : Nat → Nat) : RF X f 0 (X.states, X.dense) :=
  ⟨rfl, fun i => by simp, rfl, fun x => by simp⟩

theorem RF.step {X : NFA} {f : Nat → Nat} (hf0 : f 0 = 0)
    (hd : ∀ i j, i < X.states.size → j < X.states.size → i ≠ j → X.states[i]!.dense ≠ 0 →
      X.states[j]!.dense ≠ 0 →
      X.states[i]!.dense + alphabetLen X.byteClasses ≤ X.states[j]!.dense ∨
      X.states[j]!.dense + alphabetLen X.byteClasses ≤ X.states[i]!.dense)
    {k : Nat} {acc : Array State × Array Nat} (h : RF X f k acc) (hk : k < X.states.size) :
    RF X f (k + 1) (remStep (alphabetLen X.byteClasses) f acc k) := by
  have hk0 : acc.1[k]! = X.states[k]! := by rw [h.st k, ite_neg' (by omega)]
  unfold remStep
  rw [hk0]
  refine ⟨?_, fun i => ?_, ?_, fun x => ?_⟩
  · simp [h.ssz]
  · rw [arr_get!_modify]
    by_cases hik : k = i
    · subst hik
      rw [ite_pos' ⟨rfl, by rw [h.ssz]; exact hk⟩, ite_pos' (by omega), hk0]
    · rw [ite_neg' (fun e => hik e.1), h.st i]
      by_cases hi : i < k
      · rw [ite_pos' hi, ite_pos' (by omega)]
      · rw [ite_neg' hi, ite_neg' (by omega)]
  · by_cases hdd : (X.states[k]!.dense != 0) = true
    · rw [ite_pos' hdd, (row_fold f hf0 _ _ _).1, h.dsz]
    · rw [ite_neg' hdd, h.dsz]
  · by_cases hdd : (X.states[k]!.dense != 0) = true
    · have hd0 : X.states[k]!.dense ≠ 0 := by simpa using hdd
      rw [ite_pos' hdd, (row_fold f hf0 _ _ _).2 x]
      by_cases hc : X.states[k]!.dense ≤ x ∧ x < X.states[k]!.dense + alphabetLen X.byteClasses
      · rw [ite_pos' hc, h.dn x]
        have hnone : ¬ (∃ s, s < k ∧ X.states[s]!.dense ≠ 0 ∧ X.states[s]!.dense ≤ x ∧
            x < X.states[s]!.dense + alphabetLen X.byteClasses) := by
          rintro ⟨s, hsk, hs0, hs1, hs2⟩
          rcases hd s k (by omega) hk (by omega) hs0 hd0 with h3 | h3 <;> omega
        rw [ite_neg' hnone, ite_pos' ⟨k, by omega, hd0, hc.1, hc.2⟩]
      · rw [ite_neg' hc, h.dn x]
        have : (∃ s, s < k + 1 ∧ X.states[s]!.dense ≠ 0 ∧ X.states[s]!.dense ≤ x ∧
            x < X.states[s]!.dense + alphabetLen X.byteClasses) ↔
            (∃ s, s < k ∧ X.states[s]!.dense ≠ 0 ∧ X.states[s]!.dense ≤ x ∧
            x < X.states[s]!.dense + alphabetLen X.byteClasses) := by
          constructor
          · rintro ⟨s, hs, h1, h2, h3⟩
            by_cases hsk : s = k
            · subst hsk; exact absurd ⟨h2, h3⟩ hc
            · exact ⟨s, by omega, h1, h2, h3⟩
          · rintro ⟨s, hs, h1⟩; exact ⟨s, by omega, h1⟩
        by_cases hex : ∃ s, s < k ∧ X.states[s]!.dense ≠ 0 ∧ X.states[s]!.dense ≤ x ∧
            x < X.states[s]!.dense + alphabetLen X.byteClasses
        · rw [ite_pos' hex, ite_pos' (this.mpr hex)]
        · rw [ite_neg' hex, ite_neg' (fun h' => hex (this.mp h'))]
    · have hd0 : X.states[k]!.dense = 0 := by simpa using hdd
      rw [ite_neg' hdd, h.dn x]
      have : (∃ s, s < k + 1 ∧ X.states[s]!.dense ≠ 0 ∧ X.states[s]!.dense ≤ x ∧
            x < X.states[s]!.dense + alphabetLen X.byteClasses) ↔
            (∃ s, s < k ∧ X.states[s]!.dense ≠ 0 ∧ X.states[s]!.dense ≤ x ∧
            x < X.states[s]!.dense + alphabetLen X.byteClasses) := by
        constructor
        · rintro ⟨s, hs, h1, h2, h3⟩
          by_cases hsk : s = k
          · subst hsk; exact absurd hd0 h1
          · exact ⟨s, by omega, h1, h2, h3⟩
        · rintro ⟨s, hs, h1⟩; exact ⟨s, by omega, h1⟩
      by_cases hex : ∃ s, s < k ∧ X.states[s]!.dense ≠ 0 ∧ X.states[s]!.dense ≤ x ∧
          x < X.states[s]!.dense + alphabetLen X.byteClasses
      · rw [ite_pos' hex, ite_pos' (this.mpr hex)]
      · rw [ite_neg' hex, ite_neg' (fun h' => hex (this.mp h'))]

theorem RF.fold {X : NFA} {f : Nat → Nat} (hf0 : f 0 = 0)
    (hd : ∀ i j, i < X.states.size → j < X.states.size → i ≠ j → X.states[i]!.dense ≠ 0 →
      X.states[j]!.dense ≠ 0 →
      X.states[i]!.dense + alphabetLen X.byteClasses ≤ X.states[j]!.dense ∨
      X.states[j]!.dense + alphabetLen X.byteClasses ≤ X.states[i]!.dense) :
    ∀ k, k ≤ X.states.size →
      RF X f k ((List.range k).foldl (remStep (alphabetLen X.byteClasses) f) (X.states, X.dense)) := by
  intro k
  induction k with
  | zero => intro _; exact RF.zero X f
  | succ k ih =>
    intro hk
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact (ih (by omega)).step hf0 hd (by omega)

/-! P18.6f helpers, part 4: the shuffle renames the states -/

/-- What `shuffle` needs of its input (all of it is true of `NFA.unshuffled`, `lay_unshuffled`). -/
structure Lay (N : NFA) : Prop where
  uid : N.special.startUnanchoredId = 2
  aid : N.special.startAnchoredId = 3
  size4 : 4 ≤ N.states.size
  aid_nm : N.states[3]!.isMatch = false
  mono : ∀ b : UInt8, (N.byteClasses.get b).toNat < alphabetLen N.byteClasses
  disj : ∀ i j, i < N.states.size → j < N.states.size → i ≠ j → N.states[i]!.dense ≠ 0 →
    N.states[j]!.dense ≠ 0 →
    N.states[i]!.dense + alphabetLen N.byteClasses ≤ N.states[j]!.dense ∨
    N.states[j]!.dense + alphabetLen N.byteClasses ≤ N.states[i]!.dense

/-- `S` is `N` with the state `s` moved to `π s` (`τ` is the inverse) and every ID renamed by `π`. -/
structure Ren (N S : NFA) (π τ : Nat → Nat) : Prop where
  size : S.states.size = N.states.size
  size4 : 4 ≤ N.states.size
  πlt : ∀ s, s < N.states.size → π s < N.states.size
  τlt : ∀ i, i < N.states.size → τ i < N.states.size
  ππ : ∀ s, s < N.states.size → τ (π s) = s
  ττ : ∀ i, i < N.states.size → π (τ i) = i
  π0 : π 0 = 0
  π1 : π 1 = 1
  st : ∀ i, i < N.states.size → S.states[i]! = renSt π N.states[τ i]!
  drow : ∀ s, s < N.states.size → N.states[s]!.dense ≠ 0 → ∀ x : Nat, N.states[s]!.dense ≤ x →
    x < N.states[s]!.dense + alphabetLen N.byteClasses → S.dense[x]! = π N.dense[x]!
  dany : ∀ x : Nat, S.dense[x]! = π N.dense[x]! ∨ S.dense[x]! = N.dense[x]!
  dsz : S.dense.size = N.dense.size
  bc : S.byteClasses = N.byteClasses
  pl : S.patternLens = N.patternLens
  mx : S.maxPatternLen = N.maxPatternLen
  uid : S.special.startUnanchoredId = π N.special.startUnanchoredId
  mm : ∃ a, 4 ≤ a ∧ a ≤ N.states.size ∧ S.special.maxMatchId = a - 3 ∧
    ∀ i, 2 ≤ i → i < N.states.size → S.states[i]!.isMatch = decide (i < a - 2)

theorem shuffle_ren_aux (N : NFA) (lay : Lay N) (hnm2 : N.states[2]!.isMatch = false)
    {R1 : Remapper} {C1 : NFA} {a : Nat} (hQ : Q N N.states.size R1 C1 a) :
    ∃ π τ, Ren N (shTail 2 3 (R1, C1, a)) π τ := by
  obtain ⟨⟨σ, hri⟩, han, hm0, hm1, hmu, hma, hmatch⟩ :=
    tail_swaps hQ lay.size4 hnm2 lay.aid_nm
  have ha4 := hQ.a4
  unfold shTail
  dsimp only
  rw [remapper_remap_eq, remap_eq]
  generalize sw2 2 3 R1 C1 a = s2 at hri hm0 hm1 hmu hma hmatch ⊢
  obtain ⟨R3, C3⟩ := s2
  dsimp only at hri hm0 hm1 hmu hma hmatch ⊢
  have hperm := hri.perm
  have hsz : C3.states.size = N.states.size := hri.size
  have hMs : R3.map.size = N.states.size := hperm.size
  generalize hf : (fun (sid : Nat) => (List.foldl (fun (inv : Array Nat) (i : Nat) => inv.set! R3.map[i]! i)
    (Array.replicate R3.map.size 0) (List.range R3.map.size))[sid]!) = f
  have hfs : ∀ s, s < N.states.size → f s = σ s := by
    intro s hs; rw [← hf]; exact inv_spec hperm s hs
  have hσ0 : σ 0 = 0 := by
    have := (hperm.fwd 0 (by have := lay.size4; omega)).2
    rw [hm0] at this; exact this
  have hσ1 : σ 1 = 1 := by
    have := (hperm.fwd 1 (by have := lay.size4; omega)).2
    rw [hm1] at this; exact this
  have hf0 : f 0 = 0 := by rw [hfs 0 (by have := lay.size4; omega), hσ0]
  have hd : ∀ i j, i < C3.states.size → j < C3.states.size → i ≠ j → C3.states[i]!.dense ≠ 0 →
      C3.states[j]!.dense ≠ 0 →
      C3.states[i]!.dense + alphabetLen C3.byteClasses ≤ C3.states[j]!.dense ∨
      C3.states[j]!.dense + alphabetLen C3.byteClasses ≤ C3.states[i]!.dense := by
    intro i j hi hj hij h1 h2
    rw [hsz] at hi hj
    rw [hri.rel i hi] at h1 ⊢
    rw [hri.rel j hj] at h2 ⊢
    rw [hri.bc]
    have hne : R3.map[i]! ≠ R3.map[j]! := by
      intro e
      have a1 := (hperm.fwd i hi).2
      have a2 := (hperm.fwd j hj).2
      rw [e] at a1; omega
    exact lay.disj _ _ (hperm.fwd i hi).1 (hperm.fwd j hj).1 hne h1 h2
  have hRF := RF.fold (X := C3) (f := f) hf0 hd C3.states.size (Nat.le_refl _)
  generalize (List.range C3.states.size).foldl (remStep (alphabetLen C3.byteClasses) f)
    (C3.states, C3.dense) = fin at hRF ⊢
  obtain ⟨fs, fd⟩ := fin
  obtain ⟨hssz, hst, hdsz, hdn⟩ := hRF
  dsimp only at hssz hst hdsz hdn ⊢
  have hn4 := lay.size4
  have hlt : ∀ s, s < N.states.size → f s < N.states.size := by
    intro s hs; rw [hfs s hs]; exact (hperm.bwd s hs).1
  have hτσ : ∀ s, s < N.states.size → R3.map[f s]! = s := by
    intro s hs; rw [hfs s hs]; exact (hperm.bwd s hs).2
  have hστ : ∀ i, i < N.states.size → f R3.map[i]! = i := by
    intro i hi; rw [hfs _ (hperm.fwd i hi).1]; exact (hperm.fwd i hi).2
  refine ⟨f, fun i => R3.map[i]!, ?_⟩
  refine ⟨?_, lay.size4, hlt, fun i hi => (hperm.fwd i hi).1, hτσ, hστ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hssz]; exact hsz
  · rw [hfs 0 (by omega), hσ0]
  · rw [hfs 1 (by omega), hσ1]
  · intro i hi
    rw [hst i, ite_pos' (by omega), hri.rel i hi]
  · intro s hs hd0 x hx1 hx2
    have hx := hdn x
    have hcov : ∃ s', s' < C3.states.size ∧ C3.states[s']!.dense ≠ 0 ∧ C3.states[s']!.dense ≤ x ∧
        x < C3.states[s']!.dense + alphabetLen C3.byteClasses := by
      refine ⟨f s, by rw [hsz]; exact hlt s hs, ?_⟩
      rw [hri.rel _ (hlt s hs), hτσ s hs, hri.bc]
      exact ⟨hd0, hx1, hx2⟩
    rw [ite_pos' hcov] at hx
    rw [hx, hri.dense]
  · intro x
    have hx := hdn x
    by_cases hcov : ∃ s', s' < C3.states.size ∧ C3.states[s']!.dense ≠ 0 ∧ C3.states[s']!.dense ≤ x ∧
        x < C3.states[s']!.dense + alphabetLen C3.byteClasses
    · rw [ite_pos' hcov] at hx; left; rw [hx, hri.dense]
    · rw [ite_neg' hcov] at hx; right; rw [hx, hri.dense]
  · rw [hdsz, hri.dense]
  · exact hri.bc
  · exact hri.pl
  · exact hri.mx
  · show a - 2 = f N.special.startUnanchoredId
    rw [lay.uid, hfs 2 (by omega)]
    have := (hperm.fwd (a - 2) (by omega)).2
    rw [hmu] at this
    omega
  · refine ⟨a, ha4, han, ?_, fun i h2 hi => ?_⟩
    · show (if C3.states[a - 1]!.isMatch = true then a - 1 else a - 3) = a - 3
      have := hmatch (a - 1) (by omega) (by omega)
      rw [ite_neg' (by rw [this]; simp; omega)]
    · rw [hst i, ite_pos' (by omega), hri.rel i (by omega)]
      have := hmatch i h2 hi
      rw [hri.rel i hi] at this
      exact this

theorem shuffle_ren (N : NFA) (lay : Lay N) (hnm2 : N.states[2]!.isMatch = false) :
    ∃ π τ, Ren N (shuffle N) π τ := by
  rw [shuffle_eq, lay.uid, lay.aid]
  have hQ := Q.fold (N := N) N.states.size (Nat.le_refl _)
  generalize (List.range N.states.size).foldl shStep (Remapper.new N, N, 4) = acc at hQ ⊢
  obtain ⟨R1, C1, a⟩ := acc
  exact shuffle_ren_aux N lay hnm2 hQ

/-! P18.6f helpers, part 5: what a renaming keeps -/

theorem lk_map (π : Nat → Nat) (h1 : π FAIL = FAIL) (b : UInt8) (l : List Transition) :
    lk b (l.map fun t => { t with next := π t.next }) = π (lk b l) := by
  induction l with
  | nil => simp [lk, h1]
  | cons t l ih =>
    simp only [List.map_cons, lk]
    by_cases hb : b ≤ t.byte
    · by_cases he : (b == t.byte) = true
      · simp [hb, he]
      · simp [hb, he, h1]
    · simp [hb, ih]

theorem ftsp_map (π : Nat → Nat) (h1 : π FAIL = FAIL) (b : UInt8) (sp : Array Transition) :
    followTransitionSparse (sp.map fun t => { t with next := π t.next }) b = π (followTransitionSparse sp b) := by
  rw [ftsp_eq_lk, ftsp_eq_lk, List.drop_zero, List.drop_zero, Array.toList_map]
  exact lk_map π h1 b sp.toList

theorem Ren.inj {N S : NFA} {π τ : Nat → Nat} (R : Ren N S π τ) {s t : Nat}
    (hs : s < N.states.size) (ht : t < N.states.size) (h : π s = π t) : s = t :=
  calc s = τ (π s) := (R.ππ s hs).symm
    _ = τ (π t) := by rw [h]
    _ = t := R.ππ t ht

theorem Ren.τ0 {N S : NFA} {π τ : Nat → Nat} (R : Ren N S π τ) : τ 0 = 0 := by
  have := R.ππ 0 (by have := R.size4; omega)
  rw [R.π0] at this; exact this

theorem Ren.τ1 {N S : NFA} {π τ : Nat → Nat} (R : Ren N S π τ) : τ 1 = 1 := by
  have := R.ππ 1 (by have := R.size4; omega)
  rw [R.π1] at this; exact this

theorem Ren.ft {N S : NFA} {π τ : Nat → Nat} (R : Ren N S π τ)
    (hmono : ∀ b : UInt8, (N.byteClasses.get b).toNat < alphabetLen N.byteClasses)
    {i : Nat} (hi : i < N.states.size) (b : UInt8) :
    S.followTransition i b = π (N.followTransition (τ i) b) := by
  have hs := R.st i hi
  have h1 : π FAIL = FAIL := R.π1
  unfold NFA.followTransition
  simp only [hs, renSt]
  by_cases hd : N.states[τ i]!.dense = 0
  · simp only [hd, beq_self_eq_true, ↓reduceIte]
    exact ftsp_map π h1 b _
  · have hd' : (N.states[τ i]!.dense == 0) = false := by simpa using hd
    simp only [hd', Bool.false_eq_true, ↓reduceIte]
    rw [R.bc]
    apply R.drow (τ i) (R.τlt i hi) hd
    · omega
    · have := hmono b; omega

theorem Ren.default {N S : NFA} {π τ : Nat → Nat} (R : Ren N S π τ) {i : Nat}
    (hi : N.states.size ≤ i) : S.states[i]! = default := by
  apply getElem!_neg
  rw [R.size]; omega

theorem default_sparse : (default : State).sparse = #[] := rfl
theorem default_dense : (default : State).dense = 0 := rfl
theorem default_matches : (default : State).«matches» = #[] := rfl

theorem Ren.ft_default {N S : NFA} {π τ : Nat → Nat} (R : Ren N S π τ) {i : Nat}
    (hi : N.states.size ≤ i) (b : UInt8) : S.followTransition i b = FAIL := by
  have := R.default hi
  unfold NFA.followTransition
  simp only [this, default_dense, default_sparse, beq_self_eq_true, ↓reduceIte]
  rw [followTransitionSparse]; simp

theorem uid_lt {N : NFA} {pats : Array ByteArray} (tw : TransWF N pats) :
    N.special.startUnanchoredId < N.states.size :=
  tw.lab_lt _ ByteArray.empty 0 0 (NFA.Lab.start _ _)

theorem Ren.edge_fwd {N S : NFA} {π τ : Nat → Nat} {pats : Array ByteArray} (R : Ren N S π τ)
    (tw : TransWF N pats)
    (hmono : ∀ b : UInt8, (N.byteClasses.get b).toNat < alphabetLen N.byteClasses)
    {s t : Nat} {b : UInt8} (hs : s < N.states.size) (ht : t < N.states.size)
    (he : N.Edge s b t) : S.Edge (π s) b (π t) := by
  obtain ⟨e1, e2, e3, e4⟩ := he
  have hu := uid_lt tw
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [R.ft hmono (R.πlt s hs), R.ππ s hs, e1]
  · intro h
    apply e2
    have h' : π t = π 1 := by rw [R.π1]; exact h
    exact R.inj ht (by unfold FAIL; have := R.size4; omega) h'
  · intro h
    apply e3
    have h' : π t = π 0 := by rw [R.π0]; exact h
    exact R.inj ht (by unfold DEAD; have := R.size4; omega) h'
  · intro h
    apply e4
    rw [R.uid] at h
    exact R.inj ht hu h

theorem Ren.lab_fwd {N S : NFA} {π τ : Nat → Nat} {pats : Array ByteArray} (R : Ren N S π τ)
    (tw : TransWF N pats)
    (hmono : ∀ b : UInt8, (N.byteClasses.get b).toNat < alphabetLen N.byteClasses)
    {s : Nat} {buf : ByteArray} {lo hi : Nat} (h : N.Lab s buf lo hi) : S.Lab (π s) buf lo hi := by
  induction h with
  | start buf lo =>
    have := NFA.Lab.start (nfa := S) buf lo
    rw [R.uid] at this; exact this
  | step hl he ih =>
    exact NFA.Lab.step ih (R.edge_fwd tw hmono (tw.lab_lt _ _ _ _ hl)
      (tw.lab_lt _ _ _ _ (NFA.Lab.step hl he)) he)

theorem Ren.lab_bwd {N S : NFA} {π τ : Nat → Nat} {pats : Array ByteArray} (R : Ren N S π τ)
    (tw : TransWF N pats)
    (hmono : ∀ b : UInt8, (N.byteClasses.get b).toNat < alphabetLen N.byteClasses)
    {x : Nat} {buf : ByteArray} {lo hi : Nat} (h : S.Lab x buf lo hi) :
    x < N.states.size ∧ N.Lab (τ x) buf lo hi ∧ π (τ x) = x := by
  have hu := uid_lt tw
  induction h with
  | start buf lo =>
    rw [R.uid]
    refine ⟨R.πlt _ hu, ?_, R.ττ _ (R.πlt _ hu)⟩
    rw [R.ππ _ hu]
    exact NFA.Lab.start _ _
  | step hl he ih =>
    obtain ⟨hs, hN, hπ⟩ := ih
    rename_i s t buf lo hi
    obtain ⟨e1, e2, e3, e4⟩ := he
    have hft := R.ft hmono hs buf[hi]!
    rw [e1] at hft
    have hne : N.Edge (τ s) buf[hi]! (N.followTransition (τ s) buf[hi]!) := by
      refine ⟨rfl, ?_, ?_, ?_⟩
      · intro h
        apply e2
        rw [hft, h]; exact R.π1
      · intro h
        apply e3
        rw [hft, h]; exact R.π0
      · intro h
        apply e4
        rw [hft, h, R.uid]
    have hlab := NFA.Lab.step hN hne
    have hlt := tw.lab_lt _ _ _ _ hlab
    rw [hft]
    refine ⟨R.πlt _ hlt, ?_, R.ττ _ (R.πlt _ hlt)⟩
    rw [R.ππ _ hlt]; exact hlab

theorem Ren.sparse {N S : NFA} {π τ : Nat → Nat} (R : Ren N S π τ) {i : Nat} (hi : i < N.states.size) :
    S.states[i]!.sparse = N.states[τ i]!.sparse.map fun t => { t with next := π t.next } := by
  rw [R.st i hi]; rfl

theorem Ren.matches {N S : NFA} {π τ : Nat → Nat} (R : Ren N S π τ) {i : Nat} (hi : i < N.states.size) :
    S.states[i]!.«matches» = N.states[τ i]!.«matches» := by
  rw [R.st i hi]; rfl

theorem Ren.fail {N S : NFA} {π τ : Nat → Nat} (R : Ren N S π τ) {i : Nat} (hi : i < N.states.size) :
    S.states[i]!.fail = π N.states[τ i]!.fail := by
  rw [R.st i hi]; rfl

theorem ft_lt {N : NFA} {pats : Array ByteArray} (tw : TransWF N pats) {s : Nat}
    (hs : s < N.states.size) (b : UInt8) : N.followTransition s b < N.states.size := by
  rw [tw.follow_sparse, ftsp_eq_lk, List.drop_zero]
  rcases lk_cases (tw.sparse_sorted s) b with ⟨t, ht, _, hl⟩ | ⟨_, hl⟩
  · rw [hl]; exact tw.next_lt s t hs ht
  · rw [hl]; have := uid_lt tw; obtain ⟨h1', h2'⟩ := tw.start_ne; unfold DEAD FAIL at *; omega

theorem Ren.ft_π {N S : NFA} {π τ : Nat → Nat} (R : Ren N S π τ)
    (hmono : ∀ b : UInt8, (N.byteClasses.get b).toNat < alphabetLen N.byteClasses)
    {s : Nat} (hs : s < N.states.size) (b : UInt8) :
    S.followTransition (π s) b = π (N.followTransition s b) := by
  rw [R.ft hmono (R.πlt s hs), R.ππ s hs]

theorem transWF_of_ren {N S : NFA} {π τ : Nat → Nat} {pats : Array ByteArray} (tw : TransWF N pats)
    (R : Ren N S π τ)
    (hmono : ∀ b : UInt8, (N.byteClasses.get b).toNat < alphabetLen N.byteClasses) :
    TransWF S pats := by
  have hn4 := R.size4
  have hu := uid_lt tw
  have h0 : 0 < N.states.size := by omega
  have h1 : 1 < N.states.size := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [R.uid]
    constructor
    · intro h
      have h' : π N.special.startUnanchoredId = π DEAD := by rw [h]; exact (R.π0).symm
      exact tw.start_ne.1 (R.inj hu h0 h')
    · intro h
      have h' : π N.special.startUnanchoredId = π FAIL := by rw [h]; exact (R.π1).symm
      exact tw.start_ne.2 (R.inj hu h1 h')
  · intro b
    show S.followTransition 0 b = 0
    rw [R.ft hmono h0 b, R.τ0]
    have := tw.dead_loop b
    unfold DEAD at this
    rw [this]; exact R.π0
  · show S.states[0]!.«matches» = #[]
    rw [R.matches h0, R.τ0]; exact tw.dead_matches
  · intro b
    rw [R.uid, R.ft_π hmono hu b]
    intro h
    have h' : π (N.followTransition N.special.startUnanchoredId b) = π FAIL := by rw [h]; exact (R.π1).symm
    exact tw.start_loop b (R.inj (ft_lt tw hu b) h1 h')
  · intro b
    rw [R.uid, R.ft_π hmono hu b]
    rcases tw.start_edge b with h | h
    · left; rw [h]
    · right
      exact R.edge_fwd tw hmono hu (ft_lt tw hu b) h
  · intro s buf lo hi h hlt b
    obtain ⟨hs, hN, hπ⟩ := R.lab_bwd tw hmono h
    have e : S.followTransition s b = π (N.followTransition (τ s) b) := R.ft hmono hs b
    rcases tw.step_edge (τ s) buf lo hi hN hlt b with h1' | h1'
    · left; rw [e, h1']; exact R.π1
    · right
      rw [e]
      have := R.edge_fwd tw hmono (R.τlt s hs) (ft_lt tw (R.τlt s hs) b) h1'
      rwa [hπ] at this
  · intro s buf lo hi h
    rw [R.size]; exact (R.lab_bwd tw hmono h).1
  · intro s buf lo hi h
    exact tw.inT _ _ _ _ (R.lab_bwd tw hmono h).2.1
  · intro buf lo hi hle hT
    obtain ⟨s, hs⟩ := tw.complete buf lo hi hle hT
    exact ⟨π s, R.lab_fwd tw hmono hs⟩
  · intro s buf lo hi buf' lo' hi' h h'
    exact tw.inj (τ s) buf lo hi buf' lo' hi' (R.lab_bwd tw hmono h).2.1 (R.lab_bwd tw hmono h').2.1
  · intro s
    by_cases hs : s < N.states.size
    · rw [R.sparse hs, Array.toList_map, List.map_map]
      simpa [Function.comp_def] using tw.sparse_sorted (τ s)
    · rw [R.default (by omega), default_sparse]; simp
  · intro s b
    by_cases hs : s < N.states.size
    · rw [R.ft hmono hs, tw.follow_sparse, R.sparse hs, ftsp_map π R.π1]
    · rw [R.ft_default (by omega) b, R.default (by omega), default_sparse, followTransitionSparse]; simp
  · intro s b b' h
    by_cases hs : s < N.states.size
    · rw [R.ft hmono hs, R.ft hmono hs, tw.class_eq (τ s) b b' (by rw [R.bc] at h; exact h)]
    · rw [R.ft_default (by omega) b, R.ft_default (by omega) b']
  · intro s hs
    rw [R.size] at hs ⊢
    rw [R.fail hs]; exact R.πlt _ (tw.fail_lt _ (R.τlt s hs))
  · intro s t hs ht
    rw [R.size] at hs ⊢
    rw [R.sparse hs, Array.toList_map, List.mem_map] at ht
    obtain ⟨t0, ht0, rfl⟩ := ht
    exact R.πlt _ (tw.next_lt _ t0 (R.τlt s hs) ht0)
  · intro i hi
    rw [R.size]; rw [R.dsz] at hi
    rcases R.dany i with h | h
    · rw [h]; exact R.πlt _ (tw.dense_lt i hi)
    · rw [h]; exact tw.dense_lt i hi
  · intro i hi; rw [R.pl]; exact tw.lens i hi
  · intro i hi; rw [R.mx]; exact tw.maxLen i hi

theorem failWF_of_ren {N S : NFA} {π τ : Nat → Nat} {pats : Array ByteArray} (wf : FailWF N pats)
    (R : Ren N S π τ)
    (hmono : ∀ b : UInt8, (N.byteClasses.get b).toNat < alphabetLen N.byteClasses) :
    FailWF S pats where
  trans := transWF_of_ren wf.trans R hmono
  fail := by
    intro s buf lo hi h hlt
    obtain ⟨hs, hN, hπ⟩ := R.lab_bwd wf.trans hmono h
    obtain ⟨k, k1, k2, k3, k4, k5, k6⟩ := wf.fail (τ s) buf lo hi hN hlt
    refine ⟨k, k1, k2, k3, k4, fun h5 => ?_, fun h6 => ?_⟩
    · rw [R.fail hs]; exact R.lab_fwd wf.trans hmono (k5 h5)
    · rw [R.fail hs, k6 h6]; exact R.π0
  «matches» := by
    intro s buf lo hi h i
    obtain ⟨hs, hN, hπ⟩ := R.lab_bwd wf.trans hmono h
    rw [R.matches hs]; exact wf.matches (τ s) buf lo hi hN i
  sorted := by
    intro s
    by_cases hs : s < N.states.size
    · rw [R.matches hs]; exact wf.sorted _
    · rw [R.default (by omega), default_matches]; simp

theorem NFA.Lab.ne_dead_fail {N : NFA} {pats : Array ByteArray} (tw : TransWF N pats) {s : Nat}
    {buf : ByteArray} {lo hi : Nat} (h : N.Lab s buf lo hi) : s ≠ DEAD ∧ s ≠ FAIL := by
  cases h with
  | start => exact tw.start_ne
  | step _ he => exact ⟨he.2.2.1, he.2.1⟩

theorem ren_isMatch {N S : NFA} {π τ : Nat → Nat} {pats : Array ByteArray} (wf : FailWF N pats)
    (R : Ren N S π τ)
    (hmono : ∀ b : UInt8, (N.byteClasses.get b).toNat < alphabetLen N.byteClasses)
    {s : Nat} {buf : ByteArray} {lo hi : Nat} (h : S.Lab s buf lo hi) :
    S.isMatch s = S.states[s]!.isMatch := by
  obtain ⟨hs, hN, hπ⟩ := R.lab_bwd wf.trans hmono h
  obtain ⟨h0, h1⟩ := hN.ne_dead_fail wf.trans
  have hn4 := R.size4
  have hs0 : s ≠ 0 := by
    intro e
    have : π (τ s) = π 0 := by rw [hπ, R.π0]; exact e
    exact h0 (R.inj (R.τlt s hs) (show 0 < N.states.size by omega) this)
  have hs1 : s ≠ 1 := by
    intro e
    have : π (τ s) = π 1 := by rw [hπ, R.π1]; exact e
    exact h1 (R.inj (R.τlt s hs) (show 1 < N.states.size by omega) this)
  obtain ⟨a, ha4, han, hmm, hmat⟩ := R.mm
  rw [hmat s (by omega) hs]
  simp only [NFA.isMatch, hmm, DEAD]
  have : s ≤ a - 3 ↔ s < a - 2 := by omega
  simp [hs0, this]

/-! P18.6f helpers, part 6: what `NFA.unshuffled` gives the shuffle (`Lay`) -/

/-- The dense rows of two states do not overlap. -/
def DJ (D : NFA) : Prop :=
  ∀ i j : Nat, i ≠ j → D.states[i]!.dense ≠ 0 → D.states[j]!.dense ≠ 0 →
    D.states[i]!.dense + alphabetLen D.byteClasses ≤ D.states[j]!.dense ∨
    D.states[j]!.dense + alphabetLen D.byteClasses ≤ D.states[i]!.dense

theorem DJ.step {N D : NFA} (hD : DI N D) (hJ : DJ D) {sid : Nat} (hsid : sid < N.states.size) :
    DJ (densStep D sid) := by
  by_cases h1 : (sid == DEAD || sid == FAIL) = true
  · unfold densStep; rw [ite_pos' h1]; exact hJ
  by_cases h2 : D.states[sid]!.depth ≥ denseDepth
  · unfold densStep; rw [ite_neg' h1, ite_pos' h2]; exact hJ
  rw [densStep_eq D sid h1 h2]
  have hsidD : sid < D.states.size := by rw [hD.size]; exact hsid
  have hstate : ∀ j : Nat, (densE D sid).states[j]! =
      if sid = j then { D.states[sid]! with dense := D.dense.size } else D.states[j]! := by
    intro j
    unfold densE
    show (D.states.modify sid (fun s => { s with dense := D.dense.size }))[j]! = _
    rw [arr_get!_modify]
    by_cases hj : sid = j
    · rw [ite_pos' ⟨hj, hsidD⟩, ite_pos' hj]
    · rw [ite_neg' (fun h => hj h.1), ite_neg' hj]
  have hbc : (densE D sid).byteClasses = D.byteClasses := rfl
  intro i j hij hi hj
  rw [hbc]
  rw [hstate i] at hi ⊢
  rw [hstate j] at hj ⊢
  by_cases hsi : sid = i
  · have hsj : sid ≠ j := fun e => hij (hsi.symm.trans e)
    rw [ite_pos' hsi] at hi ⊢
    rw [ite_neg' hsj] at hj ⊢
    rcases hD.row j with h | ⟨_, h3, _⟩
    · exact absurd h hj
    · right; exact h3
  · rw [ite_neg' hsi] at hi ⊢
    by_cases hsj : sid = j
    · rw [ite_pos' hsj] at hj ⊢
      rcases hD.row i with h | ⟨_, h3, _⟩
      · exact absurd h hi
      · left; exact h3
    · rw [ite_neg' hsj] at hj ⊢
      exact hJ i j hij hi hj

theorem DJ.fold {N : NFA} (hN : DH N) :
    ∀ k, k ≤ N.states.size → DJ ((List.range k).foldl densStep N) := by
  intro k
  induction k with
  | zero =>
    intro _
    intro i j _ hi _
    exact absurd (hN.dense0 i) hi
  | succ k ih =>
    intro hk
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact DJ.step (DI.fold hN k (by omega)) (ih (by omega)) (by omega)

theorem dj_densify {N : NFA} (hN : DH N) : DJ (densify N) := by
  rw [densify_eq]; exact DJ.fold hN _ (Nat.le_refl _)

theorem lay_aux (pats : Array ByteArray) {B : NFA} {bsB : ByteClassSet} (hF : FInv pats pats.size B bsB)
    {N D : NFA} (hS : S3 pats B bsB N) (hDH : DH N) (hDI : DI N D) (hJ : DJ D) :
    Lay D ∧ ∀ s buf lo hi, D.Lab s buf lo hi → lo < hi → 4 ≤ s := by
  have hsh := hF.shape
  have hspD : D.special = B.special := hDI.special.trans hS.special
  have hsizeD : D.states.size = B.states.size := hDI.size.trans hS.size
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
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, fun i j _ _ hij h1 h2 => hJ i j hij h1 h2⟩, ?_⟩
  · rw [hspD]; exact hsh.uid
  · rw [hspD]; exact hsh.aid
  · rw [hsizeD]; exact hsh.size4
  · have := (hDI.proj 3).2.1
    simp [State.isMatch, this, hS.mat.mt3]
  · intro b; rw [hDI.bc]; exact hDH.mono b
  · intro s buf lo hi h hlt
    rcases hsh.lab_cases ((hlabD _ _ _ _).mp h) with ⟨_, e⟩ | ⟨h4, _⟩
    · omega
    · exact h4

theorem lay_trie (pats : Array ByteArray) (hne : ∀ i, i < pats.size → 0 < pats[i]!.size) :
    Lay (NFA.trie pats) ∧ ∀ s buf lo hi, (NFA.trie pats).Lab s buf lo hi → lo < hi → 4 ≤ s := by
  rw [trie_eq']
  have hF := buildTrie_inv pats hne
  generalize buildTrie nfa0 pats = bt at hF ⊢
  obtain ⟨B, bsB⟩ := bt
  have hF' : FInv pats pats.size B bsB := hF
  have hS := stg_s3 pats hne hF'
  have hDH := dh_of_s3 hF'.shape hS
  exact lay_aux pats hF' hS hDH (densify_di hDH) (dj_densify hDH)

theorem lay_fill {pats : Array ByteArray} {N0 : NFA} (tw0 : TrieWF N0 pats) (hpos : 0 < pats.size)
    (hne : ∀ i, i < pats.size → 0 < pats[i]!.size) (lay0 : Lay N0)
    (lab4 : ∀ s buf lo hi, N0.Lab s buf lo hi → lo < hi → 4 ≤ s) :
    Lay (fillFailureTransitions N0) := by
  have fi := fill_fi tw0 hpos hne
  generalize fillFailureTransitions N0 = Nf at fi
  have fr := fi.frame
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [fr.special]; exact lay0.uid
  · rw [fr.special]; exact lay0.aid
  · rw [fr.size]; exact lay0.size4
  · have h3 : ¬ (Wl N0 N0.maxPatternLen 3 ∨ (fun _ : Nat => False) 3) := by
      rintro (⟨buf, lo, hi, hl, hlt, _⟩ | h)
      · have := lab4 3 buf lo hi hl hlt; omega
      · exact h
    rw [fi.rest 3 h3]; exact lay0.aid_nm
  · intro b; rw [fr.bc]; exact lay0.mono b
  · intro i j hi hj hij h1 h2
    rw [fr.size] at hi hj
    rw [fr.dense i] at h1 ⊢
    rw [fr.dense j] at h2 ⊢
    rw [fr.bc]
    exact lay0.disj i j hi hj hij h1 h2

theorem fill_close {pats : Array ByteArray} {N0 : NFA} (tw0 : TrieWF N0 pats) (hpos : 0 < pats.size)
    (hne : ∀ i, i < pats.size → 0 < pats[i]!.size) :
    closeStartStateLoopForLeftmost (fillFailureTransitions N0) = fillFailureTransitions N0 := by
  have fi := fill_fi tw0 hpos hne
  generalize fillFailureTransitions N0 = Nf at fi ⊢
  have hlab0 : N0.Lab N0.special.startUnanchoredId ByteArray.empty 0 0 := NFA.Lab.start _ _
  have hroot : Nf.states[Nf.special.startUnanchoredId]!.«matches» = #[] := by
    rw [fi.frame.special]
    have hm := fi.matSpec_le tw0 hne hlab0 (d := N0.maxPatternLen) (by omega)
    cases hh : Nf.states[N0.special.startUnanchoredId]!.«matches» with
    | mk l =>
      cases l with
      | nil => rfl
      | cons a l =>
        have := (hm a).mp (by rw [hh]; simp)
        obtain ⟨h1, _, c, hc1, hc2, _⟩ := this
        have := hne a h1
        omega
  unfold closeStartStateLoopForLeftmost
  dsimp only
  have : Nf.states[Nf.special.startUnanchoredId]!.isMatch = false := by
    simp [State.isMatch, hroot]
  simp [this]

theorem lay_unshuffled (pats : Array ByteArray) (hpos : 0 < pats.size)
    (hne : ∀ i, i < pats.size → 0 < pats[i]!.size) : Lay (NFA.unshuffled pats) := by
  have tw0 := trie_wf pats hpos hne
  obtain ⟨hl, h4⟩ := lay_trie pats hne
  unfold NFA.unshuffled
  rw [fill_close tw0 hpos hne]
  exact lay_fill tw0 hpos hne hl h4

theorem uid_nomatch {N : NFA} {pats : Array ByteArray} (wf : FailWF N pats)
    (hne : ∀ i, i < pats.size → 0 < pats[i]!.size) :
    N.states[N.special.startUnanchoredId]!.isMatch = false := by
  have hm := wf.«matches» _ ByteArray.empty 0 0 (NFA.Lab.start _ _)
  cases hh : N.states[N.special.startUnanchoredId]!.«matches» with
  | mk l =>
    cases l with
    | nil => simp [State.isMatch, hh]
    | cons a l =>
      exfalso
      have := (hm a).mp (by rw [hh]; simp)
      obtain ⟨h1, _, c, hc1, hc2, _⟩ := this
      have := hne a h1
      omega

theorem ren_new {N S : NFA} {π τ : Nat → Nat} (R : Ren N S π τ) :
    Ren N { S with special := { S.special with maxSpecialId := S.special.maxMatchId } } π τ :=
  ⟨R.size, R.size4, R.πlt, R.τlt, R.ππ, R.ττ, R.π0, R.π1, R.st, R.drow, R.dany, R.dsz, R.bc, R.pl,
    R.mx, R.uid, R.mm⟩

/-- The shuffle of `NFA.unshuffled` is a renaming of its states (`Ren`). -/
theorem new_ren (pats : Array ByteArray) (hpos : 0 < pats.size)
    (hne : ∀ i, i < pats.size → 0 < pats[i]!.size) :
    ∃ π τ, Ren (NFA.unshuffled pats) (NFA.new pats) π τ := by
  have wf := unshuffled_wf pats hpos hne
  have lay := lay_unshuffled pats hpos hne
  have hnm2 : (NFA.unshuffled pats).states[2]!.isMatch = false := by
    rw [← lay.uid]; exact uid_nomatch wf hne
  obtain ⟨π, τ, R⟩ := shuffle_ren (NFA.unshuffled pats) lay hnm2
  unfold NFA.new
  exact ⟨π, τ, ren_new R⟩

/-- P18.6f: the shuffle keeps `FailWF` (it renames the states; the dead and the fail state stay). -/
theorem new_failWF (pats : Array ByteArray) (hpos : 0 < pats.size)
    (hne : ∀ i, i < pats.size → 0 < pats[i]!.size) : FailWF (NFA.new pats) pats := by
  obtain ⟨π, τ, R⟩ := new_ren pats hpos hne
  exact failWF_of_ren (unshuffled_wf pats hpos hne) R (lay_unshuffled pats hpos hne).mono

/-- info: 'Leangrep.AhoCorasick.Nfa.Noncontiguous.new_failWF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms new_failWF

/-- P18.6f: after the shuffle a labelled state is in the match range exactly when it has matches. -/
theorem new_isMatch (pats : Array ByteArray) (hpos : 0 < pats.size)
    (hne : ∀ i, i < pats.size → 0 < pats[i]!.size) (s : Nat) (buf : ByteArray) (lo hi : Nat)
    (hlab : (NFA.new pats).Lab s buf lo hi) :
    (NFA.new pats).isMatch s = (NFA.new pats).states[s]!.isMatch := by
  obtain ⟨π, τ, R⟩ := new_ren pats hpos hne
  exact ren_isMatch (unshuffled_wf pats hpos hne) R (lay_unshuffled pats hpos hne).mono hlab

/-- info: 'Leangrep.AhoCorasick.Nfa.Noncontiguous.new_isMatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms new_isMatch


/-- A labelled state is not the dead state. -/
theorem lab_ne_dead {nfa : NFA} {pats : Array ByteArray} (tw : TransWF nfa pats) {s : Nat}
    {buf : ByteArray} {lo hi : Nat} (h : nfa.Lab s buf lo hi) : s ≠ DEAD := by
  cases h with
  | start => exact tw.start_ne.1
  | step _ he => exact he.2.2.1

/-- The first match of a state with matches, from `FailWF`: the fields `Sem.isMatch` asks for. -/
theorem first_match {nfa : NFA} {pats : Array ByteArray} (wf : FailWF nfa pats) {s : Nat}
    {buf : ByteArray} {lo hi : Nat} (hlab : nfa.Lab s buf lo hi)
    (hm : nfa.states[s]!.isMatch = true) :
    ∃ c, lo ≤ c ∧ nfa.states[s]!.«matches»[0]! < pats.size ∧
      Live pats (nfa.states[s]!.«matches»[0]!) ∧
      c + pats[nfa.states[s]!.«matches»[0]!]!.size = hi ∧
      Occurs pats[nfa.states[s]!.«matches»[0]!]! buf c hi ∧ NoOccBefore pats buf lo c hi ∧
      ∀ i, i < nfa.states[s]!.«matches»[0]! →
        pats[i]!.size = pats[nfa.states[s]!.«matches»[0]!]!.size → ¬ Occurs pats[i]! buf c hi := by
  have hsz : 0 < nfa.states[s]!.«matches».size := by
    rcases Nat.eq_zero_or_pos nfa.states[s]!.«matches».size with h0 | h0
    · have he : nfa.states[s]!.«matches» = #[] := Array.size_eq_zero_iff.mp h0
      simp [State.isMatch, he] at hm
    · exact h0
  have hmem : nfa.states[s]!.«matches»[0]! ∈ nfa.states[s]!.«matches».toList := by
    rw [getElem!_pos _ 0 hsz]
    exact Array.mem_toList_iff.mpr (Array.getElem_mem hsz)
  obtain ⟨hpid, hlive, c, hc, hend, hocc, hno⟩ := (wf.«matches» s buf lo hi hlab _).1 hmem
  refine ⟨c, hc, hpid, hlive, hend, hocc, hno, ?_⟩
  intro i hlt hsize hocci
  obtain ⟨i', hle, hlive', ho', hsz'⟩ := live_witness pats buf c hi i (by omega) hocci
  have hi' : i' < pats.size := by omega
  by_cases heq : pats[i']!.size = pats[nfa.states[s]!.«matches»[0]!]!.size
  · -- the same bytes, live: it is one of the matches, so it is not before the first
    have hmem' : i' ∈ nfa.states[s]!.«matches».toList :=
      (wf.«matches» s buf lo hi hlab i').2 ⟨hi', hlive', c, hc, by omega, ho', hno⟩
    have hsorted := wf.sorted s
    obtain ⟨j, hj, hji⟩ := List.getElem_of_mem hmem'
    have hlen : nfa.states[s]!.«matches».toList.length = nfa.states[s]!.«matches».size := by simp
    have h0 : nfa.states[s]!.«matches».toList[0]'(by omega) = nfa.states[s]!.«matches»[0]! := by
      rw [getElem!_pos _ 0 hsz]; simp
    by_cases hj0 : j = 0
    · subst hj0; rw [h0] at hji; omega
    · have := List.pairwise_iff_getElem.mp hsorted 0 j (by omega) hj (by omega)
      rw [h0, hji] at this
      omega
  · -- a proper prefix of the first match, and earlier: the first match would not be live
    refine hlive i' (by omega) (by omega) ⟨by omega, ?_⟩
    intro x hx
    have h1 := ho'.2 x hx
    have h2 := hocc.2 x (by omega)
    simp only [Nat.zero_add]
    rw [← h1, h2]

/-- An NFA with `FailWF` whose match range holds exactly the labelled states with matches has `Sem`. -/
theorem sem_of_failWF (nfa : NFA) (pats : Array ByteArray) (wf : FailWF nfa pats)
    (hne : ∀ i, i < pats.size → 0 < pats[i]!.size)
    (hspecial : nfa.special.maxSpecialId = nfa.special.maxMatchId)
    (hmatch : ∀ s buf lo hi, nfa.Lab s buf lo hi → nfa.isMatch s = nfa.states[s]!.isMatch) :
    Sem nfa pats nfa.Lab := by
  have hsp : ∀ s, s ≠ DEAD → nfa.isSpecial s = nfa.isMatch s := by
    intro s hs
    have hs' : (s != DEAD) = true := by simpa using hs
    simp only [NFA.isSpecial, NFA.isMatch, hspecial, hs', Bool.true_and]
  refine ⟨fun buf lo => NFA.Lab.start buf lo, ?_, ?_, ?_, ?_, ?_⟩
  · intro s buf lo hi hlab
    have := lab_ne_dead wf.trans hlab
    show (s == DEAD) = false
    simpa using this
  · intro s buf lo hi hlab
    exact hsp s (lab_ne_dead wf.trans hlab)
  · intro s buf lo hi hlab hle _
    obtain ⟨k, hk1, hk2, hleast, halive, hdead⟩ := nextState_spec nfa pats wf hne s buf lo hi hlab hle
    refine ⟨k, hk1, hk2, hleast, halive, ?_⟩
    intro hno
    have hd := hdead hno
    show nfa.isSpecial (nfa.nextState false s buf[hi]!) = true ∧
      (nfa.nextState false s buf[hi]! == DEAD) = true
    rw [hd]
    exact ⟨by simp [NFA.isSpecial, DEAD], by simp⟩
  · intro s buf lo hi hlab hm
    have hm' : nfa.states[s]!.isMatch = true := by
      rw [← hmatch s buf lo hi hlab]; exact hm
    obtain ⟨c, hc, hpid, hlive, hend, hocc, hno, hmin⟩ := first_match wf hlab hm'
    exact ⟨c, hc, hpid, hlive, wf.trans.lens _ hpid, hend, hocc, hno, hmin⟩
  · intro s buf lo hi hlab hm i c hi' hlive hc hend hocc hno
    have hm' : nfa.states[s]!.isMatch = false := by
      rw [← hmatch s buf lo hi hlab]; exact hm
    have hmem : i ∈ nfa.states[s]!.«matches».toList :=
      (wf.«matches» s buf lo hi hlab i).2 ⟨hi', hlive, c, hc, hend, hocc, hno⟩
    have hempty : nfa.states[s]!.«matches».toList = [] := by
      simp only [State.isMatch, Bool.not_eq_false'] at hm'
      simpa [Array.isEmpty_iff_size_eq_zero] using hm'
    rw [hempty] at hmem
    exact absurd hmem (by simp)

/-- `NFA.new` sets the last special state to the last match state (there is no prefilter). -/
theorem new_maxSpecialId (pats : Array ByteArray) :
    (NFA.new pats).special.maxSpecialId = (NFA.new pats).special.maxMatchId := by
  simp only [NFA.new]

/-- primary-spec (aho-corasick): the noncontiguous NFA that `NFA.new` builds has `Sem`, so its search is the
leftmost-first match (`tryFindFwd_spec`).
P18.6f: the NFA `NFA.new` returns has `Sem`, with its own labels: its search is the
leftmost-first match (`tryFindFwd_spec`). -/
theorem new_sem (pats : Array ByteArray) (hpos : 0 < pats.size)
    (hne : ∀ i, i < pats.size → 0 < pats[i]!.size) :
    Sem (NFA.new pats) pats (NFA.new pats).Lab :=
  sem_of_failWF (NFA.new pats) pats (new_failWF pats hpos hne) hne (new_maxSpecialId pats)
    (new_isMatch pats hpos hne)

/-- info: 'Leangrep.AhoCorasick.Nfa.Noncontiguous.new_sem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms new_sem

end Leangrep.AhoCorasick.Nfa.Noncontiguous
