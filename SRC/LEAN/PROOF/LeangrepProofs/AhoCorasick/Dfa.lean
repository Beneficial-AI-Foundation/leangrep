import CODE.Leangrep.AhoCorasick.Dfa
import PROOF.LeangrepProofs.AhoCorasick.Nfa.Noncontiguous

/-!
# Aho-Corasick: the DFA

Proofs about `Leangrep/AhoCorasick/Dfa.lean` (PLAN.md P18.6g). In plain words:

* `DFA.Lab`: a state of the DFA is a state of the NFA it was built from, its ID times the stride.
* `DFA.fromNoncontiguous_sem`: the DFA built from `NFA.new pats` has `Sem`: each entry of its table
  is the NFA's `nextState`, its match states and their first patterns are the NFA's. So its search is
  the leftmost-first match (`tryFindFwd_spec`).
-/

namespace Leangrep.AhoCorasick
open Packed Nfa.Noncontiguous

/-- A state of the DFA is a state of the NFA it was built from, its ID times the stride. -/
def DFA.Lab (nfa : NFA) (s : Nat) (buf : ByteArray) (lo hi : Nat) : Prop :=
  ∃ s0, s = s0 * (1 <<< Nfa.Noncontiguous.stride2 nfa.byteClasses) ∧ nfa.Lab s0 buf lo hi

open Leangrep.RegexAutomata.Util.Alphabet (ByteClasses)

theorem dfa_st_pos (c : ByteClasses) : 0 < 1 <<< Nfa.Noncontiguous.stride2 c := by
  rw [Nat.one_shiftLeft]; exact Nat.two_pow_pos _

theorem dfa_alphabetLen_le (c : ByteClasses) :
    alphabetLen c ≤ 1 <<< Nfa.Noncontiguous.stride2 c := by
  rw [Nat.one_shiftLeft]
  simp only [Nfa.Noncontiguous.stride2]
  split
  · simp; omega
  · have := Nat.lt_log2_self (n := alphabetLen c - 1)
    omega

theorem dfa_mul_shiftRight (a k : Nat) : (a * (1 <<< k)) >>> k = a := by
  rw [Nat.shiftRight_eq_div_pow, Nat.one_shiftLeft]
  exact Nat.mul_div_cancel a (Nat.two_pow_pos _)

theorem dfa_go_cls {nfa : NFA} {pats : Array ByteArray} (tw : TransWF nfa pats) {b b' : UInt8}
    (h : nfa.byteClasses.get b = nfa.byteClasses.get b') :
    ∀ f s, nfa.nextStateGo false b f s = nfa.nextStateGo false b' f s := by
  intro f
  induction f with
  | zero => intro s; rw [NFA.nextStateGo.eq_def, NFA.nextStateGo.eq_def]; simp [tw.class_eq s b b' h]
  | succ f ih =>
    intro s; rw [NFA.nextStateGo.eq_def, NFA.nextStateGo.eq_def]; simp [tw.class_eq s b b' h, ih]

/-- The fuel of `nextStateGo` does not matter once it exceeds the label's length. -/
theorem dfa_go_fuel {nfa : NFA} {pats : Array ByteArray} (wf : FailWF nfa pats) (b : UInt8) :
    ∀ f f' s buf lo hi, nfa.Lab s buf lo hi → hi - lo < f → hi - lo < f' →
      nfa.nextStateGo false b f s = nfa.nextStateGo false b f' s := by
  intro f
  induction f with
  | zero => intro f' s buf lo hi _ h; omega
  | succ f ih =>
    intro f' s buf lo hi hlab hf hf'
    cases f' with
    | zero => omega
    | succ f' =>
      by_cases hft : nfa.followTransition s b = FAIL
      · have hlt : lo < hi := by
          rcases Nat.eq_or_lt_of_le hlab.le with h | h
          · subst h
            have := hlab.eq_start
            subst this
            exact absurd hft (wf.trans.start_loop _)
          · exact h
        rw [go_fail nfa b f s hft, go_fail nfa b f' s hft]
        obtain ⟨k, hk1, hk2, _, _, hk5, hk6⟩ := wf.fail s buf lo hi hlab hlt
        by_cases hno : NoOccBefore pats buf lo k hi
        · exact ih f' _ buf k hi (hk5 hno) (by omega) (by omega)
        · rw [hk6 hno, go_dead nfa wf.trans, go_dead nfa wf.trans]
      · rw [go_follow nfa b _ s hft, go_follow nfa b _ s hft]

/-- One entry of a row: what the builder writes (before the stride) is `nextState`. -/
theorem dfa_row_value {nfa : NFA} {pats : Array ByteArray} (wf : FailWF nfa pats) {s : Nat}
    {buf : ByteArray} {lo hi : Nat} (hlab : nfa.Lab s buf lo hi) (b : UInt8) :
    (if lk b nfa.states[s]!.sparse.toList == FAIL then
        (if nfa.states[s]!.fail == DEAD then DEAD else nfa.nextState false nfa.states[s]!.fail b)
      else lk b nfa.states[s]!.sparse.toList) = nfa.nextState false s b := by
  have hft : nfa.followTransition s b = lk b nfa.states[s]!.sparse.toList := by
    rw [wf.trans.follow_sparse, ftsp_eq_lk]; rfl
  unfold NFA.nextState
  by_cases h : lk b nfa.states[s]!.sparse.toList = FAIL
  · rw [h]
    simp only [beq_self_eq_true, ite_true]
    have hf : nfa.followTransition s b = FAIL := by rw [hft, h]
    rw [go_fail nfa b _ s hf]
    by_cases hd : nfa.states[s]!.fail = DEAD
    · rw [hd]; simp only [beq_self_eq_true, ite_true]; rw [go_dead nfa wf.trans]
    · have hd' : (nfa.states[s]!.fail == DEAD) = false := by simpa using hd
      rw [hd']; simp only [Bool.false_eq_true, ite_false]
      have hlt : lo < hi := by
        rcases Nat.eq_or_lt_of_le hlab.le with h | h
        · subst h
          have := hlab.eq_start
          subst this
          exact absurd hf (wf.trans.start_loop _)
        · exact h
      obtain ⟨k, hk1, hk2, _, _, hk5, hk6⟩ := wf.fail s buf lo hi hlab hlt
      have hno : NoOccBefore pats buf lo k hi := by
        apply Classical.byContradiction; intro hn; exact hd (hk6 hn)
      obtain ⟨i, hi1, _, hsz, _⟩ := wf.trans.inT s buf lo hi hlab
      have hmax := wf.trans.maxLen i hi1
      exact dfa_go_fuel wf b _ _ _ buf k hi (hk5 hno) (by omega) (by omega)
  · have : (lk b nfa.states[s]!.sparse.toList == FAIL) = false := by simpa using h
    rw [this]; simp only [Bool.false_eq_true, ite_false]
    rw [go_follow nfa b _ s (by rw [hft]; exact h), hft]

theorem dfa_toNat_toUInt8 {b : Nat} (h : b < 256) : b.toUInt8.toNat = b := by
  simp only [Nat.toUInt8, UInt8.toNat_ofNat']; omega

/-- `i` is the number of entries of `sparse` with a byte below `b`. -/
def SpPos (sparse : Array Transition) (b i : Nat) : Prop :=
  i ≤ sparse.size ∧ (∀ j (h : j < sparse.size), j < i → sparse[j].byte.toNat < b) ∧
    (∀ j (h : j < sparse.size), i ≤ j → b ≤ sparse[j].byte.toNat)

theorem sp_sorted {sparse : Array Transition} (hs : Srt sparse.toList) :
    ∀ i j (hi : i < sparse.size) (hj : j < sparse.size), i < j →
      sparse[i].byte.toNat < sparse[j].byte.toNat := by
  intro i j hi hj hij
  unfold Srt at hs
  have := List.pairwise_iff_getElem.mp hs i j (by simpa using hi) (by simpa using hj) hij
  simp only [List.getElem_map, Array.getElem_toList] at this
  exact UInt8.lt_iff_toNat_lt.mp this

theorem sp_zero (sparse : Array Transition) : SpPos sparse 0 0 :=
  ⟨Nat.zero_le _, fun j _ h => by omega, fun j _ _ => Nat.zero_le _⟩

theorem sp_step {sparse : Array Transition} (hs : Srt sparse.toList) {b : Nat} (hb : b < 256)
    {i : Nat} (h : SpPos sparse b i) (hit : Bool)
    (hhit : (if h : i < sparse.size then sparse[i].byte == b.toUInt8 else false) = hit) :
    (if hit then sparse[i]!.next else FAIL) = lk b.toUInt8 sparse.toList ∧
      SpPos sparse (b + 1) (if hit then i + 1 else i) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hsrt := sp_sorted hs
  have htb := dfa_toNat_toUInt8 hb
  by_cases hi : i < sparse.size
  · simp only [hi, ↓reduceDIte] at hhit
    by_cases hh : sparse[i].byte == b.toUInt8
    · have hh' : hit = true := by rw [← hhit]; exact hh
      subst hh'
      have heq : sparse[i].byte = b.toUInt8 := by simpa using hh
      have hbyte : sparse[i].byte.toNat = b := by rw [heq, htb]
      simp only [ite_true]
      refine ⟨?_, by omega, ?_, ?_⟩
      · rw [getElem!_pos sparse i hi, ← heq]
        exact (lk_mem hs (Array.getElem_mem_toList hi)).symm
      · intro j hj hji
        by_cases hji' : j < i
        · have := h2 j hj hji'; omega
        · have : j = i := by omega
          subst this; omega
      · intro j hj hij
        have := hsrt i j hi hj (by omega)
        omega
    · have hh' : hit = false := by rw [← hhit]; simpa using hh
      subst hh'
      have hne : sparse[i].byte.toNat ≠ b := by
        intro e; apply hh
        have : sparse[i].byte = b.toUInt8 := UInt8.toNat_inj.mp (by rw [e, htb])
        simp [this]
      simp only [Bool.false_eq_true, ite_false]
      refine ⟨?_, h1, ?_, ?_⟩
      · symm; apply lk_none
        intro t ht
        obtain ⟨j, hj, hjt⟩ := List.getElem_of_mem ht
        have hj' : j < sparse.size := by simpa using hj
        subst hjt
        simp only [Array.getElem_toList]
        intro e
        have e' : sparse[j].byte.toNat = b := by rw [e, htb]
        by_cases hji : j < i
        · have := h2 j hj' hji; omega
        · by_cases hjeq : j = i
          · subst hjeq; exact hne e'
          · have := hsrt i j hi hj' (by omega)
            have := h3 i hi (Nat.le_refl _)
            omega
      · intro j hj hji; have := h2 j hj hji; omega
      · intro j hj hij
        by_cases hjeq : j = i
        · subst hjeq; have := h3 j hj (Nat.le_refl _); omega
        · have := hsrt i j hi hj (by omega)
          have := h3 i hi (Nat.le_refl _)
          omega
  · simp only [hi, ↓reduceDIte] at hhit
    subst hhit
    simp only [Bool.false_eq_true, ite_false]
    refine ⟨?_, h1, ?_, ?_⟩
    · symm; apply lk_none
      intro t ht
      obtain ⟨j, hj, hjt⟩ := List.getElem_of_mem ht
      have hj' : j < sparse.size := by simpa using hj
      subst hjt
      simp only [Array.getElem_toList]
      intro e
      have e' : sparse[j].byte.toNat = b := by rw [e, htb]
      have := h2 j hj' (by omega)
      omega
    · intro j hj hji; have := h2 j hj hji; omega
    · intro j hj hij; omega

theorem sparseIter_row (sparse : Array Transition) (hs : Srt sparse.toList) (classes : ByteClasses)
    (base : Nat) (W : UInt8 → Nat → Nat) :
    ∀ (d b : Nat) (acc : Array Nat) (prev i : Nat), 256 - b = d → b ≤ 256 →
      (∀ r, r < 256 → base + (classes.get r.toUInt8).toNat < acc.size) → SpPos sparse b i →
      (sparseIter sparse classes (fun trans byte cls old => trans.set! (base + cls.toNat) (W byte old))
          acc b prev i).size = acc.size ∧
      (∀ q, (sparseIter sparse classes (fun trans byte cls old => trans.set! (base + cls.toNat) (W byte old))
          acc b prev i)[q]! = acc[q]! ∨
        ∃ r, b ≤ r ∧ r < 256 ∧ q = base + (classes.get r.toUInt8).toNat ∧
          (sparseIter sparse classes (fun trans byte cls old => trans.set! (base + cls.toNat) (W byte old))
            acc b prev i)[q]! = W r.toUInt8 (lk r.toUInt8 sparse.toList)) ∧
      ((∀ r r', r < 256 → r' < 256 → classes.get r.toUInt8 = classes.get r'.toUInt8 →
        W r.toUInt8 (lk r.toUInt8 sparse.toList) = W r'.toUInt8 (lk r'.toUInt8 sparse.toList)) →
       ∀ r, b ≤ r → r < 256 →
        ((r = b ∧ (classes.get r.toUInt8).toNat ≠ prev) ∨
          (b < r ∧ classes.get (r - 1).toUInt8 ≠ classes.get r.toUInt8)) →
        (sparseIter sparse classes (fun trans byte cls old => trans.set! (base + cls.toNat) (W byte old))
            acc b prev i)[base + (classes.get r.toUInt8).toNat]! = W r.toUInt8 (lk r.toUInt8 sparse.toList)) := by
  intro d
  induction d with
  | zero =>
    intro b acc prev i hd hb hbd hp
    have hb256 : b = 256 := by omega
    subst hb256
    rw [sparseIter, ite_neg' (by omega : ¬ (256 < 256))]
    exact ⟨rfl, fun q => Or.inl rfl, fun _ r h1 h2 => by omega⟩
  | succ d ih =>
    intro b acc prev i hd hb hbd hp
    have hb256 : b < 256 := by omega
    rw [sparseIter]
    simp only [hb256, ↓reduceIte]
    generalize hhit : (if h : i < sparse.size then sparse[i].byte == b.toUInt8 else false) = hit
    obtain ⟨hnext, hp'⟩ := sp_step hs hb256 hp hit hhit
    rw [hnext]
    generalize hcls : classes.get b.toUInt8 = cls
    generalize hacc : (if (cls.toNat != prev) = true then
        acc.set! (base + cls.toNat) (W b.toUInt8 (lk b.toUInt8 sparse.toList)) else acc) = acc'
    have hclsb : cls.toNat < 256 := by have := cls.toNat_lt; omega
    have hsz' : acc'.size = acc.size := by
      rw [← hacc]; split <;> simp
    have hbd' : ∀ r, r < 256 → base + (classes.get r.toUInt8).toNat < acc'.size := by
      intro r hr; rw [hsz']; exact hbd r hr
    have hq : ∀ q, acc'[q]! = acc[q]! ∨ (q = base + cls.toNat ∧ cls.toNat ≠ prev ∧
        acc'[q]! = W b.toUInt8 (lk b.toUInt8 sparse.toList)) := by
      intro q
      by_cases hc : (cls.toNat != prev) = true
      · rw [ite_pos' hc] at hacc
        rw [← hacc, arr_get!_set!]
        by_cases hqq : base + cls.toNat = q ∧ base + cls.toNat < acc.size
        · rw [ite_pos' hqq]
          exact Or.inr ⟨hqq.1.symm, by simpa using hc, rfl⟩
        · rw [ite_neg' hqq]; exact Or.inl rfl
      · rw [ite_neg' hc] at hacc
        rw [← hacc]; exact Or.inl rfl
    have hcall : cls.toNat ≠ prev → acc'[base + cls.toNat]! = W b.toUInt8 (lk b.toUInt8 sparse.toList) := by
      intro hne
      have hc : (cls.toNat != prev) = true := by simpa using hne
      rw [ite_pos' hc] at hacc
      rw [← hacc, arr_get!_set!]
      have : base + cls.toNat < acc.size := by rw [← hcls]; exact hbd b hb256
      rw [ite_pos' ⟨rfl, this⟩]
    obtain ⟨ih1, ih2, ih3⟩ := ih (b + 1) acc' cls.toNat (if hit = true then i + 1 else i) (by omega) (by omega) hbd' hp'
    refine ⟨by rw [ih1, hsz'], fun q => ?_, fun hW r hbr hr hcond => ?_⟩
    · rcases ih2 q with h | ⟨r, hr1, hr2, hr3, hr4⟩
      · rcases hq q with h' | ⟨h1, h2, h3⟩
        · exact Or.inl (h.trans h')
        · refine Or.inr ⟨b, Nat.le_refl _, hb256, by rw [h1, hcls], by rw [h, h3]⟩
      · exact Or.inr ⟨r, by omega, hr2, hr3, hr4⟩
    · rcases hcond with ⟨hrb, hne⟩ | ⟨hbr, hne⟩
      · subst hrb
        have hne' : cls.toNat ≠ prev := by rw [← hcls]; exact hne
        rcases ih2 (base + cls.toNat) with h | ⟨r', hr1, hr2, hr3, hr4⟩
        · rw [← hcls] at h ⊢; rw [h, hcls]; exact hcall hne'
        · have hcc : classes.get r'.toUInt8 = classes.get r.toUInt8 := by
            apply UInt8.toNat_inj.mp
            rw [← hcls] at hr3
            omega
          rw [← hcls] at hr4 ⊢
          rw [hr4]
          exact hW r' r hr2 hb256 hcc
      · by_cases hrb : r = b + 1
        · subst hrb
          have : b + 1 - 1 = b := by omega
          rw [this] at hne
          exact ih3 hW (b + 1) (Nat.le_refl _) hr (Or.inl ⟨rfl, by rw [← hcls]; intro e; exact hne (UInt8.toNat_inj.mp e.symm)⟩)
        · exact ih3 hW r (by omega) hr (Or.inr ⟨by omega, hne⟩)

/-- One step of the fold of `DFA.fromNoncontiguous` (its lambda, cut out). -/
def dfaStep (nnfa : NFA) : Array Nat × Array (Array Nat) → Nat → Array Nat × Array (Array Nat) :=
  let byteClasses := nnfa.byteClasses
  let stride2 := Nfa.Noncontiguous.stride2 byteClasses
  let stride := 1 <<< stride2
  fun (trans, ms) oldsid =>
      let state := nnfa.states[oldsid]!
      let newsid := oldsid * stride
      let ms := if state.isMatch then ms.set! (oldsid - 2) state.«matches» else ms
      let trans := sparseIter state.sparse byteClasses (acc := trans) fun trans byte cls oldnextsid =>
        let oldnextsid :=
          if oldnextsid == Nfa.Noncontiguous.FAIL then
            if state.fail == Nfa.Noncontiguous.DEAD then Nfa.Noncontiguous.DEAD
            else nnfa.nextState false state.fail byte
          else oldnextsid
        trans.set! (newsid + cls.toNat) (oldnextsid * stride)
      (trans, ms)

/-- The fold of `DFA.fromNoncontiguous` over the first `m` states. -/
def dfaFold (nnfa : NFA) (m : Nat) : Array Nat × Array (Array Nat) :=
  (List.range m).foldl (dfaStep nnfa)
    (Array.replicate (nnfa.states.size * (1 <<< Nfa.Noncontiguous.stride2 nnfa.byteClasses)) DFA.DEAD,
      Array.replicate (nnfa.special.maxMatchId - 1) (#[] : Array Nat))

theorem dfaFold_succ (nnfa : NFA) (m : Nat) : dfaFold nnfa (m + 1) = dfaStep nnfa (dfaFold nnfa m) m := by
  simp only [dfaFold, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem dfaFold_unfold (nnfa : NFA) :
    DFA.fromNoncontiguous nnfa =
      { trans := (dfaFold nnfa nnfa.states.size).1, «matches» := (dfaFold nnfa nnfa.states.size).2,
        patternLens := nnfa.patternLens, stateLen := nnfa.states.size
        alphabetLen := Nfa.Noncontiguous.alphabetLen nnfa.byteClasses,
        stride2 := Nfa.Noncontiguous.stride2 nnfa.byteClasses, byteClasses := nnfa.byteClasses
        maxPatternLen := nnfa.maxPatternLen
        special := {
          maxSpecialId := nnfa.special.maxSpecialId * (1 <<< Nfa.Noncontiguous.stride2 nnfa.byteClasses)
          maxMatchId := nnfa.special.maxMatchId * (1 <<< Nfa.Noncontiguous.stride2 nnfa.byteClasses)
          startUnanchoredId := nnfa.special.startUnanchoredId * (1 <<< Nfa.Noncontiguous.stride2 nnfa.byteClasses)
          startAnchoredId := DFA.DEAD } } := rfl

theorem dfa_first_of_class (c : ByteClasses) : ∀ n, n < 256 →
    ∃ r, r ≤ n ∧ c.get r.toUInt8 = c.get n.toUInt8 ∧ (r = 0 ∨ c.get (r - 1).toUInt8 ≠ c.get r.toUInt8) := by
  intro n
  induction n with
  | zero => intro _; exact ⟨0, Nat.le_refl _, rfl, Or.inl rfl⟩
  | succ n ih =>
    intro hn
    by_cases h : c.get n.toUInt8 = c.get (n + 1).toUInt8
    · obtain ⟨r, h1, h2, h3⟩ := ih (by omega)
      exact ⟨r, by omega, h2.trans h, h3⟩
    · exact ⟨n + 1, Nat.le_refl _, rfl, Or.inr (by simpa using h)⟩

theorem dfaFold_inv {nnfa : NFA} {pats : Array ByteArray} (wf : FailWF nnfa pats)
    (hmono : ∀ b : UInt8, (nnfa.byteClasses.get b).toNat < alphabetLen nnfa.byteClasses) :
    ∀ m, m ≤ nnfa.states.size →
      (dfaFold nnfa m).1.size = nnfa.states.size * (1 <<< stride2 nnfa.byteClasses) ∧
      (dfaFold nnfa m).2.size = nnfa.special.maxMatchId - 1 ∧
      (∀ s0, s0 < m → ∀ buf lo hi, nnfa.Lab s0 buf lo hi → ∀ b : UInt8,
        (dfaFold nnfa m).1[s0 * (1 <<< stride2 nnfa.byteClasses) + (nnfa.byteClasses.get b).toNat]! =
          nnfa.nextState false s0 b * (1 <<< stride2 nnfa.byteClasses)) ∧
      (∀ s0, s0 < m → 2 ≤ s0 → s0 - 2 < nnfa.special.maxMatchId - 1 →
        nnfa.states[s0]!.isMatch = true →
        (dfaFold nnfa m).2[s0 - 2]! = nnfa.states[s0]!.«matches») := by
  have hst := dfa_st_pos nnfa.byteClasses
  have hal := dfa_alphabetLen_le nnfa.byteClasses
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨by simp [dfaFold], by simp [dfaFold], fun s0 h => by omega, fun s0 h => by omega⟩
  | succ m ih =>
    intro hm
    obtain ⟨ih1, ih2, ih3, ih4⟩ := ih (by omega)
    rw [dfaFold_succ]
    generalize dfaFold nnfa m = P at ih1 ih2 ih3 ih4 ⊢
    obtain ⟨trans, ms⟩ := P
    simp only [dfaStep]
    simp only [] at ih1 ih2 ih3 ih4
    generalize hstd : 1 <<< stride2 nnfa.byteClasses = st at ih1 ih2 ih3 ih4 hst hal ⊢
    have hs : Srt nnfa.states[m]!.sparse.toList := wf.trans.sparse_sorted m
    have hmlt : m < nnfa.states.size := by omega
    have hbd : ∀ r, r < 256 →
        m * st + (nnfa.byteClasses.get r.toUInt8).toNat < trans.size := by
      intro r _
      have h1 := hmono r.toUInt8
      have h2 : (m + 1) * st ≤
          nnfa.states.size * st := Nat.mul_le_mul_right _ hmlt
      have h3 : (m + 1) * st =
          m * st + st := Nat.succ_mul _ _
      omega
    obtain ⟨r1, r2, r3⟩ := sparseIter_row nnfa.states[m]!.sparse hs nnfa.byteClasses
      (m * st)
      (fun byte old => (if (old == FAIL) = true then
          (if (nnfa.states[m]!.fail == DEAD) = true then DEAD
            else nnfa.nextState false nnfa.states[m]!.fail byte)
        else old) * st) 256 0 trans 256 0 rfl (by omega) hbd (sp_zero _)
    generalize sparseIter nnfa.states[m]!.sparse nnfa.byteClasses _ trans = T at r1 r2 r3 ⊢
    refine ⟨by rw [r1]; exact ih1, ?_, ?_, ?_⟩
    · by_cases hmm : nnfa.states[m]!.isMatch = true
      · rw [ite_pos' hmm]; simp only [Array.size_set!]; exact ih2
      · rw [ite_neg' hmm]; exact ih2
    · intro s0 hs0 buf lo hi hlab b
      have hcb := hmono b
      have hrow : ∀ r, (nnfa.byteClasses.get r).toNat < st :=
        fun r => by have := hmono r; omega
      by_cases hs0m : s0 < m
      · have h2 : (s0 + 1) * st ≤ m * st :=
          Nat.mul_le_mul_right _ hs0m
        have h3 : (s0 + 1) * st =
            s0 * st + st := Nat.succ_mul _ _
        rcases r2 (s0 * st + (nnfa.byteClasses.get b).toNat) with h | ⟨r, _, _, hq, _⟩
        · rw [h]; exact ih3 s0 hs0m buf lo hi hlab b
        · have := hrow b
          have := hrow r.toUInt8
          omega
      · have hs0m' : s0 = m := by omega
        subst hs0m'
        have hV : ∀ r : Nat, (if (lk r.toUInt8 nnfa.states[s0]!.sparse.toList == FAIL) = true then
            (if (nnfa.states[s0]!.fail == DEAD) = true then DEAD
              else nnfa.nextState false nnfa.states[s0]!.fail r.toUInt8)
          else lk r.toUInt8 nnfa.states[s0]!.sparse.toList) * st =
            nnfa.nextState false s0 r.toUInt8 * st := by
          intro r
          exact congrArg (· * st) (dfa_row_value wf hlab r.toUInt8)
        have hW : ∀ r r', r < 256 → r' < 256 →
            nnfa.byteClasses.get r.toUInt8 = nnfa.byteClasses.get r'.toUInt8 →
            (if (lk r.toUInt8 nnfa.states[s0]!.sparse.toList == FAIL) = true then
              (if (nnfa.states[s0]!.fail == DEAD) = true then DEAD
                else nnfa.nextState false nnfa.states[s0]!.fail r.toUInt8)
            else lk r.toUInt8 nnfa.states[s0]!.sparse.toList) * st =
            (if (lk r'.toUInt8 nnfa.states[s0]!.sparse.toList == FAIL) = true then
              (if (nnfa.states[s0]!.fail == DEAD) = true then DEAD
                else nnfa.nextState false nnfa.states[s0]!.fail r'.toUInt8)
            else lk r'.toUInt8 nnfa.states[s0]!.sparse.toList) * st := by
          intro r r' _ _ hc
          rw [hV, hV]
          congr 1
          unfold NFA.nextState
          exact dfa_go_cls wf.trans hc _ _
        obtain ⟨r, hrb, hrc, hfirst⟩ := dfa_first_of_class nnfa.byteClasses b.toNat b.toNat_lt
        have hbb : b.toNat.toUInt8 = b := UInt8.ofNat_toNat
        rw [hbb] at hrc
        have hr256 : r < 256 := by have := b.toNat_lt; omega
        have hcond : (r = 0 ∧ (nnfa.byteClasses.get r.toUInt8).toNat ≠ 256) ∨
            (0 < r ∧ nnfa.byteClasses.get (r - 1).toUInt8 ≠ nnfa.byteClasses.get r.toUInt8) := by
          rcases hfirst with h | h
          · left; refine ⟨h, ?_⟩; have := (nnfa.byteClasses.get r.toUInt8).toNat_lt; omega
          · right
            refine ⟨?_, h⟩
            apply Nat.pos_of_ne_zero; intro h0; subst h0; exact h (by simp)
        have := r3 hW r (Nat.zero_le _) hr256 (by
          rcases hcond with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr ⟨h1, h2⟩)
        rw [← hrc, this, hV]
        congr 1
        unfold NFA.nextState
        exact dfa_go_cls wf.trans hrc _ _
    · intro s0 hs0 h2 hlt hmat
      by_cases hmm : nnfa.states[m]!.isMatch = true
      · rw [ite_pos' hmm, arr_get!_set!]
        by_cases hs0m : s0 = m
        · subst hs0m
          rw [ite_pos' ⟨rfl, by rw [ih2]; exact hlt⟩]
        · have hs0m' : s0 < m := by omega
          rw [ite_neg' (by omega)]
          exact ih4 s0 hs0m' h2 hlt hmat
      · rw [ite_neg' hmm]
        by_cases hs0m : s0 = m
        · subst hs0m; exact absurd hmat hmm
        · exact ih4 s0 (by omega) h2 hlt hmat

theorem dfa_mul_le {a b k : Nat} (hk : 0 < k) : a * k ≤ b * k ↔ a ≤ b :=
  ⟨fun h => Nat.le_of_mul_le_mul_right h hk, fun h => Nat.mul_le_mul_right k h⟩

theorem dfa_mul_eq_zero {a k : Nat} (hk : 0 < k) : (a * k == 0) = (a == 0) := by
  by_cases ha : a = 0
  · simp [ha]
  · have : a * k ≠ 0 := Nat.mul_ne_zero ha (Nat.pos_iff_ne_zero.mp hk)
    have h1 : (a * k == 0) = false := by simpa using this
    have h2 : (a == 0) = false := by simpa using ha
    rw [h1, h2]

/-- The DFA's `nextState` on a row's start is the NFA's, times the stride. -/
theorem dfa_nextState {nnfa : NFA} {pats : Array ByteArray} (wf : FailWF nnfa pats)
    (hmono : ∀ b : UInt8, (nnfa.byteClasses.get b).toNat < alphabetLen nnfa.byteClasses)
    {s0 : Nat} {buf : ByteArray} {lo hi : Nat} (hl : nnfa.Lab s0 buf lo hi) (b : UInt8) :
    (DFA.fromNoncontiguous nnfa).nextState (s0 * (1 <<< stride2 nnfa.byteClasses)) b =
      nnfa.nextState false s0 b * (1 <<< stride2 nnfa.byteClasses) := by
  have := (dfaFold_inv wf hmono nnfa.states.size (Nat.le_refl _)).2.2.1 s0
    (wf.trans.lab_lt _ _ _ _ hl) buf lo hi hl b
  unfold DFA.nextState
  rw [dfaFold_unfold]
  exact this

theorem dfa_isDead (nnfa : NFA) (s0 : Nat) :
    DFA.isDead (DFA.fromNoncontiguous nnfa) (s0 * (1 <<< stride2 nnfa.byteClasses)) = nnfa.isDead s0 :=
  dfa_mul_eq_zero (dfa_st_pos _)

theorem dfa_isSpecial (nnfa : NFA) (s0 : Nat) :
    DFA.isSpecial (DFA.fromNoncontiguous nnfa) (s0 * (1 <<< stride2 nnfa.byteClasses)) =
      nnfa.isSpecial s0 := by
  rw [dfaFold_unfold]
  simp only [DFA.isSpecial, NFA.isSpecial, dfa_mul_le (dfa_st_pos nnfa.byteClasses)]

theorem dfa_isMatch (nnfa : NFA) (s0 : Nat) :
    DFA.isMatch (DFA.fromNoncontiguous nnfa) (s0 * (1 <<< stride2 nnfa.byteClasses)) =
      nnfa.isMatch s0 := by
  rw [dfaFold_unfold]
  simp only [DFA.isMatch, NFA.isMatch, bne, DFA.DEAD, Nfa.Noncontiguous.DEAD,
    dfa_mul_eq_zero (dfa_st_pos nnfa.byteClasses), dfa_mul_le (dfa_st_pos nnfa.byteClasses)]

theorem dfa_matchPattern {nnfa : NFA} {pats : Array ByteArray} (wf : FailWF nnfa pats)
    (hmono : ∀ b : UInt8, (nnfa.byteClasses.get b).toNat < alphabetLen nnfa.byteClasses)
    (hmatch : ∀ s buf lo hi, nnfa.Lab s buf lo hi → nnfa.isMatch s = nnfa.states[s]!.isMatch)
    {s0 : Nat} {buf : ByteArray} {lo hi : Nat} (hl : nnfa.Lab s0 buf lo hi)
    (hm : nnfa.isMatch s0 = true) :
    DFA.matchPattern (DFA.fromNoncontiguous nnfa) (s0 * (1 <<< stride2 nnfa.byteClasses)) 0 =
      nnfa.matchPattern s0 0 := by
  have hm' : nnfa.states[s0]!.isMatch = true := by rw [← hmatch s0 buf lo hi hl]; exact hm
  simp only [NFA.isMatch, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hm
  obtain ⟨h0, h1⟩ := NFA.Lab.ne_dead_fail wf.trans hl
  have h2 : 2 ≤ s0 := by simp only [DEAD, FAIL] at h0 h1; omega
  have F3 := (dfaFold_inv wf hmono nnfa.states.size (Nat.le_refl _)).2.2.2 s0
    (wf.trans.lab_lt _ _ _ _ hl) h2 (by omega) hm'
  unfold DFA.matchPattern
  rw [dfaFold_unfold]
  simp only []
  rw [dfa_mul_shiftRight, F3]
  rfl

theorem dfa_sem {nnfa : NFA} {pats : Array ByteArray} (wf : FailWF nnfa pats)
    (hsem : Sem nnfa pats nnfa.Lab)
    (hmono : ∀ b : UInt8, (nnfa.byteClasses.get b).toNat < alphabetLen nnfa.byteClasses)
    (hmatch : ∀ s buf lo hi, nnfa.Lab s buf lo hi → nnfa.isMatch s = nnfa.states[s]!.isMatch) :
    Sem (DFA.fromNoncontiguous nnfa) pats (DFA.Lab nnfa) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro buf lo
    exact ⟨nnfa.special.startUnanchoredId, rfl, NFA.Lab.start buf lo⟩
  · rintro s buf lo hi ⟨s0, rfl, hl⟩
    have := hsem.alive s0 buf lo hi hl
    exact (dfa_isDead nnfa s0).trans this
  · rintro s buf lo hi ⟨s0, rfl, hl⟩
    have := hsem.special s0 buf lo hi hl
    exact (dfa_isSpecial nnfa s0).trans (this.trans (dfa_isMatch nnfa s0).symm)
  · rintro s buf lo hi ⟨s0, rfl, hl⟩ hle hhi
    obtain ⟨k, hk1, hk2, hk3, hk4, hk5⟩ := hsem.next s0 buf lo hi hl hle hhi
    have hn := dfa_nextState wf hmono hl buf[hi]!
    refine ⟨k, hk1, hk2, hk3, fun hno => ?_, fun hno => ?_⟩
    · exact ⟨nnfa.nextState false s0 buf[hi]!, hn, hk4 hno⟩
    · obtain ⟨h1, h2⟩ := hk5 hno
      show DFA.isSpecial _ _ = true ∧ DFA.isDead _ _ = true
      show DFA.isSpecial _ ((DFA.fromNoncontiguous nnfa).nextState _ _) = true ∧
        DFA.isDead _ ((DFA.fromNoncontiguous nnfa).nextState _ _) = true
      rw [hn, dfa_isSpecial, dfa_isDead]
      exact ⟨h1, h2⟩
  · rintro s buf lo hi ⟨s0, rfl, hl⟩ hm
    have hm0 : nnfa.isMatch s0 = true := by rw [← dfa_isMatch nnfa s0]; exact hm
    obtain ⟨c, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8⟩ := hsem.isMatch s0 buf lo hi hl hm0
    have hmp : Automaton.matchPattern (DFA.fromNoncontiguous nnfa) (s0 * (1 <<< stride2 nnfa.byteClasses)) 0 =
        Automaton.matchPattern nnfa s0 0 := dfa_matchPattern wf hmono hmatch hl hm0
    rw [hmp]
    exact ⟨c, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8⟩
  · rintro s buf lo hi ⟨s0, rfl, hl⟩ hm
    have hm0 : nnfa.isMatch s0 = false := by rw [← dfa_isMatch nnfa s0]; exact hm
    exact hsem.notMatch s0 buf lo hi hl hm0

/-- primary-spec (aho-corasick): the DFA built from the noncontiguous NFA has `Sem`, so its search is the leftmost-first
match (`tryFindFwd_spec`).
P18.6g: the DFA of the needles has `Sem`. -/
theorem DFA.fromNoncontiguous_sem (pats : Array ByteArray) (hpos : 0 < pats.size)
    (hne : ∀ i, i < pats.size → 0 < pats[i]!.size) :
    Sem (DFA.fromNoncontiguous (NFA.new pats)) pats (DFA.Lab (NFA.new pats)) := by
  obtain ⟨π, τ, R⟩ := new_ren pats hpos hne
  have hmono : ∀ b : UInt8, ((NFA.new pats).byteClasses.get b).toNat <
      Nfa.Noncontiguous.alphabetLen (NFA.new pats).byteClasses := by
    rw [R.bc]; exact (lay_unshuffled pats hpos hne).mono
  exact dfa_sem (new_failWF pats hpos hne) (new_sem pats hpos hne) hmono (new_isMatch pats hpos hne)

/-- info: 'Leangrep.AhoCorasick.DFA.fromNoncontiguous_sem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DFA.fromNoncontiguous_sem

end Leangrep.AhoCorasick
