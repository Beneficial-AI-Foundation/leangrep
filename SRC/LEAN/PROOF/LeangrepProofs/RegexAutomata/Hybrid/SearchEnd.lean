import PROOF.LeangrepProofs.GrepRegex.PrefilterCut
import PROOF.LeangrepProofs.RegexAutomata.Hybrid.Search
import PROOF.LeangrepProofs.RegexAutomata.Nfa.Thompson.Nfa

/-!
# The lazy DFA reads the end of `Input` (PLAN.md P21.20)

`DFA.trySearchFwd` and `trySearchRev` search the input itself (`DFA.endInput`), not its cut: `eoiFwd` and `fwdFinishRO`
take the end of input at `min input.haystackEnd input.haystack.size`, and the reverse search's start reads its
look-behind byte only below the end (`Util.Start.Config.fromInputReverse`). This module proves that the forward and the
reverse search of a valid input answer what they answer on its cut `i.cut` (the copy of the haystack up to its end),
the cache included: `findFwdImp_cut` and `findRevImp_cut`. Each is an induction on its loop, as `loop_s_all` is for the
read-only loops of two inputs: the loops read the haystack only below `input.end`, which is at most the end, where the
cut and the haystack agree (`Input.logical_getElem!`), and the prefilter reads only the span it is given when it is
local (`GrepRegex.Choice.find_extract`, `prefilter_cut`). `DFA.trySearchRev_cut` is the reverse search's entry;
`SearchRO.lean` puts the forward one together with `findFwdImpFast_eq`: `DFA.trySearchFwd_cut`, which
`DFA.trySearchFwd_spec` reads.
-/

namespace Leangrep.RegexAutomata

namespace Input

/-- What the lazy DFA's search needs of an input for its cut to answer alike: `Input.Valid` without the bound on the
haystack's size, which a local prefilter gives (`GrepRegex.Choice.isLocal_size`). -/
structure EndOk (i : Input) : Prop where
  end_le : i.end ≤ i.haystackEnd
  hend_le : i.haystackEnd ≤ i.haystack.size
  hs_le : i.haystackStart ≤ i.start

theorem Valid.endOk {i : Input} (h : i.Valid) : i.EndOk := ⟨h.end_le, h.hend_le, h.hs_le⟩

theorem cut_size (i : Input) : i.cut.haystack.size = min i.haystackEnd i.haystack.size := by
  show (i.haystack.extract 0 i.haystackEnd).size = _
  rw [ByteArray.size_extract]; omega

theorem logical_getElem! (i : Input) (k : Nat) (hk : k < i.haystackEnd) : i.logical[k]! = i.haystack[k]! := by
  unfold logical
  by_cases h : k < i.haystack.size
  · have h1 : k < (i.haystack.extract 0 i.haystackEnd).size := by rw [ByteArray.size_extract]; omega
    rw [getElem!_pos (i.haystack.extract 0 i.haystackEnd) k h1, getElem!_pos i.haystack k h, ByteArray.getElem_extract]
    simp
  · have h1 : ¬ k < (i.haystack.extract 0 i.haystackEnd).size := by rw [ByteArray.size_extract]; omega
    rw [getElem!_neg _ k h1, getElem!_neg _ k h]

theorem logical_getElem? (i : Input) (k : Nat) (hk : k < i.haystackEnd) : i.logical[k]? = i.haystack[k]? := by
  unfold logical
  by_cases h : k < i.haystack.size
  · have h1 : k < (i.haystack.extract 0 i.haystackEnd).size := by rw [ByteArray.size_extract]; omega
    rw [getElem?_pos (i.haystack.extract 0 i.haystackEnd) k h1, getElem?_pos i.haystack k h, ByteArray.getElem_extract]
    simp
  · have h1 : ¬ k < (i.haystack.extract 0 i.haystackEnd).size := by rw [ByteArray.size_extract]; omega
    rw [getElem?_neg _ k h1, getElem?_neg _ k h]

/-- `setStart` of the cut is the cut of `setStart`, for a valid input and a start at most one past its end. -/
theorem cut_setStart (i : Input) (hv : i.EndOk) (q : Nat) : i.cut.setStart q = (i.setStart q).cut := by
  have h1 : i.cut.haystack.size = i.haystackEnd := by rw [cut_size]; exact Nat.min_eq_left hv.hend_le
  unfold setStart setSpan
  have he1 : (decide (i.span.end ≤ i.cut.haystack.size)) = true := by
    rw [h1]; exact decide_eq_true hv.end_le
  have he2 : (decide (i.span.end ≤ i.haystack.size)) = true := decide_eq_true (Nat.le_trans hv.end_le hv.hend_le)
  by_cases hq : q ≤ i.span.end + 1
  · simp only [show i.cut.span = i.span from rfl, he1, he2, Bool.true_and, decide_eq_true hq, ↓reduceIte]
    rfl
  · have hq' : decide (q ≤ i.span.end + 1) = false := decide_eq_false hq
    simp only [show i.cut.span = i.span from rfl, he1, he2, Bool.true_and, hq', Bool.false_eq_true, ↓reduceIte]
    rfl

end Input

namespace Util.Start.Config

/-- The forward start's look-behind byte, below a start at most the end. -/
theorem fromInputForward_cut (i : Input) (hs : i.haystackStart ≤ i.haystackEnd) (he : i.start ≤ i.haystackEnd) :
    fromInputForward i.cut = fromInputForward i := by
  unfold fromInputForward
  by_cases h : i.start = i.haystackStart
  · have h1 : (i.cut.start == i.cut.haystackStart) = true := beq_iff_eq.mpr h
    have h2 : (i.start == i.haystackStart) = true := beq_iff_eq.mpr h
    simp only [h1, h2, ↓reduceIte]; rfl
  · have h1 : (i.cut.start == i.cut.haystackStart) = false := beq_eq_false_iff_ne.mpr h
    have h2 : (i.start == i.haystackStart) = false := beq_eq_false_iff_ne.mpr h
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
    have : i.cut.haystack[i.start - 1]? = i.haystack[i.start - 1]? := Input.logical_getElem? i _ (by omega)
    rw [show i.cut.start = i.start from rfl, this]; rfl

/-- The reverse start's look-behind byte: none at or past the end, on the haystack and on its cut alike. -/
theorem fromInputReverse_cut (i : Input) : fromInputReverse i.cut = fromInputReverse i := by
  unfold fromInputReverse
  have hc : i.cut.haystackEnd = min i.haystackEnd i.haystack.size := Input.cut_size i
  by_cases h1 : i.end < i.haystackEnd
  · by_cases h2 : i.end < i.haystack.size
    · have : i.cut.end < i.cut.haystackEnd := by rw [hc]; show i.end < _; omega
      simp only [this, h1, ↓reduceIte]
      rw [show i.cut.end = i.end from rfl, show i.cut.haystack = i.logical from rfl, Input.logical_getElem? i _ h1]; rfl
    · have : ¬ i.cut.end < i.cut.haystackEnd := by rw [hc]; show ¬ i.end < _; omega
      simp only [this, h1, ↓reduceIte, getElem?_neg i.haystack i.end h2]; rfl
  · have : ¬ i.cut.end < i.cut.haystackEnd := by rw [hc]; show ¬ i.end < _; omega
    simp only [this, h1, ↓reduceIte]; rfl

end Util.Start.Config

namespace Hybrid
open Search

theorem startStateForward_cut (dfa : DFA) (i : Input) (hs : i.haystackStart ≤ i.haystackEnd)
    (he : i.start ≤ i.haystackEnd) :
    dfa.startStateForward i.cut = dfa.startStateForward i := by
  unfold DFA.startStateForward
  rw [Util.Start.Config.fromInputForward_cut i hs he]; rfl

theorem startStateReverse_cut (dfa : DFA) (i : Input) : dfa.startStateReverse i.cut = dfa.startStateReverse i := by
  unfold DFA.startStateReverse
  rw [Util.Start.Config.fromInputReverse_cut i]; rfl

/-- A local prefilter's search of the cut, for a span ending at most at the end, is its search of the haystack. -/
theorem prefilter_cut (pre : Option Util.Prefilter) (i : Input) (hv : i.EndOk)
    (hl : Util.Prefilter.isLocalOpt pre i.haystack = true) (p : Util.Prefilter) (hp : pre = some p) (a e : Nat)
    (he : e ≤ i.haystackEnd) : p.find i.cut.haystack ⟨a, e⟩ = p.find i.haystack ⟨a, e⟩ := by
  subst hp
  have hc : p.pre.isLocal i.haystack = true := hl
  show p.pre.find (i.haystack.extract 0 i.haystackEnd) ⟨a, e⟩ = p.pre.find i.haystack ⟨a, e⟩
  have hsz : i.haystackEnd ≤ i.haystack.size := hv.hend_le
  have hcE : p.pre.isLocal (i.haystack.extract 0 i.haystackEnd) = true := by
    have hsz' := GrepRegex.Choice.isLocal_size p.pre i.haystack hc
    unfold Util.Prefilter.Choice.isLocal at hc ⊢
    rw [Bool.and_eq_true] at hc ⊢
    refine ⟨?_, hc.2⟩
    rw [beq_iff_eq]
    exact USize.toNat_ofNat_of_lt' (by rw [ByteArray.size_extract]; omega)
  by_cases hE : i.haystackEnd < i.haystack.size
  · by_cases hlt : e < i.haystackEnd
    · rw [← GrepRegex.Choice.find_extract p.pre (i.haystack.extract 0 i.haystackEnd) hcE a e
          (by rw [ByteArray.size_extract]; omega),
        ← GrepRegex.Choice.find_extract p.pre i.haystack hc a e (by omega), ByteArray.extract_extract]
      congr 2 <;> omega
    · have : e = i.haystackEnd := by omega
      subst this
      exact GrepRegex.Choice.find_extract p.pre i.haystack hc a _ hE
  · have : i.haystackEnd = i.haystack.size := by omega
    rw [this, ByteArray.extract_zero_size]

/-! ## The forward search -/

section Fwd

/-- A public copy of `Search.scanFwdFast_stopped` (private there). -/
theorem scanFwdFast_stopped' (classes : ByteArray) (trans : Array LazyStateID)
    (hay : ByteArray) (stop pos : Nat) (sid : LazyStateID)
    (h : (scanFwdFast classes trans hay stop pos sid).stopped = true) :
    pos ≤ (scanFwdFast classes trans hay stop pos sid).pos ∧
      (scanFwdFast classes trans hay stop pos sid).pos < stop := by
  rw [scanFwdFast] at h ⊢
  split
  · rename_i hlt
    dsimp only
    split
    · exact ⟨Nat.le_refl _, hlt⟩
    · rename_i htag
      simp only [hlt, ↓reduceIte, htag] at h
      have := scanFwdFast_stopped' classes trans hay stop (pos + 1) _ h
      omega
  · rename_i hlt
    simp [hlt] at h
termination_by stop - pos


/-- `eoiFwd` reads the span's end, the end of input and the byte at the span's end below it. -/
theorem eoiFwd_congr (dfa : DFA) (i i' : Input) (sid : LazyStateID) (mat : Option HalfMatch)
    (he : i'.getSpan.end = i.getSpan.end)
    (hm : min i'.haystackEnd i'.haystack.size = min i.haystackEnd i.haystack.size)
    (hb : ∀ k, k < min i.haystackEnd i.haystack.size → i'.haystack[k]! = i.haystack[k]!) :
    eoiFwd dfa i' sid mat = eoiFwd dfa i sid mat := by
  unfold eoiFwd
  by_cases h : i.getSpan.end < min i.haystackEnd i.haystack.size
  · have h' : i'.getSpan.end < min i'.haystackEnd i'.haystack.size := by rw [he, hm]; exact h
    rw [dite_eq_left_of_eq_true (eq_true h'), dite_eq_left_of_eq_true (eq_true h)]
    have hb' : i'.haystack[i'.getSpan.end]'(Nat.lt_of_lt_of_le h' (Nat.min_le_right _ _)) =
        i.haystack[i.getSpan.end]'(Nat.lt_of_lt_of_le h (Nat.min_le_right _ _)) := by
      rw [← getElem!_pos i'.haystack _ (Nat.lt_of_lt_of_le h' (Nat.min_le_right _ _)),
        ← getElem!_pos i.haystack _ (Nat.lt_of_lt_of_le h (Nat.min_le_right _ _)), he]
      exact hb _ h
    rw [hb']
    simp only [he]
  · have h' : ¬ i'.getSpan.end < min i'.haystackEnd i'.haystack.size := by rw [he, hm]; exact h
    rw [dite_eq_right_of_eq_false (eq_false h'), dite_eq_right_of_eq_false (eq_false h), hm]

theorem eoiFwd_cut (dfa : DFA) (i : Input) (sid : LazyStateID) (mat : Option HalfMatch) :
    eoiFwd dfa i.cut sid mat = eoiFwd dfa i sid mat := by
  refine eoiFwd_congr dfa i i.cut sid mat rfl ?_ ?_
  · show min i.cut.haystack.size i.cut.haystack.size = _
    rw [Nat.min_self, Input.cut_size]
  · intro k hk; exact Input.logical_getElem! i k (Nat.lt_of_lt_of_le hk (Nat.min_le_left _ _))

theorem fwdFinish_cut (dfa : DFA) (i : Input) (sid : LazyStateID) (mat : Option HalfMatch) :
    fwdFinish dfa i.cut sid mat = fwdFinish dfa i sid mat := by
  unfold fwdFinish; rw [eoiFwd_cut]; rfl

theorem prefilterRestart_cut (dfa : DFA) (i : Input) (hv : i.EndOk) (hz : i.haystackStart ≤ i.haystackEnd) (q : Nat)
    (hq2 : q ≤ i.end) :
    prefilterRestart dfa i.cut q = prefilterRestart dfa i q := by
  unfold prefilterRestart initFwd
  rw [Input.cut_setStart i hv q]
  have hs : (i.setStart q).haystackStart ≤ (i.setStart q).haystackEnd ∧ (i.setStart q).start ≤ (i.setStart q).haystackEnd := by
    unfold Input.setStart Input.setSpan
    have : (decide (i.span.end ≤ i.haystack.size) && decide (q ≤ i.span.end + 1)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨Nat.le_trans hv.end_le hv.hend_le, by show q ≤ i.end + 1; omega⟩
    simp only [this, ↓reduceIte]
    exact ⟨hz, by show q ≤ i.haystackEnd; exact Nat.le_trans hq2 hv.end_le⟩
  exact startStateForward_cut dfa _ hs.1 hs.2

/-- Two inputs the forward loop from `lo` on cannot tell apart: `i'` is the cut of `i`
(`FwdSame.cut`). -/
structure FwdSame (dfa : DFA) (pre : Option Util.Prefilter) (i i' : Input) : Prop where
  «end» : i'.end = i.end
  hay : ∀ k, k < i.end → i'.haystack[k]! = i.haystack[k]!
  finish : ∀ sid mat, fwdFinish dfa i' sid mat = fwdFinish dfa i sid mat
  restart : ∀ q, q ≤ i.end → prefilterRestart dfa i' q = prefilterRestart dfa i q
  endsz : i.end ≤ i.haystack.size
  sz : ∀ p, pre = some p → i.haystack.size < USize.size
  pre : ∀ p, pre = some p → ∀ a, p.find i'.haystack ⟨a, i.end⟩ = p.find i.haystack ⟨a, i.end⟩

/-- The loop's claim at `«at»`. -/
def LoopC (dfa : DFA) (pre : Option Util.Prefilter) (earliest univ : Bool) (i i' : Input) («at» : Nat) : Prop :=
  ∀ sid mat, fwdLoop dfa i' pre earliest univ «at» sid mat = fwdLoop dfa i pre earliest univ «at» sid mat

/-- The second half's claim at `«at»`. -/
def AfterC (dfa : DFA) (pre : Option Util.Prefilter) (earliest univ : Bool) (i i' : Input) («at» : Nat) : Prop :=
  ∀ (h : «at» < i.end) (h' : «at» < i'.end) sid mat,
    fwdAfter dfa i' pre earliest univ «at» sid mat h' = fwdAfter dfa i pre earliest univ «at» sid mat h

theorem scanFwdFast_agree (cl : ByteArray) (tr : Array LazyStateID) (h1 h2 : ByteArray) (stop : Nat)
    (h : ∀ k, k < stop → h1[k]! = h2[k]!) :
    ∀ n pos sid, stop - pos = n → scanFwdFast cl tr h1 stop pos sid = scanFwdFast cl tr h2 stop pos sid := by
  intro n
  induction n with
  | zero =>
    intro pos sid hn
    have hp : ¬ pos < stop := by omega
    conv => lhs; rw [scanFwdFast]
    conv => rhs; rw [scanFwdFast]
    simp only [hp, ↓reduceIte]
  | succ n ih =>
    intro pos sid hn
    have hp : pos < stop := by omega
    conv => lhs; rw [scanFwdFast]
    conv => rhs; rw [scanFwdFast]
    simp only [hp, ↓reduceIte, h pos hp]
    split
    · rfl
    · exact ih _ _ (by omega)

theorem after_c {dfa : DFA} {pre : Option Util.Prefilter} {i i' : Input} (hS : FwdSame dfa pre i i')
    (earliest univ : Bool) («at» : Nat)
    (H : ∀ at', «at» < at' → LoopC dfa pre earliest univ i i' at') :
    AfterC dfa pre earliest univ i i' «at» := by
  intro h h' sid mat
  rw [fwdAfter.eq_def, fwdAfter.eq_def]
  dsimp only
  by_cases ht : sid.isTagged = true
  · simp only [ht, ↓reduceIte]
    by_cases hs : sid.isStart = true
    · simp only [hs, ↓reduceIte]
      cases pre with
      | none => exact H _ (by omega) _ _
      | some pf =>
        dsimp only
        rw [hS.end, hS.pre pf rfl «at»]
        cases hf : pf.find i.haystack ⟨«at», i.end⟩ with
        | none => rfl
        | some span =>
          dsimp only
          by_cases hgt : span.start > «at»
          · simp only [hgt, ↓reduceIte]
            have hle : span.start ≤ i.end :=
              Hybrid.prefilter_find_le pf i.haystack ⟨«at», i.end⟩ span hS.endsz (hS.sz pf rfl) hf
            cases univ
            · simp only [Bool.not_false, ↓reduceIte]
              rw [hS.restart span.start hle]
              congr 1; funext s; exact H _ hgt _ _
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              exact H _ hgt _ _
          · simp only [hgt, ↓reduceIte]
            exact H _ (by omega) _ _
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]
      by_cases hm : sid.isMatch = true
      · simp only [hm, ↓reduceIte]
        cases earliest
        · simp only [Bool.false_eq_true, ↓reduceIte]
          congr 1; funext c; exact H _ (by omega) _ _
        · simp only [↓reduceIte]
      · simp only [hm, Bool.false_eq_true, ↓reduceIte]
        by_cases hd : sid.isDead = true
        · simp only [hd, ↓reduceIte]
        · simp only [hd, Bool.false_eq_true, ↓reduceIte]
          rw [hS.hay «at» h]
  · simp only [ht, Bool.false_eq_true, ↓reduceIte]
    exact H _ (by omega) _ _

theorem loop_c {dfa : DFA} {pre : Option Util.Prefilter} {i i' : Input} (hS : FwdSame dfa pre i i')
    (earliest univ : Bool) («at» : Nat)
    (H : «at» < i.end → ∀ at', «at» < at' → LoopC dfa pre earliest univ i i' at') :
    LoopC dfa pre earliest univ i i' «at» := by
  intro sid mat
  rw [fwdLoop.eq_def, fwdLoop.eq_def]
  by_cases hat : «at» < i.end
  · have hat' : «at» < i'.end := hS.end ▸ hat
    have hA : ∀ at', «at» ≤ at' → AfterC dfa pre earliest univ i i' at' :=
      fun at' hle => after_c hS earliest univ at' (fun a ha => H hat a (by omega))
    rw [dite_eq_left_of_eq_true (eq_true hat'), dite_eq_left_of_eq_true (eq_true hat)]
    dsimp only
    by_cases ht : sid.isTagged = true
    · simp only [ht, ↓reduceIte]
      rw [hS.hay «at» hat]
      congr 1; funext u; congr 1; funext s
      exact hA «at» (Nat.le_refl _) hat hat' _ _
    · simp only [ht, Bool.false_eq_true, ↓reduceIte]
      congr 1; funext cache
      have hr : scanFwdFast dfa.classes.classes cache.trans i'.haystack i'.end «at» sid =
          scanFwdFast dfa.classes.classes cache.trans i.haystack i.end «at» sid := by
        rw [hS.end]
        exact scanFwdFast_agree _ _ _ _ _ hS.hay _ _ _ rfl
      by_cases hst : (scanFwdFast dfa.classes.classes cache.trans i.haystack i.end «at» sid).stopped = true
      · have hst' : (scanFwdFast dfa.classes.classes cache.trans i'.haystack i'.end «at» sid).stopped = true :=
          hr ▸ hst
        have hpos := scanFwdFast_stopped' _ _ _ _ _ _ hst
        simp only [hst, hst', Bool.not_true, Bool.false_eq_true, ↓reduceDIte]
        have key : ∀ (x y : Scan), x = y → «at» ≤ y.pos → ∀ (h1 : x.pos < i'.end) (h2 : y.pos < i.end) s,
            fwdAfter dfa i' pre earliest univ x.pos s mat h1 = fwdAfter dfa i pre earliest univ y.pos s mat h2 := by
          rintro x _ rfl hx h1 h2 s
          exact hA x.pos hx h2 h1 _ _
        by_cases hu : (scanFwdFast dfa.classes.classes cache.trans i.haystack i.end «at» sid).next.isUnknown = true
        · have hu' : (scanFwdFast dfa.classes.classes cache.trans i'.haystack i'.end «at» sid).next.isUnknown = true :=
            hr ▸ hu
          simp only [hu, hu', ↓reduceIte]
          congr 1
          · rw [hr]
          funext u
          congr 1
          · rw [hr, hS.hay _ hpos.2]
          funext s
          exact key _ _ hr hpos.1 _ _ s
        · have hu' : (scanFwdFast dfa.classes.classes cache.trans i'.haystack i'.end «at» sid).next.isUnknown = false := by
            rw [hr]; simpa using hu
          have hu1 : (scanFwdFast dfa.classes.classes cache.trans i.haystack i.end «at» sid).next.isUnknown = false := by
            simpa using hu
          simp only [hu1, hu', Bool.false_eq_true, ↓reduceIte]
          have key2 : ∀ (x y : Scan), x = y → «at» ≤ y.pos → ∀ (h1 : x.pos < i'.end) (h2 : y.pos < i.end),
              fwdAfter dfa i' pre earliest univ x.pos x.next mat h1 = fwdAfter dfa i pre earliest univ y.pos y.next mat h2 := by
            rintro x _ rfl hx h1 h2
            exact hA x.pos hx h2 h1 _ _
          exact key2 _ _ hr hpos.1 _ _
      · have hst' : (scanFwdFast dfa.classes.classes cache.trans i'.haystack i'.end «at» sid).stopped = false := by
          rw [hr]; simpa using hst
        have hst1 : (scanFwdFast dfa.classes.classes cache.trans i.haystack i.end «at» sid).stopped = false := by
          simpa using hst
        simp only [hst1, hst', Bool.not_false, ↓reduceDIte]
        rw [hr]
        exact hS.finish _ _
  · rw [dite_eq_right_of_eq_false (eq_false (hS.end ▸ hat : ¬ «at» < i'.end)), dite_eq_right_of_eq_false (eq_false hat)]
    exact hS.finish _ _

theorem loop_c_all {dfa : DFA} {pre : Option Util.Prefilter} {i i' : Input} (hS : FwdSame dfa pre i i')
    (earliest univ : Bool) : ∀ «at», LoopC dfa pre earliest univ i i' «at» := by
  suffices h : ∀ n «at», i.end - «at» = n → LoopC dfa pre earliest univ i i' «at» from
    fun «at» => h _ «at» rfl
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro «at» hn
    exact loop_c hS earliest univ «at» (fun hat at' hlt => ih (i.end - at') (by omega) at' rfl)

theorem findFwdImp_same {dfa : DFA} {pre : Option Util.Prefilter} {i i' : Input} (hS : FwdSame dfa pre i i')
    (hst : i'.start = i.start) (hinit : initFwd dfa i' = initFwd dfa i) (earliest : Bool) :
    findFwdImp dfa i' pre earliest = findFwdImp dfa i pre earliest := by
  unfold findFwdImp
  rw [hinit, hst, hS.end]
  dsimp only
  apply congrArg (fun f => initFwd dfa i >>= f); funext sid
  cases pre with
  | none =>
    dsimp only
    apply congrArg (fun f => liftM (Cache.searchStart i.start) >>= f); funext u
    exact loop_c_all hS earliest _ _ _ _
  | some pf =>
    dsimp only
    rw [hS.pre pf rfl]
    cases hf : pf.find i.haystack ⟨i.start, i.end⟩ with
    | none => rfl
    | some span =>
      dsimp only
      have hle : span.start ≤ i.end := Hybrid.prefilter_find_le pf i.haystack _ span hS.endsz (hS.sz pf rfl) hf
      split
      · rw [hS.restart span.start hle]
        apply congrArg (fun f => prefilterRestart dfa i span.start >>= f); funext x
        apply congrArg (fun f => liftM (Cache.searchStart span.start) >>= f); funext u
        exact loop_c_all hS earliest _ _ _ _
      · apply congrArg (fun f => liftM (Cache.searchStart span.start) >>= f); funext u
        exact loop_c_all hS earliest _ _ _ _

/-- The forward search of a valid input with a local prefilter answers what it answers on the input's cut, the cache
included. -/
theorem findFwdImp_cut (dfa : DFA) (i : Input) (pre : Option Util.Prefilter) (earliest : Bool) (hv : i.EndOk)
    (hse : i.start ≤ i.end) (hl : Util.Prefilter.isLocalOpt pre i.haystack = true) :
    findFwdImp dfa i.cut pre earliest = findFwdImp dfa i pre earliest := by
  have hz : i.haystackStart ≤ i.haystackEnd := Nat.le_trans hv.hs_le (Nat.le_trans hse hv.end_le)
  exact findFwdImp_same (i := i) (i' := i.cut)
    { «end» := rfl
      hay := fun k hk => Input.logical_getElem! i k (Nat.lt_of_lt_of_le hk hv.end_le)
      finish := fwdFinish_cut dfa i
      restart := prefilterRestart_cut dfa i hv hz
      pre := fun p hp a => prefilter_cut pre i hv hl p hp a i.end hv.end_le
      endsz := Nat.le_trans hv.end_le hv.hend_le
      sz := fun p hp => by subst hp; exact GrepRegex.Choice.isLocal_size p.pre i.haystack hl }
    rfl (by unfold initFwd; exact startStateForward_cut dfa i hz (Nat.le_trans hse hv.end_le)) earliest

/-- info: 'Leangrep.RegexAutomata.Hybrid.findFwdImp_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms findFwdImp_cut

end Fwd

/-! ## The reverse search -/

section Rev

/-- A public copy of `Search.scanRev_pos` (private there). -/
theorem scanRev_pos' (dfa : DFA) (cache : Cache) (hay : ByteArray) (lo pos : Nat)
    (sid : LazyStateID) (h : lo ≤ pos) :
    lo ≤ (scanRev dfa cache hay lo pos sid).pos ∧ (scanRev dfa cache hay lo pos sid).pos ≤ pos := by
  rw [scanRev]
  split
  · exact ⟨h, Nat.le_refl _⟩
  · split
    · exact ⟨h, Nat.le_refl _⟩
    · have := scanRev_pos' dfa cache hay lo (pos - 1) (dfa.nextStateUntagged cache sid hay[pos]!)
        (by omega)
      omega
termination_by pos

theorem scanRev_agree (dfa : DFA) (cache : Cache) (h1 h2 : ByteArray) (lo : Nat) :
    ∀ pos sid, (∀ k, k ≤ pos → h1[k]! = h2[k]!) → scanRev dfa cache h1 lo pos sid = scanRev dfa cache h2 lo pos sid := by
  intro pos
  induction pos with
  | zero =>
    intro sid h
    conv => lhs; rw [scanRev]
    conv => rhs; rw [scanRev]
    simp only [h 0 (Nat.le_refl _), Nat.zero_le, ↓reduceIte]
  | succ n ih =>
    intro sid h
    conv => lhs; rw [scanRev]
    conv => rhs; rw [scanRev]
    simp only [h (n + 1) (Nat.le_refl _), Nat.add_sub_cancel]
    split
    · rfl
    · split
      · rfl
      · exact ih _ (fun k hk => h k (by omega))

/-- `eoiRev` reads the span's start, the haystack's start and the byte before the span's start. -/
theorem eoiRev_congr (dfa : DFA) (i i' : Input) (sid : LazyStateID) (mat : Option HalfMatch)
    (hs : i'.getSpan.start = i.getSpan.start) (hhs : i'.haystackStart = i.haystackStart)
    (hb : i.haystackStart < i.getSpan.start → i'.haystack[i.getSpan.start - 1]! = i.haystack[i.getSpan.start - 1]!) :
    eoiRev dfa i' sid mat = eoiRev dfa i sid mat := by
  unfold eoiRev
  simp only [hs, hhs]
  by_cases h : i.getSpan.start > i.haystackStart
  · simp only [h, ↓reduceIte, hb h]
  · simp only [h, ↓reduceIte]

theorem eoiRev_cut (dfa : DFA) (i : Input) (he : i.end ≤ i.haystackEnd) (hse : i.start ≤ i.end) (sid : LazyStateID)
    (mat : Option HalfMatch) : eoiRev dfa i.cut sid mat = eoiRev dfa i sid mat := by
  refine eoiRev_congr dfa i i.cut sid mat rfl rfl (fun h => Input.logical_getElem! i _ ?_)
  have h1 : i.getSpan.start = i.start := rfl
  omega

/-- Two inputs the reverse loop cannot tell apart: `i'` is the cut of `i` (`findRevImp_cut`). -/
structure RevSame (dfa : DFA) (i i' : Input) : Prop where
  start : i'.start = i.start
  «end» : i'.end = i.end
  hay : ∀ k, k < i.end → i'.haystack[k]! = i.haystack[k]!
  finish : ∀ sid mat, revFinish dfa i' sid mat = revFinish dfa i sid mat

/-- The reverse loop's claim at `«at»`. -/
def RevLoopC (dfa : DFA) (earliest : Bool) (i i' : Input) («at» : Nat) : Prop :=
  «at» < i.end → ∀ sid mat (h : i.start ≤ «at») (h' : i'.start ≤ «at»),
    revLoop dfa i' earliest «at» sid mat h' = revLoop dfa i earliest «at» sid mat h

/-- The reverse second half's claim at `«at»`. -/
def RevAfterC (dfa : DFA) (earliest : Bool) (i i' : Input) («at» : Nat) : Prop :=
  «at» < i.end → ∀ sid mat (h : i.start ≤ «at») (h' : i'.start ≤ «at»),
    revAfter dfa i' earliest «at» sid mat h' = revAfter dfa i earliest «at» sid mat h

theorem after_rc {dfa : DFA} {i i' : Input} (hS : RevSame dfa i i') (earliest : Bool) («at» : Nat)
    (H : ∀ at', at' < «at» → RevLoopC dfa earliest i i' at') : RevAfterC dfa earliest i i' «at» := by
  intro hlt sid mat h h'
  rw [revAfter.eq_def, revAfter.eq_def]
  dsimp only
  have hN : ∀ m, (if hstart : «at» = i'.start then revFinish dfa i' sid m
        else revLoop dfa i' earliest («at» - 1) sid m (by omega)) =
      (if hstart : «at» = i.start then revFinish dfa i sid m
        else revLoop dfa i earliest («at» - 1) sid m (by omega)) := by
    intro m
    by_cases hs : «at» = i.start
    · have hs' : «at» = i'.start := by rw [hS.start]; exact hs
      rw [dite_eq_left_of_eq_true (eq_true hs'), dite_eq_left_of_eq_true (eq_true hs)]
      exact hS.finish _ _
    · have hs' : ¬ «at» = i'.start := by rw [hS.start]; exact hs
      rw [dite_eq_right_of_eq_false (eq_false hs'), dite_eq_right_of_eq_false (eq_false hs)]
      exact H («at» - 1) (by omega) (by omega) _ _ _ _
  simp only [hN, hS.hay «at» hlt]

theorem loop_rc {dfa : DFA} {i i' : Input} (hS : RevSame dfa i i') (earliest : Bool) («at» : Nat)
    (H : ∀ at', at' < «at» → RevLoopC dfa earliest i i' at') : RevLoopC dfa earliest i i' «at» := by
  intro hlt sid mat h h'
  have hA : ∀ at', at' ≤ «at» → RevAfterC dfa earliest i i' at' :=
    fun at' hle => after_rc hS earliest at' (fun a ha => H a (by omega))
  rw [revLoop.eq_def, revLoop.eq_def]
  dsimp only
  by_cases ht : sid.isTagged = true
  · simp only [ht, ↓reduceIte]
    rw [hS.hay «at» hlt]
    apply congrArg (fun f => liftM (Cache.searchUpdate «at») >>= f); funext u
    apply congrArg (fun f => step dfa sid i.haystack[«at»]! «at» >>= f); funext s
    exact hA «at» (Nat.le_refl _) hlt _ _ _ _
  · simp only [ht, Bool.false_eq_true, ↓reduceIte]
    apply congrArg (fun f => get >>= f); funext cache
    have hr : scanRev dfa cache i'.haystack i'.start «at» sid = scanRev dfa cache i.haystack i.start «at» sid := by
      rw [hS.start]; exact scanRev_agree dfa cache _ _ _ _ _ (fun k hk => hS.hay k (by omega))
    have hpos := scanRev_pos' dfa cache i.haystack i.start «at» sid h
    have key : ∀ (x y : Scan), x = y → y.pos ≤ «at» → ∀ (h1 : i'.start ≤ x.pos) (h2 : i.start ≤ y.pos) s m,
        revAfter dfa i' earliest x.pos s m h1 = revAfter dfa i earliest y.pos s m h2 := by
      rintro x _ rfl hx h1 h2 s m
      exact hA x.pos hx (by omega) s m h2 h1
    by_cases hst : (scanRev dfa cache i.haystack i.start «at» sid).stopped = true
    · have hst' : (scanRev dfa cache i'.haystack i'.start «at» sid).stopped = true := hr ▸ hst
      simp only [hst, hst', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hu : (scanRev dfa cache i.haystack i.start «at» sid).next.isUnknown = true
      · have hu' : (scanRev dfa cache i'.haystack i'.start «at» sid).next.isUnknown = true := hr ▸ hu
        simp only [hu, hu', ↓reduceIte]
        congr 1
        · rw [hr]
        funext u
        congr 1
        · rw [hr, hS.hay _ (by omega)]
        funext s
        exact key _ _ hr hpos.2 _ _ s mat
      · have hu' : (scanRev dfa cache i'.haystack i'.start «at» sid).next.isUnknown = false := by
          rw [hr]; simpa using hu
        have hu1 : (scanRev dfa cache i.haystack i.start «at» sid).next.isUnknown = false := by simpa using hu
        simp only [hu1, hu', Bool.false_eq_true, ↓reduceIte]
        have key2 : ∀ (x y : Scan), x = y → y.pos ≤ «at» → ∀ (h1 : i'.start ≤ x.pos) (h2 : i.start ≤ y.pos),
            revAfter dfa i' earliest x.pos x.next mat h1 = revAfter dfa i earliest y.pos y.next mat h2 := by
          rintro x _ rfl hx h1 h2
          exact hA x.pos hx (by omega) _ _ h2 h1
        exact key2 _ _ hr hpos.2 _ _
    · have hst' : (scanRev dfa cache i'.haystack i'.start «at» sid).stopped = false := by
        rw [hr]; simpa using hst
      have hst1 : (scanRev dfa cache i.haystack i.start «at» sid).stopped = false := by simpa using hst
      simp only [hst1, hst', Bool.not_false, ↓reduceIte]
      rw [hr]
      exact hS.finish _ _

theorem loop_rc_all {dfa : DFA} {i i' : Input} (hS : RevSame dfa i i') (earliest : Bool) :
    ∀ «at», RevLoopC dfa earliest i i' «at» := by
  intro «at»
  induction «at» using Nat.strongRecOn with
  | _ n ih => exact loop_rc hS earliest n ih

theorem findRevImp_same {dfa : DFA} {i i' : Input} (hS : RevSame dfa i i') (hinit : initRev dfa i' = initRev dfa i)
    (heoi : ∀ sid mat, eoiRev dfa i' sid mat = eoiRev dfa i sid mat) (earliest : Bool) :
    findRevImp dfa i' earliest = findRevImp dfa i earliest := by
  unfold findRevImp
  rw [hinit]
  apply congrArg (fun f => initRev dfa i >>= f); funext sid
  by_cases h : i.start < i.end
  · have h' : i'.start < i'.end := by rw [hS.start, hS.end]; exact h
    rw [dite_eq_left_of_eq_true (eq_true h'), dite_eq_left_of_eq_true (eq_true h)]
    have key : ∀ a b, a = b → ∀ (h1 : i'.start ≤ a) (h2 : i.start ≤ b), b < i.end →
        revLoop dfa i' earliest a sid none h1 = revLoop dfa i earliest b sid none h2 := by
      rintro a _ rfl h1 h2 hb
      exact loop_rc_all hS earliest a hb _ _ h2 h1
    congr 1
    · rw [hS.end]
    funext u
    exact key _ _ (by rw [hS.end]) _ _ (by omega)
  · have h' : ¬ i'.start < i'.end := by rw [hS.start, hS.end]; exact h
    rw [dite_eq_right_of_eq_false (eq_false h'), dite_eq_right_of_eq_false (eq_false h)]
    simp only [heoi]

/-- The reverse search of a valid input answers what it answers on the input's cut, the cache included. -/
theorem findRevImp_cut (dfa : DFA) (i : Input) (earliest : Bool) (he : i.end ≤ i.haystackEnd) (hse : i.start ≤ i.end) :
    findRevImp dfa i.cut earliest = findRevImp dfa i earliest :=
  findRevImp_same (i := i) (i' := i.cut)
    { start := rfl
      «end» := rfl
      hay := fun k hk => Input.logical_getElem! i k (Nat.lt_of_lt_of_le hk he)
      finish := fun sid mat => by unfold revFinish; rw [eoiRev_cut dfa i he hse]; rfl }
    (by unfold initRev; exact startStateReverse_cut dfa i) (eoiRev_cut dfa i he hse) earliest

/-- info: 'Leangrep.RegexAutomata.Hybrid.findRevImp_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms findRevImp_cut

end Rev

/-! ## The input the searches run on -/

theorem DFA.endInput_self (dfa : DFA) (i : Input) (h : i.haystack.size ≤ i.haystackEnd) : dfa.endInput i = i := by
  unfold DFA.endInput; split
  · exact Input.toEnd_self i h
  · rfl

theorem DFA.endInput_cut (dfa : DFA) (i : Input) : dfa.endInput i.cut = i.cut :=
  DFA.endInput_self dfa i.cut (Input.cut_haystackEnd i)

theorem DFA.endInput_anchored (dfa : DFA) (i : Input) : (dfa.endInput i).anchored = i.anchored := by
  unfold DFA.endInput; split
  · exact Input.toEnd_anchored i
  · rfl

theorem findRev_cut (dfa : DFA) (i : Input) (he : i.end ≤ i.haystackEnd) : findRev dfa i.cut = findRev dfa i := by
  unfold findRev
  have hd : i.cut.isDone = i.isDone := rfl
  rw [hd]
  by_cases h : i.isDone = true
  · simp only [h, ↓reduceIte]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    have hse : i.start ≤ i.end := by simpa [Input.isDone, Input.start, Input.end] using h
    exact findRevImp_cut dfa i i.getEarliest he hse

/-- The reverse lazy DFA's search of an input whose end is at most its haystack's size is its search of the input's
cut: a span past the end is cut (`DFA.endInput`), so no bound on the span is needed (`Hybrid.Regex.trySearch` builds
the reverse search's span from the forward match). -/
theorem DFA.trySearchRev_cut (dfa : DFA) (i : Input) (hE : i.haystackEnd ≤ i.haystack.size) :
    dfa.trySearchRev i.cut = dfa.trySearchRev i := by
  unfold DFA.trySearchRev
  rw [DFA.endInput_cut]
  by_cases hc : (dfa.nfa.hasEmpty && dfa.nfa.isUtf8 || decide (i.haystackEnd < i.end) ||
      !Util.Prefilter.isLocalOpt dfa.config.getPrefilter i.haystack) = true
  · have : dfa.endInput i = i.cut := by
      unfold DFA.endInput; simp only [hc, ↓reduceIte]; exact Input.toEnd_eq_cut i hE
    rw [this]
  · have hu : (dfa.nfa.hasEmpty && dfa.nfa.isUtf8) = false := by
      cases hx : (dfa.nfa.hasEmpty && dfa.nfa.isUtf8)
      · rfl
      · exfalso; apply hc; simp [hx]
    have he : i.end ≤ i.haystackEnd := by
      by_cases h : i.haystackEnd < i.end
      · exfalso; apply hc; simp [h]
      · omega
    have : dfa.endInput i = i := by unfold DFA.endInput; simp only [hc, Bool.false_eq_true, ↓reduceIte]
    rw [this]
    simp only [hu, Bool.not_false, ↓reduceIte]
    rw [findRev_cut dfa i he]


/-- info: 'Leangrep.RegexAutomata.Hybrid.DFA.trySearchRev_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DFA.trySearchRev_cut

end Hybrid

end Leangrep.RegexAutomata
