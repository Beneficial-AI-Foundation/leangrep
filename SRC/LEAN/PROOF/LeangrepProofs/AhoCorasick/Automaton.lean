import CODE.Leangrep.AhoCorasick.Automaton
import PROOF.LeangrepProofs.AhoCorasick.Packed.RabinKarp

/-!
# Aho-Corasick: what an automaton must satisfy, and the search proved from it

Proofs about `Leangrep/AhoCorasick/Automaton.lean`. In plain words:

* `Live`, `InT`, `NoOccBefore`, `Sem`: the specification of a leftmost-first automaton. A needle is
  *live* when no earlier needle is a proper prefix of it. A state is labelled by the bytes that lead to
  it from the start state (`Lab s buf lo hi`: the bytes `buf[lo:hi]`), and those bytes are a prefix of
  a live needle (`InT`). `Sem aut pats Lab` says of an automaton `aut`: the start state is labelled by
  the empty string; a labelled state is not dead and is special exactly when it is a match state; on a
  byte, a labelled state goes to the state labelled by the longest suffix of its label and the byte that
  is in the trie, unless a needle occurs in the label starting before that suffix, and then it goes to
  the dead state; a labelled state is a match state exactly when a needle that ends its label starts
  where no needle of the label starts before, and its first pattern is the least such needle.
* `tryFindFwd_spec` and `tryFindFwd_none_spec`: for an automaton with `Sem` and needles none of which
  is empty, the unanchored `tryFindFwd` returns `some m` exactly when `m` is the leftmost-first match
  (`IsLeftmostFirst`, the specification of the packed Rabin-Karp's `findAt`), and `none` exactly when
  no needle occurs (`NoOccurrence`).
-/

namespace Leangrep.AhoCorasick
open Packed Leangrep.Proofs

/-- Needle `i` is live: no earlier needle is a proper prefix of it. The automaton holds only the live
needles: under leftmost-first semantics another one can never be the match. -/
def Live (pats : Array ByteArray) (i : Nat) : Prop :=
  ∀ j, j < i → pats[j]!.size < pats[i]!.size → ¬ Occurs pats[j]! pats[i]! 0 pats[i]!.size

/-- `buf[lo:hi]` is in the trie: it is a prefix of a live needle. -/
def InT (pats : Array ByteArray) (buf : ByteArray) (lo hi : Nat) : Prop :=
  ∃ i, i < pats.size ∧ Live pats i ∧ hi - lo ≤ pats[i]!.size ∧
    ∀ x, x < hi - lo → buf[lo + x]! = pats[i]![x]!

/-- No needle occurs in `buf[lo:hi]` starting before `k`. -/
def NoOccBefore (pats : Array ByteArray) (buf : ByteArray) (lo k hi : Nat) : Prop :=
  ∀ i p, i < pats.size → lo ≤ p → p < k → ¬ Occurs pats[i]! buf p hi

/-- What the search needs of an automaton for the needles `pats`. `Lab s buf lo hi`: state `s` is the
state of the string `buf[lo:hi]`. -/
structure Sem {A : Type} [Automaton A] (aut : A) (pats : Array ByteArray)
    (Lab : Nat → ByteArray → Nat → Nat → Prop) : Prop where
  /-- The unanchored start state is the state of the empty string. -/
  start : ∀ buf lo, Lab (Automaton.startState aut false) buf lo lo
  /-- A labelled state is not the dead state. -/
  alive : ∀ s buf lo hi, Lab s buf lo hi → Automaton.isDead aut s = false
  /-- A labelled state is special exactly when it is a match state. -/
  special : ∀ s buf lo hi, Lab s buf lo hi → Automaton.isSpecial aut s = Automaton.isMatch aut s
  /-- The transition. `k` is where the longest suffix of `buf[lo:hi+1]` that is in the trie starts:
  no string of the trie that ends at `hi + 1` starts before it. -/
  next : ∀ s buf lo hi, Lab s buf lo hi → lo ≤ hi → hi < buf.size →
    ∃ k, lo ≤ k ∧ k ≤ hi + 1 ∧
      (∀ j, lo ≤ j → j < k → ¬ InT pats buf j (hi + 1)) ∧
      (NoOccBefore pats buf lo k hi →
        Lab (Automaton.nextState aut false s buf[hi]!) buf k (hi + 1)) ∧
      (¬ NoOccBefore pats buf lo k hi →
        Automaton.isSpecial aut (Automaton.nextState aut false s buf[hi]!) = true ∧
        Automaton.isDead aut (Automaton.nextState aut false s buf[hi]!) = true)
  /-- A match state: its first pattern ends the label, starts where no needle of the label starts
  before, is live, and is the least needle with those bytes. -/
  isMatch : ∀ s buf lo hi, Lab s buf lo hi → Automaton.isMatch aut s = true →
    ∃ c, lo ≤ c ∧ Automaton.matchPattern aut s 0 < pats.size ∧
      Live pats (Automaton.matchPattern aut s 0) ∧
      Automaton.patternLen aut (Automaton.matchPattern aut s 0) =
        pats[Automaton.matchPattern aut s 0]!.size ∧
      c + pats[Automaton.matchPattern aut s 0]!.size = hi ∧
      Occurs pats[Automaton.matchPattern aut s 0]! buf c hi ∧
      NoOccBefore pats buf lo c hi ∧
      ∀ i, i < Automaton.matchPattern aut s 0 →
        pats[i]!.size = pats[Automaton.matchPattern aut s 0]!.size → ¬ Occurs pats[i]! buf c hi
  /-- A state that is not a match state: no live needle ends the label where no needle starts before. -/
  notMatch : ∀ s buf lo hi, Lab s buf lo hi → Automaton.isMatch aut s = false →
    ∀ i c, i < pats.size → Live pats i → lo ≤ c → c + pats[i]!.size = hi →
      Occurs pats[i]! buf c hi → ¬ NoOccBefore pats buf lo c hi

/-- An occurrence that ends by `e` ends by any later `e'`. -/
theorem Occurs.mono {pat buf : ByteArray} {p e e' : Nat} (h : Occurs pat buf p e) (he : e ≤ e') :
    Occurs pat buf p e' :=
  ⟨by have := h.1; omega, h.2⟩

/-- Where a needle occurs, a live needle that is a prefix of it (and not after it) occurs too. -/
theorem live_witness (pats : Array ByteArray) (buf : ByteArray) (p e : Nat) :
    ∀ i, i < pats.size → Occurs pats[i]! buf p e →
      ∃ i', i' ≤ i ∧ Live pats i' ∧ Occurs pats[i']! buf p e ∧ pats[i']!.size ≤ pats[i]!.size := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro hi hocc
    by_cases hl : Live pats i
    · exact ⟨i, Nat.le_refl _, hl, hocc, Nat.le_refl _⟩
    · unfold Live at hl
      obtain ⟨j, hj⟩ := Classical.not_forall.mp hl
      obtain ⟨hji, hj⟩ := Classical.not_imp_iff_and_not.mp hj
      obtain ⟨hsz, hj⟩ := Classical.not_imp_iff_and_not.mp hj
      have hpre : Occurs pats[j]! pats[i]! 0 pats[i]!.size := Classical.not_not.mp hj
      have hoccj : Occurs pats[j]! buf p e := by
        refine ⟨by have := hocc.1; omega, ?_⟩
        intro x hx
        have h1 := hpre.2 x hx
        have h2 := hocc.2 x (by omega)
        simp only [Nat.zero_add] at h1
        rw [h2, h1]
      obtain ⟨i', hle, hlive, ho, hs⟩ := ih j hji (by omega) hoccj
      exact ⟨i', by omega, hlive, ho, by omega⟩

/-- A prefix of a string of the trie is in the trie. -/
theorem InT.shorten {pats : Array ByteArray} {buf : ByteArray} {lo hi hi' : Nat}
    (h : InT pats buf lo hi') (hle : hi ≤ hi') : InT pats buf lo hi := by
  obtain ⟨i, hi1, hl, hsz, hb⟩ := h
  exact ⟨i, hi1, hl, by omega, fun x hx => hb x (by omega)⟩

/-- The start of an occurrence of a live needle, read up to any point of it, is in the trie. -/
theorem inT_of_occurs {pats : Array ByteArray} {buf : ByteArray} {i p e q : Nat}
    (hi : i < pats.size) (hl : Live pats i) (h : Occurs pats[i]! buf p e)
    (hq : q ≤ p + pats[i]!.size) : InT pats buf p q :=
  ⟨i, hi, hl, by omega, fun x hx => h.2 x (by omega)⟩

/-- What the search knows of its last match at `pos`. -/
def MatInv (pats : Array ByteArray) (hay : ByteArray) (start pos : Nat) : Option Match → Prop
  | none => NoOccurrence pats hay start pos
  | some m => IsLeftmostFirst pats hay start pos m

/-- No needle that starts before `k` ends after `pos`, when `k` is the least start of a string of the
trie that ends at `pos + 1` (among the starts from `a`) and `a` is the least for `pos`. -/
theorem no_longer_occurrence {pats : Array ByteArray} {hay : ByteArray} {start a k pos e : Nat}
    (hleast_a : ∀ j, start ≤ j → j < a → ¬ InT pats hay j pos)
    (hleast_k : ∀ j, a ≤ j → j < k → ¬ InT pats hay j (pos + 1))
    {i p : Nat} (hi : i < pats.size) (hl : Live pats i) (hps : start ≤ p) (hpk : p < k)
    (hocc : Occurs pats[i]! hay p e) : p + pats[i]!.size ≤ pos := by
  apply Classical.byContradiction
  intro hlong
  have hin : InT pats hay p (pos + 1) := inT_of_occurs hi hl hocc (by omega)
  by_cases hpa : a ≤ p
  · exact hleast_k p hpa hpk hin
  · exact hleast_a p hps (by omega) (hin.shorten (by omega))

/-- The search has reached the dead state: the last match is the answer for any later end. -/
theorem matInv_dead {pats : Array ByteArray} {hay : ByteArray} {start a k pos stop : Nat}
    {mat : Option Match} (hpos : pos ≤ stop)
    (hleast_a : ∀ j, start ≤ j → j < a → ¬ InT pats hay j pos)
    (hleast_k : ∀ j, a ≤ j → j < k → ¬ InT pats hay j (pos + 1))
    (hsa : start ≤ a)
    (hno_a : NoOccBefore pats hay start a pos)
    (hdead : ¬ NoOccBefore pats hay a k pos)
    (hmat : MatInv pats hay start pos mat) : MatInv pats hay start stop mat := by
  unfold NoOccBefore at hdead
  obtain ⟨i, hdead⟩ := Classical.not_forall.mp hdead
  obtain ⟨p, hdead⟩ := Classical.not_forall.mp hdead
  obtain ⟨hi, hdead⟩ := Classical.not_imp_iff_and_not.mp hdead
  obtain ⟨hap, hdead⟩ := Classical.not_imp_iff_and_not.mp hdead
  obtain ⟨hpk, hdead⟩ := Classical.not_imp_iff_and_not.mp hdead
  have hocc : Occurs pats[i]! hay p pos := Classical.not_not.mp hdead
  cases mat with
  | none => exact absurd hocc (hmat p i (by omega) hi)
  | some m =>
    have hm : IsLeftmostFirst pats hay start pos m := hmat
    have hms : m.start ≤ p := by
      apply Classical.byContradiction
      intro hgt
      exact hm.leftmost p i (by omega) (by omega) hi hocc
    have hma : a ≤ m.start := by
      apply Classical.byContradiction
      intro hlt
      exact hno_a m.id m.start hm.id_lt hm.start_ge (by omega) hm.occurs
    show IsLeftmostFirst pats hay start stop m
    refine ⟨hm.id_lt, hm.start_ge, hm.stop_eq, Occurs.mono hm.occurs hpos, ?_, ?_⟩
    · intro p' id hp' hlt hid hocc'
      obtain ⟨id', _, hlive, ho', _⟩ := live_witness pats hay p' stop id hid hocc'
      have hid' : id' < pats.size := by omega
      have hend := no_longer_occurrence hleast_a hleast_k hid' hlive hp' (by omega) ho'
      exact hm.leftmost p' id' hp' hlt hid' ⟨hend, ho'.2⟩
    · intro id hlt hocc'
      have hid : id < pats.size := by have := hm.id_lt; omega
      obtain ⟨id', hle, hlive, ho', _⟩ := live_witness pats hay m.start stop id hid hocc'
      have hid' : id' < pats.size := by omega
      have hend := no_longer_occurrence hleast_a hleast_k hid' hlive hm.start_ge (by omega) ho'
      exact hm.first id' (by omega) ⟨hend, ho'.2⟩

/-- The search is alive at `pos + 1`: no string of the trie that ends there starts before `k`, and no
needle occurs by there starting before `k`. -/
theorem inv_alive {pats : Array ByteArray} {hay : ByteArray} {start a k pos : Nat}
    (hleast_a : ∀ j, start ≤ j → j < a → ¬ InT pats hay j pos)
    (hleast_k : ∀ j, a ≤ j → j < k → ¬ InT pats hay j (pos + 1))
    (hno_a : NoOccBefore pats hay start a pos)
    (hno_k : NoOccBefore pats hay a k pos) :
    (∀ j, start ≤ j → j < k → ¬ InT pats hay j (pos + 1)) ∧
      NoOccBefore pats hay start k (pos + 1) := by
  constructor
  · intro j hsj hjk hin
    by_cases hja : a ≤ j
    · exact hleast_k j hja hjk hin
    · exact hleast_a j hsj (by omega) (hin.shorten (by omega))
  · intro i p hi hsp hpk hocc
    obtain ⟨i', _, hlive, ho', _⟩ := live_witness pats hay p (pos + 1) i hi hocc
    have hi' : i' < pats.size := by omega
    have hend := no_longer_occurrence hleast_a hleast_k hi' hlive hsp hpk ho'
    have ho'' : Occurs pats[i']! hay p pos := ⟨hend, ho'.2⟩
    by_cases hpa : a ≤ p
    · exact hno_k i' p hi' hpa hpk ho''
    · exact hno_a i' p hi' hsp (by omega) ho''

/-- The first pattern of a match state entered at `pos + 1` is the leftmost-first match by there. -/
theorem matInv_match {pats : Array ByteArray} {hay : ByteArray} {start k pos c pid plen : Nat}
    (hsk : start ≤ k) (hkc : k ≤ c)
    (hno_k : NoOccBefore pats hay start k (pos + 1))
    (hpid : pid < pats.size) (hlive : Live pats pid) (hplen : plen = pats[pid]!.size)
    (hc : c + pats[pid]!.size = pos + 1) (hocc : Occurs pats[pid]! hay c (pos + 1))
    (hno_c : NoOccBefore pats hay k c (pos + 1))
    (hmin : ∀ i, i < pid → pats[i]!.size = pats[pid]!.size → ¬ Occurs pats[i]! hay c (pos + 1)) :
    IsLeftmostFirst pats hay start (pos + 1) ⟨pid, pos + 1 - plen, pos + 1⟩ := by
  have hstart : pos + 1 - plen = c := by omega
  refine ⟨hpid, ?_, ?_, ?_, ?_, ?_⟩
  · show start ≤ pos + 1 - plen
    omega
  · show pos + 1 = pos + 1 - plen + pats[pid]!.size
    omega
  · show Occurs pats[pid]! hay (pos + 1 - plen) (pos + 1)
    rw [hstart]; exact hocc
  · intro p id hsp hlt hid ho
    have hlt' : p < c := by have : (⟨pid, pos + 1 - plen, pos + 1⟩ : Match).start = pos + 1 - plen := rfl; omega
    by_cases hpk : k ≤ p
    · exact hno_c id p hid hpk hlt' ho
    · exact hno_k id p hid hsp (by omega) ho
  · intro id hlt ho
    have hlt' : id < pid := hlt
    have ho' : Occurs pats[id]! hay c (pos + 1) := by
      have : (⟨pid, pos + 1 - plen, pos + 1⟩ : Match).start = c := hstart
      rw [this] at ho; exact ho
    obtain ⟨id', hle, hlive', ho'', _⟩ := live_witness pats hay c (pos + 1) id (by omega) ho'
    have hsz : pats[id']!.size ≤ pats[pid]!.size := by have := ho''.1; omega
    by_cases heq : pats[id']!.size = pats[pid]!.size
    · exact hmin id' (by omega) heq ho''
    · refine hlive id' (by omega) (by omega) ⟨by omega, ?_⟩
      intro x hx
      have h1 := ho''.2 x hx
      have h2 := hocc.2 x (by omega)
      simp only [Nat.zero_add]
      rw [← h1, h2]

/-- The state entered at `pos + 1` is not a match state: the last match stays the answer. -/
theorem matInv_notMatch {pats : Array ByteArray} {hay : ByteArray} {start k pos : Nat}
    {mat : Option Match} (hsk : start ≤ k)
    (hno_k : NoOccBefore pats hay start k (pos + 1))
    (hnot : ∀ i c, i < pats.size → Live pats i → k ≤ c → c + pats[i]!.size = pos + 1 →
      Occurs pats[i]! hay c (pos + 1) → ¬ NoOccBefore pats hay k c (pos + 1))
    (hmat : MatInv pats hay start pos mat) : MatInv pats hay start (pos + 1) mat := by
  -- An occurrence by `pos + 1` whose start no occurrence by `pos` reaches leads to a contradiction:
  -- the least such start is that of a live needle that ends at `pos + 1`.
  have key : ∀ q, start ≤ q → (∃ id, id < pats.size ∧ Occurs pats[id]! hay q (pos + 1)) →
      (∀ p id, start ≤ p → p ≤ q → id < pats.size → ¬ Occurs pats[id]! hay p pos) → False := by
    intro q hsq hex hnone
    obtain ⟨c, hcq, ⟨hsc, id, hid, hocc⟩, hminc⟩ := exists_least
      (fun c => start ≤ c ∧ ∃ id, id < pats.size ∧ Occurs pats[id]! hay c (pos + 1)) q ⟨hsq, hex⟩
    obtain ⟨id', _, hlive, ho', _⟩ := live_witness pats hay c (pos + 1) id hid hocc
    have hid' : id' < pats.size := by omega
    have hkc : k ≤ c := by
      apply Classical.byContradiction
      intro hlt
      exact hno_k id c hid hsc (by omega) hocc
    have hend : c + pats[id']!.size = pos + 1 := by
      apply Classical.byContradiction
      intro hne
      exact hnone c id' hsc hcq hid' ⟨by have := ho'.1; omega, ho'.2⟩
    refine hnot id' c hid' hlive hkc hend ho' ?_
    intro i p hi hkp hpc hop
    exact hminc p hpc ⟨by omega, i, hi, hop⟩
  cases mat with
  | none =>
    have hm : NoOccurrence pats hay start pos := hmat
    show NoOccurrence pats hay start (pos + 1)
    intro p id hsp hid hocc
    exact key p hsp ⟨id, hid, hocc⟩ (fun p' id' hsp' _ hid' => hm p' id' hsp' hid')
  | some m =>
    have hm : IsLeftmostFirst pats hay start pos m := hmat
    show IsLeftmostFirst pats hay start (pos + 1) m
    have hleft : ∀ p id, start ≤ p → p < m.start → id < pats.size →
        ¬ Occurs pats[id]! hay p (pos + 1) := by
      intro p id hsp hlt hid hocc
      exact key p hsp ⟨id, hid, hocc⟩
        (fun p' id' hsp' hle hid' => hm.leftmost p' id' hsp' (by omega) hid')
    refine ⟨hm.id_lt, hm.start_ge, hm.stop_eq, Occurs.mono hm.occurs (by omega), hleft, ?_⟩
    intro id hlt hocc
    have hid : id < pats.size := by have := hm.id_lt; omega
    obtain ⟨id', hle, hlive, ho', _⟩ := live_witness pats hay m.start (pos + 1) id hid hocc
    have hid' : id' < pats.size := by omega
    have hkc : k ≤ m.start := by
      apply Classical.byContradiction
      intro hlt'
      exact hno_k m.id m.start hm.id_lt hm.start_ge (by omega) (Occurs.mono hm.occurs (by omega))
    have hend : m.start + pats[id']!.size = pos + 1 := by
      apply Classical.byContradiction
      intro hne
      exact hm.first id' (by omega) ⟨by have := ho'.1; omega, ho'.2⟩
    refine hnot id' m.start hid' hlive hkc hend ho' ?_
    intro i p hi hkp hpc hop
    exact hleft p i (by omega) hpc hi hop

/-- The loop of the search: from an alive state at `pos` with what `MatInv` says of `mat`, it returns
what `MatInv` says at `stop`. -/
theorem findFwdGo_spec {A : Type} [Automaton A] (aut : A) (pats : Array ByteArray)
    (Lab : Nat → ByteArray → Nat → Nat → Prop) (sem : Sem aut pats Lab)
    (hay : ByteArray) (start stop : Nat) (hstop : stop ≤ hay.size) :
    ∀ (n pos sid a : Nat) (mat : Option Match), stop - pos = n → pos ≤ stop →
      start ≤ a → a ≤ pos → Lab sid hay a pos →
      (∀ j, start ≤ j → j < a → ¬ InT pats hay j pos) →
      NoOccBefore pats hay start a pos → MatInv pats hay start pos mat →
      MatInv pats hay start stop (findFwdGo aut hay false start stop pos sid mat) := by
  intro n
  induction n with
  | zero =>
    intro pos sid a mat hn hpos hsa hap hlab hleast hno hmat
    rw [findFwdGo]
    have hlt : ¬ pos < stop := by omega
    simp only [hlt, ite_false]
    have : pos = stop := by omega
    subst this
    exact hmat
  | succ n ih =>
    intro pos sid a mat hn hpos hsa hap hlab hleast hno hmat
    rw [findFwdGo]
    have hlt : pos < stop := by omega
    simp only [hlt, ite_true]
    obtain ⟨k, hak, hk, hleast_k, halive, hdead⟩ :=
      sem.next sid hay a pos hlab hap (by omega)
    by_cases hnok : NoOccBefore pats hay a k pos
    · have hlab' := halive hnok
      obtain ⟨hleast', hno'⟩ := inv_alive hleast hleast_k hno hnok
      have hsp := sem.special _ hay k (pos + 1) hlab'
      have hnd := sem.alive _ hay k (pos + 1) hlab'
      by_cases hm : Automaton.isMatch aut (Automaton.nextState aut false sid hay[pos]!) = true
      · have hspecial : Automaton.isSpecial aut (Automaton.nextState aut false sid hay[pos]!) = true := by
          rw [hsp, hm]
        simp only [hspecial, ite_true, hnd, hm, Bool.false_eq_true, ite_false, Bool.false_and]
        obtain ⟨c, hkc, hpid, hlive, hplen, hc, hocc, hno_c, hmin⟩ :=
          sem.isMatch _ hay k (pos + 1) hlab' hm
        refine ih (pos + 1) _ k _ (by omega) (by omega) (by omega) hk hlab' hleast' hno' ?_
        exact matInv_match (by omega) hkc hno' hpid hlive hplen hc hocc hno_c hmin
      · have hm' : Automaton.isMatch aut (Automaton.nextState aut false sid hay[pos]!) = false := by
          simpa using hm
        have hspecial : Automaton.isSpecial aut (Automaton.nextState aut false sid hay[pos]!) = false := by
          rw [hsp, hm']
        simp only [hspecial, Bool.false_eq_true, ite_false]
        refine ih (pos + 1) _ k _ (by omega) (by omega) (by omega) hk hlab' hleast' hno' ?_
        exact matInv_notMatch (by omega) hno'
          (sem.notMatch _ hay k (pos + 1) hlab' hm') hmat
    · obtain ⟨hspecial, hd⟩ := hdead hnok
      simp only [hspecial, ite_true, hd]
      exact matInv_dead hpos hleast hleast_k hsa hno hnok hmat

/-- The unanchored search of an automaton with `Sem`, for needles none of which is empty. -/
theorem tryFindFwd_matInv {A : Type} [Automaton A] (aut : A) (pats : Array ByteArray)
    (Lab : Nat → ByteArray → Nat → Nat → Prop) (sem : Sem aut pats Lab)
    (hne : ∀ i, i < pats.size → 0 < pats[i]!.size) (hay : ByteArray) (start stop : Nat)
    (hle : start ≤ min stop hay.size) :
    MatInv pats hay start (min stop hay.size) (tryFindFwd aut hay false start stop) := by
  unfold tryFindFwd
  have hgt : ¬ start > min stop hay.size := by omega
  simp only [hgt, ite_false]
  have hlab := sem.start hay start
  have hnm : Automaton.isMatch aut (Automaton.startState aut false) = false := by
    cases h : Automaton.isMatch aut (Automaton.startState aut false) with
    | false => rfl
    | true =>
      obtain ⟨c, hc, hpid, _, _, hsz, _⟩ := sem.isMatch _ hay start start hlab h
      have := hne _ hpid
      omega
  simp only [hnm, Bool.false_eq_true, ite_false]
  refine findFwdGo_spec aut pats Lab sem hay start (min stop hay.size) (Nat.min_le_right _ _)
    _ start _ start none rfl hle (Nat.le_refl _) (Nat.le_refl _) hlab ?_ ?_ ?_
  · intro j h1 h2; omega
  · intro i p _ h1 h2; omega
  · show NoOccurrence pats hay start start
    intro p id hp hid hocc
    have := hne id hid
    have := hocc.1
    omega

/-- A match and no occurrence exclude each other. -/
theorem not_noOccurrence_of_isLeftmostFirst {pats : Array ByteArray} {hay : ByteArray} {pos stop : Nat}
    {m : Match} (h : IsLeftmostFirst pats hay pos stop m) : ¬ NoOccurrence pats hay pos stop :=
  fun hno => hno m.start m.id h.start_ge h.id_lt h.occurs

/-- primary-spec (aho-corasick): the search of an automaton with `Sem` returns exactly the leftmost-first match.
**The search of an automaton with `Sem` returns exactly the leftmost-first match**: the smallest
start at or after `start`, then the smallest needle index, the needle ending by `min stop hay.size`. -/
theorem tryFindFwd_spec {A : Type} [Automaton A] (aut : A) (pats : Array ByteArray)
    (Lab : Nat → ByteArray → Nat → Nat → Prop) (sem : Sem aut pats Lab)
    (hne : ∀ i, i < pats.size → 0 < pats[i]!.size) (hay : ByteArray) (start stop : Nat) (m : Match) :
    tryFindFwd aut hay false start stop = some m ↔
      IsLeftmostFirst pats hay start (min stop hay.size) m := by
  by_cases hle : start ≤ min stop hay.size
  · have h := tryFindFwd_matInv aut pats Lab sem hne hay start stop hle
    constructor
    · intro hs; rw [hs] at h; exact h
    · intro hm
      cases hr : tryFindFwd aut hay false start stop with
      | none => rw [hr] at h; exact absurd h (not_noOccurrence_of_isLeftmostFirst hm)
      | some m' => rw [hr] at h; rw [IsLeftmostFirst.unique h hm]
  · constructor
    · intro hs
      unfold tryFindFwd at hs
      have hgt : start > min stop hay.size := by omega
      simp [hgt] at hs
    · intro hm
      have h1 := hm.start_ge
      have h2 := hm.occurs.1
      have h3 := hne m.id hm.id_lt
      omega

/-- info: 'Leangrep.AhoCorasick.tryFindFwd_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tryFindFwd_spec

/-- The search returns `none` exactly when no needle occurs. -/
theorem tryFindFwd_none_spec {A : Type} [Automaton A] (aut : A) (pats : Array ByteArray)
    (Lab : Nat → ByteArray → Nat → Nat → Prop) (sem : Sem aut pats Lab)
    (hne : ∀ i, i < pats.size → 0 < pats[i]!.size) (hay : ByteArray) (start stop : Nat) :
    tryFindFwd aut hay false start stop = none ↔
      NoOccurrence pats hay start (min stop hay.size) := by
  by_cases hle : start ≤ min stop hay.size
  · have h := tryFindFwd_matInv aut pats Lab sem hne hay start stop hle
    constructor
    · intro hs; rw [hs] at h; exact h
    · intro hno
      cases hr : tryFindFwd aut hay false start stop with
      | none => rfl
      | some m' => rw [hr] at h; exact absurd hno (not_noOccurrence_of_isLeftmostFirst h)
  · constructor
    · intro _ p id hp hid hocc
      have := hne id hid
      have := hocc.1
      omega
    · intro _
      unfold tryFindFwd
      have hgt : start > min stop hay.size := by omega
      simp [hgt]

/-- info: 'Leangrep.AhoCorasick.tryFindFwd_none_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tryFindFwd_none_spec

end Leangrep.AhoCorasick
