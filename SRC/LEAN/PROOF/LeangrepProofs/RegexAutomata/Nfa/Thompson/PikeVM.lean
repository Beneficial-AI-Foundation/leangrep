import CODE.Leangrep.RegexAutomata.Nfa.Thompson.PikeVM
import PROOF.LeangrepProofs.RegexAutomata.Nfa.Thompson.Nfa

/-!
# The PikeVM's invariants, and the epsilon closure's lemma (PLAN.md P20.15)

What the proofs of the PikeVM's half search (P20.15a and after, P20.16) share:

* `SparseSet.members`, `SparseSet.Wf` (a set of capacity `cap` is valid), with `contains_iff` and
  `add_wf`: the sparse sets of the cache are lists in insertion order;
* `NFA.EpsStep` and `NFA.EpsReach`: the epsilon moves of `NFA.Step` (`Nfa.lean`) at one position,
  and a chain of them that avoids a set of states;
* `ClosureInv`, `StackRep`, `Frame`: the depth-first search the epsilon closure runs;
  `PikeVM.epsilonClosure_spec` (the closure's lemma) and `epsilonClosure_closed` (a closed `next`
  stays closed). `epsilonClosureExplore` and `epsilonClosure.go` are `partial_fixpoint`: their
  lemmas unfold `eq_1` and induct on a measure that is an argument of the lemma (the states not in
  the set, then the stack's size);
* the invariants of the half search, as definitions the tasks after this one print statements
  about: `PikeVM.Cache.Wf` (the cache), `NFA.EpsClosed`, `NFA.Threads` (the thread list: states of
  `curr` at a position with a start each, non-decreasing), `NFA.Useful`, `NFA.Covers` (what is
  kept) and `NFA.Accounted`, and `PikeVM.LoopInv`, which `searchLoop` keeps from one round to the next.

Structure after lean-regex (`reference/lean-regex`, commit `b268c97`, Apache-2.0):
`correctness/RegexCorrectness/VM/EpsilonClosure/Lemmas.lean` (`UpperInv`, `LowerInvStep`,
`LowerBound`: the invariant of the closure's stack loop), `correctness/RegexCorrectness/VM/Path/EpsilonClosure.lean`
(the closure's states are the ones reached by paths) and `correctness/RegexCorrectness/VM/Search/Lemmas.lean`
(the loop's invariant). Nothing is copied: that PikeVM has no capture slots in its closure, no look-around
matchers, one pattern, and the leftmost start is new here; its library needs Mathlib (D-020).
-/

namespace Leangrep.RegexAutomata
open Util

theorem StateID.asUsize_inj {a b : StateID} (h : a.asUsize = b.asUsize) : a = b := by
  obtain ⟨⟨a⟩⟩ := a
  obtain ⟨⟨b⟩⟩ := b
  simp only [StateID.asUsize, SmallIndex.asUsize] at h
  have := UInt32.toNat_inj.mp h
  subst this; rfl

theorem StateID.beq_iff {a b : StateID} : (a == b) = true ↔ a = b := by
  obtain ⟨⟨a⟩⟩ := a
  obtain ⟨⟨b⟩⟩ := b
  have : (instBEqStateID.beq ⟨⟨a⟩⟩ ⟨⟨b⟩⟩) = (a == b) := rfl
  show instBEqStateID.beq _ _ = true ↔ _
  rw [this]
  simp

theorem StateID.newUnchecked_asUsize (a : StateID) : StateID.newUnchecked a.asUsize = a := by
  obtain ⟨⟨a⟩⟩ := a
  simp [StateID.newUnchecked, SmallIndex.newUnchecked, StateID.asUsize, SmallIndex.asUsize]

theorem StateID.asUsize_newUnchecked {k : Nat} (h : k < 2 ^ 32) :
    (StateID.newUnchecked k).asUsize = k := by
  simp [StateID.newUnchecked, SmallIndex.newUnchecked, StateID.asUsize, SmallIndex.asUsize]
  omega

theorem getElem!_set! {α} [Inhabited α] (xs : Array α) (i j : Nat) (v : α) (hj : j < xs.size) :
    (xs.set! i v)[j]! = if i = j then v else xs[j]! := by
  have hj' : j < (xs.set! i v).size := by simpa using hj
  rw [getElem!_pos (xs.set! i v) j hj', getElem!_pos xs j hj]
  simp only [Array.set!_eq_setIfInBounds, Array.getElem_setIfInBounds hj]

namespace Util.SparseSet

/-- The members, in insertion order. -/
def members (s : SparseSet) : List StateID := (List.range s.len).map fun i => s.dense[i]!

def Wf (s : SparseSet) (cap : Nat) : Prop :=
  s.dense.size = cap ∧ s.sparse.size = cap ∧ s.len ≤ cap ∧
    ∀ i, i < s.len → (s.dense[i]!).asUsize < cap ∧ (s.sparse[(s.dense[i]!).asUsize]!).asUsize = i

theorem mem_members {s : SparseSet} {x : StateID} :
    x ∈ members s ↔ ∃ i, i < s.len ∧ s.dense[i]! = x := by
  simp [members]

theorem length_members (s : SparseSet) : (members s).length = s.len := by simp [members]

theorem Wf.lt {s : SparseSet} {cap : Nat} (h : Wf s cap) {x : StateID} (hx : x ∈ members s) :
    x.asUsize < cap := by
  obtain ⟨i, hi, rfl⟩ := mem_members.mp hx
  exact (h.2.2.2 i hi).1

theorem Wf.nodup {s : SparseSet} {cap : Nat} (h : Wf s cap) : (members s).Nodup := by
  unfold members
  rw [List.Nodup, List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ List.nodup_range
  intro i j hi hj hne heq
  have hi' := List.mem_range.mp hi
  have hj' := List.mem_range.mp hj
  have a := (h.2.2.2 i hi').2
  have b := (h.2.2.2 j hj').2
  rw [heq] at a
  rw [a] at b
  exact hne b

theorem contains_iff {s : SparseSet} {cap : Nat} (h : Wf s cap) (x : StateID) :
    s.contains x = true ↔ x ∈ members s := by
  unfold contains
  simp only [Bool.and_eq_true, decide_eq_true_eq, StateID.beq_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact mem_members.mpr ⟨_, h1, h2⟩
  · intro hx
    obtain ⟨i, hi, rfl⟩ := mem_members.mp hx
    rw [(h.2.2.2 i hi).2]
    exact ⟨hi, rfl⟩

theorem Wf.len_lt {s : SparseSet} {cap : Nat} (h : Wf s cap) {x : StateID} (hx : x.asUsize < cap)
    (hnm : x ∉ members s) : s.len < cap := by
  have hnd : (x :: members s).Nodup := List.nodup_cons.mpr ⟨hnm, h.nodup⟩
  have hnd2 : ((x :: members s).map StateID.asUsize).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine List.Pairwise.imp ?_ hnd
    intro a b hab heq
    exact hab (StateID.asUsize_inj heq)
  have hsub : (x :: members s).map StateID.asUsize ⊆ List.range cap := by
    intro k hk
    rw [List.mem_range]
    rcases List.mem_map.mp hk with ⟨y, hy, rfl⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx
    · exact h.lt hy
  have := hnd2.length_le_of_subset hsub
  simp [length_members] at this
  omega

theorem add_wf {s : SparseSet} {cap : Nat} (h : Wf s cap) (hcap : cap ≤ StateID.LIMIT) {x : StateID}
    (hx : x.asUsize < cap) (hnm : x ∉ members s) :
    Wf (s.add x) cap ∧ members (s.add x) = members s ++ [x] := by
  have hlen := h.len_lt hx hnm
  have hds : s.dense.size = cap := h.1
  have hss : s.sparse.size = cap := h.2.1
  have hc : s.len < s.capacity := by unfold capacity; omega
  have hlim : cap < 2 ^ 32 := by
    have : StateID.LIMIT = 0x7FFF_FFFE + 1 := rfl
    omega
  have hnew : (StateID.newUnchecked s.len).asUsize = s.len := StateID.asUsize_newUnchecked (by omega)
  unfold add
  simp only [hc, ↓reduceIte]
  have hd : ∀ i, i < s.len → (s.dense.set! s.len x)[i]! = s.dense[i]! := by
    intro i hi
    rw [getElem!_set! _ _ _ _ (by omega)]; simp only [show s.len ≠ i by omega, ite_false]
  have hdl : (s.dense.set! s.len x)[s.len]! = x := by
    rw [getElem!_set! _ _ _ _ (by omega)]; simp only [ite_true]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [h.1]
  · simp [h.2.1]
  · show s.len + 1 ≤ cap
    omega
  · intro i hi
    show ((s.dense.set! s.len x)[i]!).asUsize < cap ∧
      (((s.sparse.set! x.asUsize (StateID.newUnchecked s.len))[((s.dense.set! s.len x)[i]!).asUsize]!)).asUsize = i
    by_cases hil : i < s.len
    · rw [hd i hil]
      have h1 := h.2.2.2 i hil
      refine ⟨h1.1, ?_⟩
      have hne : x.asUsize ≠ s.dense[i]!.asUsize := by
        intro heq
        apply hnm
        have : s.dense[i]! = x := StateID.asUsize_inj heq.symm
        exact mem_members.mpr ⟨i, hil, this⟩
      rw [getElem!_set! _ _ _ _ (by omega)]
      simp only [hne, ite_false]
      exact h1.2
    · have hi' : i < s.len + 1 := hi
      have : i = s.len := by omega
      subst this
      rw [hdl]
      refine ⟨hx, ?_⟩
      rw [getElem!_set! _ _ _ _ (by omega)]; simp only [ite_true]
      exact hnew
  · unfold members
    show (List.range (s.len + 1)).map (fun i => (s.dense.set! s.len x)[i]!) = _
    rw [List.range_succ, List.map_append]
    simp only [List.map_cons, List.map_nil, hdl]
    congr 1
    exact List.map_congr_left fun i hi => hd i (List.mem_range.mp hi)

end Util.SparseSet

namespace Nfa.Thompson
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir
open Leangrep.RegexAutomata.Util.Look (LookMatcher)
open Util (SparseSet)
open Util.SparseSet (members)

/-- An epsilon step: a move of a thread that reads no byte. -/
def NFA.EpsStep (nfa : NFA) (hay : ByteArray) (hs pos : Nat) (a b : StateID) : Prop :=
  NFA.Step nfa hay hs (a, pos) (b, pos)

theorem NFA.epsStep_iff (nfa : NFA) (hay : ByteArray) (hs pos : Nat) (a b : StateID) :
    nfa.EpsStep hay hs pos a b ↔
      (match nfa.state a with
       | .look l next => nfa.lookMatcher.matches l hay pos hs = true ∧ b = next
       | .union alts => b ∈ alts.toList
       | .binaryUnion x y => b = x ∨ b = y
       | .capture next .. => b = next
       | _ => False) := by
  unfold NFA.EpsStep
  constructor
  · intro h
    cases h with
    | look sid l next i h hl => simp [h, hl]
    | union sid alts next i h hn => simp [h, hn]
    | binaryUnion1 sid x y i h => simp [h]
    | binaryUnion2 sid x y i h => simp [h]
    | capture sid next pid g slot i h => simp [h]
  · intro h
    split at h
    · rename_i l next hst
      obtain ⟨h1, rfl⟩ := h
      exact NFA.Step.look a l _ pos hst h1
    · rename_i alts hst
      exact NFA.Step.union a alts b pos hst h
    · rename_i x y hst
      rcases h with rfl | rfl
      · exact NFA.Step.binaryUnion1 a b y pos hst
      · exact NFA.Step.binaryUnion2 a x b pos hst
    · rename_i next pid g slot hst
      subst h
      exact NFA.Step.capture a b pid g slot pos hst
    · exact h.elim

/-- A chain of epsilon steps from `a` to `c` at `pos`, none of whose states satisfies `S`. -/
inductive NFA.EpsReach (nfa : NFA) (hay : ByteArray) (hs pos : Nat) (S : StateID → Prop) :
    StateID → StateID → Prop
  | refl (a : StateID) (ha : ¬ S a) : NFA.EpsReach nfa hay hs pos S a a
  | step (a b c : StateID) (ha : ¬ S a) (h : nfa.EpsStep hay hs pos a b)
      (t : NFA.EpsReach nfa hay hs pos S b c) : NFA.EpsReach nfa hay hs pos S a c

theorem NFA.EpsReach.not_src {nfa : NFA} {hay : ByteArray} {hs pos : Nat} {S : StateID → Prop}
    {a c : StateID} (h : NFA.EpsReach nfa hay hs pos S a c) : ¬ S a := by
  cases h with
  | refl _ ha => exact ha
  | step _ _ _ ha _ _ => exact ha

theorem NFA.EpsReach.not_tgt {nfa : NFA} {hay : ByteArray} {hs pos : Nat} {S : StateID → Prop}
    {a c : StateID} (h : NFA.EpsReach nfa hay hs pos S a c) : ¬ S c := by
  induction h with
  | refl _ ha => exact ha
  | step _ _ _ _ _ _ ih => exact ih

theorem NFA.EpsReach.snoc {nfa : NFA} {hay : ByteArray} {hs pos : Nat} {S : StateID → Prop}
    {a b c : StateID} (h : NFA.EpsReach nfa hay hs pos S a b) (hbc : nfa.EpsStep hay hs pos b c)
    (hc : ¬ S c) : NFA.EpsReach nfa hay hs pos S a c := by
  induction h with
  | refl a ha => exact .step a c c ha hbc (.refl c hc)
  | step a x b ha hax t ih => exact .step a x c ha hax (ih hbc)

/-! ### The closure's invariant -/

/-- What the epsilon closure keeps while it runs (a depth-first search from `sid`): `nextSet` is
the old members `V0` followed by states reached from `sid` by epsilon steps that avoid `V0`; the
states waiting on the stack are `P`; every epsilon step from a new member lands in `nextSet` or on
the stack; and everything `sid` reaches (avoiding `V0`) is in `nextSet` or reached from the stack.
After lean-regex's `UpperInv` and `LowerInvStep` (`correctness/RegexCorrectness/VM/EpsilonClosure/Lemmas.lean`). -/
structure ClosureInv (nfa : NFA) (hay : ByteArray) (hs pos cap : Nat) (V0 : List StateID)
    (sid : StateID) (ns : SparseSet) (P : List StateID) : Prop where
  wf : ns.Wf cap
  pre : ∃ new, members ns = V0 ++ new
  sound : ∀ x ∈ members ns, x ∉ V0 → nfa.EpsReach hay hs pos (· ∈ V0) sid x
  pend_lt : ∀ p ∈ P, p.asUsize < cap
  pend : ∀ p ∈ P, p ∈ members ns ∨ nfa.EpsReach hay hs pos (· ∈ V0) sid p
  closed : ∀ x ∈ members ns, x ∉ V0 → ∀ y, nfa.EpsStep hay hs pos x y → y ∈ members ns ∨ y ∈ P
  complete : ∀ r, nfa.EpsReach hay hs pos (· ∈ V0) sid r →
    r ∈ members ns ∨ ∃ p ∈ P, nfa.EpsReach hay hs pos (· ∈ V0) p r

theorem ClosureInv.congr {nfa : NFA} {hay : ByteArray} {hs pos cap : Nat} {V0 : List StateID}
    {sid : StateID} {ns : SparseSet} {P P' : List StateID}
    (h : ClosureInv nfa hay hs pos cap V0 sid ns P) (hPP : ∀ p, p ∈ P ↔ p ∈ P') :
    ClosureInv nfa hay hs pos cap V0 sid ns P' where
  wf := h.wf
  pre := h.pre
  sound := h.sound
  pend_lt := fun p hp => h.pend_lt p ((hPP p).mpr hp)
  pend := fun p hp => h.pend p ((hPP p).mpr hp)
  closed := fun x hx hx0 y hy => (h.closed x hx hx0 y hy).imp_right fun hy => (hPP y).mp hy
  complete := fun r hr => (h.complete r hr).imp_right fun ⟨p, hp, hpr⟩ => ⟨p, (hPP p).mp hp, hpr⟩

/-- A chain from a member `x` of the closed part leaves it only through the stack. -/
theorem ClosureInv.leave {nfa : NFA} {hay : ByteArray} {hs pos : Nat} {V0 : List StateID}
    {ns : SparseSet} {P : List StateID}
    (hcl : ∀ x ∈ members ns, x ∉ V0 → ∀ y, nfa.EpsStep hay hs pos x y → y ∈ members ns ∨ y ∈ P)
    {x r : StateID} (hx : x ∈ members ns) (h : nfa.EpsReach hay hs pos (· ∈ V0) x r) :
    r ∈ members ns ∨ ∃ p ∈ P, nfa.EpsReach hay hs pos (· ∈ V0) p r := by
  induction h with
  | refl a ha => exact .inl hx
  | step a b c ha hab t ih =>
    rcases hcl a hx ha b hab with hb | hb
    · exact ih hb
    · exact .inr ⟨b, hb, t⟩

/-- The state in hand is already in `nextSet`: drop it. -/
theorem ClosureInv.skip {nfa : NFA} {hay : ByteArray} {hs pos cap : Nat} {V0 : List StateID}
    {sid : StateID} {ns : SparseSet} {s : StateID} {P : List StateID}
    (h : ClosureInv nfa hay hs pos cap V0 sid ns (s :: P)) (hs' : s ∈ members ns) :
    ClosureInv nfa hay hs pos cap V0 sid ns P where
  wf := h.wf
  pre := h.pre
  sound := h.sound
  pend_lt := fun p hp => h.pend_lt p (List.mem_cons_of_mem _ hp)
  pend := fun p hp => h.pend p (List.mem_cons_of_mem _ hp)
  closed := fun x hx hx0 y hy => by
    rcases h.closed x hx hx0 y hy with hy | hy
    · exact .inl hy
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact .inl hs'
      · exact .inr hy
  complete := fun r hr => by
    have hcl : ∀ x ∈ members ns, x ∉ V0 → ∀ y, nfa.EpsStep hay hs pos x y → y ∈ members ns ∨ y ∈ P := by
      intro x hx hx0 y hy
      rcases h.closed x hx hx0 y hy with hy | hy
      · exact .inl hy
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact .inl hs'
        · exact .inr hy
    rcases h.complete r hr with hr | ⟨p, hp, hpr⟩
    · exact .inl hr
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact ClosureInv.leave hcl hs' hpr
      · exact .inr ⟨p, hp, hpr⟩

/-- The state in hand is new: add it, and its epsilon successors `Q` wait. -/
theorem ClosureInv.add {nfa : NFA} {hay : ByteArray} {hs pos cap : Nat} {V0 : List StateID}
    {sid : StateID} {ns : SparseSet} {s : StateID} {P Q : List StateID}
    (h : ClosureInv nfa hay hs pos cap V0 sid ns (s :: P)) (hcap : cap ≤ StateID.LIMIT)
    (hnm : s ∉ members ns) (hQ : ∀ y, nfa.EpsStep hay hs pos s y ↔ y ∈ Q)
    (hQlt : ∀ y ∈ Q, y.asUsize < cap) :
    ClosureInv nfa hay hs pos cap V0 sid (ns.add s) (Q ++ P) := by
  have hs_lt : s.asUsize < cap := h.pend_lt s (List.mem_cons_self ..)
  obtain ⟨hwf', hmem⟩ := SparseSet.add_wf h.wf hcap hs_lt hnm
  have hsR : nfa.EpsReach hay hs pos (· ∈ V0) sid s := by
    rcases h.pend s (List.mem_cons_self ..) with h1 | h1
    · exact absurd h1 hnm
    · exact h1
  have hsV0 : s ∉ V0 := hsR.not_tgt
  have sub : ∀ x, x ∈ members ns → x ∈ members (ns.add s) := by
    intro x hx; rw [hmem]; exact List.mem_append_left _ hx
  have hs_in : s ∈ members (ns.add s) := by rw [hmem]; simp
  refine ⟨hwf', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨new, hnew⟩ := h.pre
    exact ⟨new ++ [s], by rw [hmem, hnew, List.append_assoc]⟩
  · intro x hx hx0
    rw [hmem] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h.sound x hx hx0
    · rcases List.mem_singleton.mp hx with rfl; exact hsR
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact hQlt p hp
    · exact h.pend_lt p (List.mem_cons_of_mem _ hp)
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · by_cases hp0 : p ∈ V0
      · left; apply sub
        obtain ⟨new, hnew⟩ := h.pre
        rw [hnew]; exact List.mem_append_left _ hp0
      · right; exact hsR.snoc ((hQ p).mpr hp) hp0
    · rcases h.pend p (List.mem_cons_of_mem _ hp) with h1 | h1
      · exact .inl (sub p h1)
      · exact .inr h1
  · intro x hx hx0 y hy
    rw [hmem] at hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases h.closed x hx hx0 y hy with h1 | h1
      · exact .inl (sub y h1)
      · rcases List.mem_cons.mp h1 with rfl | h1
        · exact .inl hs_in
        · exact .inr (List.mem_append_right _ h1)
    · rcases List.mem_singleton.mp hx with rfl
      exact .inr (List.mem_append_left _ ((hQ y).mp hy))
  · intro r hr
    rcases h.complete r hr with h1 | ⟨p, hp, hpr⟩
    · exact .inl (sub r h1)
    · rcases List.mem_cons.mp hp with rfl | hp
      · cases hpr with
        | refl _ _ => exact .inl hs_in
        | step _ b _ _ hab t => exact .inr ⟨b, List.mem_append_left _ ((hQ b).mp hab), t⟩
      · exact .inr ⟨p, List.mem_append_right _ hp, hpr⟩

/-- The closure's stack, top first, as the states waiting to be explored (`P`): an explore frame
is `2 * sid`, a restore frame is `2 * slot + 1` over the raw slot value it restores. -/
inductive StackRep : List Nat → List StateID → Prop
  | nil : StackRep [] []
  | explore (s : StateID) (l : List Nat) (P : List StateID) :
      StackRep l P → StackRep (2 * s.asUsize :: l) (s :: P)
  | restore (slot raw : Nat) (l : List Nat) (P : List StateID) :
      StackRep l P → StackRep ((2 * slot + 1) :: raw :: l) P

/-- What the closure leaves alone: the current set, the pattern and match slots, and the sizes of the tables. -/
def Frame (a b : PikeVM.SearchState) : Prop :=
  b.currSet = a.currSet ∧ b.currTable.size = a.currTable.size ∧ b.nextTable.size = a.nextTable.size ∧
    b.pid = a.pid ∧ b.matchSlots = a.matchSlots

theorem Frame.refl (a : PikeVM.SearchState) : Frame a a := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem Frame.trans {a b c : PikeVM.SearchState} (h1 : Frame a b) (h2 : Frame b c) : Frame a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
    h2.2.2.2.2.trans h1.2.2.2.2⟩

theorem PikeVM.copySlots_size (src : Array Nat) (so : Nat) (dst : Array Nat) (d : Nat) (n : Nat) :
    (PikeVM.copySlots src so dst d n).size = dst.size := by
  induction n generalizing dst with
  | zero => rw [PikeVM.copySlots.eq_1]
  | succ j ih => rw [PikeVM.copySlots]; simp [ih]

theorem SparseSet.add_len (s : SparseSet) (x : StateID) (h : s.len < s.capacity) :
    (s.add x).len = s.len + 1 := by
  unfold SparseSet.add
  simp [h]

theorem PikeVM.pushAlternates_rep (alts : Array StateID) :
    ∀ (i : Nat) (stack : Array Nat) (P : List StateID), StackRep stack.toList.reverse P →
      StackRep (PikeVM.pushAlternates alts stack (i + 1)).toList.reverse
        (((List.range i).map fun j => alts[j + 1]!) ++ P) := by
  intro i
  induction i with
  | zero => intro stack P h; rw [PikeVM.pushAlternates.eq_2]; simpa using h
  | succ i ih =>
    intro stack P h
    rw [PikeVM.pushAlternates.eq_3 _ _ _ (by omega)]
    have := ih (stack.push (PikeVM.FollowEpsilon.explore alts[i + 1]!)) (alts[i + 1]! :: P) (by
      simp only [Array.toList_push, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append]
      exact StackRep.explore _ _ _ h)
    rw [List.range_succ, List.map_append]
    simpa [List.append_assoc] using this

theorem PikeVM.epsilonClosureExplore_spec (self : PikeVM) (input : Input) (pos off n sps : Nat)
    (hwf : self.nfa.WF) (hsz : self.nfa.states.size ≤ StateID.LIMIT) (V0 : List StateID) (sid : StateID) :
    ∀ (k : Nat) (st : PikeVM.SearchState) (s : StateID) (P : List StateID),
      self.nfa.states.size - st.nextSet.len = k →
      ClosureInv self.nfa input.haystack input.haystackStart pos self.nfa.states.size V0 sid st.nextSet (s :: P) →
      StackRep st.stack.toList.reverse P →
      ∃ P', ClosureInv self.nfa input.haystack input.haystackStart pos self.nfa.states.size V0 sid
              (self.epsilonClosureExplore input pos off n sps st s).nextSet P' ∧
        StackRep (self.epsilonClosureExplore input pos off n sps st s).stack.toList.reverse P' ∧
        Frame st (self.epsilonClosureExplore input pos off n sps st s) ∧
        (((self.epsilonClosureExplore input pos off n sps st s).nextSet.len = st.nextSet.len ∧
            (self.epsilonClosureExplore input pos off n sps st s).stack = st.stack) ∨
          st.nextSet.len < (self.epsilonClosureExplore input pos off n sps st s).nextSet.len) := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
  intro st s P hk hci hrep
  rw [PikeVM.epsilonClosureExplore.eq_1]
  have hwfs := hci.wf
  have hcontains : st.nextContains s = true ↔ s ∈ members st.nextSet :=
    SparseSet.contains_iff hwfs s
  by_cases hc : st.nextContains s = true
  · simp only [hc, ↓reduceIte]
    refine ⟨P, hci.skip (hcontains.mp hc), hrep, Frame.refl _, ?_⟩
    simp
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    have hnm : s ∉ members st.nextSet := fun h' => hc (hcontains.mpr h')
    have hs_lt : s.asUsize < self.nfa.states.size := hci.pend_lt s (List.mem_cons_self ..)
    have hlen := hwfs.len_lt hs_lt hnm
    have hcapeq : st.nextSet.capacity = self.nfa.states.size := hwfs.1
    have hlen' : st.nextSet.len < st.nextSet.capacity := by omega
    have hAddLen := SparseSet.add_len st.nextSet s hlen'
    have hQ : ∀ y, y ∈ (self.nfa.state s).succs → y.asUsize < self.nfa.states.size := fun y hy =>
      hwf.succs_lt s hs_lt y hy
    have term : ∀ st1 : PikeVM.SearchState, st1.nextSet = st.nextSet.add s → st1.stack = st.stack →
        Frame st st1 → (∀ y, ¬ self.nfa.EpsStep input.haystack input.haystackStart pos s y) →
        ∃ P', ClosureInv self.nfa input.haystack input.haystackStart pos self.nfa.states.size V0 sid
                st1.nextSet P' ∧ StackRep st1.stack.toList.reverse P' ∧ Frame st st1 ∧
              ((st1.nextSet.len = st.nextSet.len ∧ st1.stack = st.stack) ∨ st.nextSet.len < st1.nextSet.len) := by
      intro st1 hn hstk hfr hno
      refine ⟨P, ?_, by rw [hstk]; exact hrep, hfr, Or.inr ?_⟩
      · rw [hn]
        have := hci.add (Q := []) hsz hnm
          (fun y => ⟨fun h => absurd h (hno y), fun h => nomatch h⟩) (by simp)
        simpa using this
      · rw [hn, hAddLen]; omega
    have recur : ∀ (st1 : PikeVM.SearchState) (nx : StateID) (Q P1 : List StateID),
        st1.nextSet = st.nextSet.add s → Frame st st1 → StackRep st1.stack.toList.reverse P1 →
        (∀ y, self.nfa.EpsStep input.haystack input.haystackStart pos s y ↔ y ∈ Q) →
        (∀ y ∈ Q, y.asUsize < self.nfa.states.size) → (∀ p, p ∈ nx :: P1 ↔ p ∈ Q ++ P) →
        ∃ P', ClosureInv self.nfa input.haystack input.haystackStart pos self.nfa.states.size V0 sid
                (self.epsilonClosureExplore input pos off n sps st1 nx).nextSet P' ∧
          StackRep (self.epsilonClosureExplore input pos off n sps st1 nx).stack.toList.reverse P' ∧
          Frame st (self.epsilonClosureExplore input pos off n sps st1 nx) ∧
          st.nextSet.len < (self.epsilonClosureExplore input pos off n sps st1 nx).nextSet.len := by
      intro st1 nx Q P1 hn hfr hrep1 hq hqlt hperm
      have hci1 := hci.add hsz hnm hq hqlt
      have hci2 : ClosureInv self.nfa input.haystack input.haystackStart pos self.nfa.states.size V0 sid
          st1.nextSet (nx :: P1) := by
        rw [hn]; exact hci1.congr (fun p => (hperm p).symm)
      have hlen1 : st1.nextSet.len = st.nextSet.len + 1 := by rw [hn, hAddLen]
      obtain ⟨P', h1, h2, h3, h4⟩ := ih (self.nfa.states.size - st1.nextSet.len) (by omega) st1 nx P1 rfl hci2 hrep1
      refine ⟨P', h1, h2, hfr.trans h3, ?_⟩
      rcases h4 with ⟨h5, _⟩ | h5 <;> omega
    have hsucc : ∀ y, self.nfa.EpsStep input.haystack input.haystackStart pos s y ↔
        (match self.nfa.state s with
         | .look l next => self.nfa.lookMatcher.matches l input.haystack pos input.haystackStart = true ∧ y = next
         | .union alts => y ∈ alts.toList
         | .binaryUnion x y' => y = x ∨ y = y'
         | .capture next .. => y = next
         | _ => False) := fun y => NFA.epsStep_iff _ _ _ _ _ _
    have hsuccLt : ∀ y, y ∈ (self.nfa.state s).succs → y.asUsize < self.nfa.states.size := hQ
    cases hst : self.nfa.state s with
    | fail | «match» _ | byteRange _ | sparse _ =>
      dsimp only
      exact term { st with nextSet := st.nextSet.add s, nextTable := PikeVM.copySlots st.currTable off st.nextTable (s.asUsize * sps) n } rfl rfl
        ⟨rfl, rfl, by simp [PikeVM.copySlots_size], rfl, rfl⟩
        (fun y hy => by rw [hsucc] at hy; simp [hst] at hy)
    | look l next =>
      dsimp only
      by_cases hm : self.nfa.lookMatcher.matches l input.haystack pos input.haystackStart = true
      · simp only [hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨P', h1, h2, h3, h4⟩ := recur { st with nextSet := st.nextSet.add s } next [next] P rfl
          ⟨rfl, rfl, rfl, rfl, rfl⟩ hrep (fun y => by rw [hsucc]; simp [hst, hm])
          (fun y hy => hsuccLt y (by simp at hy; subst hy; simp [hst, State.succs])) (by simp)
        exact ⟨P', h1, h2, h3, Or.inr h4⟩
      · have hm' : self.nfa.lookMatcher.matches l input.haystack pos input.haystackStart = false := by simpa using hm
        have hc2 : (!self.nfa.lookMatcher.matches l input.haystack pos input.haystackStart) = true := by simp [hm']
        rw [ite_eq_left hc2]
        exact term { st with nextSet := st.nextSet.add s } rfl rfl ⟨rfl, rfl, rfl, rfl, rfl⟩ (fun y hy => by rw [hsucc] at hy; simp [hst, hm'] at hy)
    | union alts =>
      dsimp only
      by_cases h0 : 0 < alts.size
      · simp only [h0, ↓reduceDIte]
        have hrep1 := PikeVM.pushAlternates_rep alts (alts.size - 1) st.stack P hrep
        rw [Nat.sub_add_cancel h0] at hrep1
        obtain ⟨P', h1, h2, h3, h4⟩ := recur { st with nextSet := st.nextSet.add s, stack := PikeVM.pushAlternates alts st.stack alts.size } alts[0] alts.toList _ rfl
          ⟨rfl, rfl, rfl, rfl, rfl⟩ hrep1 (fun y => by rw [hsucc]; simp [hst])
          (fun y hy => hsuccLt y (by simpa [hst, State.succs] using hy)) (by
            intro p
            simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_range]
            constructor
            · rintro (rfl | ⟨j, hj, rfl⟩ | hp)
              · exact Or.inl (Array.mem_toList_iff.mpr (Array.getElem_mem h0))
              · left; rw [Array.mem_toList_iff]
                have : j + 1 < alts.size := by omega
                simp [getElem!_pos alts (j + 1) this]
              · exact Or.inr hp
            · rintro (hp | hp)
              · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
                by_cases hi0 : i = 0
                · subst hi0; left; rfl
                · right; left; refine ⟨i - 1, by simp at hi; omega, ?_⟩
                  rw [getElem!_pos alts (i - 1 + 1) (by simp at hi; omega)]
                  simp only [Array.getElem_toList]
                  congr 1; omega
              · exact Or.inr (Or.inr hp))
        exact ⟨P', h1, h2, h3, Or.inr h4⟩
      · rw [dite_eq_right h0]
        exact term { st with nextSet := st.nextSet.add s } rfl rfl ⟨rfl, rfl, rfl, rfl, rfl⟩ (fun y hy => by
          rw [hsucc] at hy; simp [hst] at hy
          obtain ⟨i, hi, _⟩ := Array.mem_iff_getElem.mp hy
          omega)
    | binaryUnion a b =>
      dsimp only
      obtain ⟨P', h1, h2, h3, h4⟩ := recur { st with nextSet := st.nextSet.add s, stack := st.stack.push (PikeVM.FollowEpsilon.explore b) } a [a, b] (b :: P) rfl
        ⟨rfl, rfl, rfl, rfl, rfl⟩ (by
          simpa [Array.toList_push, PikeVM.FollowEpsilon.explore] using StackRep.explore b _ _ hrep)
        (fun y => by rw [hsucc]; simp [hst])
        (fun y hy => hsuccLt y (by simpa [hst, State.succs] using hy)) (by simp)
      exact ⟨P', h1, h2, h3, Or.inr h4⟩
    | capture next pid g slot =>
      dsimp only
      by_cases hlt : slot.asUsize < n
      · simp only [hlt, ↓reduceIte]
        obtain ⟨P', h1, h2, h3, h4⟩ := recur { st with nextSet := st.nextSet.add s, stack := (st.stack.push st.currTable[off + slot.asUsize]!).push (PikeVM.FollowEpsilon.restoreCapture slot.asUsize), currTable := st.currTable.set! (off + slot.asUsize) (PikeVM.Slot.encode (some pos)) } next [next] P rfl
          ⟨rfl, by simp, rfl, rfl, rfl⟩ (by
            simpa [Array.toList_push, PikeVM.FollowEpsilon.restoreCapture] using
              StackRep.restore slot.asUsize st.currTable[off + slot.asUsize]! _ _ hrep)
          (fun y => by rw [hsucc]; simp [hst])
          (fun y hy => hsuccLt y (by simpa [hst, State.succs] using hy)) (by simp)
        exact ⟨P', h1, h2, h3, Or.inr h4⟩
      · simp only [hlt, ↓reduceIte]
        obtain ⟨P', h1, h2, h3, h4⟩ := recur { st with nextSet := st.nextSet.add s } next [next] P rfl
          ⟨rfl, rfl, rfl, rfl, rfl⟩ hrep (fun y => by rw [hsucc]; simp [hst])
          (fun y hy => hsuccLt y (by simpa [hst, State.succs] using hy)) (by simp)
        exact ⟨P', h1, h2, h3, Or.inr h4⟩

theorem stack_rev_cons (a : Array Nat) (h : a.size ≠ 0) :
    a.toList.reverse = a[a.size - 1]! :: a.pop.toList.reverse := by
  have hl : a.toList ≠ [] := by simpa using h
  have h1 : a.toList = a.toList.dropLast ++ [a.toList.getLast hl] := (List.dropLast_concat_getLast hl).symm
  rw [Array.toList_pop]
  have h2 : a[a.size - 1]! = a.toList.getLast hl := by
    rw [getElem!_pos a (a.size - 1) (by omega), List.getLast_eq_getElem]
    simp
  rw [h2]
  simpa using congrArg List.reverse h1

theorem PikeVM.epsilonClosure.go_spec (self : PikeVM) (input : Input) (pos off n sps : Nat)
    (hwf : self.nfa.WF) (hsz : self.nfa.states.size ≤ StateID.LIMIT) (V0 : List StateID) (sid : StateID) :
    ∀ (a b : Nat) (st : PikeVM.SearchState) (P : List StateID),
      self.nfa.states.size - st.nextSet.len = a → st.stack.size = b →
      ClosureInv self.nfa input.haystack input.haystackStart pos self.nfa.states.size V0 sid st.nextSet P →
      StackRep st.stack.toList.reverse P →
      ClosureInv self.nfa input.haystack input.haystackStart pos self.nfa.states.size V0 sid
          (PikeVM.epsilonClosure.go self input pos off n sps st).nextSet [] ∧
        (PikeVM.epsilonClosure.go self input pos off n sps st).stack = #[] ∧
        Frame st (PikeVM.epsilonClosure.go self input pos off n sps st) := by
  intro a
  induction a using Nat.strongRecOn with
  | _ a iha =>
  intro b
  induction b using Nat.strongRecOn with
  | _ b ihb =>
  intro st P ha hb hci hrep
  rw [PikeVM.epsilonClosure.go.eq_1]
  by_cases h0 : (st.stack.size == 0) = true
  · rw [ite_eq_left h0]
    have h0' : st.stack.size = 0 := by simpa using h0
    have hnil : st.stack = #[] := Array.eq_empty_of_size_eq_zero h0'
    rw [hnil] at hrep
    cases hrep
    exact ⟨hci, hnil, Frame.refl _⟩
  · rw [ite_eq_right h0]
    have hne : st.stack.size ≠ 0 := by simpa using h0
    have hrev := stack_rev_cons st.stack hne
    rw [hrev] at hrep
    dsimp only
    by_cases hodd : (st.stack[st.stack.size - 1]! % 2 == 1) = true
    · rw [ite_eq_left hodd]
      have hodd' : st.stack[st.stack.size - 1]! % 2 = 1 := by simpa using hodd
      generalize st.stack[st.stack.size - 1]! = frame at hodd' hrep
      generalize hr : st.stack.pop.toList.reverse = rest at hrep
      cases hrep with
      | explore s l P0 hl => omega
      | restore slot raw l P0 hl =>
        have hne2 : st.stack.pop.size ≠ 0 := by
          intro hz
          have := Array.eq_empty_of_size_eq_zero hz
          rw [this] at hr
          simp at hr
        have hrev2 := stack_rev_cons st.stack.pop hne2
        have hpp : st.stack.pop.pop.toList.reverse = l := by
          rw [hrev2] at hr
          exact (List.cons.inj hr).2
        have hsz2 : st.stack.pop.size = st.stack.size - 1 := Array.size_pop
        have step : ∀ st1 : PikeVM.SearchState, Frame st st1 → st1.nextSet = st.nextSet →
            st1.stack.size < b → StackRep st1.stack.toList.reverse P →
            ClosureInv self.nfa input.haystack input.haystackStart pos self.nfa.states.size V0 sid
                (PikeVM.epsilonClosure.go self input pos off n sps st1).nextSet [] ∧
              (PikeVM.epsilonClosure.go self input pos off n sps st1).stack = #[] ∧
              Frame st (PikeVM.epsilonClosure.go self input pos off n sps st1) := by
          intro st1 hf hn hlt hr1
          obtain ⟨h1, h2, h3⟩ := ihb st1.stack.size hlt st1 P (by rw [hn]; exact ha) rfl
            (by rw [hn]; exact hci) hr1
          exact ⟨h1, h2, hf.trans h3⟩
        exact step _ ⟨rfl, by simp, rfl, rfl, rfl⟩ rfl (by simp [Array.size_pop]; omega) (by simpa using hpp ▸ hl)
    · rw [ite_eq_right hodd]
      have hodd' : ¬ st.stack[st.stack.size - 1]! % 2 = 1 := by simpa using hodd
      generalize st.stack[st.stack.size - 1]! = frame at hodd' hrep
      generalize hr : st.stack.pop.toList.reverse = rest at hrep
      cases hrep with
      | explore s l P0 hl =>
        have e : StateID.newUnchecked (2 * s.asUsize / 2) = s := by
          rw [show 2 * s.asUsize / 2 = s.asUsize by omega]
          exact StateID.newUnchecked_asUsize s
        rw [e]
        have hsz2 : st.stack.pop.size = st.stack.size - 1 := Array.size_pop
        obtain ⟨P', h1, h2, h3, h4⟩ := PikeVM.epsilonClosureExplore_spec self input pos off n sps hwf hsz V0 sid
          (self.nfa.states.size - st.nextSet.len) { st with stack := st.stack.pop } s P0 rfl hci
          (by simpa using hr ▸ hl)
        have hmid : Frame st { st with stack := st.stack.pop } := ⟨rfl, rfl, rfl, rfl, rfl⟩
        rcases h4 with ⟨hlen, hstk⟩ | hlt
        · obtain ⟨g1, g2, g3⟩ := ihb (st.stack.size - 1) (by omega)
            (self.epsilonClosureExplore input pos off n sps { st with stack := st.stack.pop } s) P'
            (by rw [hlen]; exact ha) (by rw [hstk]; simp [hsz2]) h1 h2
          exact ⟨g1, g2, (hmid.trans h3).trans g3⟩
        · have hle := h1.wf.2.2.1
          obtain ⟨g1, g2, g3⟩ := iha (self.nfa.states.size -
              (self.epsilonClosureExplore input pos off n sps { st with stack := st.stack.pop } s).nextSet.len)
            (by simp at hlt; omega) _
            (self.epsilonClosureExplore input pos off n sps { st with stack := st.stack.pop } s) P' rfl rfl h1 h2
          exact ⟨g1, g2, (hmid.trans h3).trans g3⟩
      | restore slot raw l P0 hl => omega

/-- The epsilon closure's lemma (PLAN.md P20.15). From a `next` that is a valid sparse set and an empty
stack, `epsilonClosure` appends to `next` exactly the states reached from `sid` by epsilon steps that
avoid the old members: a state already in `next` stops the path. The slot tables only change in size-preserving ways.
After lean-regex's `UpperInv` and `LowerBound` (`correctness/RegexCorrectness/VM/EpsilonClosure/Lemmas.lean`). -/
theorem PikeVM.epsilonClosure_spec (self : PikeVM) (input : Input) (pos off n sps : Nat)
    (st : PikeVM.SearchState) (sid : StateID) (hwf : self.nfa.WF)
    (hsz : self.nfa.states.size ≤ StateID.LIMIT) (hset : st.nextSet.Wf self.nfa.states.size)
    (hstack : st.stack = #[]) (hsid : sid.asUsize < self.nfa.states.size) :
    (self.epsilonClosure input pos off n sps st sid).nextSet.Wf self.nfa.states.size ∧
      (self.epsilonClosure input pos off n sps st sid).stack = #[] ∧
      Frame st (self.epsilonClosure input pos off n sps st sid) ∧
      ∃ new, members (self.epsilonClosure input pos off n sps st sid).nextSet = members st.nextSet ++ new ∧
        (∀ r, r ∈ new ↔ self.nfa.EpsReach input.haystack input.haystackStart pos
          (· ∈ members st.nextSet) sid r) ∧
        (∀ x ∈ new, ∀ y, self.nfa.EpsStep input.haystack input.haystackStart pos x y →
          y ∈ members (self.epsilonClosure input pos off n sps st sid).nextSet) := by
  rw [PikeVM.epsilonClosure.eq_1]
  have hci : ClosureInv self.nfa input.haystack input.haystackStart pos self.nfa.states.size
      (members st.nextSet) sid
      ({ st with stack := st.stack.push (PikeVM.FollowEpsilon.explore sid) } : PikeVM.SearchState).nextSet
      [sid] :=
    { wf := hset
      pre := ⟨[], by simp⟩
      sound := fun x hx hx0 => absurd hx hx0
      pend_lt := fun p hp => by simp at hp; subst hp; exact hsid
      pend := fun p hp => by
        simp at hp; subst hp
        by_cases h : p ∈ members st.nextSet
        · exact .inl h
        · exact .inr (.refl p h)
      closed := fun x hx hx0 => absurd hx hx0
      complete := fun r hr => .inr ⟨sid, List.mem_singleton_self _, hr⟩ }
  have hrep : StackRep ({ st with stack := st.stack.push (PikeVM.FollowEpsilon.explore sid) } :
      PikeVM.SearchState).stack.toList.reverse [sid] := by
    simp only [hstack, Array.toList_push]
    exact StackRep.explore sid [] [] StackRep.nil
  obtain ⟨h1, h2, h3⟩ := PikeVM.epsilonClosure.go_spec self input pos off n sps hwf hsz (members st.nextSet) sid _ _ _ [sid]
    rfl rfl hci hrep
  have hf : Frame st ({ st with stack := st.stack.push (PikeVM.FollowEpsilon.explore sid) } : PikeVM.SearchState) :=
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨h1.wf, h2, hf.trans h3, ?_⟩
  obtain ⟨new, hnew⟩ := h1.pre
  refine ⟨new, hnew, ?_, ?_⟩
  · intro r
    have hnd := h1.wf.nodup
    rw [hnew] at hnd
    constructor
    · intro hr
      have hnm : r ∉ members st.nextSet := fun hm => (List.nodup_append.mp hnd).2.2 r hm r hr rfl
      exact h1.sound r (by rw [hnew]; exact List.mem_append_right _ hr) hnm
    · intro hr
      rcases h1.complete r hr with h | ⟨p, hp, _⟩
      · rw [hnew] at h
        rcases List.mem_append.mp h with h | h
        · exact absurd h hr.not_tgt
        · exact h
      · exact absurd hp (by simp)
  · intro x hx y hxy
    have hnd := h1.wf.nodup
    rw [hnew] at hnd
    have hxm : x ∈ members (PikeVM.epsilonClosure.go self input pos off n sps
        { st with stack := st.stack.push (PikeVM.FollowEpsilon.explore sid) }).nextSet := by
      rw [hnew]; exact List.mem_append_right _ hx
    have hx0 : x ∉ members st.nextSet := fun hm => (List.nodup_append.mp hnd).2.2 x hm x hx rfl
    rcases h1.closed x hxm hx0 y hxy with h | h
    · exact h
    · exact absurd h (by simp)

/-- A closed `next` stays closed, and now holds `sid`. -/
theorem PikeVM.epsilonClosure_closed (self : PikeVM) (input : Input) (pos off n sps : Nat)
    (st : PikeVM.SearchState) (sid : StateID) (hwf : self.nfa.WF)
    (hsz : self.nfa.states.size ≤ StateID.LIMIT) (hset : st.nextSet.Wf self.nfa.states.size)
    (hstack : st.stack = #[]) (hsid : sid.asUsize < self.nfa.states.size)
    (hclosed : ∀ x ∈ members st.nextSet, ∀ y, self.nfa.EpsStep input.haystack input.haystackStart pos x y →
      y ∈ members st.nextSet) :
    (∀ x ∈ members (self.epsilonClosure input pos off n sps st sid).nextSet, ∀ y,
      self.nfa.EpsStep input.haystack input.haystackStart pos x y →
        y ∈ members (self.epsilonClosure input pos off n sps st sid).nextSet) ∧
      sid ∈ members (self.epsilonClosure input pos off n sps st sid).nextSet := by
  obtain ⟨_, _, _, new, hnew, hreach, hcl⟩ :=
    PikeVM.epsilonClosure_spec self input pos off n sps st sid hwf hsz hset hstack hsid
  constructor
  · intro x hx y hxy
    rw [hnew] at hx ⊢
    rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append_left _ (hclosed x hx y hxy)
    · have := hcl x hx y hxy
      rwa [hnew] at this
  · rw [hnew]
    by_cases h : sid ∈ members st.nextSet
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ ((hreach sid).mpr (.refl sid h))

/-! ### The half search's invariants -/

/-- The cache's invariant (the `Inv` of `PikeVM.search_spec`): both sparse sets have the NFA's state
count as their capacity. The slot tables are not part of it: the half search never reads them, and
no lemma of the tier-A tasks needs their shape. -/
def PikeVM.Cache.Wf (nfa : NFA) (c : PikeVM.Cache) : Prop :=
  c.curr.set.Wf nfa.states.size ∧ c.next.set.Wf nfa.states.size

/-- A set of states closed under epsilon steps at `pos`. -/
def NFA.EpsClosed (nfa : NFA) (hay : ByteArray) (hs pos : Nat) (S : List StateID) : Prop :=
  ∀ x ∈ S, ∀ y, nfa.EpsStep hay hs pos x y → y ∈ S

/-- The thread list at `pos`, as a ghost (it is not stored in the cache): the states of `curr` in
order, each with the start of the thread that holds it (a path from the anchored start state at that
start), the starts not decreasing along the list. -/
def NFA.Threads (nfa : NFA) (input : Input) (pos : Nat) (th : List (StateID × Nat)) : Prop :=
  th.Pairwise (fun a b => a.2 ≤ b.2) ∧
    ∀ t ∈ th, input.start ≤ t.2 ∧ t.2 ≤ pos ∧
      NFA.Path nfa input.haystack input.haystackStart (nfa.startAnchored, t.2) (t.1, pos)

/-- From `q` at `pos` a match state is reachable without going past the search's end. -/
def NFA.Useful (nfa : NFA) (input : Input) (q : StateID) (pos : Nat) : Prop :=
  ∃ pid e, e ≤ input.end ∧ NFA.AcceptsFrom nfa input.haystack input.haystackStart q pid pos e

/-- What is kept: a path from a start `s < bound` to `(q, pos)` that can still reach a match is held by a
thread of the list with a start `≤ s`, or a match with a start `≤ s` has been recorded (`rs`). A search that
the NFA anchors (`anch`) starts only at `input.start`. -/
def NFA.Covers (nfa : NFA) (input : Input) (anch : Bool) (pos bound : Nat) (th : List (StateID × Nat))
    (rs : Option Nat) : Prop :=
  ∀ s q, input.start ≤ s → s < bound → (anch = true → s = input.start) →
    NFA.Path nfa input.haystack input.haystackStart (nfa.startAnchored, s) (q, pos) →
    nfa.Useful input q pos → (∃ s', (q, s') ∈ th ∧ s' ≤ s) ∨ ∃ r, rs = some r ∧ r ≤ s

/-- Every match that ends before `pos` starts at or after the recorded match's start. -/
def NFA.Accounted (nfa : NFA) (input : Input) (pos : Nat) (rs : Option Nat) : Prop :=
  ∀ pid s e, nfa.InputMatchH input pid s e → e < pos → ∃ r, rs = some r ∧ r ≤ s

/-- Whether `q` is a match state. -/
def NFA.isMatchState (nfa : NFA) (q : StateID) : Bool :=
  match nfa.state q with
  | .match _ => true
  | _ => false

/-- What `searchLoop` keeps from the start of one round, at `pos`, to the next (`bound = pos`; in the
middle of a round, after the start closure, `bound = pos + 1`): the sets of the cache are valid and
`next` is empty, the stack is empty, `curr` is the thread list `th`, closed under epsilon steps, the
recorded match (`hmPid`, `hmAt`) is a match of start `rs` that no live thread started after, and the
three properties above hold. -/
structure PikeVM.LoopInv (self : PikeVM) (input : Input) (anch : Bool) (pos bound : Nat)
    (st : PikeVM.SearchState) (hmPid hmAt : Nat) (th : List (StateID × Nat)) (rs : Option Nat) : Prop where
  pos_range : input.start ≤ pos ∧ pos ≤ input.end + 1
  wf_curr : st.currSet.Wf self.nfa.states.size
  wf_next : st.nextSet.Wf self.nfa.states.size
  next_empty : st.nextSet.len = 0
  stack_empty : st.stack = #[]
  curr_eq : members st.currSet = th.map (·.1)
  threads : self.nfa.Threads input pos th
  closed : self.nfa.EpsClosed input.haystack input.haystackStart pos (members st.currSet)
  record : (hmPid = 0 ∧ rs = none) ∨
    ∃ r, hmPid ≠ 0 ∧ rs = some r ∧ self.nfa.InputMatchH input (PatternID.newUnchecked (hmPid - 1)) r hmAt ∧
      hmAt < pos ∧ ∀ t ∈ th, t.2 ≤ r
  covers : self.nfa.Covers input anch pos bound th rs
  accounted : self.nfa.Accounted input pos rs

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.PikeVM.epsilonClosure_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms PikeVM.epsilonClosure_spec

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.PikeVM.epsilonClosure_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms PikeVM.epsilonClosure_closed

/-- A step moves the position by 0 (an epsilon step) or 1 (a byte step). -/
theorem NFA.Step.pos {nfa : NFA} {hay : ByteArray} {hs : Nat} {x y : StateID × Nat}
    (h : NFA.Step nfa hay hs x y) : y.2 = x.2 ∨ y.2 = x.2 + 1 := by
  cases h <;> simp

/-- After lean-regex's `NFA.Step.le` and `NFA.Path.le` (`correctness/RegexCorrectness/NFA/Semantics/Path.lean`): the position never goes back. -/
theorem NFA.Path.pos_le' {nfa : NFA} {hay : ByteArray} {hs : Nat} {x y : StateID × Nat}
    (h : NFA.Path nfa hay hs x y) : x.2 ≤ y.2 := by
  induction h with
  | refl => exact Nat.le_refl _
  | step x m z h1 _ ih =>
    rcases NFA.Step.pos h1 with h | h <;> omega

/-- After lean-regex's `NFA.Path.le` (`correctness/RegexCorrectness/NFA/Semantics/Path.lean`). -/
theorem NFA.Path.pos_le {nfa : NFA} {hay : ByteArray} {hs : Nat} {a b : StateID} {i j : Nat}
    (h : NFA.Path nfa hay hs (a, i) (b, j)) : i ≤ j := by
  exact NFA.Path.pos_le' h

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.NFA.Path.pos_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NFA.Path.pos_le

/-- After lean-regex's `NFA.Path.trans` (`correctness/RegexCorrectness/NFA/Semantics/Path.lean`). -/
theorem NFA.Path.trans {nfa : NFA} {hay : ByteArray} {hs : Nat} {x y z : StateID × Nat}
    (h1 : NFA.Path nfa hay hs x y) (h2 : NFA.Path nfa hay hs y z) : NFA.Path nfa hay hs x z := by
  induction h1 with
  | refl => exact h2
  | step x m z h1 _ ih => exact .step x m _ h1 (ih h2)

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.NFA.Path.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NFA.Path.trans

theorem NFA.EpsReach.toPath {nfa : NFA} {hay : ByteArray} {hs pos : Nat} {S : StateID → Prop} {a b : StateID}
    (h : nfa.EpsReach hay hs pos S a b) : NFA.Path nfa hay hs (a, pos) (b, pos) := by
  induction h with
  | refl a _ => exact .refl _
  | step a b c _ h _ ih => exact .step (a, pos) (b, pos) _ h ih

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.NFA.EpsReach.toPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NFA.EpsReach.toPath

theorem NFA.Path.eps {nfa : NFA} {hay : ByteArray} {hs pos : Nat} {a b : StateID}
    (h : NFA.Path nfa hay hs (a, pos) (b, pos)) : nfa.EpsReach hay hs pos (fun _ => False) a b := by
  have key : ∀ x y : StateID × Nat, NFA.Path nfa hay hs x y → y.2 = x.2 →
      nfa.EpsReach hay hs x.2 (fun _ => False) x.1 y.1 := by
    intro x y h
    induction h with
    | refl x => intro _; exact .refl _ (fun h => h)
    | step x m z h1 h2 ih =>
      intro hz
      have h3 := NFA.Path.pos_le' h2
      have h4 := NFA.Step.pos h1
      have hm : m.2 = x.2 := by omega
      have := ih (by omega)
      rw [hm] at this
      exact .step x.1 m.1 z.1 (fun h => h) (by
        unfold NFA.EpsStep
        have e : m = (m.1, x.2) := by rw [← hm]
        rw [← e]; exact h1) this
  exact key _ _ h rfl

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.NFA.Path.eps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NFA.Path.eps

theorem NFA.Path.last_byte {nfa : NFA} {hay : ByteArray} {hs i : Nat} {a r : StateID}
    (h : NFA.Path nfa hay hs (a, i) (r, i + 1)) :
    ∃ q t, NFA.Path nfa hay hs (a, i) (q, i) ∧ NFA.Step nfa hay hs (q, i) (t, i + 1) ∧
      nfa.EpsReach hay hs (i + 1) (fun _ => False) t r := by
  have key : ∀ x y : StateID × Nat, NFA.Path nfa hay hs x y → y.2 = x.2 + 1 →
      ∃ q t, NFA.Path nfa hay hs x (q, x.2) ∧ NFA.Step nfa hay hs (q, x.2) (t, x.2 + 1) ∧
        NFA.Path nfa hay hs (t, x.2 + 1) y := by
    intro x y h
    induction h with
    | refl x => intro h; omega
    | step x m z h1 h2 ih =>
      intro hz
      have h3 := NFA.Path.pos_le' h2
      rcases NFA.Step.pos h1 with h4 | h4
      · obtain ⟨q, t, p1, p2, p3⟩ := ih (by omega)
        refine ⟨q, t, ?_, ?_, ?_⟩
        · rw [← h4] at *; exact .step x m _ h1 p1
        · rw [← h4]; exact p2
        · rw [← h4]; exact p3
      · refine ⟨x.1, m.1, .refl _, ?_, ?_⟩
        · have e : m = (m.1, x.2 + 1) := by rw [← h4]
          rw [e] at h1; exact h1
        · have e : m = (m.1, x.2 + 1) := by rw [← h4]
          rw [← e]; exact h2
  obtain ⟨q, t, p1, p2, p3⟩ := key (a, i) (r, i + 1) h rfl
  exact ⟨q, t, p1, p2, NFA.Path.eps p3⟩

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.NFA.Path.last_byte' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NFA.Path.last_byte

theorem NFA.Path.split_at {nfa : NFA} {hay : ByteArray} {hs : Nat} {a b : StateID} {i j k : Nat}
    (h : NFA.Path nfa hay hs (a, i) (b, j)) (hik : i ≤ k) (hkj : k ≤ j) :
    ∃ q, NFA.Path nfa hay hs (a, i) (q, k) ∧ NFA.Path nfa hay hs (q, k) (b, j) := by
  have key : ∀ x y : StateID × Nat, NFA.Path nfa hay hs x y → x.2 ≤ k → k ≤ y.2 →
      ∃ q, NFA.Path nfa hay hs x (q, k) ∧ NFA.Path nfa hay hs (q, k) y := by
    intro x y h
    induction h with
    | refl x =>
      intro h1 h2
      have : k = x.2 := by omega
      subst this
      exact ⟨x.1, .refl _, .refl _⟩
    | step x m z h1 h2 ih =>
      intro hxk hkz
      by_cases hk : k = x.2
      · subst hk
        exact ⟨x.1, .refl _, .step x m z h1 h2⟩
      · have h4 := NFA.Step.pos h1
        obtain ⟨q, p1, p2⟩ := ih (by omega) hkz
        exact ⟨q, .step x m _ h1 p1, p2⟩
  exact key _ _ h hik hkj

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.NFA.Path.split_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NFA.Path.split_at

theorem _root_.Leangrep.RegexAutomata.Util.SparseSet.clear_wf {s : Util.SparseSet} {cap : Nat} (h : s.Wf cap) :
    s.clear.Wf cap ∧ s.clear.members = [] := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨⟨h1, h2, by simp [SparseSet.clear], ?_⟩, ?_⟩
  · intro i hi; simp [SparseSet.clear] at hi
  · simp [Util.SparseSet.members, SparseSet.clear]

/-- info: 'Leangrep.RegexAutomata.Util.SparseSet.clear_wf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Leangrep.RegexAutomata.Util.SparseSet.clear_wf

theorem _root_.Leangrep.RegexAutomata.Util.SparseSet.resize_wf (s : Util.SparseSet) (cap : Nat)
    (h : cap ≤ StateID.LIMIT) : (s.resize cap).Wf cap ∧ (s.resize cap).members = [] := by
  unfold SparseSet.resize
  simp only [h, ↓reduceIte]
  refine ⟨⟨by simp, by simp, Nat.zero_le _, ?_⟩, ?_⟩
  · intro i hi; simp at hi
  · simp [Util.SparseSet.members]

/-- info: 'Leangrep.RegexAutomata.Util.SparseSet.resize_wf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Leangrep.RegexAutomata.Util.SparseSet.resize_wf

theorem PikeVM.createCache_wf (vm : PikeVM) (hsz : vm.nfa.states.size ≤ StateID.LIMIT) :
    PikeVM.Cache.Wf vm.nfa vm.createCache := by
  unfold PikeVM.createCache PikeVM.Cache.new PikeVM.ActiveStates.new PikeVM.ActiveStates.reset
  exact ⟨(Util.SparseSet.resize_wf (SparseSet.new 0) _ hsz).1, (Util.SparseSet.resize_wf (SparseSet.new 0) _ hsz).1⟩

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.PikeVM.createCache_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PikeVM.createCache_wf

theorem PikeVM.Cache.setupSearch_wf (nfa : NFA) (c : PikeVM.Cache) (n : Nat) (h : PikeVM.Cache.Wf nfa c) :
    PikeVM.Cache.Wf nfa (c.setupSearch n) ∧ (c.setupSearch n).curr.set.members = [] ∧
      (c.setupSearch n).next.set.members = [] ∧ (c.setupSearch n).stack = #[] := by
  obtain ⟨h1, h2⟩ := h
  have c1 := Util.SparseSet.clear_wf h1
  have c2 := Util.SparseSet.clear_wf h2
  refine ⟨⟨c1.1, c2.1⟩, c1.2, c2.2, ?_⟩
  show c.stack.shrink 0 = #[]
  apply Array.eq_empty_of_size_eq_zero
  simp

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.PikeVM.Cache.setupSearch_wf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms PikeVM.Cache.setupSearch_wf

theorem list_take_drop_one_iff (b : UInt8) : ∀ (l : List UInt8) (i : Nat),
    (l.drop i).take 1 = [b] ↔ l[i]? = some b
  | [], i => by simp
  | a :: l, 0 => by simp
  | a :: l, i + 1 => by simpa using list_take_drop_one_iff b l i

theorem bytesAt_single_iff (hay : ByteArray) (i : Nat) (b : UInt8) :
    BytesAt hay i [b] ↔ hay[i]? = some b := by
  unfold BytesAt
  have : hay[i]? = hay.data.toList[i]? := by
    by_cases h : i < hay.size
    · simp [h]; rfl
    · simp [h]
  rw [this]
  exact list_take_drop_one_iff b _ i

theorem Transition.matchesAt_iff (t : Transition) (hay : ByteArray) (pos : Nat) :
    t.matchesAt hay pos = true ↔ ∃ b, BytesAt hay pos [b] ∧ t.start ≤ b ∧ b ≤ t.end := by
  simp only [bytesAt_single_iff]
  unfold Transition.matchesAt
  cases h : hay[pos]? with
  | none => simp
  | some b => simp [Transition.matchesByte]

/-- What the scan of a sparse state's transitions from index `i` finds, when they are sorted and
disjoint: the first transition (from `i`) whose range holds `byte` gives its target plus one, and no
transition gives `0`. -/
theorem PikeVM.sparseMatchesAt.go_spec (sp : SparseTransitions) (byte : UInt8)
    (hsort : sp.transitions.toList.Pairwise (fun a b => a.end < b.start))
    (hle : ∀ t ∈ sp.transitions.toList, t.start ≤ t.end) :
    ∀ (d i : Nat), sp.transitions.size - i = d →
      (∀ t ∈ sp.transitions.toList.drop i, t.start ≤ byte ∧ byte ≤ t.end →
        PikeVM.sparseMatchesAt.go sp byte i = t.next.asUsize + 1) ∧
      (PikeVM.sparseMatchesAt.go sp byte i ≠ 0 →
        ∃ t ∈ sp.transitions.toList.drop i, (t.start ≤ byte ∧ byte ≤ t.end) ∧
          PikeVM.sparseMatchesAt.go sp byte i = t.next.asUsize + 1) := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
  intro i hd
  rw [PikeVM.sparseMatchesAt.go.eq_1]
  by_cases hi : i < sp.transitions.size
  · simp only [hi, ↓reduceDIte]
    have hlen : i < sp.transitions.toList.length := by simpa using hi
    have hdrop := List.drop_eq_getElem_cons hlen
    have hpw : (sp.transitions.toList.drop i).Pairwise (fun a b => a.end < b.start) :=
      hsort.sublist (List.drop_sublist _ _)
    have hu : sp.transitions[i] = sp.transitions.toList[i] := by simp
    rw [hdrop] at hpw ⊢
    rw [List.pairwise_cons] at hpw
    have hu_le : sp.transitions.toList[i].start ≤ sp.transitions.toList[i].end :=
      hle _ (List.getElem_mem hlen)
    obtain ⟨ih1, ih2⟩ := ih (sp.transitions.size - (i + 1)) (by omega) (i + 1) rfl
    generalize hU : sp.transitions.toList[i] = u at hpw hu hu_le
    rw [hu]
    have hmb : u.matchesByte byte = true ↔ u.start ≤ byte ∧ byte ≤ u.end := by
      simp [Transition.matchesByte]
    by_cases h1 : u.start > byte
    · simp only [h1, ↓reduceIte]
      refine ⟨?_, fun h => absurd rfl h⟩
      intro t ht hm
      rcases List.mem_cons.mp ht with rfl | ht
      · exfalso; simp only [GT.gt, UInt8.lt_iff_toNat_lt, UInt8.le_iff_toNat_le] at *; omega
      · have := hpw.1 t ht
        exfalso; simp only [GT.gt, UInt8.lt_iff_toNat_lt, UInt8.le_iff_toNat_le] at *; omega
    · by_cases h2 : u.matchesByte byte = true
      · simp only [h1, h2, ↓reduceIte]
        have h2' := hmb.mp h2
        refine ⟨?_, fun _ => ⟨u, List.mem_cons_self .., h2', rfl⟩⟩
        intro t ht hm
        rcases List.mem_cons.mp ht with rfl | ht
        · rfl
        · have := hpw.1 t ht
          exfalso; simp only [GT.gt, UInt8.lt_iff_toNat_lt, UInt8.le_iff_toNat_le] at *; omega
      · simp only [h1, h2, ↓reduceIte]
        refine ⟨?_, ?_⟩
        · intro t ht hm
          rcases List.mem_cons.mp ht with rfl | ht
          · exact absurd (hmb.mpr hm) h2
          · exact ih1 t ht hm
        · intro hne
          obtain ⟨t, ht, hm, he⟩ := ih2 hne
          exact ⟨t, List.mem_cons_of_mem _ ht, hm, he⟩
  · simp only [hi, ↓reduceDIte]
    refine ⟨?_, fun h => absurd rfl h⟩
    intro t ht
    have : sp.transitions.toList.length ≤ i := by simpa using hi
    simp [List.drop_eq_nil_of_le this] at ht

theorem PikeVM.sparseMatchesAt_spec (sp : SparseTransitions) (hay : ByteArray) (pos : Nat)
    (hsort : sp.transitions.toList.Pairwise (fun a b => a.end < b.start))
    (hle : ∀ t ∈ sp.transitions.toList, t.start ≤ t.end) :
    (∀ t ∈ sp.transitions.toList, ∀ b, BytesAt hay pos [b] → t.start ≤ b ∧ b ≤ t.end →
      PikeVM.sparseMatchesAt sp hay pos = t.next.asUsize + 1) ∧
    (PikeVM.sparseMatchesAt sp hay pos ≠ 0 →
      ∃ t ∈ sp.transitions.toList, ∃ b, BytesAt hay pos [b] ∧ (t.start ≤ b ∧ b ≤ t.end) ∧
        PikeVM.sparseMatchesAt sp hay pos = t.next.asUsize + 1) := by
  have key : ∀ b, hay[pos]? = some b →
      PikeVM.sparseMatchesAt sp hay pos = PikeVM.sparseMatchesAt.go sp b 0 := by
    intro b hb
    have hp : pos < hay.size := by
      refine Decidable.byContradiction fun h => ?_
      simp [h] at hb
    unfold PikeVM.sparseMatchesAt
    simp only [hp, ↓reduceDIte]
    have : hay[pos] = b := by simpa [hp] using hb
    rw [this]
  refine ⟨?_, ?_⟩
  · intro t ht b hb hr
    rw [bytesAt_single_iff] at hb
    rw [key b hb]
    exact ((PikeVM.sparseMatchesAt.go_spec sp b hsort hle _ 0 rfl).1 t (by simpa using ht) hr)
  · intro hne
    have hp : pos < hay.size := by
      refine Decidable.byContradiction fun h => ?_
      apply hne
      unfold PikeVM.sparseMatchesAt
      simp [h]
    have hb : hay[pos]? = some hay[pos] := by simp [hp]
    rw [key _ hb] at hne ⊢
    obtain ⟨t, ht, hr, he⟩ := (PikeVM.sparseMatchesAt.go_spec sp hay[pos] hsort hle _ 0 rfl).2 hne
    exact ⟨t, by simpa using ht, hay[pos], (bytesAt_single_iff _ _ _).mpr hb, hr, he⟩

theorem NFA.Step.succ_cases {nfa : NFA} {hay : ByteArray} {hs : Nat} {sid t : StateID} {i : Nat}
    (h : NFA.Step nfa hay hs (sid, i) (t, i + 1)) :
    (∃ tr b, nfa.state sid = .byteRange tr ∧ BytesAt hay i [b] ∧ (tr.start ≤ b ∧ b ≤ tr.end) ∧
        t = tr.next) ∨
      ∃ sp tr b, nfa.state sid = .sparse sp ∧ tr ∈ sp.transitions.toList ∧ BytesAt hay i [b] ∧
        (tr.start ≤ b ∧ b ≤ tr.end) ∧ t = tr.next := by
  cases h with
  | byteRange _ tr _ b h hb hr => exact Or.inl ⟨tr, b, h, hb, hr, rfl⟩
  | sparse _ sp tr _ b h ht hb hr => exact Or.inr ⟨sp, tr, b, h, ht, hb, hr, rfl⟩

/-- The conclusion of `PikeVM.next_spec`, for a result `r`. -/
def PikeVM.NextConcl (self : PikeVM) (input : Input) (pos : Nat) (st : PikeVM.SearchState)
    (sid : StateID) (r : Option PatternID × PikeVM.SearchState) : Prop :=
  r.2.nextSet.Wf self.nfa.states.size ∧ r.2.stack = #[] ∧ Frame st r.2 ∧
    (∀ pid, r.1 = some pid ↔ self.nfa.state sid = .match pid) ∧
    ∃ new, members r.2.nextSet = members st.nextSet ++ new ∧
      (∀ x, x ∈ new ↔ ∃ t, NFA.Step self.nfa input.haystack input.haystackStart (sid, pos) (t, pos + 1) ∧
        self.nfa.EpsReach input.haystack input.haystackStart (pos + 1) (· ∈ members st.nextSet) t x) ∧
      (∀ x ∈ new, ∀ y, self.nfa.EpsStep input.haystack input.haystackStart (pos + 1) x y →
        y ∈ members r.2.nextSet)

/-- No byte step leaves `sid`: `next` is `(o, st)`. -/
theorem PikeVM.NextConcl.stay (self : PikeVM) (input : Input) (pos : Nat) (st : PikeVM.SearchState)
    (sid : StateID) (hset : st.nextSet.Wf self.nfa.states.size) (hstack : st.stack = #[])
    (o : Option PatternID) (hpid : ∀ pid, o = some pid ↔ self.nfa.state sid = .match pid)
    (hno : ∀ t, ¬ NFA.Step self.nfa input.haystack input.haystackStart (sid, pos) (t, pos + 1)) :
    PikeVM.NextConcl self input pos st sid (o, st) :=
  ⟨hset, hstack, Frame.refl _, hpid, [], by simp, by
    intro x
    constructor
    · intro h; exact nomatch h
    · rintro ⟨t, h, _⟩; exact absurd h (hno t),
    fun x hx => nomatch hx⟩

/-- Every byte step leaves `sid` for `T`: `next` is `(o, epsilonClosure … T)`. -/
theorem PikeVM.NextConcl.close (self : PikeVM) (input : Input) (pos n sps : Nat) (st : PikeVM.SearchState)
    (sid : StateID) (hwf : self.nfa.WF) (hsz : self.nfa.states.size ≤ StateID.LIMIT)
    (hset : st.nextSet.Wf self.nfa.states.size) (hstack : st.stack = #[])
    (o : Option PatternID) (hpid : ∀ pid, o = some pid ↔ self.nfa.state sid = .match pid)
    (T : StateID) (hT : T.asUsize < self.nfa.states.size)
    (hstep : ∀ t, NFA.Step self.nfa input.haystack input.haystackStart (sid, pos) (t, pos + 1) ↔ t = T) :
    PikeVM.NextConcl self input pos st sid
      (o, self.epsilonClosure input (pos + 1) (sid.asUsize * sps) n sps st T) := by
  obtain ⟨hw, hs, hf, new, hnew, hreach, hcl⟩ :=
    PikeVM.epsilonClosure_spec self input (pos + 1) (sid.asUsize * sps) n sps st T hwf hsz hset hstack hT
  refine ⟨hw, hs, hf, hpid, new, hnew, ?_, hcl⟩
  intro x
  rw [hreach x]
  constructor
  · intro h; exact ⟨T, (hstep T).mpr rfl, h⟩
  · rintro ⟨t, ht, h⟩
    rw [(hstep t).mp ht] at h
    exact h

/-- One active state stepped. After lean-regex's `CharStep.step` (`correctness/RegexCorrectness/VM/Path/CharStep.lean`):
a byte step followed by the epsilon closure of its target, which `epsilonClosure_spec` describes. A match state
returns its pattern and leaves `next` alone. -/
theorem PikeVM.next_spec (self : PikeVM) (input : Input) (pos n sps : Nat) (st : PikeVM.SearchState)
    (sid : StateID) (hwf : self.nfa.WF) (hsz : self.nfa.states.size ≤ StateID.LIMIT)
    (hset : st.nextSet.Wf self.nfa.states.size) (hstack : st.stack = #[])
    (hsid : sid.asUsize < self.nfa.states.size) :
    (self.next input pos n sps st sid).2.nextSet.Wf self.nfa.states.size ∧
      (self.next input pos n sps st sid).2.stack = #[] ∧ Frame st (self.next input pos n sps st sid).2 ∧
      (∀ pid, (self.next input pos n sps st sid).1 = some pid ↔ self.nfa.state sid = .match pid) ∧
      ∃ new, members (self.next input pos n sps st sid).2.nextSet = members st.nextSet ++ new ∧
        (∀ x, x ∈ new ↔ ∃ t, NFA.Step self.nfa input.haystack input.haystackStart (sid, pos) (t, pos + 1) ∧
          self.nfa.EpsReach input.haystack input.haystackStart (pos + 1) (· ∈ members st.nextSet) t x) ∧
        (∀ x ∈ new, ∀ y, self.nfa.EpsStep input.haystack input.haystackStart (pos + 1) x y →
          y ∈ members (self.next input pos n sps st sid).2.nextSet) := by
  show PikeVM.NextConcl self input pos st sid (self.next input pos n sps st sid)
  have hno : ∀ t, ¬ (∃ tr b, self.nfa.state sid = .byteRange tr ∧ BytesAt input.haystack pos [b] ∧
      (tr.start ≤ b ∧ b ≤ tr.end) ∧ t = tr.next) → ¬ (∃ sp tr b, self.nfa.state sid = .sparse sp ∧
      tr ∈ sp.transitions.toList ∧ BytesAt input.haystack pos [b] ∧ (tr.start ≤ b ∧ b ≤ tr.end) ∧ t = tr.next) →
      ¬ NFA.Step self.nfa input.haystack input.haystackStart (sid, pos) (t, pos + 1) :=
    fun t h1 h2 h => (NFA.Step.succ_cases h).elim h1 h2
  rw [PikeVM.next.eq_1]
  cases hst : self.nfa.state sid with
  | fail | look _ _ | union _ | binaryUnion _ _ | capture _ _ _ _ =>
    dsimp only
    refine PikeVM.NextConcl.stay _ _ _ _ _ hset hstack _ (by simp [hst]) (fun t => hno t ?_ ?_) <;>
      (rintro ⟨_, _, h, _⟩ <;> simp_all)
  | «match» pid =>
    dsimp only
    refine PikeVM.NextConcl.stay _ _ _ _ _ hset hstack _ (by simp [hst]) (fun t => hno t ?_ ?_) <;>
      (rintro ⟨_, _, h, _⟩ <;> simp_all)
  | byteRange tr =>
    dsimp only
    by_cases hm : tr.matchesAt input.haystack pos = true
    · simp only [hm, ↓reduceIte]
      refine PikeVM.NextConcl.close _ _ _ _ _ _ _ hwf hsz hset hstack _ (by simp [hst]) tr.next
        (hwf.succs_lt sid hsid _ (by simp [hst, State.succs])) ?_
      intro t
      constructor
      · intro h
        rcases NFA.Step.succ_cases h with ⟨tr', b, h1, _, _, rfl⟩ | ⟨sp, tr', b, h1, _⟩
        · rw [hst] at h1
          injection h1 with h
          subst h
          rfl
        · rw [hst] at h1; exact nomatch h1
      · rintro rfl
        obtain ⟨b, hb, hr⟩ := (Transition.matchesAt_iff _ _ _).mp hm
        exact NFA.Step.byteRange sid tr pos b hst hb hr
    · simp only [hm, Bool.false_eq_true, ↓reduceIte]
      refine PikeVM.NextConcl.stay _ _ _ _ _ hset hstack _ (by simp [hst]) (fun t h => ?_)
      rcases NFA.Step.succ_cases h with ⟨tr', b, h1, hb, hr, _⟩ | ⟨sp, tr', b, h1, _⟩
      · rw [hst] at h1
        injection h1 with h
        subst h
        exact hm ((Transition.matchesAt_iff _ _ _).mpr ⟨b, hb, hr⟩)
      · rw [hst] at h1; exact nomatch h1
  | sparse sp =>
    dsimp only
    have hsrt := hwf.sparse_sorted sid sp hst
    obtain ⟨hA, hB⟩ := PikeVM.sparseMatchesAt_spec sp input.haystack pos hsrt.1 hsrt.2
    by_cases h0 : (PikeVM.sparseMatchesAt sp input.haystack pos == 0) = true
    · simp only [h0, ↓reduceIte]
      have h0' : PikeVM.sparseMatchesAt sp input.haystack pos = 0 := by simpa using h0
      refine PikeVM.NextConcl.stay _ _ _ _ _ hset hstack _ (by simp [hst]) (fun t h => ?_)
      rcases NFA.Step.succ_cases h with ⟨tr', b, h1, _⟩ | ⟨sp', tr', b, h1, ht, hb, hr, _⟩
      · rw [hst] at h1; exact nomatch h1
      · rw [hst] at h1
        injection h1 with h
        subst h
        have := hA tr' ht b hb hr
        omega
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      have hne : PikeVM.sparseMatchesAt sp input.haystack pos ≠ 0 := by simpa using h0
      obtain ⟨t0, ht0, b0, hb0, hr0, hT⟩ := hB hne
      have hT' : StateID.newUnchecked (PikeVM.sparseMatchesAt sp input.haystack pos - 1) = t0.next := by
        rw [hT]; simpa using StateID.newUnchecked_asUsize t0.next
      rw [hT']
      refine PikeVM.NextConcl.close _ _ _ _ _ _ _ hwf hsz hset hstack _ (by simp [hst]) t0.next
        (hwf.succs_lt sid hsid _ (by simp only [hst, State.succs]; exact List.mem_map.mpr ⟨t0, ht0, rfl⟩)) ?_
      intro t
      constructor
      · intro h
        rcases NFA.Step.succ_cases h with ⟨tr', b, h1, _⟩ | ⟨sp', tr', b, h1, ht, hb, hr, rfl⟩
        · rw [hst] at h1; exact nomatch h1
        · rw [hst] at h1
          injection h1 with h
          subst h
          have h2 := hA tr' ht b hb hr
          rw [hT] at h2
          exact (StateID.asUsize_inj (by omega)).symm
      · rintro rfl
        exact NFA.Step.sparse sid sp t0 pos b0 hst ht0 hb0 hr0

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.PikeVM.next_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PikeVM.next_spec

/-- No step leaves a match state. -/
theorem NFA.Step.not_match {nfa : NFA} {hay : ByteArray} {hs : Nat} {sid : StateID} {i : Nat} {pid : PatternID}
    {y : StateID × Nat} (hst : nfa.state sid = .match pid) : ¬ NFA.Step nfa hay hs (sid, i) y := by
  intro h
  cases h <;> simp_all

/-- A chain of epsilon steps that may use any state either avoids the closed set `S` (and is a chain avoiding it),
or ends in `S`. -/
theorem NFA.EpsReach.of_false {nfa : NFA} {hay : ByteArray} {hs pos : Nat} {S : List StateID}
    (hcl : NFA.EpsClosed nfa hay hs pos S) {a b : StateID}
    (h : nfa.EpsReach hay hs pos (fun _ => False) a b) :
    nfa.EpsReach hay hs pos (· ∈ S) a b ∨ b ∈ S := by
  induction h with
  | refl a _ =>
    by_cases ha : a ∈ S
    · exact .inr ha
    · exact .inl (.refl a ha)
  | step a b c _ hstep _ ih =>
    rcases ih with ih | ih
    · by_cases ha : a ∈ S
      · exact absurd (hcl a ha b hstep) ih.not_src
      · exact .inl (.step a b c ha hstep ih)
    · exact .inr ih

/-- What `nexts.go` gives from the `Q` part of the thread list, after the `P` part (all before the first match). -/
def PikeVM.NextsConcl (self : PikeVM) (input : Input) (pos : Nat) (st : PikeVM.SearchState)
    (P Q : List (StateID × Nat)) (r : PikeVM.SearchState) : Prop :=
  r.nextSet.Wf self.nfa.states.size ∧ r.stack = #[] ∧ r.currSet = st.currSet ∧
    r.currTable.size = st.currTable.size ∧ r.nextTable.size = st.nextTable.size ∧
    (match Q.find? fun t => self.nfa.isMatchState t.1 with
      | none => r.pid = 0
      | some (m, _) => ∃ pid, self.nfa.state m = .match pid ∧ r.pid = pid.asUsize + 1) ∧
    ∃ th' : List (StateID × Nat),
      members r.nextSet = th'.map (·.1) ∧
      (th'.Pairwise fun a b => a.2 ≤ b.2) ∧
      (∀ t' ∈ th', ∃ t ∈ P ++ Q.takeWhile (fun t => !self.nfa.isMatchState t.1), t.2 = t'.2 ∧
        NFA.Path self.nfa input.haystack input.haystackStart (t.1, pos) (t'.1, pos + 1)) ∧
      (∀ t ∈ P ++ Q.takeWhile (fun t => !self.nfa.isMatchState t.1), ∀ y x,
        NFA.Step self.nfa input.haystack input.haystackStart (t.1, pos) (y, pos + 1) →
        self.nfa.EpsReach input.haystack input.haystackStart (pos + 1) (fun _ => False) y x →
        ∃ s', (x, s') ∈ th' ∧ s' ≤ t.2) ∧
      self.nfa.EpsClosed input.haystack input.haystackStart (pos + 1) (members r.nextSet)

theorem PikeVM.NextsConcl.cons_non {self : PikeVM} {input : Input} {pos : Nat} {st : PikeVM.SearchState}
    {P Q' : List (StateID × Nat)} {t : StateID × Nat} {r : PikeVM.SearchState}
    (ht : self.nfa.isMatchState t.1 = false) (h : PikeVM.NextsConcl self input pos st (P ++ [t]) Q' r) :
    PikeVM.NextsConcl self input pos st P (t :: Q') r := by
  unfold PikeVM.NextsConcl at h ⊢
  have e : P ++ (t :: Q').takeWhile (fun t => !self.nfa.isMatchState t.1) =
      (P ++ [t]) ++ Q'.takeWhile (fun t => !self.nfa.isMatchState t.1) := by
    simp [ht]
  rw [e, List.find?_cons_of_neg (by simp [ht])]
  exact h

/-- The loop of `nexts`, one thread at a time: from index `P.length` of the thread list `th = P ++ Q`, with the
threads of `P` stepped (none a match state) and their successors held, in order, by `th'`.
After lean-regex's `VM/Search/Lemmas.lean` (`correctness/RegexCorrectness/VM/Search/Lemmas.lean`: the step over the thread list). -/
theorem PikeVM.nexts.go_spec (self : PikeVM) (input : Input) (pos n sps : Nat) (st : PikeVM.SearchState)
    (th : List (StateID × Nat)) (hwf : self.nfa.WF) (hsz : self.nfa.states.size ≤ StateID.LIMIT)
    (hkind : self.config.getMatchKind = .leftmostFirst)
    (hcurr : st.currSet.Wf self.nfa.states.size) (hth : members st.currSet = th.map (·.1))
    (hord : th.Pairwise fun a b => a.2 ≤ b.2) :
    ∀ (Q P : List (StateID × Nat)) (s : PikeVM.SearchState) (th' : List (StateID × Nat)), th = P ++ Q →
      s.currSet = st.currSet → s.currTable.size = st.currTable.size → s.nextTable.size = st.nextTable.size →
      s.nextSet.Wf self.nfa.states.size → s.stack = #[] → s.pid = 0 →
      (∀ t ∈ P, self.nfa.isMatchState t.1 = false) →
      members s.nextSet = th'.map (·.1) → (th'.Pairwise fun a b => a.2 ≤ b.2) →
      (∀ t' ∈ th', ∃ t ∈ P, t.2 = t'.2 ∧
        NFA.Path self.nfa input.haystack input.haystackStart (t.1, pos) (t'.1, pos + 1)) →
      (∀ t ∈ P, ∀ y x, NFA.Step self.nfa input.haystack input.haystackStart (t.1, pos) (y, pos + 1) →
        self.nfa.EpsReach input.haystack input.haystackStart (pos + 1) (fun _ => False) y x →
        ∃ s', (x, s') ∈ th' ∧ s' ≤ t.2) →
      self.nfa.EpsClosed input.haystack input.haystackStart (pos + 1) (members s.nextSet) →
      PikeVM.NextsConcl self input pos st P Q (PikeVM.nexts.go self input pos n sps P.length s) := by
  intro Q
  induction Q with
  | nil =>
    intro P s th' hPQ hcs hct hnt hw hstk hpid hP hmem hpw hpath hcov hcl
    have hlen : P.length = s.currSet.len := by
      have h1 := Util.SparseSet.length_members st.currSet
      rw [hth, hPQ] at h1
      rw [hcs]
      simpa using h1
    rw [PikeVM.nexts.go.eq_1, ite_eq_left (by omega)]
    refine ⟨hw, hstk, hcs, hct, hnt, ?_, th', hmem, hpw, ?_, ?_, hcl⟩
    · simpa using hpid
    · simpa using hpath
    · simpa using hcov
  | cons t Q' ih =>
    intro P s th' hPQ hcs hct hnt hw hstk hpid hP hmem hpw hpath hcov hcl
    obtain ⟨m, k⟩ := t
    -- the state read at index `P.length`
    have hlen : (members st.currSet).length = st.currSet.len := Util.SparseSet.length_members _
    have hlt : P.length < s.currSet.len := by
      rw [hcs, ← hlen, hth, hPQ]; simp
    have hdense : s.currSet.dense[P.length]! = m := by
      have h1 : (members st.currSet)[P.length]? = some m := by
        rw [hth, hPQ]; simp
      have h2 : (members st.currSet)[P.length]? = some st.currSet.dense[P.length]! := by
        simp only [Util.SparseSet.members, List.getElem?_map, List.getElem?_range (hcs ▸ hlt)]
        simp
      rw [hcs]
      rw [h1] at h2
      exact (Option.some.inj h2).symm
    have hmem' : m ∈ members st.currSet := by
      rw [hth, hPQ]; simp
    have hsid : m.asUsize < self.nfa.states.size := hcurr.lt hmem'
    obtain ⟨hw', hstk', hf, hpid', new, hnew, hreach, hcl'⟩ :=
      PikeVM.next_spec self input pos n sps s m hwf hsz hw hstk hsid
    -- bound on the starts held
    have hb : ∀ t' ∈ th', t'.2 ≤ k := by
      intro t' ht'
      obtain ⟨t0, ht0, he, _⟩ := hpath t' ht'
      have := (List.pairwise_append.mp (hPQ ▸ hord)).2.2 t0 ht0 (m, k) (by simp)
      omega
    rw [PikeVM.nexts.go.eq_1, ite_eq_right (by omega)]
    dsimp only
    rw [hdense]
    rcases hr : self.next input pos n sps s m with ⟨o, s'⟩
    rw [hr] at hw' hstk' hf hpid' hnew hcl'
    obtain ⟨hf1, hf2, hf3, hf4, hf5⟩ := hf
    dsimp only at hw' hstk' hf1 hf2 hf3 hf4 hf5 hnew hcl' hpid'
    cases o with
    | none =>
      dsimp only
      have hnm : self.nfa.isMatchState m = false := by
        unfold NFA.isMatchState
        cases hst : self.nfa.state m with
        | «match» pid => exact absurd ((hpid' pid).mpr hst) (by simp)
        | _ => rfl
      apply PikeVM.NextsConcl.cons_non (t := (m, k)) hnm
      have hP' : ∀ t ∈ P ++ [(m, k)], self.nfa.isMatchState t.1 = false := by
        intro t ht
        rcases List.mem_append.mp ht with ht | ht
        · exact hP t ht
        · simp at ht; subst ht; exact hnm
      have hl : (P ++ [(m, k)]).length = P.length + 1 := by simp
      have hcl0 := hcl
      have key := ih (P ++ [(m, k)]) s' (th' ++ new.map (fun x => (x, k))) (by rw [hPQ]; simp)
        (hf1.trans hcs) (hf2.trans hct) (hf3.trans hnt) hw' hstk' (hf4.trans hpid) hP'
        (by rw [hnew, hmem]; simp [Function.comp_def])
        (by
          refine List.pairwise_append.mpr ⟨hpw, ?_, ?_⟩
          · exact List.pairwise_map.mpr (List.pairwise_of_forall (fun _ _ => Nat.le_refl _))
          · intro a ha b hb'
            obtain ⟨x, _, rfl⟩ := List.mem_map.mp hb'
            exact hb a ha)
        (by
          intro t' ht'
          rcases List.mem_append.mp ht' with ht' | ht'
          · obtain ⟨t0, ht0, he, hp⟩ := hpath t' ht'
            exact ⟨t0, List.mem_append_left _ ht0, he, hp⟩
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht'
            obtain ⟨t2, hstep, hr2⟩ := (hreach x).mp hx
            exact ⟨(m, k), by simp, rfl, NFA.Path.step _ (t2, pos + 1) _ hstep hr2.toPath⟩)
        (by
          intro t0 ht0 y x hstep hr0
          rcases List.mem_append.mp ht0 with ht0 | ht0
          · obtain ⟨s2, hs2, hle⟩ := hcov t0 ht0 y x hstep hr0
            exact ⟨s2, List.mem_append_left _ hs2, hle⟩
          · simp at ht0; subst ht0
            by_cases hxn : x ∈ new
            · exact ⟨k, List.mem_append_right _ (List.mem_map.mpr ⟨x, hxn, rfl⟩), Nat.le_refl _⟩
            · have hxo : x ∈ members s.nextSet := by
                refine Classical.byContradiction fun hxo => ?_
                rcases NFA.EpsReach.of_false hcl hr0 with h | h
                · exact hxn ((hreach x).mpr ⟨y, hstep, h⟩)
                · exact hxo h
              rw [hmem] at hxo
              obtain ⟨p, hp, hpx⟩ := List.mem_map.mp hxo
              have hbp := hb p hp
              have : p = (x, p.2) := by rw [← hpx]
              rw [this] at hp
              exact ⟨p.2, List.mem_append_left _ hp, hbp⟩)
        (by
          intro x hx y hxy
          rw [hnew] at hx ⊢
          rcases List.mem_append.mp hx with hx | hx
          · exact List.mem_append_left _ (hcl x hx y hxy)
          · have := hcl' x hx y hxy
            rwa [hnew] at this)
      rw [hl] at key
      exact key
    | some pid =>
      have hst : self.nfa.state m = .match pid := (hpid' pid).mp rfl
      have hmt : self.nfa.isMatchState m = true := by simp [NFA.isMatchState, hst]
      have hnil : new = [] := by
        refine List.eq_nil_iff_forall_not_mem.mpr fun x hx => ?_
        obtain ⟨t2, hstep, _⟩ := (hreach x).mp hx
        exact NFA.Step.not_match hst hstep
      subst hnil
      have hck : self.config.getMatchKind.continuePastFirstMatch = false := by rw [hkind]; decide
      dsimp only
      rw [hck]
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨hw', hstk', hf1.trans hcs, hf2.trans hct, hf3.trans hnt, ?_, th', ?_, hpw, ?_, ?_, ?_⟩
      · rw [List.find?_cons_of_pos (by simpa using hmt)]
        exact ⟨pid, hst, rfl⟩
      · rw [hnew]; simpa using hmem
      · have e : (((m, k) :: Q').takeWhile (fun t => !self.nfa.isMatchState t.1)) = [] := by
          simp [hmt]
        rw [e, List.append_nil]; exact hpath
      · have e : (((m, k) :: Q').takeWhile (fun t => !self.nfa.isMatchState t.1)) = [] := by
          simp [hmt]
        rw [e, List.append_nil]; exact hcov
      · rw [hnew]; simpa using hcl

/-- The loop's lemma gives `nexts`: it runs `go` from index 0 over the whole thread list.
After lean-regex's `VM/Search/Lemmas.lean` (`correctness/RegexCorrectness/VM/Search/Lemmas.lean`: the step over the thread list). -/
theorem PikeVM.nexts_spec (self : PikeVM) (input : Input) (pos n sps : Nat) (st : PikeVM.SearchState)
    (th : List (StateID × Nat)) (hwf : self.nfa.WF) (hsz : self.nfa.states.size ≤ StateID.LIMIT)
    (hkind : self.config.getMatchKind = .leftmostFirst)
    (hcurr : st.currSet.Wf self.nfa.states.size) (hset : st.nextSet.Wf self.nfa.states.size)
    (hnext : st.nextSet.len = 0) (hstack : st.stack = #[]) (hth : members st.currSet = th.map (·.1))
    (hord : th.Pairwise fun a b => a.2 ≤ b.2) :
    (self.nexts input pos n sps st).nextSet.Wf self.nfa.states.size ∧
      (self.nexts input pos n sps st).stack = #[] ∧
      (self.nexts input pos n sps st).currSet = st.currSet ∧
      (self.nexts input pos n sps st).currTable.size = st.currTable.size ∧
      (self.nexts input pos n sps st).nextTable.size = st.nextTable.size ∧
      (match th.find? fun t => self.nfa.isMatchState t.1 with
        | none => (self.nexts input pos n sps st).pid = 0
        | some (m, _) => ∃ pid, self.nfa.state m = .match pid ∧
            (self.nexts input pos n sps st).pid = pid.asUsize + 1) ∧
      ∃ th' : List (StateID × Nat),
        members (self.nexts input pos n sps st).nextSet = th'.map (·.1) ∧
        (th'.Pairwise fun a b => a.2 ≤ b.2) ∧
        (∀ t' ∈ th', ∃ t ∈ th.takeWhile (fun t => !self.nfa.isMatchState t.1), t.2 = t'.2 ∧
          NFA.Path self.nfa input.haystack input.haystackStart (t.1, pos) (t'.1, pos + 1)) ∧
        (∀ t ∈ th.takeWhile (fun t => !self.nfa.isMatchState t.1), ∀ y x,
          NFA.Step self.nfa input.haystack input.haystackStart (t.1, pos) (y, pos + 1) →
          self.nfa.EpsReach input.haystack input.haystackStart (pos + 1) (fun _ => False) y x →
          ∃ s', (x, s') ∈ th' ∧ s' ≤ t.2) ∧
        self.nfa.EpsClosed input.haystack input.haystackStart (pos + 1)
          (members (self.nexts input pos n sps st).nextSet) := by
  have hnx : (self.nexts input pos n sps st) = PikeVM.nexts.go self input pos n sps ([] : List (StateID × Nat)).length
      { st with pid := 0 } := rfl
  have hm0 : members st.nextSet = [] := by
    have h := Util.SparseSet.length_members st.nextSet
    rw [hnext] at h
    exact List.eq_nil_of_length_eq_zero h
  have hmem0 : members ({ st with pid := 0 } : PikeVM.SearchState).nextSet = ([] : List (StateID × Nat)).map (·.1) := by
    exact hm0.trans rfl
  have key := PikeVM.nexts.go_spec self input pos n sps st th hwf hsz hkind hcurr hth hord th []
    { st with pid := 0 } [] (by simp) rfl rfl rfl hset hstack rfl (by simp) hmem0 (by simp) (by simp)
    (by simp) (by intro x hx; exact absurd hx (by simp [hm0]))
  rw [hnx]
  unfold PikeVM.NextsConcl at key
  simpa using key

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.PikeVM.nexts_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PikeVM.nexts_spec

/-- A match starts no later than it ends. -/
theorem NFA.InputMatchH.start_le {nfa : NFA} {input : Input} {pid : PatternID} {s e : Nat}
    (h : nfa.InputMatchH input pid s e) : s ≤ e := by
  obtain ⟨_, _, h⟩ := h
  revert h
  cases input.anchored with
  | no => rintro ⟨m, hp, _⟩; exact NFA.Path.pos_le hp
  | yes => rintro ⟨_, m, hp, _⟩; exact NFA.Path.pos_le hp
  | pattern p => rintro ⟨_, _, sid, _, m, hp, _⟩; exact NFA.Path.pos_le hp

/-- Epsilon paths from a member of an epsilon-closed list stay in it. -/
theorem NFA.EpsReach.mem_of_closed {nfa : NFA} {hay : ByteArray} {hs pos : Nat} {T : List StateID}
    {a b : StateID} (h : nfa.EpsReach hay hs pos (fun _ => False) a b)
    (hc : nfa.EpsClosed hay hs pos T) (ha : a ∈ T) : b ∈ T := by
  induction h with
  | refl _ _ => exact ha
  | step a b c _ hab _ ih => exact ih (hc a ha b hab)

/-- Before the start closure: the covering of a thread list at `bound = pos` carries to
`bound = pos + 1` when no thread starts at `pos` (a recorded match, or an anchored search past its start). -/
theorem PikeVM.startClosure_covers_skip (self : PikeVM) (input : Input) (anch : Bool) (pos hmPid hmAt : Nat)
    (st : PikeVM.SearchState) (th : List (StateID × Nat)) (rs : Option Nat)
    (hinv : self.LoopInv input anch pos pos st hmPid hmAt th rs)
    (hno : hmPid ≠ 0 ∨ (anch = true ∧ pos ≠ input.start)) :
    self.nfa.Covers input anch pos (pos + 1) th rs := by
  intro s q hs1 hs2 hanch hp hu
  by_cases hlt : s < pos
  · exact (PikeVM.LoopInv.covers hinv) s q hs1 hlt hanch hp hu
  · have hspos : s = pos := by omega
    subst hspos
    rcases hno with hne | ⟨ha, hne⟩
    · rcases (PikeVM.LoopInv.record hinv) with ⟨h0, _⟩ | ⟨r, _, hrs, hm, hlt', _⟩
      · exact absurd h0 hne
      · right
        exact ⟨r, hrs, by have := hm.start_le; omega⟩
    · exact absurd (hanch ha) hne

theorem PikeVM.startClosure_spec (self : PikeVM) (input : Input) (anch : Bool) (pos n sps absent hmPid hmAt : Nat)
    (st : PikeVM.SearchState) (th : List (StateID × Nat)) (rs : Option Nat)
    (hwf : self.nfa.WF) (hsz : self.nfa.states.size ≤ StateID.LIMIT)
    (hinv : self.LoopInv input anch pos pos st hmPid hmAt th rs) :
    ∃ th', self.LoopInv input anch pos (pos + 1)
      (if (hmPid == 0 && (!anch || pos == input.start)) = true
        then (self.epsilonClosure input pos absent n sps st.swap self.nfa.startAnchored).swap else st)
      hmPid hmAt th' rs := by
  by_cases hc : (hmPid == 0 && (!anch || pos == input.start)) = true
  · rw [ite_eq_left hc]
    have hm0 : hmPid = 0 := by simpa using (Bool.and_eq_true_iff.mp hc).1
    have hrs : rs = none := by
      rcases (PikeVM.LoopInv.record hinv) with ⟨_, h⟩ | ⟨r, hne, _⟩
      · exact h
      · exact absurd hm0 hne
    have hset : st.swap.nextSet.Wf self.nfa.states.size := (PikeVM.LoopInv.wf_curr hinv)
    have hstk : st.swap.stack = #[] := by
      have h := PikeVM.LoopInv.stack_empty hinv
      exact h
    have hcur : members st.swap.nextSet = th.map (·.1) := (PikeVM.LoopInv.curr_eq hinv)
    obtain ⟨hw, hstk', hfr, new, hnew, hreach, _⟩ :=
      PikeVM.epsilonClosure_spec self input pos absent n sps st.swap self.nfa.startAnchored hwf hsz hset hstk
        hwf.anchored_lt
    obtain ⟨hcl, hsid⟩ := PikeVM.epsilonClosure_closed self input pos absent n sps st.swap
      self.nfa.startAnchored hwf hsz hset hstk hwf.anchored_lt
      (fun x hx y hxy => (PikeVM.LoopInv.closed hinv) x hx y hxy)
    have hthr := (PikeVM.LoopInv.threads hinv)
    refine ⟨th ++ new.map (·, pos), ?_⟩
    refine
      { pos_range := (PikeVM.LoopInv.pos_range hinv)
        wf_curr := hw
        wf_next := ?_
        next_empty := ?_
        stack_empty := hstk'
        curr_eq := ?_
        threads := ?_
        closed := hcl
        record := Or.inl ⟨hm0, hrs⟩
        covers := ?_
        accounted := (PikeVM.LoopInv.accounted hinv) }
    · show (self.epsilonClosure input pos absent n sps st.swap self.nfa.startAnchored).currSet.Wf _
      rw [hfr.1]; exact (PikeVM.LoopInv.wf_next hinv)
    · show (self.epsilonClosure input pos absent n sps st.swap self.nfa.startAnchored).currSet.len = 0
      rw [hfr.1]; exact (PikeVM.LoopInv.next_empty hinv)
    · show members (self.epsilonClosure input pos absent n sps st.swap self.nfa.startAnchored).nextSet = _
      rw [hnew, hcur]; simp [Function.comp_def]
    · refine ⟨?_, ?_⟩
      · rw [List.pairwise_append]
        refine ⟨hthr.1, ?_, ?_⟩
        · rw [List.pairwise_map]; exact List.pairwise_of_forall (fun _ _ => Nat.le_refl _)
        · intro a ha b hb
          obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
          exact (hthr.2 a ha).2.1
      · intro t ht
        rcases List.mem_append.mp ht with ht | ht
        · exact hthr.2 t ht
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ht
          exact ⟨(PikeVM.LoopInv.pos_range hinv).1, Nat.le_refl _, ((hreach y).mp hy).toPath⟩
    · intro s q hs1 hs2 hanch hp hu
      by_cases hlt : s < pos
      · rcases (PikeVM.LoopInv.covers hinv) s q hs1 hlt hanch hp hu with ⟨s', hs', hle⟩ | h
        · exact Or.inl ⟨s', List.mem_append_left _ hs', hle⟩
        · exact Or.inr h
      · have hsp : s = pos := by omega
        rw [hsp] at hp
        have hq : q ∈ members (self.epsilonClosure input pos absent n sps st.swap self.nfa.startAnchored).nextSet :=
          NFA.EpsReach.mem_of_closed hp.eps hcl hsid
        rw [hnew, hcur] at hq
        rcases List.mem_append.mp hq with hq | hq
        · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
          exact Or.inl ⟨t.2, List.mem_append_left _ ht, by have := (hthr.2 t ht).2.1; omega⟩
        · exact Or.inl ⟨pos, List.mem_append_right _ (List.mem_map.mpr ⟨q, hq, rfl⟩), by omega⟩
  · rw [ite_eq_right hc]
    have hno : hmPid ≠ 0 ∨ (anch = true ∧ pos ≠ input.start) := by
      by_cases h0 : hmPid = 0
      · right
        subst h0
        simp at hc
        exact hc
      · exact Or.inl h0
    exact ⟨th, { hinv with covers := PikeVM.startClosure_covers_skip self input anch pos hmPid hmAt st th rs hinv hno }⟩

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.PikeVM.startClosure_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms PikeVM.startClosure_spec

theorem PatternID.newUnchecked_asUsize (p : PatternID) : PatternID.newUnchecked p.asUsize = p := by
  obtain ⟨⟨a⟩⟩ := p
  simp [PatternID.newUnchecked, SmallIndex.newUnchecked, PatternID.asUsize, SmallIndex.asUsize]

/-- `find?` and `takeWhile` split a list at the same place: the part before the first hit, the hit, the rest. -/
theorem list_find_split {α : Type} (p : α → Bool) : ∀ l : List α,
    match l.find? p with
    | none => l.takeWhile (fun t => !p t) = l
    | some x => ∃ rest, l = l.takeWhile (fun t => !p t) ++ x :: rest ∧ p x = true := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    cases hp : p a with
    | true => simp [List.find?, List.takeWhile, hp]
    | false =>
      simp only [List.find?, List.takeWhile, hp, Bool.not_false]
      cases hf : l.find? p with
      | none => rw [hf] at ih; simp [ih]
      | some x =>
        rw [hf] at ih
        obtain ⟨rest, hr, hx⟩ := ih
        refine ⟨rest, ?_, hx⟩
        simp only [List.cons_append]
        congr 1

/-- On a sorted list, an element past the matching prefix starts no earlier than the first hit. -/
theorem list_find_sorted {p : StateID × Nat → Bool} {th : List (StateID × Nat)}
    (hord : th.Pairwise fun a b => a.2 ≤ b.2) :
    ∀ t ∈ th, t ∉ th.takeWhile (fun t => !p t) → ∃ x, th.find? p = some x ∧ x.2 ≤ t.2 := by
  intro t ht htn
  have hs := list_find_split p th
  cases hf : th.find? p with
  | none => rw [hf] at hs; rw [hs] at htn; exact absurd ht htn
  | some x =>
    rw [hf] at hs
    obtain ⟨rest, hr, hx⟩ := hs
    refine ⟨x, rfl, ?_⟩
    rw [hr] at hord ht
    rcases List.mem_append.mp ht with h | h
    · exact absurd h htn
    · rcases List.mem_cons.mp h with rfl | h
      · exact Nat.le_refl _
      · exact (List.pairwise_cons.mp (List.pairwise_append.mp hord).2.1).1 t h

theorem list_mem_takeWhile {α : Type} (p : α → Bool) : ∀ (l : List α) (x : α), x ∈ l.takeWhile p → p x = true := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    intro x hx
    cases hp : p a with
    | false => simp [List.takeWhile, hp] at hx
    | true =>
      simp only [List.takeWhile, hp, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hp
      · exact ih x hx

/-- A path that ends one position after `s ≤ pos` ends with a byte move from `pos`. -/
theorem NFA.Path.byte_split {nfa : NFA} {hay : ByteArray} {hs : Nat} {a q : StateID} {s pos : Nat}
    (h : NFA.Path nfa hay hs (a, s) (q, pos + 1)) (hsp : s ≤ pos) :
    ∃ q0 t, NFA.Path nfa hay hs (a, s) (q0, pos) ∧ NFA.Step nfa hay hs (q0, pos) (t, pos + 1) ∧
      nfa.EpsReach hay hs (pos + 1) (fun _ => False) t q := by
  obtain ⟨q1, h1, h2⟩ := NFA.Path.split_at h hsp (Nat.le_succ pos)
  obtain ⟨q0, t, h3, h4, h5⟩ := NFA.Path.last_byte h2
  exact ⟨q0, t, h1.trans h3, h4, h5⟩

/-- A state that can still reach a match one position on can reach it from the state a byte move left. -/
theorem NFA.Useful.of_step {nfa : NFA} {input : Input} {q q0 t : StateID} {pos : Nat}
    (hu : nfa.Useful input q (pos + 1))
    (hst : NFA.Step nfa input.haystack input.haystackStart (q0, pos) (t, pos + 1))
    (he : nfa.EpsReach input.haystack input.haystackStart (pos + 1) (fun _ => False) t q) :
    nfa.Useful input q0 pos := by
  obtain ⟨pid, e, hle, m, hp, hm⟩ := hu
  exact ⟨pid, e, hle, m, NFA.Path.step _ _ _ hst (he.toPath.trans hp), hm⟩

/-- `covers` after a round: the byte moves of the threads before the first match state are covered by
`nexts`' lemma, and a thread past it, or a recorded match, is covered by the new record. -/
theorem NFA.round_covers (nfa : NFA) (input : Input) (anch : Bool) (pos : Nat)
    (th th' : List (StateID × Nat)) (rs rs' : Option Nat)
    (hcov : nfa.Covers input anch pos (pos + 1) th rs)
    (hcovN : ∀ t ∈ th.takeWhile (fun t => !nfa.isMatchState t.1), ∀ y x,
      NFA.Step nfa input.haystack input.haystackStart (t.1, pos) (y, pos + 1) →
      nfa.EpsReach input.haystack input.haystackStart (pos + 1) (fun _ => False) y x →
      ∃ s', (x, s') ∈ th' ∧ s' ≤ t.2)
    (hR1 : ∀ r, rs = some r → ∃ r', rs' = some r' ∧ r' ≤ r)
    (hR3 : ∀ t ∈ th, t ∉ th.takeWhile (fun t => !nfa.isMatchState t.1) → ∃ r', rs' = some r' ∧ r' ≤ t.2) :
    nfa.Covers input anch (pos + 1) (pos + 1) th' rs' := by
  intro s q hs1 hs2 hanch hp hu
  obtain ⟨q0, t, hp0, hst, hee⟩ := NFA.Path.byte_split hp (by omega)
  have hu0 := NFA.Useful.of_step hu hst hee
  rcases hcov s q0 hs1 hs2 hanch hp0 hu0 with ⟨s'', hmem, hle⟩ | ⟨r, hr, hrs⟩
  · by_cases hin : (q0, s'') ∈ th.takeWhile (fun t => !nfa.isMatchState t.1)
    · obtain ⟨s', hs', hle'⟩ := hcovN _ hin t q hst hee
      exact Or.inl ⟨s', hs', Nat.le_trans hle' hle⟩
    · obtain ⟨r', hr', hle'⟩ := hR3 _ hmem hin
      exact Or.inr ⟨r', hr', Nat.le_trans hle' hle⟩
  · obtain ⟨r', hr', hle'⟩ := hR1 r hr
    exact Or.inr ⟨r', hr', Nat.le_trans hle' hrs⟩

/-- A match that ends at `pos` starts no earlier than the new record. -/
theorem NFA.round_end (nfa : NFA) (input : Input) (anch : Bool) (pos : Nat)
    (th : List (StateID × Nat)) (rs rs' : Option Nat) (hv : input.ValidH)
    (hno : input.anchored = .no) (hsa : nfa.StartsAnchored) (hanch : anch = nfa.isAlwaysStartAnchored)
    (hcov : nfa.Covers input anch pos (pos + 1) th rs)
    (hR1 : ∀ r, rs = some r → ∃ r', rs' = some r' ∧ r' ≤ r)
    (hR3 : ∀ t ∈ th, t ∉ th.takeWhile (fun t => !nfa.isMatchState t.1) → ∃ r', rs' = some r' ∧ r' ≤ t.2)
    {pid : PatternID} {s : Nat} (hm : nfa.InputMatchH input pid s pos) :
    ∃ r', rs' = some r' ∧ r' ≤ s := by
  have hsle : s ≤ pos := hm.start_le
  obtain ⟨hs1, hend, hacc⟩ := hm
  rw [hno] at hacc
  obtain ⟨m, hpath, hstate⟩ := hacc
  have hanch' : anch = true → s = input.start := by
    intro ha
    rw [ha] at hanch
    have h1 : nfa.startAnchored = nfa.startUnanchored := StateID.beq_iff.mp hanch.symm
    have h2 := hsa h1 input.haystack input.haystackStart s pos pid ⟨m, hpath, hstate⟩
    have h3 := hv.hs_le
    omega
  have hu : nfa.Useful input m pos := ⟨pid, pos, hend, m, NFA.Path.refl _, hstate⟩
  rcases hcov s m hs1 (by omega) hanch' hpath hu with ⟨s'', hmem, hle⟩ | ⟨r, hr, hrs⟩
  · have hnot : (m, s'') ∉ th.takeWhile (fun t => !nfa.isMatchState t.1) := by
      intro hin
      have := list_mem_takeWhile _ _ _ hin
      simp [NFA.isMatchState, hstate] at this
    obtain ⟨r', hr', hle'⟩ := hR3 _ hmem hnot
    exact ⟨r', hr', Nat.le_trans hle' hle⟩
  · obtain ⟨r', hr', hle'⟩ := hR1 r hr
    exact ⟨r', hr', Nat.le_trans hle' hrs⟩

/-- On a sorted list, the part before the first hit starts no later than the hit. -/
theorem list_sorted_before {p : StateID × Nat → Bool} {th : List (StateID × Nat)}
    (hord : th.Pairwise fun a b => a.2 ≤ b.2) {x : StateID × Nat} (hf : th.find? p = some x) :
    ∀ t ∈ th.takeWhile (fun t => !p t), t.2 ≤ x.2 := by
  have hs := list_find_split p th
  rw [hf] at hs
  obtain ⟨rest, hr, _⟩ := hs
  intro t ht
  rw [hr] at hord
  exact (List.pairwise_append.mp hord).2.2 t ht x (List.mem_cons_self)

/-- One round of `searchLoop` keeps `LoopInv`: `nexts` (`nexts_spec`), the record, the swap and the clear.
After lean-regex's VM/Search/Lemmas.lean (`correctness/RegexCorrectness/VM/Search/Lemmas.lean`: the loop's step);
the recorded start `rs` is new here. -/
theorem PikeVM.round_spec (self : PikeVM) (input : Input) (anch : Bool) (pos n sps hmPid hmAt : Nat)
    (st : PikeVM.SearchState) (th : List (StateID × Nat)) (rs : Option Nat)
    (hwf : self.nfa.WF) (hsz : self.nfa.states.size ≤ StateID.LIMIT) (hv : input.ValidH)
    (hno : input.anchored = .no) (hsa : self.nfa.StartsAnchored) (hanch : anch = self.nfa.isAlwaysStartAnchored)
    (hkind : self.config.getMatchKind = .leftmostFirst) (hpos : pos ≤ input.end)
    (hinv : self.LoopInv input anch pos (pos + 1) st hmPid hmAt th rs) :
    ∃ th' rs', self.LoopInv input anch (pos + 1) (pos + 1)
      { (self.nexts input pos n sps st).swap with
        nextSet := (self.nexts input pos n sps st).swap.nextSet.clear }
      (if (self.nexts input pos n sps st).matched != 0 then (self.nexts input pos n sps st).matched else hmPid)
      (if (self.nexts input pos n sps st).matched != 0 then pos else hmAt) th' rs' := by
  have hth := PikeVM.LoopInv.threads hinv
  have hrange := PikeVM.LoopInv.pos_range hinv
  obtain ⟨hw, hstk, hcs, hct, hnt, hmatch, th', hmem, hord', hpaths, hcovN, hcl⟩ :=
    PikeVM.nexts_spec self input pos n sps st th hwf hsz hkind (PikeVM.LoopInv.wf_curr hinv)
      (PikeVM.LoopInv.wf_next hinv) (PikeVM.LoopInv.next_empty hinv) (PikeVM.LoopInv.stack_empty hinv)
      (PikeVM.LoopInv.curr_eq hinv) hth.1
  generalize self.nexts input pos n sps st = N at hw hstk hcs hct hnt hmatch hmem hpaths hcovN hcl ⊢
  have hsub : ∀ t ∈ th.takeWhile (fun t => !self.nfa.isMatchState t.1), t ∈ th :=
    fun t ht => List.takeWhile_subset _ ht
  have hth' : self.nfa.Threads input (pos + 1) th' := by
    refine ⟨hord', fun t' ht' => ?_⟩
    obtain ⟨t, ht, h2, hp⟩ := hpaths t' ht'
    have h1 := hth.2 t (hsub t ht)
    rw [← h2]
    exact ⟨h1.1, Nat.le_succ_of_le h1.2.1, NFA.Path.trans h1.2.2 hp⟩
  have main : ∀ (rs' : Option Nat) (hmPid' hmAt' : Nat),
      (∀ r, rs = some r → ∃ r', rs' = some r' ∧ r' ≤ r) →
      (∀ t ∈ th, t ∉ th.takeWhile (fun t => !self.nfa.isMatchState t.1) → ∃ r', rs' = some r' ∧ r' ≤ t.2) →
      ((hmPid' = 0 ∧ rs' = none) ∨ ∃ r, hmPid' ≠ 0 ∧ rs' = some r ∧
        self.nfa.InputMatchH input (PatternID.newUnchecked (hmPid' - 1)) r hmAt' ∧ hmAt' < pos + 1 ∧
          ∀ t ∈ th', t.2 ≤ r) →
      self.LoopInv input anch (pos + 1) (pos + 1)
        { N.swap with nextSet := N.swap.nextSet.clear } hmPid' hmAt' th' rs' := by
    intro rs' hmPid' hmAt' hR1 hR3 hrec
    refine
      { pos_range := ⟨Nat.le_succ_of_le hrange.1, Nat.succ_le_succ hpos⟩
        wf_curr := hw
        wf_next := ?_
        next_empty := rfl
        stack_empty := hstk
        curr_eq := hmem
        threads := hth'
        closed := hcl
        record := hrec
        covers := NFA.round_covers self.nfa input anch pos th th' rs rs' (PikeVM.LoopInv.covers hinv) hcovN hR1 hR3
        accounted := ?_ }
    · show (N.currSet.clear).Wf _
      rw [hcs]
      exact (Util.SparseSet.clear_wf (PikeVM.LoopInv.wf_curr hinv)).1
    · intro pid s e hm he
      by_cases hlt : e < pos
      · obtain ⟨r, hr, hle⟩ := (PikeVM.LoopInv.accounted hinv) pid s e hm hlt
        obtain ⟨r', hr', hle'⟩ := hR1 r hr
        exact ⟨r', hr', Nat.le_trans hle' hle⟩
      · have hep : e = pos := by omega
        subst hep
        exact NFA.round_end self.nfa input anch e th rs rs' hv hno hsa hanch (PikeVM.LoopInv.covers hinv) hR1 hR3 hm
  rcases hfind : th.find? (fun t => self.nfa.isMatchState t.1) with _ | ⟨m, sm⟩
  · rw [hfind] at hmatch
    have hmat : N.matched = 0 := hmatch
    have hsp := list_find_split (fun t : StateID × Nat => self.nfa.isMatchState t.1) th
    rw [hfind] at hsp
    refine ⟨th', rs, main rs _ _ (fun r hr => ⟨r, hr, Nat.le_refl _⟩) ?_ ?_⟩
    · intro t ht htn
      rw [hsp] at htn
      exact absurd ht htn
    · have e1 : (if N.matched != 0 then N.matched else hmPid) = hmPid := by simp [hmat]
      have e2 : (if N.matched != 0 then pos else hmAt) = hmAt := by simp [hmat]
      rw [e1, e2]
      rcases PikeVM.LoopInv.record hinv with ⟨h0, h1⟩ | ⟨r, hne, hrs, hm, hlt, hle⟩
      · exact Or.inl ⟨h0, h1⟩
      · refine Or.inr ⟨r, hne, hrs, hm, Nat.lt_succ_of_lt hlt, fun t ht => ?_⟩
        obtain ⟨t0, ht0, h2, _⟩ := hpaths t ht
        rw [← h2]
        exact hle t0 (hsub t0 ht0)
  · rw [hfind] at hmatch
    obtain ⟨pid, hst, hpid⟩ := hmatch
    have hmat : N.matched = pid.asUsize + 1 := hpid
    have hmth : (m, sm) ∈ th := List.mem_of_find?_eq_some hfind
    refine ⟨th', some sm, main (some sm) _ _ ?_ ?_ ?_⟩
    · intro r hr
      rcases PikeVM.LoopInv.record hinv with ⟨_, h1⟩ | ⟨r0, _, hrs, _, _, hle⟩
      · rw [h1] at hr; cases hr
      · rw [hrs] at hr
        cases hr
        exact ⟨sm, rfl, hle _ hmth⟩
    · intro t ht htn
      obtain ⟨x, hx, hle⟩ := list_find_sorted hth.1 t ht htn
      rw [hfind] at hx
      cases hx
      exact ⟨sm, rfl, hle⟩
    · have e1 : (if N.matched != 0 then N.matched else hmPid) = pid.asUsize + 1 := by simp [hmat]
      have e2 : (if N.matched != 0 then pos else hmAt) = pos := by simp [hmat]
      rw [e1, e2]
      refine Or.inr ⟨sm, Nat.succ_ne_zero _, rfl, ?_, Nat.lt_succ_self _, fun t ht => ?_⟩
      · have h1 := hth.2 _ hmth
        have hp : PatternID.newUnchecked (pid.asUsize + 1 - 1) = pid := by
          rw [Nat.add_sub_cancel]; exact PatternID.newUnchecked_asUsize pid
        rw [hp]
        refine ⟨h1.1, hpos, ?_⟩
        rw [hno]
        exact ⟨m, h1.2.2, hst⟩
      · obtain ⟨t0, ht0, h2, _⟩ := hpaths t ht
        rw [← h2]
        exact list_sorted_before hth.1 hfind t0 ht0

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.PikeVM.round_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PikeVM.round_spec

/-- What `searchLoop_spec` says of a result: `HalfSpecH` without `earliest`, and with it, that there is a
result exactly when a match exists. -/
def NFA.SearchRes (nfa : NFA) (input : Input) (r : Option HalfMatch) : Prop :=
  (input.earliest = false → nfa.HalfSpecH input r) ∧
    (input.earliest = true → (r.isSome = true ↔ ∃ pid s e, nfa.InputMatchH input pid s e))

/-- The exits of `searchLoop` that return the record: if every match starts at or after the recorded
match's start, the record is the answer. -/
theorem NFA.searchRes_done (nfa : NFA) (input : Input) (hmPid hmAt : Nat) (rs : Option Nat)
    (hrec : (hmPid = 0 ∧ rs = none) ∨ ∃ r, hmPid ≠ 0 ∧ rs = some r ∧
      nfa.InputMatchH input (PatternID.newUnchecked (hmPid - 1)) r hmAt)
    (hacc : ∀ pid s e, nfa.InputMatchH input pid s e → ∃ r, rs = some r ∧ r ≤ s) :
    nfa.SearchRes input
      (if (hmPid == 0) = true then none
        else some (HalfMatch.new (PatternID.newUnchecked (hmPid - 1)) hmAt)) := by
  rcases hrec with ⟨h0, hr⟩ | ⟨r, hne, hr, hm⟩
  · subst h0; subst hr
    have hno : ∀ pid s e, ¬ nfa.InputMatchH input pid s e := by
      intro pid s e h
      obtain ⟨r, hr, _⟩ := hacc pid s e h
      cases hr
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · simpa [NFA.HalfSpecH] using hno
    · simp only [beq_self_eq_true, ite_true, Option.isSome_none, Bool.false_eq_true, false_iff]
      rintro ⟨pid, s, e, h⟩
      exact hno pid s e h
  · have hb : (hmPid == 0) = false := by simpa using hne
    simp only [hb, Bool.false_eq_true, ite_false]
    refine ⟨fun _ => ⟨r, hm, fun pid s' e' h => ?_⟩, fun _ => ?_⟩
    · obtain ⟨r', hr', hle⟩ := hacc pid s' e' h
      rw [hr] at hr'
      cases hr'
      exact hle
    · simp only [Option.isSome_some, true_iff]
      exact ⟨_, r, hmAt, hm⟩

/-- A match of an always-anchored search starts at `input.start`. -/
theorem NFA.anch_start {nfa : NFA} {input : Input} (hv : input.ValidH) (hno : input.anchored = .no)
    (hsa : nfa.StartsAnchored) {anch : Bool} (hanch : anch = nfa.isAlwaysStartAnchored)
    {pid : PatternID} {s e : Nat} (hm : nfa.InputMatchH input pid s e) : anch = true → s = input.start := by
  intro ha
  obtain ⟨_, _, hacc⟩ := hm
  rw [hno] at hacc
  rw [ha] at hanch
  have h1 : nfa.startAnchored = nfa.startUnanchored := StateID.beq_iff.mp hanch.symm
  have h2 := hsa h1 input.haystack input.haystackStart s e pid hacc
  have h3 := hv.hs_le
  omega

/-- With no thread alive, a match that starts before `pos` and ends at or after it was recorded. -/
theorem PikeVM.LoopInv.straddle {self : PikeVM} {input : Input} {anch : Bool} {pos : Nat}
    {st : PikeVM.SearchState} {hmPid hmAt : Nat} {rs : Option Nat}
    (hinv : self.LoopInv input anch pos pos st hmPid hmAt [] rs) (hv : input.ValidH)
    (hno : input.anchored = .no) (hsa : self.nfa.StartsAnchored)
    (hanch : anch = self.nfa.isAlwaysStartAnchored)
    {pid : PatternID} {s e : Nat} (hm : self.nfa.InputMatchH input pid s e) (hs : s < pos) (he : pos ≤ e) :
    ∃ r, rs = some r ∧ r ≤ s := by
  have hanch' := NFA.anch_start hv hno hsa hanch hm
  obtain ⟨hs1, hend, hacc⟩ := hm
  rw [hno] at hacc
  obtain ⟨m, hpath, hstate⟩ := hacc
  obtain ⟨q, p1, p2⟩ := NFA.Path.split_at hpath (Nat.le_of_lt hs) he
  have hu : self.nfa.Useful input q pos := ⟨pid, e, hend, m, p2, hstate⟩
  rcases (PikeVM.LoopInv.covers hinv) s q hs1 hs hanch' p1 hu with ⟨s', hmem, _⟩ | h
  · simp at hmem
  · exact h

/-- With no thread alive, if every match that starts at or after `pos` is accounted for, all are. -/
theorem PikeVM.LoopInv.acc_of_empty {self : PikeVM} {input : Input} {anch : Bool} {pos : Nat}
    {st : PikeVM.SearchState} {hmPid hmAt : Nat} {rs : Option Nat}
    (hinv : self.LoopInv input anch pos pos st hmPid hmAt [] rs) (hv : input.ValidH)
    (hno : input.anchored = .no) (hsa : self.nfa.StartsAnchored)
    (hanch : anch = self.nfa.isAlwaysStartAnchored)
    (hs : ∀ pid s e, self.nfa.InputMatchH input pid s e → pos ≤ s → ∃ r, rs = some r ∧ r ≤ s) :
    ∀ pid s e, self.nfa.InputMatchH input pid s e → ∃ r, rs = some r ∧ r ≤ s := by
  intro pid s e hm
  by_cases h1 : pos ≤ s
  · exact hs pid s e hm h1
  · by_cases h2 : e < pos
    · exact (PikeVM.LoopInv.accounted hinv) pid s e hm h2
    · exact hinv.straddle hv hno hsa hanch hm (by omega) (by omega)

/-- With no thread alive, `curr` is empty: the thread list is. -/
theorem PikeVM.LoopInv.th_nil {self : PikeVM} {input : Input} {anch : Bool} {pos bound : Nat}
    {st : PikeVM.SearchState} {hmPid hmAt : Nat} {th : List (StateID × Nat)} {rs : Option Nat}
    (hinv : self.LoopInv input anch pos bound st hmPid hmAt th rs) (he : st.currIsEmpty = true) :
    th = [] := by
  have h1 : st.currSet.len = 0 := by
    have : (st.currSet.isEmpty) = true := he
    simpa [Util.SparseSet.isEmpty] using this
  have h2 := PikeVM.LoopInv.curr_eq hinv
  have h3 : members st.currSet = [] := by simp [members, h1]
  rw [h3] at h2
  exact (List.map_eq_nil_iff.mp h2.symm)

/-- A prefilter jump over a position range that holds no start, with no thread alive, keeps `LoopInv`. -/
theorem PikeVM.LoopInv.jump {self : PikeVM} {input : Input} {anch : Bool} {pos pos' : Nat}
    {st : PikeVM.SearchState} {hmPid hmAt : Nat} {th : List (StateID × Nat)} {rs : Option Nat}
    (hinv : self.LoopInv input anch pos pos st hmPid hmAt th rs) (hv : input.ValidH)
    (hno : input.anchored = .no) (hsa : self.nfa.StartsAnchored)
    (hanch : anch = self.nfa.isAlwaysStartAnchored)
    (h1 : pos ≤ pos') (h2 : pos' ≤ input.end + 1) (hmt : pos < pos' → st.currIsEmpty = true)
    (hns : ∀ p, pos ≤ p → p < pos' → ¬ self.nfa.StartsH input p) :
    ∃ th', self.LoopInv input anch pos' pos' st hmPid hmAt th' rs := by
  by_cases hp : pos' = pos
  · subst hp; exact ⟨th, hinv⟩
  · have hth := hinv.th_nil (hmt (by omega))
    subst hth
    have hlt : pos < pos' := by omega
    have hrange := PikeVM.LoopInv.pos_range hinv
    have hcur := PikeVM.LoopInv.curr_eq hinv
    refine ⟨[], ?_⟩
    refine
      { pos_range := ⟨by omega, h2⟩
        wf_curr := PikeVM.LoopInv.wf_curr hinv
        wf_next := PikeVM.LoopInv.wf_next hinv
        next_empty := PikeVM.LoopInv.next_empty hinv
        stack_empty := PikeVM.LoopInv.stack_empty hinv
        curr_eq := hcur
        threads := ⟨List.Pairwise.nil, fun t ht => by simp at ht⟩
        closed := ?_
        record := ?_
        covers := ?_
        accounted := ?_ }
    · intro x hx
      simp [hcur] at hx
    · rcases PikeVM.LoopInv.record hinv with h | ⟨r, hne, hrs, hm, hlt', _⟩
      · exact Or.inl h
      · exact Or.inr ⟨r, hne, hrs, hm, by omega, fun t ht => by simp at ht⟩
    · intro s q hs1 hs2 ha hp' hu
      by_cases hsp : s < pos
      · obtain ⟨pid, e, he, m, hp2, hst⟩ := hu
        obtain ⟨q0, p1, p2⟩ := NFA.Path.split_at hp' (Nat.le_of_lt hsp) (Nat.le_of_lt hlt)
        have hu0 : self.nfa.Useful input q0 pos := ⟨pid, e, he, m, p2.trans hp2, hst⟩
        rcases (PikeVM.LoopInv.covers hinv) s q0 hs1 hsp ha p1 hu0 with ⟨s', hmem, _⟩ | h
        · simp at hmem
        · exact Or.inr h
      · exfalso
        obtain ⟨pid, e, he, m, hp2, hst⟩ := hu
        refine hns s (by omega) hs2 ⟨pid, e, hs1, he, ?_⟩
        rw [hno]
        exact ⟨m, hp'.trans hp2, hst⟩
    · intro pid s e hm he
      by_cases hs : s < pos
      · by_cases he' : e < pos
        · exact (PikeVM.LoopInv.accounted hinv) pid s e hm he'
        · exact hinv.straddle hv hno hsa hanch hm hs (by omega)
      · exfalso
        have hse := hm.start_le
        exact hns s (by omega) (by omega) ⟨pid, e, hm⟩

/-- The position a round runs at after the prefilter's jump, from the loop's `pos`: the prefilter's next
candidate when no thread is alive. -/
theorem PikeVM.searchLoop.jump_facts (self : PikeVM) (input : Input) (pre : Option Util.Prefilter)
    (st : PikeVM.SearchState) (pos : Nat) (hpos : input.start ≤ pos) (hle : pos ≤ input.end)
    (hpre : ∀ p, pre = some p → PrefilterSkipsH p input (self.nfa.StartsH input)) (pos' : Nat)
    (h : PikeVM.searchLoop.match_3 (fun _ => Nat) pre
      (fun pre => if st.currIsEmpty = true then
        PikeVM.searchLoop.match_1 (fun _ => Nat) (pre.find input.haystack { start := pos, «end» := input.end })
          (fun sp => sp.start) (fun _ => input.end + 1)
        else pos) (fun _ => pos) = pos') :
    pos ≤ pos' ∧ (pos < pos' → st.currIsEmpty = true) ∧
      ∀ p, pos ≤ p → p < pos' → ¬ self.nfa.StartsH input p := by
  rcases pre with _ | p
  · have h' : pos = pos' := h
    subst h'
    exact ⟨Nat.le_refl _, fun h => absurd h (Nat.lt_irrefl _), fun p h1 h2 => absurd h2 (by omega)⟩
  · by_cases hc : st.currIsEmpty = true
    · simp only [hc, ite_true] at h
      have hsk := hpre p rfl pos hpos hle
      rcases hf : p.find input.haystack { start := pos, «end» := input.end } with _ | sp
      · rw [hf] at h hsk
        simp only at h hsk
        subst h
        refine ⟨by omega, fun _ => hc, fun q h1 _ => hsk q h1⟩
      · rw [hf] at h hsk
        simp only at h hsk
        subst h
        exact ⟨hsk.1, fun _ => hc, hsk.2⟩
    · simp only [hc, ite_false, Bool.false_eq_true] at h
      subst h
      exact ⟨Nat.le_refl _, fun h => absurd h (Nat.lt_irrefl _), fun p h1 h2 => absurd h2 (by omega)⟩

/-- The prefilter's jump goes forward (`hmono`), or the position is already past the end. -/
theorem PikeVM.searchLoop.jump_ge (input : Input) (pre : Option Util.Prefilter)
    (st : PikeVM.SearchState) (pos : Nat) (hle : pos ≤ input.end)
    (hmono : ∀ p, pre = some p → ∀ hay span sp, p.find hay span = some sp → span.start ≤ sp.start)
    (pos' : Nat)
    (h : PikeVM.searchLoop.match_3 (fun _ => Nat) pre
      (fun pre => if st.currIsEmpty = true then
        PikeVM.searchLoop.match_1 (fun _ => Nat) (pre.find input.haystack { start := pos, «end» := input.end })
          (fun sp => sp.start) (fun _ => input.end + 1)
        else pos) (fun _ => pos) = pos') :
    pos ≤ pos' := by
  rcases pre with _ | p
  · have h' : pos = pos' := h
    omega
  · by_cases hc : st.currIsEmpty = true
    · simp only [hc, ite_true] at h
      rcases hf : p.find input.haystack { start := pos, «end» := input.end } with _ | sp
      · rw [hf] at h
        simp only at h
        omega
      · rw [hf] at h
        simp only at h
        have : pos ≤ sp.start := hmono p rfl _ _ _ hf
        omega
    · simp only [hc, ite_false, Bool.false_eq_true] at h
      omega

/-- The sets after the start closure of a round: both valid, `next` empty, the stack empty. -/
theorem PikeVM.searchLoop.start_wf (self : PikeVM) (input : Input) (pos n sps absent : Nat)
    (st : PikeVM.SearchState) (startId : StateID) (c : Bool) (hwf : self.nfa.WF)
    (hsz : self.nfa.states.size ≤ StateID.LIMIT) (hstart : startId.asUsize < self.nfa.states.size)
    (hc : st.currSet.Wf self.nfa.states.size) (hn : st.nextSet.Wf self.nfa.states.size)
    (hn0 : st.nextSet.len = 0) (hstk : st.stack = #[]) :
    (if c = true then (self.epsilonClosure input pos absent n sps st.swap startId).swap else st).currSet.Wf
        self.nfa.states.size ∧
      (if c = true then (self.epsilonClosure input pos absent n sps st.swap startId).swap else st).nextSet.Wf
        self.nfa.states.size ∧
      (if c = true then (self.epsilonClosure input pos absent n sps st.swap startId).swap else st).nextSet.len = 0 ∧
      (if c = true then (self.epsilonClosure input pos absent n sps st.swap startId).swap else st).stack = #[] := by
  by_cases hcb : c = true
  · simp only [hcb, ite_true]
    obtain ⟨hw, hstk', hfr, _⟩ :=
      PikeVM.epsilonClosure_spec self input pos absent n sps st.swap startId hwf hsz hc hstk hstart
    refine ⟨hw, ?_, ?_, hstk'⟩
    · show (self.epsilonClosure input pos absent n sps st.swap startId).currSet.Wf _
      rw [hfr.1]; exact hn
    · show (self.epsilonClosure input pos absent n sps st.swap startId).currSet.len = 0
      rw [hfr.1]; exact hn0
  · simp only [hcb, ite_false, Bool.false_eq_true]
    exact ⟨hc, hn, hn0, hstk⟩


/-- `searchLoop` meets `HalfSpecH`: induction on `input.end + 1 - pos` from `LoopInv`, a round at a time
(`PikeVM.LoopInv.jump` for the prefilter's skip, `startClosure_spec`, `round_spec`); the exits are accounted by
`NFA.searchRes_done`. With `earliest`, the result is a match exactly when one exists; the leftmost start is
new here.
After lean-regex's VM/Search/Lemmas.lean (correctness/RegexCorrectness/VM/Search/Lemmas.lean: the loop's invariant).
After lean-regex's VM/Search/Basic.lean (correctness/RegexCorrectness/VM/Search/Basic.lean: the search's statement). -/
theorem PikeVM.searchLoop_spec (self : PikeVM) (input : Input) (anch : Bool) (pre : Option Util.Prefilter)
    (n sps absent : Nat) (hwf : self.nfa.WF) (hsz : self.nfa.states.size ≤ StateID.LIMIT) (hv : input.ValidH)
    (hno : input.anchored = .no) (hsa : self.nfa.StartsAnchored) (hanch : anch = self.nfa.isAlwaysStartAnchored)
    (hkind : self.config.getMatchKind = .leftmostFirst)
    (hpre : ∀ p, pre = some p → anch = false ∧ PrefilterSkipsH p input (self.nfa.StartsH input)) :
    ∀ (m pos hmPid hmAt : Nat) (st : PikeVM.SearchState) (th : List (StateID × Nat)) (rs : Option Nat),
      input.end + 1 - pos = m → self.LoopInv input anch pos pos st hmPid hmAt th rs →
      (input.earliest = false →
        self.nfa.HalfSpecH input
          (self.searchLoop input anch false pre self.nfa.startAnchored n sps absent pos hmPid hmAt st).1) ∧
      (input.earliest = true →
        ((self.searchLoop input anch false pre self.nfa.startAnchored n sps absent pos hmPid hmAt st).1.isSome = true ↔
          ∃ pid s e, self.nfa.InputMatchH input pid s e)) := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
  intro pos hmPid hmAt st th rs hm hinv
  show self.nfa.SearchRes input _
  rw [PikeVM.searchLoop.eq_def]
  dsimp only
  have hrange := PikeVM.LoopInv.pos_range hinv
  have hrec0 := PikeVM.LoopInv.record hinv
  have hrec : (hmPid = 0 ∧ rs = none) ∨ ∃ r, hmPid ≠ 0 ∧ rs = some r ∧
      self.nfa.InputMatchH input (PatternID.newUnchecked (hmPid - 1)) r hmAt := by
    rcases hrec0 with h | ⟨r, h1, h2, h3, _⟩
    · exact Or.inl h
    · exact Or.inr ⟨r, h1, h2, h3⟩
  by_cases h1 : pos > input.end
  · rw [ite_eq_left h1]
    exact NFA.searchRes_done self.nfa input hmPid hmAt rs hrec
      (fun pid s e hm => (PikeVM.LoopInv.accounted hinv) pid s e hm (by have := hm.2.1; omega))
  · rw [ite_eq_right h1]
    by_cases h2 : (st.currIsEmpty && (hmPid != 0 && !false || anch && decide (pos > input.start))) = true
    · rw [ite_eq_left h2]
      have h2' : st.currIsEmpty = true ∧ (hmPid ≠ 0 ∨ (anch = true ∧ input.start < pos)) := by
        simpa using h2
      have hth := hinv.th_nil h2'.1
      subst hth
      refine NFA.searchRes_done self.nfa input hmPid hmAt rs hrec (hinv.acc_of_empty hv hno hsa hanch ?_)
      intro pid s e hm hs
      rcases h2'.2 with hne | ⟨ha, hlt⟩
      · rcases hrec0 with ⟨h0, _⟩ | ⟨r, _, hr, hmr, hlt', _⟩
        · exact absurd h0 hne
        · exact ⟨r, hr, by have := hmr.start_le; omega⟩
      · have := NFA.anch_start hv hno hsa hanch hm ha
        omega
    · rw [ite_eq_right h2]
      generalize hp' : PikeVM.searchLoop.match_3 (fun _ => Nat) pre
        (fun pre => if st.currIsEmpty = true then
          PikeVM.searchLoop.match_1 (fun _ => Nat) (pre.find input.haystack { start := pos, «end» := input.end })
            (fun sp => sp.start) (fun _ => input.end + 1)
          else pos) (fun _ => pos) = pos'
      have hjf := PikeVM.searchLoop.jump_facts self input pre st pos hrange.1 (by omega)
        (fun p hp => (hpre p hp).2) pos' hp'
      by_cases h3 : pos' > input.end
      · rw [ite_eq_left h3]
        have hth := hinv.th_nil (hjf.2.1 (by omega))
        subst hth
        refine NFA.searchRes_done self.nfa input hmPid hmAt rs hrec (hinv.acc_of_empty hv hno hsa hanch ?_)
        intro pid s e hm hs
        exfalso
        have := hm.2.1
        have := hm.start_le
        exact hjf.2.2 s hs (by omega) ⟨pid, e, hm⟩
      · rw [ite_eq_right h3]
        obtain ⟨th0, hinv0⟩ := hinv.jump hv hno hsa hanch hjf.1 (by omega) hjf.2.1 hjf.2.2
        have hle : pos' ≤ input.end := by omega
        obtain ⟨th1, hinv1⟩ := PikeVM.startClosure_spec self input anch pos' n sps absent hmPid hmAt st th0 rs
          hwf hsz hinv0
        simp only [Bool.or_false]
        generalize (if (hmPid == 0 && (!anch || pos' == input.start)) = true
          then (self.epsilonClosure input pos' absent n sps st.swap self.nfa.startAnchored).swap else st) = S at hinv1 ⊢
        obtain ⟨th2, rs2, hinv2⟩ := PikeVM.round_spec self input anch pos' n sps hmPid hmAt S th1 rs
          hwf hsz hv hno hsa hanch hkind hle hinv1
        generalize self.nexts input pos' n sps S = N at hinv2 ⊢
        generalize (if (N.matched != 0) = true then N.matched else hmPid) = hmPid' at hinv2 ⊢
        generalize (if (N.matched != 0) = true then pos' else hmAt) = hmAt' at hinv2 ⊢
        by_cases he : (input.getEarliest && hmPid' != 0) = true
        · rw [ite_eq_left he]
          dsimp only
          have he' := Bool.and_eq_true_iff.mp he
          have hne : hmPid' ≠ 0 := by simpa using he'.2
          refine ⟨fun h => ?_, fun _ => ?_⟩
          · have h' : input.getEarliest = false := h
            rw [h'] at he'
            exact absurd he'.1 (by simp)
          · simp only [Option.isSome_some, true_iff]
            rcases PikeVM.LoopInv.record hinv2 with ⟨h0, _⟩ | ⟨r, _, _, hmr, _⟩
            · exact absurd h0 hne
            · exact ⟨_, r, hmAt', hmr⟩
        · rw [ite_eq_right he]
          exact ih (input.end + 1 - (pos' + 1)) (by omega) (pos' + 1) hmPid' hmAt' _ th2 rs2 rfl hinv2

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.PikeVM.searchLoop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PikeVM.searchLoop_spec

/-- `searchLoop` keeps the sets of the cache valid, on any input: induction on `input.end + 1 - pos` (the
prefilter's `hmono` makes each round's position move forward).
After lean-regex's VM/Search/Lemmas.lean (correctness/RegexCorrectness/VM/Search/Lemmas.lean: the loop's invariant). -/
theorem PikeVM.searchLoop_wf (self : PikeVM) (input : Input) (anch : Bool) (pre : Option Util.Prefilter)
    (startId : StateID) (n sps absent : Nat) (hwf : self.nfa.WF) (hsz : self.nfa.states.size ≤ StateID.LIMIT)
    (hkind : self.config.getMatchKind = .leftmostFirst) (hstart : startId.asUsize < self.nfa.states.size)
    (hmono : ∀ p, pre = some p → ∀ hay span sp, p.find hay span = some sp → span.start ≤ sp.start) :
    ∀ (m pos hmPid hmAt : Nat) (st : PikeVM.SearchState),
      input.end + 1 - pos = m → st.currSet.Wf self.nfa.states.size → st.nextSet.Wf self.nfa.states.size →
      st.nextSet.len = 0 → st.stack = #[] →
      (self.searchLoop input anch false pre startId n sps absent pos hmPid hmAt st).2.currSet.Wf
          self.nfa.states.size ∧
        (self.searchLoop input anch false pre startId n sps absent pos hmPid hmAt st).2.nextSet.Wf
          self.nfa.states.size := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
  intro pos hmPid hmAt st hm hc hn hn0 hstk
  rw [PikeVM.searchLoop.eq_def]
  dsimp only
  by_cases h1 : pos > input.end
  · rw [ite_eq_left h1]
    exact ⟨hc, hn⟩
  · rw [ite_eq_right h1]
    by_cases h2 : (st.currIsEmpty && (hmPid != 0 && !false || anch && decide (pos > input.start))) = true
    · rw [ite_eq_left h2]
      exact ⟨hc, hn⟩
    · rw [ite_eq_right h2]
      generalize hp' : PikeVM.searchLoop.match_3 (fun _ => Nat) pre
        (fun pre => if st.currIsEmpty = true then
          PikeVM.searchLoop.match_1 (fun _ => Nat) (pre.find input.haystack { start := pos, «end» := input.end })
            (fun sp => sp.start) (fun _ => input.end + 1)
          else pos) (fun _ => pos) = pos'
      have hge := PikeVM.searchLoop.jump_ge input pre st pos (by omega) hmono pos' hp'
      by_cases h3 : pos' > input.end
      · rw [ite_eq_left h3]
        exact ⟨hc, hn⟩
      · rw [ite_eq_right h3]
        have hS := PikeVM.searchLoop.start_wf self input pos' n sps absent st startId
          ((hmPid == 0 || false) && (!anch || pos' == input.start)) hwf hsz hstart hc hn hn0 hstk
        generalize (if ((hmPid == 0 || false) && (!anch || pos' == input.start)) = true
          then (self.epsilonClosure input pos' absent n sps st.swap startId).swap else st) = S at hS ⊢
        obtain ⟨hS1, hS2, hS3, hS4⟩ := hS
        obtain ⟨hN1, hN2, hN3, _⟩ := PikeVM.nexts_spec self input pos' n sps S
          ((members S.currSet).map (·, 0)) hwf hsz hkind hS1 hS2 hS3 hS4 (by simp [Function.comp_def])
          (by rw [List.pairwise_map]; exact List.pairwise_of_forall (fun _ _ => Nat.le_refl _))
        generalize self.nexts input pos' n sps S = N at hN1 hN2 hN3 ⊢
        generalize (if (N.matched != 0) = true then N.matched else hmPid) = hmPid'
        generalize (if (N.matched != 0) = true then pos' else hmAt) = hmAt'
        by_cases he : (input.getEarliest && hmPid' != 0) = true
        · rw [ite_eq_left he]
          exact ⟨by rw [hN3]; exact hS1, hN1⟩
        · rw [ite_eq_right he]
          refine ih (input.end + 1 - (pos' + 1)) (by omega) (pos' + 1) hmPid' hmAt' _ rfl hN1 ?_ rfl hN2
          show (N.currSet.clear).Wf _
          rw [hN3]
          exact (Util.SparseSet.clear_wf hS1).1

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.PikeVM.searchLoop_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PikeVM.searchLoop_wf

/-! ### `searchImp`, `searchSlots`, `searchHalf` and `isMatch` (P20.15g) -/

/-- The `SearchState` `searchImp` builds from the cache `c0` it has set up. -/
def PikeVM.searchImpSt (c0 : PikeVM.Cache) : PikeVM.SearchState :=
  { stack := c0.stack, currSet := c0.curr.set, currTable := c0.curr.slotTable.table,
    nextSet := c0.next.set, nextTable := c0.next.slotTable.table, pid := 0,
    matchSlots := Array.replicate c0.curr.slotTable.slotsForCaptures 0 }

/-- The cache `searchImp` puts back together from the state `st` the loop ends with. -/
def PikeVM.searchImpCache (c0 : PikeVM.Cache) (st : PikeVM.SearchState) : PikeVM.Cache :=
  let sps := c0.curr.slotTable.slotsPerState
  let n := c0.curr.slotTable.slotsForCaptures
  { stack := st.stack, curr := { set := st.currSet, slotTable := ⟨st.currTable, sps, n⟩ },
    next := { set := st.nextSet, slotTable := ⟨st.nextTable, sps, n⟩ } }

/-- The loop's result in `searchImp`, from the start `startId` and the anchoring `anchored`. -/
def PikeVM.searchImpLoop (self : PikeVM) (input : Input) (slots : Array (Option Nat)) (c : PikeVM.Cache)
    (anchored : Bool) (startId : StateID) : Option HalfMatch × PikeVM.SearchState :=
  let c0 := c.setupSearch slots.size
  self.searchLoop input anchored self.config.getMatchKind.continuePastFirstMatch
    (if anchored then none else self.config.getPrefilter) startId
    c0.curr.slotTable.slotsForCaptures c0.curr.slotTable.slotsPerState
    (c0.curr.slotTable.table.size - c0.curr.slotTable.slotsForCaptures) input.start 0 0
    (PikeVM.searchImpSt c0)

theorem PikeVM.searchImp_run_done (self : PikeVM) (input : Input) (slots : Array (Option Nat))
    (c : PikeVM.Cache) (hd : input.isDone = true) :
    (self.searchImp input slots).run c = ((none, slots), c.setupSearch slots.size) := by
  unfold PikeVM.searchImp
  simp only [hd, StateT.run, bind, StateT.bind, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure,
    set, MonadStateOf.set, ite_true]
  rfl

theorem PikeVM.searchImp_run_none (self : PikeVM) (input : Input) (slots : Array (Option Nat))
    (c : PikeVM.Cache) (hd : input.isDone = false) (hs : self.startConfig input = none) :
    (self.searchImp input slots).run c = ((none, slots), c.setupSearch slots.size) := by
  unfold PikeVM.searchImp
  simp only [hd, hs, StateT.run, bind, StateT.bind, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure,
    set, MonadStateOf.set, Bool.false_eq_true, ite_false]
  rfl

theorem PikeVM.searchImp_run_some (self : PikeVM) (input : Input) (slots : Array (Option Nat))
    (c : PikeVM.Cache) (anchored : Bool) (startId : StateID)
    (hd : input.isDone = false) (hs : self.startConfig input = some (anchored, startId)) :
    (self.searchImp input slots).run c =
      let c0 := c.setupSearch slots.size
      let r := self.searchImpLoop input slots c anchored startId
      ((r.1, if r.1.isSome then PikeVM.decodeSlots r.2.matchSlots slots c0.curr.slotTable.slotsForCaptures
          else slots), PikeVM.searchImpCache c0 r.2) := by
  unfold PikeVM.searchImp
  simp only [hd, hs, StateT.run, bind, StateT.bind, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure,
    set, MonadStateOf.set, Bool.false_eq_true, ite_false]
  rfl

/-- The start state of a search that has one is a state of the NFA. -/
theorem PikeVM.startConfig_lt (self : PikeVM) (input : Input) (hwf : self.nfa.WF) {a : Bool} {s : StateID}
    (h : self.startConfig input = some (a, s)) : s.asUsize < self.nfa.states.size := by
  unfold PikeVM.startConfig at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]; exact hwf.anchored_lt
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]; exact hwf.anchored_lt
  · rename_i pid _
    cases hp : self.nfa.startPattern pid with
    | none => simp [hp] at h
    | some sid =>
      simp only [hp] at h
      change some (true, sid) = some (a, s) at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]
      apply hwf.patterns_lt
      unfold NFA.startPattern at hp
      obtain ⟨hi, he⟩ := Array.getElem?_eq_some_iff.mp hp
      rw [← he]
      exact Array.mem_toList_iff.mpr (Array.getElem_mem hi)

/-- With leftmost-first matching, `searchImp`'s loop is `searchLoop` with `allmatches = false`. -/
theorem PikeVM.searchImpLoop_eq (self : PikeVM) (input : Input) (slots : Array (Option Nat))
    (c : PikeVM.Cache) (anchored : Bool) (startId : StateID)
    (hkind : self.config.getMatchKind = .leftmostFirst) :
    self.searchImpLoop input slots c anchored startId =
      self.searchLoop input anchored false (if anchored then none else self.config.getPrefilter) startId
        (c.setupSearch slots.size).curr.slotTable.slotsForCaptures
        (c.setupSearch slots.size).curr.slotTable.slotsPerState
        ((c.setupSearch slots.size).curr.slotTable.table.size -
          (c.setupSearch slots.size).curr.slotTable.slotsForCaptures) input.start 0 0
        (PikeVM.searchImpSt (c.setupSearch slots.size)) := by
  unfold PikeVM.searchImpLoop
  rw [hkind]
  rfl

/-- A finished search (`input.isDone`) has no match. -/
theorem NFA.InputMatchH.not_done {nfa : NFA} {input : Input} {pid : PatternID} {s e : Nat}
    (h : nfa.InputMatchH input pid s e) : input.isDone = false := by
  have h1 := h.start_le
  obtain ⟨h2, h3, _⟩ := h
  simp only [Input.isDone, decide_eq_false_iff_not, Nat.not_lt]
  exact Nat.le_trans h2 (Nat.le_trans h1 h3)

/-- `searchImp` keeps the cache valid: it sets the cache up (`setupSearch_wf`), and puts back the sets
`searchLoop_wf` keeps valid.
After lean-regex's VM/Search/Basic.lean (correctness/RegexCorrectness/VM/Search/Basic.lean: the search's statement). -/
theorem PikeVM.searchImp_inv (self : PikeVM) (input : Input) (slots : Array (Option Nat)) (c : PikeVM.Cache)
    (hwf : self.nfa.WF) (hsz : self.nfa.states.size ≤ StateID.LIMIT)
    (hkind : self.config.getMatchKind = .leftmostFirst)
    (hmono : ∀ p, self.config.getPrefilter = some p → ∀ hay span sp, p.find hay span = some sp →
      span.start ≤ sp.start)
    (hc : PikeVM.Cache.Wf self.nfa c) :
    PikeVM.Cache.Wf self.nfa ((self.searchImp input slots).run c).2 := by
  obtain ⟨hw, hs1, hs2, hs3⟩ := PikeVM.Cache.setupSearch_wf self.nfa c slots.size hc
  by_cases hd : input.isDone = true
  · rw [PikeVM.searchImp_run_done self input slots c hd]; exact hw
  · have hd' : input.isDone = false := by simpa using hd
    cases hs : self.startConfig input with
    | none => rw [PikeVM.searchImp_run_none self input slots c hd' hs]; exact hw
    | some p =>
      obtain ⟨anchored, startId⟩ := p
      rw [PikeVM.searchImp_run_some self input slots c anchored startId hd' hs,
        PikeVM.searchImpLoop_eq self input slots c anchored startId hkind]
      have hlen : ∀ s : Util.SparseSet, s.members = [] → s.len = 0 := fun s h => by
        have := Util.SparseSet.length_members s; rw [h] at this; simpa using this.symm
      have hl := PikeVM.searchLoop_wf self input anchored (if anchored then none else self.config.getPrefilter)
        startId (c.setupSearch slots.size).curr.slotTable.slotsForCaptures
        (c.setupSearch slots.size).curr.slotTable.slotsPerState
        ((c.setupSearch slots.size).curr.slotTable.table.size -
          (c.setupSearch slots.size).curr.slotTable.slotsForCaptures) hwf hsz hkind (PikeVM.startConfig_lt self input hwf hs)
        (fun p hp => by
          cases anchored
          · exact hmono p hp
          · simp at hp)
        _ input.start 0 0 (PikeVM.searchImpSt (c.setupSearch slots.size)) rfl hw.1 hw.2 (hlen _ hs2) hs3
      exact hl

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.PikeVM.searchImp_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PikeVM.searchImp_inv

/-- `searchImp` meets `HalfSpecH`: its initial loop state meets `LoopInv` at `input.start` (empty sets,
no thread, no match, nothing before `input.start`), and `searchLoop_spec` finishes it; the exits that give the
cache back as it is have no match to find.
After lean-regex's VM/Search/Basic.lean (correctness/RegexCorrectness/VM/Search/Basic.lean: the search's statement). -/
theorem PikeVM.searchImp_half (self : PikeVM) (input : Input) (c : PikeVM.Cache)
    (hwf : self.nfa.WF) (hsz : self.nfa.states.size ≤ StateID.LIMIT) (hsa : self.nfa.StartsAnchored)
    (hkind : self.config.getMatchKind = .leftmostFirst) (hv : input.ValidH) (hno : input.anchored = .no)
    (hc : PikeVM.Cache.Wf self.nfa c)
    (hpre : ∀ p, self.config.getPrefilter = some p → PrefilterSkipsH p input (self.nfa.StartsH input)) :
    (input.earliest = false → self.nfa.HalfSpecH input ((self.searchImp input #[]).run c).1.1) ∧
      (input.earliest = true →
        (((self.searchImp input #[]).run c).1.1.isSome = true ↔ ∃ pid s e, self.nfa.InputMatchH input pid s e)) := by
  obtain ⟨hw, hs1, hs2, hs3⟩ := PikeVM.Cache.setupSearch_wf self.nfa c (#[] : Array (Option Nat)).size hc
  by_cases hd : input.isDone = true
  · rw [PikeVM.searchImp_run_done self input _ c hd]
    have hn : ∀ pid s e, ¬ self.nfa.InputMatchH input pid s e := fun pid s e h => by
      have := h.not_done; rw [hd] at this; cases this
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · exact hn
    · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      rintro ⟨pid, s, e, h⟩; exact hn pid s e h
  · have hd' : input.isDone = false := by simpa using hd
    have hs : self.startConfig input = some (self.nfa.isAlwaysStartAnchored, self.nfa.startAnchored) := by
      unfold PikeVM.startConfig
      rw [show input.getAnchored = .no from hno]
    rw [PikeVM.searchImp_run_some self input _ c _ _ hd' hs,
      PikeVM.searchImpLoop_eq self input _ c _ _ hkind]
    have hlen : ∀ s : Util.SparseSet, s.members = [] → s.len = 0 := fun s h => by
      have := Util.SparseSet.length_members s; rw [h] at this; simpa using this.symm
    have hle : input.start ≤ input.end := by
      simp only [Input.isDone, Nat.not_lt, decide_eq_false_iff_not] at hd'
      exact hd'
    have hinv : self.LoopInv input self.nfa.isAlwaysStartAnchored input.start input.start
        (PikeVM.searchImpSt (c.setupSearch (#[] : Array (Option Nat)).size)) 0 0 [] none :=
      { pos_range := ⟨Nat.le_refl _, by omega⟩
        wf_curr := hw.1
        wf_next := hw.2
        next_empty := hlen _ hs2
        stack_empty := hs3
        curr_eq := hs1
        threads := ⟨List.Pairwise.nil, fun t ht => by simp at ht⟩
        closed := fun x hx => by
          have hx' : x ∈ (c.setupSearch (#[] : Array (Option Nat)).size).curr.set.members := hx
          rw [hs1] at hx'; simp at hx'
        record := Or.inl ⟨rfl, rfl⟩
        covers := fun s q h1 h2 _ _ _ => by omega
        accounted := fun pid s e hm he => by
          have := hm.start_le; have := hm.1; omega }
    have key := PikeVM.searchLoop_spec self input self.nfa.isAlwaysStartAnchored
      (if self.nfa.isAlwaysStartAnchored then none else self.config.getPrefilter)
      (c.setupSearch (#[] : Array (Option Nat)).size).curr.slotTable.slotsForCaptures
      (c.setupSearch (#[] : Array (Option Nat)).size).curr.slotTable.slotsPerState
      ((c.setupSearch (#[] : Array (Option Nat)).size).curr.slotTable.table.size -
        (c.setupSearch (#[] : Array (Option Nat)).size).curr.slotTable.slotsForCaptures)
      hwf hsz hv hno hsa rfl hkind
      (fun p hp => by
        cases ha : self.nfa.isAlwaysStartAnchored
        · rw [ha] at hp
          exact ⟨rfl, hpre p (by simpa using hp)⟩
        · rw [ha] at hp; simp at hp)
      _ input.start 0 0 _ [] none rfl hinv
    exact key

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.PikeVM.searchImp_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PikeVM.searchImp_half

theorem PikeVM.searchSlots_eq (self : PikeVM) (input : Input) (slots : Array (Option Nat)) (c : PikeVM.Cache)
    (hutf8 : self.nfa.utf8 = false) :
    (self.searchSlots input slots).run c =
      (let r := (self.searchImp input.toEnd slots).run c; ((r.1.1.map (·.pattern), r.1.2), r.2)) := by
  have hu : (self.nfa.hasEmpty && self.nfa.isUtf8) = false := by simp [NFA.isUtf8, hutf8]
  unfold PikeVM.searchSlots PikeVM.searchSlotsImp
  simp only [hu, StateT.run, bind, StateT.bind, pure, StateT.pure, Bool.not_false, ite_true]
  generalize self.searchImp input.toEnd slots c = r
  obtain ⟨⟨hm, sl⟩, c'⟩ := r
  cases hm <;> rfl

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.PikeVM.searchSlots_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PikeVM.searchSlots_eq

theorem PikeVM.searchHalf_eq (self : PikeVM) (input : Input) (c : PikeVM.Cache)
    (hutf8 : self.nfa.utf8 = false) :
    (self.searchHalf input).run c =
      (((self.searchImp input.toEnd #[]).run c).1.1, ((self.searchImp input.toEnd #[]).run c).2) := by
  have hu : (self.nfa.hasEmpty && self.nfa.isUtf8) = false := by simp [NFA.isUtf8, hutf8]
  unfold PikeVM.searchHalf PikeVM.searchSlotsImp
  simp only [hu, StateT.run, bind, StateT.bind, pure, StateT.pure, Bool.not_false, ite_true]
  generalize self.searchImp input.toEnd #[] c = r
  obtain ⟨⟨hm, sl⟩, c'⟩ := r
  cases hm <;> rfl

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.PikeVM.searchHalf_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PikeVM.searchHalf_eq

theorem PikeVM.isMatch_eq (self : PikeVM) (input : Input) (c : PikeVM.Cache)
    (hutf8 : self.nfa.utf8 = false) :
    (self.isMatch input).run c =
      (((self.searchImp (input.setEarliest true).toEnd #[]).run c).1.1.isSome,
        ((self.searchImp (input.setEarliest true).toEnd #[]).run c).2) := by
  unfold PikeVM.isMatch
  simp only [StateT.run, bind, StateT.bind, pure, StateT.pure]
  have h := PikeVM.searchSlots_eq self (input.setEarliest true) #[] c hutf8
  simp only [StateT.run] at h
  rw [h]
  generalize self.searchImp (input.setEarliest true).toEnd #[] c = r
  obtain ⟨⟨hm, sl⟩, c'⟩ := r
  cases hm <;> rfl

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.PikeVM.isMatch_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PikeVM.isMatch_eq

/-! ### `PikeVM.search_spec` (P20.16) -/

/-- The prefilter's jump goes forward (`hmono`, needed only on the input's haystack), or the position is already past the end. -/
theorem PikeVM.searchLoop.jump_ge_inp (input : Input) (pre : Option Util.Prefilter)
    (st : PikeVM.SearchState) (pos : Nat) (hle : pos ≤ input.end)
    (hmono : ∀ p, pre = some p → ∀ span sp, p.find input.haystack span = some sp → span.start ≤ sp.start)
    (pos' : Nat)
    (h : PikeVM.searchLoop.match_3 (fun _ => Nat) pre
      (fun pre => if st.currIsEmpty = true then
        PikeVM.searchLoop.match_1 (fun _ => Nat) (pre.find input.haystack { start := pos, «end» := input.end })
          (fun sp => sp.start) (fun _ => input.end + 1)
        else pos) (fun _ => pos) = pos') :
    pos ≤ pos' := by
  rcases pre with _ | p
  · have h' : pos = pos' := h
    omega
  · by_cases hc : st.currIsEmpty = true
    · simp only [hc, ite_true] at h
      rcases hf : p.find input.haystack { start := pos, «end» := input.end } with _ | sp
      · rw [hf] at h
        simp only at h
        omega
      · rw [hf] at h
        simp only at h
        have : pos ≤ sp.start := hmono p rfl _ _ hf
        omega
    · simp only [hc, ite_false, Bool.false_eq_true] at h
      omega

/-- `searchLoop_wf` with `hmono` needed only on the input's haystack (the size bound `PikeVM.search_spec` gives `hmono` for the haystack of the input only): induction on `input.end + 1 - pos` (the
prefilter's `hmono` makes each round's position move forward).
After lean-regex's VM/Search/Lemmas.lean (correctness/RegexCorrectness/VM/Search/Lemmas.lean: the loop's invariant). -/
theorem PikeVM.searchLoop_wf_inp (self : PikeVM) (input : Input) (anch : Bool) (pre : Option Util.Prefilter)
    (startId : StateID) (n sps absent : Nat) (hwf : self.nfa.WF) (hsz : self.nfa.states.size ≤ StateID.LIMIT)
    (hkind : self.config.getMatchKind = .leftmostFirst) (hstart : startId.asUsize < self.nfa.states.size)
    (hmono : ∀ p, pre = some p → ∀ span sp, p.find input.haystack span = some sp → span.start ≤ sp.start) :
    ∀ (m pos hmPid hmAt : Nat) (st : PikeVM.SearchState),
      input.end + 1 - pos = m → st.currSet.Wf self.nfa.states.size → st.nextSet.Wf self.nfa.states.size →
      st.nextSet.len = 0 → st.stack = #[] →
      (self.searchLoop input anch false pre startId n sps absent pos hmPid hmAt st).2.currSet.Wf
          self.nfa.states.size ∧
        (self.searchLoop input anch false pre startId n sps absent pos hmPid hmAt st).2.nextSet.Wf
          self.nfa.states.size := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
  intro pos hmPid hmAt st hm hc hn hn0 hstk
  rw [PikeVM.searchLoop.eq_def]
  dsimp only
  by_cases h1 : pos > input.end
  · rw [ite_eq_left h1]
    exact ⟨hc, hn⟩
  · rw [ite_eq_right h1]
    by_cases h2 : (st.currIsEmpty && (hmPid != 0 && !false || anch && decide (pos > input.start))) = true
    · rw [ite_eq_left h2]
      exact ⟨hc, hn⟩
    · rw [ite_eq_right h2]
      generalize hp' : PikeVM.searchLoop.match_3 (fun _ => Nat) pre
        (fun pre => if st.currIsEmpty = true then
          PikeVM.searchLoop.match_1 (fun _ => Nat) (pre.find input.haystack { start := pos, «end» := input.end })
            (fun sp => sp.start) (fun _ => input.end + 1)
          else pos) (fun _ => pos) = pos'
      have hge := PikeVM.searchLoop.jump_ge_inp input pre st pos (by omega) hmono pos' hp'
      by_cases h3 : pos' > input.end
      · rw [ite_eq_left h3]
        exact ⟨hc, hn⟩
      · rw [ite_eq_right h3]
        have hS := PikeVM.searchLoop.start_wf self input pos' n sps absent st startId
          ((hmPid == 0 || false) && (!anch || pos' == input.start)) hwf hsz hstart hc hn hn0 hstk
        generalize (if ((hmPid == 0 || false) && (!anch || pos' == input.start)) = true
          then (self.epsilonClosure input pos' absent n sps st.swap startId).swap else st) = S at hS ⊢
        obtain ⟨hS1, hS2, hS3, hS4⟩ := hS
        obtain ⟨hN1, hN2, hN3, _⟩ := PikeVM.nexts_spec self input pos' n sps S
          ((members S.currSet).map (·, 0)) hwf hsz hkind hS1 hS2 hS3 hS4 (by simp [Function.comp_def])
          (by rw [List.pairwise_map]; exact List.pairwise_of_forall (fun _ _ => Nat.le_refl _))
        generalize self.nexts input pos' n sps S = N at hN1 hN2 hN3 ⊢
        generalize (if (N.matched != 0) = true then N.matched else hmPid) = hmPid'
        generalize (if (N.matched != 0) = true then pos' else hmAt) = hmAt'
        by_cases he : (input.getEarliest && hmPid' != 0) = true
        · rw [ite_eq_left he]
          exact ⟨by rw [hN3]; exact hS1, hN1⟩
        · rw [ite_eq_right he]
          refine ih (input.end + 1 - (pos' + 1)) (by omega) (pos' + 1) hmPid' hmAt' _ rfl hN1 ?_ rfl hN2
          show (N.currSet.clear).Wf _
          rw [hN3]
          exact (Util.SparseSet.clear_wf hS1).1

/-- `searchImp_inv` with `hmono` needed only on the input's haystack.
After lean-regex's VM/Search/Basic.lean (correctness/RegexCorrectness/VM/Search/Basic.lean: the search's statement). -/
theorem PikeVM.searchImp_inv_inp (self : PikeVM) (input : Input) (slots : Array (Option Nat)) (c : PikeVM.Cache)
    (hwf : self.nfa.WF) (hsz : self.nfa.states.size ≤ StateID.LIMIT)
    (hkind : self.config.getMatchKind = .leftmostFirst)
    (hmono : ∀ p, self.config.getPrefilter = some p → ∀ span sp, p.find input.haystack span = some sp →
      span.start ≤ sp.start)
    (hc : PikeVM.Cache.Wf self.nfa c) :
    PikeVM.Cache.Wf self.nfa ((self.searchImp input slots).run c).2 := by
  obtain ⟨hw, hs1, hs2, hs3⟩ := PikeVM.Cache.setupSearch_wf self.nfa c slots.size hc
  by_cases hd : input.isDone = true
  · rw [PikeVM.searchImp_run_done self input slots c hd]; exact hw
  · have hd' : input.isDone = false := by simpa using hd
    cases hs : self.startConfig input with
    | none => rw [PikeVM.searchImp_run_none self input slots c hd' hs]; exact hw
    | some p =>
      obtain ⟨anchored, startId⟩ := p
      rw [PikeVM.searchImp_run_some self input slots c anchored startId hd' hs,
        PikeVM.searchImpLoop_eq self input slots c anchored startId hkind]
      have hlen : ∀ s : Util.SparseSet, s.members = [] → s.len = 0 := fun s h => by
        have := Util.SparseSet.length_members s; rw [h] at this; simpa using this.symm
      have hl := PikeVM.searchLoop_wf_inp self input anchored (if anchored then none else self.config.getPrefilter)
        startId (c.setupSearch slots.size).curr.slotTable.slotsForCaptures
        (c.setupSearch slots.size).curr.slotTable.slotsPerState
        ((c.setupSearch slots.size).curr.slotTable.table.size -
          (c.setupSearch slots.size).curr.slotTable.slotsForCaptures) hwf hsz hkind (PikeVM.startConfig_lt self input hwf hs)
        (fun p hp => by
          cases anchored
          · exact hmono p hp
          · simp at hp)
        _ input.start 0 0 (PikeVM.searchImpSt (c.setupSearch slots.size)) rfl hw.1 hw.2 (hlen _ hs2) hs3
      exact hl

/-- The facts about a PikeVM built from an NFA that `PikeVM.search_spec` uses. -/
theorem PikeVM.buildFromNfa_facts (cfg : PikeVM.Config) (nfa : NFA) (vm : PikeVM)
    (hok : (PikeVM.Builder.new.configure cfg).buildFromNfa nfa = .ok vm) :
    vm.nfa = nfa ∧ vm.config.getMatchKind = cfg.getMatchKind ∧ vm.config.getPrefilter = cfg.getPrefilter := by
  unfold PikeVM.Builder.buildFromNfa at hok
  simp only [pure, Except.pure, Except.ok.injEq] at hok
  subst hok
  rcases cfg with ⟨mk, pr⟩
  refine ⟨rfl, ?_, ?_⟩
  · simp [PikeVM.Builder.configure, PikeVM.Builder.new, PikeVM.Config.overwrite, PikeVM.Config.getMatchKind]
  · simp [PikeVM.Builder.configure, PikeVM.Builder.new, PikeVM.Config.overwrite, PikeVM.Config.getPrefilter]

/-- primary-spec (A2): the PikeVM's half search and `isMatch` meet the NFA's specification on every cache its searches leave. -/
theorem PikeVM.search_spec (cfg : PikeVM.Config) (nfa : NFA) (vm : PikeVM)
    (hok : (PikeVM.Builder.new.configure cfg).buildFromNfa nfa = .ok vm) (hwf : nfa.WF) (hsa : nfa.StartsAnchored)
    (hutf8 : nfa.utf8 = false) (hkind : cfg.getMatchKind = .leftmostFirst)
    (hsz : nfa.states.size ≤ StateID.LIMIT)
    (hmono : ∀ pre, cfg.getPrefilter = some pre → ∀ hay span sp, hay.size < USize.size →
      pre.find hay span = some sp → span.start ≤ sp.start) :
    ∃ Inv : PikeVM.Cache → Prop, Inv vm.createCache ∧
      (∀ input slots c, Inv c → input.haystack.size < USize.size → Inv ((vm.searchSlots input slots).run c).2) ∧
      (∀ input c, Inv c → input.haystack.size < USize.size → Inv ((vm.searchHalf input).run c).2) ∧
      (∀ input c, Inv c → input.Valid → input.anchored = .no → input.earliest = false →
        (∀ pre, cfg.getPrefilter = some pre → PrefilterSkips pre input (nfa.Starts input)) →
        nfa.HalfSpec input ((vm.searchHalf input).run c).1) ∧
      (∀ input c, Inv c → input.Valid → input.anchored = .no →
        (∀ pre, cfg.getPrefilter = some pre → PrefilterSkips pre input (nfa.Starts input)) →
        (((vm.isMatch input).run c).1 = true ↔ ∃ pid s e, nfa.InputMatch input pid s e)) := by
  obtain ⟨hn, hk, hp⟩ := PikeVM.buildFromNfa_facts cfg nfa vm hok
  subst hn
  rw [← hk] at hkind
  refine ⟨PikeVM.Cache.Wf vm.nfa, PikeVM.createCache_wf vm hsz, ?_, ?_, ?_, ?_⟩
  · intro input slots c hc hsize
    have hsize' := Nat.lt_of_le_of_lt (Input.toEnd_size_le input) hsize
    rw [PikeVM.searchSlots_eq vm input slots c hutf8]
    exact PikeVM.searchImp_inv_inp vm input.toEnd slots c hwf hsz hkind
      (fun p hpf span sp hf => hmono p (by rw [← hp]; exact hpf) _ _ _ hsize' hf) hc
  · intro input c hc hsize
    have hsize' := Nat.lt_of_le_of_lt (Input.toEnd_size_le input) hsize
    rw [PikeVM.searchHalf_eq vm input c hutf8]
    exact PikeVM.searchImp_inv_inp vm input.toEnd #[] c hwf hsz hkind
      (fun p hpf span sp hf => hmono p (by rw [← hp]; exact hpf) _ _ _ hsize' hf) hc
  · -- the half search runs on the cut (`Input.toEnd_eq_cut`), where the specification is the engine's
    intro input c hc hv hno hearl hpre
    rw [PikeVM.searchHalf_eq vm input c hutf8, Input.toEnd_eq_cut input hv.hend_le]
    exact NFA.halfSpec_cut.mpr ((PikeVM.searchImp_half vm input.cut c hwf hsz hsa hkind hv.cut hno hc
      (fun p hpf => prefilterSkips_cut.mp (hpre p (by rw [← hp]; exact hpf)))).1 hearl)
  · intro input c hc hv hno hpre
    have hv' : (input.setEarliest true).Valid := ⟨hv.end_le, hv.hend_le, hv.hs_le, hv.size_lt⟩
    rw [PikeVM.isMatch_eq vm input c hutf8, Input.toEnd_eq_cut _ hv'.hend_le]
    exact (PikeVM.searchImp_half vm (input.setEarliest true).cut c hwf hsz hsa hkind hv'.cut hno hc
      (fun p hpf => prefilterSkips_cut.mp (hpre p (by rw [← hp]; exact hpf)))).2 rfl

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.PikeVM.search_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PikeVM.search_spec

end Nfa.Thompson
end Leangrep.RegexAutomata
