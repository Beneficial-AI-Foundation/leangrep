import CODE.Leangrep.RegexAutomata.Nfa.Thompson.Compiler
import PROOF.LeangrepProofs.RegexAutomata.Nfa.Thompson.Builder
import PROOF.LeangrepProofs.RegexAutomata.Nfa.Thompson.LiteralTrie

/-!
# The compiler's fragments (PLAN.md P20.13 and the tasks it wrote)

Each leaf or combinator of `Compiler` (`Leangrep/RegexAutomata/Nfa/Thompson/Compiler.lean`) that
builds a `ThompsonRef` has a lemma of one form: if it succeeds from the builder `s`, returning `r`
and the builder `s'`, then `Builder.Compiled lm hay hs R s s' r` (`Builder.lean`): it pushed the
states `s.states.size ≤ u < s'.states.size` and patched only those, and from `r.start` the paths
that first reach a later patch's target `t` are the pairs `R` of the HIR it compiles (`Matches`,
or `MatchesSeq` for a concatenation). `cEmpty`, `cRange`, `cLook` and `cConcat` are P20.13's; the
other compilers are the tasks P20.13a to P20.13e, and `compile_spec` (P20.14) combines them. The
forward direction only: a lemma that reads the builder's direction (`cLook`, `cConcat`) assumes
`s.reverse = false`.

Structure after lean-regex (`reference/lean-regex`, commit `b268c97`, Apache-2.0):
`correctness/RegexCorrectness/NFA/Compile/Basic.lean` and `…/Compile/ProofData/*` (one lemma per
compiled constructor, each saying what the new states and the fragment do, with the array only
growing). Nothing is copied: lean-regex compiles by continuation over a `String` semantics.
-/
namespace Leangrep.RegexAutomata.Nfa.Thompson
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir
open Leangrep.RegexAutomata.Util.Look (LookMatcher)

namespace Compiler

/-- A bind of two builder actions succeeds when each does, from the state the first leaves. -/
theorem bind_ok {α β : Type} {x : BuilderM α} {f : α → BuilderM β} {s : Builder} {b : β}
    {s'' : Builder} :
    (x >>= f) s = .ok (b, s'') ↔ ∃ a s1, x s = .ok (a, s1) ∧ f a s1 = .ok (b, s'') := by
  simp only [Bind.bind, StateT.bind, Except.bind]
  cases hx : x s with
  | error e => simp
  | ok p =>
    rcases p with ⟨a, s1⟩
    simp only [Except.ok.injEq, Prod.mk.injEq]
    constructor
    · intro h; exact ⟨a, s1, ⟨rfl, rfl⟩, h⟩
    · rintro ⟨a', s1', ⟨h1, h2⟩, h⟩; subst h1; subst h2; exact h

theorem pure_ok {α : Type} {a b : α} {s s' : Builder} :
    (pure a : BuilderM α) s = .ok (b, s') ↔ b = a ∧ s' = s := by
  simp only [Pure.pure, StateT.pure, Except.pure]
  constructor
  · intro h; injection h with h; injection h with h1 h2; exact ⟨h1.symm, h2.symm⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem isReverse_run (s : Builder) : isReverse s = .ok (s.getReverse, s) := rfl

/-- `cEmpty` compiles the empty HIR: from `start` to `end`, one move that reads nothing. -/
theorem cEmpty_compiled (lm : LookMatcher) (hay : ByteArray) (hs : Nat) {s s' : Builder}
    {r : ThompsonRef} (h : cEmpty s = .ok (r, s')) :
    Builder.Compiled lm hay hs (fun a b => b = a) s s' r := by
  unfold cEmpty at h
  rw [bind_ok] at h
  obtain ⟨id, s1, h1, h2⟩ := h
  rw [pure_ok] at h2
  obtain ⟨hr, hs'⟩ := h2
  subst hr; subst hs'
  rw [Builder.addEmpty_eq] at h1
  obtain ⟨hst, hid, hrev, hlm⟩ := Builder.addSpec_ok h1
  exact Builder.Compiled.pushSingle hst hid hrev hlm (fun _ => by simp) (fun _ => rfl)
    (fun t sts' h e s => Builder.step_empty_iff h)

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.Compiler.cEmpty_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms cEmpty_compiled

/-- `cEmpty` against the HIR: `Hir.empty` matches `[s, e)` iff the fragment does. -/
theorem cEmpty_hir (lm : LookMatcher) (hay : ByteArray) (hs : Nat) {s s' : Builder}
    {r : ThompsonRef} (p : Properties) (h : cEmpty s = .ok (r, s')) :
    Builder.Compiled lm hay hs (Matches lm hay hs ⟨.empty, p⟩) s s' r :=
  (cEmpty_compiled lm hay hs h).congr (fun _ _ => matches_empty_iff.symm)

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.Compiler.cEmpty_hir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cEmpty_hir

/-- `cRange` compiles one byte in a range. -/
theorem cRange_compiled (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (start «end» : UInt8)
    {s s' : Builder} {r : ThompsonRef} (h : cRange start «end» s = .ok (r, s')) :
    Builder.Compiled lm hay hs
      (fun a b => ∃ x, start ≤ x ∧ x ≤ «end» ∧ BytesAt hay a [x] ∧ b = a + 1) s s' r := by
  unfold cRange at h
  rw [bind_ok] at h
  obtain ⟨id, s1, h1, h2⟩ := h
  rw [pure_ok] at h2
  obtain ⟨hr, hs'⟩ := h2
  subst hr; subst hs'
  rw [Builder.addRange_eq] at h1
  obtain ⟨hst, hid, hrev, hlm⟩ := Builder.addSpec_ok h1
  refine Builder.Compiled.pushSingle hst hid hrev hlm (fun _ => by simp) (fun _ => rfl)
    (fun t sts' h a b => ?_)
  rw [Builder.step_byteRange_iff h rfl]
  constructor
  · rintro ⟨x, hb, h1, h2, h3⟩; exact ⟨x, h1, h2, hb, h3⟩
  · rintro ⟨x, h1, h2, hb, h3⟩; exact ⟨x, hb, h1, h2, h3⟩

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.Compiler.cRange_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms cRange_compiled

/-- `cRange` against the HIR: a byte class of the one range `[start, end]`. -/
theorem cRange_hir (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (start «end» : UInt8)
    {s s' : Builder} {r : ThompsonRef} (cls : ClassBytes) (p : Properties)
    (hcls : cls.ranges.toList = [⟨start, «end»⟩])
    (h : cRange start «end» s = .ok (r, s')) :
    Builder.Compiled lm hay hs (Matches lm hay hs ⟨.class (.bytes cls), p⟩) s s' r := by
  refine (cRange_compiled lm hay hs start «end» h).congr (fun a b => ?_)
  rw [matches_classBytes_iff]
  constructor
  · rintro ⟨x, h1, h2, hb, h3⟩
    exact ⟨x, hb, ⟨⟨start, «end»⟩, by simp [hcls], h1, h2⟩, h3⟩
  · rintro ⟨x, hb, ⟨q, hq, h1, h2⟩, h3⟩
    rw [hcls] at hq
    simp at hq
    subst hq
    exact ⟨x, h1, h2, hb, h3⟩

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.Compiler.cRange_hir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cRange_hir

/-- `cLook` compiles a look-around assertion; in a forward builder it is the assertion itself. -/
theorem cLook_compiled (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (look : Look)
    {s s' : Builder} {r : ThompsonRef} (hrev : s.reverse = false) (h : cLook look s = .ok (r, s')) :
    Builder.Compiled lm hay hs (fun a b => b = a ∧ lm.matches look hay a hs = true) s s' r := by
  unfold cLook at h
  rw [bind_ok] at h
  obtain ⟨b, s0, hb, h⟩ := h
  rw [isReverse_run] at hb
  injection hb with hb
  injection hb with hb1 hb2
  simp only [Builder.getReverse, hrev] at hb1
  subst hb1; subst hb2
  simp only [Bool.false_eq_true, ite_false] at h
  rw [bind_ok] at h
  obtain ⟨id, s1, h1, h2⟩ := h
  rw [pure_ok] at h2
  obtain ⟨hr, hs'⟩ := h2
  subst hr; subst hs'
  rw [Builder.addLook_eq] at h1
  obtain ⟨hst, hid, hrev, hlm⟩ := Builder.addSpec_ok h1
  refine Builder.Compiled.pushSingle hst hid hrev hlm (fun _ => by simp) (fun _ => rfl)
    (fun t sts' h a b => ?_)
  rw [Builder.step_look_iff h, and_comm]

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.Compiler.cLook_compiled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cLook_compiled

/-- `cLook` against the HIR `Hir.look`. -/
theorem cLook_hir (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (look : Look) (p : Properties)
    {s s' : Builder} {r : ThompsonRef} (hrev : s.reverse = false) (h : cLook look s = .ok (r, s')) :
    Builder.Compiled lm hay hs (Matches lm hay hs ⟨.look look, p⟩) s s' r :=
  (cLook_compiled lm hay hs look hrev h).congr (fun _ _ => by rw [matches_look_iff, and_comm])

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.Compiler.cLook_hir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cLook_hir

/-- A `for` loop over `List.range'` in the builder monad that never exits early keeps an invariant. -/
theorem forIn_range'_ok {α : Type} (f : Nat → α → BuilderM (ForInStep α))
    (P : Nat → α → Builder → Prop)
    (K : Nat) (hstep : ∀ i a s, i < K → P i a s → ∀ r s', f i a s = .ok (r, s') →
      ∃ a', r = .yield a' ∧ P (i + 1) a' s') :
    ∀ (m k : Nat) (a : α) (s : Builder) (b : α) (s' : Builder), k + m ≤ K → P k a s →
      forIn (List.range' k m) a f s = .ok (b, s') → P (k + m) b s' := by
  intro m
  induction m with
  | zero =>
    intro k a s b s' hK hP h
    simp only [List.range', List.forIn_nil] at h
    have := (pure_ok.1 h)
    obtain ⟨h1, h2⟩ := this
    subst h1; subst h2; exact hP
  | succ m ih =>
    intro k a s b s' hK hP h
    rw [List.range'_succ, List.forIn_cons, bind_ok] at h
    obtain ⟨st, s1, hf, h⟩ := h
    obtain ⟨a', hst, hP'⟩ := hstep k a s (by omega) hP st s1 hf
    subst hst
    simp only at h
    have := ih (k + 1) a' s1 b s' (by omega) hP' h
    rw [show k + (m + 1) = k + 1 + m by omega]
    exact this

/-- `cConcat n it` compiles `it 0` to `it (n - 1)` one after the other (forward builder). If each
`it i` is a fragment of `xs[i]` (`hit`, from any forward builder), the result is a fragment of the
sequence `xs`. -/
theorem cConcat_compiled (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (n : Nat)
    (it : Nat → BuilderM ThompsonRef) (xs : List Hir) (hn : xs.length = n)
    (hit : ∀ (i : Nat) (hi : i < n) (a a' : Builder) (ra : ThompsonRef), a.reverse = false →
      it i a = .ok (ra, a') → Builder.Compiled lm hay hs (Matches lm hay hs (xs[i]'(by omega))) a a' ra)
    {s s' : Builder} {r : ThompsonRef} (hrev : s.reverse = false)
    (h : cConcat n it s = .ok (r, s')) :
    Builder.Compiled lm hay hs (MatchesSeq lm hay hs xs) s s' r := by
  unfold cConcat at h
  by_cases hn0 : n = 0
  · subst hn0
    have hxs : xs = [] := List.length_eq_zero_iff.1 hn
    subst hxs
    simp only [beq_self_eq_true, ite_true] at h
    exact (cEmpty_compiled lm hay hs h).congr (fun a b => by rw [seq_nil_iff]; exact eq_comm)
  · obtain ⟨x0, rest, rfl⟩ : ∃ x0 rest, xs = x0 :: rest := by
      cases xs with
      | nil => simp at hn; omega
      | cons x rest => exact ⟨x, rest, rfl⟩
    simp only [beq_iff_eq, hn0, ite_false] at h
    rw [bind_ok] at h
    obtain ⟨b, s0, hb, h⟩ := h
    rw [isReverse_run] at hb
    injection hb with hb
    injection hb with hb1 hb2
    simp only [Builder.getReverse, hrev] at hb1
    subst hb1; subst hb2
    simp only [Bool.false_eq_true, ite_false] at h
    rw [bind_ok] at h
    obtain ⟨first, s1, hf, h⟩ := h
    rw [bind_ok] at h
    obtain ⟨e, s2, hloop, hfin⟩ := h
    rw [pure_ok] at hfin
    obtain ⟨hr, hs'⟩ := hfin
    subst hr; subst hs'
    have hc0 := hit 0 (by omega) s s1 first hrev hf
    have hrev1 : s1.reverse = false := by rw [hc0.reverse_eq]; exact hrev
    rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hloop
    simp only [Std.Legacy.Range.size] at hloop
    rw [show (n - 1 + 1 - 1) / 1 = n - 1 by omega] at hloop
    let P : Nat → StateID → Builder → Prop := fun i e st =>
      Builder.Compiled lm hay hs (MatchesSeq lm hay hs ((x0 :: rest).take i)) s st ⟨first.start, e⟩ ∧
        st.reverse = false
    suffices hP : P (1 + (n - 1)) e s' by
      have hn'' : (x0 :: rest).take (1 + (n - 1)) = x0 :: rest := by
        rw [show 1 + (n - 1) = (x0 :: rest).length by omega]; exact List.take_length
      simp only [P, hn''] at hP
      exact hP.1
    refine forIn_range'_ok _ P n ?_ (n - 1) 1 first.end s1 e s' (by omega) ?_ hloop
    · intro i e0 st hi ⟨hC, hrv⟩ r st' hbody
      rw [bind_ok] at hbody
      obtain ⟨c, st2, hc, hbody⟩ := hbody
      rw [bind_ok] at hbody
      obtain ⟨u, st3, hp, hpure⟩ := hbody
      rw [pure_ok] at hpure
      obtain ⟨hr, hst'⟩ := hpure
      subst hr; subst hst'
      have hC2 := hit i hi st st2 c hrv hc
      have hns : ∀ ts, st2.states[e0.asUsize]? ≠ some (.sparse ts) := by
        intro ts hcon
        have hend := hC.frag.end_mem
        rw [hC2.frame e0.asUsize hend.2] at hcon
        exact hC.frag.end_not_sparse ts hcon
      obtain ⟨hp1, hp2, hp3⟩ := Builder.patch_ok hns hp
      refine ⟨c.end, rfl, ?_, by rw [hp2, hC2.reverse_eq]; exact hrv⟩
      have ht : (x0 :: rest).take (i + 1) = (x0 :: rest).take i ++ [(x0 :: rest)[i]'(by omega)] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; rfl
      refine (Builder.Compiled.append hC hC2 hp1 hp2 hp3).congr (fun a b => ?_)
      rw [ht, seq_append]
    · refine ⟨hc0.congr (fun a b => ?_), hrev1⟩
      simp only [List.take]
      rw [seq_cons_iff]
      simp [seq_nil_iff]

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.Compiler.cConcat_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms cConcat_compiled

/-- `cConcat` against the HIR `Hir.concat`: the members `subs`, each compiled by `it`. -/
theorem cConcat_hir (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (subs : Array Hir)
    (p : Properties) (it : Nat → BuilderM ThompsonRef)
    (hit : ∀ (i : Nat) (hi : i < subs.size) (a a' : Builder) (ra : ThompsonRef), a.reverse = false →
      it i a = .ok (ra, a') → Builder.Compiled lm hay hs (Matches lm hay hs subs[i]) a a' ra)
    {s s' : Builder} {r : ThompsonRef} (hrev : s.reverse = false)
    (h : cConcat subs.size it s = .ok (r, s')) :
    Builder.Compiled lm hay hs (Matches lm hay hs ⟨.concat subs, p⟩) s s' r := by
  refine (cConcat_compiled lm hay hs subs.size it subs.toList (by simp) ?_ hrev h).congr
    (fun a b => matches_concat_iff.symm)
  intro i hi a a' ra hr hrun
  have := hit i (by simpa using hi) a a' ra hr hrun
  simpa using this

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.Compiler.cConcat_hir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cConcat_hir

/-- The one-byte literal. -/
def oneByte (p : Properties) (x : UInt8) : Hir := ⟨.literal ⟨⟨#[x]⟩⟩, p⟩

/-- A sequence of one-byte literals matches the bytes one after the other. -/
theorem matchesSeq_oneByte (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (p : Properties)
    (bs : List UInt8) : ∀ a b, MatchesSeq lm hay hs (bs.map (oneByte p)) a b ↔
      BytesAt hay a bs ∧ b = a + bs.length := by
  induction bs with
  | nil =>
    intro a b
    rw [List.map_nil, seq_nil_iff]
    simp [BytesAt, eq_comm]
  | cons x bs ih =>
    intro a b
    rw [List.map_cons, seq_cons_iff]
    have hsz : (ByteArray.mk #[x]).size = 1 := rfl
    simp only [oneByte, matches_literal_iff, ih, hsz]
    have := bytesAt_append hay a [x] bs
    simp only [List.singleton_append, List.length_singleton] at this
    rw [this, List.length_cons]
    constructor
    · rintro ⟨m, ⟨h1, rfl⟩, h2, h3⟩
      exact ⟨⟨h1, h2⟩, by omega⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨a + 1, ⟨h1, rfl⟩, h2, by omega⟩

end Compiler

namespace Builder

theorem addFail_eq : Builder.addFail = addSpec .fail := rfl
theorem addSparse_eq (ts : Array Transition) : Builder.addSparse ts = addSpec (.sparse ts) := rfl

theorem SparseSorted.push {sts : Array Builder.State} {st : Builder.State}
    (h : SparseSorted sts) (hst : ∀ ts, st = .sparse ts → SortedTrans ts) :
    SparseSorted (sts.push st) := by
  intro u ts hu
  rw [Array.getElem?_push] at hu
  split at hu
  · exact hst ts (Option.some.inj hu)
  · exact h u ts hu

theorem patchState_sparse {t : StateID} {st : Builder.State} {ts : Array Transition}
    (h : patchState t st = .sparse ts) : st = .sparse ts := by
  cases st <;> simp [patchState] at h ⊢ <;> exact h

theorem SparseSorted.patchAt {sts : Array Builder.State} (h : SparseSorted sts) (f t : StateID) :
    SparseSorted (Builder.patchAt sts f t) := by
  intro u ts hu
  rw [patchAt_getElem?] at hu
  split at hu
  · cases hq : sts[u]? with
    | none => simp [hq] at hu
    | some q =>
      simp only [hq, Option.map_some, Option.some.injEq] at hu
      exact h u ts (by rw [hq, patchState_sparse hu])
  · exact h u ts hu

/-- A successful `patch` (of any state) sets the exit edge as `patchAt` says. -/
theorem patch_states {f t : StateID} {s s2 : Builder} {a : Unit}
    (h : Builder.patch f t s = .ok (a, s2)) : s2.states = patchAt s.states f t := by
  unfold Builder.patch at h
  dsimp only at h
  split at h
  all_goals simp only [Bind.bind, Except.bind, pure, Except.pure] at h
  all_goals (repeat' (split at h))
  all_goals first
    | (cases h; done)
    | (injection h with h; injection h with _ h2; rw [← h2]; unfold patchAt; congr 1)


/-- The transitions of a canonical byte class, all to `e`, are sorted. -/
theorem sortedTrans_of_canonB (rs : Array ClassBytesRange) (hcls : CanonB rs) (e : StateID) :
    SortedTrans (rs.map fun r => { start := r.start, «end» := r.end, next := e : Transition }) := by
  refine ⟨?_, ?_⟩
  · rw [Array.toList_map, List.pairwise_map, List.pairwise_iff_getElem]
    intro i j hi hj hij
    have h := canonB_lt rs hcls i j hij (by simpa using hj)
    rw [getElem!_pos rs i (by simpa using hi), getElem!_pos rs j (by simpa using hj)] at h
    simpa [UInt8.lt_iff_toNat_lt] using h
  · intro t ht
    simp only [Array.toList_map, List.mem_map] at ht
    obtain ⟨r, hr, rfl⟩ := ht
    exact hcls.1 r hr

/-- The only moves of a `sparse` state: a byte in the range of one of its transitions. -/
theorem step_sparse_iff {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {sts : Array Builder.State}
    {id v : StateID} {ts : Array Transition} {s e : Nat}
    (h : sts[id.asUsize]? = some (.sparse ts)) :
    Step lm hay hs sts (id, s) (v, e) ↔
      ∃ b tr, tr ∈ ts.toList ∧ tr.next = v ∧ BytesAt hay s [b] ∧ tr.start ≤ b ∧ b ≤ tr.end ∧
        e = s + 1 := by
  constructor
  · intro hst
    cases hst with
    | sparse _ ts' tr _ b h' ht hb hr =>
      rw [h] at h'
      cases h'
      exact ⟨b, tr, ht, rfl, hb, hr.1, hr.2, rfl⟩
    | _ => simp_all
  · rintro ⟨b, tr, htr, rfl, hb, h1, h2, rfl⟩
    exact .sparse _ _ _ _ b h htr hb ⟨h1, h2⟩
end Builder

theorem Compiler.cEmpty_sparse {s s' : Builder} {r : ThompsonRef} (h : Compiler.cEmpty s = .ok (r, s')) :
    Builder.SparseSorted s.states → Builder.SparseSorted s'.states := by
  intro hsp
  unfold Compiler.cEmpty at h
  rw [Compiler.bind_ok] at h
  obtain ⟨id, s1, h1, h2⟩ := h
  rw [Compiler.pure_ok] at h2
  obtain ⟨hr, hs'⟩ := h2
  subst hr; subst hs'
  rw [Builder.addEmpty_eq] at h1
  obtain ⟨hst, -, -, -⟩ := Builder.addSpec_ok h1
  rw [hst]
  exact hsp.push (fun ts h => by cases h)

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.Compiler.cEmpty_sparse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Compiler.cEmpty_sparse

theorem Compiler.cRange_sparse (start «end» : UInt8) {s s' : Builder} {r : ThompsonRef}
    (h : Compiler.cRange start «end» s = .ok (r, s')) :
    Builder.SparseSorted s.states → Builder.SparseSorted s'.states := by
  intro hsp
  unfold Compiler.cRange at h
  rw [Compiler.bind_ok] at h
  obtain ⟨id, s1, h1, h2⟩ := h
  rw [Compiler.pure_ok] at h2
  obtain ⟨hr, hs'⟩ := h2
  subst hr; subst hs'
  rw [Builder.addRange_eq] at h1
  obtain ⟨hst, -, -, -⟩ := Builder.addSpec_ok h1
  rw [hst]
  exact hsp.push (fun ts h => by cases h)

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.Compiler.cRange_sparse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Compiler.cRange_sparse

theorem Compiler.cLook_sparse (look : Look) {s s' : Builder} {r : ThompsonRef}
    (h : Compiler.cLook look s = .ok (r, s')) :
    Builder.SparseSorted s.states → Builder.SparseSorted s'.states := by
  intro hsp
  unfold Compiler.cLook at h
  rw [Compiler.bind_ok] at h
  obtain ⟨b, s0, hb, h⟩ := h
  rw [Compiler.isReverse_run] at hb
  injection hb with hb
  injection hb with hb1 hb2
  subst hb2
  rw [Compiler.bind_ok] at h
  obtain ⟨id, s1, h1, h2⟩ := h
  rw [Compiler.pure_ok] at h2
  obtain ⟨hr, hs'⟩ := h2
  subst hr; subst hs'
  rw [Builder.addLook_eq] at h1
  obtain ⟨hst, -, -, -⟩ := Builder.addSpec_ok h1
  rw [hst]
  exact hsp.push (fun ts h => by cases h)

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.Compiler.cLook_sparse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Compiler.cLook_sparse

/-- `cConcat` keeps the sparse states sorted when each member does (`it i` from any builder). -/
theorem Compiler.cConcat_sparse (n : Nat) (it : Nat → BuilderM ThompsonRef)
    (hit : ∀ (i : Nat) (hi : i < n) (a a' : Builder) (ra : ThompsonRef), it i a = .ok (ra, a') →
      Builder.SparseSorted a.states → Builder.SparseSorted a'.states)
    {s s' : Builder} {r : ThompsonRef} (h : Compiler.cConcat n it s = .ok (r, s')) :
    Builder.SparseSorted s.states → Builder.SparseSorted s'.states := by
  intro hsp
  unfold Compiler.cConcat at h
  by_cases hn0 : n = 0
  · subst hn0
    simp only [beq_self_eq_true, ite_true] at h
    exact Compiler.cEmpty_sparse h hsp
  · simp only [beq_iff_eq, hn0, ite_false] at h
    rw [Compiler.bind_ok] at h
    obtain ⟨b, s0, hb, h⟩ := h
    rw [Compiler.isReverse_run] at hb
    injection hb with hb
    injection hb with hb1 hb2
    subst hb2
    have hidx : ∀ i, i < n → (if b = true then fun x => n - 1 - x else id) i < n := by
      intro i hi; cases b <;> simp <;> omega
    rw [Compiler.bind_ok] at h
    obtain ⟨first, s1, hf, h⟩ := h
    rw [Compiler.bind_ok] at h
    obtain ⟨e, s2, hloop, hfin⟩ := h
    rw [Compiler.pure_ok] at hfin
    obtain ⟨hr, hs'⟩ := hfin
    subst hr; subst hs'
    have hc0 := hit _ (hidx 0 (by omega)) s s1 first hf hsp
    rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hloop
    simp only [Std.Legacy.Range.size] at hloop
    rw [show (n - 1 + 1 - 1) / 1 = n - 1 by omega] at hloop
    let P : Nat → StateID → Builder → Prop := fun _ _ st => Builder.SparseSorted st.states
    suffices hP : P (1 + (n - 1)) e s' from hP
    refine Compiler.forIn_range'_ok _ P n ?_ (n - 1) 1 first.end s1 e s' (by omega) hc0 hloop
    intro i e0 st hi hC r st' hbody
    rw [Compiler.bind_ok] at hbody
    obtain ⟨c, st2, hc, hbody⟩ := hbody
    rw [Compiler.bind_ok] at hbody
    obtain ⟨u, st3, hp, hpure⟩ := hbody
    rw [Compiler.pure_ok] at hpure
    obtain ⟨hr, hst'⟩ := hpure
    subst hr; subst hst'
    refine ⟨c.end, rfl, ?_⟩
    show Builder.SparseSorted st'.states
    rw [Builder.patch_states hp]
    exact (hit _ (hidx i hi) st st2 c hc hC).patchAt _ _

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.Compiler.cConcat_sparse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Compiler.cConcat_sparse

/-- `cFail`: a state with no moves; nothing reaches the exit. -/
theorem Compiler.cFail_compiled (lm : LookMatcher) (hay : ByteArray) (hs : Nat) {s s' : Builder}
    {r : ThompsonRef} (h : Compiler.cFail s = .ok (r, s')) :
    Builder.CompiledS lm hay hs (fun _ _ => False) s s' r := by
  unfold Compiler.cFail at h
  rw [Compiler.bind_ok] at h
  obtain ⟨id, s1, h1, h2⟩ := h
  rw [Compiler.pure_ok] at h2
  obtain ⟨hr, hs'⟩ := h2
  subst hr; subst hs'
  rw [Builder.addFail_eq] at h1
  obtain ⟨hst, hid, hrev, hlm⟩ := Builder.addSpec_ok h1
  refine ⟨?_, fun hsp => by rw [hst]; exact hsp.push (fun ts h => by cases h)⟩
  have hsz : s'.states.size = s.states.size + 1 := by simp [hst]
  have hget : s'.states[id.asUsize]? = some Builder.State.fail := by simp [hst, hid]
  refine ⟨by omega, ?_, hrev, hlm, ?_⟩
  · intro u hu; simp [hst, Array.getElem?_push, show u ≠ s.states.size by omega]
  · have hin : Builder.InRange s.states.size s'.states.size id := by
      unfold Builder.InRange; omega
    refine ⟨by omega, hin, hin, ?_, ?_, ?_⟩
    · intro ts hc; rw [hget] at hc; cases hc
    · intro t u h1 h2 st hst' n hn
      have hu : u = id.asUsize := by omega
      subst hu
      rw [Builder.patchAt_getElem?] at hst'
      simp [hget, Builder.patchState] at hst'
      subst hst'
      simp [Builder.State.succs] at hn
    · intro t sts' ht hag s e
      have h1 : sts'[id.asUsize]? = some Builder.State.fail := by
        rw [hag _ (by omega) (by omega), Builder.patchAt_getElem?]
        simp [hget, Builder.patchState]
      constructor
      · intro hp
        exfalso
        have hx : ∃ y, Builder.Step lm hay hs sts' (id, s) y := by
          cases hp with
          | last _ _ _ h => exact ⟨_, h⟩
          | step _ y _ _ h _ => exact ⟨y, h⟩
        obtain ⟨⟨v, j⟩, hy⟩ := hx
        obtain ⟨st, hst', hv⟩ := hy.succ
        rw [h1] at hst'
        cases hst'
        simp [Builder.State.succs] at hv
      · intro hF; exact hF.elim

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.Compiler.cFail_compiled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Compiler.cFail_compiled

/-- `cByteClass`: an `empty` end state and a sparse start state with one transition per range, all to
the end state. The ranges must be in order for the sparse state to be sorted (`CanonB`). -/
theorem Compiler.cByteClass_hir (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (cls : ClassBytes)
    (p : Properties) (hcls : CanonB cls.ranges) {s s' : Builder} {r : ThompsonRef}
    (h : Compiler.cByteClass cls s = .ok (r, s')) :
    Builder.CompiledS lm hay hs (Matches lm hay hs ⟨.class (.bytes cls), p⟩) s s' r := by
  unfold Compiler.cByteClass at h
  rw [Compiler.bind_ok] at h
  obtain ⟨id0, s1, h1, h⟩ := h
  rw [Compiler.bind_ok] at h
  obtain ⟨id1, s2, h2, h3⟩ := h
  rw [Compiler.pure_ok] at h3
  obtain ⟨hr, hs'⟩ := h3
  subst hr; subst hs'
  rw [Builder.addEmpty_eq] at h1
  rw [Builder.addSparse_eq] at h2
  obtain ⟨hst1, hid0, hrev1, hlm1⟩ := Builder.addSpec_ok h1
  obtain ⟨hst2, hid1, hrev2, hlm2⟩ := Builder.addSpec_ok h2
  have hsz1 : s1.states.size = s.states.size + 1 := by simp [hst1]
  have hsz2 : s'.states.size = s.states.size + 2 := by simp [hst2, hsz1]
  have hg0 : s'.states[id0.asUsize]? = some (Builder.State.empty .ZERO) := by
    simp [hst2, hst1, hid0, Array.getElem?_push]
  have hg1 : s'.states[id1.asUsize]? = some (Builder.State.sparse
      (cls.ranges.map fun r => { start := r.start, «end» := r.end, next := id0 })) := by
    rw [hst2, hid1, Array.getElem?_push_size]
  have hne : id0.asUsize ≠ id1.asUsize := by omega
  have e0 : Builder.InRange s.states.size s'.states.size id0 := by unfold Builder.InRange; omega
  have e1 : Builder.InRange s.states.size s'.states.size id1 := by unfold Builder.InRange; omega
  have hC : Builder.Compiled lm hay hs (fun a b => ∃ x, BytesAt hay a [x] ∧ cls.Has x ∧ b = a + 1)
      s s' ⟨id1, id0⟩ := by
    refine ⟨by omega, ?_, by rw [hrev2, hrev1], by rw [hlm2, hlm1], ?_⟩
    · intro u hu
      rw [hst2, hst1]
      simp [Array.getElem?_push, show u ≠ s.states.size by omega,
        show u ≠ s.states.size + 1 by omega]
    · refine ⟨by omega, e1, e0, ?_, ?_, ?_⟩
      · intro ts hc; rw [hg0] at hc; cases hc
      · intro t u h1 h2 st hst n hn
        rw [Builder.patchAt_getElem?] at hst
        by_cases hu : u = id0.asUsize
        · subst hu
          simp [hg0, Builder.patchState] at hst
          subst hst
          simp [Builder.State.succs] at hn
          exact Or.inr hn
        · have hu1 : u = id1.asUsize := by omega
          subst hu1
          simp [hne, hg1] at hst
          subst hst
          simp [Builder.State.succs] at hn
          obtain ⟨tr, -, rfl⟩ := hn
          exact Or.inl e0
      · intro t sts' ht hag a e
        have hk0 : sts'[id0.asUsize]? = some (Builder.State.empty t) := by
          rw [hag _ (by omega) (by omega), Builder.patchAt_getElem?]
          simp [hg0, Builder.patchState]
        have hk1 : sts'[id1.asUsize]? = some (Builder.State.sparse
            (cls.ranges.map fun r => { start := r.start, «end» := r.end, next := id0 })) := by
          rw [hag _ (by omega) (by omega), Builder.patchAt_getElem?]
          simp [hne, hg1]
        have hne0 : id0 ≠ t := fun h => ht (h ▸ e0)
        have hne1 : id1 ≠ t := fun h => ht (h ▸ e1)
        have hone : ∀ a', Builder.PathTo lm hay hs sts' t (id0, a') e ↔ e = a' := by
          intro a'
          rw [Builder.PathTo.single hne0, Builder.step_empty_iff hk0]
          intro y hy
          obtain ⟨st, hst, hv⟩ := hy.succ
          rw [hk0] at hst
          cases hst
          simpa [Builder.State.succs] using hv
        constructor
        · intro hp
          cases hp with
          | last _ _ _ hst =>
            exfalso
            obtain ⟨b, tr, htr, hnext, -⟩ := (Builder.step_sparse_iff hk1).1 hst
            simp only [Array.toList_map, List.mem_map] at htr
            obtain ⟨r, -, rfl⟩ := htr
            exact hne0 hnext
          | step _ y _ _ hst h2 =>
            obtain ⟨v, j⟩ := y
            obtain ⟨b, tr, htr, hnext, hb, h1, h2', hj⟩ := (Builder.step_sparse_iff hk1).1 hst
            simp only [Array.toList_map, List.mem_map] at htr
            obtain ⟨r, hr, rfl⟩ := htr
            simp only at hnext
            subst hnext; subst hj
            exact ⟨b, hb, ⟨r, hr, h1, h2'⟩, (hone _).1 h2⟩
        · rintro ⟨b, hb, ⟨r, hr, h1, h2'⟩, he⟩
          refine .step (id1, a) (id0, a + 1) e hne1 ?_ ((hone _).2 he)
          exact (Builder.step_sparse_iff hk1).2 ⟨b, ⟨r.start, r.end, id0⟩,
    by rw [Array.toList_map]; exact List.mem_map.2 ⟨r, hr, rfl⟩, rfl, hb, h1, h2', rfl⟩
  refine ⟨hC.congr (fun a b => matches_classBytes_iff.symm), fun hsp => ?_⟩
  rw [hst2, hst1]
  exact (hsp.push (fun ts h => by cases h)).push
    (fun ts h => by cases h; exact Builder.sortedTrans_of_canonB _ hcls _)

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.Compiler.cByteClass_hir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Compiler.cByteClass_hir

/-- `cLiteral`: the bytes one after the other (a forward builder). -/
theorem Compiler.cLiteral_hir (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (lit : Literal)
    (p : Properties) {s s' : Builder} {r : ThompsonRef} (hrev : s.reverse = false)
    (h : Compiler.cLiteral lit.bytes s = .ok (r, s')) :
    Builder.CompiledS lm hay hs (Matches lm hay hs ⟨.literal lit, p⟩) s s' r := by
  unfold Compiler.cLiteral at h
  have hn : (lit.bytes.data.toList.map (Compiler.oneByte p)).length = lit.bytes.size := by simp
  have hit : ∀ (i : Nat) (hi : i < lit.bytes.size) (a a' : Builder) (ra : ThompsonRef),
      a.reverse = false → Compiler.cRange lit.bytes[i]! lit.bytes[i]! a = .ok (ra, a') →
      Builder.Compiled lm hay hs (Matches lm hay hs
        ((lit.bytes.data.toList.map (Compiler.oneByte p))[i]'(by omega))) a a' ra := by
    intro i hi a a' ra _ hrun
    refine (Compiler.cRange_compiled lm hay hs _ _ hrun).congr (fun x y => ?_)
    have hget : (lit.bytes.data.toList.map (Compiler.oneByte p))[i]'(by omega) =
        Compiler.oneByte p lit.bytes[i]! := by
      rw [getElem!_pos lit.bytes i hi]
      simp [ByteArray.getElem_eq_getElem_data]
    rw [hget, Compiler.oneByte, matches_literal_iff]
    constructor
    · rintro ⟨z, h1, h2, h3, rfl⟩
      have : z = lit.bytes[i]! := UInt8.le_antisymm h2 h1
      subst this
      exact ⟨h3, rfl⟩
    · rintro ⟨h1, rfl⟩
      exact ⟨_, UInt8.le_refl _, UInt8.le_refl _, h1, rfl⟩
  have hC := Compiler.cConcat_compiled lm hay hs lit.bytes.size
    (fun i => Compiler.cRange lit.bytes[i]! lit.bytes[i]!)
    (lit.bytes.data.toList.map (Compiler.oneByte p)) hn hit hrev h
  refine ⟨hC.congr (fun a b => ?_),
    Compiler.cConcat_sparse lit.bytes.size _ (fun i hi a a' ra hrun => Compiler.cRange_sparse _ _ hrun) h⟩
  rw [Compiler.matchesSeq_oneByte, matches_literal_iff]
  simp

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.Compiler.cLiteral_hir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Compiler.cLiteral_hir

namespace Builder

theorem addUnion_eq (alts : Array StateID) : Builder.addUnion alts = addSpec (.union alts) := rfl

/-- A successful `patch` (of any state) keeps the direction and the look matcher, and sets the exit
edge as `patchAt` says. -/
theorem patch_meta {f t : StateID} {s s2 : Builder} {a : Unit}
    (h : Builder.patch f t s = .ok (a, s2)) :
    s2.states = patchAt s.states f t ∧ s2.reverse = s.reverse ∧ s2.lookMatcher = s.lookMatcher := by
  unfold Builder.patch at h
  dsimp only at h
  split at h
  all_goals simp only [Bind.bind, Except.bind, pure, Except.pure] at h
  all_goals (repeat' (split at h))
  all_goals first
    | (cases h; done)
    | (injection h with h; injection h with _ h2; rw [← h2]; refine ⟨?_, rfl, rfl⟩
       unfold patchAt; congr 1)

theorem CompiledS.congr {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {R R' : Nat → Nat → Prop}
    {s s' : Builder} {r : ThompsonRef} (h : CompiledS lm hay hs R s s' r)
    (hR : ∀ a b, R a b ↔ R' a b) : CompiledS lm hay hs R' s s' r :=
  ⟨h.1.congr hR, h.2⟩

/-- One more member of an open union: compiled after the union fragment, then `patch un c.start`
and `patch c.end en`. -/
theorem CompiledS.unionStep {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {R1 R2 : Nat → Nat → Prop}
    {s st st2 st3 st4 : Builder} {un en : StateID} {c : ThompsonRef} {a1 a2 : Unit}
    (hP : CompiledS lm hay hs R1 s st ⟨un, en⟩)
    (hU : UnionOK st.states un en s.states.size st.states.size) (hrv : st.reverse = false)
    (hC : CompiledS lm hay hs R2 st st2 c)
    (hp1 : Builder.patch un c.start st2 = .ok (a1, st3))
    (hp2 : Builder.patch c.end en st3 = .ok (a2, st4)) :
    CompiledS lm hay hs (fun a b => R1 a b ∨ R2 a b) s st4 ⟨un, en⟩ ∧ st4.reverse = false ∧
      UnionOK st4.states un en s.states.size st4.states.size := by
  obtain ⟨hs3, hr3, hl3⟩ := patch_meta hp1
  obtain ⟨hs4, hr4, hl4⟩ := patch_meta hp2
  have hfr := hP.1.frag
  have hcf := hC.1.frag
  have hu_mem : InRange s.states.size st.states.size un := hfr.start_mem
  have he_mem : InRange s.states.size st.states.size en := hfr.end_mem
  have hc_end : InRange st.states.size st2.states.size c.end := hcf.end_mem
  have hagA : ∀ i, s.states.size ≤ i → i < st.states.size → st2.states[i]? = st.states[i]? :=
    fun i _ h => hC.1.frame i h
  have fu : Frag lm hay hs st2.states ⟨un, en⟩ s.states.size st.states.size R1 :=
    hfr.mono hC.1.grows hagA
  have hU2 : UnionOK st2.states un en s.states.size st.states.size :=
    hU.mono hu_mem he_mem hagA
  obtain ⟨alts, hZu⟩ := hU2.1
  have hsz4 : st4.states.size = st2.states.size := by rw [hs4, hs3]; simp [patchAt_size]
  have hne : c.end.asUsize ≠ un.asUsize := by unfold InRange at hu_mem hc_end; omega
  have hX := Frag.union_step (X := st4.states) fu hcf hU2 hZu (Or.inl ⟨rfl, rfl, rfl⟩)
    (by rw [hsz4]) (fun i hi => by rw [hs4, hs3]; exact patchAt_patchAt_ne hi)
    ⟨alts.push c.start, by
      rw [hs4, hs3, patchAt_getElem?, patchAt_getElem?]
      simp [hne, hZu, patchState], by simp⟩
  have hrs : st4.reverse = false := by rw [hr4, hr3, hC.1.reverse_eq]; exact hrv
  rw [← hsz4] at hX
  refine ⟨⟨⟨?_, ?_, ?_, ?_, hX.1⟩, ?_⟩, hrs, hX.2⟩
  · have := hP.1.grows; have := hC.1.grows; omega
  · intro i hi
    have h1 : un.asUsize ≠ i := by unfold InRange at hu_mem; omega
    have h2 : c.end.asUsize ≠ i := by unfold InRange at hc_end; have := hP.1.grows; omega
    have h3 := hP.1.frame i hi
    rw [hs4, hs3, patchAt_getElem?, patchAt_getElem?]
    simp only [h1, h2, ite_false]
    rw [hC.1.frame i (by have := hP.1.grows; omega), h3]
  · rw [hr4, hr3, hC.1.reverse_eq, hP.1.reverse_eq]
  · rw [hl4, hl3, hC.1.lookMatcher_eq, hP.1.lookMatcher_eq]
  · intro hsp
    rw [hs4, hs3]
    exact ((hC.2 (hP.2 hsp)).patchAt _ _).patchAt _ _

/-- A `for` loop over a list in the builder monad that never exits early keeps an invariant that
is indexed by the position in `L`. -/
theorem forIn_list_ok {α β : Type} (f : α → β → BuilderM (ForInStep β)) (P : Nat → β → Builder → Prop)
    (L : List α) (hstep : ∀ (i : Nat) (m : α) (b : β) (st : Builder), L[i]? = some m → P i b st →
      ∀ r st', f m b st = .ok (r, st') → ∃ b', r = .yield b' ∧ P (i + 1) b' st') :
    ∀ (l : List α) (k : Nat) (b : β) (st : Builder) (b' : β) (st' : Builder),
      (∀ j, l[j]? = L[k + j]?) → P k b st → forIn l b f st = .ok (b', st') →
        P (k + l.length) b' st' := by
  intro l
  induction l with
  | nil =>
    intro k b st b' st' _ hP h
    simp only [List.forIn_nil] at h
    obtain ⟨h1, h2⟩ := Compiler.pure_ok.1 h
    subst h1; subst h2; exact hP
  | cons x l ih =>
    intro k b st b' st' hl hP h
    rw [List.forIn_cons, Compiler.bind_ok] at h
    obtain ⟨r, st1, hf, h⟩ := h
    have hx : L[k]? = some x := by simpa using (hl 0).symm
    obtain ⟨a', hr, hP'⟩ := hstep k x b st hx hP r st1 hf
    subst hr
    simp only at h
    have := ih (k + 1) a' st1 b' st' (fun j => by
      have := hl (j + 1)
      rw [show k + 1 + j = k + (j + 1) by omega]; simpa using this) hP' h
    rw [List.length_cons, show k + (l.length + 1) = k + 1 + l.length by omega]
    exact this

end Builder

theorem Compiler.toSubarray_two (it : Array (BuilderM ThompsonRef)) (h2 : 2 ≤ it.size) :
    (it.toSubarray 2).toList = it.toList.drop 2 := by
  simp only [Subarray.toList_eq, Array.toSubarray, h2, dite_true]
  simp
  show List.take (it.size - 2) (List.drop 2 it.toList) = _
  exact List.take_of_length_le (by simp)

/-- `cAltIter` against the HIR `Hir.alternation`: the members `subs`, each compiled by the same-index
entry of `it` (`hit`, from any forward builder). -/
theorem Compiler.cAltIter_hir (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (subs : Array Hir)
    (p : Properties) (it : Array (BuilderM ThompsonRef)) (hn : it.size = subs.size)
    (hit : ∀ (i : Nat) (hi : i < subs.size) (m : BuilderM ThompsonRef) (a a' : Builder) (ra : ThompsonRef),
      it[i]? = some m → a.reverse = false → m a = .ok (ra, a') →
      Builder.CompiledS lm hay hs (Matches lm hay hs subs[i]) a a' ra)
    {s s' : Builder} {r : ThompsonRef} (hrev : s.reverse = false)
    (h : Compiler.cAltIter it s = .ok (r, s')) :
    Builder.CompiledS lm hay hs (Matches lm hay hs ⟨.alternation subs, p⟩) s s' r := by
  have hAlt : ∀ a b, Matches lm hay hs ⟨.alternation subs, p⟩ a b ↔
      ∃ i, ∃ hi : i < subs.size, Matches lm hay hs subs[i] a b := by
    intro a b
    rw [matches_alternation_iff]
    constructor
    · rintro ⟨x, hx, hm⟩
      obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.1 (Array.mem_toList_iff.1 hx)
      exact ⟨i, hi, hm⟩
    · rintro ⟨i, hi, hm⟩
      exact ⟨subs[i], Array.mem_toList_iff.2 (Array.getElem_mem hi), hm⟩
  unfold Compiler.cAltIter at h
  rcases h0 : it[0]? with _ | m0
  · rw [h0] at h
    simp only at h
    have hsz0 : subs.size = 0 := by
      have := Array.getElem?_eq_none_iff.1 h0
      omega
    refine (Compiler.cFail_compiled lm hay hs h).congr (fun a b => ?_)
    rw [hAlt]
    constructor
    · intro hf; exact hf.elim
    · rintro ⟨i, hi, -⟩; omega
  · rw [h0] at h
    simp only at h
    rw [Compiler.bind_ok] at h
    obtain ⟨first, s1, hf, h⟩ := h
    have hi0 : 0 < subs.size := by
      have := (Array.getElem?_eq_some_iff.1 h0).1
      omega
    have C0 := hit 0 hi0 m0 s s1 first h0 hrev hf
    have hrev1 : s1.reverse = false := by rw [C0.1.reverse_eq]; exact hrev
    rcases h1 : it[1]? with _ | m1
    · rw [h1] at h
      simp only at h
      rw [Compiler.pure_ok] at h
      obtain ⟨hr, hs'⟩ := h
      subst hr; subst hs'
      have hsz1 : subs.size = 1 := by
        have := Array.getElem?_eq_none_iff.1 h1
        omega
      refine C0.congr (fun a b => ?_)
      rw [hAlt]
      constructor
      · intro hm; exact ⟨0, hi0, hm⟩
      · rintro ⟨i, hi, hm⟩
        have : i = 0 := by omega
        subst this
        exact hm
    · rw [h1] at h
      simp only at h
      rw [Compiler.bind_ok] at h
      obtain ⟨second, s2, hs2, h⟩ := h
      rw [Compiler.bind_ok] at h
      obtain ⟨un, s3, hu, h⟩ := h
      rw [Compiler.bind_ok] at h
      obtain ⟨en, s4, he, h⟩ := h
      rw [Compiler.bind_ok] at h
      obtain ⟨_, s5, hp1, h⟩ := h
      rw [Compiler.bind_ok] at h
      obtain ⟨_, s6, hp2, h⟩ := h
      rw [Compiler.bind_ok] at h
      obtain ⟨_, s7, hp3, h⟩ := h
      rw [Compiler.bind_ok] at h
      obtain ⟨_, s8, hp4, h⟩ := h
      rw [Compiler.bind_ok] at h
      obtain ⟨_, s9, hloop, h⟩ := h
      rw [Compiler.pure_ok] at h
      obtain ⟨hr, hs'⟩ := h
      subst hr; subst hs'
      have hi1 : 1 < subs.size := by
        have := (Array.getElem?_eq_some_iff.1 h1).1
        omega
      have C1 := hit 1 hi1 m1 s1 s2 second h1 hrev1 hs2
      have hrev2 : s2.reverse = false := by rw [C1.1.reverse_eq]; exact hrev1
      rw [Builder.addUnion_eq] at hu
      obtain ⟨hst3, hid3, hrev3, hlm3⟩ := Builder.addSpec_ok hu
      rw [Builder.addEmpty_eq] at he
      obtain ⟨hst4, hid4, hrev4, hlm4⟩ := Builder.addSpec_ok he
      obtain ⟨hs5, hr5, hl5⟩ := Builder.patch_meta hp1
      obtain ⟨hs6, hr6, hl6⟩ := Builder.patch_meta hp2
      obtain ⟨hs7, hr7, hl7⟩ := Builder.patch_meta hp3
      obtain ⟨hs8, hr8, hl8⟩ := Builder.patch_meta hp4
      -- the ranges
      have f0 := C0.1.frag
      have f1 := C1.1.frag
      have e0s := f0.start_mem
      have e1s := f1.start_mem
      have e0e := f0.end_mem
      have e1e := f1.end_mem
      unfold Builder.InRange at e0s e1s e0e e1e
      have hg0 := C0.1.grows
      have hg1 := C1.1.grows
      have hsz3 : s3.states.size = s2.states.size + 1 := by simp [hst3]
      have hsz4 : s4.states.size = s2.states.size + 2 := by simp [hst4, hsz3]
      have hZu : s4.states[un.asUsize]? = some (Builder.State.union #[]) := by
        rw [hid3]
        simp [hst4, hst3, Array.getElem?_push]
      have hZe : s4.states[en.asUsize]? = some (Builder.State.empty .ZERO) := by
        rw [hid4, hst4, Array.getElem?_push_size]
      have hag4 : ∀ i, i < s2.states.size → s4.states[i]? = s2.states[i]? := by
        intro i hi
        simp [hst4, hst3, Array.getElem?_push, show i ≠ s2.states.size by omega]
        intro h; omega
      have hag0 : ∀ i, s.states.size ≤ i → i < s1.states.size → s4.states[i]? = s1.states[i]? :=
        fun i _ hi => (hag4 i (by omega)).trans (C1.1.frame i hi)
      have hag1 : ∀ i, s1.states.size ≤ i → i < s2.states.size → s4.states[i]? = s2.states[i]? :=
        fun i _ hi => hag4 i hi
      have hlo : s.states.size + 2 ≤ s2.states.size := by omega
      have hx : StateID.ZERO.asUsize ≠ un.asUsize := by
        rw [hid3]; show 0 ≠ _; omega
      obtain ⟨nilF, nilU⟩ := Builder.Frag.unionNil (lm := lm) (hay := hay) (hs := hs) (n := s2.states.size)
        hZu hZe hid3 (by rw [hid4, hsz3]) (by omega) hx
      have f0' := f0.mono (sts2 := s4.states) (by omega) hag0
      have f1' := f1.mono (sts2 := s4.states) (by omega) hag1
      -- the first union step: member 1 joins the empty union
      have hne2 : second.end.asUsize ≠ un.asUsize := by rw [hid3]; omega
      have hne1 : first.end.asUsize ≠ un.asUsize := by rw [hid3]; omega
      have hne12 : first.end.asUsize ≠ second.end.asUsize := by omega
      have hX1u : (Builder.patchAt (Builder.patchAt s4.states un second.start) second.end en)[un.asUsize]? =
          some (Builder.State.union #[second.start]) := by
        rw [Builder.patchAt_getElem?, Builder.patchAt_getElem?]
        simp [hne2, hZu, Builder.patchState]
      obtain ⟨st1F, st1U⟩ := Builder.Frag.union_step
        (X := Builder.patchAt (Builder.patchAt s4.states un second.start) second.end en)
        nilF f1' nilU hZu (Or.inr ⟨rfl, rfl, rfl⟩) (by simp [Builder.patchAt_size])
        (fun i hi => Builder.patchAt_patchAt_ne hi)
        ⟨#[second.start], hX1u, by simp⟩
      -- the second: member 0 joins
      have hS8 : s8.states = Builder.patchAt (Builder.patchAt (Builder.patchAt (Builder.patchAt s4.states un
          first.start) first.end en) un second.start) second.end en := by
        rw [hs8, hs7, hs6, hs5]
      have hsz8 : s8.states.size = s2.states.size + 2 := by
        rw [hS8]; simp [Builder.patchAt_size, hsz4]
      have f0'' := f0'.mono (sts2 := Builder.patchAt (Builder.patchAt s4.states un second.start) second.end en)
        (by simp [Builder.patchAt_size, hsz4]; omega) (fun i hi1 hi2 => by
          rw [Builder.patchAt_getElem?, Builder.patchAt_getElem?]
          have h1 : second.end.asUsize ≠ i := by omega
          have h2 : un.asUsize ≠ i := by rw [hid3]; omega
          simp [h1, h2])
      obtain ⟨st2F, st2U⟩ := Builder.Frag.union_step (X := s8.states) st1F f0'' st1U hX1u
        (Or.inr ⟨rfl, rfl, rfl⟩) (by rw [hS8]; simp [Builder.patchAt_size])
        (fun i hi => by rw [hS8]; exact Builder.patch4_comm hi hne12)
        ⟨#[first.start, second.start], by
          rw [hS8]
          simp only [Builder.patchAt_getElem?]
          simp [hne1, hne2, hZu, Builder.patchState], by simp [or_comm]⟩
      -- the invariant of the loop: the first `k` members are in the union
      let PP : Nat → Builder → Prop := fun k st =>
        Builder.CompiledS lm hay hs (fun a b => ∃ i, ∃ hi : i < subs.size, i < k ∧
          Matches lm hay hs subs[i] a b) s st ⟨un, en⟩ ∧ st.reverse = false ∧
        Builder.UnionOK st.states un en s.states.size st.states.size
      have hbase : PP 2 s8 := by
        have hR2 : ∀ a b, ((False ∨ Matches lm hay hs subs[1] a b) ∨ Matches lm hay hs subs[0] a b) ↔
            ∃ i, ∃ hi : i < subs.size, i < 2 ∧ Matches lm hay hs subs[i] a b := by
          intro a b
          constructor
          · rintro ((h | h) | h)
            · exact h.elim
            · exact ⟨1, hi1, by omega, h⟩
            · exact ⟨0, hi0, by omega, h⟩
          · rintro ⟨i, hi, hlt, hm⟩
            rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
            · exact Or.inr hm
            · exact Or.inl (Or.inr hm)
        have st2F' := st2F
        rw [← hsz8] at st2F'
        have hrs8 : s8.reverse = s.reverse := by
          rw [hr8, hr7, hr6, hr5, hrev4, hrev3, C1.1.reverse_eq, C0.1.reverse_eq]
        refine ⟨⟨⟨?_, ?_, hrs8, ?_, st2F'.congr hR2⟩, ?_⟩, by rw [hrs8]; exact hrev, ?_⟩
        · omega
        · intro i hi
          have h1 : un.asUsize ≠ i := by rw [hid3]; omega
          have h2 : first.end.asUsize ≠ i := by omega
          have h3 : second.end.asUsize ≠ i := by omega
          rw [hS8]
          simp only [Builder.patchAt_getElem?]
          simp only [h1, h2, h3, ite_false]
          rw [hag4 i (by omega), C1.1.frame i (by omega), C0.1.frame i hi]
        · rw [hl8, hl7, hl6, hl5, hlm4, hlm3, C1.1.lookMatcher_eq, C0.1.lookMatcher_eq]
        · intro hsp
          rw [hS8, hst4, hst3]
          exact (((((((C1.2 (C0.2 hsp)).push (fun ts h => by cases h)).push
            (fun ts h => by cases h)).patchAt _ _).patchAt _ _).patchAt _ _).patchAt _ _)
        · rw [← hsz8] at st2U
          exact st2U
      have hit2 : 2 ≤ it.size := by omega
      rw [Subarray.forIn_eq_forIn_toList, Compiler.toSubarray_two it hit2] at hloop
      have hfin := Builder.forIn_list_ok
        (fun (m : BuilderM ThompsonRef) (_ : PUnit) => (do
          let compiled ← m
          Builder.patch un compiled.start
          Builder.patch compiled.end en
          pure (ForInStep.yield PUnit.unit) : BuilderM (ForInStep PUnit)))
        (fun i _ st => PP (2 + i) st) (it.toList.drop 2) ?_ (it.toList.drop 2) 0 PUnit.unit s8 _ s'
        (fun j => by simp) (by simpa using hbase) hloop
      · have hlen : 2 + (0 + (it.toList.drop 2).length) = subs.size := by simp; omega
        rw [hlen] at hfin
        refine hfin.1.congr (fun a b => ?_)
        rw [hAlt]
        constructor
        · rintro ⟨i, hi, -, hm⟩; exact ⟨i, hi, hm⟩
        · rintro ⟨i, hi, hm⟩; exact ⟨i, hi, hi, hm⟩
      · intro i m b st hmem hP r st' hf
        have hmem' : it[2 + i]? = some m := by
          rw [List.getElem?_drop] at hmem
          simpa using hmem
        have hlt : 2 + i < subs.size := by
          have := (Array.getElem?_eq_some_iff.1 hmem').1
          omega
        rw [Compiler.bind_ok] at hf
        obtain ⟨c, st2, hc, hf⟩ := hf
        rw [Compiler.bind_ok] at hf
        obtain ⟨_, st3, hq1, hf⟩ := hf
        rw [Compiler.bind_ok] at hf
        obtain ⟨_, st4, hq2, hf⟩ := hf
        rw [Compiler.pure_ok] at hf
        obtain ⟨hr, hst'⟩ := hf
        subst hst'
        have C := hit (2 + i) hlt m st st2 c hmem' hP.2.1 hc
        obtain ⟨hC', hrs, hU'⟩ := Builder.CompiledS.unionStep hP.1 hP.2.2 hP.2.1 C hq1 hq2
        refine ⟨PUnit.unit, hr, hC'.congr (fun a b => ?_), hrs, hU'⟩
        constructor
        · rintro (⟨j, hj, hjl, hm⟩ | hm)
          · exact ⟨j, hj, by omega, hm⟩
          · exact ⟨2 + i, hlt, by omega, hm⟩
        · rintro ⟨j, hj, hjl, hm⟩
          by_cases hj2 : j < 2 + i
          · exact Or.inl ⟨j, hj, hj2, hm⟩
          · obtain rfl : j = 2 + i := by omega
            exact Or.inr hm

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.Compiler.cAltIter_hir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Compiler.cAltIter_hir

namespace Builder

/-- A successful `addCaptureStart` pushes a `captureStart` state (the port's `addCaptureStart` also
records the group's name in `captures` first). -/
theorem addCaptureStart_ok {next : StateID} {gi : UInt32} {name : Option String} {s s' : Builder}
    {id : StateID} (h : Builder.addCaptureStart next gi name s = .ok (id, s')) :
    (∃ pid g, s'.states = s.states.push (.captureStart pid g next)) ∧ id.asUsize = s.states.size ∧
      s'.reverse = s.reverse ∧ s'.lookMatcher = s.lookMatcher := by
  unfold Builder.addCaptureStart at h
  simp only [Bind.bind, Except.bind, pure, Except.pure] at h
  split at h <;> (repeat' split at h) <;>
    first
      | (cases h; done)
      | (obtain ⟨h1, h2, h3, h4⟩ := addSpec_ok h; exact ⟨⟨_, _, h1⟩, h2, h3, h4⟩)

/-- A successful `addCaptureEnd` pushes a `captureEnd` state. -/
theorem addCaptureEnd_ok {next : StateID} {gi : UInt32} {s s' : Builder} {id : StateID}
    (h : Builder.addCaptureEnd next gi s = .ok (id, s')) :
    (∃ pid g, s'.states = s.states.push (.captureEnd pid g next)) ∧ id.asUsize = s.states.size ∧
      s'.reverse = s.reverse ∧ s'.lookMatcher = s.lookMatcher := by
  unfold Builder.addCaptureEnd at h
  simp only [Bind.bind, Except.bind, pure, Except.pure] at h
  split at h <;> (repeat' split at h) <;>
    first
      | (cases h; done)
      | (obtain ⟨h1, h2, h3, h4⟩ := addSpec_ok h; exact ⟨⟨_, _, h1⟩, h2, h3, h4⟩)

/-- The only move of a `captureStart` state: to its `next`, reading nothing. -/
theorem step_captureStart_iff {lm : LookMatcher} {hay : ByteArray} {hs : Nat}
    {sts : Array Builder.State} {id t : StateID} {pid : PatternID} {g : SmallIndex} {s e : Nat}
    (h : sts[id.asUsize]? = some (.captureStart pid g t)) :
    Step lm hay hs sts (id, s) (t, e) ↔ e = s := by
  constructor
  · intro hst
    cases hst <;> simp_all
  · rintro rfl; exact .captureStart _ _ _ _ _ h

/-- The only move of a `captureEnd` state: to its `next`, reading nothing. -/
theorem step_captureEnd_iff {lm : LookMatcher} {hay : ByteArray} {hs : Nat}
    {sts : Array Builder.State} {id t : StateID} {pid : PatternID} {g : SmallIndex} {s e : Nat}
    (h : sts[id.asUsize]? = some (.captureEnd pid g t)) :
    Step lm hay hs sts (id, s) (t, e) ↔ e = s := by
  constructor
  · intro hst
    cases hst <;> simp_all
  · rintro rfl; exact .captureEnd _ _ _ _ _ h

/-- Patches at two different states commute. -/
theorem patchAt_comm_getElem? {W : Array Builder.State} {f1 f2 t1 t2 : StateID} {i : Nat}
    (h12 : f1.asUsize ≠ f2.asUsize) :
    (patchAt (patchAt W f1 t1) f2 t2)[i]? = (patchAt (patchAt W f2 t2) f1 t1)[i]? := by
  simp only [patchAt_getElem?]
  by_cases h1 : f1.asUsize = i <;> by_cases h2 : f2.asUsize = i
  · exact absurd (h1.trans h2.symm) h12
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

end Builder

/-- `cCap` against the HIR `Hir.capture`, for every `whichCaptures` setting: the group is transparent. -/
theorem Compiler.cCap_hir (comp : Compiler) (lm : LookMatcher) (hay : ByteArray) (hs : Nat)
    (index : UInt32) (name : Option String) (expr : Hir) (p : Properties)
    (hit : ∀ (a a' : Builder) (ra : ThompsonRef), a.reverse = false → comp.c expr a = .ok (ra, a') →
      Builder.CompiledS lm hay hs (Matches lm hay hs expr) a a' ra)
    {s s' : Builder} {r : ThompsonRef} (hrev : s.reverse = false)
    (h : comp.cCap index name expr s = .ok (r, s')) :
    Builder.CompiledS lm hay hs (Matches lm hay hs ⟨.capture ⟨index, name, expr⟩, p⟩) s s' r := by
  have hkeep : comp.c expr s = .ok (r, s') →
      Builder.CompiledS lm hay hs (Matches lm hay hs ⟨.capture ⟨index, name, expr⟩, p⟩) s s' r :=
    fun hc => (hit s s' r hrev hc).congr (fun a b => (matches_capture_iff (cap := ⟨index, name, expr⟩) (p := p)).symm)
  have hmake : (do
        let start ← Builder.addCaptureStart StateID.ZERO index name
        let inner ← comp.c expr
        let endId ← Builder.addCaptureEnd StateID.ZERO index
        Builder.patch start inner.start
        Builder.patch inner.end endId
        pure ({ start := start, «end» := endId } : ThompsonRef) : BuilderM ThompsonRef) s =
        .ok (r, s') →
      Builder.CompiledS lm hay hs (Matches lm hay hs ⟨.capture ⟨index, name, expr⟩, p⟩) s s' r := by
    intro h
    rw [Compiler.bind_ok] at h
    obtain ⟨start, s1, h1, h⟩ := h
    rw [Compiler.bind_ok] at h
    obtain ⟨inner, s2, h2, h⟩ := h
    rw [Compiler.bind_ok] at h
    obtain ⟨endId, s3, h3, h⟩ := h
    rw [Compiler.bind_ok] at h
    obtain ⟨_, s4, hp1, h⟩ := h
    rw [Compiler.bind_ok] at h
    obtain ⟨_, s5, hp2, h⟩ := h
    rw [Compiler.pure_ok] at h
    obtain ⟨hr, hs'⟩ := h
    subst hr; subst hs'
    obtain ⟨⟨pid1, g1, hst1⟩, hid1, hrev1, hlm1⟩ := Builder.addCaptureStart_ok h1
    obtain ⟨⟨pid3, g3, hst3⟩, hid3, hrev3, hlm3⟩ := Builder.addCaptureEnd_ok h3
    obtain ⟨hs4, hr4, hl4⟩ := Builder.patch_meta hp1
    obtain ⟨hs5, hr5, hl5⟩ := Builder.patch_meta hp2
    have CS := Builder.Compiled.pushSingle (lm := lm) (hay := hay) (hs := hs)
      (R := fun a b => b = a) hst1 hid1 hrev1 hlm1 (fun _ => by simp) (fun _ => rfl)
      (fun t sts' h a b => Builder.step_captureStart_iff h)
    have CI := hit s1 s2 inner (by rw [CS.reverse_eq]; exact hrev) h2
    have CE := Builder.Compiled.pushSingle (lm := lm) (hay := hay) (hs := hs)
      (R := fun a b => b = a) hst3 hid3 hrev3 hlm3 (fun _ => by simp) (fun _ => rfl)
      (fun t sts' h a b => Builder.step_captureEnd_iff h)
    have hag1 : ∀ u, s1.states.size ≤ u → u < s2.states.size → s3.states[u]? = s2.states[u]? :=
      fun u _ hu => CE.frame u hu
    have app1 := Builder.Frag.append CI.1.frag CE.frag hag1
    have hie := CI.1.frag.end_mem
    have hst := CS.frag.start_mem
    unfold Builder.InRange at hie hst
    have hg0 := CS.grows
    have hg1 := CI.1.grows
    have hg2 := CE.grows
    have hag2 : ∀ u, s.states.size ≤ u → u < s1.states.size →
        (Builder.patchAt s3.states inner.end endId)[u]? = s1.states[u]? := by
      intro u h1 h2
      rw [Builder.patchAt_getElem?]
      have : inner.end.asUsize ≠ u := by omega
      simp only [this, ite_false]
      rw [CE.frame u (by omega), CI.1.frame u h2]
    have app2 := Builder.Frag.append CS.frag app1 hag2
    have hsz5 : s'.states.size = s3.states.size := by rw [hs5, hs4]; simp [Builder.patchAt_size]
    have hne : start.asUsize ≠ inner.end.asUsize := by omega
    have hf := app2.mono (sts2 := s'.states) (by omega) (fun u _ _ => by
      rw [hs5, hs4]; exact Builder.patchAt_comm_getElem? hne)
    rw [← hsz5] at hf
    have hf2 := hf.congr (R' := Matches lm hay hs ⟨.capture ⟨index, name, expr⟩, p⟩) (fun a b => by
      refine Iff.trans ?_ (matches_capture_iff (cap := ⟨index, name, expr⟩) (p := p)).symm
      constructor
      · rintro ⟨k, hk, k', hm, hk'⟩
        subst hk; subst hk'; exact hm
      · intro hm; exact ⟨a, rfl, b, hm, rfl⟩)
    refine ⟨⟨by omega, ?_, ?_, ?_, hf2⟩, ?_⟩
    · intro u hu
      have h1 : start.asUsize ≠ u := by omega
      have h2 : inner.end.asUsize ≠ u := by omega
      rw [hs5, hs4]
      simp only [Builder.patchAt_getElem?, h1, h2, ite_false]
      rw [CE.frame u (by omega), CI.1.frame u (by omega), CS.frame u hu]
    · rw [hr5, hr4, hrev3, CI.1.reverse_eq, CS.reverse_eq]
    · rw [hl5, hl4, hlm3, CI.1.lookMatcher_eq, CS.lookMatcher_eq]
    · intro hsp
      have hsp1 : Builder.SparseSorted s1.states := by
        rw [hst1]; exact hsp.push (fun ts h => by cases h)
      have hsp3 : Builder.SparseSorted s3.states := by
        rw [hst3]; exact (CI.2 hsp1).push (fun ts h => by cases h)
      rw [hs5, hs4]
      exact (hsp3.patchAt _ _).patchAt _ _
  unfold Compiler.cCap at h
  rcases hw : comp.config.getWhichCaptures with _ | _ | _
  · rw [hw] at h
    simp only at h
    exact hmake h
  · rw [hw] at h
    simp only at h
    by_cases hidx : index > 0
    · simp only [hidx, ite_true] at h
      exact hkeep h
    · simp only [hidx, ite_false] at h
      exact hmake h
  · rw [hw] at h
    simp only at h
    exact hkeep h

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.Compiler.cCap_hir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Compiler.cCap_hir

namespace Builder

theorem addUnionReverse_eq (alts : Array StateID) :
    Builder.addUnionReverse alts = addSpec (.unionReverse alts) := rfl

end Builder

/-- The three patches and the pushes of `cZeroOrOne`, for any first push that makes an empty union. -/
theorem Compiler.zeroOrOne_core (comp : Compiler) (lm : LookMatcher) (hay : ByteArray) (hs : Nat)
    (expr : Hir) (greedy : Bool) (p : Properties)
    (hit : ∀ (a a' : Builder) (ra : ThompsonRef), a.reverse = false → comp.c expr a = .ok (ra, a') →
      Builder.CompiledS lm hay hs (Matches lm hay hs expr) a a' ra)
    (mk : BuilderM StateID)
    (hmk : ∀ (s : Builder) (id : StateID) (s1 : Builder), mk s = .ok (id, s1) →
      (s1.states = s.states.push (.union #[]) ∨ s1.states = s.states.push (.unionReverse #[])) ∧
      id.asUsize = s.states.size ∧ s1.reverse = s.reverse ∧ s1.lookMatcher = s.lookMatcher)
    {s s' : Builder} {r : ThompsonRef} (hrev : s.reverse = false)
    (h : (do
        let union ← mk
        let compiled ← comp.c expr
        let empty ← Builder.addEmpty
        Builder.patch union compiled.start
        Builder.patch union empty
        Builder.patch compiled.end empty
        pure ({ start := union, «end» := empty } : ThompsonRef) : BuilderM ThompsonRef) s = .ok (r, s')) :
    Builder.CompiledS lm hay hs
      (Matches lm hay hs ⟨.repetition ⟨0, some 1, greedy, expr⟩, p⟩) s s' r := by
  rw [Compiler.bind_ok] at h
  obtain ⟨un, s1, h1, h⟩ := h
  rw [Compiler.bind_ok] at h
  obtain ⟨cr, s2, h2, h⟩ := h
  rw [Compiler.bind_ok] at h
  obtain ⟨em, s3, h3, h⟩ := h
  rw [Compiler.bind_ok] at h
  obtain ⟨_, s4, hp1, h⟩ := h
  rw [Compiler.bind_ok] at h
  obtain ⟨_, s5, hp2, h⟩ := h
  rw [Compiler.bind_ok] at h
  obtain ⟨_, s6, hp3, h⟩ := h
  rw [Compiler.pure_ok] at h
  obtain ⟨hr, hs'⟩ := h
  subst hr; subst hs'
  obtain ⟨hU, hun, hrev1, hlm1⟩ := hmk s un s1 h1
  have hs1 : s1.states.size = s.states.size + 1 := by rcases hU with hU | hU <;> simp [hU]
  have hC := hit s1 s2 cr (by rw [hrev1]; exact hrev) h2
  rw [Builder.addEmpty_eq] at h3
  obtain ⟨hst3, hem, hrev3, hlm3⟩ := Builder.addSpec_ok h3
  have E := Builder.Compiled.pushSingle (lm := lm) (hay := hay) (hs := hs)
    (R := fun a b => b = a) hst3 hem hrev3 hlm3 (fun _ => by simp) (fun _ => rfl)
    (fun t sts' h a b => Builder.step_empty_iff h)
  obtain ⟨hs4, hr4, hl4⟩ := Builder.patch_meta hp1
  obtain ⟨hs5, hr5, hl5⟩ := Builder.patch_meta hp2
  obtain ⟨hs6, hr6, hl6⟩ := Builder.patch_meta hp3
  have hcf := hC.1.frag
  have hag : ∀ u, s1.states.size ≤ u → u < s2.states.size → s3.states[u]? = s2.states[u]? :=
    fun u _ hu => E.frame u hu
  have app := Builder.Frag.append hcf E.frag hag
  have hce := hcf.end_mem
  have hcs := hcf.start_mem
  unfold Builder.InRange at hce hcs
  have hg1 := hC.1.grows
  have hg2 := E.grows
  have hsz3 : s3.states.size = s2.states.size + 1 := by simp [hst3]
  have hszF : s'.states.size = s3.states.size := by
    rw [hs6, hs5, hs4]; simp [Builder.patchAt_size]
  have hceN : ¬ cr.end.asUsize = s.states.size := by omega
  have hunN : un.asUsize ≠ cr.end.asUsize := by omega
  have hX : ∀ i, i ≠ s.states.size → s'.states[i]? = (Builder.patchAt s3.states cr.end em)[i]? := by
    intro i hi
    have hiu : i ≠ un.asUsize := by omega
    rw [hs6, hs5, hs4, Builder.patchAt_patchAt_ne hiu, Builder.patchAt_patchAt_ne hiu]
  have hs1frame : ∀ u, u < s.states.size → s1.states[u]? = s.states[u]? := by
    intro u hu
    rcases hU with hU | hU <;> rw [hU, Array.getElem?_push] <;>
      simp [show u ≠ s.states.size by omega]
  have hs3n : s3.states[s.states.size]? = some (.union #[]) ∨
      s3.states[s.states.size]? = some (.unionReverse #[]) := by
    have e1 : s3.states[s.states.size]? = s1.states[s.states.size]? := by
      have hne : s.states.size ≠ s2.states.size := by omega
      rw [hst3, Array.getElem?_push]
      simp only [hne, ite_false]
      rw [hC.1.frame _ (by omega)]
    rcases hU with hU | hU
    · left; rw [e1, hU]; simp
    · right; rw [e1, hU]; simp
  have hFu : ∃ alts, (s'.states[s.states.size]? = some (.union alts) ∨
      s'.states[s.states.size]? = some (.unionReverse alts)) ∧
      ∀ y, y ∈ alts.toList ↔ y = cr.start ∨ y = em := by
    refine ⟨#[cr.start, em], ?_, by simp⟩
    rw [hs6, hs5, hs4]
    simp only [Builder.patchAt_getElem?, hceN, ite_false, hun, ite_true]
    rcases hs3n with h | h <;> rw [h]
    · left; simp [Builder.patchState]
    · right; simp [Builder.patchState]
  have hb : ∃ x, (Builder.patchAt s3.states cr.end em)[em.asUsize]? = some (.empty x) := by
    refine ⟨.ZERO, ?_⟩
    have hne : cr.end.asUsize ≠ s2.states.size := by omega
    rw [Builder.patchAt_getElem?, hst3, Array.getElem?_push]
    simp [hne, hem]
  rw [hs1] at app
  have hF := Builder.Frag.optional (F := s'.states) (un := un) app hun hb
    (by rw [hszF, Builder.patchAt_size]) hX hFu
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · omega
  · intro u hu
    have hne : cr.end.asUsize ≠ u := by omega
    rw [hX u (by omega), Builder.patchAt_getElem?]
    simp only [hne, ite_false]
    rw [E.frame u (by omega), hC.1.frame u (by omega), hs1frame u hu]
  · rw [hr6, hr5, hr4, hrev3, hC.1.reverse_eq, hrev1]
  · rw [hl6, hl5, hl4, hlm3, hC.1.lookMatcher_eq, hlm1]
  · rw [hszF]
    refine hF.congr (fun a b => ?_)
    rw [matches_repetition_iff]
    constructor
    · rintro (hb | ⟨k, hk, hbk⟩)
      · exact ⟨0, Nat.le_refl _, fun m hm => by omega, rep_zero_iff.2 hb.symm⟩
      · subst hbk
        exact ⟨1, by simp, fun m hm => by cases hm; exact Nat.le_refl _, rep_succ_iff.2 ⟨b, hk, rep_zero_iff.2 rfl⟩⟩
    · rintro ⟨k, hk1, hk2, hr⟩
      have hk3 : k ≤ 1 := hk2 1 rfl
      rcases k with _ | _ | k
      · exact Or.inl (rep_zero_iff.1 hr).symm
      · obtain ⟨m, hm, hr0⟩ := rep_succ_iff.1 hr
        exact Or.inr ⟨m, hm, (rep_zero_iff.1 hr0).symm⟩
      · omega
  · intro hsp
    have hsp1 : Builder.SparseSorted s1.states := by
      rcases hU with hU | hU <;> rw [hU] <;> exact hsp.push (fun ts h => by cases h)
    have hsp3 : Builder.SparseSorted s3.states := by
      rw [hst3]; exact (hC.2 hsp1).push (fun ts h => by cases h)
    rw [hs6, hs5, hs4]
    exact ((hsp3.patchAt _ _).patchAt _ _).patchAt _ _

theorem Compiler.matchesSeq_replicate (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (x : Hir) :
    ∀ (n s e : Nat), MatchesSeq lm hay hs (List.replicate n x) s e ↔ MatchesRep lm hay hs x n s e := by
  intro n
  induction n with
  | zero => intro s e; rw [List.replicate_zero, seq_nil_iff, rep_zero_iff]
  | succ n ih =>
    intro s e
    rw [List.replicate_succ, seq_cons_iff, rep_succ_iff]
    exact exists_congr fun m => and_congr_right fun _ => ih m e

/-- `cConcat`'s sparse half, with the direction tracked: the members are only known to behave from a
forward builder (`cConcat_sparse` has no such hypothesis). The loop over the members is the same loop
as `cConcat_compiled`'s, with the invariant "sorted and forward". After lean-regex's `Loop.introAux`
(correctness/RegexCorrectness/NFA/Semantics/ProofData/Loop.lean): the invariant of an iteration is
carried through every round. -/
theorem Compiler.cConcat_sparse_fwd (n : Nat) (it : Nat → BuilderM ThompsonRef)
    (hit : ∀ (i : Nat) (_ : i < n) (a a' : Builder) (ra : ThompsonRef), a.reverse = false →
      it i a = .ok (ra, a') → a'.reverse = false ∧ (Builder.SparseSorted a.states → Builder.SparseSorted a'.states))
    {s s' : Builder} {r : ThompsonRef} (hrev : s.reverse = false)
    (h : Compiler.cConcat n it s = .ok (r, s')) :
    Builder.SparseSorted s.states → Builder.SparseSorted s'.states := by
  intro hsp
  unfold Compiler.cConcat at h
  by_cases hn0 : n = 0
  · subst hn0
    simp only [beq_self_eq_true, ite_true] at h
    exact Compiler.cEmpty_sparse h hsp
  · simp only [beq_iff_eq, hn0, ite_false] at h
    rw [Compiler.bind_ok] at h
    obtain ⟨b, s0, hb, h⟩ := h
    rw [Compiler.isReverse_run] at hb
    injection hb with hb
    injection hb with hb1 hb2
    simp only [Builder.getReverse, hrev] at hb1
    subst hb1; subst hb2
    simp only [Bool.false_eq_true, ite_false] at h
    rw [Compiler.bind_ok] at h
    obtain ⟨first, s1, hf, h⟩ := h
    rw [Compiler.bind_ok] at h
    obtain ⟨e, s2, hloop, hfin⟩ := h
    rw [Compiler.pure_ok] at hfin
    obtain ⟨hr, hs'⟩ := hfin
    subst hr; subst hs'
    obtain ⟨hr1, hc0⟩ := hit 0 (by omega) s s1 first hrev hf
    rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hloop
    simp only [Std.Legacy.Range.size] at hloop
    rw [show (n - 1 + 1 - 1) / 1 = n - 1 by omega] at hloop
    let P : Nat → StateID → Builder → Prop := fun _ _ st => Builder.SparseSorted st.states ∧ st.reverse = false
    suffices hP : P (1 + (n - 1)) e s' from hP.1
    refine Compiler.forIn_range'_ok _ P n ?_ (n - 1) 1 first.end s1 e s' (by omega) ⟨hc0 hsp, hr1⟩ hloop
    intro i e0 st hi ⟨hC, hrv⟩ r st' hbody
    rw [Compiler.bind_ok] at hbody
    obtain ⟨c, st2, hc, hbody⟩ := hbody
    rw [Compiler.bind_ok] at hbody
    obtain ⟨u, st3, hp, hpure⟩ := hbody
    rw [Compiler.pure_ok] at hpure
    obtain ⟨hr, hst'⟩ := hpure
    subst hr; subst hst'
    refine ⟨c.end, rfl, ?_⟩
    obtain ⟨hr2, hs2⟩ := hit i (by omega) st st2 c hrv hc
    obtain ⟨hp1, hp2, -⟩ := Builder.patch_meta hp
    refine ⟨?_, by rw [hp2, hr2]⟩
    show Builder.SparseSorted st'.states
    rw [hp1]
    exact (hs2 hC).patchAt _ _

/-- `cZeroOrOne` against `expr?` and `expr??`. -/
theorem Compiler.cZeroOrOne_hir (comp : Compiler) (lm : LookMatcher) (hay : ByteArray) (hs : Nat)
    (expr : Hir) (greedy : Bool) (p : Properties)
    (hit : ∀ (a a' : Builder) (ra : ThompsonRef), a.reverse = false → comp.c expr a = .ok (ra, a') →
      Builder.CompiledS lm hay hs (Matches lm hay hs expr) a a' ra)
    {s s' : Builder} {r : ThompsonRef} (hrev : s.reverse = false)
    (h : comp.cZeroOrOne expr greedy s = .ok (r, s')) :
    Builder.CompiledS lm hay hs
      (Matches lm hay hs ⟨.repetition ⟨0, some 1, greedy, expr⟩, p⟩) s s' r := by
  unfold Compiler.cZeroOrOne at h
  cases greedy
  · simp only [Bool.false_eq_true, ite_false] at h
    refine Compiler.zeroOrOne_core comp lm hay hs expr false p hit (Builder.addUnionReverse #[]) ?_ hrev h
    intro s0 id s1 hm
    rw [Builder.addUnionReverse_eq] at hm
    obtain ⟨h1, h2, h3, h4⟩ := Builder.addSpec_ok hm
    exact ⟨Or.inr h1, h2, h3, h4⟩
  · simp only [ite_true] at h
    refine Compiler.zeroOrOne_core comp lm hay hs expr true p hit (Builder.addUnion #[]) ?_ hrev h
    intro s0 id s1 hm
    rw [Builder.addUnion_eq] at hm
    obtain ⟨h1, h2, h3, h4⟩ := Builder.addSpec_ok hm
    exact ⟨Or.inl h1, h2, h3, h4⟩

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.Compiler.cZeroOrOne_hir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Compiler.cZeroOrOne_hir

/-- `cExactly` against `expr{n}`. -/
theorem Compiler.cExactly_hir (comp : Compiler) (lm : LookMatcher) (hay : ByteArray) (hs : Nat)
    (expr : Hir) (n : UInt32) (greedy : Bool) (p : Properties)
    (hit : ∀ (a a' : Builder) (ra : ThompsonRef), a.reverse = false → comp.c expr a = .ok (ra, a') →
      Builder.CompiledS lm hay hs (Matches lm hay hs expr) a a' ra)
    {s s' : Builder} {r : ThompsonRef} (hrev : s.reverse = false)
    (h : comp.cExactly expr n s = .ok (r, s')) :
    Builder.CompiledS lm hay hs
      (Matches lm hay hs ⟨.repetition ⟨n, some n, greedy, expr⟩, p⟩) s s' r := by
  unfold Compiler.cExactly at h
  refine ⟨?_, Compiler.cConcat_sparse_fwd n.toNat _ (fun i _ a a' ra hr hrun =>
    ⟨by rw [(hit a a' ra hr hrun).1.reverse_eq]; exact hr, (hit a a' ra hr hrun).2⟩) hrev h⟩
  refine (Compiler.cConcat_compiled lm hay hs n.toNat (fun _ => comp.c expr)
    (List.replicate n.toNat expr) (by simp) ?_ hrev h).congr (fun a b => ?_)
  · intro i hi a a' ra hr hrun
    simpa using (hit a a' ra hr hrun).1
  · rw [Compiler.matchesSeq_replicate, matches_repetition_iff]
    constructor
    · intro hr
      exact ⟨n.toNat, Nat.le_refl _, fun m hm => by cases hm; exact Nat.le_refl _, hr⟩
    · rintro ⟨k, hk1, hk2, hr⟩
      have := hk2 n rfl
      have hk : k = n.toNat := Nat.le_antisymm this hk1
      subst hk; exact hr

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.Compiler.cExactly_hir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Compiler.cExactly_hir

namespace Compiler

/-- The loop of `cBounded`, `m` optional copies after `p0` (any state of `s0` whose exit is still
open), by induction on `m` from the first copy: the copies are `union`, body, `p0 → union`,
`union → body.start`, `union → E`; the loop's last `end` stays open, and `V`, the array with it patched
to `E`, has the `Builder.Tail` of the copies, whose paths from `q` (the first union, or `E` for `m = 0`)
to `E` are `j ≤ m` copies of `expr`. After lean-regex's `Loop.introAux`
(correctness/RegexCorrectness/NFA/Semantics/ProofData/Loop.lean): the loop is taken one copy at a time,
the invariant being what the rest of the loop gives. -/
theorem bounded_loop (comp : Compiler) (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (expr : Hir)
    (hit : ∀ (a a' : Builder) (ra : ThompsonRef), a.reverse = false → comp.c expr a = .ok (ra, a') →
      Builder.CompiledS lm hay hs (Matches lm hay hs expr) a a' ra)
    (mk : BuilderM StateID)
    (hmk : ∀ (s : Builder) (id : StateID) (s1 : Builder), mk s = .ok (id, s1) →
      (s1.states = s.states.push (.union #[]) ∨ s1.states = s.states.push (.unionReverse #[])) ∧
      id.asUsize = s.states.size ∧ s1.reverse = s.reverse ∧ s1.lookMatcher = s.lookMatcher)
    (E : StateID) :
    ∀ (m k : Nat) (s0 s1 : Builder) (p0 p1 : StateID),
      s0.reverse = false → p0.asUsize < s0.states.size → E.asUsize < s0.states.size →
      forIn (List.range' k m) p0 (fun _ pe => (do
          let union ← mk
          let compiled ← comp.c expr
          Builder.patch pe union
          Builder.patch union compiled.start
          Builder.patch union E
          pure (ForInStep.yield compiled.end) : BuilderM (ForInStep StateID))) s0 = .ok (p1, s1) →
      s0.states.size ≤ s1.states.size ∧ s1.reverse = false ∧ s1.lookMatcher = s0.lookMatcher ∧
      (Builder.SparseSorted s0.states → Builder.SparseSorted s1.states) ∧
      (m = 0 → p1 = p0) ∧ (0 < m → Builder.InRange s0.states.size s1.states.size p1) ∧
      ∃ q, (∀ u, u < s0.states.size →
          (Builder.patchAt s1.states p1 E)[u]? = (Builder.patchAt s0.states p0 q)[u]?) ∧
        (m = 0 → q = E) ∧ (0 < m → q.asUsize = s0.states.size ∧ s0.states.size < s1.states.size) ∧
        Builder.Tail lm hay hs (Builder.patchAt s1.states p1 E) E q s0.states.size s1.states.size
          (fun s e => ∃ j, j ≤ m ∧ MatchesRep lm hay hs expr j s e) := by
  intro m
  induction m with
  | zero =>
    intro k s0 s1 p0 p1 hrev hp0 hE h
    simp only [List.range', List.forIn_nil] at h
    obtain ⟨h1, h2⟩ := pure_ok.1 h
    subst h1; subst h2
    refine ⟨Nat.le_refl _, hrev, rfl, id, fun _ => rfl, fun h => absurd h (by omega), E,
      fun u _ => rfl, fun _ => rfl, fun h => absurd h (by omega), ?_⟩
    refine ⟨by rw [Builder.patchAt_size]; exact Nat.le_refl _, hE, fun u h1 h2 => absurd h2 (by omega), ?_⟩
    intro X _ s e
    constructor
    · rintro (⟨_, rfl⟩ | h)
      · exact ⟨0, Nat.le_refl _, .zero _ _⟩
      · cases h with
        | last _ _ hx _ => exact absurd rfl hx
        | step _ _ _ hx _ _ => exact absurd rfl hx
    · rintro ⟨j, hj, hr⟩
      have : j = 0 := by omega
      subst this
      exact Or.inl ⟨rfl, (rep_zero_iff.1 hr).symm⟩
  | succ m ih =>
    intro k s0 s1 p0 p1 hrev hp0 hE h
    rw [List.range'_succ, List.forIn_cons, bind_ok] at h
    obtain ⟨st, sx, hf, h⟩ := h
    rw [bind_ok] at hf; obtain ⟨U, sa, h1, hf⟩ := hf
    rw [bind_ok] at hf; obtain ⟨B, sb, h2, hf⟩ := hf
    rw [bind_ok] at hf; obtain ⟨_, sc, hp1, hf⟩ := hf
    rw [bind_ok] at hf; obtain ⟨_, sd, hp2, hf⟩ := hf
    rw [bind_ok] at hf; obtain ⟨_, sx, hp3, hf⟩ := hf
    obtain ⟨hst, hsx⟩ := pure_ok.1 hf
    subst hst; subst hsx
    simp only at h
    obtain ⟨hU, hUi, hr1, hl1⟩ := hmk s0 U sa h1
    have hsa : sa.states.size = s0.states.size + 1 := by rcases hU with hU | hU <;> simp [hU]
    have hrevsa : sa.reverse = false := by rw [hr1]; exact hrev
    have hC := hit sa sb B hrevsa h2
    obtain ⟨hs3, hr3, hl3⟩ := Builder.patch_meta hp1
    obtain ⟨hs4, hr4, hl4⟩ := Builder.patch_meta hp2
    obtain ⟨hsx, hrx, hlx⟩ := Builder.patch_meta hp3
    have hCf := hC.1.frag
    have hBe := hCf.end_mem
    have hBs := hCf.start_mem
    unfold Builder.InRange at hBe hBs
    have hg := hC.1.grows
    have szx : sx.states.size = sb.states.size := by
      rw [hsx, hs4, hs3]; simp [Builder.patchAt_size]
    have hsa0 : ∀ u, u < s0.states.size → sa.states[u]? = s0.states[u]? := by
      intro u hu
      rcases hU with hU | hU <;> rw [hU, Array.getElem?_push] <;> simp [show u ≠ s0.states.size by omega]
    have hsx_other : ∀ u, u ≠ p0.asUsize → u ≠ U.asUsize → sx.states[u]? = sb.states[u]? := by
      intro u h1 h2
      rw [hsx, hs4, hs3, Builder.patchAt_getElem?, Builder.patchAt_getElem?, Builder.patchAt_getElem?]
      simp [Ne.symm h1, Ne.symm h2]
    have hsU : sa.states[U.asUsize]? = some (.union #[]) ∨ sa.states[U.asUsize]? = some (.unionReverse #[]) := by
      rcases hU with hU | hU
      · left; rw [hU, hUi]; simp
      · right; rw [hU, hUi]; simp
    have hUx : sx.states[U.asUsize]? = some (.union #[B.start, E]) ∨
        sx.states[U.asUsize]? = some (.unionReverse #[B.start, E]) := by
      have hpU : p0.asUsize ≠ U.asUsize := by omega
      have e1 : sb.states[U.asUsize]? = sa.states[U.asUsize]? := hC.1.frame _ (by omega)
      rw [hsx, hs4, hs3, Builder.patchAt_getElem?, Builder.patchAt_getElem?, Builder.patchAt_getElem?]
      simp only [hpU, ite_false, ite_true, e1]
      rcases hsU with h | h <;> rw [h]
      · left; simp [Builder.patchState]
      · right; simp [Builder.patchState]
    have hrevx : sx.reverse = false := by
      rw [hrx, hr4, hr3, hC.1.reverse_eq, hrevsa]
    obtain ⟨g5, hr_1, hl_1, hsp1, hz, hin, q', hagree, hq0, hq1, hT⟩ :=
      ih (k + 1) sx s1 B.end p1 hrevx (by omega) (by omega) h
    have hVB : ∀ u, sa.states.size ≤ u → u < sb.states.size →
        (Builder.patchAt s1.states p1 E)[u]? = (Builder.patchAt sb.states B.end q')[u]? := by
      intro u h1 h2
      rw [hagree u (by omega), Builder.patchAt_getElem?, Builder.patchAt_getElem?,
        hsx_other u (by omega) (by omega)]
    have hVU : (Builder.patchAt s1.states p1 E)[U.asUsize]? = some (.union #[B.start, E]) ∨
        (Builder.patchAt s1.states p1 E)[U.asUsize]? = some (.unionReverse #[B.start, E]) := by
      rw [hagree U.asUsize (by omega), Builder.patchAt_getElem?]
      have : B.end.asUsize ≠ U.asUsize := by omega
      simp only [this, ite_false]
      exact hUx
    have hq : q' = E ∨ Builder.InRange sx.states.size s1.states.size q' := by
      rcases Nat.eq_zero_or_pos m with hm | hm
      · exact Or.inl (hq0 hm)
      · obtain ⟨a, b⟩ := hq1 hm
        exact Or.inr ⟨by omega, by omega⟩
    refine ⟨by omega, hr_1, ?_, ?_, fun h => absurd h (by omega), ?_, U, ?_, fun h => absurd h (by omega),
      fun _ => ⟨hUi, by omega⟩, ?_⟩
    · rw [hl_1, hlx, hl4, hl3, hC.1.lookMatcher_eq, hl1]
    · intro hsp
      have hsp1' : Builder.SparseSorted sa.states := by
        rcases hU with hU | hU <;> rw [hU] <;> exact hsp.push (fun ts h => by cases h)
      apply hsp1
      rw [hsx, hs4, hs3]
      exact (((hC.2 hsp1').patchAt _ _).patchAt _ _).patchAt _ _
    · intro _
      rcases Nat.eq_zero_or_pos m with hm | hm
      · rw [hz hm]; unfold Builder.InRange; omega
      · have := hin hm; unfold Builder.InRange at this ⊢; omega
    · intro u hu
      rw [hagree u (by omega), Builder.patchAt_getElem?, Builder.patchAt_getElem?]
      have hne : B.end.asUsize ≠ u := by omega
      have hu1 : u ≠ U.asUsize := by omega
      simp only [hne, ite_false]
      rw [hsx, hs4, hs3, Builder.patchAt_getElem?, Builder.patchAt_getElem?, Builder.patchAt_getElem?]
      simp only [Ne.symm hu1, ite_false]
      have e1 := hC.1.frame u (by omega)
      have e2 := hsa0 u hu
      by_cases hp : p0.asUsize = u
      · simp [hp, e1, e2]
      · simp [hp, e1, e2]
    · refine ⟨by rw [Builder.patchAt_size]; omega, by omega, ?_, ?_⟩
      · intro u hu1 hu2 st hst n hn
        by_cases hu : u < sx.states.size
        · by_cases huU : u = U.asUsize
          · rw [huU] at hst
            rcases hVU with h | h <;> rw [h] at hst <;> cases hst <;>
              (simp only [Builder.State.succs,
                  List.mem_cons, List.mem_nil_iff, or_false] at hn
               rcases hn with rfl | rfl
               · left; unfold Builder.InRange; omega
               · right; rfl)
          · rw [hVB u (by omega) (by omega)] at hst
            rcases hCf.closed q' u (by omega) (by omega) st hst n hn with h | h
            · left; unfold Builder.InRange at h ⊢; omega
            · subst h
              rcases hq with h | h
              · right; exact h
              · left; unfold Builder.InRange at h ⊢; omega
        · rcases hT.closed u (by omega) hu2 st hst n hn with h | h
          · left; unfold Builder.InRange at h ⊢; omega
          · right; exact h
      · intro X hX s e
        have hUE : U ≠ E := fun h => by have := congrArg StateID.asUsize h; omega
        have hXU : X[U.asUsize]? = some (.union #[B.start, E]) ∨
            X[U.asUsize]? = some (.unionReverse #[B.start, E]) := by
          rw [hX U.asUsize (by omega) (by omega)]; exact hVU
        have hXB : ∀ u, sa.states.size ≤ u → u < sb.states.size →
            X[u]? = (Builder.patchAt sb.states B.end q')[u]? := by
          intro u h1 h2; rw [hX u (by omega) (by omega), hVB u h1 h2]
        have hreach : Builder.ReachE lm hay hs X E U s e ↔ Builder.PathTo lm hay hs X E (U, s) e :=
          ⟨fun h => h.elim (fun h => absurd h.1 hUE) id, Or.inr⟩
        have hBstart : B.start ≠ E := fun h => by have := congrArg StateID.asUsize h; omega
        have hEY : ¬ Builder.InRange sa.states.size sb.states.size E := by
          unfold Builder.InRange; omega
        have hqY : ¬ Builder.InRange sa.states.size sb.states.size q' := by
          rcases hq with h | h
          · subst h; exact hEY
          · unfold Builder.InRange at h ⊢; omega
        have hY : ∀ u i v j, Builder.InRange sa.states.size sb.states.size u →
            Builder.Step lm hay hs X (u, i) (v, j) →
            Builder.InRange sa.states.size sb.states.size v ∨ v = q' := by
          intro u i v j hu hst
          have hu' := hu
          unfold Builder.InRange at hu'
          obtain ⟨st', hst', hv⟩ := Builder.Step.succ hst
          rw [hXB u.asUsize hu'.1 hu'.2] at hst'
          exact hCf.closed q' u.asUsize hu'.1 hu'.2 st' hst' v hv
        have hxB : Builder.InRange sa.states.size sb.states.size (B.start, s).1 := by
          unfold Builder.InRange; exact hBs
        have hinner : Builder.PathTo lm hay hs X E (B.start, s) e ↔
            ∃ k, Matches lm hay hs expr s k ∧ ∃ j, j ≤ m ∧ MatchesRep lm hay hs expr j k e := by
          rw [Builder.PathTo.reach_cut _ E q' hEY hqY hY hxB]
          apply exists_congr
          intro k
          rw [hCf.sem q' X hqY hXB s k,
            hT.sem X (fun u h1 h2 => hX u (by omega) (by omega)) k e]
        have hcont : ((E ∈ (#[B.start, E] : Array StateID).toList ∧ e = s) ∨
            ∃ a ∈ (#[B.start, E] : Array StateID).toList, a ≠ E ∧ Builder.PathTo lm hay hs X E (a, s) e) ↔
            (e = s ∨ Builder.PathTo lm hay hs X E (B.start, s) e) := by
          constructor
          · rintro (⟨_, h⟩ | ⟨a, ha, hne, hp⟩)
            · exact Or.inl h
            · simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
              rcases ha with rfl | rfl
              · exact Or.inr hp
              · exact absurd rfl hne
          · rintro (h | h)
            · exact Or.inl ⟨by simp, h⟩
            · exact Or.inr ⟨B.start, by simp, hBstart, h⟩
        rw [hreach, Builder.pathTo_alts_iff' hXU hUE, hcont, hinner]
        constructor
        · rintro (h | ⟨k, hk, j, hj, hr⟩)
          · exact ⟨0, by omega, rep_zero_iff.2 h.symm⟩
          · exact ⟨j + 1, by omega, rep_succ_iff.2 ⟨k, hk, hr⟩⟩
        · rintro ⟨j, hj, hr⟩
          cases j with
          | zero => exact Or.inl (rep_zero_iff.1 hr).symm
          | succ j =>
            obtain ⟨k, hk, hr'⟩ := rep_succ_iff.1 hr
            exact Or.inr ⟨k, hk, j, by omega, hr'⟩

/-- The language of `expr{min,max}`: `min` copies, then up to `max - min` more. -/
theorem bounded_lang (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (expr : Hir) (greedy : Bool)
    (min max : UInt32) (hmm : min.toNat ≤ max.toNat) (p : Properties) (i e : Nat) :
    Matches lm hay hs ⟨.repetition ⟨min, some max, greedy, expr⟩, p⟩ i e ↔
      ∃ k, MatchesRep lm hay hs expr min.toNat i k ∧
        ∃ j, j ≤ max.toNat - min.toNat ∧ MatchesRep lm hay hs expr j k e := by
  rw [matches_repetition_iff]
  dsimp only
  constructor
  · rintro ⟨n, h1, h2, hr⟩
    have hn := h2 max rfl
    obtain ⟨k, ha, hb⟩ := rep_split (a := min.toNat) (b := n - min.toNat)
      (by rw [show min.toNat + (n - min.toNat) = n by omega]; exact hr)
    exact ⟨k, ha, n - min.toNat, by omega, hb⟩
  · rintro ⟨k, ha, j, hj, hb⟩
    exact ⟨min.toNat + j, by omega, fun m' hm' => by cases hm'; omega, rep_append ha hb⟩

/-- `cBounded` for a given union-pushing `mk` (greedy or lazy) once the `min` copies are compiled and
`min < max`: the pieces of `Builder.Frag.append` do not fit (the `empty` state sits between the `min`
copies and the loop), so the range is cut by hand into the `min` copies, then the tail. -/
theorem cBounded_core (comp : Compiler) (lm : LookMatcher) (hay : ByteArray) (hs : Nat)
    (expr : Hir) (greedy : Bool) (min max : UInt32) (hlt : min.toNat < max.toNat) (p : Properties)
    (hit : ∀ (a a' : Builder) (ra : ThompsonRef), a.reverse = false → comp.c expr a = .ok (ra, a') →
      Builder.CompiledS lm hay hs (Matches lm hay hs expr) a a' ra)
    (mk : BuilderM StateID)
    (hmk : ∀ (s : Builder) (id : StateID) (s1 : Builder), mk s = .ok (id, s1) →
      (s1.states = s.states.push (.union #[]) ∨ s1.states = s.states.push (.unionReverse #[])) ∧
      id.asUsize = s.states.size ∧ s1.reverse = s.reverse ∧ s1.lookMatcher = s.lookMatcher)
    {s s1 s' : Builder} {pre r : ThompsonRef} (hrev : s.reverse = false)
    (hpre : Builder.CompiledS lm hay hs (fun a b => MatchesRep lm hay hs expr min.toNat a b) s s1 pre)
    (h : (do
        let empty ← Builder.addEmpty
        let __s ← forIn [min.toNat:max.toNat] pre.end (fun _ pe => (do
            let union ← mk
            let compiled ← comp.c expr
            Builder.patch pe union
            Builder.patch union compiled.start
            Builder.patch union empty
            pure (ForInStep.yield compiled.end) : BuilderM (ForInStep StateID)))
        Builder.patch __s empty
        pure ({ start := pre.start, «end» := empty } : ThompsonRef) : BuilderM ThompsonRef) s1 = .ok (r, s')) :
    Builder.CompiledS lm hay hs
      (Matches lm hay hs ⟨.repetition ⟨min, some max, greedy, expr⟩, p⟩) s s' r := by
  rw [bind_ok] at h
  obtain ⟨E, s2, h3, h⟩ := h
  rw [bind_ok] at h
  obtain ⟨p1, s3, hloop, h⟩ := h
  rw [bind_ok] at h
  obtain ⟨_, s', hp, h⟩ := h
  rw [pure_ok] at h
  obtain ⟨hr, hs'⟩ := h
  subst hr; subst hs'
  have hpf := hpre.1.frag
  have hpe := hpf.end_mem
  have hps := hpf.start_mem
  unfold Builder.InRange at hpe hps
  have hg1 := hpre.1.grows
  have hrev1 : s1.reverse = false := by rw [hpre.1.reverse_eq]; exact hrev
  rw [Builder.addEmpty_eq] at h3
  obtain ⟨hst2, hE, hrev2', hlm2⟩ := Builder.addSpec_ok h3
  have hrev2 : s2.reverse = false := by rw [hrev2']; exact hrev1
  have hsz2 : s2.states.size = s1.states.size + 1 := by simp [hst2]
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hloop
  simp only [Std.Legacy.Range.size] at hloop
  rw [show (max.toNat - min.toNat + 1 - 1) / 1 = max.toNat - min.toNat by omega] at hloop
  obtain ⟨g23, hr3, hl3, hsp3, -, -, q, hagree, -, hq1, hT⟩ :=
    bounded_loop comp lm hay hs expr hit mk hmk E (max.toNat - min.toNat) min.toNat s2 s3 pre.end p1
      hrev2 (by omega) (by omega) hloop
  obtain ⟨hq1a, hq1b⟩ := hq1 (by omega)
  obtain ⟨hs4, hr4, hl4⟩ := Builder.patch_meta hp
  rw [← hs4] at hT hagree
  have hsz4 : s'.states.size = s3.states.size := by rw [hs4, Builder.patchAt_size]
  have hs2get : ∀ u, u < s1.states.size → s2.states[u]? = s1.states[u]? := by
    intro u hu; rw [hst2, Array.getElem?_push]; simp [show u ≠ s1.states.size by omega]
  have hEs2 : s2.states[E.asUsize]? = some (Builder.State.empty .ZERO) := by
    rw [hst2, hE, Array.getElem?_push]; simp
  have hpeE : pre.end.asUsize ≠ E.asUsize := by omega
  have hWE : s'.states[E.asUsize]? = some (Builder.State.empty .ZERO) := by
    rw [hagree E.asUsize (by omega), Builder.patchAt_getElem?]
    simp only [hpeE, ite_false]; exact hEs2
  have hWpre : ∀ u, u < s1.states.size →
      s'.states[u]? = (Builder.patchAt s1.states pre.end q)[u]? := by
    intro u hu
    rw [hagree u (by omega), Builder.patchAt_getElem?, Builder.patchAt_getElem?, hs2get u hu]
  have hqmem : Builder.InRange s.states.size s'.states.size q := by
    unfold Builder.InRange; omega
  have hEmem : Builder.InRange s.states.size s'.states.size E := by
    unfold Builder.InRange; omega
  have hfrag : Builder.Frag lm hay hs s'.states ⟨pre.start, E⟩ s.states.size s'.states.size
      (Matches lm hay hs ⟨.repetition ⟨min, some max, greedy, expr⟩, p⟩) := by
    refine ⟨by omega, ?_, hEmem, ?_, ?_, ?_⟩
    · show Builder.InRange _ _ pre.start
      unfold Builder.InRange; omega
    · intro ts hc
      have hc' : s'.states[E.asUsize]? = some (Builder.State.sparse ts) := hc
      rw [hWE] at hc'; cases hc'
    · intro t u hu1 hu2 st hst n hn
      rw [Builder.patchAt_getElem?] at hst
      by_cases huE : E.asUsize = u
      · simp only [huE, ite_true] at hst
        rw [← huE, hWE] at hst
        simp only [Option.map_some, Option.some.injEq] at hst
        subst hst
        simp [Builder.State.succs, Builder.patchState] at hn
        exact Or.inr hn
      · simp only [huE, ite_false] at hst
        by_cases hu : u < s1.states.size
        · rw [hWpre u hu] at hst
          rcases hpf.closed q u hu1 hu st hst n hn with h | h
          · left; unfold Builder.InRange at h ⊢; omega
          · subst h; left; exact hqmem
        · rcases hT.closed u (by omega) (by omega) st hst n hn with h | h
          · left; unfold Builder.InRange at h ⊢; omega
          · subst h; left; exact hEmem
    · intro t X ht hX i e
      have htE : t ≠ E := fun h => ht (h ▸ hEmem)
      have htq : t ≠ q := fun h => ht (h ▸ hqmem)
      have hqE : q ≠ E := fun h => by have := congrArg StateID.asUsize h; omega
      have hXW : ∀ u, s.states.size ≤ u → u < s'.states.size → u ≠ E.asUsize →
          X[u]? = s'.states[u]? := by
        intro u h1 h2 h3
        rw [hX u h1 h2, Builder.patchAt_getElem?]
        simp [Ne.symm h3]
      have hXE : X[E.asUsize]? = some (Builder.State.empty t) := by
        rw [hX E.asUsize hEmem.1 hEmem.2, Builder.patchAt_getElem?]
        simp [hWE, Builder.patchState]
      have hXpre : ∀ u, s.states.size ≤ u → u < s1.states.size →
          X[u]? = (Builder.patchAt s1.states pre.end q)[u]? := by
        intro u h1 h2; rw [hXW u h1 (by omega) (by omega), hWpre u h2]
      have hqY1 : ¬ Builder.InRange s.states.size s1.states.size q := by
        unfold Builder.InRange; omega
      have ht1 : ¬ Builder.InRange s.states.size s1.states.size t := fun h =>
        ht (by unfold Builder.InRange at h ⊢; omega)
      have ht2 : ¬ Builder.InRange s2.states.size s3.states.size t := fun h =>
        ht (by unfold Builder.InRange at h ⊢; omega)
      have hE2 : ¬ Builder.InRange s2.states.size s3.states.size E := by
        unfold Builder.InRange; omega
      have hxs : Builder.InRange s.states.size s1.states.size (pre.start, i).1 := by
        unfold Builder.InRange; exact hps
      have hxq : ∀ k : Nat, Builder.InRange s2.states.size s3.states.size (q, k).1 := by
        intro k
        show Builder.InRange s2.states.size s3.states.size q
        unfold Builder.InRange; omega
      have hY1 : ∀ u i v j, Builder.InRange s.states.size s1.states.size u →
          Builder.Step lm hay hs X (u, i) (v, j) →
          Builder.InRange s.states.size s1.states.size v ∨ v = q := by
        intro u i v j hu hst
        have hu' := hu
        unfold Builder.InRange at hu'
        obtain ⟨st, hst', hv⟩ := Builder.Step.succ hst
        rw [hXpre u.asUsize hu'.1 hu'.2] at hst'
        exact hpf.closed q u.asUsize hu'.1 hu'.2 st hst' v hv
      have hY2 : ∀ u i v j, Builder.InRange s2.states.size s3.states.size u →
          Builder.Step lm hay hs X (u, i) (v, j) →
          Builder.InRange s2.states.size s3.states.size v ∨ v = E := by
        intro u i v j hu hst
        have hu' := hu
        unfold Builder.InRange at hu'
        obtain ⟨st, hst', hv⟩ := Builder.Step.succ hst
        rw [hXW u.asUsize (by omega) (by omega) (by omega)] at hst'
        exact hT.closed u.asUsize hu'.1 hu'.2 st hst' v hv
      have hT2 : ∀ k k', Builder.ReachE lm hay hs X E q k k' ↔
          ∃ j, j ≤ max.toNat - min.toNat ∧ MatchesRep lm hay hs expr j k k' := fun k k' =>
        hT.sem X (fun u h1 h2 => hXW u (by omega) (by omega) (by omega)) k k'
      have hEt : ∀ k e', Builder.PathTo lm hay hs X t (E, k) e' ↔ e' = k := by
        intro k e'
        rw [Builder.PathTo.single (Ne.symm htE) ?_]
        · exact Builder.step_empty_iff hXE
        · intro y hy
          obtain ⟨v, j⟩ := y
          obtain ⟨st, hst', hv⟩ := Builder.Step.succ hy
          rw [hXE] at hst'
          cases hst'
          simpa [Builder.State.succs] using hv
      rw [bounded_lang lm hay hs expr greedy min max (Nat.le_of_lt hlt) p i e]
      constructor
      · intro hp
        obtain ⟨k, h1, h2⟩ := Builder.PathTo.split (Builder.InRange s.states.size s1.states.size) q t
          htq ht1 hqY1 hY1 hxs hp
        obtain ⟨k', h3, h4⟩ := Builder.PathTo.split (Builder.InRange s2.states.size s3.states.size) E t
          htE ht2 hE2 hY2 (hxq k) h2
        obtain ⟨j, hj, hr⟩ := (hT2 k k').1 (Or.inr h3)
        have := (hEt k' e).1 h4
        subst this
        exact ⟨k, (hpf.sem q X hqY1 hXpre i k).1 h1, j, hj, hr⟩
      · rintro ⟨k, ha, j, hj, hb⟩
        have h1 := (hpf.sem q X hqY1 hXpre i k).2 ha
        have h3 : Builder.PathTo lm hay hs X E (q, k) e := by
          rcases (hT2 k e).2 ⟨j, hj, hb⟩ with ⟨h, _⟩ | h
          · exact absurd h hqE
          · exact h
        have h4 := (hEt e e).2 rfl
        have h2 := Builder.PathTo.append (Builder.InRange s2.states.size s3.states.size) E t ht2 hY2
          (hxq k) h3 h4
        exact Builder.PathTo.append (Builder.InRange s.states.size s1.states.size) q t ht1 hY1 hxs h1 h2
  refine ⟨⟨by omega, ?_, ?_, ?_, hfrag⟩, ?_⟩
  · intro u hu
    rw [hWpre u (by omega), Builder.patchAt_getElem?]
    have : pre.end.asUsize ≠ u := by omega
    simp only [this, ite_false]
    rw [hpre.1.frame u hu]
  · rw [hr4, hr3, hrev]
  · rw [hl4, hl3, hlm2, hpre.1.lookMatcher_eq]
  · intro hsp
    rw [hs4]
    apply Builder.SparseSorted.patchAt
    apply hsp3
    rw [hst2]
    exact (hpre.2 hsp).push (fun ts h => by cases h)

end Compiler

/-- `cBounded` against `expr{min,max}` (greedy or lazy), for `min ≤ max`. -/
theorem Compiler.cBounded_hir (comp : Compiler) (lm : LookMatcher) (hay : ByteArray) (hs : Nat)
    (expr : Hir) (greedy : Bool) (min max : UInt32) (hmm : min ≤ max) (p : Properties)
    (hit : ∀ (a a' : Builder) (ra : ThompsonRef), a.reverse = false → comp.c expr a = .ok (ra, a') →
      Builder.CompiledS lm hay hs (Matches lm hay hs expr) a a' ra)
    {s s' : Builder} {r : ThompsonRef} (hrev : s.reverse = false)
    (h : comp.cBounded expr greedy min max s = .ok (r, s')) :
    Builder.CompiledS lm hay hs
      (Matches lm hay hs ⟨.repetition ⟨min, some max, greedy, expr⟩, p⟩) s s' r := by
  unfold Compiler.cBounded at h
  rw [Compiler.bind_ok] at h
  obtain ⟨pre, s1, h1, h⟩ := h
  have hpre := Compiler.cExactly_hir comp lm hay hs expr min greedy p hit hrev h1
  by_cases hmx : (min == max) = true
  · simp only [hmx, ite_true] at h
    obtain ⟨hr, hs'⟩ := Compiler.pure_ok.1 h
    subst hr; subst hs'
    have : min = max := beq_iff_eq.1 hmx
    subst this
    exact hpre
  · simp only [hmx, ite_false, Bool.false_eq_true] at h
    have hle : min.toNat ≤ max.toNat := UInt32.le_iff_toNat_le.1 hmm
    have hne : min.toNat ≠ max.toNat := fun he => hmx (by
      have : min = max := UInt32.toNat_inj.1 he
      simp [this])
    have hlt : min.toNat < max.toNat := by omega
    have hpre' : Builder.CompiledS lm hay hs
        (fun a b => MatchesRep lm hay hs expr min.toNat a b) s s1 pre :=
      hpre.congr (fun a b => by
        rw [matches_repetition_iff]
        dsimp only
        constructor
        · rintro ⟨n, h1, h2, hr⟩
          have h3 := h2 min rfl
          have : n = min.toNat := Nat.le_antisymm h3 h1
          subst this; exact hr
        · intro hr
          exact ⟨min.toNat, Nat.le_refl _, fun m hm => by cases hm; exact Nat.le_refl _, hr⟩)
    cases greedy
    · simp only [Bool.false_eq_true, ite_false] at h
      refine Compiler.cBounded_core comp lm hay hs expr false min max hlt p hit
        (Builder.addUnionReverse #[]) ?_ hrev hpre' h
      intro s0 id s1 hm
      rw [Builder.addUnionReverse_eq] at hm
      obtain ⟨h1, h2, h3, h4⟩ := Builder.addSpec_ok hm
      exact ⟨Or.inr h1, h2, h3, h4⟩
    · simp only [ite_true] at h
      refine Compiler.cBounded_core comp lm hay hs expr true min max hlt p hit
        (Builder.addUnion #[]) ?_ hrev hpre' h
      intro s0 id s1 hm
      rw [Builder.addUnion_eq] at hm
      obtain ⟨h1, h2, h3, h4⟩ := Builder.addSpec_ok hm
      exact ⟨Or.inl h1, h2, h3, h4⟩

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.Compiler.cBounded_hir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Compiler.cBounded_hir

/-- The pushes and patches of the plain loop form of `cAtLeast` with `n = 0`, for any first push that
makes an empty union. -/
theorem Compiler.atLeastLoop_core (comp : Compiler) (lm : LookMatcher) (hay : ByteArray) (hs : Nat)
    (expr : Hir) (greedy : Bool) (p : Properties)
    (hit : ∀ (a a' : Builder) (ra : ThompsonRef), a.reverse = false → comp.c expr a = .ok (ra, a') →
      Builder.CompiledS lm hay hs (Matches lm hay hs expr) a a' ra)
    (mk : BuilderM StateID)
    (hmk : ∀ (s : Builder) (id : StateID) (s1 : Builder), mk s = .ok (id, s1) →
      (s1.states = s.states.push (.union #[]) ∨ s1.states = s.states.push (.unionReverse #[])) ∧
      id.asUsize = s.states.size ∧ s1.reverse = s.reverse ∧ s1.lookMatcher = s.lookMatcher)
    {s s' : Builder} {r : ThompsonRef} (hrev : s.reverse = false)
    (h : (do
        let union ← mk
        let compiled ← comp.c expr
        Builder.patch union compiled.start
        Builder.patch compiled.end union
        pure ({ start := union, «end» := union } : ThompsonRef) : BuilderM ThompsonRef) s = .ok (r, s')) :
    Builder.CompiledS lm hay hs
      (Matches lm hay hs ⟨.repetition ⟨0, none, greedy, expr⟩, p⟩) s s' r := by
  rw [Compiler.bind_ok] at h
  obtain ⟨un, s1, h1, h⟩ := h
  rw [Compiler.bind_ok] at h
  obtain ⟨cr, s2, h2, h⟩ := h
  rw [Compiler.bind_ok] at h
  obtain ⟨_, s3, hp1, h⟩ := h
  rw [Compiler.bind_ok] at h
  obtain ⟨_, s4, hp2, h⟩ := h
  rw [Compiler.pure_ok] at h
  obtain ⟨hr, hs'⟩ := h
  subst hr; subst hs'
  obtain ⟨hU, hun, hrev1, hlm1⟩ := hmk s un s1 h1
  have hs1 : s1.states.size = s.states.size + 1 := by rcases hU with hU | hU <;> simp [hU]
  have hC := hit s1 s2 cr (by rw [hrev1]; exact hrev) h2
  obtain ⟨hs3, hr3, hl3⟩ := Builder.patch_meta hp1
  obtain ⟨hs4, hr4, hl4⟩ := Builder.patch_meta hp2
  have hcf := hC.1.frag
  have hce := hcf.end_mem
  have hcs := hcf.start_mem
  unfold Builder.InRange at hce hcs
  rw [hs1] at hce hcs
  have hg1 := hC.1.grows
  have hs1frame : ∀ u, u < s.states.size → s1.states[u]? = s.states[u]? := by
    intro u hu
    rcases hU with hU | hU <;> rw [hU, Array.getElem?_push] <;>
      simp [show u ≠ s.states.size by omega]
  have hAu : s2.states[s.states.size]? = some (.union #[]) ∨
      s2.states[s.states.size]? = some (.unionReverse #[]) := by
    have e1 : s2.states[s.states.size]? = s1.states[s.states.size]? :=
      hC.1.frame _ (by omega)
    rcases hU with hU | hU
    · left; rw [e1, hU]; simp
    · right; rw [e1, hU]; simp
  have hF : s'.states = Builder.patchAt (Builder.patchAt s2.states un cr.start) cr.end un := by
    rw [hs4, hs3]
  have hszF : s'.states.size = s2.states.size := by
    rw [hF, Builder.patchAt_size, Builder.patchAt_size]
  have hfr := hC.1.frag
  rw [hs1] at hfr
  have hL := Builder.Frag.loopFront expr hfr hun hAu hF
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · omega
  · intro u hu
    have hne : cr.end.asUsize ≠ u := by omega
    have hne2 : un.asUsize ≠ u := by omega
    rw [hF, Builder.patchAt_getElem?, Builder.patchAt_getElem?]
    simp only [hne, hne2, ite_false]
    rw [hC.1.frame u (by omega), hs1frame u hu]
  · rw [hr4, hr3, hC.1.reverse_eq, hrev1]
  · rw [hl4, hl3, hC.1.lookMatcher_eq, hlm1]
  · rw [hszF]
    refine hL.congr (fun a b => ?_)
    rw [matches_repetition_iff]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, Nat.zero_le _, fun m hm => (by cases hm), hk⟩
    · rintro ⟨k, -, -, hk⟩
      exact ⟨k, hk⟩
  · intro hsp
    have hsp1 : Builder.SparseSorted s1.states := by
      rcases hU with hU | hU <;> rw [hU] <;> exact hsp.push (fun ts h => by cases h)
    rw [hs4, hs3]
    exact ((hC.2 hsp1).patchAt _ _).patchAt _ _

/-- The pushes and patches of the `(expr+)?` form of `cAtLeast` with `n = 0`, for any push that
makes an empty union. -/
theorem Compiler.atLeastPlus_core (comp : Compiler) (lm : LookMatcher) (hay : ByteArray) (hs : Nat)
    (expr : Hir) (greedy : Bool) (p : Properties)
    (hit : ∀ (a a' : Builder) (ra : ThompsonRef), a.reverse = false → comp.c expr a = .ok (ra, a') →
      Builder.CompiledS lm hay hs (Matches lm hay hs expr) a a' ra)
    (mk : BuilderM StateID)
    (hmk : ∀ (s : Builder) (id : StateID) (s1 : Builder), mk s = .ok (id, s1) →
      (s1.states = s.states.push (.union #[]) ∨ s1.states = s.states.push (.unionReverse #[])) ∧
      id.asUsize = s.states.size ∧ s1.reverse = s.reverse ∧ s1.lookMatcher = s.lookMatcher)
    {s s' : Builder} {r : ThompsonRef} (hrev : s.reverse = false)
    (h : (do
        let compiled ← comp.c expr
        let plus ← mk
        Builder.patch compiled.end plus
        Builder.patch plus compiled.start
        let question ← mk
        let empty ← Builder.addEmpty
        Builder.patch question compiled.start
        Builder.patch question empty
        Builder.patch plus empty
        pure ({ start := question, «end» := empty } : ThompsonRef) : BuilderM ThompsonRef) s = .ok (r, s')) :
    Builder.CompiledS lm hay hs
      (Matches lm hay hs ⟨.repetition ⟨0, none, greedy, expr⟩, p⟩) s s' r := by
  rw [Compiler.bind_ok] at h
  obtain ⟨cr, s1, h1, h⟩ := h
  rw [Compiler.bind_ok] at h
  obtain ⟨pl, s2, h2, h⟩ := h
  rw [Compiler.bind_ok] at h
  obtain ⟨_, s3, hp1, h⟩ := h
  rw [Compiler.bind_ok] at h
  obtain ⟨_, s4, hp2, h⟩ := h
  rw [Compiler.bind_ok] at h
  obtain ⟨qu, s5, h5, h⟩ := h
  rw [Compiler.bind_ok] at h
  obtain ⟨em, s6, h6, h⟩ := h
  rw [Compiler.bind_ok] at h
  obtain ⟨_, s7, hp3, h⟩ := h
  rw [Compiler.bind_ok] at h
  obtain ⟨_, s8, hp4, h⟩ := h
  rw [Compiler.bind_ok] at h
  obtain ⟨_, s9, hp5, h⟩ := h
  rw [Compiler.pure_ok] at h
  obtain ⟨hr, hs'⟩ := h
  subst hr; subst hs'
  have hC := hit s s1 cr hrev h1
  obtain ⟨hUP, hP, hrev2, hlm2⟩ := hmk s1 pl s2 h2
  obtain ⟨hs3, hr3, hl3⟩ := Builder.patch_meta hp1
  obtain ⟨hs4, hr4, hl4⟩ := Builder.patch_meta hp2
  obtain ⟨hUQ, hQ, hrev5, hlm5⟩ := hmk s4 qu s5 h5
  rw [Builder.addEmpty_eq] at h6
  obtain ⟨hs6, hem, hrev6, hlm6⟩ := Builder.addSpec_ok h6
  obtain ⟨hs7, hr7, hl7⟩ := Builder.patch_meta hp3
  obtain ⟨hs8, hr8, hl8⟩ := Builder.patch_meta hp4
  obtain ⟨hs9, hr9, hl9⟩ := Builder.patch_meta hp5
  have hg1 := hC.1.grows
  have hcf := hC.1.frag
  have hce := hcf.end_mem
  have hcs := hcf.start_mem
  unfold Builder.InRange at hce hcs
  have hsz2 : s2.states.size = s1.states.size + 1 := by rcases hUP with h | h <;> simp [h]
  have hsz3 : s3.states.size = s1.states.size + 1 := by rw [hs3, Builder.patchAt_size, hsz2]
  have hsz4 : s4.states.size = s1.states.size + 1 := by rw [hs4, Builder.patchAt_size, hsz3]
  have hsz5 : s5.states.size = s1.states.size + 2 := by rcases hUQ with h | h <;> simp [h, hsz4]
  have hsz6 : s6.states.size = s1.states.size + 3 := by simp [hs6, hsz5]
  have hszF : s'.states.size = s1.states.size + 3 := by
    rw [hs9, hs8, hs7, Builder.patchAt_size, Builder.patchAt_size, Builder.patchAt_size, hsz6]
  have hQ' : qu.asUsize = s1.states.size + 1 := by rw [hQ, hsz4]
  have hZ' : em.asUsize = s1.states.size + 2 := by rw [hem, hsz5]
  have gp : ∀ (X : Array Builder.State) (f t : StateID) i, f.asUsize ≠ i →
      (Builder.patchAt X f t)[i]? = X[i]? := by
    intro X f t i hne; rw [Builder.patchAt_getElem?]; simp [hne]
  have gpush : ∀ (X : Array Builder.State) (x : Builder.State) i, i < X.size → (X.push x)[i]? = X[i]? := by
    intro X x i hi; rw [Array.getElem?_push]; simp [show i ≠ X.size by omega]
  have pat_eq : ∀ (X : Array Builder.State) (f t : StateID) i, f.asUsize = i →
      (Builder.patchAt X f t)[i]? = X[i]?.map (Builder.patchState t) := by
    intro X f t i h; rw [Builder.patchAt_getElem?]; simp [h]
  have e2 : ∀ i, i < s1.states.size → s2.states[i]? = s1.states[i]? := by
    intro i hi; rcases hUP with h | h <;> rw [h, gpush _ _ _ hi]
  have e2m : s2.states[s1.states.size]? = some (.union #[]) ∨
      s2.states[s1.states.size]? = some (.unionReverse #[]) := by
    rcases hUP with h | h
    · left; rw [h]; simp
    · right; rw [h]; simp
  have hFlow : ∀ i, i < s1.states.size → s'.states[i]? = (Builder.patchAt s1.states cr.end pl)[i]? := by
    intro i hi
    have hne2 : pl.asUsize ≠ i := by omega
    have hne3 : qu.asUsize ≠ i := by omega
    rw [hs9, gp _ _ _ _ hne2, hs8, gp _ _ _ _ hne3, hs7, gp _ _ _ _ hne3, hs6,
      gpush s5.states _ _ (by omega)]
    rcases hUQ with hU | hU <;>
    · rw [hU, gpush s4.states _ _ (by omega), hs4, gp _ _ _ _ hne2, hs3, Builder.patchAt_getElem?,
        Builder.patchAt_getElem?, e2 i hi]
  have hPm : pl.asUsize = s1.states.size := hP
  have hFP : s'.states[s1.states.size]? = some (.union #[cr.start, em]) ∨
      s'.states[s1.states.size]? = some (.unionReverse #[cr.start, em]) := by
    have hbm : cr.end.asUsize ≠ s1.states.size := by omega
    rw [hs9, pat_eq _ _ _ _ hPm, hs8, gp _ _ _ _ (by omega), hs7,
      gp _ _ _ _ (by omega), hs6, gpush s5.states _ _ (by omega)]
    rcases hUQ with hU | hU <;>
    · rw [hU, gpush s4.states _ _ (by omega), hs4, pat_eq _ _ _ _ hPm, hs3,
        gp _ _ _ _ hbm]
      rcases e2m with h | h <;> rw [h] <;> simp [Builder.patchState]
  have hFQ : s'.states[s1.states.size + 1]? = some (.union #[cr.start, em]) ∨
      s'.states[s1.states.size + 1]? = some (.unionReverse #[cr.start, em]) := by
    rw [hs9, gp _ _ _ _ (by omega), hs8, pat_eq _ _ _ _ hQ', hs7,
      pat_eq _ _ _ _ hQ', hs6, gpush s5.states _ _ (by omega)]
    rcases hUQ with hU | hU <;>
    · rw [hU, show s1.states.size + 1 = s4.states.size by omega, Array.getElem?_push_size]
      simp [Builder.patchState]
  have hFZ : ∃ x, s'.states[s1.states.size + 2]? = some (.empty x) := by
    refine ⟨.ZERO, ?_⟩
    rw [hs9, gp _ _ _ _ (by omega), hs8, gp _ _ _ _ (by omega), hs7, gp _ _ _ _ (by omega), hs6,
      show s1.states.size + 2 = s5.states.size by omega, Array.getElem?_push_size]
  have hL := Builder.Frag.optPlus (F := s'.states) expr hcf hP hQ' hZ' hszF hFlow hFP hFQ hFZ
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · omega
  · intro u hu
    have hne : cr.end.asUsize ≠ u := by omega
    rw [hFlow u (by omega), gp _ _ _ _ hne, hC.1.frame u hu]
  · rw [hr9, hr8, hr7, hrev6, hrev5, hr4, hr3, hrev2, hC.1.reverse_eq]
  · rw [hl9, hl8, hl7, hlm6, hlm5, hl4, hl3, hlm2, hC.1.lookMatcher_eq]
  · rw [hszF]
    refine hL.congr (fun a b => ?_)
    rw [matches_repetition_iff]
    constructor
    · rintro (hb | ⟨k, hk, j, hj⟩)
      · exact ⟨0, Nat.le_refl _, fun m hm => by simp at hm, rep_zero_iff.2 hb.symm⟩
      · exact ⟨j + 1, Nat.zero_le _, fun m hm => by simp at hm, rep_succ_iff.2 ⟨k, hk, hj⟩⟩
    · rintro ⟨k, -, -, hk⟩
      rcases k with _ | k
      · exact Or.inl (rep_zero_iff.1 hk).symm
      · obtain ⟨m, hm, hr⟩ := rep_succ_iff.1 hk
        exact Or.inr ⟨m, hm, k, hr⟩
  · intro hsp
    have hsp1 := hC.2 hsp
    have hsp2 : Builder.SparseSorted s2.states := by
      rcases hUP with h | h <;> rw [h] <;> exact hsp1.push (fun ts h => by cases h)
    have hsp5 : Builder.SparseSorted s5.states := by
      have : Builder.SparseSorted s4.states := by
        rw [hs4, hs3]; exact (hsp2.patchAt _ _).patchAt _ _
      rcases hUQ with h | h <;> rw [h] <;> exact this.push (fun ts h => by cases h)
    have hsp6 : Builder.SparseSorted s6.states := by
      rw [hs6]; exact hsp5.push (fun ts h => by cases h)
    rw [hs9, hs8, hs7]
    exact ((hsp6.patchAt _ _).patchAt _ _).patchAt _ _

/-- `cAtLeast` with `n = 0`: `expr*` or `expr*?`. Both of its forms (the plain loop, and `(expr+)?` for an
`expr` that can match the empty string) have this language; which form is taken (`minimumLen`) does
not change it, only the priorities. -/
theorem Compiler.cAtLeast_zero_hir (comp : Compiler) (lm : LookMatcher) (hay : ByteArray) (hs : Nat)
    (expr : Hir) (greedy : Bool) (p : Properties)
    (hit : ∀ (a a' : Builder) (ra : ThompsonRef), a.reverse = false → comp.c expr a = .ok (ra, a') →
      Builder.CompiledS lm hay hs (Matches lm hay hs expr) a a' ra)
    {s s' : Builder} {r : ThompsonRef} (hrev : s.reverse = false)
    (h : comp.cAtLeast expr greedy 0 s = .ok (r, s')) :
    Builder.CompiledS lm hay hs
      (Matches lm hay hs ⟨.repetition ⟨0, none, greedy, expr⟩, p⟩) s s' r := by
  unfold Compiler.cAtLeast at h
  simp only [beq_self_eq_true, ite_true] at h
  have hmk : ∀ (s0 : Builder) (id : StateID) (s1 : Builder),
      (if greedy = true then Builder.addUnion #[] else Builder.addUnionReverse #[]) s0 = .ok (id, s1) →
      (s1.states = s0.states.push (.union #[]) ∨ s1.states = s0.states.push (.unionReverse #[])) ∧
      id.asUsize = s0.states.size ∧ s1.reverse = s0.reverse ∧ s1.lookMatcher = s0.lookMatcher := by
    intro s0 id s1 hm
    cases greedy
    · simp only [Bool.false_eq_true, ite_false] at hm
      rw [Builder.addUnionReverse_eq] at hm
      obtain ⟨h1, h2, h3, h4⟩ := Builder.addSpec_ok hm
      exact ⟨Or.inr h1, h2, h3, h4⟩
    · simp only [ite_true] at hm
      rw [Builder.addUnion_eq] at hm
      obtain ⟨h1, h2, h3, h4⟩ := Builder.addSpec_ok hm
      exact ⟨Or.inl h1, h2, h3, h4⟩
  by_cases hc : Option.any (fun x => decide (x > 0)) expr.properties.minimumLen = true
  · simp only [hc, ite_true] at h
    exact Compiler.atLeastLoop_core comp lm hay hs expr greedy p hit _ hmk hrev h
  · simp only [hc] at h
    exact Compiler.atLeastPlus_core comp lm hay hs expr greedy p hit _ hmk hrev h

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.Compiler.cAtLeast_zero_hir' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Compiler.cAtLeast_zero_hir

/-- The push that opens the union of `cAtLeast`: an empty union (reversed when lazy) at the next index. -/
theorem Compiler.addUnion_mk (greedy : Bool) :
    ∀ (s0 : Builder) (id : StateID) (s1 : Builder),
      (if greedy = true then Builder.addUnion #[] else Builder.addUnionReverse #[]) s0 = .ok (id, s1) →
      (s1.states = s0.states.push (.union #[]) ∨ s1.states = s0.states.push (.unionReverse #[])) ∧
      id.asUsize = s0.states.size ∧ s1.reverse = s0.reverse ∧ s1.lookMatcher = s0.lookMatcher := by
  intro s0 id s1 hm
  cases greedy
  · simp only [Bool.false_eq_true, ite_false] at hm
    rw [Builder.addUnionReverse_eq] at hm
    obtain ⟨h1, h2, h3, h4⟩ := Builder.addSpec_ok hm
    exact ⟨Or.inr h1, h2, h3, h4⟩
  · simp only [ite_true] at hm
    rw [Builder.addUnion_eq] at hm
    obtain ⟨h1, h2, h3, h4⟩ := Builder.addSpec_ok hm
    exact ⟨Or.inl h1, h2, h3, h4⟩

/-- The pushes and patches of `cAtLeast` with `n = 1`, for any push that makes an empty union. After
lean-regex's `Loop.introAux` (correctness/RegexCorrectness/NFA/Semantics/ProofData/Loop.lean): the loop is
`Builder.Frag.loopBack`. -/
theorem Compiler.atLeastOne_core (comp : Compiler) (lm : LookMatcher) (hay : ByteArray) (hs : Nat)
    (expr : Hir) (greedy : Bool) (p : Properties)
    (hit : ∀ (a a' : Builder) (ra : ThompsonRef), a.reverse = false → comp.c expr a = .ok (ra, a') →
      Builder.CompiledS lm hay hs (Matches lm hay hs expr) a a' ra)
    (mk : BuilderM StateID)
    (hmk : ∀ (s : Builder) (id : StateID) (s1 : Builder), mk s = .ok (id, s1) →
      (s1.states = s.states.push (.union #[]) ∨ s1.states = s.states.push (.unionReverse #[])) ∧
      id.asUsize = s.states.size ∧ s1.reverse = s.reverse ∧ s1.lookMatcher = s.lookMatcher)
    {s s' : Builder} {r : ThompsonRef} (hrev : s.reverse = false)
    (h : (do
        let compiled ← comp.c expr
        let union ← mk
        Builder.patch compiled.end union
        Builder.patch union compiled.start
        pure ({ start := compiled.start, «end» := union } : ThompsonRef) : BuilderM ThompsonRef) s = .ok (r, s')) :
    Builder.CompiledS lm hay hs
      (Matches lm hay hs ⟨.repetition ⟨1, none, greedy, expr⟩, p⟩) s s' r := by
  rw [Compiler.bind_ok] at h
  obtain ⟨cr, s1, h1, h⟩ := h
  rw [Compiler.bind_ok] at h
  obtain ⟨un, s2, h2, h⟩ := h
  rw [Compiler.bind_ok] at h
  obtain ⟨_, s3, hp1, h⟩ := h
  rw [Compiler.bind_ok] at h
  obtain ⟨_, s4, hp2, h⟩ := h
  rw [Compiler.pure_ok] at h
  obtain ⟨hr, hs'⟩ := h
  subst hr; subst hs'
  have hC := hit s s1 cr hrev h1
  obtain ⟨hU, hun, hrev2, hlm2⟩ := hmk s1 un s2 h2
  obtain ⟨hs3, hr3, hl3⟩ := Builder.patch_meta hp1
  obtain ⟨hs4, hr4, hl4⟩ := Builder.patch_meta hp2
  have hs2sz : s2.states.size = s1.states.size + 1 := by rcases hU with hU | hU <;> simp [hU]
  have hAu : s2.states[s1.states.size]? = some (.union #[]) ∨
      s2.states[s1.states.size]? = some (.unionReverse #[]) := by
    rcases hU with hU | hU
    · left; rw [hU]; simp
    · right; rw [hU]; simp
  have hagr : ∀ u, u < s1.states.size → s2.states[u]? = s1.states[u]? := by
    intro u hu
    rcases hU with hU | hU <;> rw [hU, Array.getElem?_push] <;>
      simp [show u ≠ s1.states.size by omega]
  have hA := hC.1.frag.mono (by omega) (fun u _ hu => hagr u hu)
  have hF : s'.states = Builder.patchAt (Builder.patchAt s2.states cr.end un) un cr.start := by
    rw [hs4, hs3]
  have hL := Builder.Frag.loopBack expr hA hun hAu hF
  have hszF : s'.states.size = s2.states.size := by
    rw [hF, Builder.patchAt_size, Builder.patchAt_size]
  have hce := hC.1.frag.end_mem
  unfold Builder.InRange at hce
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have := hC.1.grows; omega
  · intro u hu
    have hne : cr.end.asUsize ≠ u := by have := hce.1; omega
    have hne2 : un.asUsize ≠ u := by omega
    rw [hF, Builder.patchAt_getElem?, Builder.patchAt_getElem?]
    simp only [hne, hne2, ite_false]
    rw [hagr u (by have := hC.1.grows; omega), hC.1.frame u hu]
  · rw [hr4, hr3, hrev2, hC.1.reverse_eq]
  · rw [hl4, hl3, hlm2, hC.1.lookMatcher_eq]
  · rw [hszF, hs2sz]
    refine hL.congr (fun a b => ?_)
    rw [matches_repetition_iff]
    constructor
    · rintro ⟨k, hk, j, hj⟩
      exact ⟨j + 1, by simp, fun m hm => (by cases hm), rep_succ_iff.2 ⟨k, hk, hj⟩⟩
    · rintro ⟨k, hk1, -, hk⟩
      rcases k with _ | k
      · exact absurd hk1 (by simp)
      · obtain ⟨m, hm, hr⟩ := rep_succ_iff.1 hk
        exact ⟨m, hm, k, hr⟩
  · intro hsp
    have hsp1 := hC.2 hsp
    have hsp2 : Builder.SparseSorted s2.states := by
      rcases hU with hU | hU <;> rw [hU] <;> exact hsp1.push (fun ts h => by cases h)
    rw [hs4, hs3]
    exact (hsp2.patchAt _ _).patchAt _ _

/-- `UInt32` predecessor, as a natural number. -/
theorem Compiler.toNat_pred (n : UInt32) (hn : n ≠ 0) : (n - 1).toNat + 1 = n.toNat := by
  have h0 : 0 < n.toNat := by
    rcases Nat.eq_zero_or_pos n.toNat with h | h
    · exact absurd (UInt32.toNat_inj.1 (by simpa using h)) hn
    · exact h
  rw [UInt32.toNat_sub_of_le] <;> simp [UInt32.le_iff_toNat_le] <;> omega

/-- Patches at two different states commute (as arrays). -/
theorem Builder.patchAt_comm {W : Array Builder.State} {f1 f2 t1 t2 : StateID}
    (h12 : f1.asUsize ≠ f2.asUsize) :
    Builder.patchAt (Builder.patchAt W f1 t1) f2 t2 = Builder.patchAt (Builder.patchAt W f2 t2) f1 t1 :=
  Array.ext_getElem? fun _ => Builder.patchAt_comm_getElem? h12

/-- The language of `expr{n-1}` followed by `expr+` is `expr{n,}`'s. -/
theorem Compiler.atLeast_lang (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (expr : Hir)
    (greedy : Bool) (n : UInt32) (hn : n ≠ 0) (p : Properties) (a b : Nat) :
    (∃ k, Matches lm hay hs ⟨.repetition ⟨n - 1, some (n - 1), greedy, expr⟩, p⟩ a k ∧
      ∃ k2, Matches lm hay hs expr k k2 ∧ ∃ j, MatchesRep lm hay hs expr j k2 b) ↔
    Matches lm hay hs ⟨.repetition ⟨n, none, greedy, expr⟩, p⟩ a b := by
  have hn1 := Compiler.toNat_pred n hn
  rw [matches_repetition_iff]
  dsimp only
  constructor
  · rintro ⟨k, hk, k2, hm, j, hj⟩
    rw [matches_repetition_iff] at hk
    dsimp only at hk
    obtain ⟨n', h1, h2, hr⟩ := hk
    have h3 := h2 (n - 1) rfl
    have : n' = (n - 1).toNat := Nat.le_antisymm h3 h1
    subst this
    refine ⟨(n - 1).toNat + (j + 1), by omega, fun m hm => (by cases hm), ?_⟩
    exact rep_append hr (rep_succ_iff.2 ⟨k2, hm, hj⟩)
  · rintro ⟨n', h1, -, hr⟩
    obtain ⟨j, hj⟩ : ∃ j, n' = (n - 1).toNat + (j + 1) := ⟨n' - n.toNat, by omega⟩
    subst hj
    obtain ⟨k, h3, h4⟩ := rep_split hr
    obtain ⟨k2, h5, h6⟩ := rep_succ_iff.1 h4
    refine ⟨k, ?_, k2, h5, j, h6⟩
    rw [matches_repetition_iff]
    exact ⟨(n - 1).toNat, Nat.le_refl _, fun m hm => (by cases hm; exact Nat.le_refl _), h3⟩

/-- The pushes and patches of `cAtLeast` with `n ≥ 2`, for any push that makes an empty union: `n - 1`
copies, then the last copy and the union loop. After lean-regex's `Loop.introAux`
(correctness/RegexCorrectness/NFA/Semantics/ProofData/Loop.lean): the loop is `Builder.Frag.loopBack`,
joined to the copies by `Builder.Frag.append`. -/
theorem Compiler.atLeastMany_core (comp : Compiler) (lm : LookMatcher) (hay : ByteArray) (hs : Nat)
    (expr : Hir) (greedy : Bool) (n : UInt32) (hn : n ≠ 0) (p : Properties)
    (hit : ∀ (a a' : Builder) (ra : ThompsonRef), a.reverse = false → comp.c expr a = .ok (ra, a') →
      Builder.CompiledS lm hay hs (Matches lm hay hs expr) a a' ra)
    (mk : BuilderM StateID)
    (hmk : ∀ (s : Builder) (id : StateID) (s1 : Builder), mk s = .ok (id, s1) →
      (s1.states = s.states.push (.union #[]) ∨ s1.states = s.states.push (.unionReverse #[])) ∧
      id.asUsize = s.states.size ∧ s1.reverse = s.reverse ∧ s1.lookMatcher = s.lookMatcher)
    {s s' : Builder} {r : ThompsonRef} (hrev : s.reverse = false)
    (h : (do
        let pre ← comp.cExactly expr (n - 1)
        let last ← comp.c expr
        let union ← mk
        Builder.patch pre.end last.start
        Builder.patch last.end union
        Builder.patch union last.start
        pure ({ start := pre.start, «end» := union } : ThompsonRef) : BuilderM ThompsonRef) s = .ok (r, s')) :
    Builder.CompiledS lm hay hs
      (Matches lm hay hs ⟨.repetition ⟨n, none, greedy, expr⟩, p⟩) s s' r := by
  rw [Compiler.bind_ok] at h
  obtain ⟨pre, s1, h1, h⟩ := h
  rw [Compiler.bind_ok] at h
  obtain ⟨last, s2, h2, h⟩ := h
  rw [Compiler.bind_ok] at h
  obtain ⟨un, s3, h3, h⟩ := h
  rw [Compiler.bind_ok] at h
  obtain ⟨_, s4, hp1, h⟩ := h
  rw [Compiler.bind_ok] at h
  obtain ⟨_, s5, hp2, h⟩ := h
  rw [Compiler.bind_ok] at h
  obtain ⟨_, s6, hp3, h⟩ := h
  rw [Compiler.pure_ok] at h
  obtain ⟨hr, hs'⟩ := h
  subst hr; subst hs'
  have hpre := Compiler.cExactly_hir comp lm hay hs expr (n - 1) greedy p hit hrev h1
  have hrev1 : s1.reverse = false := by rw [hpre.1.reverse_eq]; exact hrev
  have hlast := hit s1 s2 last hrev1 h2
  obtain ⟨hU, hun, hrev3, hlm3⟩ := hmk s2 un s3 h3
  obtain ⟨hs4, hr4, hl4⟩ := Builder.patch_meta hp1
  obtain ⟨hs5, hr5, hl5⟩ := Builder.patch_meta hp2
  obtain ⟨hs6, hr6, hl6⟩ := Builder.patch_meta hp3
  have hg1 := hpre.1.grows
  have hg2 := hlast.1.grows
  have hpe := hpre.1.frag.end_mem
  have hle := hlast.1.frag.end_mem
  unfold Builder.InRange at hpe hle
  have hs3sz : s3.states.size = s2.states.size + 1 := by rcases hU with hU | hU <;> simp [hU]
  have hszF : s'.states.size = s2.states.size + 1 := by
    rw [hs6, hs5, hs4, Builder.patchAt_size, Builder.patchAt_size, Builder.patchAt_size, hs3sz]
  have hagr : ∀ u, u < s2.states.size → s3.states[u]? = s2.states[u]? := by
    intro u hu
    rcases hU with hU | hU <;> rw [hU, Array.getElem?_push] <;>
      simp [show u ≠ s2.states.size by omega]
  have hAu : s3.states[s2.states.size]? = some (.union #[]) ∨
      s3.states[s2.states.size]? = some (.unionReverse #[]) := by
    rcases hU with hU | hU
    · left; rw [hU]; simp
    · right; rw [hU]; simp
  have hA3 := hlast.1.frag.mono (by omega) (fun u _ hu => hagr u hu)
  have hL := Builder.Frag.loopBack expr hA3 hun hAu
    (F := Builder.patchAt (Builder.patchAt s3.states last.end un) un last.start) rfl
  have hne_pe_le : pre.end.asUsize ≠ last.end.asUsize := by omega
  have hne_pe_un : pre.end.asUsize ≠ un.asUsize := by omega
  have hag : ∀ u, s.states.size ≤ u → u < s1.states.size →
      (Builder.patchAt (Builder.patchAt s3.states last.end un) un last.start)[u]? = s1.states[u]? := by
    intro u h1 h2
    have e1 : last.end.asUsize ≠ u := by omega
    have e2 : un.asUsize ≠ u := by omega
    rw [Builder.patchAt_getElem?, Builder.patchAt_getElem?]
    simp only [e1, e2, ite_false]
    rw [hagr u (by omega), hlast.1.frame u h2]
  have hApp := Builder.Frag.append hpre.1.frag hL hag
  have hF6 : s'.states = Builder.patchAt
      (Builder.patchAt (Builder.patchAt s3.states last.end un) un last.start) pre.end last.start := by
    rw [hs6, hs5, hs4, Builder.patchAt_comm hne_pe_le, Builder.patchAt_comm hne_pe_un]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · omega
  · intro u hu
    have e1 : pre.end.asUsize ≠ u := by omega
    have e2 : last.end.asUsize ≠ u := by omega
    have e3 : un.asUsize ≠ u := by omega
    rw [hs6, hs5, hs4, Builder.patchAt_getElem?, Builder.patchAt_getElem?, Builder.patchAt_getElem?]
    simp only [e1, e2, e3, ite_false]
    rw [hagr u (by omega), hlast.1.frame u (by omega), hpre.1.frame u hu]
  · rw [hr6, hr5, hr4, hrev3, hlast.1.reverse_eq, hpre.1.reverse_eq]
  · rw [hl6, hl5, hl4, hlm3, hlast.1.lookMatcher_eq, hpre.1.lookMatcher_eq]
  · rw [hszF, hF6]
    exact hApp.congr (fun a b => Compiler.atLeast_lang lm hay hs expr greedy n hn p a b)
  · intro hsp
    have hsp1 := hpre.2 hsp
    have hsp2 := hlast.2 hsp1
    have hsp3 : Builder.SparseSorted s3.states := by
      rcases hU with hU | hU <;> rw [hU] <;> exact hsp2.push (fun ts h => by cases h)
    rw [hs6, hs5, hs4]
    exact ((hsp3.patchAt _ _).patchAt _ _).patchAt _ _

/-- `cAtLeast` with `n ≥ 1`: `expr{n,}`. -/
theorem Compiler.cAtLeast_succ_hir (comp : Compiler) (lm : LookMatcher) (hay : ByteArray) (hs : Nat)
    (expr : Hir) (greedy : Bool) (n : UInt32) (hn : n ≠ 0) (p : Properties)
    (hit : ∀ (a a' : Builder) (ra : ThompsonRef), a.reverse = false → comp.c expr a = .ok (ra, a') →
      Builder.CompiledS lm hay hs (Matches lm hay hs expr) a a' ra)
    {s s' : Builder} {r : ThompsonRef} (hrev : s.reverse = false)
    (h : comp.cAtLeast expr greedy n s = .ok (r, s')) :
    Builder.CompiledS lm hay hs
      (Matches lm hay hs ⟨.repetition ⟨n, none, greedy, expr⟩, p⟩) s s' r := by
  have hn0 : (n == 0) = false := by simpa using hn
  unfold Compiler.cAtLeast at h
  simp only [hn0, Bool.false_eq_true, ite_false] at h
  by_cases h1 : (n == 1) = true
  · simp only [h1, ite_true] at h
    have hn1 : n = 1 := beq_iff_eq.1 h1
    subst hn1
    exact Compiler.atLeastOne_core comp lm hay hs expr greedy p hit _ (Compiler.addUnion_mk greedy) hrev h
  · simp only [h1, Bool.false_eq_true, ite_false] at h
    exact Compiler.atLeastMany_core comp lm hay hs expr greedy n hn p hit _ (Compiler.addUnion_mk greedy) hrev h


/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.Compiler.cAtLeast_succ_hir' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Compiler.cAtLeast_succ_hir



/-- `cRepetition` against `Hir.repetition`: the dispatch to the four repetition compilers. -/
theorem Compiler.cRepetition_hir (comp : Compiler) (lm : LookMatcher) (hay : ByteArray) (hs : Nat)
    (rep : Repetition) (p : Properties) (hmm : ∀ m, rep.max = some m → rep.min ≤ m)
    (hit : ∀ (a a' : Builder) (ra : ThompsonRef), a.reverse = false → comp.c rep.sub a = .ok (ra, a') →
      Builder.CompiledS lm hay hs (Matches lm hay hs rep.sub) a a' ra)
    {s s' : Builder} {r : ThompsonRef} (hrev : s.reverse = false)
    (h : comp.cRepetition rep s = .ok (r, s')) :
    Builder.CompiledS lm hay hs (Matches lm hay hs ⟨.repetition rep, p⟩) s s' r := by
  obtain ⟨mn, mx, g, sub⟩ := rep
  unfold Compiler.cRepetition at h
  cases mx with
  | none =>
    dsimp only at h
    by_cases h0 : mn = 0
    · subst h0
      exact Compiler.cAtLeast_zero_hir comp lm hay hs sub g p hit hrev h
    · exact Compiler.cAtLeast_succ_hir comp lm hay hs sub g mn h0 p hit hrev h
  | some mx =>
    dsimp only at h
    by_cases h01 : (mn == 0 && mx == 1) = true
    · simp only [h01, ite_true] at h
      obtain ⟨hm0, hm1⟩ := Bool.and_eq_true_iff.1 h01
      have e0 : mn = 0 := beq_iff_eq.1 hm0
      have e1 : mx = 1 := beq_iff_eq.1 hm1
      subst e0; subst e1
      exact Compiler.cZeroOrOne_hir comp lm hay hs sub g p hit hrev h
    · simp only [h01, Bool.false_eq_true, ite_false] at h
      by_cases hmm' : (mn == mx) = true
      · simp only [hmm', ite_true] at h
        have e : mn = mx := beq_iff_eq.1 hmm'
        subst e
        exact Compiler.cExactly_hir comp lm hay hs sub _ g p hit hrev h
      · simp only [hmm', Bool.false_eq_true, ite_false] at h
        exact Compiler.cBounded_hir comp lm hay hs sub g mn mx (hmm mx rfl) p hit hrev h


/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.Compiler.cRepetition_hir' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Compiler.cRepetition_hir

/-- `Hir.dot .anyByte` is the class of the whole byte range `0x00-0xFF`. -/
theorem Compiler.dot_anyByte :
    ∃ cls : ClassBytes, cls.ranges = #[⟨0, 255⟩] ∧ ∃ p, Hir.dot .anyByte = ⟨.class (.bytes cls), p⟩ := by
  have h : (Hir.dot .anyByte).kind = .class (.bytes ⟨⟨#[⟨0, 255⟩], false⟩⟩) := by rfl
  exact ⟨⟨⟨#[⟨0, 255⟩], false⟩⟩, rfl, (Hir.dot .anyByte).props, by cases hh : Hir.dot .anyByte; simp_all⟩

/-- A byte class that has every byte matches one byte that exists. -/
theorem Compiler.matches_class_all (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (cls : ClassBytes)
    (p : Properties) (hall : ∀ b, cls.Has b) (a m : Nat) :
    Matches lm hay hs ⟨.class (.bytes cls), p⟩ a m ↔ a < hay.size ∧ m = a + 1 := by
  rw [matches_classBytes_iff]
  constructor
  · rintro ⟨b, hb, -, hm⟩
    have := hb.bound
    simp only [List.length_singleton] at this
    exact ⟨by omega, hm⟩
  · rintro ⟨ha, hm⟩
    have hl : a < hay.data.toList.length := by simpa using ha
    exact ⟨_, (bytesAt_cons (List.drop_eq_getElem_cons hl)).2 rfl, hall _, hm⟩

/-- Repeating a class that has every byte: one byte per copy, all of them in the haystack. -/
theorem Compiler.dotRep (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (cls : ClassBytes)
    (p : Properties) (hall : ∀ b, cls.Has b) :
    ∀ (n a b : Nat), MatchesRep lm hay hs ⟨.class (.bytes cls), p⟩ n a b ↔
      (n = 0 ∧ b = a) ∨ (0 < n ∧ b = a + n ∧ a + n ≤ hay.size) := by
  intro n
  induction n with
  | zero => intro a b; rw [rep_zero_iff]; omega
  | succ n ih =>
    intro a b
    rw [rep_succ_iff]
    constructor
    · rintro ⟨m, hm, hr⟩
      obtain ⟨ha, rfl⟩ := (Compiler.matches_class_all lm hay hs cls p hall a m).1 hm
      rcases (ih _ b).1 hr with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · right; omega
      · right; omega
    · rintro (⟨h1, _⟩ | ⟨-, hb, hle⟩)
      · omega
      · refine ⟨a + 1, (Compiler.matches_class_all lm hay hs cls p hall a _).2 ⟨by omega, rfl⟩, ?_⟩
        rw [ih]
        rcases Nat.eq_zero_or_pos n with h0 | h0
        · left; omega
        · right; omega

/-- The language of the repetition `(?s-u:.)*?`. -/
theorem Compiler.unanchored_lang (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (p : Properties)
    (a b : Nat) :
    Matches lm hay hs ⟨.repetition ⟨0, none, false, Hir.dot .anyByte⟩, p⟩ a b ↔
      b = a ∨ (a ≤ b ∧ b ≤ hay.size) := by
  obtain ⟨cls, hcls, p0, hdot⟩ := Compiler.dot_anyByte
  have hall : ∀ b, cls.Has b := fun b => ⟨⟨0, 255⟩, by simp [hcls], by simp [UInt8.le_iff_toNat_le], by
    have := UInt8.toNat_lt b
    simp [UInt8.le_iff_toNat_le]; omega⟩
  rw [matches_repetition_iff]
  dsimp only
  rw [hdot]
  constructor
  · rintro ⟨n, -, -, hr⟩
    rcases (Compiler.dotRep lm hay hs cls p0 hall n a b).1 hr with ⟨-, hb⟩ | ⟨-, hb, hle⟩
    · left; exact hb
    · right; omega
  · rintro (rfl | ⟨h1, h2⟩)
    · exact ⟨0, Nat.le_refl _, fun m hm => (by cases hm), rep_zero_iff.2 rfl⟩
    · by_cases hba : b = a
      · exact ⟨0, Nat.le_refl _, fun m hm => (by cases hm), rep_zero_iff.2 hba.symm⟩
      · exact ⟨b - a, Nat.zero_le _, fun m hm => (by cases hm),
          (Compiler.dotRep lm hay hs cls p0 hall _ a b).2 (Or.inr ⟨by omega, by omega, by omega⟩)⟩



/-- The unanchored prefix `(?s-u:.)*?` that `compile` adds: no bytes (it exits at once, from any position),
or any bytes from `a` to any `b ≤ hay.size`. -/
theorem Compiler.unanchoredPrefix_compiled (comp : Compiler) (lm : LookMatcher) (hay : ByteArray)
    (hs : Nat) {s s' : Builder} {r : ThompsonRef} (hrev : s.reverse = false)
    (h : comp.cAtLeast (Hir.dot .anyByte) false 0 s = .ok (r, s')) :
    Builder.CompiledS lm hay hs (fun a b => b = a ∨ (a ≤ b ∧ b ≤ hay.size)) s s' r := by
  obtain ⟨cls, hcls, p, hdot⟩ := Compiler.dot_anyByte
  have hit : ∀ (a a' : Builder) (ra : ThompsonRef), a.reverse = false →
      comp.c (Hir.dot .anyByte) a = .ok (ra, a') →
      Builder.CompiledS lm hay hs (Matches lm hay hs (Hir.dot .anyByte)) a a' ra := by
    intro a a' ra _ hc
    rw [hdot] at hc ⊢
    rw [Compiler.c.eq_def] at hc
    exact Compiler.cByteClass_hir lm hay hs cls p
      ⟨fun r hr => by simp [hcls] at hr; subst hr; simp [UInt8.le_iff_toNat_le],
       fun k hk => by simp [hcls] at hk⟩ hc
  exact (Compiler.cAtLeast_zero_hir comp lm hay hs (Hir.dot .anyByte) false p hit hrev h).congr
    (fun a b => Compiler.unanchored_lang lm hay hs p a b)


/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.Compiler.unanchoredPrefix_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Compiler.unanchoredPrefix_compiled

/-- The byte strings the sparse states of `sts` read on a path from `id` to the state `tgt`, one byte
per transition. -/
inductive Compiler.Utf8Compiler.Reads (sts : Array Builder.State) (tgt : StateID) : StateID → List UInt8 → Prop
  | target : Compiler.Utf8Compiler.Reads sts tgt tgt []
  | step (id : StateID) (ts : Array Transition) (t : Transition) (b : UInt8) (rest : List UInt8)
      (h : sts[id.asUsize]? = some (Builder.State.sparse ts)) (ht : t ∈ ts.toList)
      (hb : t.start ≤ b ∧ b ≤ t.end) (hr : Compiler.Utf8Compiler.Reads sts tgt t.next rest) :
      Compiler.Utf8Compiler.Reads sts tgt id (b :: rest)

/-- The byte strings read from node `i` of the open branch `uc`: through a closed transition to a
compiled state; or through the node's last transition, to the next node (to `tgt` from the deepest). -/
inductive Compiler.Utf8Compiler.NodeReads (sts : Array Builder.State) (tgt : StateID) (uc : Array Compiler.Utf8Node) :
    Nat → List UInt8 → Prop
  | closed (i : Nat) (nd : Compiler.Utf8Node) (t : Transition) (b : UInt8) (rest : List UInt8)
      (hi : uc[i]? = some nd) (ht : t ∈ nd.trans.toList) (hb : t.start ≤ b ∧ b ≤ t.end)
      (hr : Compiler.Utf8Compiler.Reads sts tgt t.next rest) : Compiler.Utf8Compiler.NodeReads sts tgt uc i (b :: rest)
  | lastNext (i : Nat) (l : Compiler.Utf8LastTransition) (b : UInt8) (rest : List UInt8)
      (hi : i + 1 < uc.size) (hl : uc[i]?.bind (·.last) = some l) (hb : l.start ≤ b ∧ b ≤ l.end)
      (hr : Compiler.Utf8Compiler.NodeReads sts tgt uc (i + 1) rest) : Compiler.Utf8Compiler.NodeReads sts tgt uc i (b :: rest)
  | lastTarget (i : Nat) (l : Compiler.Utf8LastTransition) (b : UInt8) (hi : i + 1 = uc.size)
      (hl : uc[i]?.bind (·.last) = some l) (hb : l.start ≤ b ∧ b ≤ l.end) :
      Compiler.Utf8Compiler.NodeReads sts tgt uc i [b]

/-- The byte strings the compiler accepts so far: those read from its root. -/
def Compiler.Utf8Compiler.Lang (sts : Array Builder.State) (u : Compiler.Utf8Compiler) (w : List UInt8) : Prop :=
  Compiler.Utf8Compiler.NodeReads sts u.target u.uncompiled 0 w

/-- `w` is read by the ranges one byte each. -/
def Compiler.Utf8Compiler.ReadsSeq (t : Array Utf8.Utf8Range) (w : List UInt8) : Prop :=
  w.length = t.size ∧ ∀ (i : Nat) (hi : i < t.size), ∃ b, w[i]? = some b ∧ t[i].start ≤ b ∧ b ≤ t[i].end

/-- The open branch is exactly the sequence `p`: one node per range, whose last transition is that
range. `p = #[]` is the fresh compiler (the root alone, with nothing open). -/
def Compiler.Utf8Compiler.OpenOn (u : Compiler.Utf8Compiler) (p : Array Utf8.Utf8Range) : Prop :=
  u.uncompiled.size = Nat.max p.size 1 ∧
    (∀ (i : Nat) (hi : i < p.size), u.uncompiled[i]?.bind (·.last) = some ⟨p[i].start, p[i].end⟩) ∧
    (p.size = 0 → u.uncompiled[0]?.bind (·.last) = none ∧ ∀ nd, u.uncompiled[0]? = some nd → nd.trans = #[])

/-- What every step keeps. `target` is the state the sequences end at, the first one pushed (`lo`);
every state after it is a compiled sparse state, sorted, with its transitions going to `target` or to an
earlier compiled state; the cache holds only such states; each node's closed transitions are sorted,
go to `target` or a compiled state, and end before its last transition starts. -/
structure Compiler.Utf8Compiler.Inv (sts : Array Builder.State) (u : Compiler.Utf8Compiler) : Prop where
  target_lt : u.target.asUsize < sts.size
  target_empty : ∃ n, sts[u.target.asUsize]? = some (Builder.State.empty n)
  nonempty : 0 < u.uncompiled.size
  above_sparse : ∀ id : Nat, u.target.asUsize < id → id < sts.size →
    ∃ ts, sts[id]? = some (Builder.State.sparse ts)
  cache : ∀ (i : Nat) (key : Array Transition) (id : StateID), u.compiled.map[i]? = some (some (key, id)) →
    u.target.asUsize < id.asUsize ∧ sts[id.asUsize]? = some (Builder.State.sparse key)
  sparse_ok : ∀ (id : Nat) (ts : Array Transition), sts[id]? = some (Builder.State.sparse ts) →
    u.target.asUsize < id → Builder.SortedTrans ts ∧
      ∀ t ∈ ts.toList, t.next = u.target ∨ (u.target.asUsize < t.next.asUsize ∧ t.next.asUsize < id)
  nodes_ok : ∀ (i : Nat) (nd : Compiler.Utf8Node), u.uncompiled[i]? = some nd → Builder.SortedTrans nd.trans ∧
    (∀ t ∈ nd.trans.toList,
      t.next = u.target ∨ (u.target.asUsize < t.next.asUsize ∧ t.next.asUsize < sts.size)) ∧
    ∀ l, nd.last = some l → l.start ≤ l.end ∧ ∀ t ∈ nd.trans.toList, t.end < l.start

/-- `StateID`'s derived `==` is equality. -/
theorem StateID.eq_of_beq {a b : StateID} (h : (a == b) = true) : a = b := by
  obtain ⟨⟨a3⟩⟩ := a
  obtain ⟨⟨b3⟩⟩ := b
  unfold BEq.beq instBEqStateID at h
  simp [instBEqStateID.beq] at h
  unfold BEq.beq instBEqSmallIndex at h
  simp [instBEqSmallIndex.beq] at h
  subst h; rfl
/-- `Transition`'s derived `==` is equality. -/
theorem Transition.eq_of_beq {a b : Transition} (h : (a == b) = true) : a = b := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  unfold BEq.beq instBEqTransition at h
  simp [instBEqTransition.beq] at h
  obtain ⟨h1, h2, h3⟩ := h
  subst h1 h2; rw [StateID.eq_of_beq h3]
theorem StateID.beq_self (a : StateID) : (a == a) = true := by
  obtain ⟨⟨a3⟩⟩ := a
  unfold BEq.beq instBEqStateID
  simp [instBEqStateID.beq]
  unfold BEq.beq instBEqSmallIndex
  simp [instBEqSmallIndex.beq]
theorem Transition.beq_self (a : Transition) : (a == a) = true := by
  obtain ⟨a1, a2, a3⟩ := a
  unfold BEq.beq instBEqTransition
  simp [instBEqTransition.beq]
  exact StateID.beq_self a3
/-- `==` on arrays of transitions (the `Utf8BoundedMap` keys) is equality. -/
theorem Array.eq_of_beq_transition {a b : Array Transition} (h : (a == b) = true) : a = b := by
  letI : ReflBEq Transition := ⟨fun {a} => Transition.beq_self a⟩
  letI : LawfulBEq Transition := { eq_of_beq := fun {_ _} h => Transition.eq_of_beq h }
  exact eq_of_beq h

/-- `Compiler.Utf8Compiler.new`: the target is a new `empty` state, and nothing is accepted yet. -/
theorem Compiler.Utf8Compiler.new_spec {u : Compiler.Utf8Compiler} {s s' : Builder} (h : Compiler.Utf8Compiler.new s = .ok (u, s')) :
    Compiler.Utf8Compiler.Inv s'.states u ∧ s'.states = s.states.push (Builder.State.empty .ZERO) ∧
      u.target.asUsize = s.states.size ∧ Compiler.Utf8Compiler.OpenOn u #[] ∧
      (∀ w, ¬ Compiler.Utf8Compiler.Lang s'.states u w) ∧ s'.reverse = s.reverse ∧
      s'.lookMatcher = s.lookMatcher := by
  unfold Compiler.Utf8Compiler.new at h
  rw [Compiler.bind_ok] at h
  obtain ⟨id, s1, h1, h2⟩ := h
  rw [Compiler.pure_ok] at h2
  obtain ⟨hu, hs'⟩ := h2
  subst hu; subst hs'
  rw [Builder.addEmpty_eq] at h1
  obtain ⟨hst, hid, hrev, hlm⟩ := Builder.addSpec_ok h1
  have hgt : s'.states[id.asUsize]? = some (Builder.State.empty .ZERO) := by
    rw [hst, hid]; simp
  have h0 : ∀ (i : Nat) (nd : Compiler.Utf8Node), #[({} : Compiler.Utf8Node)][i]? = some nd →
      i = 0 ∧ nd = {} := by
    intro i nd h
    cases i with
    | zero => simp at h; exact ⟨rfl, h.symm⟩
    | succ n => simp at h
  refine ⟨⟨?_, ⟨.ZERO, hgt⟩, ?_, ?_, ?_, ?_, ?_⟩, hst, hid, ?_, ?_, hrev, hlm⟩
  · show id.asUsize < s'.states.size
    simp only [hst, hid, Array.size_push]; omega
  · simp
  · intro i hi hlt
    change id.asUsize < i at hi
    simp only [hst, Array.size_push] at hlt; omega
  · intro i key sid hc
    simp [Utf8BoundedMap.new, Array.getElem?_replicate] at hc
  · intro i ts hts hlt
    change id.asUsize < i at hlt
    simp only [hst, Array.getElem?_push] at hts
    have hne : ¬ i = s.states.size := by omega
    simp only [hne, ite_false] at hts
    rw [Array.getElem?_eq_none (by omega)] at hts
    cases hts
  · intro i nd hnd
    obtain ⟨rfl, rfl⟩ := h0 i nd hnd
    refine ⟨⟨by simp, by simp⟩, by simp, by simp⟩
  · refine ⟨by simp, fun i hi => by simp at hi, fun _ => ⟨by simp, fun nd hnd => ?_⟩⟩
    obtain ⟨-, rfl⟩ := h0 0 nd hnd
    rfl
  · intro w hw
    cases hw with
    | closed i nd t b rest hi ht hb hr =>
      obtain ⟨-, rfl⟩ := h0 0 nd hi
      simp at ht
    | lastNext i l b rest hi hl hb hr =>
      simp at hl
    | lastTarget i l b hi hl hb => simp at hl

/-- A hit of `Utf8BoundedMap.get` is the entry of its slot, with an equal key. -/
theorem Utf8BoundedMap.get_some {m : Utf8BoundedMap} {key : Array Transition} {hash : Nat} {id : StateID}
    (h : m.get key hash = some id) : ∃ k, m.map[hash]? = some (some (k, id)) ∧ k = key := by
  unfold Utf8BoundedMap.get at h
  split at h
  · rename_i k v hkv
    split at h
    · rename_i hk
      injection h with h; subst h
      exact ⟨k, hkv, Array.eq_of_beq_transition hk⟩
    · cases h
  · cases h

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.Compiler.Utf8Compiler.new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Compiler.Utf8Compiler.new_spec

/-- `Compiler.Utf8Compiler.compile`: the state with transitions `node`, a cached one or a new sparse state (a
`node` that is sorted and goes to `target` or to compiled states). The open branch is not touched. -/
theorem Compiler.Utf8Compiler.compile_ok {u u' : Compiler.Utf8Compiler} {s s' : Builder} {node : Array Transition}
    {id : StateID} (hinv : Compiler.Utf8Compiler.Inv s.states u) (hnode : Builder.SortedTrans node)
    (hnext : ∀ t ∈ node.toList,
      t.next = u.target ∨ (u.target.asUsize < t.next.asUsize ∧ t.next.asUsize < s.states.size))
    (h : u.compile node s = .ok ((id, u'), s')) :
    Compiler.Utf8Compiler.Inv s'.states u' ∧ u'.uncompiled = u.uncompiled ∧ u'.target = u.target ∧
      u.target.asUsize < id.asUsize ∧ id.asUsize < s'.states.size ∧
      s'.states[id.asUsize]? = some (Builder.State.sparse node) ∧
      (∀ i, i < s.states.size → s'.states[i]? = s.states[i]?) ∧ s.states.size ≤ s'.states.size ∧
      s'.reverse = s.reverse ∧ s'.lookMatcher = s.lookMatcher := by
  unfold Compiler.Utf8Compiler.compile at h
  have hnew : ∀ x, s.states[x]? ≠ none → x < s.states.size := fun x hx =>
    Nat.lt_of_not_le (fun hle => hx (Array.getElem?_eq_none hle))
  cases hg : u.compiled.get node (u.compiled.hash node) with
  | some cid =>
    rw [hg] at h
    rw [Compiler.pure_ok] at h
    obtain ⟨hp, rfl⟩ := h
    simp only [Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    obtain ⟨k, hk, rfl⟩ := Utf8BoundedMap.get_some hg
    obtain ⟨hlt, hsp⟩ := hinv.cache _ _ _ hk
    exact ⟨hinv, rfl, rfl, hlt, hnew _ (by simp [hsp]), hsp, fun _ _ => rfl, Nat.le_refl _, rfl, rfl⟩
  | none =>
    rw [hg] at h
    simp only [] at h
    rw [Compiler.bind_ok] at h
    obtain ⟨cid, s1, h1, h2⟩ := h
    rw [Compiler.pure_ok] at h2
    obtain ⟨hp, rfl⟩ := h2
    simp only [Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    rw [show Builder.addSparse node = Builder.addSpec (.sparse node) from rfl] at h1
    obtain ⟨hst, hid, hrev, hlm⟩ := Builder.addSpec_ok h1
    have hold : ∀ (i : Nat) (x : Builder.State), s.states[i]? = some x → s'.states[i]? = some x := fun i x hx => by
      have : i < s.states.size := hnew i (by simp [hx])
      simp [hst, Array.getElem?_push, hx, Nat.ne_of_lt this]
    have hsize : s'.states.size = s.states.size + 1 := by simp [hst]
    have hnewget : s'.states[id.asUsize]? = some (Builder.State.sparse node) := by
      simp [hst, hid]
    have htl := hinv.target_lt
    refine ⟨⟨?_, ?_, hinv.nonempty, ?_, ?_, ?_, ?_⟩, rfl, rfl, ?_, ?_, hnewget, ?_, ?_, hrev, hlm⟩
    · show u.target.asUsize < s'.states.size
      omega
    · obtain ⟨n, hn⟩ := hinv.target_empty
      exact ⟨n, hold _ _ hn⟩
    · intro i hi hlt
      by_cases hie : i = s.states.size
      · exact ⟨node, by simp [hst, hie]⟩
      · obtain ⟨ts, hts⟩ := hinv.above_sparse i hi (by omega)
        exact ⟨ts, hold _ _ hts⟩
    · intro i key sid hc
      simp only [Utf8BoundedMap.set, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hc
      split at hc
      · split at hc
        · injection hc with hc; injection hc with hc; injection hc with h1 h2
          subst h1; subst h2
          exact ⟨show u.target.asUsize < id.asUsize by omega, hnewget⟩
        · cases hc
      · obtain ⟨hlt, hsp⟩ := hinv.cache i key sid hc
        exact ⟨hlt, hold _ _ hsp⟩
    · intro i ts hts hlt
      simp only [hst, Array.getElem?_push] at hts
      by_cases hie : i = s.states.size
      · simp only [hie, ite_true] at hts
        injection hts with hts; injection hts with hts; subst hts
        refine ⟨hnode, fun t ht => ?_⟩
        rcases hnext t ht with h | ⟨h1, h2⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, by omega⟩
      · simp only [hie, ite_false] at hts
        exact hinv.sparse_ok i ts hts hlt
    · intro i nd hnd
      obtain ⟨h1, h2, h3⟩ := hinv.nodes_ok i nd hnd
      refine ⟨h1, fun t ht => ?_, h3⟩
      rcases h2 t ht with h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1, by omega⟩
    · show u.target.asUsize < id.asUsize
      omega
    · omega
    · intro i hi
      have := hold i
      simp [hst, Array.getElem?_push, Nat.ne_of_lt hi]
    · omega

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.Compiler.Utf8Compiler.compile_ok' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Compiler.Utf8Compiler.compile_ok

/-! ### `Utf8Compiler.compileFrom` (P20.13i)

Helpers: what `popFreeze`, `topLastFreeze` and `Utf8Node.setLastTransition` do; `Reads` and
`NodeReads` across a longer state array; one round of the loop (`compileFrom_round`) keeps `Inv` and `Lang`;
the loop by induction on the open size (`compileFrom_loop`, `Lean.Loop.forIn_eq_of_monadTail`). -/

section P20_13i
open Compiler Compiler.Utf8Compiler

theorem Utf8Node.setLast_last (nd : Utf8Node) (n : StateID) : (nd.setLastTransition n).last = none := by
  unfold Utf8Node.setLastTransition; split <;> simp_all

theorem Utf8Node.setLast_none (nd : Utf8Node) (n : StateID) (h : nd.last = none) :
    nd.setLastTransition n = nd := by
  unfold Utf8Node.setLastTransition; rw [h]

theorem Utf8Node.setLast_trans_some (nd : Utf8Node) (n : StateID) (l : Utf8LastTransition) (h : nd.last = some l) :
    (nd.setLastTransition n).trans = nd.trans.push ⟨l.start, l.end, n⟩ := by
  unfold Utf8Node.setLastTransition; rw [h]

/-- The transitions of a node after closing: the old ones, and the last one if there was one. -/
theorem Utf8Node.mem_setLast_trans (nd : Utf8Node) (n : StateID) (t : Transition) :
    t ∈ (nd.setLastTransition n).trans.toList ↔ t ∈ nd.trans.toList ∨
      ∃ l, nd.last = some l ∧ t = ⟨l.start, l.end, n⟩ := by
  cases hl : nd.last with
  | none => rw [Utf8Node.setLast_none nd n hl]; simp
  | some l => rw [Utf8Node.setLast_trans_some nd n l hl]; simp [Array.toList_push]

/-- `x` is the target or a state made after it, inside the array. -/
def Utf8Compiler.Ok (sts : Array Builder.State) (tgt x : StateID) : Prop :=
  x = tgt ∨ (tgt.asUsize < x.asUsize ∧ x.asUsize < sts.size)

theorem Utf8Compiler.Reads.mono {sts sts' : Array Builder.State} {tgt x : StateID} {w : List UInt8}
    (hext : ∀ i, i < sts.size → sts'[i]? = sts[i]?) (h : Utf8Compiler.Reads sts tgt x w) :
    Utf8Compiler.Reads sts' tgt x w := by
  induction h with
  | target => exact .target
  | step id ts t b rest hh ht hb hr ih =>
    have : id.asUsize < sts.size := Nat.lt_of_not_le fun hc => by
      rw [Array.getElem?_eq_none hc] at hh
      cases hh
    exact .step id ts t b rest (by rw [hext _ this]; exact hh) ht hb ih

theorem Utf8Compiler.Reads.unmono {sts sts' : Array Builder.State} {tgt : StateID}
    (hext : ∀ i, i < sts.size → sts'[i]? = sts[i]?)
    (hte : ∃ n, sts[tgt.asUsize]? = some (Builder.State.empty n)) (htl : tgt.asUsize < sts.size)
    (hsp : ∀ (id : Nat) (ts : Array Transition), sts[id]? = some (Builder.State.sparse ts) →
      tgt.asUsize < id → ∀ t ∈ ts.toList, t.next = tgt ∨ (tgt.asUsize < t.next.asUsize ∧ t.next.asUsize < id))
    {x : StateID} {w : List UInt8} (h : Utf8Compiler.Reads sts' tgt x w) :
    Utf8Compiler.Ok sts tgt x → Utf8Compiler.Reads sts tgt x w := by
  induction h with
  | target => intro _; exact .target
  | step id ts t b rest hh ht hb hr ih =>
    intro hok
    rcases hok with rfl | ⟨h1, h2⟩
    · obtain ⟨n, hn⟩ := hte
      rw [hext _ htl, hn] at hh
      cases hh
    · rw [hext _ h2] at hh
      refine .step id ts t b rest hh ht hb (ih ?_)
      rcases hsp _ ts hh h1 t ht with h | ⟨h3, h4⟩
      · exact Or.inl h
      · exact Or.inr ⟨h3, by omega⟩

theorem Utf8Compiler.Reads.inv_sparse {sts : Array Builder.State} {tgt id : StateID} {ts : Array Transition}
    {w : List UInt8} (hsp : sts[id.asUsize]? = some (Builder.State.sparse ts)) (hne : id ≠ tgt)
    (h : Utf8Compiler.Reads sts tgt id w) :
    ∃ b rest t, w = b :: rest ∧ t ∈ ts.toList ∧ t.start ≤ b ∧ b ≤ t.end ∧
      Utf8Compiler.Reads sts tgt t.next rest := by
  cases h with
  | target => exact absurd rfl hne
  | step _ ts' t b rest hh ht hb hr =>
    rw [hsp] at hh
    injection hh with hh; injection hh with hh; subst hh
    exact ⟨b, rest, t, rfl, ht, hb.1, hb.2, hr⟩

theorem Utf8Compiler.NodeReads.top_inv {sts : Array Builder.State} {tgt : StateID} {uc : Array Utf8Node}
    {j : Nat} {w : List UInt8} (hj : j + 1 = uc.size)
    (hl : ∀ nd, uc[j]? = some nd → nd.last = none) (h : Utf8Compiler.NodeReads sts tgt uc j w) :
    ∃ nd t b rest, w = b :: rest ∧ uc[j]? = some nd ∧ t ∈ nd.trans.toList ∧ t.start ≤ b ∧ b ≤ t.end ∧
      Utf8Compiler.Reads sts tgt t.next rest := by
  cases h with
  | closed _ nd t b rest hi ht hb hr => exact ⟨nd, t, b, rest, rfl, hi, ht, hb.1, hb.2, hr⟩
  | lastNext _ l b rest hi hl' hb hr => omega
  | lastTarget _ l b hi hl' hb =>
    obtain ⟨nd, hnd, hnl⟩ : ∃ nd, uc[j]? = some nd ∧ nd.last = some l := by
      cases hh : uc[j]? with
      | none => rw [hh] at hl'; simp at hl'
      | some nd => rw [hh] at hl'; exact ⟨nd, rfl, by simpa using hl'⟩
    rw [hl nd hnd] at hnl; cases hnl


/-- One round of `compileFrom`, on the open branch `uc` (`m + 2` nodes): closing the top node's last
transition to `next`, or popping the top node into the state `id` (with the transitions the closed top
node has) and closing the one below to `id`, accept the same strings. -/
theorem Utf8Compiler.NodeReads.pop_equiv {sts sts' : Array Builder.State} {tgt next id : StateID}
    {uc : Array Utf8Node} {m : Nat} {nd : Utf8Node} (hsz : uc.size = m + 2) (hnd : uc[m + 1]? = some nd)
    (hext : ∀ i, i < sts.size → sts'[i]? = sts[i]?)
    (hun : ∀ x w, Utf8Compiler.Ok sts tgt x → Utf8Compiler.Reads sts' tgt x w → Utf8Compiler.Reads sts tgt x w)
    (hid : sts'[id.asUsize]? = some (Builder.State.sparse (nd.setLastTransition next).trans)) (hidt : id ≠ tgt)
    (hnext : Utf8Compiler.Ok sts tgt next)
    (hnodes : ∀ (i : Nat) (nd' : Utf8Node), uc[i]? = some nd' → ∀ t ∈ nd'.trans.toList, Utf8Compiler.Ok sts tgt t.next) (w : List UInt8) :
    Utf8Compiler.NodeReads sts tgt (uc.modify (m + 1) (·.setLastTransition next)) 0 w ↔
      Utf8Compiler.NodeReads sts' tgt (uc.pop.modify m (·.setLastTransition id)) 0 w := by
  have hTs : (uc.modify (m + 1) (·.setLastTransition next)).size = m + 2 := by simp [hsz]
  have hT's : (uc.pop.modify m (·.setLastTransition id)).size = m + 1 := by simp [hsz]
  have hT : ∀ i, i < m + 1 → (uc.modify (m + 1) (·.setLastTransition next))[i]? = uc[i]? := by
    intro i hi
    rw [Array.getElem?_modify]
    split <;> first | omega | rfl
  have hTtop : (uc.modify (m + 1) (·.setLastTransition next))[m + 1]? = some (nd.setLastTransition next) := by
    rw [Array.getElem?_modify, ite_eq_left rfl, hnd]; rfl
  have hT' : ∀ i, i < m → (uc.pop.modify m (·.setLastTransition id))[i]? = uc[i]? := by
    intro i hi
    rw [Array.getElem?_modify]
    split
    · omega
    · rw [Array.getElem?_pop]; split <;> first | omega | rfl
  have hT'top : ∀ nd1, uc[m]? = some nd1 →
      (uc.pop.modify m (·.setLastTransition id))[m]? = some (nd1.setLastTransition id) := by
    intro nd1 h1
    rw [Array.getElem?_modify, ite_eq_left rfl, Array.getElem?_pop, ite_eq_left (by omega), h1]; rfl
  have hm' : ∀ x (rest : List UInt8), Utf8Compiler.Ok sts tgt x → Utf8Compiler.Reads sts tgt x rest →
      Utf8Compiler.Reads sts' tgt x rest := fun x rest _ h => Utf8Compiler.Reads.mono hext h
  -- reading the top node's transitions: the state `id` reads them
  have hidreads : ∀ (b : UInt8) (rest : List UInt8) (t : Transition), t ∈ (nd.setLastTransition next).trans.toList →
      t.start ≤ b → b ≤ t.end → Utf8Compiler.Reads sts tgt t.next rest → Utf8Compiler.Reads sts' tgt id (b :: rest) := by
    intro b rest t ht hb1 hb2 hr
    exact .step id _ t b rest hid ht ⟨hb1, hb2⟩ (Utf8Compiler.Reads.mono hext hr)
  constructor
  · intro h
    have key : ∀ i (w : List UInt8), Utf8Compiler.NodeReads sts tgt (uc.modify (m + 1) (·.setLastTransition next)) i w →
        i < m + 1 → Utf8Compiler.NodeReads sts' tgt (uc.pop.modify m (·.setLastTransition id)) i w := by
      intro i w h
      induction h with
      | closed i nd1 t b rest hi ht hb hr =>
        intro hlt
        by_cases him : i = m
        · subst him
          rw [hT _ hlt] at hi
          refine .closed _ (nd1.setLastTransition id) t b rest (hT'top nd1 hi) ?_ hb (Utf8Compiler.Reads.mono hext hr)
          rw [Utf8Node.mem_setLast_trans]; exact Or.inl ht
        · rw [hT _ hlt] at hi
          exact .closed _ nd1 t b rest (by rw [hT' i (by omega)]; exact hi) ht hb (Utf8Compiler.Reads.mono hext hr)
      | lastNext i l b rest hi hl hb hr ih =>
        intro hlt
        by_cases him : i = m
        · subst him
          rw [hT _ hlt] at hl
          obtain ⟨nd1, hn1, hn1l⟩ : ∃ nd1, uc[i]? = some nd1 ∧ nd1.last = some l := by
            cases hh : uc[i]? with
            | none => rw [hh] at hl; simp at hl
            | some nd1 => rw [hh] at hl; exact ⟨nd1, rfl, by simpa using hl⟩
          obtain ⟨nd2, t, b2, rest2, hw, hn2, ht2, hb21, hb22, hr2⟩ :=
            Utf8Compiler.NodeReads.top_inv (sts := sts) (tgt := tgt)
              (uc := uc.modify (i + 1) (·.setLastTransition next)) (j := i + 1) (by omega)
              (fun nd' hn' => by
                rw [hTtop] at hn'; injection hn' with hn'; subst hn'; exact Utf8Node.setLast_last _ _) hr
          rw [hTtop] at hn2; injection hn2 with hn2; subst hn2
          subst hw
          refine .closed _ (nd1.setLastTransition id) ⟨l.start, l.end, id⟩ b (b2 :: rest2) (hT'top nd1 hn1) ?_ hb
            (hidreads b2 rest2 t ht2 hb21 hb22 hr2)
          rw [Utf8Node.mem_setLast_trans]; exact Or.inr ⟨l, hn1l, rfl⟩
        · rw [hT _ hlt] at hl
          have hl' : (uc.pop.modify m (·.setLastTransition id))[i]?.bind (·.last) = some l := by
            rw [hT' i (by omega)]; exact hl
          exact .lastNext i l b rest (by omega) hl' hb (ih (by omega))
      | lastTarget i l b hi hl hb => omega
    exact key 0 w h (by omega)
  · intro h
    have key : ∀ i (w : List UInt8), Utf8Compiler.NodeReads sts' tgt (uc.pop.modify m (·.setLastTransition id)) i w →
        Utf8Compiler.NodeReads sts tgt (uc.modify (m + 1) (·.setLastTransition next)) i w := by
      intro i w h
      induction h with
      | closed i nd1 t b rest hi ht hb hr =>
        have hlt : i < m + 1 := Nat.lt_of_not_le fun hc => by
          rw [Array.getElem?_eq_none (by omega)] at hi; cases hi
        by_cases him : i = m
        · subst him
          obtain ⟨nd0, hn0, hn0e⟩ : ∃ nd0, uc[i]? = some nd0 ∧ nd0.setLastTransition id = nd1 := by
            cases hh : uc[i]? with
            | none => rw [Array.getElem?_modify, ite_eq_left rfl, Array.getElem?_pop] at hi; simp [hh] at hi
            | some nd0 =>
              rw [hT'top nd0 hh] at hi; injection hi with hi; exact ⟨nd0, rfl, hi⟩
          subst hn0e
          rcases (Utf8Node.mem_setLast_trans nd0 id t).1 ht with ht0 | ⟨l, hl, rfl⟩
          · exact .closed _ nd0 t b rest (by rw [hT _ hlt]; exact hn0) ht0 hb
              (hun _ _ (hnodes _ _ hn0 t ht0) hr)
          · obtain ⟨b2, rest2, t2, hw, ht2, hb21, hb22, hr2⟩ := Utf8Compiler.Reads.inv_sparse hid hidt hr
            subst hw
            have hok2 : Utf8Compiler.Ok sts tgt t2.next := by
              rcases (Utf8Node.mem_setLast_trans nd next t2).1 ht2 with h3 | ⟨l2, hl2, rfl⟩
              · exact hnodes _ _ hnd t2 h3
              · exact hnext
            refine .lastNext i l b _ (by omega) (by rw [hT _ hlt, hn0]; simpa using hl) hb
              (.closed _ (nd.setLastTransition next) t2 b2 rest2 hTtop ht2 ⟨hb21, hb22⟩ (hun _ _ hok2 hr2))
        · rw [hT' i (by omega)] at hi
          exact .closed _ nd1 t b rest (by rw [hT _ hlt]; exact hi) ht hb (hun _ _ (hnodes _ _ hi t ht) hr)
      | lastNext i l b rest hi hl hb hr ih =>
        have hlt : i < m := by omega
        rw [hT' i hlt] at hl
        exact .lastNext i l b rest (by omega) (by rw [hT _ (by omega)]; exact hl) hb ih
      | lastTarget i l b hi hl hb =>
        have him : i = m := by omega
        subst him
        obtain ⟨nd0, hn0⟩ : ∃ nd0, uc[i]? = some nd0 := by
          cases hh : uc[i]? with
          | none => rw [Array.getElem?_modify, ite_eq_left rfl, Array.getElem?_pop] at hl; simp [hh] at hl
          | some nd0 => exact ⟨nd0, rfl⟩
        rw [hT'top nd0 hn0] at hl
        simp [Utf8Node.setLast_last] at hl
    exact key 0 w h


theorem Utf8Compiler.topLastFreeze_uncompiled (u : Utf8Compiler) (n : StateID) :
    (u.topLastFreeze n).uncompiled = u.uncompiled.modify (u.uncompiled.size - 1) (·.setLastTransition n) := rfl

theorem Utf8Compiler.Inv.pop {sts : Array Builder.State} {u : Utf8Compiler} (hinv : Utf8Compiler.Inv sts u)
    (h2 : 2 ≤ u.uncompiled.size) : Utf8Compiler.Inv sts { u with uncompiled := u.uncompiled.pop } where
  target_lt := hinv.target_lt
  target_empty := hinv.target_empty
  nonempty := by simp only [Array.size_pop]; omega
  above_sparse := hinv.above_sparse
  cache := hinv.cache
  sparse_ok := hinv.sparse_ok
  nodes_ok := fun i nd hnd => by
    refine hinv.nodes_ok i nd ?_
    simp only [Array.getElem?_pop] at hnd
    split at hnd
    · exact hnd
    · cases hnd

/-- The node a closed last transition leaves is sorted, goes to compiled states, and has no last one. -/
theorem Utf8Compiler.Inv.setLast {sts : Array Builder.State} {u : Utf8Compiler} (hinv : Utf8Compiler.Inv sts u)
    {nd : Utf8Node} (hnd : ∃ i : Nat, u.uncompiled[i]? = some nd) {next : StateID}
    (hnext : Utf8Compiler.Ok sts u.target next) :
    Builder.SortedTrans (nd.setLastTransition next).trans ∧
      (∀ t ∈ (nd.setLastTransition next).trans.toList,
        t.next = u.target ∨ (u.target.asUsize < t.next.asUsize ∧ t.next.asUsize < sts.size)) := by
  obtain ⟨i, hi⟩ := hnd
  obtain ⟨h1, h2, h3⟩ := hinv.nodes_ok i nd hi
  cases hl : nd.last with
  | none => rw [Utf8Node.setLast_none nd next hl]; exact ⟨h1, h2⟩
  | some l =>
    obtain ⟨hl1, hl2⟩ := h3 l hl
    rw [Utf8Node.setLast_trans_some nd next l hl]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [Array.toList_push, List.pairwise_append]
      refine ⟨h1.1, by simp, ?_⟩
      intro a ha b hb
      simp at hb; subst hb
      exact hl2 a ha
    · intro t ht
      rw [Array.toList_push] at ht
      rcases List.mem_append.1 ht with ht | ht
      · exact h1.2 t ht
      · simp at ht; subst ht; exact hl1
    · intro t ht
      rw [Array.toList_push] at ht
      rcases List.mem_append.1 ht with ht | ht
      · exact h2 t ht
      · simp at ht; subst ht; exact hnext

theorem Utf8Compiler.Inv.topLastFreeze {sts : Array Builder.State} {u : Utf8Compiler}
    (hinv : Utf8Compiler.Inv sts u) {next : StateID} (hnext : Utf8Compiler.Ok sts u.target next) :
    Utf8Compiler.Inv sts (u.topLastFreeze next) where
  target_lt := hinv.target_lt
  target_empty := hinv.target_empty
  nonempty := by simp only [Utf8Compiler.topLastFreeze_uncompiled, Array.size_modify]; exact hinv.nonempty
  above_sparse := hinv.above_sparse
  cache := hinv.cache
  sparse_ok := hinv.sparse_ok
  nodes_ok := fun i nd hnd => by
    simp only [Utf8Compiler.topLastFreeze_uncompiled, Array.getElem?_modify] at hnd
    split at hnd
    · rename_i hi
      cases hh : u.uncompiled[i]? with
      | none => rw [hh] at hnd; cases hnd
      | some nd0 =>
        rw [hh] at hnd; injection hnd with hnd; subst hnd
        obtain ⟨hs, ht⟩ := Utf8Compiler.Inv.setLast hinv ⟨i, hh⟩ hnext
        exact ⟨hs, ht, fun l hl => by rw [Utf8Node.setLast_last] at hl; cases hl⟩
    · exact hinv.nodes_ok i nd hnd


theorem Utf8Compiler.back_eq {uc : Array Utf8Node} {m : Nat} {nd : Utf8Node} (hsz : uc.size = m + 2)
    (hnd : uc[m + 1]? = some nd) : uc.back! = nd := by
  unfold Array.back!
  rw [show uc.size - 1 = m + 1 by omega]
  simp [getElem!_def, hnd]

theorem Utf8Compiler.compileFrom_round {self u2 : Utf8Compiler} {s s2 : Builder} {next id : StateID}
    (hinv : Utf8Compiler.Inv s.states self) (hnext : Utf8Compiler.Ok s.states self.target next)
    (h2 : 2 ≤ self.uncompiled.size)
    (h : ((self.popFreeze next).2.compile (self.popFreeze next).1) s = .ok ((id, u2), s2)) :
    Utf8Compiler.Inv s2.states u2 ∧ u2.target = self.target ∧ u2.uncompiled = self.uncompiled.pop ∧
      Utf8Compiler.Ok s2.states self.target id ∧
      (∀ w, Utf8Compiler.Lang s2.states (u2.topLastFreeze id) w ↔
        Utf8Compiler.Lang s.states (self.topLastFreeze next) w) ∧
      (∀ i, i < s.states.size → s2.states[i]? = s.states[i]?) ∧ s.states.size ≤ s2.states.size ∧
      s2.reverse = s.reverse ∧ s2.lookMatcher = s.lookMatcher := by
  obtain ⟨m, hsz⟩ : ∃ m, self.uncompiled.size = m + 2 := ⟨self.uncompiled.size - 2, by omega⟩
  obtain ⟨nd, hnd⟩ : ∃ nd, self.uncompiled[m + 1]? = some nd := ⟨_, Array.getElem?_eq_getElem (by omega)⟩
  have hback := Utf8Compiler.back_eq hsz hnd
  have hpf : (self.popFreeze next).1 = (nd.setLastTransition next).trans := by
    show (self.uncompiled.back!.setLastTransition next).trans = _
    rw [hback]
  have hpf2 : (self.popFreeze next).2 = { self with uncompiled := self.uncompiled.pop } := rfl
  rw [hpf, hpf2] at h
  have hinvp := Utf8Compiler.Inv.pop hinv h2
  obtain ⟨hs, ht⟩ := Utf8Compiler.Inv.setLast hinv ⟨m + 1, hnd⟩ hnext
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ :=
    Utf8Compiler.compile_ok (u := { self with uncompiled := self.uncompiled.pop }) hinvp hs ht h
  have c3' : u2.target = self.target := c3
  have c4' : self.target.asUsize < id.asUsize := c4
  refine ⟨c1, c3', c2, Or.inr ⟨c4', c5⟩, ?_, c7, c8, c9, c10⟩
  intro w
  show Utf8Compiler.NodeReads s2.states u2.target (u2.uncompiled.modify (u2.uncompiled.size - 1) (·.setLastTransition id)) 0 w ↔
    Utf8Compiler.NodeReads s.states self.target (self.uncompiled.modify (self.uncompiled.size - 1) (·.setLastTransition next)) 0 w
  rw [c3', c2, hsz, show m + 2 - 1 = m + 1 by omega]
  simp only [Array.size_pop, hsz, show m + 2 - 1 - 1 = m by omega]
  symm
  refine Utf8Compiler.NodeReads.pop_equiv hsz hnd c7 ?_ ?_ ?_ hnext ?_ w
  · intro x w hx hr
    exact Utf8Compiler.Reads.unmono c7 hinv.target_empty hinv.target_lt (fun i ts h1 h2 => (hinv.sparse_ok i ts h1 h2).2) hr hx
  · rw [hback] at *; exact c6
  · intro e; rw [e] at c4'; omega
  · exact fun i nd' hi t ht' => (hinv.nodes_ok i nd' hi).2.1 t ht'


/-- The body of `compileFrom`'s loop. -/
def Utf8Compiler.compileFromBody (k : Nat) (_ : Unit) (st : Utf8Compiler × StateID) :
    BuilderM (ForInStep (Utf8Compiler × StateID)) :=
  if k + 1 < st.fst.uncompiled.size then do
    let __x ← (st.fst.popFreeze st.snd).snd.compile (st.fst.popFreeze st.snd).fst
    pure (ForInStep.yield (__x.snd, __x.fst))
  else pure (ForInStep.done (st.fst, st.snd))

theorem Utf8Compiler.compileFrom_loop (k : Nat) : ∀ (n : Nat) (self : Utf8Compiler) (next : StateID)
    (s : Builder) (r : Utf8Compiler × StateID) (s' : Builder),
    self.uncompiled.size = k + 1 + n → Utf8Compiler.Inv s.states self →
    Utf8Compiler.Ok s.states self.target next →
    (forIn (m := BuilderM) Lean.Loop.mk (self, next) (Utf8Compiler.compileFromBody k)) s = .ok (r, s') →
    Utf8Compiler.Inv s'.states r.1 ∧ Utf8Compiler.Ok s'.states r.1.target r.2 ∧ r.1.target = self.target ∧
      r.1.uncompiled.size = k + 1 ∧ (∀ i, i < k + 1 → r.1.uncompiled[i]? = self.uncompiled[i]?) ∧
      (∀ w, Utf8Compiler.Lang s'.states (r.1.topLastFreeze r.2) w ↔
        Utf8Compiler.Lang s.states (self.topLastFreeze next) w) ∧
      (∀ i, i < s.states.size → s'.states[i]? = s.states[i]?) ∧ s.states.size ≤ s'.states.size ∧
      s'.reverse = s.reverse ∧ s'.lookMatcher = s.lookMatcher := by
  intro n
  induction n with
  | zero =>
    intro self next s r s' hsz hinv hnext h
    simp only [ForIn.forIn] at h
    rw [Lean.Loop.forIn_eq_of_monadTail, Compiler.bind_ok] at h
    obtain ⟨st, s1, h1, h2⟩ := h
    have hc : ¬ (k + 1 < self.uncompiled.size) := by omega
    simp only [Utf8Compiler.compileFromBody, hc, ↓reduceIte] at h1
    rw [Compiler.pure_ok] at h1
    obtain ⟨rfl, rfl⟩ := h1
    simp only [] at h2
    rw [Compiler.pure_ok] at h2
    obtain ⟨rfl, rfl⟩ := h2
    exact ⟨hinv, hnext, rfl, by simpa using hsz, fun _ _ => rfl, fun _ => Iff.rfl, fun _ _ => rfl,
      Nat.le_refl _, rfl, rfl⟩
  | succ n ih =>
    intro self next s r s' hsz hinv hnext h
    simp only [ForIn.forIn] at h
    rw [Lean.Loop.forIn_eq_of_monadTail, Compiler.bind_ok] at h
    obtain ⟨st, s1, h1, h2⟩ := h
    have hc : k + 1 < self.uncompiled.size := by omega
    simp only [Utf8Compiler.compileFromBody, hc, ↓reduceIte] at h1
    rw [Compiler.bind_ok] at h1
    obtain ⟨⟨id, u2⟩, s2, h3, h4⟩ := h1
    rw [Compiler.pure_ok] at h4
    obtain ⟨rfl, rfl⟩ := h4
    simp only [] at h2
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ :=
      Utf8Compiler.compileFrom_round hinv hnext (by omega) h3
    have hsz2 : u2.uncompiled.size = k + 1 + n := by rw [c3]; simp only [Array.size_pop]; omega
    obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩ :=
      ih u2 id s1 r s' hsz2 c1 (by rw [c2]; exact c4) h2
    refine ⟨d1, d2, by rw [d3, c2], d4, fun i hi => ?_, fun w => (d6 w).trans (c5 w),
      fun i hi => by rw [d7 i (by have := c7; omega), c6 i hi], by omega, by rw [d9, c8], by rw [d10, c9]⟩
    rw [d5 i hi, c3, Array.getElem?_pop, ite_eq_left (by omega)]


/-- Closing the last transition of the top node to `target` changes nothing a string reads (the
deepest node's last transition goes there: `NodeReads.lastTarget`). -/
theorem Utf8Compiler.NodeReads.close_target {sts : Array Builder.State} {tgt : StateID}
    (hte : ∃ n, sts[tgt.asUsize]? = some (Builder.State.empty n)) {uc : Array Utf8Node} {m : Nat}
    (hsz : uc.size = m + 1) (w : List UInt8) :
    Utf8Compiler.NodeReads sts tgt (uc.modify m (·.setLastTransition tgt)) 0 w ↔
      Utf8Compiler.NodeReads sts tgt uc 0 w := by
  have hT : ∀ i, i ≠ m → (uc.modify m (·.setLastTransition tgt))[i]? = uc[i]? := by
    intro i hi
    rw [Array.getElem?_modify]
    split <;> first | omega | rfl
  have hTtop : ∀ nd0, uc[m]? = some nd0 →
      (uc.modify m (·.setLastTransition tgt))[m]? = some (nd0.setLastTransition tgt) := by
    intro nd0 h0
    rw [Array.getElem?_modify, ite_eq_left rfl, h0]; rfl
  have hTs : (uc.modify m (·.setLastTransition tgt)).size = m + 1 := by simp [hsz]
  have hrd : ∀ rest, Utf8Compiler.Reads sts tgt tgt rest → rest = [] := by
    intro rest hr
    cases hr with
    | target => rfl
    | step _ ts t b rest' hh => obtain ⟨n, hn⟩ := hte; rw [hn] at hh; cases hh
  constructor
  · intro h
    have key : ∀ i (w : List UInt8), Utf8Compiler.NodeReads sts tgt (uc.modify m (·.setLastTransition tgt)) i w →
        Utf8Compiler.NodeReads sts tgt uc i w := by
      intro i w h
      induction h with
      | closed i nd1 t b rest hi ht hb hr =>
        by_cases him : i = m
        · subst him
          obtain ⟨nd0, hn0⟩ : ∃ nd0, uc[i]? = some nd0 := by
            cases hh : uc[i]? with
            | none => rw [Array.getElem?_modify, ite_eq_left rfl, hh] at hi; cases hi
            | some nd0 => exact ⟨nd0, rfl⟩
          rw [hTtop nd0 hn0] at hi; injection hi with hi; subst hi
          rcases (Utf8Node.mem_setLast_trans nd0 tgt t).1 ht with ht0 | ⟨l, hl, rfl⟩
          · exact .closed _ nd0 t b rest hn0 ht0 hb hr
          · have := hrd _ hr; subst this
            exact .lastTarget i l b hsz.symm (by rw [hn0]; simpa using hl) hb
        · rw [hT i him] at hi
          exact .closed _ nd1 t b rest hi ht hb hr
      | lastNext i l b rest hi hl hb hr ih =>
        have him : i ≠ m := fun e => by
          subst e
          obtain ⟨nd0, hn0⟩ : ∃ nd0, uc[i]? = some nd0 := by
            cases hh : uc[i]? with
            | none => rw [Array.getElem?_modify, ite_eq_left rfl, hh] at hl; simp at hl
            | some nd0 => exact ⟨nd0, rfl⟩
          rw [hTtop nd0 hn0] at hl; simp [Utf8Node.setLast_last] at hl
        rw [hT i him] at hl
        exact .lastNext i l b rest (by omega) hl hb ih
      | lastTarget i l b hi hl hb =>
        have him : i = m := by omega
        subst him
        obtain ⟨nd0, hn0⟩ : ∃ nd0, uc[i]? = some nd0 := by
          cases hh : uc[i]? with
          | none => rw [Array.getElem?_modify, ite_eq_left rfl, hh] at hl; simp at hl
          | some nd0 => exact ⟨nd0, rfl⟩
        rw [hTtop nd0 hn0] at hl; simp [Utf8Node.setLast_last] at hl
    exact key 0 w h
  · intro h
    have key : ∀ i (w : List UInt8), Utf8Compiler.NodeReads sts tgt uc i w →
        Utf8Compiler.NodeReads sts tgt (uc.modify m (·.setLastTransition tgt)) i w := by
      intro i w h
      induction h with
      | closed i nd1 t b rest hi ht hb hr =>
        by_cases him : i = m
        · subst him
          exact .closed _ (nd1.setLastTransition tgt) t b rest (hTtop nd1 hi)
            ((Utf8Node.mem_setLast_trans nd1 tgt t).2 (Or.inl ht)) hb hr
        · rw [← hT i him] at hi
          exact .closed _ nd1 t b rest hi ht hb hr
      | lastNext i l b rest hi hl hb hr ih =>
        have him : i ≠ m := by omega
        rw [← hT i him] at hl
        exact .lastNext i l b rest (by omega) hl hb ih
      | lastTarget i l b hi hl hb =>
        have him : i = m := by omega
        subst him
        obtain ⟨nd0, hn0, hn0l⟩ : ∃ nd0, uc[i]? = some nd0 ∧ nd0.last = some l := by
          cases hh : uc[i]? with
          | none => rw [hh] at hl; simp at hl
          | some nd0 => rw [hh] at hl; exact ⟨nd0, rfl, by simpa using hl⟩
        exact .closed _ (nd0.setLastTransition tgt) ⟨l.start, l.end, tgt⟩ b [] (hTtop nd0 hn0)
          ((Utf8Node.mem_setLast_trans nd0 tgt _).2 (Or.inr ⟨l, hn0l, rfl⟩)) hb .target
    exact key 0 w h

theorem Utf8Compiler.Lang_topLastFreeze_target {sts : Array Builder.State} {u : Utf8Compiler}
    (hte : ∃ n, sts[u.target.asUsize]? = some (Builder.State.empty n)) (hne : 0 < u.uncompiled.size)
    (w : List UInt8) :
    Utf8Compiler.Lang sts (u.topLastFreeze u.target) w ↔ Utf8Compiler.Lang sts u w := by
  obtain ⟨m, hm⟩ : ∃ m, u.uncompiled.size = m + 1 := ⟨u.uncompiled.size - 1, by omega⟩
  show Utf8Compiler.NodeReads sts u.target
    (u.uncompiled.modify (u.uncompiled.size - 1) (·.setLastTransition u.target)) 0 w ↔ _
  rw [hm, show m + 1 - 1 = m by omega]
  exact Utf8Compiler.NodeReads.close_target hte hm w

end P20_13i

/-- `Compiler.Utf8Compiler.compileFrom`: compiles the open branch below node `k` (bottom up, sharing equal
states), and closes node `k`'s last transition to the state it made. The same strings are accepted;
nodes above `k` are as they were. -/
theorem Compiler.Utf8Compiler.compileFrom_spec {u u' : Compiler.Utf8Compiler} {s s' : Builder} (p : Array Utf8.Utf8Range)
    (k : Nat) (hinv : Compiler.Utf8Compiler.Inv s.states u) (hopen : Compiler.Utf8Compiler.OpenOn u p)
    (hk : k < u.uncompiled.size) (h : u.compileFrom k s = .ok (u', s')) :
    Compiler.Utf8Compiler.Inv s'.states u' ∧ u'.target = u.target ∧ u'.uncompiled.size = k + 1 ∧
      (∀ i, i < k → u'.uncompiled[i]? = u.uncompiled[i]?) ∧
      u'.uncompiled[k]?.bind (·.last) = none ∧
      (∀ w, Compiler.Utf8Compiler.Lang s'.states u' w ↔ Compiler.Utf8Compiler.Lang s.states u w) ∧
      (∀ i, i < s.states.size → s'.states[i]? = s.states[i]?) ∧ s.states.size ≤ s'.states.size ∧
      s'.reverse = s.reverse ∧ s'.lookMatcher = s.lookMatcher := by
  unfold Compiler.Utf8Compiler.compileFrom at h
  rw [Compiler.bind_ok] at h
  obtain ⟨r, s1, h1, h2⟩ := h
  rw [Compiler.pure_ok] at h2
  obtain ⟨rfl, rfl⟩ := h2
  have h1' : forIn (m := BuilderM) Lean.Loop.mk (u, u.target) (Utf8Compiler.compileFromBody k) s = .ok (r, s') := h1
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩ :=
    Utf8Compiler.compileFrom_loop k (u.uncompiled.size - (k + 1)) u u.target s r s' (by omega) hinv (Or.inl rfl) h1'
  have hnode : r.1.uncompiled[k]? = some (r.1.uncompiled[k]'(by omega)) := Array.getElem?_eq_getElem (by omega)
  refine ⟨Utf8Compiler.Inv.topLastFreeze d1 d2, d3, ?_, ?_, ?_, fun w => (d6 w).trans
    ((Utf8Compiler.Lang_topLastFreeze_target hinv.target_empty hinv.nonempty w).trans Iff.rfl), d7, d8, d9, d10⟩
  · show (r.1.uncompiled.modify (r.1.uncompiled.size - 1) _).size = k + 1
    rw [Array.size_modify]; exact d4
  · intro i hi
    show (r.1.uncompiled.modify (r.1.uncompiled.size - 1) _)[i]? = _
    rw [Array.getElem?_modify]
    split
    · omega
    · exact d5 i (by omega)
  · show (r.1.uncompiled.modify (r.1.uncompiled.size - 1) _)[k]?.bind _ = none
    rw [Array.getElem?_modify, d4, ite_eq_left (by omega), hnode]
    simp [Utf8Node.setLast_last]

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.Compiler.Utf8Compiler.compileFrom_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Compiler.Utf8Compiler.compileFrom_spec

/-! ### `Utf8Compiler.add` (P20.13j)

Helpers: `addSuffix` as a closed form (`addSuffix_uncompiled`: the old nodes with the top one's last transition
set, then one node per later range); `prefixLen` is the `k` of `StepR` (`prefixLen_eq`, by `takeWhile` on the
zip); the node `compileFrom k` leaves at `k` (`compileFrom_node`); the strings the new branch reads
(`SeqFrom`, `addNodes_lang`: the old ones, or `ReadsSeq t`); what `StepR` gives (`add_prep`). -/

section P20_13j
open Compiler Compiler.Utf8Compiler

def Utf8Compiler.newNode (r : Utf8.Utf8Range) : Utf8Node := ⟨#[], some ⟨r.start, r.end⟩⟩

theorem foldl_push_map {α β : Type} (f : α → β) (l : List α) (init : Array β) :
    l.foldl (fun a r => a.push (f r)) init = init ++ (l.map f).toArray := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih => simp [ih]

theorem Utf8Compiler.addSuffix_uncompiled (u : Utf8Compiler) (t : Array Utf8.Utf8Range) (k : Nat) (hk : k < t.size) :
    (u.addSuffix t[k:]).uncompiled =
      u.uncompiled.modify (u.uncompiled.size - 1) (fun n => { n with last := some ⟨t[k].start, t[k].end⟩ }) ++
        (t.extract (k + 1) t.size).map Utf8Compiler.newNode := by
  have hs : t[k:] = t[k...*] := by
    simp [Std.Rci.Sliceable.mkSlice, Array.toSubarray, Std.Rci.HasRcoIntersection.intersection]
  have hl : Std.Slice.toList t[k:] = t.toList.drop k := by
    rw [hs]; exact Array.toList_mkSlice_rci
  have hf : t[k:][0]! = t[k] := by
    rw [hs, getElem!_pos _ _ (by simp; omega)]; rw [Subarray.getElem_eq_getElem_array]; simp [Nat.min_eq_left (Nat.le_of_lt hk)]
  unfold Utf8Compiler.addSuffix
  simp only [Id.run]
  rw [Subarray.forIn_eq_forIn_toList]
  rw [Subarray.toList_drop, hl, hf]
  simp only [List.forIn_pure_yield_eq_foldl]
  have h1 : (fun (b : Array Utf8Node) (a : Utf8.Utf8Range) => b.push { last := some { start := a.start, «end» := a.end } }) =
      fun b a => b.push (Utf8Compiler.newNode a) := rfl
  show (List.foldl _ _ _) = _
  rw [h1, foldl_push_map]
  have h2 : t.extract (k + 1) t.size = (t.toList.drop (k + 1)).toArray := by
    apply Array.ext'
    simp [Array.toList_extract, List.extract]
    exact List.take_of_length_le (by simp)
  rw [h2, List.drop_drop]
  simp [List.map_toArray]

theorem List.length_takeWhile_eq_of {α : Type} (f : α → Bool) : ∀ (l : List α) (k : Nat) (hk : k < l.length),
    (∀ j (hj : j < k), f (l[j]'(by omega)) = true) → f (l[k]) = false → (l.takeWhile f).length = k := by
  intro l
  induction l with
  | nil => intro k hk; simp at hk
  | cons a l ih =>
    intro k hk h1 h2
    cases k with
    | zero => simp at h2; simp [h2]
    | succ k =>
      have ha : f a = true := by simpa using h1 0 (by omega)
      simp only [List.takeWhile_cons, ha, ite_true, List.length_cons]
      have := ih k (by simpa using hk) (fun j hj => by simpa using h1 (j + 1) (by omega)) (by simpa using h2)
      omega

theorem Array.size_takeWhile_eq_of {α : Type} (f : α → Bool) (a : Array α) (k : Nat) (hk : k < a.size)
    (h1 : ∀ j (hj : j < k), f (a[j]'(by omega)) = true) (h2 : f a[k] = false) : (a.takeWhile f).size = k := by
  rw [← Array.length_toList, Array.toList_takeWhile]
  exact List.length_takeWhile_eq_of f a.toList k (by simpa using hk) (fun j hj => by simpa using h1 j hj) (by simpa using h2)

theorem Utf8Compiler.prefixLen_eq (t : Array Utf8.Utf8Range) (uc : Array Utf8Node) (k : Nat) (hkt : k < t.size)
    (hku : k < uc.size)
    (h1 : ∀ j, j < k → uc[j]?.bind (·.last) = some ⟨t[j]!.start, t[j]!.end⟩)
    (h2 : ∀ l, uc[k]?.bind (·.last) = some l → l.start ≠ t[k]!.start) :
    ((t.zip uc).takeWhile fun (range, node) =>
      node.last.any fun t => t.start == range.start && t.end == range.end).size = k := by
  refine Array.size_takeWhile_eq_of _ _ k (by simp [Array.size_zip]; omega) ?_ ?_
  · intro j hj
    have := h1 j hj
    rw [Array.getElem?_eq_getElem (by omega)] at this
    simp only [Option.bind_some] at this
    have e : t[j]! = t[j]'(by omega) := getElem!_pos t j (by omega)
    rw [e] at this
    simp [Array.getElem_zip, this]
  · have e : t[k]! = t[k] := getElem!_pos t k hkt
    simp only [Array.getElem_zip]
    cases hl : uc[k].last with
    | none => simp
    | some l =>
      have := h2 l (by rw [Array.getElem?_eq_getElem hku]; simpa using hl)
      rw [e] at this
      simp [this]

/-- Node `k` of the result of `compileFrom k` is the old node with its last transition closed to a state
`id` that is the target or a state made after it. -/
theorem Utf8Compiler.compileFrom_node {u u' : Utf8Compiler} {s s' : Builder} {k : Nat}
    (hinv : Utf8Compiler.Inv s.states u) (hk : k < u.uncompiled.size) (h : u.compileFrom k s = .ok (u', s')) :
    ∃ nd id, u.uncompiled[k]? = some nd ∧ Utf8Compiler.Ok s'.states u.target id ∧
      u'.uncompiled[k]? = some (nd.setLastTransition id) := by
  unfold Compiler.Utf8Compiler.compileFrom at h
  rw [Compiler.bind_ok] at h
  obtain ⟨r, s1, h1, h2⟩ := h
  rw [Compiler.pure_ok] at h2
  obtain ⟨rfl, rfl⟩ := h2
  have h1' : forIn (m := BuilderM) Lean.Loop.mk (u, u.target) (Utf8Compiler.compileFromBody k) s = .ok (r, s') := h1
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩ :=
    Utf8Compiler.compileFrom_loop k (u.uncompiled.size - (k + 1)) u u.target s r s' (by omega) hinv (Or.inl rfl) h1'
  have hnode : r.1.uncompiled[k]? = u.uncompiled[k]? := d5 k (by omega)
  have hsome : u.uncompiled[k]? = some u.uncompiled[k] := Array.getElem?_eq_getElem hk
  refine ⟨u.uncompiled[k], r.2, hsome, by rw [← d3]; exact d2, ?_⟩
  show (r.1.uncompiled.modify (r.1.uncompiled.size - 1) _)[k]? = _
  rw [Array.getElem?_modify, d4, ite_eq_left (by omega), hnode, hsome]
  rfl

/-- `ReadsSeq` of the ranges from index `i` on. -/
def Utf8Compiler.SeqFrom (t : Array Utf8.Utf8Range) (i : Nat) (w : List UInt8) : Prop :=
  w.length + i = t.size ∧
    ∀ (j : Nat) (hj : i + j < t.size), ∃ b, w[j]? = some b ∧ t[i + j].start ≤ b ∧ b ≤ t[i + j].end

theorem Utf8Compiler.ReadsSeq_iff (t : Array Utf8.Utf8Range) (w : List UInt8) :
    Utf8Compiler.ReadsSeq t w ↔ Utf8Compiler.SeqFrom t 0 w := by
  unfold Utf8Compiler.ReadsSeq Utf8Compiler.SeqFrom
  simp only [Nat.add_zero, Nat.zero_add]

theorem Utf8Compiler.SeqFrom_nil (t : Array Utf8.Utf8Range) (i : Nat) :
    Utf8Compiler.SeqFrom t i [] ↔ i = t.size := by
  unfold Utf8Compiler.SeqFrom
  constructor
  · rintro ⟨h, -⟩; simpa using h
  · rintro rfl; exact ⟨by simp, fun j hj => by omega⟩

theorem Utf8Compiler.SeqFrom_cons (t : Array Utf8.Utf8Range) (i : Nat) (b : UInt8) (rest : List UInt8) :
    Utf8Compiler.SeqFrom t i (b :: rest) ↔
      ∃ h : i < t.size, (t[i].start ≤ b ∧ b ≤ t[i].end) ∧ Utf8Compiler.SeqFrom t (i + 1) rest := by
  unfold Utf8Compiler.SeqFrom
  constructor
  · rintro ⟨hl, hj⟩
    have hi : i < t.size := by simp at hl; omega
    obtain ⟨b', hb', h1, h2⟩ := hj 0 (by omega)
    simp at hb'; subst hb'
    refine ⟨hi, ⟨by simpa using h1, by simpa using h2⟩, by simp at hl; omega, fun j hj' => ?_⟩
    obtain ⟨b2, hb2, h3, h4⟩ := hj (j + 1) (by omega)
    exact ⟨b2, by simpa using hb2, by simpa only [Nat.add_assoc, Nat.add_comm 1 j] using h3,
      by simpa only [Nat.add_assoc, Nat.add_comm 1 j] using h4⟩
  · rintro ⟨hi, ⟨h1, h2⟩, hl, hj⟩
    refine ⟨by simp; omega, fun j hj' => ?_⟩
    cases j with
    | zero => exact ⟨b, by simp, by simpa using h1, by simpa using h2⟩
    | succ j =>
      obtain ⟨b2, hb2, h3, h4⟩ := hj j (by omega)
      exact ⟨b2, by simpa using hb2, by simpa only [Nat.add_assoc, Nat.add_comm 1 j] using h3,
        by simpa only [Nat.add_assoc, Nat.add_comm 1 j] using h4⟩

section addSuffixFacts
variable {t : Array Utf8.Utf8Range} {k : Nat} {uc1 uc' : Array Utf8Node}

theorem addNodes_size (hk : k < t.size) (hsz1 : uc1.size = k + 1)
    (hnew : uc' = uc1.modify k (fun n => { n with last := some ⟨t[k].start, t[k].end⟩ }) ++
      (t.extract (k + 1) t.size).map Utf8Compiler.newNode) : uc'.size = t.size := by
  subst hnew; simp [hsz1]; omega

theorem addNodes_lt (hk : k < t.size) (hsz1 : uc1.size = k + 1)
    (hnew : uc' = uc1.modify k (fun n => { n with last := some ⟨t[k].start, t[k].end⟩ }) ++
      (t.extract (k + 1) t.size).map Utf8Compiler.newNode) (i : Nat) (hi : i < k) : uc'[i]? = uc1[i]? := by
  subst hnew
  rw [Array.getElem?_append_left (by simp [hsz1]; omega), Array.getElem?_modify, ite_eq_right (by omega)]

theorem addNodes_k (hk : k < t.size) (hsz1 : uc1.size = k + 1)
    (hnew : uc' = uc1.modify k (fun n => { n with last := some ⟨t[k].start, t[k].end⟩ }) ++
      (t.extract (k + 1) t.size).map Utf8Compiler.newNode) (nd : Utf8Node) (hnd : uc1[k]? = some nd) :
    uc'[k]? = some { nd with last := some ⟨t[k].start, t[k].end⟩ } := by
  subst hnew
  rw [Array.getElem?_append_left (by simp [hsz1]), Array.getElem?_modify, ite_eq_left rfl, hnd]; rfl

theorem addNodes_gt (hk : k < t.size) (hsz1 : uc1.size = k + 1)
    (hnew : uc' = uc1.modify k (fun n => { n with last := some ⟨t[k].start, t[k].end⟩ }) ++
      (t.extract (k + 1) t.size).map Utf8Compiler.newNode) (i : Nat) (hki : k < i) (hi : i < t.size) :
    uc'[i]? = some (Utf8Compiler.newNode t[i]) := by
  subst hnew
  rw [Array.getElem?_append_right (by simp [hsz1]; omega)]
  rw [Array.size_modify, hsz1, Array.getElem?_map, Array.getElem?_extract, ite_eq_left (by omega)]
  rw [Array.getElem?_eq_getElem (by omega)]
  simp only [Option.map_some]
  congr 3
  omega
end addSuffixFacts

section addSuffixLang
variable {t : Array Utf8.Utf8Range} {k : Nat} {uc1 uc' : Array Utf8Node} (sts : Array Builder.State) (tgt : StateID)
  (hk : k < t.size) (hsz1 : uc1.size = k + 1)
  (hnew : uc' = uc1.modify k (fun n => { n with last := some ⟨t[k].start, t[k].end⟩ }) ++
      (t.extract (k + 1) t.size).map Utf8Compiler.newNode)
include hk hsz1 hnew

theorem addNodes_gt_mp (i : Nat) (w : List UInt8) (h : Utf8Compiler.NodeReads sts tgt uc' i w) :
    k < i → Utf8Compiler.SeqFrom t i w := by
  have hsz := addNodes_size hk hsz1 hnew
  induction h with
  | closed i nd tr b rest hi ht hb hr =>
    intro hki
    have hit : i < t.size := by
      have := (Array.getElem?_eq_some_iff.1 hi).1; omega
    rw [addNodes_gt hk hsz1 hnew i hki hit] at hi
    cases hi
    simp [Utf8Compiler.newNode] at ht
  | lastNext i l b rest hi hl hb hr ih =>
    intro hki
    have hit : i < t.size := by omega
    have e := addNodes_gt hk hsz1 hnew i hki hit
    rw [e] at hl
    simp [Utf8Compiler.newNode] at hl
    subst hl
    exact (Utf8Compiler.SeqFrom_cons t i b rest).2 ⟨hit, hb, ih (by omega)⟩
  | lastTarget i l b hi hl hb =>
    intro hki
    have hit : i < t.size := by omega
    have e := addNodes_gt hk hsz1 hnew i hki hit
    rw [e] at hl
    simp [Utf8Compiler.newNode] at hl
    subst hl
    exact (Utf8Compiler.SeqFrom_cons t i b []).2 ⟨hit, hb, (Utf8Compiler.SeqFrom_nil t (i + 1)).2 (by omega)⟩

theorem addNodes_gt_mpr : ∀ (w : List UInt8) (i : Nat), k < i → i < t.size → Utf8Compiler.SeqFrom t i w →
    Utf8Compiler.NodeReads sts tgt uc' i w := by
  have hsz := addNodes_size hk hsz1 hnew
  intro w
  induction w with
  | nil =>
    intro i _ hit h
    have := (Utf8Compiler.SeqFrom_nil t i).1 h; omega
  | cons b rest ih =>
    intro i hki hit h
    obtain ⟨_, hb, hr⟩ := (Utf8Compiler.SeqFrom_cons t i b rest).1 h
    have e := addNodes_gt hk hsz1 hnew i hki hit
    have hl : uc'[i]?.bind (·.last) = some ⟨t[i].start, t[i].end⟩ := by
      rw [e]; simp [Utf8Compiler.newNode]
    by_cases hlast : i + 1 = t.size
    · have hn := (Utf8Compiler.SeqFrom_nil t (i + 1))
      have hrest : rest = [] := by
        have := hr.1; apply List.eq_nil_of_length_eq_zero; omega
      subst hrest
      exact .lastTarget i _ b (by omega) hl hb
    · exact .lastNext i _ b rest (by omega) hl hb (ih (i + 1) (by omega) (by omega) hr)
end addSuffixLang

section addSuffixLang2
variable {t : Array Utf8.Utf8Range} {k : Nat} {uc1 uc' : Array Utf8Node} 
  (hk : k < t.size) (hsz1 : uc1.size = k + 1)
  (hnew : uc' = uc1.modify k (fun n => { n with last := some ⟨t[k].start, t[k].end⟩ }) ++
      (t.extract (k + 1) t.size).map Utf8Compiler.newNode)
  (hpre : ∀ (i : Nat) (hi : i < k), uc1[i]?.bind (·.last) = some ⟨t[i].start, t[i].end⟩)
  (hlk : uc1[k]?.bind (·.last) = none)
include hk hsz1 hnew hpre hlk

/-- The nodes `i ≤ k` of the new branch have the transitions of the old ones. -/
theorem addNodes_trans_mp (i : Nat) (hi : i ≤ k) (nd : Utf8Node) (h : uc'[i]? = some nd) :
    ∃ nd1, uc1[i]? = some nd1 ∧ nd.trans = nd1.trans := by
  rcases Nat.lt_or_ge i k with hlt | hge
  · rw [addNodes_lt hk hsz1 hnew i hlt] at h; exact ⟨nd, h, rfl⟩
  · have hik : i = k := by omega
    subst hik
    have h1 : uc1[i]? = some uc1[i] := Array.getElem?_eq_getElem (by omega)
    rw [addNodes_k hk hsz1 hnew _ h1] at h
    cases h; exact ⟨_, h1, rfl⟩

theorem addNodes_trans_mpr (i : Nat) (hi : i ≤ k) (nd1 : Utf8Node) (h : uc1[i]? = some nd1) :
    ∃ nd, uc'[i]? = some nd ∧ nd.trans = nd1.trans := by
  rcases Nat.lt_or_ge i k with hlt | hge
  · rw [← addNodes_lt hk hsz1 hnew i hlt] at h; exact ⟨nd1, h, rfl⟩
  · have hik : i = k := by omega
    subst hik
    exact ⟨_, addNodes_k hk hsz1 hnew _ h, rfl⟩

theorem addNodes_last_lt (i : Nat) (hi : i < k) :
    uc'[i]?.bind (·.last) = some ⟨t[i].start, t[i].end⟩ := by
  rw [addNodes_lt hk hsz1 hnew i hi]; exact hpre i hi

theorem addNodes_last_k : uc'[k]?.bind (·.last) = some ⟨t[k].start, t[k].end⟩ := by
  have h1 : uc1[k]? = some uc1[k] := Array.getElem?_eq_getElem (by omega)
  rw [addNodes_k hk hsz1 hnew _ h1]; rfl

theorem addNodes_le_mp (sts : Array Builder.State) (tgt : StateID) (i : Nat) (w : List UInt8) (h : Utf8Compiler.NodeReads sts tgt uc' i w) :
    i ≤ k → Utf8Compiler.NodeReads sts tgt uc1 i w ∨ Utf8Compiler.SeqFrom t i w := by
  have hsz := addNodes_size hk hsz1 hnew
  induction h with
  | closed i nd tr b rest hi ht hb hr =>
    intro hik
    obtain ⟨nd1, h1, h2⟩ := addNodes_trans_mp hk hsz1 hnew hpre hlk i hik nd hi
    exact Or.inl (.closed i nd1 tr b rest h1 (by rw [← h2]; exact ht) hb hr)
  | lastNext i l b rest hi hl hb hr ih =>
    intro hik
    rcases Nat.lt_or_ge i k with hlt | hge
    · have hl1 := addNodes_last_lt hk hsz1 hnew hpre hlk i hlt
      rw [hl1] at hl; cases hl
      rcases ih (by omega) with h1 | h1
      · exact Or.inl (.lastNext i _ b rest (by omega) (hpre i hlt) hb h1)
      · exact Or.inr ((Utf8Compiler.SeqFrom_cons t i b rest).2 ⟨by omega, hb, h1⟩)
    · have hik' : i = k := by omega
      subst hik'
      have hl1 := addNodes_last_k hk hsz1 hnew hpre hlk
      rw [hl1] at hl; cases hl
      exact Or.inr ((Utf8Compiler.SeqFrom_cons t i b rest).2 ⟨hk, hb,
        addNodes_gt_mp sts tgt hk hsz1 hnew (i + 1) rest hr (by omega)⟩)
  | lastTarget i l b hi hl hb =>
    intro hik
    have hik' : i = k := by omega
    subst hik'
    have hl1 := addNodes_last_k hk hsz1 hnew hpre hlk
    rw [hl1] at hl; cases hl
    exact Or.inr ((Utf8Compiler.SeqFrom_cons t i b []).2 ⟨hk, hb, (Utf8Compiler.SeqFrom_nil t (i + 1)).2 (by omega)⟩)

theorem addNodes_le_mpr_left (sts : Array Builder.State) (tgt : StateID) (i : Nat) (w : List UInt8) (h : Utf8Compiler.NodeReads sts tgt uc1 i w) :
    Utf8Compiler.NodeReads sts tgt uc' i w := by
  have hsz := addNodes_size hk hsz1 hnew
  induction h with
  | closed i nd tr b rest hi ht hb hr =>
    have hik : i ≤ k := by have := (Array.getElem?_eq_some_iff.1 hi).1; omega
    obtain ⟨nd2, h1, h2⟩ := addNodes_trans_mpr hk hsz1 hnew hpre hlk i hik nd hi
    exact .closed i nd2 tr b rest h1 (by rw [h2]; exact ht) hb hr
  | lastNext i l b rest hi hl hb hr ih =>
    have hlt : i < k := by omega
    exact .lastNext i l b rest (by omega) (by rw [addNodes_lt hk hsz1 hnew i hlt]; exact hl) hb ih
  | lastTarget i l b hi hl hb =>
    have hik : i = k := by omega
    subst hik
    rw [hlk] at hl; cases hl

theorem addNodes_le_mpr_right (sts : Array Builder.State) (tgt : StateID) : ∀ (n i : Nat) (w : List UInt8), i + n = k → Utf8Compiler.SeqFrom t i w →
    Utf8Compiler.NodeReads sts tgt uc' i w := by
  have hsz := addNodes_size hk hsz1 hnew
  intro n
  induction n with
  | zero =>
    intro i w hik h
    have hik' : i = k := by omega
    subst hik'
    cases w with
    | nil => have := (Utf8Compiler.SeqFrom_nil t i).1 h; omega
    | cons b rest =>
      obtain ⟨_, hb, hr⟩ := (Utf8Compiler.SeqFrom_cons t i b rest).1 h
      have hl1 := addNodes_last_k hk hsz1 hnew hpre hlk
      by_cases hlast : i + 1 = t.size
      · have hrest : rest = [] := by
          have := hr.1; apply List.eq_nil_of_length_eq_zero; omega
        subst hrest
        exact .lastTarget i _ b (by omega) hl1 hb
      · exact .lastNext i _ b rest (by omega) hl1 hb
          (addNodes_gt_mpr sts tgt hk hsz1 hnew rest (i + 1) (by omega) (by omega) hr)
  | succ n ih =>
    intro i w hik h
    cases w with
    | nil => have := (Utf8Compiler.SeqFrom_nil t i).1 h; omega
    | cons b rest =>
      obtain ⟨_, hb, hr⟩ := (Utf8Compiler.SeqFrom_cons t i b rest).1 h
      exact .lastNext i _ b rest (by omega) (addNodes_last_lt hk hsz1 hnew hpre hlk i (by omega)) hb
        (ih (i + 1) rest (by omega) hr)

theorem addNodes_lang (sts : Array Builder.State) (tgt : StateID) (w : List UInt8) :
    Utf8Compiler.NodeReads sts tgt uc' 0 w ↔
      Utf8Compiler.NodeReads sts tgt uc1 0 w ∨ Utf8Compiler.ReadsSeq t w := by
  rw [Utf8Compiler.ReadsSeq_iff]
  constructor
  · intro h; exact addNodes_le_mp hk hsz1 hnew hpre hlk sts tgt 0 w h (by omega)
  · rintro (h | h)
    · exact addNodes_le_mpr_left hk hsz1 hnew hpre hlk sts tgt 0 w h
    · exact addNodes_le_mpr_right hk hsz1 hnew hpre hlk sts tgt k 0 w (by omega) h
end addSuffixLang2

end P20_13j

/-- What `Compiler.Utf8Compiler.add` needs of `t` added after `p` (the array form of `Utf8.Step`, P13.43): they
share `k` equal leading ranges, `k` is inside both, and `t`'s range at `k` lies wholly after `p`'s; the
first sequence (`p = #[]`) only needs a range. -/
def Compiler.Utf8Compiler.StepR (p t : Array Utf8.Utf8Range) : Prop :=
  (p.size = 0 ∧ 0 < t.size) ∨
    ∃ k, k < p.size ∧ k < t.size ∧ (∀ j, j < k → p[j]! = t[j]!) ∧ p[k]!.end < t[k]!.start

section P20_13j_add
open Compiler Compiler.Utf8Compiler

theorem Utf8Compiler.addSuffix_target (u : Utf8Compiler) (r : Subarray Utf8.Utf8Range) :
    (u.addSuffix r).target = u.target := rfl

theorem Utf8Compiler.addSuffix_compiled (u : Utf8Compiler) (r : Subarray Utf8.Utf8Range) :
    (u.addSuffix r).compiled = u.compiled := rfl

/-- What `add` needs of the shared prefix: the `k` of `StepR`, `prefixLen`'s two facts, and that closing node
`k`'s last transition to any state leaves only transitions that end before `t[k]` starts. -/
theorem Utf8Compiler.add_prep {u : Utf8Compiler} {s : Builder} (p t : Array Utf8.Utf8Range)
    (hinv : Utf8Compiler.Inv s.states u) (hopen : Utf8Compiler.OpenOn u p)
    (hstep : Utf8Compiler.StepR p t) :
    ∃ k, ∃ hk : k < t.size, k < u.uncompiled.size ∧
      (∀ (i : Nat) (hi : i < k), u.uncompiled[i]?.bind (·.last) = some ⟨t[i].start, t[i].end⟩) ∧
      (∀ l, u.uncompiled[k]?.bind (·.last) = some l → l.start ≠ t[k].start) ∧
      (∀ nd, u.uncompiled[k]? = some nd → ∀ (id : StateID) (x : Transition),
        x ∈ (nd.setLastTransition id).trans.toList → x.end < t[k].start) := by
  obtain ⟨hsz, hlast, hfirst⟩ := hopen
  rcases hstep with ⟨hp0, ht0⟩ | ⟨k, hkp, hkt, heq, hlt⟩
  · refine ⟨0, ht0, by rw [hsz, hp0]; simp, fun i hi => by omega, ?_, ?_⟩
    · intro l hl; rw [(hfirst hp0).1] at hl; cases hl
    · intro nd hnd id x hx
      have hn := (hfirst hp0).2 nd hnd
      have hl : nd.last = none := by
        have := (hfirst hp0).1; rw [hnd] at this; simpa using this
      rw [Utf8Node.setLast_none nd id hl, hn] at hx
      simp at hx
  · have hku : k < u.uncompiled.size := by rw [hsz]; exact Nat.lt_of_lt_of_le hkp (Nat.le_max_left _ _)
    have hlk := hlast k hkp
    have hnd : u.uncompiled[k]? = some u.uncompiled[k] := Array.getElem?_eq_getElem hku
    rw [hnd] at hlk
    simp only [Option.bind_some] at hlk
    obtain ⟨hn1, hn2, hn3⟩ := hinv.nodes_ok k _ hnd
    obtain ⟨hl1, hl2⟩ := hn3 _ hlk
    have ep : p[k]! = p[k] := getElem!_pos p k hkp
    have et : t[k]! = t[k] := getElem!_pos t k hkt
    rw [ep, et] at hlt
    have hl1' : p[k].start ≤ p[k].end := hl1
    refine ⟨k, hkt, hku, fun i hi => ?_, ?_, ?_⟩
    · have := hlast i (by omega)
      have e : p[i]! = t[i]! := heq i hi
      rw [getElem!_pos p i (by omega), getElem!_pos t i (by omega)] at e
      rw [this, e]
    · intro l hl
      rw [hnd] at hl
      simp only [Option.bind_some] at hl
      rw [hlk] at hl; cases hl
      intro hs
      have h1 := UInt8.le_iff_toNat_le.1 hl1'
      have h2 := UInt8.lt_iff_toNat_lt.1 hlt
      have h3 := congrArg UInt8.toNat hs
      simp only at h3
      omega
    · intro nd hnd' id x hx
      rw [hnd] at hnd'
      cases hnd'
      rw [Utf8Node.mem_setLast_trans] at hx
      have h1 := UInt8.le_iff_toNat_le.1 hl1'
      have h2 := UInt8.lt_iff_toNat_lt.1 hlt
      rcases hx with hx | ⟨l, hl, rfl⟩
      · have := hl2 x hx
        have h3 : x.end.toNat < p[k].start.toNat := UInt8.lt_iff_toNat_lt.1 this
        exact UInt8.lt_iff_toNat_lt.2 (by omega)
      · rw [hlk] at hl; cases hl
        exact hlt

/-- `Compiler.Utf8Compiler.add`: the sequence `t`, which sorts after the last one `p`, joins the accepted strings
and becomes the open branch. -/
theorem Compiler.Utf8Compiler.add_spec {u u' : Compiler.Utf8Compiler} {s s' : Builder} (p t : Array Utf8.Utf8Range)
    (hinv : Compiler.Utf8Compiler.Inv s.states u) (hopen : Compiler.Utf8Compiler.OpenOn u p)
    (hstep : Compiler.Utf8Compiler.StepR p t) (ht : ∀ (i : Nat) (hi : i < t.size), t[i].start ≤ t[i].end)
    (h : u.add t s = .ok (u', s')) :
    Compiler.Utf8Compiler.Inv s'.states u' ∧ u'.target = u.target ∧ Compiler.Utf8Compiler.OpenOn u' t ∧
      (∀ w, Compiler.Utf8Compiler.Lang s'.states u' w ↔ Compiler.Utf8Compiler.Lang s.states u w ∨ Compiler.Utf8Compiler.ReadsSeq t w) ∧
      (∀ i, i < s.states.size → s'.states[i]? = s.states[i]?) ∧ s.states.size ≤ s'.states.size ∧
      s'.reverse = s.reverse ∧ s'.lookMatcher = s.lookMatcher := by
  obtain ⟨k, hkt, hku, hpre, hdiff, hnode⟩ := Utf8Compiler.add_prep p t hinv hopen hstep
  have hpl : ((t.zip u.uncompiled).takeWhile fun (range, node) =>
      node.last.any fun t => t.start == range.start && t.end == range.end).size = k :=
    Utf8Compiler.prefixLen_eq t u.uncompiled k hkt hku
      (fun j hj => by rw [hpre j hj, getElem!_pos t j (by omega)]) (by rw [getElem!_pos t k hkt]; exact hdiff)
  unfold Compiler.Utf8Compiler.add at h
  rw [hpl] at h
  rw [Compiler.bind_ok] at h
  obtain ⟨u1, s1, h1, h2⟩ := h
  rw [Compiler.pure_ok] at h2
  obtain ⟨hu', hs'⟩ := h2
  subst hu'; subst hs'
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := Compiler.Utf8Compiler.compileFrom_spec p k hinv hopen hku h1
  obtain ⟨nd, id, hnd, hid, hnd1⟩ := Utf8Compiler.compileFrom_node hinv hku h1
  have hnew := Utf8Compiler.addSuffix_uncompiled u1 t k hkt
  rw [show u1.uncompiled.size - 1 = k by omega] at hnew
  have hpre1 : ∀ (i : Nat) (hi : i < k), u1.uncompiled[i]?.bind (·.last) = some ⟨t[i].start, t[i].end⟩ :=
    fun i hi => by rw [c4 i hi]; exact hpre i hi
  have hsz := addNodes_size hkt c3 hnew
  have hlk := c5
  have e1 : (u1.addSuffix t[k:]).target = u1.target := rfl
  have e2 : (u1.addSuffix t[k:]).compiled = u1.compiled := rfl
  have hlang := addNodes_lang hkt c3 hnew hpre1 hlk s'.states u1.target
  have hk1 : ∀ x ∈ (nd.setLastTransition id).trans.toList, x.end < t[k].start :=
    fun x hx => hnode nd hnd id x hx
  have hinv' : Utf8Compiler.Inv s'.states (u1.addSuffix t[k:]) :=
    { target_lt := by rw [e1]; exact c1.target_lt
      target_empty := by rw [e1]; exact c1.target_empty
      nonempty := by rw [hsz]; omega
      above_sparse := fun id hid1 hid2 => by rw [e1] at hid1; exact c1.above_sparse id hid1 hid2
      cache := fun i key id hc => by rw [e1]; exact c1.cache i key id (by rw [e2] at hc; exact hc)
      sparse_ok := fun id ts hs hlt => by
        rw [e1] at hlt
        have := c1.sparse_ok id ts hs hlt
        simpa only [e1] using this
      nodes_ok := fun i nd' hn' => by
        rcases Nat.lt_trichotomy i k with hi | hi | hi
        · rw [addNodes_lt hkt c3 hnew i hi] at hn'
          have := c1.nodes_ok i nd' hn'
          simpa only [e1] using this
        · subst hi
          rw [addNodes_k hkt c3 hnew _ hnd1] at hn'
          cases hn'
          obtain ⟨a1, a2, a3⟩ := c1.nodes_ok i _ hnd1
          refine ⟨a1, by simpa only [e1] using a2, fun l hl => ?_⟩
          cases hl
          exact ⟨ht i hkt, hk1⟩
        · have hit : i < t.size := by
            have := (Array.getElem?_eq_some_iff.1 hn').1; omega
          rw [addNodes_gt hkt c3 hnew i hi hit] at hn'
          cases hn'
          refine ⟨by simp [Utf8Compiler.newNode, Builder.SortedTrans], by simp [Utf8Compiler.newNode],
            fun l hl => ?_⟩
          simp [Utf8Compiler.newNode] at hl
          subst hl
          exact ⟨ht i hit, by simp [Utf8Compiler.newNode]⟩ }
  refine ⟨hinv', e1.trans c2, ?_, fun w => ?_, c7, c8, c9, c10⟩
  · refine ⟨by rw [hsz]; exact (Nat.max_eq_left (by omega)).symm, fun i hi => ?_, fun h0 => by omega⟩
    rcases Nat.lt_trichotomy i k with hi' | hi' | hi'
    · exact addNodes_last_lt hkt c3 hnew hpre1 hlk i hi'
    · subst hi'; exact addNodes_last_k hkt c3 hnew hpre1 hlk
    · rw [addNodes_gt hkt c3 hnew i hi' hi]; simp [Utf8Compiler.newNode]
  · exact Iff.trans (hlang w) (or_congr_left (c6 w))

end P20_13j_add

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.Compiler.Utf8Compiler.add_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Compiler.Utf8Compiler.add_spec

/-! ### `Utf8Compiler.finish` (P20.13k)

Helpers: the paths that first reach `t` from the compiled range are the reads of `Reads`
(`pathTo_iff`: induction on the path, then on `Reads`); the fragment of the root's state with the target as
its exit (`finish_frag`); `compile` does not read `uncompiled` (`compile_uncompiled`, for the compiler
`popRoot` leaves). -/

section P20_13k
open Compiler Compiler.Utf8Compiler

theorem Utf8Compiler.stateID_ext {a b : StateID} (h : a.asUsize = b.asUsize) : a = b := by
  obtain ⟨⟨a⟩⟩ := a
  obtain ⟨⟨b⟩⟩ := b
  simp only [StateID.asUsize, SmallIndex.asUsize] at h
  have := UInt32.toNat_inj.mp h
  subst this; rfl

theorem Utf8Compiler.bytesAt_cons (hay : ByteArray) (a : Nat) (b : UInt8) (w : List UInt8) :
    BytesAt hay a (b :: w) ↔ BytesAt hay a [b] ∧ BytesAt hay (a + 1) w := by
  have := bytesAt_append hay a [b] w
  simpa using this

/-- A move out of a sparse state reads one byte of one of its transitions. -/
theorem Utf8Compiler.step_sparse_inv {lm : LookMatcher} {hay : ByteArray} {hs : Nat}
    {X : Array Builder.State} {x1 : StateID} {a : Nat} {y : StateID × Nat} {ts : Array Transition}
    (hsp : X[x1.asUsize]? = some (.sparse ts)) (h : Builder.Step lm hay hs X (x1, a) y) :
    ∃ tr b, tr ∈ ts.toList ∧ BytesAt hay a [b] ∧ tr.start ≤ b ∧ b ≤ tr.end ∧ y = (tr.next, a + 1) := by
  cases h with
  | sparse _ ts' tr _ b hh htr hb hr =>
    rw [hsp] at hh; injection hh with hh; injection hh with hh; subst hh
    exact ⟨tr, b, htr, hb, hr.1, hr.2, rfl⟩
  | empty _ _ _ hh => rw [hsp] at hh; cases hh
  | byteRange _ _ _ _ hh _ _ => rw [hsp] at hh; cases hh
  | look _ _ _ _ hh _ => rw [hsp] at hh; cases hh
  | captureStart _ _ _ _ _ hh => rw [hsp] at hh; cases hh
  | captureEnd _ _ _ _ _ hh => rw [hsp] at hh; cases hh
  | union _ _ _ _ hh _ => rw [hsp] at hh; cases hh
  | unionReverse _ _ _ _ hh _ => rw [hsp] at hh; cases hh

/-- The paths that first reach `t` from a state of the compiled range are the reads of `Reads`. -/
theorem Utf8Compiler.pathTo_iff {lm : LookMatcher} {hay : ByteArray} {hs : Nat}
    {sts X : Array Builder.State} {u : Utf8Compiler} (hinv : Utf8Compiler.Inv sts u) {t : StateID}
    (ht : ¬ Builder.InRange u.target.asUsize sts.size t)
    (hX : ∀ i, u.target.asUsize ≤ i → i < sts.size → X[i]? = (Builder.patchAt sts u.target t)[i]?)
    {x : StateID} (hx : Builder.InRange u.target.asUsize sts.size x) (a e : Nat) :
    Builder.PathTo lm hay hs X t (x, a) e ↔
      ∃ w, Utf8Compiler.Reads sts u.target x w ∧ BytesAt hay a w ∧ e = a + w.length := by
  obtain ⟨n, hn⟩ := hinv.target_empty
  have htl := hinv.target_lt
  have hXt : X[u.target.asUsize]? = some (.empty t) := by
    rw [hX _ (Nat.le_refl _) htl, Builder.patchAt_getElem?]; simp [hn, Builder.patchState]
  have hXs : ∀ (i : Nat) (ts : Array Transition), u.target.asUsize < i → sts[i]? = some (.sparse ts) →
      X[i]? = some (.sparse ts) := by
    intro i ts hi hts
    have hlt : i < sts.size := Nat.lt_of_not_le fun hc => by rw [Array.getElem?_eq_none hc] at hts; cases hts
    rw [hX i (by omega) hlt, Builder.patchAt_getElem?]
    simp [show ¬ u.target.asUsize = i by omega, hts]
  have hne : ∀ y : StateID, Builder.InRange u.target.asUsize sts.size y → y ≠ t :=
    fun y hy hyt => ht (hyt ▸ hy)
  have hsp : ∀ y : StateID, Builder.InRange u.target.asUsize sts.size y → y ≠ u.target →
      ∃ ts, sts[y.asUsize]? = some (.sparse ts) ∧ u.target.asUsize < y.asUsize := by
    intro y hy hyt
    have h1 : u.target.asUsize < y.asUsize := by
      rcases Nat.lt_or_ge u.target.asUsize y.asUsize with h | h
      · exact h
      · exact absurd (Utf8Compiler.stateID_ext (by have := hy.1; omega)).symm hyt
    obtain ⟨ts, hts⟩ := hinv.above_sparse _ h1 hy.2
    exact ⟨ts, hts, h1⟩
  have hrange : ∀ (ts : Array Transition) (y : StateID), u.target.asUsize < y.asUsize →
      sts[y.asUsize]? = some (.sparse ts) → ∀ tr ∈ ts.toList,
      Builder.InRange u.target.asUsize sts.size tr.next := by
    intro ts y hy hts tr htr
    have hylt : y.asUsize < sts.size := Nat.lt_of_not_le fun hc => by rw [Array.getElem?_eq_none hc] at hts; cases hts
    rcases (hinv.sparse_ok _ ts hts hy).2 tr htr with h | ⟨h1, h2⟩
    · rw [h]; exact ⟨Nat.le_refl _, htl⟩
    · exact ⟨by omega, by omega⟩
  constructor
  · intro h
    suffices H : ∀ xa : StateID × Nat, Builder.InRange u.target.asUsize sts.size xa.1 →
        Builder.PathTo lm hay hs X t xa e →
        ∃ w, Utf8Compiler.Reads sts u.target xa.1 w ∧ BytesAt hay xa.2 w ∧ e = xa.2 + w.length from
      H (x, a) hx h
    clear h
    intro xa hxa hp
    induction hp with
    | last xa e' hxt hstep =>
      obtain ⟨x1, a1⟩ := xa
      by_cases hx1 : x1 = u.target
      · subst hx1
        have := (Builder.step_empty_iff (lm := lm) (hay := hay) (hs := hs) hXt).mp hstep
        subst this
        exact ⟨[], .target, by simp [BytesAt], by simp⟩
      · exfalso
        obtain ⟨ts, hts, hlt⟩ := hsp x1 hxa hx1
        obtain ⟨tr, b, htr, _, _, _, hy⟩ := Utf8Compiler.step_sparse_inv (hXs _ ts hlt hts) hstep
        simp only [Prod.mk.injEq] at hy
        exact ht (hy.1 ▸ hrange ts x1 hlt hts tr htr)
    | step xa y e' hxt hstep h2 ih =>
      obtain ⟨x1, a1⟩ := xa
      by_cases hx1 : x1 = u.target
      · exfalso
        subst hx1
        obtain ⟨st, hst, hy⟩ := Builder.Step.succ hstep
        rw [hXt] at hst
        injection hst with hst; subst hst
        simp [Builder.State.succs] at hy
        cases h2 with
        | last _ _ hy2 _ => exact hy2 hy
        | step _ _ _ hy2 _ _ => exact hy2 hy
      · obtain ⟨ts, hts, hlt⟩ := hsp x1 hxa hx1
        obtain ⟨tr, b, htr, hb, hb1, hb2, hy⟩ := Utf8Compiler.step_sparse_inv (hXs _ ts hlt hts) hstep
        subst hy
        obtain ⟨w, hw1, hw2, hw3⟩ := ih (hrange ts x1 hlt hts tr htr)
        refine ⟨b :: w, .step x1 ts tr b w hts htr ⟨hb1, hb2⟩ hw1, ?_, ?_⟩
        · exact (Utf8Compiler.bytesAt_cons hay a1 b w).mpr ⟨hb, hw2⟩
        · simp only [List.length_cons] at hw3 ⊢; omega
  · rintro ⟨w, hw, hb, he⟩
    suffices H : ∀ (y : StateID) (w : List UInt8), Utf8Compiler.Reads sts u.target y w →
        Builder.InRange u.target.asUsize sts.size y → ∀ a, BytesAt hay a w →
        Builder.PathTo lm hay hs X t (y, a) (a + w.length) from by
      rw [he]; exact H x w hw hx a hb
    intro y w hr
    induction hr with
    | target =>
      intro hy a _
      exact .last _ _ (hne _ hy) (by simpa using Builder.Step.empty u.target t a hXt)
    | step id ts tr b rest hh htr hbr hr ih =>
      intro hy a hba
      have hid : id ≠ u.target := by
        rintro rfl; rw [hn] at hh; cases hh
      obtain ⟨ts', hts', hlt⟩ := hsp id hy hid
      rw [hh] at hts'; injection hts' with hts'; injection hts' with hts'; subst hts'
      obtain ⟨hb1, hb2⟩ := (Utf8Compiler.bytesAt_cons hay a b rest).mp hba
      have := ih (hrange ts id hlt hh tr htr) (a + 1) hb2
      have hlen : a + (b :: rest).length = a + 1 + rest.length := by simp; omega
      rw [hlen]
      exact .step _ _ _ (hne _ hy)
        (Builder.Step.sparse id ts tr a b (hXs _ ts hlt hh) htr hb1 hbr) this
theorem Utf8Compiler.compile_uncompiled {u u3 : Utf8Compiler} (un : Array Utf8Node) {node : Array Transition}
    {s s' : Builder} {id : StateID}
    (h : ({ u with uncompiled := un } : Utf8Compiler).compile node s = .ok ((id, u3), s')) :
    ∃ u3', u.compile node s = .ok ((id, u3'), s') ∧ u3.target = u3'.target := by
  unfold Compiler.Utf8Compiler.compile at h ⊢
  dsimp only at h
  cases hg : u.compiled.get node (u.compiled.hash node) with
  | some cid =>
    rw [hg] at h
    simp only [] at h ⊢
    rw [Compiler.pure_ok] at h
    obtain ⟨hp, rfl⟩ := h
    simp only [Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    exact ⟨u, by rw [Compiler.pure_ok]; exact ⟨rfl, rfl⟩, rfl⟩
  | none =>
    rw [hg] at h
    simp only [] at h ⊢
    rw [Compiler.bind_ok] at h
    obtain ⟨cid, s1, h1, h2⟩ := h
    rw [Compiler.pure_ok] at h2
    obtain ⟨hp, rfl⟩ := h2
    simp only [Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    refine ⟨{ compiled := u.compiled.set node (u.compiled.hash node) id, uncompiled := u.uncompiled, target := u.target }, ?_, rfl⟩
    rw [Compiler.bind_ok]
    refine ⟨id, s', h1, ?_⟩
    rw [Compiler.pure_ok]; exact ⟨rfl, rfl⟩

/-- The fragment of `finish`: the target is the exit, the root's state `start` the entrance. -/
theorem Utf8Compiler.finish_frag {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {sts : Array Builder.State}
    {u : Utf8Compiler} {start : StateID} (hinv : Utf8Compiler.Inv sts u)
    (hst : u.target.asUsize < start.asUsize) (hlt : start.asUsize < sts.size) :
    Builder.Frag lm hay hs sts ⟨start, u.target⟩ u.target.asUsize sts.size
      (fun a b => ∃ w, Utf8Compiler.Reads sts u.target start w ∧ BytesAt hay a w ∧ b = a + w.length) := by
  obtain ⟨n, hn⟩ := hinv.target_empty
  have htl := hinv.target_lt
  refine ⟨Nat.le_refl _, ⟨show u.target.asUsize ≤ start.asUsize by omega, hlt⟩, ⟨Nat.le_refl _, htl⟩, ?_, ?_, ?_⟩
  · intro ts hc
    simp only [hn] at hc
    cases hc
  · intro t u' h1 h2 st hst' n' hn'
    rw [Builder.patchAt_getElem?] at hst'
    by_cases hu : u.target.asUsize = u'
    · subst hu
      simp only [ite_true, hn, Option.map_some, Option.some.injEq] at hst'
      subst hst'
      simp [Builder.patchState, Builder.State.succs] at hn'
      exact Or.inr hn'
    · simp only [hu, ite_false] at hst'
      obtain ⟨ts, hts⟩ := hinv.above_sparse u' (by omega) h2
      rw [hts] at hst'
      injection hst' with hst'; subst hst'
      simp only [Builder.State.succs, List.mem_map] at hn'
      obtain ⟨tr, htr, rfl⟩ := hn'
      left
      rcases (hinv.sparse_ok u' ts hts (by omega)).2 tr htr with h | ⟨h3, h4⟩
      · rw [h]; exact ⟨Nat.le_refl _, htl⟩
      · exact ⟨by omega, by omega⟩
  · intro t sts' ht hag s e
    exact Utf8Compiler.pathTo_iff hinv ht hag ⟨by omega, hlt⟩ s e


/-- `Compiler.Utf8Compiler.finish`, as a fragment. The compiler `u` was made by `new` from `s0` (its target is
the first state pushed) and has run to `s1` (`hgrow`, `hsize`); `finish` pushes the root's state and
returns it with `u.target` as the end. The fragment's language is what `u` accepts. -/
theorem Compiler.Utf8Compiler.finish_compiled (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (p : Array Utf8.Utf8Range)
    {u : Compiler.Utf8Compiler} {s0 s1 s2 : Builder} {r : ThompsonRef}
    (hinv : Compiler.Utf8Compiler.Inv s1.states u) (hopen : Compiler.Utf8Compiler.OpenOn u p)
    (htarget : u.target.asUsize = s0.states.size)
    (hgrow : ∀ i, i < s0.states.size → s1.states[i]? = s0.states[i]?) (hsize : s0.states.size < s1.states.size)
    (hrev : s1.reverse = s0.reverse) (hlm : s1.lookMatcher = s0.lookMatcher)
    (h : u.finish s1 = .ok (r, s2)) :
    Builder.CompiledS lm hay hs
      (fun a b => ∃ w, Compiler.Utf8Compiler.Lang s1.states u w ∧ BytesAt hay a w ∧ b = a + w.length) s0 s2 r := by
  unfold Compiler.Utf8Compiler.finish at h
  rw [Compiler.bind_ok] at h
  obtain ⟨u1, sA, hA, h⟩ := h
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩ :=
    Compiler.Utf8Compiler.compileFrom_spec p 0 hinv hopen hinv.nonempty hA
  dsimp only [Compiler.Utf8Compiler.popRoot] at h
  rw [Compiler.bind_ok] at h
  obtain ⟨⟨id, u3⟩, sB, hB, hfin⟩ := h
  rw [Compiler.pure_ok] at hfin
  obtain ⟨hr, rfl⟩ := hfin
  subst hr
  obtain ⟨u3', hB', ht3⟩ := Utf8Compiler.compile_uncompiled u1.uncompiled.pop hB
  -- the root node
  have hsz : u1.uncompiled.size = 1 := d3
  have hlt0 : 0 < u1.uncompiled.size := by omega
  have hnd0 : u1.uncompiled[0]? = some (u1.uncompiled[0]'hlt0) := Array.getElem?_eq_getElem hlt0
  have hback0 : u1.uncompiled.back! = u1.uncompiled[0]'hlt0 := by simp [Array.back!, hsz]
  generalize u1.uncompiled[0]'hlt0 = nd at hnd0 hback0
  have hnd := hnd0
  have hback : u1.uncompiled.back!.trans = nd.trans := by rw [hback0]
  rw [hback] at hB'
  obtain ⟨hnodeS, hnodeN, hnodeL⟩ := d1.nodes_ok 0 nd hnd
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ :=
    Compiler.Utf8Compiler.compile_ok d1 hnodeS hnodeN hB'
  have hT : u3'.target = u.target := by rw [e3, d2]
  have hT3 : u3.target = u.target := by rw [ht3, hT]
  have hT1 : u1.target = u.target := d2
  have hne : id ≠ u1.target := fun h => by rw [h] at e4; exact Nat.lt_irrefl _ e4
  have hRL : ∀ w, Utf8Compiler.Reads s2.states u1.target id w ↔ Compiler.Utf8Compiler.Lang sA.states u1 w := by
    intro w
    unfold Compiler.Utf8Compiler.Lang
    constructor
    · intro hr
      obtain ⟨b, rest, t, rfl, ht, hb1, hb2, hr'⟩ := Utf8Compiler.Reads.inv_sparse e6 hne hr
      have hrA := Utf8Compiler.Reads.unmono (sts := sA.states) (sts' := s2.states) e7 d1.target_empty
        d1.target_lt (fun id' ts hts hlt => (d1.sparse_ok id' ts hts hlt).2) hr' (hnodeN t ht)
      exact .closed 0 nd t b rest hnd ht ⟨hb1, hb2⟩ hrA
    · intro hr
      obtain ⟨nd', t, b, rest, rfl, hnd', ht, hb1, hb2, hr'⟩ := Utf8Compiler.NodeReads.top_inv (j := 0)
        (by omega) (fun nd'' h'' => by
          rw [h''] at d5; simpa using d5) hr
      rw [hnd] at hnd'; injection hnd' with hnd'; subst hnd'
      exact .step id nd.trans t b rest e6 ht ⟨hb1, hb2⟩ (Utf8Compiler.Reads.mono e7 hr')
  have hRL' : ∀ w, Utf8Compiler.Reads s2.states u3'.target id w ↔ Compiler.Utf8Compiler.Lang s1.states u w := by
    intro w
    rw [hT, ← hT1, hRL w]
    exact d6 w
  have e4' : u3'.target.asUsize < id.asUsize := by rw [hT, ← hT1]; exact e4
  have hf := Utf8Compiler.finish_frag (lm := lm) (hay := hay) (hs := hs) (u := u3') e1 e4' e5
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have := e8; omega
  · intro i hi
    rw [e7 i (by omega), d7 i (by omega), hgrow i hi]
  · rw [e9, d9, hrev]
  · rw [e10, d10, hlm]
  · rw [ht3, ← htarget, ← hT]
    exact hf.congr (fun a b => exists_congr fun w => and_congr_left' (hRL' w))
  · intro hss u' ts hts
    by_cases hlt : u' < s0.states.size
    · rw [e7 u' (by omega), d7 u' (by omega), hgrow u' hlt] at hts
      exact hss u' ts hts
    · have hge : u3'.target.asUsize ≤ u' := by rw [hT, htarget]; omega
      rcases Nat.eq_or_lt_of_le hge with heq | hgt
      · obtain ⟨n, hn⟩ := e1.target_empty
        rw [← heq, hn] at hts; cases hts
      · exact (e1.sparse_ok u' ts hts hgt).1

end P20_13k

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.Compiler.Utf8Compiler.finish_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Compiler.Utf8Compiler.finish_compiled

/-! ### `cUnicodeClass` (P20.13l)

An ASCII class (the empty one included) is `cByteClass` of the same ranges read as bytes (`cUnicodeClass_ascii`,
with `asciiBytes`, `matches_ascii_iff`). Any other class in a forward builder is the double loop of `add`
and then `finish`: `LoopP` is the loop invariant (`Inv`, `OpenOn` for the last sequence added, `Lang` the union
of the sequences added, the builder's growth), `LoopP.step` is one `add_spec`, `LoopP.inner` and `LoopP.outer`
the two loops (by induction on the list, with the sequences of `fl = cls.ranges.flatMap seqsOf` split as
`X ++ ss ++ Y`), and `flat_ordered`, `flat_shape` and `flat_lang` read `classSequences_ordered`,
`toArray_shape` and `toArray_accepts_iff` (P13.43, P13.44) on `fl`. `finish_compiled` (P20.13k) closes. -/

section P20_13l_ascii

theorem Compiler.ascii_ranges (cls : ClassUnicode) (hcls : CanonU cls.ranges)
    (h : cls.isAscii = true) : ∀ r ∈ cls.ranges.toList, r.end.toNat ≤ 127 := by
  intro r hr
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
  have hi' : i < cls.ranges.size := by simpa using hi
  show cls.ranges[i].end.toNat ≤ 127
  unfold ClassUnicode.isAscii at h
  have hpos : 0 < cls.ranges.size := by omega
  simp only [Array.back?, Array.getElem?_eq_getElem (show cls.ranges.size - 1 < cls.ranges.size by omega)] at h
  simp at h
  have hb : cls.ranges[cls.ranges.size - 1].end.toNat ≤ 127 := by
    have := h; exact this
  rcases Nat.lt_or_ge i (cls.ranges.size - 1) with hlt | hge
  · have := canonU_lt cls.ranges hcls i (cls.ranges.size - 1) hlt (by omega)
    rw [getElem!_pos _ i hi', getElem!_pos _ _ (by omega)] at this
    have hv := hcls.1 cls.ranges[cls.ranges.size - 1] (Array.getElem_mem_toList _)
    have := (char_le_iff _ _).1 hv
    omega
  · have : i = cls.ranges.size - 1 := by omega
    subst this; simpa using hb


/-- The byte class of an ASCII Unicode class: the same ranges as bytes. -/
def Compiler.asciiBytes (cls : ClassUnicode) : ClassBytes :=
  ⟨⟨cls.ranges.map fun r => ⟨r.start.toNat.toUInt8, r.end.toNat.toUInt8⟩, false⟩⟩

theorem Compiler.toUInt8_toNat (n : Nat) (h : n ≤ 127) : n.toUInt8.toNat = n := by
  simp [Nat.toUInt8]; omega

theorem Compiler.encode_ascii (c : Char) (h : c.toNat ≤ 127) :
    String.utf8EncodeChar c = [c.toNat.toUInt8] := by
  have h1 := Leangrep.RegexSyntax.Utf8.encode_map c
  rw [Leangrep.RegexSyntax.Utf8.encN_1 c.val.toNat (by exact h)] at h1
  generalize String.utf8EncodeChar c = l at h1 ⊢
  cases l with
  | nil => simp at h1
  | cons a l =>
    cases l with
    | nil =>
      simp at h1
      congr 1
      apply UInt8.toNat_inj.1
      rw [h1, Compiler.toUInt8_toNat _ h]
    | cons b l => simp at h1

theorem Compiler.asciiBytes_canon (cls : ClassUnicode) (hcls : CanonU cls.ranges)
    (h : cls.isAscii = true) : CanonB (Compiler.asciiBytes cls).ranges := by
  have ha := Compiler.ascii_ranges cls hcls h
  refine ⟨fun r hr => ?_, fun k hk => ?_⟩
  · simp only [Compiler.asciiBytes, ClassBytes.ranges, Array.toList_map, List.mem_map] at hr
    obtain ⟨r0, hr0, rfl⟩ := hr
    have h1 := (char_le_iff _ _).1 (hcls.1 r0 hr0)
    have h2 := ha r0 hr0
    rw [UInt8.le_iff_toNat_le, Compiler.toUInt8_toNat _ (by omega), Compiler.toUInt8_toNat _ h2]
    exact h1
  · have hk' : k + 1 < cls.ranges.size := by simpa [Compiler.asciiBytes, ClassBytes.ranges] using hk
    have hk'' : k + 1 < (cls.ranges.map fun r => (⟨r.start.toNat.toUInt8, r.end.toNat.toUInt8⟩ : ClassBytesRange)).size := by simpa using hk'
    have h1 := hcls.2 k hk'
    have e1 := ha cls.ranges[k] (Array.getElem_mem_toList _)
    have e2 := ha cls.ranges[k + 1] (Array.getElem_mem_toList _)
    have e3 := (char_le_iff _ _).1 (hcls.1 cls.ranges[k + 1] (Array.getElem_mem_toList _))
    rw [getElem!_pos _ k (by omega), getElem!_pos _ (k + 1) hk'] at h1
    simp only [Compiler.asciiBytes, ClassBytes.ranges]
    rw [getElem!_pos _ k (by simpa using (by omega : k < cls.ranges.size)), getElem!_pos _ (k + 1) (by simpa using hk'')]
    simp only [Array.getElem_map]
    rw [Compiler.toUInt8_toNat _ e1, Compiler.toUInt8_toNat _ (by omega)]
    exact h1

theorem Compiler.matches_ascii_iff (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (cls : ClassUnicode)
    (p : Properties) (hcls : CanonU cls.ranges) (h : cls.isAscii = true) (a b : Nat) :
    Matches lm hay hs ⟨.class (.unicode cls), p⟩ a b ↔
      Matches lm hay hs ⟨.class (.bytes (Compiler.asciiBytes cls)), p⟩ a b := by
  have ha := Compiler.ascii_ranges cls hcls h
  rw [matches_classUnicode_iff, matches_classBytes_iff]
  constructor
  · rintro ⟨c, hb, ⟨r, hr, h1, h2⟩, rfl⟩
    have h1' := (char_le_iff _ _).1 h1
    have h2' := (char_le_iff _ _).1 h2
    have hr' := ha r hr
    have hc : c.toNat ≤ 127 := by omega
    rw [Compiler.encode_ascii c hc] at hb ⊢
    refine ⟨c.toNat.toUInt8, hb, ⟨⟨r.start.toNat.toUInt8, r.end.toNat.toUInt8⟩, ?_, ?_, ?_⟩, rfl⟩
    · simp only [Compiler.asciiBytes, ClassBytes.ranges, Array.toList_map, List.mem_map]; exact ⟨r, hr, rfl⟩
    · show _ ≤ _
      rw [UInt8.le_iff_toNat_le, Compiler.toUInt8_toNat _ (by omega),
        Compiler.toUInt8_toNat _ hc]
      exact h1'
    · show _ ≤ _
      rw [UInt8.le_iff_toNat_le, Compiler.toUInt8_toNat _ hc, Compiler.toUInt8_toNat _ hr']
      exact h2'
  · rintro ⟨x, hb, ⟨r', hr', h1, h2⟩, rfl⟩
    simp only [Compiler.asciiBytes, ClassBytes.ranges, Array.toList_map, List.mem_map] at hr'
    obtain ⟨r, hr, rfl⟩ := hr'
    have hr0 := ha r hr
    have hs0 := (char_le_iff _ _).1 (hcls.1 r hr)
    have h1' := UInt8.le_iff_toNat_le.1 h1
    have h2' := UInt8.le_iff_toNat_le.1 h2
    simp only [] at h1' h2'
    rw [Compiler.toUInt8_toNat _ hr0] at h2'
    rw [Compiler.toUInt8_toNat _ (by omega)] at h1'
    have hv : Leangrep.RegexSyntax.Utf8.SV x.toNat := Or.inl (by omega)
    have hcv : (Char.ofNat x.toNat).toNat = x.toNat := Leangrep.RegexSyntax.Utf8.ofNat_val _ hv
    have hc : (Char.ofNat x.toNat).toNat ≤ 127 := by omega
    have hxe : x.toNat.toUInt8 = x := by
      apply UInt8.toNat_inj.1; rw [Compiler.toUInt8_toNat _ (by omega)]
    refine ⟨Char.ofNat x.toNat, ?_, ⟨r, hr, ?_, ?_⟩, ?_⟩
    · rw [Compiler.encode_ascii _ hc, hcv, hxe]; exact hb
    · rw [char_le_iff]; omega
    · rw [char_le_iff]; omega
    · rw [Compiler.encode_ascii _ hc]; rfl


/-- The ASCII branch of `cUnicodeClass` is `cByteClass` of the same ranges as bytes. -/
theorem Compiler.cUnicodeClass_ascii (cls : ClassUnicode) (hasc : cls.isAscii = true) (s : Builder) :
    Compiler.cUnicodeClass cls s = Compiler.cByteClass (Compiler.asciiBytes cls) s := by
  unfold Compiler.cUnicodeClass Compiler.cByteClass
  simp only [hasc, ↓reduceIte, Compiler.asciiBytes, ClassBytes.ranges, Array.map_map, Function.comp_def]

theorem Compiler.cUnicodeClass_ascii_hir (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (cls : ClassUnicode)
    (p : Properties) (hcls : CanonU cls.ranges) (hasc : cls.isAscii = true) {s s' : Builder} {r : ThompsonRef}
    (h : Compiler.cUnicodeClass cls s = .ok (r, s')) :
    Builder.CompiledS lm hay hs (Matches lm hay hs ⟨.class (.unicode cls), p⟩) s s' r := by
  rw [Compiler.cUnicodeClass_ascii cls hasc] at h
  exact (Compiler.cByteClass_hir lm hay hs _ p (Compiler.asciiBytes_canon cls hcls hasc) h).congr
    (fun a b => (Compiler.matches_ascii_iff lm hay hs cls p hcls hasc a b).symm)

end P20_13l_ascii
section P20_13l_loop

/-- The sequences of one range of a class, as a list. -/
def Compiler.seqsOf (r : ClassUnicodeRange) : List Utf8.Utf8Sequence :=
  (Utf8.Utf8Sequences.new r.start r.end).toArray.toList

/-- The ranges the last sequence added opens (`#[]` before the first). -/
def Compiler.prevOf (fl : List Utf8.Utf8Sequence) (n : Nat) : Array Utf8.Utf8Range :=
  if n = 0 then #[] else fl[n - 1]!.asSlice

/-- The loop invariant of `cUnicodeClass`'s double loop after `n` sequences of `fl`. -/
structure Compiler.LoopP (fl : List Utf8.Utf8Sequence) (s0 : Builder) (n : Nat)
    (u : Compiler.Utf8Compiler) (st : Builder) : Prop where
  inv : Compiler.Utf8Compiler.Inv st.states u
  target : u.target.asUsize = s0.states.size
  open_ : Compiler.Utf8Compiler.OpenOn u (Compiler.prevOf fl n)
  lang : ∀ w, Compiler.Utf8Compiler.Lang st.states u w ↔
    ∃ j, j < n ∧ Compiler.Utf8Compiler.ReadsSeq fl[j]!.asSlice w
  grow : ∀ i, i < s0.states.size → st.states[i]? = s0.states[i]?
  size : s0.states.size < st.states.size
  rev : st.reverse = s0.reverse
  lm : st.lookMatcher = s0.lookMatcher

theorem Compiler.LoopP.step {fl : List Utf8.Utf8Sequence} {s0 : Builder} {n : Nat}
    {u u' : Compiler.Utf8Compiler} {st st' : Builder}
    (hP : Compiler.LoopP fl s0 n u st) (hn : n < fl.length)
    (hord : ∀ i, i + 1 < fl.length → Utf8.Step fl[i]! fl[i + 1]!)
    (hshape : ∀ s ∈ fl, Utf8.Shape s)
    (h : u.add fl[n]!.asSlice st = .ok (u', st')) : Compiler.LoopP fl s0 (n + 1) u' st' := by
  have hmem : fl[n]! ∈ fl := by rw [getElem!_pos fl n hn]; exact List.getElem_mem hn
  have hstep : Compiler.Utf8Compiler.StepR (Compiler.prevOf fl n) fl[n]!.asSlice := by
    cases n with
    | zero =>
      left
      exact ⟨rfl, by have := (Utf8.len_le_four fl[0]!).1; exact this⟩
    | succ m =>
      right
      obtain ⟨k, hk1, hk2, heq, hlt⟩ := hord m (by omega)
      have e : Compiler.prevOf fl (m + 1) = fl[m]!.asSlice := by simp [Compiler.prevOf]
      rw [e]
      exact ⟨k, hk1, hk2, heq, hlt⟩
  have ht : ∀ (i : Nat) (hi : i < fl[n]!.asSlice.size), fl[n]!.asSlice[i].start ≤ fl[n]!.asSlice[i].end := by
    intro i hi
    have := Utf8.shape_le fl[n]! (hshape _ hmem) i hi
    rwa [getElem!_pos _ i hi] at this
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := Compiler.Utf8Compiler.add_spec _ _ hP.inv hP.open_ hstep ht h
  refine ⟨c1, by rw [c2]; exact hP.target, ?_, fun w => ?_, fun i hi => ?_, ?_, ?_, ?_⟩
  · simpa [Compiler.prevOf] using c3
  · rw [c4 w, hP.lang w]
    constructor
    · rintro (⟨j, hj, hr⟩ | hr)
      · exact ⟨j, by omega, hr⟩
      · exact ⟨n, by omega, hr⟩
    · rintro ⟨j, hj, hr⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact Or.inl ⟨j, hj, hr⟩
      · exact Or.inr hr
  · rw [c5 i (by have := hP.size; omega)]; exact hP.grow i hi
  · have := hP.size; omega
  · rw [c7, hP.rev]
  · rw [c8, hP.lm]


/-- The inner loop of `cUnicodeClass`: one `add` per sequence of `ss`, which sit in `fl` after `X`. -/
theorem Compiler.LoopP.inner {fl : List Utf8.Utf8Sequence} {s0 : Builder}
    (hord : ∀ i, i + 1 < fl.length → Utf8.Step fl[i]! fl[i + 1]!)
    (hshape : ∀ s ∈ fl, Utf8.Shape s) :
    ∀ (ss X Y : List Utf8.Utf8Sequence) (b b' : Compiler.Utf8Compiler) (st st' : Builder),
      fl = X ++ ss ++ Y → Compiler.LoopP fl s0 X.length b st →
      forIn ss b (fun seq (__s : Compiler.Utf8Compiler) =>
        (do let __x ← __s.add seq.asSlice
            pure (ForInStep.yield __x) : BuilderM (ForInStep Compiler.Utf8Compiler))) st = .ok (b', st') →
      Compiler.LoopP fl s0 (X ++ ss).length b' st' := by
  intro ss
  induction ss with
  | nil =>
    intro X Y b b' st st' _ hP h
    simp only [List.forIn_nil] at h
    obtain ⟨h1, h2⟩ := Compiler.pure_ok.1 h
    subst h1; subst h2; simpa using hP
  | cons x ss ih =>
    intro X Y b b' st st' hfl hP h
    rw [List.forIn_cons, Compiler.bind_ok] at h
    obtain ⟨r, st1, hf, h⟩ := h
    rw [Compiler.bind_ok] at hf
    obtain ⟨u1, st2, hadd, hp⟩ := hf
    obtain ⟨hr, hst⟩ := Compiler.pure_ok.1 hp
    subst hr; subst hst
    have hlen : X.length < fl.length := by rw [hfl]; simp
    have hx : fl[X.length]! = x := by
      rw [getElem!_pos fl X.length hlen]
      simp [hfl, List.getElem_append_right]
    rw [← hx] at hadd
    have hP' := hP.step hlen hord hshape hadd
    have := ih (X ++ [x]) Y u1 b' st1 st' (by rw [hfl]; simp) (by simpa using hP') h
    simpa using this

/-- The outer loop: the sequences of the ranges `pre`, then of `l`, make `fl`. -/
theorem Compiler.LoopP.outer {fl : List Utf8.Utf8Sequence} {s0 : Builder}
    (hord : ∀ i, i + 1 < fl.length → Utf8.Step fl[i]! fl[i + 1]!)
    (hshape : ∀ s ∈ fl, Utf8.Shape s) :
    ∀ (l pre : List ClassUnicodeRange) (b b' : Compiler.Utf8Compiler) (st st' : Builder),
      fl = (pre ++ l).flatMap Compiler.seqsOf →
      Compiler.LoopP fl s0 (pre.flatMap Compiler.seqsOf).length b st →
      forIn l b (fun (rng : ClassUnicodeRange) (__s : Compiler.Utf8Compiler) =>
        (do let __s ← forIn (Utf8.Utf8Sequences.new rng.start rng.end).toArrayFast __s
              (fun seq (__s : Compiler.Utf8Compiler) =>
                (do let __x ← __s.add seq.asSlice
                    pure (ForInStep.yield __x) : BuilderM (ForInStep Compiler.Utf8Compiler)))
            pure (ForInStep.yield __s) : BuilderM (ForInStep Compiler.Utf8Compiler))) st = .ok (b', st') →
      Compiler.LoopP fl s0 ((pre ++ l).flatMap Compiler.seqsOf).length b' st' := by
  intro l
  induction l with
  | nil =>
    intro pre b b' st st' _ hP h
    simp only [List.forIn_nil] at h
    obtain ⟨h1, h2⟩ := Compiler.pure_ok.1 h
    subst h1; subst h2; simpa using hP
  | cons r l ih =>
    intro pre b b' st st' hfl hP h
    rw [List.forIn_cons, Compiler.bind_ok] at h
    obtain ⟨res, st1, hf, h⟩ := h
    rw [Compiler.bind_ok] at hf
    obtain ⟨u1, st2, hin, hp⟩ := hf
    obtain ⟨hr, hst⟩ := Compiler.pure_ok.1 hp
    subst hr; subst hst
    rw [Utf8.toArrayFast_eq, ← Array.forIn_toList] at hin
    have hfl' : fl = pre.flatMap Compiler.seqsOf ++ Compiler.seqsOf r ++ l.flatMap Compiler.seqsOf := by
      rw [hfl]; simp
    have hin' := Compiler.LoopP.inner hord hshape (Compiler.seqsOf r) (pre.flatMap Compiler.seqsOf)
      (l.flatMap Compiler.seqsOf) b u1 st st1 hfl' hP hin
    have := ih (pre ++ [r]) u1 b' st1 st' (by rw [hfl]; simp) (by simpa using hin') h
    simpa using this

end P20_13l_loop
section P20_13l_main

theorem Compiler.classFlat (rs : Array ClassUnicodeRange) :
    Utf8.classSequences rs = (rs.toList.flatMap Compiler.seqsOf).toArray := by
  unfold Utf8.classSequences
  rw [← Array.foldl_toList, Utf8.foldl_append_toList]
  simp
  rfl

theorem Compiler.flat_ordered (rs : Array ClassUnicodeRange) (hcls : CanonU rs) :
    ∀ i, i + 1 < (rs.toList.flatMap Compiler.seqsOf).length →
      Utf8.Step (rs.toList.flatMap Compiler.seqsOf)[i]! (rs.toList.flatMap Compiler.seqsOf)[i + 1]! := by
  have hso : SortedU rs := ⟨hcls.1, fun k hk => (char_lt_iff _ _).2 (by have := hcls.2 k hk; omega)⟩
  have := Utf8.classSequences_ordered rs hso
  rw [Compiler.classFlat] at this
  intro i hi
  have := this i (by simpa using hi)
  simpa using this

theorem Compiler.flat_shape (rs : Array ClassUnicodeRange) :
    ∀ s ∈ rs.toList.flatMap Compiler.seqsOf, Utf8.Shape s := by
  intro s hs
  rw [List.mem_flatMap] at hs
  obtain ⟨r, -, hr⟩ := hs
  exact Utf8.toArray_shape r.start r.end s hr

/-- The bytes a sequence's ranges read are what `Utf8.Accepts` says. -/
theorem Compiler.readsSeq_accepts (s : Utf8.Utf8Sequence) (w : List UInt8) :
    Compiler.Utf8Compiler.ReadsSeq s.asSlice w ↔ Utf8.Accepts s ⟨w.toArray⟩ := by
  unfold Compiler.Utf8Compiler.ReadsSeq Utf8.Accepts
  have hsz : (ByteArray.mk w.toArray).size = w.length := by simp [ByteArray.size]
  have hget : ∀ j (hj : j < w.length), (ByteArray.mk w.toArray)[j]! = w[j] := by
    intro j hj
    rw [getElem!_pos _ j (by rw [hsz]; exact hj)]; rfl
  constructor
  · rintro ⟨hl, hr⟩
    refine ⟨by rw [hsz]; exact hl.symm, (Utf8.matches_iff _ _).2 ⟨by rw [hsz]; exact Nat.le_of_eq hl.symm, fun j hj => ?_⟩⟩
    obtain ⟨b, hb, h1, h2⟩ := hr j hj
    have hj' : j < w.length := by have : s.len = s.asSlice.size := rfl; omega
    have e : w[j] = b := by simpa [hj'] using hb
    rw [hget j hj', e, getElem!_pos s.asSlice j hj]
    exact ⟨h1, h2⟩
  · rintro ⟨hl, hm⟩
    obtain ⟨-, hm2⟩ := (Utf8.matches_iff _ _).1 hm
    refine ⟨by rw [hsz] at hl; exact hl.symm, fun i hi => ?_⟩
    have hi2 : i < s.len := hi
    have hi' : i < w.length := by rw [hsz] at hl; omega
    refine ⟨w[i], by simp [hi'], ?_⟩
    have := hm2 i hi
    rw [hget i hi', getElem!_pos s.asSlice i hi] at this
    exact this


/-- What the sequences of the ranges of a class read: the encodings of its scalar values. -/
theorem Compiler.flat_lang (cls : ClassUnicode) (w : List UInt8) :
    (∃ j, j < (cls.ranges.toList.flatMap Compiler.seqsOf).length ∧
        Compiler.Utf8Compiler.ReadsSeq (cls.ranges.toList.flatMap Compiler.seqsOf)[j]!.asSlice w) ↔
      ∃ c, cls.Has c ∧ w = String.utf8EncodeChar c := by
  constructor
  · rintro ⟨j, hj, hr⟩
    rw [getElem!_pos _ j hj] at hr
    have hm := List.getElem_mem hj
    rw [List.mem_flatMap] at hm
    obtain ⟨r, hr0, hs⟩ := hm
    have := (Utf8.toArray_accepts_iff r.start r.end ⟨w.toArray⟩).1
      ⟨_, hs, (Compiler.readsSeq_accepts _ _).1 hr⟩
    obtain ⟨c, h1, h2, he⟩ := this
    refine ⟨c, ⟨r, hr0, h1, h2⟩, ?_⟩
    have := congrArg (fun b : ByteArray => b.data.toList) he
    simpa [Utf8.enc] using this
  · rintro ⟨c, ⟨r, hr0, h1, h2⟩, rfl⟩
    obtain ⟨s, hs, hacc⟩ := (Utf8.toArray_accepts_iff r.start r.end (Utf8.enc c)).2 ⟨c, h1, h2, rfl⟩
    have hmem : s ∈ cls.ranges.toList.flatMap Compiler.seqsOf := List.mem_flatMap.2 ⟨r, hr0, hs⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hmem
    refine ⟨j, hj, ?_⟩
    rw [getElem!_pos _ j hj]
    exact (Compiler.readsSeq_accepts _ _).2 (by simpa [Utf8.enc] using hacc)

/-- `cUnicodeClass` against the HIR `Hir.class (.unicode cls)`, in a forward builder, for a canonical
class. After P13.43 and P13.44 (`toArray_accepts_iff`, `classSequences_ordered`) and the loops of `add`
over the class's ranges and their sequences (`Utf8Sequences.toArrayFast_eq`), the `Utf8Compiler`
accepts exactly the encodings of the class's scalar values. -/
theorem Compiler.cUnicodeClass_hir (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (cls : ClassUnicode)
    (p : Properties) (hcls : CanonU cls.ranges) {s s' : Builder} {r : ThompsonRef}
    (hrev : s.reverse = false) (h : Compiler.cUnicodeClass cls s = .ok (r, s')) :
    Builder.CompiledS lm hay hs (Matches lm hay hs ⟨.class (.unicode cls), p⟩) s s' r := by
  by_cases hasc : cls.isAscii = true
  · exact Compiler.cUnicodeClass_ascii_hir lm hay hs cls p hcls hasc h
  have hasc' : cls.isAscii = false := by simpa using hasc
  unfold Compiler.cUnicodeClass at h
  simp only [hasc', Bool.false_eq_true, ↓reduceIte] at h
  rw [Compiler.bind_ok] at h
  obtain ⟨rv, s1, hrv, h⟩ := h
  rw [Compiler.isReverse_run] at hrv
  obtain ⟨hrv1, hrv2⟩ := Prod.mk.inj (Except.ok.inj hrv)
  subst hrv2
  have hrv3 : rv = false := by rw [← hrv1]; exact hrev
  subst hrv3
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  rw [Compiler.bind_ok] at h
  obtain ⟨u, s2, hnew, h⟩ := h
  rw [Compiler.bind_ok] at h
  obtain ⟨u3, s3, hloop, hfin⟩ := h
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := Compiler.Utf8Compiler.new_spec hnew
  have hP0 : Compiler.LoopP (cls.ranges.toList.flatMap Compiler.seqsOf) s 0 u s2 :=
    { inv := n1
      target := n3
      open_ := by simpa [Compiler.prevOf] using n4
      lang := fun w => ⟨fun hw => absurd hw (n5 w), fun ⟨j, hj, _⟩ => by omega⟩
      grow := fun i hi => by rw [n2]; simp [Array.getElem?_push, show i ≠ s.states.size by omega]
      size := by rw [n2]; simp
      rev := n6
      lm := n7 }
  rw [← Array.forIn_toList] at hloop
  have hP := Compiler.LoopP.outer (Compiler.flat_ordered cls.ranges hcls) (Compiler.flat_shape cls.ranges)
    cls.ranges.toList [] u u3 s2 s3 (by simp) (by simpa using hP0) hloop
  have hfc := Compiler.Utf8Compiler.finish_compiled lm hay hs _ hP.inv hP.open_ hP.target hP.grow hP.size
    (by rw [hP.rev]) (by rw [hP.lm]) hfin
  refine hfc.congr (fun a b => ?_)
  rw [matches_classUnicode_iff]
  constructor
  · rintro ⟨w, hw, hb, rfl⟩
    obtain ⟨c, hc, rfl⟩ := (Compiler.flat_lang cls w).1 ((hP.lang w).1 hw)
    exact ⟨c, hb, hc, rfl⟩
  · rintro ⟨c, hb, hc, rfl⟩
    exact ⟨String.utf8EncodeChar c, (hP.lang _).2 ((Compiler.flat_lang cls _).2 ⟨c, hc, rfl⟩), hb, rfl⟩

end P20_13l_main

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.Compiler.cUnicodeClass_hir' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Compiler.cUnicodeClass_hir

/-! ### `cAltSlice` and `c` (P20.13o) -/

namespace Compiler

/-- The literal members' bytes, as `cAltSlice` collects them. -/
def altLit (e : Hir) : Option ByteArray :=
  match e.kind with
  | .literal lit => some lit.bytes
  | _ => none

/-- The body of `cAltSlice`'s loop. -/
def altBody (lit : ByteArray) (trie : LiteralTrie) : BuilderM (ForInStep LiteralTrie) := do
  let x ← liftM (trie.add lit)
  pure (ForInStep.yield x)

theorem altBody_ok {lit : ByteArray} {t : LiteralTrie} {s s' : Builder} {r : ForInStep LiteralTrie}
    (h : altBody lit t s = .ok (r, s')) : ∃ t', t.add lit = .ok t' ∧ r = .yield t' ∧ s' = s := by
  unfold altBody at h
  rw [bind_ok] at h
  obtain ⟨x, s1, h1, h2⟩ := h
  rw [pure_ok] at h2
  obtain ⟨h3, h4⟩ := h2
  have h1' : (liftM (t.add lit) : BuilderM LiteralTrie) s = .ok (x, s1) := h1
  unfold liftM at h1'
  simp only [monadLift, MonadLift.monadLift, StateT.lift] at h1'
  cases hadd : t.add lit with
  | error e => rw [hadd] at h1'; simp [bind, Except.bind] at h1'
  | ok t' =>
    rw [hadd] at h1'
    simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1'
    obtain ⟨rfl, rfl⟩ := h1'
    exact ⟨t', rfl, h3, h4⟩

/-- The loop of `cAltSlice`: the trie holds the old strings and the literals' bytes. -/
theorem altLoop (L : List ByteArray) (t0 : LiteralTrie) (hwf : t0.WF) (hrev : t0.rev = false)
    {s s' : Builder} {t : LiteralTrie} (h : forIn L t0 altBody s = .ok (t, s')) :
    s' = s ∧ t.WF ∧ t.rev = false ∧
      ∀ w, LiteralTrie.Accepts t 0 w ↔ LiteralTrie.Accepts t0 0 w ∨ w ∈ L.map (fun b => b.data.toList) := by
  have key := Builder.forIn_list_ok altBody
    (fun k b st => st = s ∧ b.WF ∧ b.rev = false ∧
      ∀ w, LiteralTrie.Accepts b 0 w ↔ LiteralTrie.Accepts t0 0 w ∨ w ∈ (L.take k).map (fun b => b.data.toList))
    L ?_ L 0 t0 s t s' (fun j => by simp) ⟨rfl, hwf, hrev, fun w => by simp⟩ h
  · simpa using key
  · intro i m b st hm hP r st1 hf
    obtain ⟨rfl, hb1, hb2, hb3⟩ := hP
    obtain ⟨t', hadd, hr, hs1⟩ := altBody_ok hf
    obtain ⟨w1, w2, w3⟩ := LiteralTrie.add_spec m hb1 hb2 hadd
    refine ⟨t', hr, hs1, w1, w2, fun w => ?_⟩
    rw [w3 w, hb3 w, List.take_add_one, hm]
    simp [or_assoc]

/-- `cAltSlice`'s trie branch: the forward trie is built from the literals, then compiled. -/
theorem trieAlt (L : Array ByteArray) {s s' : Builder} {r : ThompsonRef}
    (h : (do let t ← forIn L LiteralTrie.forward altBody; t.compile : BuilderM ThompsonRef) s = .ok (r, s')) :
    ∃ t : LiteralTrie, t.WF ∧ t.rev = false ∧
      (∀ w, LiteralTrie.Accepts t 0 w ↔ w ∈ L.toList.map (fun b => b.data.toList)) ∧
      t.compile s = .ok (r, s') := by
  rw [bind_ok] at h
  obtain ⟨t, s1, h1, h2⟩ := h
  obtain ⟨hf1, hf2, hf3⟩ := LiteralTrie.forward_wf
  rw [← Array.forIn_toList] at h1
  obtain ⟨rfl, hw, hr, ha⟩ := altLoop L.toList LiteralTrie.forward hf1 hf2 h1
  refine ⟨t, hw, hr, fun w => ?_, h2⟩
  rw [ha w]
  simp [hf3 w]

theorem altLit_eq {x : Hir} {b : ByteArray} (h : altLit x = some b) :
    ∃ lit p, x = ⟨.literal lit, p⟩ ∧ lit.bytes = b := by
  obtain ⟨k, p⟩ := x
  unfold altLit at h
  cases k <;> simp at h
  rename_i lit
  exact ⟨lit, p, rfl, h⟩

theorem altLit_lit (lit : Literal) (p : Properties) : altLit ⟨.literal lit, p⟩ = some lit.bytes := rfl

/-- When every member contributes (the filtered list is as long as the list), every member is a literal. -/
theorem all_lit : ∀ (l : List Hir), (l.filterMap altLit).length = l.length →
    ∀ x ∈ l, ∃ lit p, x = ⟨.literal lit, p⟩ := by
  intro l
  induction l with
  | nil => intro _ x hx; simp at hx
  | cons y l ih =>
    intro hl x hx
    have hle := List.length_filterMap_le altLit l
    cases hy : altLit y with
    | none =>
      simp only [List.filterMap_cons, hy, List.length_cons] at hl
      omega
    | some b =>
      simp only [List.filterMap_cons, hy, List.length_cons] at hl
      rcases List.mem_cons.1 hx with rfl | hx
      · obtain ⟨lit, p, rfl, _⟩ := altLit_eq hy
        exact ⟨lit, p, rfl⟩
      · exact ih (by simpa using hl) x hx

end Compiler

/-- `cAltSlice` against `Hir.alternation`: an all-literal alternation of two or more goes through the
trie (`LiteralTrie.compile_hir`, `LiteralTrie.add_spec`), any other through `cAltIter`. -/
theorem Compiler.cAltSlice_hir (comp : Compiler) (lm : LookMatcher) (hay : ByteArray) (hs : Nat)
    (subs : Array Hir) (p : Properties) (hrevc : comp.config.getReverse = false)
    (hit : ∀ (x : Hir) (a a' : Builder) (ra : ThompsonRef), x ∈ subs.toList → a.reverse = false →
      comp.c x a = .ok (ra, a') → Builder.CompiledS lm hay hs (Matches lm hay hs x) a a' ra)
    {s s' : Builder} {r : ThompsonRef} (hrev : s.reverse = false)
    (h : comp.cAltSlice subs s = .ok (r, s')) :
    Builder.CompiledS lm hay hs (Matches lm hay hs ⟨.alternation subs, p⟩) s s' r := by
  rw [Compiler.cAltSlice.eq_1] at h
  split at h
  · refine Compiler.cAltIter_hir lm hay hs subs p (subs.map comp.c) (by simp) ?_ hrev h
    intro i hi m a a' ra hm hr hrun
    have : m = comp.c subs[i] := by
      rw [Array.getElem?_map, Array.getElem?_eq_getElem hi] at hm
      exact (Option.some.inj hm).symm
    subst this
    exact hit subs[i] a a' ra (Array.mem_toList_iff.2 (Array.getElem_mem hi)) hr hrun
  · rename_i hcond
    simp only [hrevc, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨t, hw, hr, hacc, hc⟩ := trieAlt (Array.filterMap altLit subs) h
    have hcomp := LiteralTrie.compile_hir lm hay hs t hw hr hc
    have hsz : subs.size ≤ (Array.filterMap altLit subs).size := by
      have := hcond
      simp only [Bool.not_eq_true, Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt] at this
      exact this.2
    have hall : ∀ x ∈ subs.toList, ∃ lit p, x = ⟨.literal lit, p⟩ := by
      refine Compiler.all_lit subs.toList ?_
      have := Array.size_filterMap_le (f := Compiler.altLit) (xs := subs)
      rw [← Array.toList_filterMap]
      simp only [Array.length_toList]
      omega
    refine hcomp.congr (fun a b => ?_)
    rw [matches_alternation_iff]
    constructor
    · rintro ⟨w, hw, hb, rfl⟩
      rw [hacc, Array.toList_filterMap] at hw
      obtain ⟨bs, hbs, rfl⟩ := List.mem_map.1 hw
      obtain ⟨x, hx, hxb⟩ := List.mem_filterMap.1 hbs
      obtain ⟨lit, p', rfl, rfl⟩ := Compiler.altLit_eq hxb
      exact ⟨_, hx, matches_literal_iff.2 ⟨hb, by rw [Array.length_toList]; rfl⟩⟩
    · rintro ⟨x, hx, hm⟩
      obtain ⟨lit, p', rfl⟩ := hall x hx
      obtain ⟨hb, rfl⟩ := matches_literal_iff.1 hm
      refine ⟨lit.bytes.data.toList, ?_, hb, by rw [Array.length_toList]; rfl⟩
      rw [hacc, Array.toList_filterMap]
      exact List.mem_map.2 ⟨lit.bytes, List.mem_filterMap.2 ⟨_, hx, Compiler.altLit_lit lit p'⟩, rfl⟩

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.Compiler.cAltSlice_hir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Compiler.cAltSlice_hir

/-- `c` against the HIR, for every well formed HIR, in a forward builder under a forward configuration:
the induction over the HIR (strong induction on `sizeOf expr`, the mutual block of `c`). -/
theorem Compiler.c_hir (comp : Compiler) (lm : LookMatcher) (hay : ByteArray) (hs : Nat)
    (hrevc : comp.config.getReverse = false) (expr : Hir) (hwf : expr.WF) {s s' : Builder}
    {r : ThompsonRef} (hrev : s.reverse = false) (h : comp.c expr s = .ok (r, s')) :
    Builder.CompiledS lm hay hs (Matches lm hay hs expr) s s' r := by
  induction hwf generalizing s s' r with
  | empty =>
    rw [Compiler.c.eq_1] at h
    exact ⟨Compiler.cEmpty_hir lm hay hs _ h, Compiler.cEmpty_sparse h⟩
  | literal lit =>
    rw [Compiler.c.eq_2] at h
    exact Compiler.cLiteral_hir lm hay hs lit _ hrev h
  | classBytes cls hc =>
    rw [Compiler.c.eq_3] at h
    exact Compiler.cByteClass_hir lm hay hs cls _ hc h
  | classUnicode cls hc =>
    rw [Compiler.c.eq_4] at h
    exact Compiler.cUnicodeClass_hir lm hay hs cls _ hc hrev h
  | look l =>
    rw [Compiler.c.eq_5] at h
    exact ⟨Compiler.cLook_hir lm hay hs l _ hrev h, Compiler.cLook_sparse l h⟩
  | repetition rep hm hsub ih =>
    rw [Compiler.c.eq_6] at h
    exact Compiler.cRepetition_hir comp lm hay hs rep _ hm (fun a a' ra hr hrun => ih hr hrun) hrev h
  | capture cap hsub ih =>
    obtain ⟨index, name, sub⟩ := cap
    rw [Compiler.c.eq_7] at h
    exact Compiler.cCap_hir comp lm hay hs index name sub _ (fun a a' ra hr hrun => ih hr hrun) hrev h
  | concat subs hsubs ih =>
    rw [Compiler.c.eq_8] at h
    have hit : ∀ (i : Nat) (hi : i < subs.size) (a a' : Builder) (ra : ThompsonRef), a.reverse = false →
        (fun i => if h : i < subs.size then comp.c subs[i] else Compiler.cEmpty) i a = .ok (ra, a') →
        Builder.CompiledS lm hay hs (Matches lm hay hs subs[i]) a a' ra := by
      intro i hi a a' ra hr hrun
      simp only [hi, ↓reduceDIte] at hrun
      exact ih subs[i] (Array.mem_toList_iff.2 (Array.getElem_mem hi)) hr hrun
    refine ⟨Compiler.cConcat_hir lm hay hs subs _ _ (fun i hi a a' ra hr hrun => (hit i hi a a' ra hr hrun).1) hrev h, ?_⟩
    exact Compiler.cConcat_sparse_fwd subs.size _ (fun i hi a a' ra hr hrun =>
      ⟨by rw [(hit i hi a a' ra hr hrun).1.reverse_eq, hr], (hit i hi a a' ra hr hrun).2⟩) hrev h
  | alternation subs hsubs ih =>
    rw [Compiler.c.eq_9] at h
    exact Compiler.cAltSlice_hir comp lm hay hs subs _ hrevc (fun x a a' ra hx hr hrun => ih x hx hr hrun) hrev h

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.Compiler.c_hir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Compiler.c_hir

/-- The compilation of one pattern, as the closure in `Compiler.compile` writes it. -/
def Compiler.compilePattern (self : Compiler) (e : Hir) : BuilderM ThompsonRef := do
  let _ ← Builder.startPattern
  let one ← self.cCap 0 none e
  let matchStateId ← Builder.addMatch
  Builder.patch one.end matchStateId
  let _ ← Builder.finishPattern one.start
  return { start := one.start, «end» := matchStateId }

/-- The part of `Compiler.compile` before `Builder.buildM`: the unanchored prefix (or an `empty` state if every
pattern is anchored), the alternation of the patterns, and the two start states handed to `build`. -/
def Compiler.compileStarts (self : Compiler) (exprs : Array Hir) : BuilderM (StateID × StateID) := do
  Builder.setSizeLimit self.config.getNfaSizeLimit
  let reverse := self.config.getReverse
  let allAnchored := exprs.all fun e =>
    if reverse then e.properties.lookSetSuffix.contains .end
    else e.properties.lookSetPrefix.contains .start
  let anchored := !self.config.getUnanchoredPrefix || allAnchored
  let unanchoredPrefix ← if anchored then Compiler.cEmpty
    else self.cAtLeast (Hir.dot .anyByte) false 0
  let compiled ← Compiler.cAltIter (exprs.map self.compilePattern)
  Builder.patch unanchoredPrefix.end compiled.start
  return (compiled.start, unanchoredPrefix.start)

/-- `bind` through an `if` on a `Bool`. -/
theorem ite_bind' {α β : Type} (c : Bool) (x y : BuilderM α) (f : α → BuilderM β) :
    ((if c then x else y) >>= f) = if c then x >>= f else y >>= f := by cases c <;> rfl

/-- `compile` is the guards, the clearing and configuring of the builder, `compileStarts`, then `build`. -/
theorem Compiler.compile_eq (self : Compiler) (exprs : Array Hir) :
    self.compile exprs =
      (if exprs.size > PatternID.LIMIT then throw (BuildError.tooManyPatterns exprs.size)
       else if self.config.getReverse && self.config.getWhichCaptures.isAny then
         throw BuildError.unsupportedCaptures
       else
         ((do
            modify fun b => b.clear.setUtf8 self.config.getUtf8 |>.setReverse self.config.getReverse
              |>.setLookMatcher self.config.getLookMatcher
            let (a, u) ← self.compileStarts exprs
            Builder.buildM a u : BuilderM NFA).run' Builder.new)) := by
  unfold Compiler.compile
  by_cases h1 : exprs.size > PatternID.LIMIT
  · simp only [h1, ↓reduceIte]; rfl
  · by_cases h2 : self.config.getReverse && self.config.getWhichCaptures.isAny
    · simp only [h1, h2, ↓reduceIte]; rfl
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
      simp only [Compiler.compileStarts, bind_assoc, pure_bind, ite_bind']
      rfl

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.Compiler.compile_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Compiler.compile_eq


section P20_13r2
open Builder (Pres PresBy RT_F PreF Pre)

namespace Compiler

theorem isReverse_pre : Pres isReverse := by
  intro s a s' h
  rw [isReverse_run] at h
  injection h with h; injection h with _ h2
  rw [← h2]; exact PreF.refl _

theorem cEmpty_pre : Pres cEmpty := by
  unfold cEmpty
  exact PresBy.bind RT_F Builder.addEmpty_pre (fun _ => PresBy.pure RT_F _)

theorem cFail_pre : Pres cFail := by
  unfold cFail
  exact PresBy.bind RT_F Builder.addFail_pre (fun _ => PresBy.pure RT_F _)

theorem cRange_pre (start «end» : UInt8) : Pres (cRange start «end») := by
  unfold cRange
  exact PresBy.bind RT_F (Builder.addRange_pre _) (fun _ => PresBy.pure RT_F _)

theorem cLook_pre (look : Look) : Pres (cLook look) := by
  unfold cLook
  exact PresBy.bind RT_F isReverse_pre (fun b =>
    PresBy.bind RT_F (Builder.addLook_pre _ _) (fun _ => PresBy.pure RT_F _))

theorem cByteClass_pre (cls : ClassBytes) : Pres (cByteClass cls) := by
  unfold cByteClass
  exact PresBy.bind RT_F Builder.addEmpty_pre (fun _ =>
    PresBy.bind RT_F (Builder.addSparse_pre _) (fun _ => PresBy.pure RT_F _))

end Compiler

end P20_13r2

section P20_13r2
open Builder (Pres PresBy RT_F PreF Pre)

/-- Closes a goal `Pres m` for a do-block `m` built from the lemmas `Pres` below (a leaf the context
or a `_pre` lemma proves, `pure`, `bind`, `if`/`match`, the `for` loops). -/
syntax "pres" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| pres) => `(tactic| first
    | with_reducible assumption
    | with_reducible exact hit _
    | with_reducible exact hc
    | with_reducible exact hE _
    | with_reducible exact PresBy.pure RT_F _
    | with_reducible exact Builder.addEmpty_pre
    | with_reducible exact Builder.addFail_pre
    | with_reducible exact Builder.addRange_pre _
    | with_reducible exact Builder.addLook_pre _ _
    | with_reducible exact Builder.addUnion_pre _
    | with_reducible exact Builder.addUnionReverse_pre _
    | with_reducible exact Builder.addSparse_pre _
    | with_reducible exact Builder.addCaptureStart_pre _ _ _
    | with_reducible exact Builder.addCaptureEnd_pre _ _
    | with_reducible exact Builder.patch_pre _ _
    | with_reducible exact Compiler.isReverse_pre
    | with_reducible exact Compiler.cEmpty_pre
    | with_reducible exact Compiler.cFail_pre
    | with_reducible exact Compiler.cRange_pre _ _
    | with_reducible exact Compiler.cLook_pre _
    | (with_reducible refine PresBy.bind RT_F ?_ (fun _ => ?_) <;> pres)
    | (with_reducible refine PresBy.forIn_range RT_F _ _ _ _ (fun _ _ => ?_); pres)
    | (with_reducible refine PresBy.forIn_array RT_F _ _ _ (fun _ _ _ => ?_); pres)
    | (split <;> pres)
    | (dsimp +zetaHave only; pres))

namespace Compiler

theorem cConcat_pre (n : Nat) (it : Nat → BuilderM ThompsonRef) (hit : ∀ i, Pres (it i)) :
    Pres (cConcat n it) := by
  unfold cConcat
  pres

theorem mem_toSubarray {α : Type} (it : Array α) (lo hi : Nat) (a : α)
    (h : a ∈ (it.toSubarray lo hi).toList) : a ∈ it.toList := by
  have h2 : a ∈ (it.toSubarray lo hi).array.toList := by
    rw [Subarray.toList_eq, Array.toList_extract, List.extract_eq_take_drop] at h
    exact List.mem_of_mem_drop (List.mem_of_mem_take h)
  simp only [Array.toSubarray] at h2
  split at h2 <;> first | exact h2 | (split at h2 <;> exact h2)

theorem cAltIter_pre (it : Array (BuilderM ThompsonRef)) (hit : ∀ m ∈ it.toList, Pres m) :
    Pres (cAltIter it) := by
  have hg : ∀ i m, it[i]? = some m → Pres m := fun i m h =>
    hit m (Array.mem_toList_iff.2 (Array.mem_of_getElem? h))
  unfold cAltIter
  split
  · rename_i firstM h0
    have := hg 0 firstM h0
    refine PresBy.bind RT_F this (fun first => ?_)
    split
    · rename_i secondM h1
      have := hg 1 secondM h1
      refine PresBy.bind RT_F this (fun second => ?_)
      refine PresBy.bind RT_F (Builder.addUnion_pre _) (fun union => ?_)
      refine PresBy.bind RT_F Builder.addEmpty_pre (fun endId => ?_)
      refine PresBy.bind RT_F (Builder.patch_pre _ _) (fun _ => ?_)
      refine PresBy.bind RT_F (Builder.patch_pre _ _) (fun _ => ?_)
      refine PresBy.bind RT_F (Builder.patch_pre _ _) (fun _ => ?_)
      refine PresBy.bind RT_F (Builder.patch_pre _ _) (fun _ => ?_)
      refine PresBy.bind RT_F ?_ (fun _ => PresBy.pure RT_F _)
      refine PresBy.forIn_subarray RT_F _ _ _ (fun m hm _ => ?_)
      have := hit m (mem_toSubarray _ _ _ _ hm)
      pres
    · pres
  · pres

end Compiler

end P20_13r2

section P20_13r2
open Builder (Pres PresBy RT_F PreF Pre)
namespace Compiler

theorem Utf8Compiler.new_pre : Pres Utf8Compiler.new := by
  unfold Utf8Compiler.new
  pres

theorem Utf8Compiler.compile_pre (self : Utf8Compiler) (node : Array Transition) :
    Pres (self.compile node) := by
  unfold Utf8Compiler.compile
  pres

theorem Utf8Compiler.compile_keeps {self p : Utf8Compiler} {id : StateID} {node : Array Transition}
    {s s' : Builder} (h : self.compile node s = .ok ((id, p), s')) : p.uncompiled = self.uncompiled := by
  unfold Utf8Compiler.compile at h
  cases hq : self.compiled.get node (self.compiled.hash node) with
  | some id0 =>
    simp only [hq] at h
    rw [pure_ok] at h
    obtain ⟨h1, -⟩ := h
    cases h1; rfl
  | none =>
    simp only [hq] at h
    rw [bind_ok] at h
    obtain ⟨id', s1, -, h2⟩ := h
    rw [pure_ok] at h2
    obtain ⟨h1, -⟩ := h2
    cases h1; rfl

end Compiler
end P20_13r2

section P20_13r2
open Builder (Pres PresBy RT_F PreF Pre)
namespace Compiler

theorem Utf8Compiler.compileFrom_loop_pre (k : Nat) : ∀ (n : Nat) (self : Utf8Compiler) (next : StateID),
    self.uncompiled.size ≤ n →
    Pres (forIn (m := BuilderM) Lean.Loop.mk (self, next) (Utf8Compiler.compileFromBody k)) := by
  intro n
  induction n with
  | zero =>
    intro self next hn s r s' h
    simp only [ForIn.forIn] at h
    rw [Lean.Loop.forIn_eq_of_monadTail, bind_ok] at h
    obtain ⟨st, s1, h1, h2⟩ := h
    have hc : ¬ (k + 1 < self.uncompiled.size) := by omega
    simp only [Utf8Compiler.compileFromBody, hc, ↓reduceIte] at h1
    rw [pure_ok] at h1
    obtain ⟨rfl, rfl⟩ := h1
    simp only [] at h2
    rw [pure_ok] at h2
    obtain ⟨rfl, rfl⟩ := h2
    exact PreF.refl _
  | succ n ih =>
    intro self next s r s' hn h
    simp only [ForIn.forIn] at h
    rw [Lean.Loop.forIn_eq_of_monadTail, bind_ok] at h
    obtain ⟨st, s1, h1, h2⟩ := h
    by_cases hc : k + 1 < self.uncompiled.size
    · simp only [Utf8Compiler.compileFromBody, hc, ↓reduceIte] at h1
      rw [bind_ok] at h1
      obtain ⟨⟨id, u2⟩, s2, h3, h4⟩ := h1
      rw [pure_ok] at h4
      obtain ⟨rfl, rfl⟩ := h4
      simp only [] at h2
      have hk := Utf8Compiler.compile_keeps h3
      have hsz : u2.uncompiled.size ≤ n := by
        rw [hk]; simp only [Utf8Compiler.popFreeze, Array.size_pop]; omega
      exact PreF.trans (Utf8Compiler.compile_pre _ _ _ _ _ h3) (ih _ _ hsz _ _ _ h2)
    · simp only [Utf8Compiler.compileFromBody, hc, ↓reduceIte] at h1
      rw [pure_ok] at h1
      obtain ⟨rfl, rfl⟩ := h1
      simp only [] at h2
      rw [pure_ok] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact PreF.refl _

theorem Utf8Compiler.compileFrom_pre (self : Utf8Compiler) (fromIdx : Nat) :
    Pres (self.compileFrom fromIdx) := by
  unfold Utf8Compiler.compileFrom
  refine PresBy.bind RT_F ?_ (fun _ => PresBy.pure RT_F _)
  exact Utf8Compiler.compileFrom_loop_pre fromIdx _ _ _ (Nat.le_refl _)

macro_rules
  | `(tactic| pres) => `(tactic| first
    | with_reducible exact Utf8Compiler.new_pre
    | with_reducible exact Utf8Compiler.compile_pre _ _
    | with_reducible exact Utf8Compiler.compileFrom_pre _ _)

theorem Utf8Compiler.add_pre (self : Utf8Compiler) (ranges : Array Utf8.Utf8Range) :
    Pres (self.add ranges) := by
  unfold Utf8Compiler.add
  pres

theorem Utf8Compiler.finish_pre (self : Utf8Compiler) : Pres self.finish := by
  unfold Utf8Compiler.finish
  pres

macro_rules
  | `(tactic| pres) => `(tactic| first
    | with_reducible exact Utf8Compiler.add_pre _ _
    | with_reducible exact Utf8Compiler.finish_pre _)

theorem cLiteral_pre (bytes : ByteArray) : Pres (cLiteral bytes) := by
  unfold cLiteral
  exact cConcat_pre _ _ (fun _ => cRange_pre _ _)

end Compiler
end P20_13r2

section P20_13r2
open Builder (Pres PresBy RT_F PreF Pre)
namespace Compiler

/-- The reverse branch of `if ← isReverse` is never taken from a forward builder. -/
theorem presBindRev {α : Type} {A B : BuilderM α} (hB : Pres B) :
    Pres (isReverse >>= fun b => if b = true then A else B) := by
  intro s a s' h hs
  rw [bind_ok] at h
  obtain ⟨b, s1, h1, h2⟩ := h
  rw [isReverse_run] at h1
  injection h1 with h1; injection h1 with hb h1'
  have hb' : b = false := by rw [← hb]; exact hs
  subst hb'
  subst h1'
  simpa using hB s a s' h2 hs

theorem cUnicodeClass_pre (cls : ClassUnicode) : Pres (cUnicodeClass cls) := by
  unfold cUnicodeClass
  split
  · pres
  · refine presBindRev ?_
    pres

end Compiler
end P20_13r2

section P20_13r2
open Builder (Pres PresBy RT_F PreF Pre)
namespace Compiler

macro_rules
  | `(tactic| pres) => `(tactic| first
    | with_reducible exact cUnicodeClass_pre _
    | with_reducible exact cLiteral_pre _
    | with_reducible exact cByteClass_pre _
    | with_reducible exact cConcat_pre _ _ (fun _ => by assumption))

theorem cZeroOrOne_pre (comp : Compiler) (expr : Hir) (greedy : Bool) (hc : Pres (comp.c expr)) :
    Pres (comp.cZeroOrOne expr greedy) := by
  unfold cZeroOrOne
  pres

theorem cExactly_pre (comp : Compiler) (expr : Hir) (n : UInt32) (hc : Pres (comp.c expr)) :
    Pres (comp.cExactly expr n) := by
  unfold cExactly
  exact cConcat_pre _ _ (fun _ => hc)

theorem cBounded_pre (comp : Compiler) (expr : Hir) (greedy : Bool) (min max : UInt32)
    (hc : Pres (comp.c expr)) : Pres (comp.cBounded expr greedy min max) := by
  have hE := cExactly_pre comp expr min hc
  unfold cBounded
  pres

theorem cAtLeast_pre (comp : Compiler) (expr : Hir) (greedy : Bool) (n : UInt32)
    (hc : Pres (comp.c expr)) : Pres (comp.cAtLeast expr greedy n) := by
  have hE : ∀ k, Pres (comp.cExactly expr k) := fun k => cExactly_pre comp expr k hc
  unfold cAtLeast
  pres

theorem cRepetition_pre (comp : Compiler) (rep : Hir.Repetition) (hc : Pres (comp.c rep.sub)) :
    Pres (comp.cRepetition rep) := by
  unfold cRepetition
  split
  · split
    · exact cZeroOrOne_pre comp _ _ hc
    · split
      · exact cExactly_pre comp _ _ hc
      · exact cBounded_pre comp _ _ _ _ hc
  · exact cAtLeast_pre comp _ _ _ hc

theorem cCap_pres (comp : Compiler) (index : UInt32) (name : Option String) (expr : Hir)
    (hc : Pres (comp.c expr)) : Pres (comp.cCap index name expr) := by
  unfold cCap
  pres

end Compiler
end P20_13r2

section P20_13r2
open Builder (Pres PresBy RT_F PreF Pre)
namespace Compiler

theorem cAltSlice_pre (comp : Compiler) (subs : Array Hir) (hrevc : comp.config.getReverse = false)
    (hit : ∀ x ∈ subs.toList, Pres (comp.c x)) : Pres (comp.cAltSlice subs) := by
  intro s a s' h hs
  rw [cAltSlice.eq_1] at h
  split at h
  · refine cAltIter_pre (subs.map comp.c) (fun m hm => ?_) s a s' h hs
    have hm' : m ∈ subs.toList.map comp.c := by simpa using hm
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm'
    exact hit x hx
  · simp only [hrevc, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨t, hw, -, -, hc⟩ := trieAlt (Array.filterMap altLit subs) h
    exact LiteralTrie.compile_pre t hw s a s' hc hs

/-- `c` for every well formed HIR, by the induction of `c_hir` (P20.13o), with `Pres (comp.c sub)` for the
sub-HIRs: the compiler keeps the pattern frame and adds no `match` state (from a forward builder). -/
theorem c_pre (comp : Compiler) (hrevc : comp.config.getReverse = false) (expr : Hir) (hwf : expr.WF) :
    Pres (comp.c expr) := by
  induction hwf with
  | empty => rw [c.eq_1]; exact cEmpty_pre
  | literal lit => rw [c.eq_2]; exact cLiteral_pre _
  | classBytes cls hc => rw [c.eq_3]; exact cByteClass_pre _
  | classUnicode cls hc => rw [c.eq_4]; exact cUnicodeClass_pre _
  | look l => rw [c.eq_5]; exact cLook_pre _
  | repetition rep hm hsub ih => rw [c.eq_6]; exact cRepetition_pre comp rep ih
  | capture cap hsub ih =>
    obtain ⟨index, name, sub⟩ := cap
    rw [c.eq_7]
    exact cCap_pres comp index name sub ih
  | concat subs hsubs ih =>
    rw [c.eq_8]
    refine cConcat_pre _ _ (fun i => ?_)
    by_cases hi : i < subs.size
    · simp only [hi, ↓reduceDIte]
      exact ih _ (Array.mem_toList_iff.2 (Array.getElem_mem hi))
    · simp only [hi, ↓reduceDIte]
      exact cEmpty_pre
  | alternation subs hsubs ih =>
    rw [c.eq_9]
    exact cAltSlice_pre comp subs hrevc ih

end Compiler
end P20_13r2

/-- `cCap 0 none e` (the pattern's fragment inside `compilePattern`) keeps the pattern frame and adds no
`match` state, for every well formed HIR, in a forward builder under a forward configuration. -/
theorem Compiler.cCap_pre (comp : Compiler) (e : Hir) (hwf : e.WF)
    (hrevc : comp.config.getReverse = false) {s s' : Builder} {r : ThompsonRef}
    (hrev : s.reverse = false) (h : comp.cCap 0 none e s = .ok (r, s')) : Builder.Pre s s' := by
  exact (Compiler.cCap_pres comp 0 none e (Compiler.c_pre comp hrevc e hwf) s r s' h hrev).1

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.Compiler.cCap_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Compiler.cCap_pre

section P20_13r3
open Leangrep.RegexAutomata.Util.Look (LookMatcher)

private theorem ifN {c : Prop} [Decidable c] {α : Type} {x y : α} (h : ¬c) : (if c then x else y) = y := by simp [h]
private theorem ifP {c : Prop} [Decidable c] {α : Type} {x y : α} (h : c) : (if c then x else y) = x := by simp [h]

theorem PatternID.new_eq {n : Nat} {pid : PatternID} (h : PatternID.new n = .ok pid) :
    pid = PatternID.newUnchecked n ∧ pid.asUsize = n := by
  unfold PatternID.new at h
  split at h
  · rename_i i hi
    injection h with h
    subst h
    unfold SmallIndex.new at hi
    split at hi
    · rename_i hle
      injection hi with hi
      subst hi
      have : n < 2 ^ 32 := by
        have : (SmallIndex.MAX.val.toNat) = 0x7FFF_FFFE := by decide
        omega
      exact ⟨rfl, by simp [PatternID.asUsize, SmallIndex.asUsize, Nat.mod_eq_of_lt this]⟩
    · cases hi
  · cases h

theorem Builder.startPattern_ok {s s1 : Builder} {pid : PatternID} (hpat : s.patternId = none)
    (h : Builder.startPattern s = .ok (pid, s1)) :
    pid = PatternID.newUnchecked s.startPatterns.size ∧ pid.asUsize = s.startPatterns.size ∧
      s1 = { s with patternId := some pid, startPatterns := s.startPatterns.push .ZERO } := by
  unfold Builder.startPattern at h
  simp only [hpat, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
  simp only [Bind.bind, Except.bind, pure, Except.pure] at h
  split at h
  · rename_i pid' hp
    injection h with h
    injection h with h1 h2
    subst h1; subst h2
    obtain ⟨e1, e2⟩ := PatternID.new_eq hp
    exact ⟨e1, e2, rfl⟩
  · cases h

theorem Builder.finishPattern_ok {s s' : Builder} {pid pid' : PatternID} {x : StateID}
    (hpat : s.patternId = some pid) (h : Builder.finishPattern x s = .ok (pid', s')) :
    s' = { s with startPatterns := s.startPatterns.set! pid.asUsize x, patternId := none } := by
  unfold Builder.finishPattern Builder.currentPatternId at h
  simp only [hpat] at h
  simp only [pure, Except.pure] at h
  injection h with h
  injection h with h1 h2
  exact h2.symm

theorem Builder.addMatch_ok {s s' : Builder} {m : StateID} {pid : PatternID}
    (hpat : s.patternId = some pid) (h : Builder.addMatch s = .ok (m, s')) :
    s'.states = s.states.push (.match pid) ∧ m.asUsize = s.states.size ∧ s'.reverse = s.reverse ∧
      s'.lookMatcher = s.lookMatcher ∧ s'.patternId = s.patternId ∧
      s'.startPatterns = s.startPatterns := by
  have e : Builder.addMatch s = Builder.addSpec (.match pid) s := by
    unfold Builder.addMatch Builder.currentPatternId; simp only [hpat]; rfl
  rw [e] at h
  unfold Builder.addSpec at h
  simp only [Bind.bind, Except.bind, pure, Except.pure] at h
  split at h
  · rename_i id' hid
    split at h <;> first
      | (cases h; done)
      | (injection h with h; injection h with h1 h2; subst h1; subst h2
         exact ⟨rfl, StateID.new_asUsize hid, rfl, rfl, rfl, rfl⟩)
  · cases h

theorem Builder.patch_fields {f t : StateID} {s s2 : Builder} {a : Unit}
    (h : Builder.patch f t s = .ok (a, s2)) :
    s2.patternId = s.patternId ∧ s2.startPatterns = s.startPatterns := by
  unfold Builder.patch at h
  dsimp only at h
  split at h
  all_goals simp only [Bind.bind, Except.bind, pure, Except.pure] at h
  all_goals (repeat' (split at h))
  all_goals first
    | (cases h; done)
    | (injection h with h; injection h with _ h2; rw [← h2]; exact ⟨rfl, rfl⟩)


theorem Array.set!_push_size' {α : Type} (a : Array α) (x y : α) : (a.push x).set! a.size y = a.push y := by
  apply Array.ext_getElem?
  intro i
  simp only [Array.set!, Array.getElem?_setIfInBounds, Array.getElem?_push, Array.size_push]
  by_cases h : i = a.size
  · simp [h]
  · simp [h, Ne.symm h]

namespace Builder

theorem path_stuck {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {sts : Array Builder.State}
    {t : StateID} {k : Nat} {pid : PatternID} (ht : sts[t.asUsize]? = some (.match pid))
    {y : StateID × Nat} (h : Path lm hay hs sts (t, k) y) : y = (t, k) := by
  cases h with
  | refl => rfl
  | step _ y' _ h1 _ =>
    exfalso
    cases h1 <;> simp_all

theorem path_to_stuck {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {sts : Array Builder.State}
    {t : StateID} {pid : PatternID} (ht : sts[t.asUsize]? = some (.match pid))
    {x z : StateID × Nat} (hz : z.1 = t) (hx : x.1 ≠ t) (h : Path lm hay hs sts x z) :
    PathTo lm hay hs sts t x z.2 := by
  induction h with
  | refl => exact absurd hz hx
  | step x y z h1 h2 ih =>
    by_cases hy : y.1 = t
    · have hy' : y = (t, y.2) := Prod.ext hy rfl
      have := path_stuck ht (hy' ▸ h2)
      have hz' : z = y := by rw [hy'] at this ⊢; exact this
      subst hz'
      have hz2 : z = (t, z.2) := Prod.ext hz rfl
      exact .last x z.2 hx (by rw [hz2] at h1; exact h1)
    · exact .step x y z.2 hx h1 (ih hz hy)

theorem path_in_range {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {sts : Array Builder.State}
    {t : StateID} {pid : PatternID} (ht : sts[t.asUsize]? = some (.match pid)) (X : StateID → Prop)
    (hX : ∀ u i v j, X u → Step lm hay hs sts (u, i) (v, j) → X v ∨ v = t)
    {x y : StateID × Nat} (h : Path lm hay hs sts x y) (hx : X x.1) : X y.1 ∨ y.1 = t := by
  induction h with
  | refl => exact Or.inl hx
  | step x y z h1 h2 ih =>
    rcases hX x.1 x.2 y.1 y.2 hx h1 with hy | hy
    · exact ih hy
    · right
      have hy' : y = (t, y.2) := Prod.ext hy rfl
      have := path_stuck ht (hy' ▸ h2)
      rw [hy'] at this
      rw [this]

end Builder

theorem Builder.patchState_eq_match {t : StateID} {q : Builder.State} {p : PatternID}
    (h : Builder.patchState t q = .match p) : q = .match p := by
  cases q <;> simp [Builder.patchState] at h ⊢ <;> exact h

/-- `compilePattern`: it starts pattern number `s.startPatterns.size`, whose match state is the returned
`end`, whose start is recorded, and which accepts exactly what the HIR matches. -/
theorem Compiler.compilePattern_accepting (comp : Compiler) (lm : LookMatcher) (hay : ByteArray) (hs : Nat)
    (e : Hir) (hwf : e.WF) (hrevc : comp.config.getReverse = false) {s s' : Builder} {r : ThompsonRef}
    (hrev : s.reverse = false) (hpat : s.patternId = none)
    (h : comp.compilePattern e s = .ok (r, s')) :
    s'.patternId = none ∧ s'.startPatterns = s.startPatterns.push r.start ∧
      s.states.size ≤ s'.states.size ∧ (∀ u, u < s.states.size → s'.states[u]? = s.states[u]?) ∧
      s'.reverse = s.reverse ∧ s'.lookMatcher = s.lookMatcher ∧
      s'.states[r.end.asUsize]? =
        some (Builder.State.match (PatternID.newUnchecked s.startPatterns.size)) ∧
      Builder.Accepting lm hay hs s'.states r s.states.size s'.states.size
        (fun pid a b => pid = PatternID.newUnchecked s.startPatterns.size ∧ Matches lm hay hs e a b) ∧
      (Builder.SparseSorted s.states → Builder.SparseSorted s'.states) := by
  unfold Compiler.compilePattern at h
  rw [Compiler.bind_ok] at h
  obtain ⟨pid, s1, h1, h⟩ := h
  rw [Compiler.bind_ok] at h
  obtain ⟨one, s2, h2, h⟩ := h
  rw [Compiler.bind_ok] at h
  obtain ⟨mid, s3, h3, h⟩ := h
  rw [Compiler.bind_ok] at h
  obtain ⟨u4, s4, h4, h⟩ := h
  rw [Compiler.bind_ok] at h
  obtain ⟨pid', s5, h5, h⟩ := h
  rw [Compiler.pure_ok] at h
  obtain ⟨hr, hs5⟩ := h
  subst hr; subst hs5
  obtain ⟨hpid, hpidsz, hs1⟩ := Builder.startPattern_ok hpat h1
  have hs1st : s1.states = s.states := by rw [hs1]
  have hs1rev : s1.reverse = false := by rw [hs1]; exact hrev
  have CC := (Compiler.cCap_hir comp lm hay hs 0 none e e.properties
    (fun a a' ra hr hrun => Compiler.c_hir comp lm hay hs hrevc e hwf hr hrun) hs1rev h2)
  have CI : Builder.CompiledS lm hay hs (Matches lm hay hs e) s1 s2 one :=
    CC.congr (fun a b => matches_capture_iff (cap := ⟨0, none, e⟩) (p := e.properties))
  have PR := Compiler.cCap_pre comp e hwf hrevc hs1rev h2
  obtain ⟨hPat2, hSP2, hMF⟩ := PR
  have hpat2 : s2.patternId = some pid := by rw [hPat2, hs1]
  obtain ⟨hs3st, hmid, hrev3, hlm3, hpat3, hsp3⟩ := Builder.addMatch_ok hpat2 h3
  have hfrag := CI.1.frag
  have hg := CI.1.grows
  have hend := hfrag.end_mem
  have hstart := hfrag.start_mem
  unfold Builder.InRange at hend hstart
  rw [hs1st] at hg hend hstart
  have hlo : s1.states.size = s.states.size := by rw [hs1st]
  have hns : ∀ ts, s3.states[one.end.asUsize]? ≠ some (Builder.State.sparse ts) := by
    intro ts hc
    rw [hs3st, Array.getElem?_push, ifN (by omega)] at hc
    exact hfrag.end_not_sparse ts hc
  obtain ⟨hs4st, hrev4, hlm4⟩ := Builder.patch_ok hns h4
  obtain ⟨hpat4, hsp4⟩ := Builder.patch_fields h4
  have hpat4' : s4.patternId = some pid := by rw [hpat4, hpat3, hpat2]
  have hs'def := Builder.finishPattern_ok hpat4' h5
  have hs'st : s'.states = Builder.patchAt (s2.states.push (Builder.State.match pid)) one.end mid := by
    rw [hs'def]; simp only []; rw [hs4st, hs3st]
  have hSP4 : s4.startPatterns = s.startPatterns.push StateID.ZERO := by
    rw [hsp4, hsp3, hSP2, hs1]
  have hs'sp : s'.startPatterns = s.startPatterns.push one.start := by
    rw [hs'def]; simp only []; rw [hSP4, hpidsz]; exact Array.set!_push_size' _ _ _
  have hsz' : s'.states.size = s2.states.size + 1 := by
    rw [hs'st, Builder.patchAt_size]; simp
  have hfr : ∀ u, u < s.states.size → s'.states[u]? = s.states[u]? := by
    intro u hu
    rw [hs'st, Builder.patchAt_getElem?, ifN (by omega), Array.getElem?_push, ifN (by omega),
      CI.1.frame u (by omega), hs1st]
  have hmidne : one.end.asUsize ≠ mid.asUsize := by omega
  rw [hlo] at hfrag
  have hrev' : s'.reverse = s.reverse := by
    rw [hs'def]; simp only []; rw [hrev4, hrev3, CI.1.reverse_eq, hs1]
  have hlm' : s'.lookMatcher = s.lookMatcher := by
    rw [hs'def]; simp only []; rw [hlm4, hlm3, CI.1.lookMatcher_eq, hs1]
  have hmatch : s'.states[mid.asUsize]? = some (Builder.State.match pid) := by
    rw [hs'st, Builder.patchAt_getElem?, ifN hmidne, Array.getElem?_push, ifP hmid]
  refine ⟨by rw [hs'def], hs'sp, by omega, hfr, hrev', hlm', by rw [← hpid]; exact hmatch, ?_, ?_⟩
  · have hmid_out : ¬ Builder.InRange s.states.size s2.states.size mid := by
      unfold Builder.InRange; omega
    have hagr : ∀ u, u < s2.states.size →
        s'.states[u]? = (Builder.patchAt s2.states one.end mid)[u]? := by
      intro u hu
      have hne : u ≠ s2.states.size := by omega
      simp only [hs'st, Builder.patchAt_getElem?, Array.getElem?_push, hne, ↓reduceIte]
    refine ⟨Nat.le_refl _, ⟨hstart.1, by have := hstart.2; show one.start.asUsize < s'.states.size; omega⟩, ?_, ?_⟩
    · intro u st hlo' hhi hst n hn
      by_cases hu : u < s2.states.size
      · have := hfrag.closed mid u hlo' hu st (by rw [← hagr u hu]; exact hst) n hn
        rcases this with h | h
        · left; unfold Builder.InRange at h; omega
        · left; rw [h]; constructor <;> omega
      · have hu' : u = mid.asUsize := by omega
        rw [hu', hmatch] at hst
        cases hst
        simp [Builder.State.succs] at hn
    · intro sts' hag pid0 a b
      have hag2 : ∀ u, s.states.size ≤ u → u < s2.states.size →
          sts'[u]? = (Builder.patchAt s2.states one.end mid)[u]? :=
        fun u h1 h2 => by rw [hag u h1 (by omega), hagr u h2]
      have hmst : sts'[mid.asUsize]? = some (Builder.State.match pid) := by
        rw [hag _ (by omega) (by omega)]; exact hmatch
      have hnm : ∀ u, s.states.size ≤ u → u < s2.states.size → ∀ p,
          sts'[u]? ≠ some (Builder.State.match p) := by
        intro u h1 h2 p hc
        rw [hag2 u h1 h2, Builder.patchAt_getElem?] at hc
        have h3' : s2.states[u]? = some (Builder.State.match p) := by
          split at hc
          · cases hq : s2.states[u]? with
            | none => simp [hq] at hc
            | some q =>
              simp only [hq, Option.map_some, Option.some.injEq] at hc
              rw [Builder.patchState_eq_match hc]
          · exact hc
        have h4' := hMF u p h3'
        rw [hs1st] at h4'
        have := (Array.getElem?_eq_some_iff.1 h4').1
        omega
      have hX : ∀ (u : StateID) (i : Nat) (v : StateID) (j : Nat), Builder.InRange s.states.size s2.states.size u →
          Builder.Step lm hay hs sts' (u, i) (v, j) →
          Builder.InRange s.states.size s2.states.size v ∨ v = mid := by
        intro u i v j hu hst
        obtain ⟨st, hst', hv⟩ := Builder.Step.succ hst
        rw [hag2 u.asUsize hu.1 hu.2] at hst'
        exact hfrag.closed mid u.asUsize hu.1 hu.2 st hst' v hv
      have hne : one.start ≠ mid := fun h => by
        have := hstart.2; rw [h] at this; omega
      constructor
      · rintro ⟨m', hp, hms⟩
        rcases Builder.path_in_range hmst _ hX hp (show Builder.InRange _ _ one.start from hstart) with
          hin | heq
        · exact absurd hms (hnm _ hin.1 hin.2 pid0)
        · have heq' : m' = mid := heq
          rw [heq'] at hms hp
          rw [hmst] at hms
          have hpp : pid = pid0 := by injection hms with h; injection h
          have hPT := Builder.path_to_stuck hmst (z := (mid, b)) rfl hne hp
          exact ⟨by rw [← hpp, hpid], (hfrag.sem mid sts' hmid_out hag2 a b).1 hPT⟩
      · rintro ⟨hp0, hm⟩
        have hPT := (hfrag.sem mid sts' hmid_out hag2 a b).2 hm
        exact ⟨mid, hPT.toPath, by rw [hmst, hp0, hpid]⟩
  · intro hsp
    have hsp1 : Builder.SparseSorted s1.states := by rw [hs1st]; exact hsp
    have hsp3 : Builder.SparseSorted s3.states := by
      rw [hs3st]; exact (CI.2 hsp1).push (fun ts h => by cases h)
    rw [hs'st]
    exact (Builder.SparseSorted.push (CI.2 hsp1) (fun ts h => by cases h)).patchAt _ _

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.Compiler.compilePattern_accepting' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Compiler.compilePattern_accepting

end P20_13r3

section P20_13s

namespace Builder

theorem Accepting.congr {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {sts : Array Builder.State}
    {r : ThompsonRef} {lo hi : Nat} {R R' : PatternID → Nat → Nat → Prop}
    (h : Builder.Accepting lm hay hs sts r lo hi R) (hR : ∀ pid a b, R pid a b ↔ R' pid a b) :
    Builder.Accepting lm hay hs sts r lo hi R' :=
  ⟨h.hi_le, h.start_mem, h.closed, fun sts' hag pid s e => (h.sem sts' hag pid s e).trans (hR pid s e)⟩

/-- The accepting invariant only reads its range: it holds in any array that has the same states there. -/
theorem Accepting.mono {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {sts sts2 : Array Builder.State}
    {r : ThompsonRef} {lo hi : Nat} {R : PatternID → Nat → Nat → Prop}
    (h : Builder.Accepting lm hay hs sts r lo hi R) (hle : hi ≤ sts2.size)
    (hag : ∀ u, lo ≤ u → u < hi → sts2[u]? = sts[u]?) :
    Builder.Accepting lm hay hs sts2 r lo hi R :=
  ⟨hle, h.start_mem, fun u st hlo hhi hst => h.closed u st hlo hhi (by rw [← hag u hlo hhi]; exact hst),
    fun sts' hag' pid s e => h.sem sts' (fun u h1 h2 => (hag' u h1 h2).trans (hag u h1 h2)) pid s e⟩

/-- Patching a `match` state changes nothing. -/
theorem patchAt_match {sts : Array Builder.State} {f t : StateID} {pid : PatternID}
    (h : sts[f.asUsize]? = some (Builder.State.match pid)) (u : Nat) :
    (patchAt sts f t)[u]? = sts[u]? := by
  rw [patchAt_getElem?]
  split
  · rename_i hf; rw [← hf, h]; simp [patchState]
  · rfl

theorem patchAt_union {sts : Array Builder.State} {f t : StateID} {alts : Array StateID}
    (h : sts[f.asUsize]? = some (Builder.State.union alts)) :
    (patchAt sts f t)[f.asUsize]? = some (Builder.State.union (alts.push t)) := by
  rw [patchAt_getElem?]; simp [h, patchState]

theorem patchAt_ne {sts : Array Builder.State} {f t : StateID} {u : Nat} (h : f.asUsize ≠ u) :
    (patchAt sts f t)[u]? = sts[u]? := by
  rw [patchAt_getElem?]; simp [h]

/-- A move out of a `union` state keeps the position and goes to one of its alternates. -/
theorem Step.of_union {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {sts : Array Builder.State}
    {u : StateID} {alts : Array StateID} {i : Nat} {y : StateID × Nat}
    (hu : sts[u.asUsize]? = some (Builder.State.union alts)) (h : Step lm hay hs sts (u, i) y) :
    y.2 = i ∧ y.1 ∈ alts.toList := by
  cases h <;> simp_all

/-- Registering a member in the union `un` and its end `en`: patch `un` to the member's start, then
the member's end (a `match` state, so nothing changes) to `en`. Only the union state changes. -/
theorem reg_states {X : Array Builder.State} {un en cs ce : StateID} {alts : Array StateID}
    {pid : PatternID} (hun : X[un.asUsize]? = some (Builder.State.union alts))
    (hend : X[ce.asUsize]? = some (Builder.State.match pid)) :
    (patchAt (patchAt X un cs) ce en).size = X.size ∧
    (patchAt (patchAt X un cs) ce en)[un.asUsize]? = some (Builder.State.union (alts.push cs)) ∧
    ∀ u, u ≠ un.asUsize → (patchAt (patchAt X un cs) ce en)[u]? = X[u]? := by
  have hne : un.asUsize ≠ ce.asUsize := by
    intro h; rw [← h, hun] at hend; cases hend
  have h1 : (patchAt X un cs)[ce.asUsize]? = some (Builder.State.match pid) := by
    rw [patchAt_ne hne]; exact hend
  refine ⟨by simp [patchAt_size], ?_, ?_⟩
  · rw [patchAt_match h1]; exact patchAt_union hun
  · intro u hu; rw [patchAt_match h1, patchAt_ne (Ne.symm hu)]

end Builder

/-- The invariant of `cAltIter`'s loop after `k` members are in the union `un` (ending at `en`): the
union's alternates are the members' starts, each member accepts `R i` in the states it pushed (none of
them the union), and the states from `s` on have edges inside. -/
def Compiler.AltInv (lm : LookMatcher) (hay : ByteArray) (hs : Nat)
    (R : Nat → PatternID → Nat → Nat → Prop) (s : Builder) (un en : StateID) (k : Nat)
    (st : Builder) : Prop :=
  st.reverse = false ∧ st.lookMatcher = s.lookMatcher ∧ s.states.size ≤ un.asUsize ∧
  s.states.size ≤ st.states.size ∧ (∀ u, u < s.states.size → st.states[u]? = s.states[u]?) ∧
  (Builder.SparseSorted s.states → Builder.SparseSorted st.states) ∧
  st.states[en.asUsize]? = some (Builder.State.empty .ZERO) ∧
  ∃ (alts : Array StateID) (ra : Nat → ThompsonRef) (lob hib : Nat → Nat),
    st.states[un.asUsize]? = some (Builder.State.union alts) ∧
    (∀ a ∈ alts.toList, ∃ i, i < k ∧ a = (ra i).start) ∧
    (∀ i, i < k → (ra i).start ∈ alts.toList) ∧
    (∀ i, i < k → Builder.Accepting lm hay hs st.states (ra i) (lob i) (hib i) (R i) ∧
      s.states.size ≤ lob i ∧ ∀ u, lob i ≤ u → u < hib i → u ≠ un.asUsize) ∧
    (∀ (u : Nat) (stu : Builder.State), s.states.size ≤ u → u < st.states.size →
      st.states[u]? = some stu → ∀ n ∈ stu.succs,
        (s.states.size ≤ n.asUsize ∧ n.asUsize < st.states.size) ∨ n.asUsize = 0)

/-- One more member joins the union: it was run from `st` to `st2`, accepts `R k` in what it pushed,
and ends at a `match` state; the union is patched to its start and its end to `en`. -/
theorem Compiler.AltInv.step {lm : LookMatcher} {hay : ByteArray} {hs : Nat}
    {R : Nat → PatternID → Nat → Nat → Prop} {s : Builder} {un en : StateID} {k : Nat}
    {st st2 st3 st4 : Builder} {c : ThompsonRef} {pid : PatternID}
    (hI : Compiler.AltInv lm hay hs R s un en k st)
    (hA : Builder.Accepting lm hay hs st2.states c st.states.size st2.states.size (R k))
    (hM : st2.states[c.end.asUsize]? = some (Builder.State.match pid))
    (hg : st.states.size ≤ st2.states.size)
    (hF : ∀ u, u < st.states.size → st2.states[u]? = st.states[u]?)
    (hV : st2.reverse = st.reverse) (hL : st2.lookMatcher = st.lookMatcher)
    (hP : Builder.SparseSorted st.states → Builder.SparseSorted st2.states)
    (hp3 : Builder.patch un c.start st2 = .ok (PUnit.unit, st3))
    (hp4 : Builder.patch c.end en st3 = .ok (PUnit.unit, st4)) :
    Compiler.AltInv lm hay hs R s un en (k + 1) st4 := by
  obtain ⟨hrev, hlm, hlo, hsz, hfr, hsp, hen, alts, ra, lob, hib, hun, hal1, hal2, hmem, hcl⟩ := hI
  obtain ⟨hs3, hr3, hl3⟩ := Builder.patch_meta hp3
  obtain ⟨hs4, hr4, hl4⟩ := Builder.patch_meta hp4
  have hunlt : un.asUsize < st.states.size := (Array.getElem?_eq_some_iff.1 hun).1
  have hun2 : st2.states[un.asUsize]? = some (Builder.State.union alts) := by
    rw [hF _ hunlt]; exact hun
  obtain ⟨hZ1, hZ2, hZ3⟩ := Builder.reg_states (en := en) (cs := c.start) hun2 hM
  have hY : st4.states = Builder.patchAt (Builder.patchAt st2.states un c.start) c.end en := by
    rw [hs4, hs3]
  rw [← hY] at hZ1 hZ2 hZ3
  have hsz4 : st4.states.size = st2.states.size := by rw [hZ1]
  have hne : en.asUsize ≠ un.asUsize := by
    intro h; rw [h, hun] at hen; cases hen
  have hsm := hA.start_mem
  refine ⟨by rw [hr4, hr3, hV, hrev], by rw [hl4, hl3, hL, hlm], hlo, by omega, ?_, ?_, ?_, ?_⟩
  · intro u hu
    rw [hZ3 u (by omega), hF u (by omega), hfr u hu]
  · intro hsp'
    rw [hs4, hs3]
    exact ((hP (hsp hsp')).patchAt _ _).patchAt _ _
  · rw [hZ3 _ hne, hF _ (by have := (Array.getElem?_eq_some_iff.1 hen).1; omega)]
    · exact hen
  · refine ⟨alts.push c.start, fun j => if j = k then c else ra j,
      fun j => if j = k then st.states.size else lob j,
      fun j => if j = k then st2.states.size else hib j, hZ2, ?_, ?_, ?_, ?_⟩
    · intro a ha
      rw [Array.toList_push, List.mem_append] at ha
      rcases ha with ha | ha
      · obtain ⟨i, hi, rfl⟩ := hal1 a ha
        exact ⟨i, by omega, by simp [show i ≠ k by omega]⟩
      · exact ⟨k, by omega, by simpa using ha⟩
    · intro i hi
      rw [Array.toList_push, List.mem_append]
      by_cases hik : i = k
      · subst hik; right; simp
      · left; simpa [hik] using hal2 i (by omega)
    · intro i hi
      by_cases hik : i = k
      · subst hik
        simp only [ite_true]
        refine ⟨hA.mono (by omega) (fun u h1 h2 => ?_), by omega, fun u h1 h2 => by omega⟩
        exact hZ3 u (by omega)
      · simp only [hik, ite_false]
        obtain ⟨hAi, hlob, hneu⟩ := hmem i (by omega)
        refine ⟨hAi.mono (by have := hAi.hi_le; omega) (fun u h1 h2 => ?_), hlob, hneu⟩
        rw [hZ3 u (hneu u h1 h2), hF u (Nat.lt_of_lt_of_le h2 hAi.hi_le)]
    · intro u stu h1 h2 h3 n hn
      by_cases hu : u = un.asUsize
      · subst hu
        rw [hZ2] at h3
        cases h3
        simp only [Builder.State.succs, Array.toList_push, List.mem_append] at hn
        rcases hn with hn | hn
        · rcases hcl _ _ hlo hunlt hun n hn with h | h
          · left; omega
          · right; exact h
        · left
          have := List.mem_singleton.1 hn
          subst this
          omega
      · by_cases hlt : u < st.states.size
        · rw [hZ3 u hu, hF u hlt] at h3
          rcases hcl u stu h1 hlt h3 n hn with h | h
          · left; omega
          · right; exact h
        · rw [hZ3 u hu] at h3
          rcases hA.closed u stu (by omega) (by omega) h3 n hn with h | h
          · left; omega
          · right; exact h

/-- The loop's invariant, read as a pattern fragment from the union. -/
theorem Compiler.AltInv.final {lm : LookMatcher} {hay : ByteArray} {hs : Nat}
    {R : Nat → PatternID → Nat → Nat → Prop} {s : Builder} {un en : StateID} {k : Nat}
    {st : Builder} (hI : Compiler.AltInv lm hay hs R s un en k st) :
    Builder.Accepting lm hay hs st.states ⟨un, en⟩ s.states.size st.states.size
      (fun pid a b => ∃ i, i < k ∧ R i pid a b) := by
  obtain ⟨hrev, hlm, hlo, hsz, hfr, hsp, hen, alts, ra, lob, hib, hun, hal1, hal2, hmem, hcl⟩ := hI
  have hunlt : un.asUsize < st.states.size := (Array.getElem?_eq_some_iff.1 hun).1
  refine ⟨Nat.le_refl _, ⟨hlo, hunlt⟩, ?_, ?_⟩
  · intro u stu h1 h2 h3 n hn
    exact hcl u stu h1 h2 h3 n hn
  · intro sts' hag pid s0 e
    have hu' : sts'[un.asUsize]? = some (Builder.State.union alts) := by
      rw [hag _ hlo hunlt]; exact hun
    have hagi : ∀ i, i < k → ∀ u, lob i ≤ u → u < hib i → sts'[u]? = st.states[u]? := by
      intro i hi u h1 h2
      exact hag u (Nat.le_trans (hmem i hi).2.1 h1) (Nat.lt_of_lt_of_le h2 (hmem i hi).1.hi_le)
    constructor
    · rintro ⟨m, hp, hm⟩
      cases hp with
      | refl => rw [hu'] at hm; cases hm
      | step _ y _ h1 h2 =>
        obtain ⟨hy2, hy1⟩ := Builder.Step.of_union hu' h1
        obtain ⟨i, hi, hyi⟩ := hal1 _ hy1
        refine ⟨i, hi, ?_⟩
        have hy : y = ((ra i).start, s0) := Prod.ext hyi hy2
        rw [hy] at h2
        exact ((hmem i hi).1.sem sts' (hagi i hi) pid s0 e).1 ⟨m, h2, hm⟩
    · rintro ⟨i, hi, hR⟩
      obtain ⟨m, hp, hm⟩ := ((hmem i hi).1.sem sts' (hagi i hi) pid s0 e).2 hR
      exact ⟨m, .step _ ((ra i).start, s0) _ (Builder.Step.union un alts _ s0 hu' (hal2 i hi)) hp, hm⟩

end P20_13s


/-- `cAltIter` over fragments that accept patterns: the union accepts what any member accepts. Each
member `it[i]` is run from a builder it only grows (`frame`), accepts `R i` (`Builder.Accepting`), and ends at a match state (so the patch of its `end` to the union's end changes nothing);
the members' states and the union's make the alternation's range. -/
theorem Compiler.cAltIter_accepting (lm : LookMatcher) (hay : ByteArray) (hs : Nat)
    (it : Array (BuilderM ThompsonRef)) (R : Nat → PatternID → Nat → Nat → Prop)
    (hit : ∀ (i : Nat) (m : BuilderM ThompsonRef) (a a' : Builder) (ra : ThompsonRef), it[i]? = some m →
      a.reverse = false → m a = .ok (ra, a') →
      Builder.Accepting lm hay hs a'.states ra a.states.size a'.states.size (R i) ∧
        (∃ pid, a'.states[ra.end.asUsize]? = some (Builder.State.match pid)) ∧
        a.states.size ≤ a'.states.size ∧ (∀ u, u < a.states.size → a'.states[u]? = a.states[u]?) ∧
        a'.reverse = a.reverse ∧ a'.lookMatcher = a.lookMatcher ∧
        (Builder.SparseSorted a.states → Builder.SparseSorted a'.states))
    {s s' : Builder} {r : ThompsonRef} (hrev : s.reverse = false)
    (h : Compiler.cAltIter it s = .ok (r, s')) :
    Builder.Accepting lm hay hs s'.states r s.states.size s'.states.size
      (fun pid a b => ∃ i, i < it.size ∧ R i pid a b) ∧
      s.states.size ≤ s'.states.size ∧ (∀ u, u < s.states.size → s'.states[u]? = s.states[u]?) ∧
      s'.reverse = s.reverse ∧ s'.lookMatcher = s.lookMatcher ∧
      (Builder.SparseSorted s.states → Builder.SparseSorted s'.states) := by
  unfold Compiler.cAltIter at h
  rcases h0 : it[0]? with _ | m0
  · rw [h0] at h
    simp only at h
    have hsz0 : it.size = 0 := by
      have := Array.getElem?_eq_none_iff.1 h0
      omega
    unfold Compiler.cFail at h
    rw [Compiler.bind_ok] at h
    obtain ⟨id, s1, h1, h2⟩ := h
    rw [Compiler.pure_ok] at h2
    obtain ⟨hr, hs'⟩ := h2
    subst hr; subst hs'
    rw [Builder.addFail_eq] at h1
    obtain ⟨hst, hid, hrev', hlm⟩ := Builder.addSpec_ok h1
    have hsz : s'.states.size = s.states.size + 1 := by simp [hst]
    have hget : s'.states[id.asUsize]? = some Builder.State.fail := by simp [hst, hid]
    refine ⟨⟨Nat.le_refl _, ⟨by show _ ≤ id.asUsize; omega, by show id.asUsize < _; omega⟩, ?_, ?_⟩,
      by omega, ?_, hrev', hlm, fun hsp => by rw [hst]; exact hsp.push (fun ts h => by cases h)⟩
    · intro u st hlo hhi hst' n hn
      have hu : u = id.asUsize := by omega
      subst hu
      rw [hget] at hst'
      cases hst'
      simp [Builder.State.succs] at hn
    · intro sts' hag pid s0 e
      have h1' : sts'[id.asUsize]? = some Builder.State.fail := by
        rw [hag _ (by omega) (by omega)]; exact hget
      constructor
      · rintro ⟨m, hp, hm⟩
        exfalso
        cases hp with
        | refl => rw [h1'] at hm; cases hm
        | step _ y _ hy _ =>
          obtain ⟨st, hst', hv⟩ := hy.succ
          rw [h1'] at hst'
          cases hst'
          simp [Builder.State.succs] at hv
      · rintro ⟨i, hi, -⟩; omega
    · intro u hu; simp [hst, Array.getElem?_push, show u ≠ s.states.size by omega]
  · rw [h0] at h
    simp only at h
    rw [Compiler.bind_ok] at h
    obtain ⟨first, s1, hf, h⟩ := h
    have hi0 : 0 < it.size := (Array.getElem?_eq_some_iff.1 h0).1
    obtain ⟨A0, M0, G0, F0, V0, L0, P0⟩ := hit 0 m0 s s1 first h0 hrev hf
    have hrev1 : s1.reverse = false := by rw [V0]; exact hrev
    rcases h1 : it[1]? with _ | m1
    · rw [h1] at h
      simp only at h
      rw [Compiler.pure_ok] at h
      obtain ⟨hr, hs'⟩ := h
      subst hr; subst hs'
      have hsz1 : it.size = 1 := by
        have := Array.getElem?_eq_none_iff.1 h1
        omega
      refine ⟨A0.congr (fun pid a b => ?_), G0, F0, V0, L0, P0⟩
      constructor
      · intro hm; exact ⟨0, hi0, hm⟩
      · rintro ⟨i, hi, hm⟩
        have : i = 0 := by omega
        subst this
        exact hm
    · rw [h1] at h
      simp only at h
      rw [Compiler.bind_ok] at h
      obtain ⟨second, s2, hs2, h⟩ := h
      rw [Compiler.bind_ok] at h
      obtain ⟨un, s3, hu, h⟩ := h
      rw [Compiler.bind_ok] at h
      obtain ⟨en, s4, he, h⟩ := h
      rw [Compiler.bind_ok] at h
      obtain ⟨_, s5, hp1, h⟩ := h
      rw [Compiler.bind_ok] at h
      obtain ⟨_, s6, hp2, h⟩ := h
      rw [Compiler.bind_ok] at h
      obtain ⟨_, s7, hp3, h⟩ := h
      rw [Compiler.bind_ok] at h
      obtain ⟨_, s8, hp4, h⟩ := h
      rw [Compiler.bind_ok] at h
      obtain ⟨_, s9, hloop, h⟩ := h
      rw [Compiler.pure_ok] at h
      obtain ⟨hr, hs'⟩ := h
      subst hr; subst hs'
      have hi1 : 1 < it.size := (Array.getElem?_eq_some_iff.1 h1).1
      obtain ⟨A1, M1, G1, F1, V1, L1, P1⟩ := hit 1 m1 s1 s2 second h1 hrev1 hs2
      have hrev2 : s2.reverse = false := by rw [V1]; exact hrev1
      rw [Builder.addUnion_eq] at hu
      obtain ⟨hst3, hid3, hrev3, hlm3⟩ := Builder.addSpec_ok hu
      rw [Builder.addEmpty_eq] at he
      obtain ⟨hst4, hid4, hrev4, hlm4⟩ := Builder.addSpec_ok he
      obtain ⟨hs5, hr5, hl5⟩ := Builder.patch_meta hp1
      obtain ⟨hs6, hr6, hl6⟩ := Builder.patch_meta hp2
      obtain ⟨hs7, hr7, hl7⟩ := Builder.patch_meta hp3
      obtain ⟨hs8, hr8, hl8⟩ := Builder.patch_meta hp4
      obtain ⟨pid0, hM0⟩ := M0
      obtain ⟨pid1, hM1⟩ := M1
      have hsz3 : s3.states.size = s2.states.size + 1 := by simp [hst3]
      have hsz4 : s4.states.size = s2.states.size + 2 := by simp [hst4, hsz3]
      have hZu : s4.states[un.asUsize]? = some (Builder.State.union #[]) := by
        rw [hid3]
        simp [hst4, hst3, Array.getElem?_push]
      have hZe : s4.states[en.asUsize]? = some (Builder.State.empty .ZERO) := by
        rw [hid4, hst4, Array.getElem?_push_size]
      have hag4 : ∀ i, i < s2.states.size → s4.states[i]? = s2.states[i]? := by
        intro i hi
        simp [hst4, hst3, Array.getElem?_push, show i ≠ s2.states.size by omega]
        intro h; omega
      have hag41 : ∀ i, i < s1.states.size → s4.states[i]? = s1.states[i]? :=
        fun i hi => (hag4 i (by omega)).trans (F1 i hi)
      have hfe : first.end.asUsize < s1.states.size := (Array.getElem?_eq_some_iff.1 hM0).1
      have hse : second.end.asUsize < s2.states.size := (Array.getElem?_eq_some_iff.1 hM1).1
      have hM0' : s4.states[first.end.asUsize]? = some (Builder.State.match pid0) := by
        rw [hag41 _ hfe]; exact hM0
      have hM1' : s4.states[second.end.asUsize]? = some (Builder.State.match pid1) := by
        rw [hag4 _ hse]; exact hM1
      have hunv : un.asUsize = s2.states.size := hid3
      have henv : en.asUsize = s2.states.size + 1 := by rw [hid4, hsz3]
      have hS6 : s6.states = Builder.patchAt (Builder.patchAt s4.states un first.start) first.end en := by
        rw [hs6, hs5]
      obtain ⟨Z1, Z2, Z3⟩ := Builder.reg_states (en := en) (cs := first.start) hZu hM0'
      rw [← hS6] at Z1 Z2 Z3
      have hM1'' : s6.states[second.end.asUsize]? = some (Builder.State.match pid1) := by
        rw [Z3 _ (by omega)]; exact hM1'
      have hS8 : s8.states = Builder.patchAt (Builder.patchAt s6.states un second.start) second.end en := by
        rw [hs8, hs7]
      obtain ⟨Y1, Y2, Y3⟩ := Builder.reg_states (en := en) (cs := second.start) Z2 hM1''
      rw [← hS8] at Y1 Y2 Y3
      have hsz8 : s8.states.size = s2.states.size + 2 := by rw [Y1, Z1, hsz4]
      have hag8 : ∀ i, i ≠ un.asUsize → i < s2.states.size → s8.states[i]? = s2.states[i]? :=
        fun i hi1 hi2 => by rw [Y3 i hi1, Z3 i hi1, hag4 i hi2]
      have hbase : Compiler.AltInv lm hay hs R s un en 2 s8 := by
        have hrs8 : s8.reverse = s.reverse := by
          rw [hr8, hr7, hr6, hr5, hrev4, hrev3, V1, V0]
        have hsm0 := A0.start_mem
        have hsm1 := A1.start_mem
        refine ⟨by rw [hrs8]; exact hrev, ?_, by omega, by omega, ?_, ?_, ?_, ?_⟩
        · rw [hl8, hl7, hl6, hl5, hlm4, hlm3, L1, L0]
        · intro u hu
          rw [hag8 u (by omega) (by omega), F1 u (by omega), F0 u hu]
        · intro hsp
          rw [hS8, hS6, hst4, hst3]
          exact ((((((P1 (P0 hsp)).push (fun ts h => by cases h)).push
            (fun ts h => by cases h)).patchAt _ _).patchAt _ _).patchAt _ _).patchAt _ _
        · rw [Y3 _ (by omega), Z3 _ (by omega)]
          exact hZe
        · refine ⟨((#[] : Array StateID).push first.start).push second.start,
            fun i => if i = 0 then first else second,
            fun i => if i = 0 then s.states.size else s1.states.size,
            fun i => if i = 0 then s1.states.size else s2.states.size, Y2, ?_, ?_, ?_, ?_⟩
          · intro a ha
            simp only [Array.toList_push, List.nil_append, List.mem_append,
              List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl
            · exact ⟨0, by omega, by simp⟩
            · exact ⟨1, by omega, by simp⟩
          · intro i hi
            rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp
          · intro i hi
            rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
            · simp only [ite_true]
              refine ⟨A0.mono (by omega) (fun u h1 h2 => ?_), Nat.le_refl _, fun u h1 h2 => by omega⟩
              rw [hag8 u (by omega) (by omega), F1 u h2]
            · simp only [show (1 : Nat) ≠ 0 by omega, ite_false]
              refine ⟨A1.mono (by omega) (fun u h1 h2 => ?_), by omega, fun u h1 h2 => by omega⟩
              rw [hag8 u (by omega) h2]
          · intro u stu h1 h2 h3 n hn
            by_cases hu : u = un.asUsize
            · subst hu
              rw [Y2] at h3
              cases h3
              simp only [Builder.State.succs, Array.toList_push, List.nil_append,
                List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hn
              rcases hn with rfl | rfl
              · left; omega
              · left; omega
            · by_cases hu2 : u = en.asUsize
              · subst hu2
                rw [Y3 _ hu, Z3 _ hu, hZe] at h3
                cases h3
                simp only [Builder.State.succs, List.mem_singleton] at hn
                subst hn
                right; rfl
              · have hlt : u < s2.states.size := by omega
                rw [hag8 u hu hlt] at h3
                by_cases hl1 : u < s1.states.size
                · rw [F1 u hl1] at h3
                  rcases A0.closed u stu h1 hl1 h3 n hn with h | h
                  · left; omega
                  · right; exact h
                · rcases A1.closed u stu (by omega) hlt h3 n hn with h | h
                  · left; omega
                  · right; exact h
      have hit2 : 2 ≤ it.size := by omega
      rw [Subarray.forIn_eq_forIn_toList, Compiler.toSubarray_two it hit2] at hloop
      have hfin := Builder.forIn_list_ok
        (fun (m : BuilderM ThompsonRef) (_ : PUnit) => (do
          let compiled ← m
          Builder.patch un compiled.start
          Builder.patch compiled.end en
          pure (ForInStep.yield PUnit.unit) : BuilderM (ForInStep PUnit)))
        (fun i _ st => Compiler.AltInv lm hay hs R s un en (2 + i) st) (it.toList.drop 2) ?_
        (it.toList.drop 2) 0 PUnit.unit s8 _ s'
        (fun j => by simp) (by simpa using hbase) hloop
      · have hlen : 2 + (0 + (it.toList.drop 2).length) = it.size := by simp; omega
        rw [hlen] at hfin
        obtain ⟨hrevF, hlmF, -, hszF, hfrF, -, -⟩ := id hfin
        refine ⟨Compiler.AltInv.final hfin, hszF, hfrF, hrevF.trans hrev.symm, hlmF, ?_⟩
        exact hfin.2.2.2.2.2.1
      · intro i m b st hmem hP r st' hf
        have hmem' : it[2 + i]? = some m := by
          rw [List.getElem?_drop] at hmem
          simpa using hmem
        rw [Compiler.bind_ok] at hf
        obtain ⟨c, st2, hc, hf⟩ := hf
        rw [Compiler.bind_ok] at hf
        obtain ⟨_, st3, hq1, hf⟩ := hf
        rw [Compiler.bind_ok] at hf
        obtain ⟨_, st4, hq2, hf⟩ := hf
        rw [Compiler.pure_ok] at hf
        obtain ⟨hr, hst'⟩ := hf
        subst hst'
        obtain ⟨A, M, G, F, V, L, P⟩ := hit (2 + i) m st st2 c hmem' hP.1 hc
        obtain ⟨pid, hMp⟩ := M
        exact ⟨PUnit.unit, hr, Compiler.AltInv.step hP A hMp G F V L P hq1 hq2⟩

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.Compiler.cAltIter_accepting' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Compiler.cAltIter_accepting


-- ===== P20.13t2: the goto-chain invariant, fragment lemmas =====

section P20_13t2_1
namespace Compiler

/-- One state pushed: a fragment of one state. -/
theorem goto_push1 {s s' : Builder} {st : Builder.State} {id : StateID}
    (hst : s'.states = s.states.push st) (hid : id.asUsize = s.states.size) :
    Builder.GotoFrag s'.states ⟨id, id⟩ s.states.size s'.states.size := by
  apply Builder.GotoFrag.of_shape
  intro u h1 h2 hne
  exfalso
  have : s'.states.size = s.states.size + 1 := by simp [hst]
  exact hne (by simp only; omega)

theorem cEmpty_goto {s s' : Builder} {r : ThompsonRef} (h : cEmpty s = .ok (r, s')) :
    Builder.GotoFrag s'.states r s.states.size s'.states.size := by
  unfold cEmpty at h
  rw [bind_ok] at h
  obtain ⟨id, s1, h1, h2⟩ := h
  rw [pure_ok] at h2
  obtain ⟨hr, hs'⟩ := h2
  subst hr; subst hs'
  rw [Builder.addEmpty_eq] at h1
  obtain ⟨hst, hid, -, -⟩ := Builder.addSpec_ok h1
  exact goto_push1 hst hid

theorem cFail_goto {s s' : Builder} {r : ThompsonRef} (h : cFail s = .ok (r, s')) :
    Builder.GotoFrag s'.states r s.states.size s'.states.size := by
  unfold cFail at h
  rw [bind_ok] at h
  obtain ⟨id, s1, h1, h2⟩ := h
  rw [pure_ok] at h2
  obtain ⟨hr, hs'⟩ := h2
  subst hr; subst hs'
  rw [Builder.addFail_eq] at h1
  obtain ⟨hst, hid, -, -⟩ := Builder.addSpec_ok h1
  exact goto_push1 hst hid

theorem cRange_goto (start «end» : UInt8) {s s' : Builder} {r : ThompsonRef}
    (h : cRange start «end» s = .ok (r, s')) :
    Builder.GotoFrag s'.states r s.states.size s'.states.size := by
  unfold cRange at h
  rw [bind_ok] at h
  obtain ⟨id, s1, h1, h2⟩ := h
  rw [pure_ok] at h2
  obtain ⟨hr, hs'⟩ := h2
  subst hr; subst hs'
  rw [Builder.addRange_eq] at h1
  obtain ⟨hst, hid, -, -⟩ := Builder.addSpec_ok h1
  exact goto_push1 hst hid

theorem cLook_goto (look : Look) {s s' : Builder} {r : ThompsonRef} (hrev : s.reverse = false)
    (h : cLook look s = .ok (r, s')) :
    Builder.GotoFrag s'.states r s.states.size s'.states.size := by
  unfold cLook at h
  rw [bind_ok] at h
  obtain ⟨b, s0, hb, h⟩ := h
  rw [isReverse_run] at hb
  injection hb with hb
  injection hb with hb1 hb2
  simp only [Builder.getReverse, hrev] at hb1
  subst hb1; subst hb2
  simp only [Bool.false_eq_true, ite_false] at h
  rw [bind_ok] at h
  obtain ⟨id, s1, h1, h2⟩ := h
  rw [pure_ok] at h2
  obtain ⟨hr, hs'⟩ := h2
  subst hr; subst hs'
  rw [Builder.addLook_eq] at h1
  obtain ⟨hst, hid, -, -⟩ := Builder.addSpec_ok h1
  exact goto_push1 hst hid

theorem cByteClass_goto (cls : ClassBytes) {s s' : Builder} {r : ThompsonRef}
    (h : cByteClass cls s = .ok (r, s')) :
    Builder.GotoFrag s'.states r s.states.size s'.states.size := by
  unfold cByteClass at h
  rw [bind_ok] at h
  obtain ⟨id0, s1, h1, h⟩ := h
  rw [bind_ok] at h
  obtain ⟨id1, s2, h2, h3⟩ := h
  rw [pure_ok] at h3
  obtain ⟨hr, hs'⟩ := h3
  subst hr; subst hs'
  rw [Builder.addEmpty_eq] at h1
  rw [Builder.addSparse_eq] at h2
  obtain ⟨hst1, hid0, -, -⟩ := Builder.addSpec_ok h1
  obtain ⟨hst2, hid1, -, -⟩ := Builder.addSpec_ok h2
  have hsz1 : s1.states.size = s.states.size + 1 := by simp [hst1]
  apply Builder.GotoFrag.of_shape
  intro u h1' h2' hne
  have hsz2 : s'.states.size = s.states.size + 2 := by simp [hst2, hsz1]
  have hu : u = s.states.size + 1 := by simp only at hne; omega
  subst hu
  have : s'.states[s.states.size + 1]? = some (Builder.State.sparse
      (cls.ranges.map fun r => { start := r.start, «end» := r.end, next := id0 })) := by
    rw [hst2, ← hsz1, Array.getElem?_push_size]
  simp [this, Builder.State.goto]

end Compiler
end P20_13t2_1


section P20_13t2_2
namespace Compiler

theorem cConcat_goto (n : Nat) (it : Nat → BuilderM ThompsonRef)
    (hit : ∀ (i : Nat) (_ : i < n) (a a' : Builder) (ra : ThompsonRef), a.reverse = false →
      it i a = .ok (ra, a') → Builder.Skel a a' ra ∧
        Builder.GotoFrag a'.states ra a.states.size a'.states.size)
    {s s' : Builder} {r : ThompsonRef} (hrev : s.reverse = false)
    (h : cConcat n it s = .ok (r, s')) :
    Builder.GotoFrag s'.states r s.states.size s'.states.size := by
  unfold cConcat at h
  by_cases hn0 : n = 0
  · subst hn0
    simp only [beq_self_eq_true, ite_true] at h
    exact cEmpty_goto h
  · simp only [beq_iff_eq, hn0, ite_false] at h
    rw [bind_ok] at h
    obtain ⟨b, s0, hb, h⟩ := h
    rw [isReverse_run] at hb
    injection hb with hb
    injection hb with hb1 hb2
    simp only [Builder.getReverse, hrev] at hb1
    subst hb1; subst hb2
    simp only [Bool.false_eq_true, ite_false] at h
    rw [bind_ok] at h
    obtain ⟨first, s1, hf, h⟩ := h
    rw [bind_ok] at h
    obtain ⟨e, s2, hloop, hfin⟩ := h
    rw [pure_ok] at hfin
    obtain ⟨hr, hs'⟩ := hfin
    subst hr; subst hs'
    have hc0 := hit 0 (by omega) s s1 first hrev hf
    have hrev1 : s1.reverse = false := by rw [hc0.1.reverse_eq]; exact hrev
    rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hloop
    simp only [Std.Legacy.Range.size] at hloop
    rw [show (n - 1 + 1 - 1) / 1 = n - 1 by omega] at hloop
    let P : Nat → StateID → Builder → Prop := fun i e st =>
      Builder.GotoFrag st.states ⟨first.start, e⟩ s.states.size st.states.size ∧
        Builder.InRange s.states.size st.states.size e ∧ (∀ ts, st.states[e.asUsize]? ≠ some (.sparse ts)) ∧
        s.states.size ≤ st.states.size ∧ st.reverse = false
    suffices hP : P (1 + (n - 1)) e s' by exact hP.1
    refine forIn_range'_ok _ P n ?_ (n - 1) 1 first.end s1 e s' (by omega) ?_ hloop
    · intro i e0 st hi ⟨hG, hE, hNS, hGr, hrv⟩ r st' hbody
      rw [bind_ok] at hbody
      obtain ⟨c, st2, hc, hbody⟩ := hbody
      rw [bind_ok] at hbody
      obtain ⟨u, st3, hp, hpure⟩ := hbody
      rw [pure_ok] at hpure
      obtain ⟨hr, hst'⟩ := hpure
      subst hr; subst hst'
      obtain ⟨hC2, hG2⟩ := hit i hi st st2 c hrv hc
      have hns : ∀ ts, st2.states[e0.asUsize]? ≠ some (.sparse ts) := by
        intro ts hcon
        rw [hC2.frame e0.asUsize hE.2] at hcon
        exact hNS ts hcon
      obtain ⟨hp1, hp2, hp3⟩ := Builder.patch_ok hns hp
      refine ⟨c.end, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hp1]
        have := Builder.GotoFrag.append (A := st.states) (B := st2.states) (r1 := ⟨first.start, e0⟩)
          (r2 := c) (lo := s.states.size) (m := st.states.size) (hi := st2.states.size) hG hG2 hGr hE
          hC2.end_mem hC2.start_mem hC2.closed (fun u _ hu => hC2.frame u hu)
        simpa [Builder.patchAt_size] using this
      · rw [hp1, Builder.patchAt_size]
        have h1 := hC2.end_mem
        exact ⟨by have := h1.1; omega, h1.2⟩
      · intro ts hcon
        rw [hp1, Builder.patchAt_getElem?] at hcon
        have hne : e0.asUsize ≠ c.end.asUsize := by have := hC2.end_mem.1; have := hE.2; omega
        simp only [hne, ite_false] at hcon
        exact hC2.end_not_sparse ts hcon
      · rw [hp1, Builder.patchAt_size]; have := hC2.grows; omega
      · rw [hp2, hC2.reverse_eq]; exact hrv
    · exact ⟨by simpa using hc0.2, hc0.1.end_mem, hc0.1.end_not_sparse, hc0.1.grows, hrev1⟩

end Compiler
end P20_13t2_2


section P20_13t2_3
namespace Compiler

theorem zeroOrOne_goto_core (comp : Compiler) (expr : Hir)
    (hit : ∀ (a a' : Builder) (ra : ThompsonRef), a.reverse = false → comp.c expr a = .ok (ra, a') →
      Builder.Skel a a' ra ∧ Builder.GotoFrag a'.states ra a.states.size a'.states.size)
    (mk : BuilderM StateID)
    (hmk : ∀ (s : Builder) (id : StateID) (s1 : Builder), mk s = .ok (id, s1) →
      (s1.states = s.states.push (.union #[]) ∨ s1.states = s.states.push (.unionReverse #[])) ∧
      id.asUsize = s.states.size ∧ s1.reverse = s.reverse ∧ s1.lookMatcher = s.lookMatcher)
    {s s' : Builder} {r : ThompsonRef} (hrev : s.reverse = false)
    (h : (do
        let union ← mk
        let compiled ← comp.c expr
        let empty ← Builder.addEmpty
        Builder.patch union compiled.start
        Builder.patch union empty
        Builder.patch compiled.end empty
        pure ({ start := union, «end» := empty } : ThompsonRef) : BuilderM ThompsonRef) s = .ok (r, s')) :
    Builder.GotoFrag s'.states r s.states.size s'.states.size := by
  rw [bind_ok] at h
  obtain ⟨un, s1, h1, h⟩ := h
  rw [bind_ok] at h
  obtain ⟨cr, s2, h2, h⟩ := h
  rw [bind_ok] at h
  obtain ⟨em, s3, h3, h⟩ := h
  rw [bind_ok] at h
  obtain ⟨_, s4, hp1, h⟩ := h
  rw [bind_ok] at h
  obtain ⟨_, s5, hp2, h⟩ := h
  rw [bind_ok] at h
  obtain ⟨_, s6, hp3, h⟩ := h
  rw [pure_ok] at h
  obtain ⟨hr, hs'⟩ := h
  subst hr; subst hs'
  obtain ⟨hU, hun, hrev1, hlm1⟩ := hmk s un s1 h1
  have hs1 : s1.states.size = s.states.size + 1 := by rcases hU with hU | hU <;> simp [hU]
  obtain ⟨hC, hG⟩ := hit s1 s2 cr (by rw [hrev1]; exact hrev) h2
  rw [Builder.addEmpty_eq] at h3
  obtain ⟨hst3, hem, -, -⟩ := Builder.addSpec_ok h3
  obtain ⟨hs4, -, -⟩ := Builder.patch_meta hp1
  obtain ⟨hs5, -, -⟩ := Builder.patch_meta hp2
  obtain ⟨hs6, -, -⟩ := Builder.patch_meta hp3
  have hF : s'.states = Builder.patchAt (Builder.patchAt (Builder.patchAt s3.states un cr.start) un em)
      cr.end em := by rw [hs6, hs5, hs4]
  have hsz3 : s3.states.size = s2.states.size + 1 := by simp [hst3]
  have hszF : s'.states.size = s3.states.size := by rw [hF]; simp [Builder.patchAt_size]
  have hce := hC.end_mem
  have hg12 := hC.grows
  unfold Builder.InRange at hce
  have hneU : un.asUsize ≠ cr.end.asUsize := by omega
  have hneE : em.asUsize ≠ cr.end.asUsize := by omega
  have hneUE : un.asUsize ≠ em.asUsize := by omega
  -- the union state
  have hU3 : Builder.UnionN s3.states un.asUsize 0 := by
    have e1 : s3.states[un.asUsize]? = s1.states[un.asUsize]? := by
      rw [hst3]
      simp only [Array.getElem?_push, show un.asUsize ≠ s2.states.size by omega, ite_false]
      exact hC.frame _ (by omega)
    rcases hU with hU | hU
    · exact (Builder.UnionN.of_union (W := s1.states) (u := un.asUsize) (alts := #[])
        (by rw [hU, hun]; simp)).congr e1
    · exact (Builder.UnionN.of_unionReverse (W := s1.states) (u := un.asUsize) (alts := #[])
        (by rw [hU, hun]; simp)).congr e1
  have hUF : Builder.UnionN s'.states un.asUsize 2 := by
    rw [hF]
    exact (((hU3.patch_self cr.start).patch_self em).patch_ne (Ne.symm hneU) em)
  have hEm : s'.states[em.asUsize]? = some (.empty .ZERO) := by
    rw [hF]
    simp only [Builder.patchAt_getElem?, show ¬ (un.asUsize = em.asUsize) from hneUE,
      show ¬ (cr.end.asUsize = em.asUsize) from fun h => hneE h.symm, ite_false]
    rw [hst3, hem, Array.getElem?_push_size]
  intro t ht
  show Builder.GotoEndsIn (Builder.patchAt s'.states em t) s.states.size s'.states.size
  intro x hx
  have hxlo := hx.1
  have hxhi := hx.2
  rw [hszF, hsz3] at hxhi
  -- the end state
  have hEmReach : Builder.InRange s.states.size s'.states.size em →
      Builder.GotoReach (Builder.patchAt s'.states em t) s.states.size s'.states.size em := by
    intro hin
    refine Builder.GotoReach.ofLeave (y := t) hin ?_ ?_
    · unfold Builder.gotoAt
      rw [Builder.patchAt_getElem?, Builder.ifPos rfl, hEm]
      rfl
    · exact fun h' => ht h'
  by_cases hxu : x.asUsize = s.states.size
  · refine Builder.GotoReach.ofNone hx ?_
    unfold Builder.gotoAt
    have := (hUF.patch_ne (f := em) (by omega) t).goto_none (by omega)
    rw [hxu, ← hun]
    exact this
  by_cases hxe : x.asUsize = s2.states.size
  · have : x.asUsize = em.asUsize := by omega
    have hxem : x = em := Builder.StateID.ext_asUsize' this
    subst hxem
    exact hEmReach hx
  · refine Builder.GotoEndsIn.liftX (W' := Builder.patchAt s2.states cr.end em) (a := s1.states.size)
      (b := s2.states.size) (X := em) ⟨by omega, by rw [hszF]; omega⟩ (hG em (by unfold Builder.InRange; omega))
      ?_ ?_ hEmReach x ⟨by omega, by omega⟩
    · intro u hu1 hu2
      rw [hF, hst3]
      simp only [Builder.patchAt_getElem?, show ¬ (em.asUsize = u) from by omega,
        show ¬ (un.asUsize = u) from by omega, Array.getElem?_push,
        show u ≠ s2.states.size by omega, ite_false]
    · intro u hu1 hu2 st hst n hn
      have e : (Builder.patchAt s'.states em t)[u]? = (Builder.patchAt s2.states cr.end em)[u]? := by
        rw [hF, hst3]
        simp only [Builder.patchAt_getElem?, show ¬ (em.asUsize = u) from by omega,
          show ¬ (un.asUsize = u) from by omega, Array.getElem?_push,
          show u ≠ s2.states.size by omega, ite_false]
      rw [e] at hst
      rcases hC.closed em u hu1 hu2 st hst n hn with h | h
      · exact Or.inl h
      · exact Or.inr h


theorem cZeroOrOne_goto (comp : Compiler) (expr : Hir) (greedy : Bool)
    (hit : ∀ (a a' : Builder) (ra : ThompsonRef), a.reverse = false → comp.c expr a = .ok (ra, a') →
      Builder.Skel a a' ra ∧ Builder.GotoFrag a'.states ra a.states.size a'.states.size)
    {s s' : Builder} {r : ThompsonRef} (hrev : s.reverse = false)
    (h : comp.cZeroOrOne expr greedy s = .ok (r, s')) :
    Builder.GotoFrag s'.states r s.states.size s'.states.size := by
  unfold Compiler.cZeroOrOne at h
  cases greedy
  · simp only [Bool.false_eq_true, ite_false] at h
    refine zeroOrOne_goto_core comp expr hit (Builder.addUnionReverse #[]) ?_ hrev h
    intro s0 id s1 hm
    rw [Builder.addUnionReverse_eq] at hm
    obtain ⟨h1, h2, h3, h4⟩ := Builder.addSpec_ok hm
    exact ⟨Or.inr h1, h2, h3, h4⟩
  · simp only [ite_true] at h
    refine zeroOrOne_goto_core comp expr hit (Builder.addUnion #[]) ?_ hrev h
    intro s0 id s1 hm
    rw [Builder.addUnion_eq] at hm
    obtain ⟨h1, h2, h3, h4⟩ := Builder.addSpec_ok hm
    exact ⟨Or.inl h1, h2, h3, h4⟩

end Compiler
end P20_13t2_3


section P20_13t2_4
namespace Compiler

theorem atLeastLoop_goto_core (comp : Compiler) (expr : Hir)
    (hit : ∀ (a a' : Builder) (ra : ThompsonRef), a.reverse = false → comp.c expr a = .ok (ra, a') →
      Builder.Skel a a' ra ∧ Builder.GotoFrag a'.states ra a.states.size a'.states.size)
    (mk : BuilderM StateID)
    (hmk : ∀ (s : Builder) (id : StateID) (s1 : Builder), mk s = .ok (id, s1) →
      (s1.states = s.states.push (.union #[]) ∨ s1.states = s.states.push (.unionReverse #[])) ∧
      id.asUsize = s.states.size ∧ s1.reverse = s.reverse ∧ s1.lookMatcher = s.lookMatcher)
    {s s' : Builder} {r : ThompsonRef} (hrev : s.reverse = false)
    (h : (do
        let union ← mk
        let compiled ← comp.c expr
        Builder.patch union compiled.start
        Builder.patch compiled.end union
        pure ({ start := union, «end» := union } : ThompsonRef) : BuilderM ThompsonRef) s = .ok (r, s')) :
    Builder.GotoFrag s'.states r s.states.size s'.states.size := by
  rw [bind_ok] at h
  obtain ⟨un, s1, h1, h⟩ := h
  rw [bind_ok] at h
  obtain ⟨cr, s2, h2, h⟩ := h
  rw [bind_ok] at h
  obtain ⟨_, s3, hp1, h⟩ := h
  rw [bind_ok] at h
  obtain ⟨_, s4, hp2, h⟩ := h
  rw [pure_ok] at h
  obtain ⟨hr, hs'⟩ := h
  subst hr; subst hs'
  obtain ⟨hU, hun, hrev1, hlm1⟩ := hmk s un s1 h1
  have hs1 : s1.states.size = s.states.size + 1 := by rcases hU with hU | hU <;> simp [hU]
  obtain ⟨hC, hG⟩ := hit s1 s2 cr (by rw [hrev1]; exact hrev) h2
  obtain ⟨hs3, -, -⟩ := Builder.patch_meta hp1
  obtain ⟨hs4, -, -⟩ := Builder.patch_meta hp2
  have hF : s'.states = Builder.patchAt (Builder.patchAt s2.states un cr.start) cr.end un := by
    rw [hs4, hs3]
  have hszF : s'.states.size = s2.states.size := by rw [hF]; simp [Builder.patchAt_size]
  have hce := hC.end_mem
  have hg12 := hC.grows
  unfold Builder.InRange at hce
  have hU2 : Builder.UnionN s2.states un.asUsize 0 := by
    have e1 : s2.states[un.asUsize]? = s1.states[un.asUsize]? := hC.frame _ (by omega)
    rcases hU with hU | hU
    · exact (Builder.UnionN.of_union (W := s1.states) (u := un.asUsize) (alts := #[])
        (by rw [hU, hun]; simp)).congr e1
    · exact (Builder.UnionN.of_unionReverse (W := s1.states) (u := un.asUsize) (alts := #[])
        (by rw [hU, hun]; simp)).congr e1
  have hUF : Builder.UnionN s'.states un.asUsize 1 := by
    rw [hF]
    exact (hU2.patch_self cr.start).patch_ne (by omega) un
  intro t ht
  show Builder.GotoEndsIn (Builder.patchAt s'.states un t) s.states.size s'.states.size
  have hUW : Builder.UnionN (Builder.patchAt s'.states un t) un.asUsize 2 := hUF.patch_self t
  intro x hx
  by_cases hxu : x.asUsize = s.states.size
  · refine Builder.GotoReach.ofNone hx ?_
    unfold Builder.gotoAt
    rw [hxu, ← hun]
    exact hUW.goto_none (by omega)
  · have hUr : Builder.InRange s.states.size s'.states.size un := by
      unfold Builder.InRange; omega
    refine Builder.body_reach (X := un) hC hG (by unfold Builder.InRange; omega) ?_
      ⟨by omega, by omega⟩ (fun _ => Builder.GotoReach.ofNone hUr (by unfold Builder.gotoAt; exact hUW.goto_none (by omega))) x
      ⟨by have := hx.1; omega, by have := hx.2; rw [hszF] at this; exact this⟩
    intro u hu1 hu2
    rw [hF]
    simp only [Builder.patchAt_getElem?, show ¬ (un.asUsize = u) from by omega, ite_false]

end Compiler
end P20_13t2_4


section P20_13t2_5
namespace Compiler

theorem atLeastPlus_goto_core (comp : Compiler) (expr : Hir)
    (hit : ∀ (a a' : Builder) (ra : ThompsonRef), a.reverse = false → comp.c expr a = .ok (ra, a') →
      Builder.Skel a a' ra ∧ Builder.GotoFrag a'.states ra a.states.size a'.states.size)
    (mk : BuilderM StateID)
    (hmk : ∀ (s : Builder) (id : StateID) (s1 : Builder), mk s = .ok (id, s1) →
      (s1.states = s.states.push (.union #[]) ∨ s1.states = s.states.push (.unionReverse #[])) ∧
      id.asUsize = s.states.size ∧ s1.reverse = s.reverse ∧ s1.lookMatcher = s.lookMatcher)
    {s s' : Builder} {r : ThompsonRef} (hrev : s.reverse = false)
    (h : (do
        let compiled ← comp.c expr
        let plus ← mk
        Builder.patch compiled.end plus
        Builder.patch plus compiled.start
        let question ← mk
        let empty ← Builder.addEmpty
        Builder.patch question compiled.start
        Builder.patch question empty
        Builder.patch plus empty
        pure ({ start := question, «end» := empty } : ThompsonRef) : BuilderM ThompsonRef) s = .ok (r, s')) :
    Builder.GotoFrag s'.states r s.states.size s'.states.size := by
  rw [bind_ok] at h
  obtain ⟨cr, s1, h1, h⟩ := h
  rw [bind_ok] at h
  obtain ⟨pl, s2, h2, h⟩ := h
  rw [bind_ok] at h
  obtain ⟨_, s3, hp1, h⟩ := h
  rw [bind_ok] at h
  obtain ⟨_, s4, hp2, h⟩ := h
  rw [bind_ok] at h
  obtain ⟨q, s5, h5, h⟩ := h
  rw [bind_ok] at h
  obtain ⟨em, s6, h6, h⟩ := h
  rw [bind_ok] at h
  obtain ⟨_, s7, hp3, h⟩ := h
  rw [bind_ok] at h
  obtain ⟨_, s8, hp4, h⟩ := h
  rw [bind_ok] at h
  obtain ⟨_, s9, hp5, h⟩ := h
  rw [pure_ok] at h
  obtain ⟨hr, hs'⟩ := h
  subst hr; subst hs'
  obtain ⟨hC, hG⟩ := hit s s1 cr hrev h1
  obtain ⟨hU2, hpl, -, -⟩ := hmk s1 pl s2 h2
  obtain ⟨hs3, -, -⟩ := Builder.patch_meta hp1
  obtain ⟨hs4, -, -⟩ := Builder.patch_meta hp2
  obtain ⟨hU5, hq, -, -⟩ := hmk s4 q s5 h5
  rw [Builder.addEmpty_eq] at h6
  obtain ⟨hst6, hem, -, -⟩ := Builder.addSpec_ok h6
  obtain ⟨hs7, -, -⟩ := Builder.patch_meta hp3
  obtain ⟨hs8, -, -⟩ := Builder.patch_meta hp4
  obtain ⟨hs9, -, -⟩ := Builder.patch_meta hp5
  have hsz2 : s2.states.size = s1.states.size + 1 := by rcases hU2 with hU | hU <;> simp [hU]
  have hsz4 : s4.states.size = s2.states.size := by rw [hs4, hs3]; simp [Builder.patchAt_size]
  have hsz5 : s5.states.size = s4.states.size + 1 := by rcases hU5 with hU | hU <;> simp [hU]
  have hsz6 : s6.states.size = s5.states.size + 1 := by simp [hst6]
  have hszF : s'.states.size = s6.states.size := by
    rw [hs9, hs8, hs7]; simp [Builder.patchAt_size]
  have hF : s'.states = Builder.patchAt (Builder.patchAt (Builder.patchAt s6.states q cr.start) q em) pl em := by
    rw [hs9, hs8, hs7]
  have hce := hC.end_mem
  have hcs := hC.start_mem
  have hg1 := hC.grows
  unfold Builder.InRange at hce hcs
  have hs2f : ∀ u, u < s1.states.size → s2.states[u]? = s1.states[u]? := by
    intro u hu; rcases hU2 with h | h <;> rw [h] <;> exact Builder.push_lt_aux hu
  have hs5f : ∀ u, u < s4.states.size → s5.states[u]? = s4.states[u]? := by
    intro u hu; rcases hU5 with h | h <;> rw [h] <;> exact Builder.push_lt_aux hu
  have hs6f : ∀ u, u < s5.states.size → s6.states[u]? = s5.states[u]? := by
    intro u hu; rw [hst6]; exact Builder.push_lt_aux hu
  -- the unions
  have hUpl : Builder.UnionN s'.states pl.asUsize 2 := by
    have a2 : Builder.UnionN s2.states pl.asUsize 0 := by
      rw [hpl]; exact Builder.UnionN.push_new (W := s1.states) hU2
    have a3 : Builder.UnionN s3.states pl.asUsize 0 := by
      rw [hs3]; exact a2.patch_ne (by omega) pl
    have a4 : Builder.UnionN s4.states pl.asUsize 1 := by
      rw [hs4]; exact a3.patch_self cr.start
    have a5 : Builder.UnionN s5.states pl.asUsize 1 := a4.congr (hs5f _ (by omega))
    have a6 : Builder.UnionN s6.states pl.asUsize 1 := a5.congr (hs6f _ (by omega))
    rw [hF]
    exact (((a6.patch_ne (f := q) (by omega) cr.start).patch_ne (f := q) (by omega) em)).patch_self em
  have hUq : Builder.UnionN s'.states q.asUsize 2 := by
    have a5 : Builder.UnionN s5.states q.asUsize 0 := by
      rw [hq]; exact Builder.UnionN.push_new (W := s4.states) hU5
    have a6 : Builder.UnionN s6.states q.asUsize 0 := a5.congr (hs6f _ (by omega))
    rw [hF]
    exact (((a6.patch_self cr.start).patch_self em)).patch_ne (f := pl) (by omega) em
  have hEm : s'.states[em.asUsize]? = some (.empty .ZERO) := by
    rw [hF]
    simp only [Builder.patchAt_getElem?, show ¬ (q.asUsize = em.asUsize) from by omega,
      show ¬ (pl.asUsize = em.asUsize) from by omega, ite_false]
    rw [hst6, hem, Array.getElem?_push_size]
  intro t ht
  show Builder.GotoEndsIn (Builder.patchAt s'.states em t) s.states.size s'.states.size
  have hUplW := (hUpl.patch_ne (f := em) (by omega) t)
  have hUqW := (hUq.patch_ne (f := em) (by omega) t)
  have hPl : Builder.GotoReach (Builder.patchAt s'.states em t) s.states.size s'.states.size pl :=
    Builder.GotoReach.ofNone ⟨by omega, by omega⟩ (by unfold Builder.gotoAt; exact hUplW.goto_none (by omega))
  intro x hx
  have hxlo := hx.1
  have hxhi := hx.2
  rw [hszF, hsz6, hsz5, hsz4, hsz2] at hxhi
  by_cases hxb : x.asUsize < s1.states.size
  · refine Builder.body_reach (X := pl) hC hG (by unfold Builder.InRange; omega) ?_
      ⟨by omega, by omega⟩ (fun _ => hPl) x ⟨hxlo, hxb⟩
    intro u hu1 hu2
    rw [hF]
    simp only [Builder.patchAt_getElem?, show ¬ (em.asUsize = u) from by omega,
      show ¬ (q.asUsize = u) from by omega, show ¬ (pl.asUsize = u) from by omega, ite_false]
    rw [hs6f _ (by omega), hs5f _ (by omega), hs4, hs3]
    simp only [Builder.patchAt_getElem?, show ¬ (pl.asUsize = u) from by omega, ite_false]
    rw [hs2f _ hu2]
  by_cases hxp : x.asUsize = pl.asUsize
  · have : x = pl := Builder.StateID.ext_asUsize' hxp
    subst this; exact hPl
  by_cases hxq : x.asUsize = q.asUsize
  · refine Builder.GotoReach.ofNone hx ?_
    unfold Builder.gotoAt
    rw [hxq]
    exact hUqW.goto_none (by omega)
  · have hxe : x.asUsize = em.asUsize := by omega
    refine Builder.GotoReach.ofLeave (y := t) hx ?_ ht
    unfold Builder.gotoAt
    rw [hxe, Builder.patchAt_getElem?, Builder.ifPos rfl, hEm]
    rfl

end Compiler
end P20_13t2_5


section P20_13t2_6
namespace Compiler

theorem atLeastOne_goto_core (comp : Compiler) (expr : Hir)
    (hit : ∀ (a a' : Builder) (ra : ThompsonRef), a.reverse = false → comp.c expr a = .ok (ra, a') →
      Builder.Skel a a' ra ∧ Builder.GotoFrag a'.states ra a.states.size a'.states.size)
    (mk : BuilderM StateID)
    (hmk : ∀ (s : Builder) (id : StateID) (s1 : Builder), mk s = .ok (id, s1) →
      (s1.states = s.states.push (.union #[]) ∨ s1.states = s.states.push (.unionReverse #[])) ∧
      id.asUsize = s.states.size ∧ s1.reverse = s.reverse ∧ s1.lookMatcher = s.lookMatcher)
    {s s' : Builder} {r : ThompsonRef} (hrev : s.reverse = false)
    (h : (do
        let compiled ← comp.c expr
        let union ← mk
        Builder.patch compiled.end union
        Builder.patch union compiled.start
        pure ({ start := compiled.start, «end» := union } : ThompsonRef) : BuilderM ThompsonRef) s = .ok (r, s')) :
    Builder.GotoFrag s'.states r s.states.size s'.states.size := by
  rw [bind_ok] at h
  obtain ⟨cr, s1, h1, h⟩ := h
  rw [bind_ok] at h
  obtain ⟨un, s2, h2, h⟩ := h
  rw [bind_ok] at h
  obtain ⟨_, s3, hp1, h⟩ := h
  rw [bind_ok] at h
  obtain ⟨_, s4, hp2, h⟩ := h
  rw [pure_ok] at h
  obtain ⟨hr, hs'⟩ := h
  subst hr; subst hs'
  obtain ⟨hC, hG⟩ := hit s s1 cr hrev h1
  obtain ⟨hU, hun, -, -⟩ := hmk s1 un s2 h2
  obtain ⟨hs3, -, -⟩ := Builder.patch_meta hp1
  obtain ⟨hs4, -, -⟩ := Builder.patch_meta hp2
  have hsz2 : s2.states.size = s1.states.size + 1 := by rcases hU with hU | hU <;> simp [hU]
  have hF : s'.states = Builder.patchAt (Builder.patchAt s2.states cr.end un) un cr.start := by
    rw [hs4, hs3]
  have hszF : s'.states.size = s2.states.size := by rw [hF]; simp [Builder.patchAt_size]
  have hce := hC.end_mem
  unfold Builder.InRange at hce
  have hs2f : ∀ u, u < s1.states.size → s2.states[u]? = s1.states[u]? := by
    intro u hu; rcases hU with h | h <;> rw [h] <;> exact Builder.push_lt_aux hu
  have hUF : Builder.UnionN s'.states un.asUsize 1 := by
    rw [hF]
    have a2 : Builder.UnionN s2.states un.asUsize 0 := by
      rw [hun]; exact Builder.UnionN.push_new (W := s1.states) hU
    exact (a2.patch_ne (f := cr.end) (by omega) un).patch_self cr.start
  intro t ht
  show Builder.GotoEndsIn (Builder.patchAt s'.states un t) s.states.size s'.states.size
  have hUW := hUF.patch_self t
  have hUr : Builder.InRange s.states.size s'.states.size un := by
    unfold Builder.InRange; omega
  intro x hx
  have hxlo := hx.1
  have hxhi := hx.2
  rw [hszF, hsz2] at hxhi
  by_cases hxb : x.asUsize < s1.states.size
  · refine Builder.body_reach (X := un) hC hG (by unfold Builder.InRange; omega) ?_
      ⟨Nat.le_refl _, by omega⟩ (fun _ => Builder.GotoReach.ofNone hUr
        (by unfold Builder.gotoAt; exact hUW.goto_none (by omega))) x ⟨hxlo, hxb⟩
    intro u hu1 hu2
    rw [hF]
    simp only [Builder.patchAt_getElem?, show ¬ (un.asUsize = u) from by omega, ite_false]
    rw [hs2f _ hu2]
  · refine Builder.GotoReach.ofNone hx ?_
    unfold Builder.gotoAt
    rw [show x.asUsize = un.asUsize by omega]
    exact hUW.goto_none (by omega)

theorem atLeastMany_goto_core (comp : Compiler) (expr : Hir) (n : UInt32)
    (hpre : ∀ (a a' : Builder) (ra : ThompsonRef), a.reverse = false → comp.cExactly expr (n - 1) a = .ok (ra, a') →
      Builder.Skel a a' ra ∧ Builder.GotoFrag a'.states ra a.states.size a'.states.size)
    (hit : ∀ (a a' : Builder) (ra : ThompsonRef), a.reverse = false → comp.c expr a = .ok (ra, a') →
      Builder.Skel a a' ra ∧ Builder.GotoFrag a'.states ra a.states.size a'.states.size)
    (mk : BuilderM StateID)
    (hmk : ∀ (s : Builder) (id : StateID) (s1 : Builder), mk s = .ok (id, s1) →
      (s1.states = s.states.push (.union #[]) ∨ s1.states = s.states.push (.unionReverse #[])) ∧
      id.asUsize = s.states.size ∧ s1.reverse = s.reverse ∧ s1.lookMatcher = s.lookMatcher)
    {s s' : Builder} {r : ThompsonRef} (hrev : s.reverse = false)
    (h : (do
        let pre ← comp.cExactly expr (n - 1)
        let last ← comp.c expr
        let union ← mk
        Builder.patch pre.end last.start
        Builder.patch last.end union
        Builder.patch union last.start
        pure ({ start := pre.start, «end» := union } : ThompsonRef) : BuilderM ThompsonRef) s = .ok (r, s')) :
    Builder.GotoFrag s'.states r s.states.size s'.states.size := by
  rw [bind_ok] at h
  obtain ⟨pre, s1, h1, h⟩ := h
  rw [bind_ok] at h
  obtain ⟨last, s2, h2, h⟩ := h
  rw [bind_ok] at h
  obtain ⟨un, s3, h3, h⟩ := h
  rw [bind_ok] at h
  obtain ⟨_, s4, hp1, h⟩ := h
  rw [bind_ok] at h
  obtain ⟨_, s5, hp2, h⟩ := h
  rw [bind_ok] at h
  obtain ⟨_, s6, hp3, h⟩ := h
  rw [pure_ok] at h
  obtain ⟨hr, hs'⟩ := h
  subst hr; subst hs'
  obtain ⟨hP, hPG⟩ := hpre s s1 pre hrev h1
  have hrev1 : s1.reverse = false := by rw [hP.reverse_eq]; exact hrev
  obtain ⟨hL, hLG⟩ := hit s1 s2 last hrev1 h2
  obtain ⟨hU, hun, -, -⟩ := hmk s2 un s3 h3
  obtain ⟨hs4, -, -⟩ := Builder.patch_meta hp1
  obtain ⟨hs5, -, -⟩ := Builder.patch_meta hp2
  obtain ⟨hs6, -, -⟩ := Builder.patch_meta hp3
  have hsz3 : s3.states.size = s2.states.size + 1 := by rcases hU with hU | hU <;> simp [hU]
  have hF : s'.states = Builder.patchAt (Builder.patchAt (Builder.patchAt s3.states pre.end last.start)
      last.end un) un last.start := by rw [hs6, hs5, hs4]
  have hszF : s'.states.size = s3.states.size := by rw [hF]; simp [Builder.patchAt_size]
  have hpe := hP.end_mem
  have hle := hL.end_mem
  have hls := hL.start_mem
  have hg1 := hP.grows
  have hg2 := hL.grows
  unfold Builder.InRange at hpe hle hls
  have hs3f : ∀ u, u < s2.states.size → s3.states[u]? = s2.states[u]? := by
    intro u hu; rcases hU with h | h <;> rw [h] <;> exact Builder.push_lt_aux hu
  have hUF : Builder.UnionN s'.states un.asUsize 1 := by
    rw [hF]
    have a3 : Builder.UnionN s3.states un.asUsize 0 := by
      rw [hun]; exact Builder.UnionN.push_new (W := s2.states) hU
    exact (((a3.patch_ne (f := pre.end) (by omega) last.start).patch_ne (f := last.end) (by omega) un)).patch_self
      last.start
  intro t ht
  show Builder.GotoEndsIn (Builder.patchAt s'.states un t) s.states.size s'.states.size
  have hUW := hUF.patch_self t
  have hUr : Builder.InRange s.states.size s'.states.size un := by
    unfold Builder.InRange; omega
  have hUnone : Builder.GotoReach (Builder.patchAt s'.states un t) s.states.size s'.states.size un :=
    Builder.GotoReach.ofNone hUr (by unfold Builder.gotoAt; exact hUW.goto_none (by omega))
  -- the last member
  have hLast : ∀ x, Builder.InRange s1.states.size s2.states.size x →
      Builder.GotoReach (Builder.patchAt s'.states un t) s.states.size s'.states.size x := by
    refine Builder.body_reach (X := un) hL hLG (by unfold Builder.InRange; omega) ?_
      ⟨by omega, by omega⟩ (fun _ => hUnone)
    intro u hu1 hu2
    rw [hF]
    simp only [Builder.patchAt_getElem?, show ¬ (un.asUsize = u) from by omega,
      show ¬ (pre.end.asUsize = u) from by omega, ite_false]
    rw [hs3f _ hu2]
  intro x hx
  have hxlo := hx.1
  have hxhi := hx.2
  rw [hszF, hsz3] at hxhi
  by_cases hx2 : x.asUsize < s2.states.size
  · by_cases hx1 : x.asUsize < s1.states.size
    · refine Builder.body_reach (X := last.start) hP hPG (by unfold Builder.InRange; omega) ?_
        ⟨Nat.le_refl _, by omega⟩ (fun _ => hLast _ ⟨hls.1, hls.2⟩) x ⟨hxlo, hx1⟩
      intro u hu1 hu2
      rw [hF]
      simp only [Builder.patchAt_getElem?, show ¬ (un.asUsize = u) from by omega,
        show ¬ (last.end.asUsize = u) from by omega, ite_false]
      rw [hs3f _ (by omega), hL.frame u hu2]
    · exact hLast x ⟨by omega, hx2⟩
  · have : x.asUsize = un.asUsize := by omega
    have hxu : x = un := Builder.StateID.ext_asUsize' this
    subst hxu; exact hUnone

end Compiler
end P20_13t2_6


section P20_13t2_7
namespace Compiler

/-- One iteration of `cBounded`'s loop: a union, the body, the patches. -/
theorem bounded_iter (comp : Compiler) (expr : Hir)
    (hit : ∀ (a a' : Builder) (ra : ThompsonRef), a.reverse = false → comp.c expr a = .ok (ra, a') →
      Builder.Skel a a' ra ∧ Builder.GotoFrag a'.states ra a.states.size a'.states.size)
    (mk : BuilderM StateID)
    (hmk : ∀ (s : Builder) (id : StateID) (s1 : Builder), mk s = .ok (id, s1) →
      (s1.states = s.states.push (.union #[]) ∨ s1.states = s.states.push (.unionReverse #[])) ∧
      id.asUsize = s.states.size ∧ s1.reverse = s.reverse ∧ s1.lookMatcher = s.lookMatcher)
    (E : StateID) (pe : StateID)
    {st st' : Builder} (hpe : pe.asUsize < st.states.size) {x : ForInStep StateID} (hrev : st.reverse = false)
    (h : (do
        let union ← mk
        let compiled ← comp.c expr
        Builder.patch pe union
        Builder.patch union compiled.start
        Builder.patch union E
        pure (ForInStep.yield compiled.end) : BuilderM (ForInStep StateID)) st = .ok (x, st')) :
    ∃ (U : StateID) (cr : ThompsonRef) (B : Array Builder.State),
      x = .yield cr.end ∧ U.asUsize = st.states.size ∧ st.states.size < st'.states.size ∧
      st'.reverse = false ∧ st'.states = Builder.patchAt B pe U ∧
      Builder.InRange st.states.size st'.states.size cr.end ∧
      (∀ u, u < st.states.size → B[u]? = st.states[u]?) ∧
      Builder.GotoFrag B ⟨U, cr.end⟩ st.states.size st'.states.size ∧
      Builder.GCl E B ⟨U, cr.end⟩ st.states.size st'.states.size := by
  rw [bind_ok] at h
  obtain ⟨U, s1, h1, h⟩ := h
  rw [bind_ok] at h
  obtain ⟨cr, s2, h2, h⟩ := h
  rw [bind_ok] at h
  obtain ⟨_, s3, hp1, h⟩ := h
  rw [bind_ok] at h
  obtain ⟨_, s4, hp2, h⟩ := h
  rw [bind_ok] at h
  obtain ⟨_, s5, hp3, h⟩ := h
  rw [pure_ok] at h
  obtain ⟨hx, hs'⟩ := h
  subst hx; subst hs'
  obtain ⟨hU, hUid, hrev1, -⟩ := hmk st U s1 h1
  have hs1 : s1.states.size = st.states.size + 1 := by rcases hU with hU | hU <;> simp [hU]
  have hrev1' : s1.reverse = false := by rw [hrev1]; exact hrev
  obtain ⟨hC, hG⟩ := hit s1 s2 cr hrev1' h2
  obtain ⟨hs3, hr3, -⟩ := Builder.patch_meta hp1
  obtain ⟨hs4, hr4, -⟩ := Builder.patch_meta hp2
  obtain ⟨hs5, hr5, -⟩ := Builder.patch_meta hp3
  have hce := hC.end_mem
  have hcs := hC.start_mem
  have hg12 := hC.grows
  unfold Builder.InRange at hce hcs
  obtain ⟨B, hB⟩ : ∃ B, B = Builder.patchAt (Builder.patchAt s2.states U cr.start) U E := ⟨_, rfl⟩
  have hne : pe.asUsize ≠ U.asUsize := by omega
  have hF : st'.states = Builder.patchAt B pe U := by
    rw [hs5, hs4, hs3, hB]
    rw [Builder.patchAt_comm (f1 := pe) (f2 := U) hne]
    rw [Builder.patchAt_comm (f1 := pe) (f2 := U) hne]
  have hszB : B.size = s2.states.size := by rw [hB]; simp [Builder.patchAt_size]
  have hsz' : st'.states.size = s2.states.size := by rw [hF, Builder.patchAt_size, hszB]
  have hs1f : ∀ u, u < st.states.size → s1.states[u]? = st.states[u]? := by
    intro u hu; rcases hU with h | h <;> rw [h] <;> exact Builder.push_lt_aux hu
  have hUN : Builder.UnionN s1.states U.asUsize 0 := by
    rw [hUid]; exact Builder.UnionN.push_new (W := st.states) hU
  have hUB : Builder.UnionN B U.asUsize 2 := by
    rw [hB]
    exact ((hUN.congr (hC.frame _ (by omega))).patch_self cr.start).patch_self E
  have hBU : (∃ a, B[U.asUsize]? = some (.union a) ∧ a = #[cr.start, E]) ∨
      (∃ a, B[U.asUsize]? = some (.unionReverse a) ∧ a = #[cr.start, E]) := by
    have e : s2.states[U.asUsize]? = s1.states[U.asUsize]? := hC.frame _ (by omega)
    rcases hU with hU | hU
    · left
      refine ⟨_, ?_, rfl⟩
      have e2 : s2.states[U.asUsize]? = some (.union #[]) := by
        rw [e, hU, hUid, Array.getElem?_push_size]
      rw [hB]
      simp [Builder.patchAt_getElem?, e2, Builder.patchState]
    · right
      refine ⟨_, ?_, rfl⟩
      have e2 : s2.states[U.asUsize]? = some (.unionReverse #[]) := by
        rw [e, hU, hUid, Array.getElem?_push_size]
      rw [hB]
      simp [Builder.patchAt_getElem?, e2, Builder.patchState]
  refine ⟨U, cr, B, rfl, hUid, by omega, ?_, hF, ?_, ?_, ?_, ?_⟩
  · rw [hr5, hr4, hr3, hC.reverse_eq]; exact hrev1'
  · exact ⟨by omega, by omega⟩
  · intro u hu
    rw [hB]
    simp only [Builder.patchAt_getElem?, show ¬ (U.asUsize = u) from by omega, ite_false]
    rw [hC.frame u (by omega), hs1f u hu]
  · intro t ht
    show Builder.GotoEndsIn (Builder.patchAt B cr.end t) st.states.size st'.states.size
    have hUW : Builder.UnionN (Builder.patchAt B cr.end t) U.asUsize 2 := hUB.patch_ne (by omega) t
    intro x hx
    have hxlo := hx.1
    have hxhi := hx.2
    rw [hsz'] at hxhi
    by_cases hxU : x.asUsize = st.states.size
    · refine Builder.GotoReach.ofNone hx ?_
      unfold Builder.gotoAt
      rw [hxU, ← hUid]
      exact hUW.goto_none (by omega)
    · refine Builder.body_reach (X := t) hC hG (fun h => ht ⟨by have := h.1; omega, by have := h.2; omega⟩) ?_
        ⟨by omega, by omega⟩ (fun h => absurd h ht) x ⟨by omega, by omega⟩
      intro u hu1 hu2
      rw [hB]
      simp only [Builder.patchAt_getElem?, show ¬ (U.asUsize = u) from by omega, ite_false]
  · intro t u hu1 hu2 stt hstt n hn
    rw [hsz'] at hu2
    by_cases hu : u = st.states.size
    · have hUu : U.asUsize = u := by omega
      rw [Builder.patchAt_getElem?, Builder.ifNeg (show ¬ cr.end.asUsize = u by omega), ← hUu] at hstt
      rcases hBU with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
      · rw [ha] at hstt; cases hstt
        simp [Builder.State.succs] at hn
        rcases hn with rfl | rfl
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr (Or.inr rfl)
      · rw [ha] at hstt; cases hstt
        simp [Builder.State.succs] at hn
        rcases hn with rfl | rfl
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr (Or.inr rfl)
    · have e : (Builder.patchAt B cr.end t)[u]? = (Builder.patchAt s2.states cr.end t)[u]? := by
        rw [hB]
        simp only [Builder.patchAt_getElem?, show ¬ (U.asUsize = u) from by omega, ite_false]
      rw [e] at hstt
      rcases hC.closed t u (by omega) (by omega) stt hstt n hn with h | h
      · exact Or.inl ⟨by have := h.1; omega, by have := h.2; omega⟩
      · exact Or.inr (Or.inl h)

end Compiler
end P20_13t2_7


section P20_13t2_8
namespace Compiler

/-- `cBounded`'s loop invariant: the states of the loop so far are one `GotoFrag` with the pending `end` `pe`. -/
def BIV (pre : ThompsonRef) (s2 : Builder) (E : StateID) (pe : StateID) (st : Builder) : Prop :=
  s2.states.size ≤ st.states.size ∧ st.reverse = false ∧ pe.asUsize < st.states.size ∧
  ((st.states.size = s2.states.size ∧ pe = pre.end ∧ ∀ u, u < s2.states.size → st.states[u]? = s2.states[u]?) ∨
   (s2.states.size < st.states.size ∧ Builder.InRange s2.states.size st.states.size pe ∧
    Builder.GotoFrag st.states ⟨pe, pe⟩ s2.states.size st.states.size ∧
    Builder.GCl E st.states ⟨pe, pe⟩ s2.states.size st.states.size ∧
    ∃ U1 : StateID, U1.asUsize = s2.states.size ∧
      ∀ u, u < s2.states.size → st.states[u]? = (Builder.patchAt s2.states pre.end U1)[u]?))

theorem bounded_step (comp : Compiler) (expr : Hir)
    (hit : ∀ (a a' : Builder) (ra : ThompsonRef), a.reverse = false → comp.c expr a = .ok (ra, a') →
      Builder.Skel a a' ra ∧ Builder.GotoFrag a'.states ra a.states.size a'.states.size)
    (mk : BuilderM StateID)
    (hmk : ∀ (s : Builder) (id : StateID) (s1 : Builder), mk s = .ok (id, s1) →
      (s1.states = s.states.push (.union #[]) ∨ s1.states = s.states.push (.unionReverse #[])) ∧
      id.asUsize = s.states.size ∧ s1.reverse = s.reverse ∧ s1.lookMatcher = s.lookMatcher)
    (pre : ThompsonRef) (s2 : Builder) (E : StateID) (hE : E.asUsize < s2.states.size)
    {pe : StateID} {st st' : Builder} {x : ForInStep StateID}
    (hP : BIV pre s2 E pe st)
    (h : (do
        let union ← mk
        let compiled ← comp.c expr
        Builder.patch pe union
        Builder.patch union compiled.start
        Builder.patch union E
        pure (ForInStep.yield compiled.end) : BuilderM (ForInStep StateID)) st = .ok (x, st')) :
    ∃ a', x = .yield a' ∧ BIV pre s2 E a' st' ∧ s2.states.size < st'.states.size := by
  obtain ⟨hle, hrev, hpe, hcase⟩ := hP
  obtain ⟨U, cr, B, hx, hUid, hlt, hrev', hF, hend, hframe, hGB, hCB⟩ :=
    bounded_iter comp expr hit mk hmk E pe hpe hrev h
  refine ⟨cr.end, hx, ⟨by omega, hrev', by have := hend.2; exact this, ?_⟩, by omega⟩
  rcases hcase with ⟨hsz, hpeq, hag⟩ | ⟨hlt2, hpr, hG, hC, U1, hU1, hag⟩
  · right
    have hne : ∀ u, s2.states.size ≤ u → pe.asUsize ≠ u := fun u hu => by omega
    have hagB : ∀ u, s2.states.size ≤ u → u < st'.states.size → st'.states[u]? = B[u]? := by
      intro u hu1 hu2
      rw [hF, Builder.patchAt_getElem?, Builder.ifNeg (hne u hu1)]
    refine ⟨by omega, ⟨by have := hend.1; omega, hend.2⟩, ?_, ?_, U, by omega, ?_⟩
    · have := hGB.congr (W' := st'.states) (fun u hu1 hu2 => hagB u (by omega) hu2)
      rw [hsz] at this
      exact this
    · have := hCB.congr (W' := st'.states) (fun u hu1 hu2 => hagB u (by omega) hu2)
      rw [hsz] at this
      exact this
    · intro u hu
      rw [hF]
      simp only [Builder.patchAt_getElem?, hpeq]
      rw [hframe u (by omega), hag u hu]
  · right
    have hres := Builder.GotoFrag.append2 (A := st.states) (B := B) (r1 := ⟨pe, pe⟩) (r2 := ⟨U, cr.end⟩)
      (lo := s2.states.size) (m := st.states.size) (hi := st'.states.size) (E := E) hG hC hGB hCB
      (by omega) (fun h' => by have := h'.1; omega) (show Builder.InRange s2.states.size st.states.size pe from hpr)
      (show Builder.InRange st.states.size st'.states.size cr.end from hend)
      (show Builder.InRange st.states.size st'.states.size U from ⟨by omega, by omega⟩)
      (fun u _ hu => hframe u hu)
    rw [← hF] at hres
    refine ⟨by omega, ⟨by have := hend.1; omega, hend.2⟩, hres.1, hres.2, U1, hU1, ?_⟩
    intro u hu
    rw [hF]
    simp only [Builder.patchAt_getElem?, show ¬ (pe.asUsize = u) from by have := hpr.1; omega, ite_false]
    rw [hframe u (by omega), hag u hu]
    exact Builder.patchAt_getElem? s2.states pre.end U1 u

end Compiler
end P20_13t2_8


section P20_13t2_9
namespace Compiler

theorem cBounded_goto_core (comp : Compiler) (expr : Hir) (min max : UInt32) (hlt : min.toNat < max.toNat)
    (hit : ∀ (a a' : Builder) (ra : ThompsonRef), a.reverse = false → comp.c expr a = .ok (ra, a') →
      Builder.Skel a a' ra ∧ Builder.GotoFrag a'.states ra a.states.size a'.states.size)
    (mk : BuilderM StateID)
    (hmk : ∀ (s : Builder) (id : StateID) (s1 : Builder), mk s = .ok (id, s1) →
      (s1.states = s.states.push (.union #[]) ∨ s1.states = s.states.push (.unionReverse #[])) ∧
      id.asUsize = s.states.size ∧ s1.reverse = s.reverse ∧ s1.lookMatcher = s.lookMatcher)
    {s s1 s' : Builder} {pre r : ThompsonRef} (hrev : s.reverse = false)
    (hpre : Builder.Skel s s1 pre ∧ Builder.GotoFrag s1.states pre s.states.size s1.states.size)
    (h : (do
        let empty ← Builder.addEmpty
        let __s ← forIn [min.toNat:max.toNat] pre.end (fun _ pe => (do
            let union ← mk
            let compiled ← comp.c expr
            Builder.patch pe union
            Builder.patch union compiled.start
            Builder.patch union empty
            pure (ForInStep.yield compiled.end) : BuilderM (ForInStep StateID)))
        Builder.patch __s empty
        pure ({ start := pre.start, «end» := empty } : ThompsonRef) : BuilderM ThompsonRef) s1 = .ok (r, s')) :
    Builder.GotoFrag s'.states r s.states.size s'.states.size := by
  obtain ⟨hP, hPG⟩ := hpre
  rw [bind_ok] at h
  obtain ⟨E, s2, h3, h⟩ := h
  rw [bind_ok] at h
  obtain ⟨p1, s3, hloop, h⟩ := h
  rw [bind_ok] at h
  obtain ⟨_, s4, hp, h⟩ := h
  rw [pure_ok] at h
  obtain ⟨hr, hs'⟩ := h
  subst hr; subst hs'
  have hpf := hP.end_mem
  have hps := hP.start_mem
  unfold Builder.InRange at hpf hps
  have hg1 := hP.grows
  have hrev1 : s1.reverse = false := by rw [hP.reverse_eq]; exact hrev
  rw [Builder.addEmpty_eq] at h3
  obtain ⟨hst2, hE, hrev2', -⟩ := Builder.addSpec_ok h3
  have hrev2 : s2.reverse = false := by rw [hrev2']; exact hrev1
  have hsz2 : s2.states.size = s1.states.size + 1 := by simp [hst2]
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hloop
  simp only [Std.Legacy.Range.size] at hloop
  rw [show (max.toNat - min.toNat + 1 - 1) / 1 = max.toNat - min.toNat by omega] at hloop
  have hEs2 : E.asUsize < s2.states.size := by omega
  let Pf : Nat → StateID → Builder → Prop := fun i pe st =>
    BIV pre s2 E pe st ∧ (min.toNat < i → s2.states.size < st.states.size)
  have hloopP : Pf (min.toNat + (max.toNat - min.toNat)) p1 s3 := by
    refine forIn_range'_ok _ Pf max.toNat ?_ (max.toNat - min.toNat) min.toNat pre.end s2 p1 s3
      (by omega) ?_ hloop
    · intro i pe st hi ⟨hB, hne⟩ r' st' hbody
      obtain ⟨a', hx, hB', hlt'⟩ := bounded_step comp expr hit mk hmk pre s2 E hEs2 hB hbody
      exact ⟨a', hx, hB', fun _ => hlt'⟩
    · refine ⟨⟨Nat.le_refl _, hrev2, by omega, Or.inl ⟨rfl, rfl, fun _ _ => rfl⟩⟩, fun h' => by omega⟩
  obtain ⟨⟨hle, hrev3, hp1lt, hcase⟩, hne⟩ := hloopP
  have hs3gt := hne (by omega)
  rcases hcase with ⟨hsz, -, -⟩ | ⟨-, hpr, hG, hC, U1, hU1, hag⟩
  · omega
  obtain ⟨hs4, -, -⟩ := Builder.patch_meta hp
  have hsz4 : s'.states.size = s3.states.size := by rw [hs4, Builder.patchAt_size]
  have hs2E : s2.states[E.asUsize]? = some (.empty .ZERO) := by
    rw [hst2, hE, Array.getElem?_push_size]
  have hs3E : s3.states[E.asUsize]? = some (.empty .ZERO) := by
    rw [hag _ hEs2, Builder.patchAt_getElem?, Builder.ifNeg (show ¬ pre.end.asUsize = E.asUsize by omega), hs2E]
  have hs'E : s'.states[E.asUsize]? = some (.empty .ZERO) := by
    rw [hs4, Builder.patchAt_getElem?, Builder.ifNeg (show ¬ p1.asUsize = E.asUsize by have := hpr.1; omega), hs3E]
  intro t ht
  show Builder.GotoEndsIn (Builder.patchAt s'.states E t) s.states.size s'.states.size
  have hEreach : Builder.GotoReach (Builder.patchAt s'.states E t) s.states.size s'.states.size E := by
    refine Builder.GotoReach.ofLeave (y := t) ⟨by omega, by omega⟩ ?_ ht
    unfold Builder.gotoAt
    rw [Builder.patchAt_getElem?, Builder.ifPos rfl, hs'E]
    rfl
  -- the loop's region
  have hReg : ∀ x, Builder.InRange s2.states.size s3.states.size x →
      Builder.GotoReach (Builder.patchAt s'.states E t) s.states.size s'.states.size x := by
    refine Builder.GotoEndsIn.lift (W' := Builder.patchAt s3.states p1 E) (a := s2.states.size) (b := s3.states.size)
      ⟨by omega, by omega⟩ (hG E (fun h' => by have := h'.1; omega)) ?_ ?_
    · intro u hu1 hu2
      rw [hs4, Builder.patchAt_getElem?, Builder.ifNeg (show ¬ E.asUsize = u by omega)]
    · intro z y hz hy hny
      obtain ⟨st, hst, hgs⟩ := Option.bind_eq_some_iff.1 hy
      have hst' : (Builder.patchAt s3.states p1 E)[z.asUsize]? = some st := by
        rw [← hs4]
        rw [Builder.patchAt_getElem?, Builder.ifNeg (show ¬ E.asUsize = z.asUsize by have := hz.1; omega)] at hst
        exact hst
      rcases hC E z.asUsize hz.1 hz.2 st hst' y (Builder.goto_mem_succs hgs) with h | h | h
      · exact absurd h hny
      · subst h; exact Or.inr hEreach
      · subst h; exact Or.inr hEreach
  intro x hx
  have hxlo := hx.1
  have hxhi := hx.2
  rw [hsz4] at hxhi
  by_cases hxr : s2.states.size ≤ x.asUsize
  · exact hReg x ⟨hxr, hxhi⟩
  by_cases hxe : x.asUsize = E.asUsize
  · have : x = E := Builder.StateID.ext_asUsize' hxe
    subst this; exact hEreach
  · have hU1r : Builder.InRange s2.states.size s3.states.size U1 := ⟨by omega, by omega⟩
    refine Builder.body_reach (X := U1) hP hPG (fun h' => by have := h'.2; omega) ?_
      ⟨Nat.le_refl _, by omega⟩ (fun _ => hReg U1 hU1r) x ⟨hxlo, by omega⟩
    intro u hu1 hu2
    rw [hs4, Builder.patchAt_getElem?, Builder.patchAt_getElem?, Builder.ifNeg (show ¬ E.asUsize = u by omega),
      Builder.ifNeg (show ¬ p1.asUsize = u by have := hpr.1; omega), hag u (by omega),
      Builder.patchAt_getElem?, Builder.patchAt_getElem?, hst2, Builder.push_lt_aux hu2]

end Compiler
end P20_13t2_9


section P20_13t2_10
namespace Compiler

/-- The hypothesis of the repetition lemmas on the repeated expression: the language lemma (`c_hir`) and the
`goto` invariant. -/
abbrev HitCG (comp : Compiler) (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (expr : Hir) : Prop :=
  ∀ (a a' : Builder) (ra : ThompsonRef), a.reverse = false → comp.c expr a = .ok (ra, a') →
    Builder.CompiledS lm hay hs (Matches lm hay hs expr) a a' ra ∧
      Builder.GotoFrag a'.states ra a.states.size a'.states.size

theorem HitCG.skel {comp : Compiler} {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {expr : Hir}
    (hit : HitCG comp lm hay hs expr) :
    ∀ (a a' : Builder) (ra : ThompsonRef), a.reverse = false → comp.c expr a = .ok (ra, a') →
      Builder.Skel a a' ra ∧ Builder.GotoFrag a'.states ra a.states.size a'.states.size :=
  fun a a' ra hr h => ⟨Builder.Skel.of_compiled (hit a a' ra hr h).1.1, (hit a a' ra hr h).2⟩

theorem HitCG.lang {comp : Compiler} {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {expr : Hir}
    (hit : HitCG comp lm hay hs expr) :
    ∀ (a a' : Builder) (ra : ThompsonRef), a.reverse = false → comp.c expr a = .ok (ra, a') →
      Builder.CompiledS lm hay hs (Matches lm hay hs expr) a a' ra :=
  fun a a' ra hr h => (hit a a' ra hr h).1

theorem cExactly_gres (comp : Compiler) (lm : LookMatcher) (hay : ByteArray) (hs : Nat)
    (expr : Hir) (n : UInt32) (greedy : Bool) (p : Properties) (hit : HitCG comp lm hay hs expr)
    {s s' : Builder} {r : ThompsonRef} (hrev : s.reverse = false)
    (h : comp.cExactly expr n s = .ok (r, s')) :
    Builder.Skel s s' r ∧ Builder.GotoFrag s'.states r s.states.size s'.states.size := by
  refine ⟨Builder.Skel.of_compiled (cExactly_hir comp lm hay hs expr n greedy p hit.lang hrev h).1, ?_⟩
  unfold cExactly at h
  exact cConcat_goto n.toNat (fun _ => comp.c expr) (fun i _ a a' ra hr hrun => hit.skel a a' ra hr hrun) hrev h

theorem cBounded_goto (comp : Compiler) (lm : LookMatcher) (hay : ByteArray) (hs : Nat)
    (expr : Hir) (greedy : Bool) (min max : UInt32) (hmm : min ≤ max) (p : Properties)
    (hit : HitCG comp lm hay hs expr)
    {s s' : Builder} {r : ThompsonRef} (hrev : s.reverse = false)
    (h : comp.cBounded expr greedy min max s = .ok (r, s')) :
    Builder.GotoFrag s'.states r s.states.size s'.states.size := by
  unfold cBounded at h
  rw [bind_ok] at h
  obtain ⟨pre, s1, h1, h⟩ := h
  have hpre := cExactly_gres comp lm hay hs expr min greedy p hit hrev h1
  by_cases hmx : (min == max) = true
  · simp only [hmx, ite_true] at h
    obtain ⟨hr, hs'⟩ := pure_ok.1 h
    subst hr; subst hs'
    exact hpre.2
  · simp only [hmx, ite_false, Bool.false_eq_true] at h
    have hle : min.toNat ≤ max.toNat := UInt32.le_iff_toNat_le.1 hmm
    have hne : min.toNat ≠ max.toNat := fun he => hmx (by
      have : min = max := UInt32.toNat_inj.1 he
      simp [this])
    have hlt : min.toNat < max.toNat := by omega
    cases greedy
    · simp only [Bool.false_eq_true, ite_false] at h
      refine cBounded_goto_core comp expr min max hlt hit.skel (Builder.addUnionReverse #[]) ?_ hrev hpre h
      intro s0 id s1 hm
      rw [Builder.addUnionReverse_eq] at hm
      obtain ⟨h1, h2, h3, h4⟩ := Builder.addSpec_ok hm
      exact ⟨Or.inr h1, h2, h3, h4⟩
    · simp only [ite_true] at h
      refine cBounded_goto_core comp expr min max hlt hit.skel (Builder.addUnion #[]) ?_ hrev hpre h
      intro s0 id s1 hm
      rw [Builder.addUnion_eq] at hm
      obtain ⟨h1, h2, h3, h4⟩ := Builder.addSpec_ok hm
      exact ⟨Or.inl h1, h2, h3, h4⟩

theorem cAtLeast_goto (comp : Compiler) (lm : LookMatcher) (hay : ByteArray) (hs : Nat)
    (expr : Hir) (greedy : Bool) (n : UInt32) (p : Properties) (hit : HitCG comp lm hay hs expr)
    {s s' : Builder} {r : ThompsonRef} (hrev : s.reverse = false)
    (h : comp.cAtLeast expr greedy n s = .ok (r, s')) :
    Builder.GotoFrag s'.states r s.states.size s'.states.size := by
  by_cases hn : n = 0
  · subst hn
    unfold cAtLeast at h
    simp only [beq_self_eq_true, ite_true] at h
    by_cases hc : Option.any (fun x => decide (x > 0)) expr.properties.minimumLen = true
    · simp only [hc, ite_true] at h
      exact atLeastLoop_goto_core comp expr hit.skel _ (addUnion_mk greedy) hrev h
    · simp only [hc] at h
      exact atLeastPlus_goto_core comp expr hit.skel _ (addUnion_mk greedy) hrev h
  · have hn0 : (n == 0) = false := by simpa using hn
    unfold cAtLeast at h
    simp only [hn0, Bool.false_eq_true, ite_false] at h
    by_cases h1 : (n == 1) = true
    · simp only [h1, ite_true] at h
      exact atLeastOne_goto_core comp expr hit.skel _ (addUnion_mk greedy) hrev h
    · simp only [h1, Bool.false_eq_true, ite_false] at h
      exact atLeastMany_goto_core comp expr n
        (fun a a' ra hr hrun => cExactly_gres comp lm hay hs expr (n - 1) greedy p hit hr hrun)
        hit.skel _ (addUnion_mk greedy) hrev h

theorem cRepetition_goto (comp : Compiler) (lm : LookMatcher) (hay : ByteArray) (hs : Nat)
    (rep : Repetition) (p : Properties) (hmm : ∀ m, rep.max = some m → rep.min ≤ m)
    (hit : HitCG comp lm hay hs rep.sub)
    {s s' : Builder} {r : ThompsonRef} (hrev : s.reverse = false)
    (h : comp.cRepetition rep s = .ok (r, s')) :
    Builder.GotoFrag s'.states r s.states.size s'.states.size := by
  obtain ⟨mn, mx, g, sub⟩ := rep
  unfold cRepetition at h
  cases mx with
  | none =>
    dsimp only at h
    exact cAtLeast_goto comp lm hay hs sub g mn p hit hrev h
  | some mx =>
    dsimp only at h
    by_cases h01 : (mn == 0 && mx == 1) = true
    · simp only [h01, ite_true] at h
      exact cZeroOrOne_goto comp sub g hit.skel hrev h
    · simp only [h01, Bool.false_eq_true, ite_false] at h
      by_cases hmm' : (mn == mx) = true
      · simp only [hmm', ite_true] at h
        exact (cExactly_gres comp lm hay hs sub mn g p hit hrev h).2
      · simp only [hmm', Bool.false_eq_true, ite_false] at h
        exact cBounded_goto comp lm hay hs sub g mn mx (hmm mx rfl) p hit hrev h

end Compiler
end P20_13t2_10


section P20_13t2_11
namespace Compiler

theorem cCap_goto_gen (comp : Compiler) (index : UInt32) (name : Option String) (expr : Hir)
    (hit : ∀ (a a' : Builder) (ra : ThompsonRef), a.reverse = false → comp.c expr a = .ok (ra, a') →
      Builder.Skel a a' ra ∧ Builder.GotoFrag a'.states ra a.states.size a'.states.size)
    {s s' : Builder} {r : ThompsonRef} (hrev : s.reverse = false)
    (h : comp.cCap index name expr s = .ok (r, s')) :
    Builder.GotoFrag s'.states r s.states.size s'.states.size := by
  have hkeep : comp.c expr s = .ok (r, s') →
      Builder.GotoFrag s'.states r s.states.size s'.states.size :=
    fun hc => (hit s s' r hrev hc).2
  have hmake : (do
        let start ← Builder.addCaptureStart StateID.ZERO index name
        let inner ← comp.c expr
        let endId ← Builder.addCaptureEnd StateID.ZERO index
        Builder.patch start inner.start
        Builder.patch inner.end endId
        pure ({ start := start, «end» := endId } : ThompsonRef) : BuilderM ThompsonRef) s =
        .ok (r, s') →
      Builder.GotoFrag s'.states r s.states.size s'.states.size := by
    intro h
    rw [bind_ok] at h
    obtain ⟨cs, s1, h1, h⟩ := h
    rw [bind_ok] at h
    obtain ⟨inner, s2, h2, h⟩ := h
    rw [bind_ok] at h
    obtain ⟨ce, s3, h3, h⟩ := h
    rw [bind_ok] at h
    obtain ⟨_, s4, hp1, h⟩ := h
    rw [bind_ok] at h
    obtain ⟨_, s5, hp2, h⟩ := h
    rw [pure_ok] at h
    obtain ⟨hr, hs'⟩ := h
    subst hr; subst hs'
    obtain ⟨⟨pid1, g1, hst1⟩, hid1, hrev1, -⟩ := Builder.addCaptureStart_ok h1
    obtain ⟨⟨pid3, g3, hst3⟩, hid3, -, -⟩ := Builder.addCaptureEnd_ok h3
    obtain ⟨hs4, -, -⟩ := Builder.patch_meta hp1
    obtain ⟨hs5, -, -⟩ := Builder.patch_meta hp2
    have hsz1 : s1.states.size = s.states.size + 1 := by simp [hst1]
    obtain ⟨hC, hG⟩ := hit s1 s2 inner (by rw [hrev1]; exact hrev) h2
    have hsz3 : s3.states.size = s2.states.size + 1 := by simp [hst3]
    have hF : s'.states = Builder.patchAt (Builder.patchAt s3.states cs inner.start) inner.end ce := by
      rw [hs5, hs4]
    have hszF : s'.states.size = s3.states.size := by rw [hF]; simp [Builder.patchAt_size]
    have hie := hC.end_mem
    have hg := hC.grows
    unfold Builder.InRange at hie
    have hs3f : ∀ u, u < s2.states.size → s3.states[u]? = s2.states[u]? := by
      intro u hu; rw [hst3]; exact Builder.push_lt_aux hu
    have hLcs : Builder.LeafAt s'.states cs.asUsize := by
      rw [hF]
      refine (((?_ : Builder.LeafAt s3.states cs.asUsize).patchAt cs inner.start)).patchAt inner.end ce
      refine Builder.LeafAt.congr (W := s1.states) ⟨.captureStart pid1 g1 .ZERO, ?_, trivial⟩ ?_
      · rw [hst1, hid1, Array.getElem?_push_size]
      · rw [hs3f _ (by omega), hC.frame _ (by omega)]
    have hLce : Builder.LeafAt s'.states ce.asUsize := by
      rw [hF]
      refine (((?_ : Builder.LeafAt s3.states ce.asUsize).patchAt cs inner.start)).patchAt inner.end ce
      exact ⟨.captureEnd pid3 g3 .ZERO, by rw [hst3, hid3, Array.getElem?_push_size], trivial⟩
    intro t ht
    show Builder.GotoEndsIn (Builder.patchAt s'.states ce t) s.states.size s'.states.size
    have hLcsW := (hLcs.patchAt ce t)
    have hLceW := (hLce.patchAt ce t)
    have hCe : Builder.GotoReach (Builder.patchAt s'.states ce t) s.states.size s'.states.size ce :=
      Builder.GotoReach.ofNone ⟨by omega, by omega⟩ (by unfold Builder.gotoAt; exact hLceW.goto_none)
    intro x hx
    have hxlo := hx.1
    have hxhi := hx.2
    rw [hszF, hsz3] at hxhi
    by_cases hxc : x.asUsize = s.states.size
    · refine Builder.GotoReach.ofNone hx ?_
      unfold Builder.gotoAt
      rw [hxc, ← hid1]
      exact hLcsW.goto_none
    by_cases hxe : x.asUsize = s2.states.size
    · have : x = ce := Builder.StateID.ext_asUsize' (by omega)
      subst this; exact hCe
    · refine Builder.body_reach (X := ce) hC hG (fun h' => by have := h'.2; omega) ?_
        ⟨by omega, by omega⟩ (fun _ => hCe) x ⟨by omega, by omega⟩
      intro u hu1 hu2
      rw [hF]
      simp only [Builder.patchAt_getElem?, show ¬ (ce.asUsize = u) from by omega,
        show ¬ (cs.asUsize = u) from by omega, ite_false]
      rw [hs3f _ hu2]
  unfold cCap at h
  rcases hw : comp.config.getWhichCaptures with _ | _ | _
  · rw [hw] at h
    simp only at h
    exact hmake h
  · rw [hw] at h
    simp only at h
    by_cases hidx : index > 0
    · simp only [hidx, ite_true] at h
      exact hkeep h
    · simp only [hidx, ite_false] at h
      exact hmake h
  · rw [hw] at h
    simp only at h
    exact hkeep h

end Compiler
end P20_13t2_11


section P20_13t2_12
namespace Compiler

/-- The invariant of `cAltIter`'s loop over the members after the second. -/
def AltG (Esc : StateID → Prop) (un en : StateID) (s4 s8 : Builder) (st : Builder) : Prop :=
  s4.states.size ≤ st.states.size ∧ st.reverse = false ∧
  (∃ k, 2 ≤ k ∧ Builder.UnionN st.states un.asUsize k) ∧
  st.states[en.asUsize]? = some (.empty .ZERO) ∧
  (∀ u, u < s4.states.size → u ≠ un.asUsize → st.states[u]? = s8.states[u]?) ∧
  Builder.GotoEndsIn st.states s4.states.size st.states.size ∧
  (∀ u, s4.states.size ≤ u → u < st.states.size → ∀ stt, st.states[u]? = some stt → ∀ n ∈ stt.succs,
    Builder.InRange s4.states.size st.states.size n ∨ n = en ∨ Esc n)

theorem altG_step (Esc : StateID → Prop) (un en : StateID) (s4 s8 : Builder)
    (hEsc : ∀ y, Esc y → y.asUsize < s4.states.size) (hen : en.asUsize < s4.states.size)
    (hun : un.asUsize < s4.states.size) (hne : un.asUsize ≠ en.asUsize)
    (m : BuilderM ThompsonRef)
    (hmem : ∀ (a a' : Builder) (ra : ThompsonRef), a.reverse = false → m a = .ok (ra, a') →
      Builder.MemP Esc a a' ra)
    {st st' : Builder} {x : ForInStep PUnit} (hM : AltG Esc un en s4 s8 st)
    (hf : (do
        let compiled ← m
        Builder.patch un compiled.start
        Builder.patch compiled.end en
        pure (ForInStep.yield PUnit.unit) : BuilderM (ForInStep PUnit)) st = .ok (x, st')) :
    x = .yield PUnit.unit ∧ AltG Esc un en s4 s8 st' := by
  obtain ⟨hle, hrev, ⟨k, hk, hUk⟩, hen', hd, hE, hF⟩ := hM
  rw [bind_ok] at hf
  obtain ⟨c, st2, hc, hf⟩ := hf
  rw [bind_ok] at hf
  obtain ⟨_, st3, hq1, hf⟩ := hf
  rw [bind_ok] at hf
  obtain ⟨_, st', hq2, hf⟩ := hf
  rw [pure_ok] at hf
  obtain ⟨hx, hst'⟩ := hf
  subst hx; subst hst'
  have hMem := hmem st st2 c hrev hc
  obtain ⟨hs3, hr3, -⟩ := Builder.patch_meta hq1
  obtain ⟨hs4, hr4, -⟩ := Builder.patch_meta hq2
  have hF' : st'.states = Builder.patchAt (Builder.patchAt st2.states un c.start) c.end en := by
    rw [hs4, hs3]
  have hsz : st'.states.size = st2.states.size := by rw [hF']; simp [Builder.patchAt_size]
  have hce := hMem.end_mem
  have hg := hMem.grows
  unfold Builder.InRange at hce
  refine ⟨rfl, by omega, by rw [hr4, hr3, hMem.reverse_eq]; exact hrev, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨k + 1, by omega, ?_⟩
    rw [hF']
    exact (((hUk.congr (hMem.frame _ (by omega))).patch_self c.start)).patch_ne (by omega) en
  · rw [hF', Builder.patch2_ne (by omega) (by omega), hMem.frame _ (by omega)]
    exact hen'
  · intro u hu hu'
    rw [hF', Builder.patch2_ne (by omega) (by omega), hMem.frame _ (by omega)]
    exact hd u hu hu'
  · -- the chains
    have hRm : ∀ x, Builder.InRange s4.states.size st.states.size x →
        Builder.GotoReach st'.states s4.states.size st'.states.size x := by
      refine Builder.GotoEndsIn.lift (W' := st.states) ⟨Nat.le_refl _, by omega⟩ hE ?_ ?_
      · intro u hu1 hu2
        rw [hF', Builder.patch2_ne (by omega) (by omega), hMem.frame _ hu2]
      · intro z y hz hy hny
        obtain ⟨stt, hstt, hgs⟩ := Option.bind_eq_some_iff.1 hy
        have hstt' : st.states[z.asUsize]? = some stt := by
          rw [hF', Builder.patch2_ne (by have := hz.1; omega) (by have := hz.2; omega), hMem.frame _ hz.2] at hstt
          exact hstt
        rcases hF z.asUsize hz.1 hz.2 stt hstt' y (Builder.goto_mem_succs hgs) with h | h | h
        · exact absurd h hny
        · left; subst h; intro h'; have := h'.1; omega
        · left; intro h'; have := hEsc y h; have := h'.1; omega
    have hBl : ∀ x, Builder.InRange st.states.size st2.states.size x →
        Builder.GotoReach st'.states s4.states.size st'.states.size x := by
      refine Builder.GotoEndsIn.lift (W' := Builder.patchAt st2.states c.end en) (a := st.states.size)
        (b := st2.states.size) ⟨hle, by omega⟩
        (hMem.goto en (fun h' => by have := h'.1; omega)) ?_ ?_
      · intro u hu1 hu2
        rw [hF', Builder.patchAt_patchAt_ne (by omega)]
      · intro z y hz hy hny
        obtain ⟨stt, hstt, hgs⟩ := Option.bind_eq_some_iff.1 hy
        have hstt' : (Builder.patchAt st2.states c.end en)[z.asUsize]? = some stt := by
          rw [hF', Builder.patchAt_patchAt_ne (by have := hz.1; omega)] at hstt
          exact hstt
        rcases hMem.gcl en z.asUsize hz.1 hz.2 stt hstt' y (Builder.goto_mem_succs hgs) with h | h | h
        · exact absurd h hny
        · left; subst h; intro h'; have := h'.1; omega
        · left; intro h'; have := hEsc y h; have := h'.1; omega
    intro x hx
    by_cases hxl : x.asUsize < st.states.size
    · exact hRm x ⟨hx.1, hxl⟩
    · exact hBl x ⟨by omega, by have := hx.2; omega⟩
  · intro u hu1 hu2 stt hstt n hn
    rw [hsz] at hu2
    by_cases hul : u < st.states.size
    · rw [hF', Builder.patch2_ne (by omega) (by omega), hMem.frame _ hul] at hstt
      rcases hF u hu1 hul stt hstt n hn with h | h | h
      · exact Or.inl ⟨h.1, by have := h.2; omega⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · have hstt' : (Builder.patchAt st2.states c.end en)[u]? = some stt := by
        rw [hF', Builder.patchAt_patchAt_ne (by omega)] at hstt
        exact hstt
      rcases hMem.gcl en u (by omega) hu2 stt hstt' n hn with h | h | h
      · exact Or.inl ⟨by have := h.1; omega, by have := h.2; omega⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)

end Compiler
end P20_13t2_12


section P20_13t2_13
namespace Compiler

theorem cAltIter_goto_gen (it : Array (BuilderM ThompsonRef)) (Esc : StateID → Prop)
    (hit : ∀ (i : Nat) (m : BuilderM ThompsonRef) (a a' : Builder) (ra : ThompsonRef), it[i]? = some m →
      a.reverse = false → m a = .ok (ra, a') → Builder.MemP Esc a a' ra)
    {s s' : Builder} {r : ThompsonRef} (hrev : s.reverse = false)
    (hEsc : ∀ y, Esc y → y.asUsize < s.states.size)
    (h : cAltIter it s = .ok (r, s')) :
    Builder.GotoFrag s'.states r s.states.size s'.states.size := by
  unfold cAltIter at h
  rcases h0 : it[0]? with _ | m0
  · rw [h0] at h
    simp only at h
    exact cFail_goto h
  rw [h0] at h
  simp only at h
  rw [bind_ok] at h
  obtain ⟨first, s1, hf, h⟩ := h
  have C0 := hit 0 m0 s s1 first h0 hrev hf
  have hrev1 : s1.reverse = false := by rw [C0.reverse_eq]; exact hrev
  rcases h1 : it[1]? with _ | m1
  · rw [h1] at h
    simp only at h
    rw [pure_ok] at h
    obtain ⟨hr, hs'⟩ := h
    subst hr; subst hs'
    exact C0.goto
  rw [h1] at h
  simp only at h
  rw [bind_ok] at h
  obtain ⟨second, s2, hs2, h⟩ := h
  rw [bind_ok] at h
  obtain ⟨un, s3, hu, h⟩ := h
  rw [bind_ok] at h
  obtain ⟨en, s4, he, h⟩ := h
  rw [bind_ok] at h
  obtain ⟨_, s5, hp1, h⟩ := h
  rw [bind_ok] at h
  obtain ⟨_, s6, hp2, h⟩ := h
  rw [bind_ok] at h
  obtain ⟨_, s7, hp3, h⟩ := h
  rw [bind_ok] at h
  obtain ⟨_, s8, hp4, h⟩ := h
  rw [bind_ok] at h
  obtain ⟨_, s', hloop, h⟩ := h
  rw [pure_ok] at h
  obtain ⟨hr, hs'⟩ := h
  subst hr; subst hs'
  have C1 := hit 1 m1 s1 s2 second h1 hrev1 hs2
  have hrev2 : s2.reverse = false := by rw [C1.reverse_eq]; exact hrev1
  rw [Builder.addUnion_eq] at hu
  obtain ⟨hst3, hun, hrev3, -⟩ := Builder.addSpec_ok hu
  rw [Builder.addEmpty_eq] at he
  obtain ⟨hst4, hen, hrev4, -⟩ := Builder.addSpec_ok he
  obtain ⟨hs5, hr5, -⟩ := Builder.patch_meta hp1
  obtain ⟨hs6, hr6, -⟩ := Builder.patch_meta hp2
  obtain ⟨hs7, hr7, -⟩ := Builder.patch_meta hp3
  obtain ⟨hs8, hr8, -⟩ := Builder.patch_meta hp4
  have hsz3 : s3.states.size = s2.states.size + 1 := by simp [hst3]
  have hsz4 : s4.states.size = s3.states.size + 1 := by simp [hst4]
  have hs8def : s8.states = Builder.patchAt (Builder.patchAt (Builder.patchAt (Builder.patchAt s4.states un first.start)
      first.end en) un second.start) second.end en := by rw [hs8, hs7, hs6, hs5]
  have hsz8 : s8.states.size = s4.states.size := by rw [hs8def]; simp [Builder.patchAt_size]
  have hfe := C0.end_mem
  have hfs := C0.start_mem
  have hse := C1.end_mem
  have hss := C1.start_mem
  have hg0 := C0.grows
  have hg1 := C1.grows
  unfold Builder.InRange at hfe hfs hse hss
  have hs3f : ∀ u, u < s2.states.size → s3.states[u]? = s2.states[u]? := by
    intro u hu'; rw [hst3]; exact Builder.push_lt_aux hu'
  have hs4f : ∀ u, u < s3.states.size → s4.states[u]? = s3.states[u]? := by
    intro u hu'; rw [hst4]; exact Builder.push_lt_aux hu'
  have hs4g : ∀ u, u < s2.states.size → s4.states[u]? = s2.states[u]? := fun u hu' => by
    rw [hs4f u (by omega), hs3f u hu']
  -- the loop
  have hbase : AltG Esc un en s4 s8 s8 := by
    refine ⟨by omega, ?_, ⟨2, Nat.le_refl _, ?_⟩, ?_, fun u _ _ => rfl, ?_, ?_⟩
    · rw [hr8, hr7, hr6, hr5, hrev4, hrev3, C1.reverse_eq]; exact hrev1
    · rw [hs8def]
      have a3 : Builder.UnionN s3.states un.asUsize 0 := by
        rw [hun]; exact Builder.UnionN.push_new (W := s2.states) (Or.inl hst3)
      have a4 : Builder.UnionN s4.states un.asUsize 0 := a3.congr (hs4f _ (by omega))
      exact ((((a4.patch_self first.start).patch_ne (f := first.end) (by omega) en).patch_self second.start).patch_ne
        (f := second.end) (by omega) en)
    · rw [hs8def, Builder.patch2_ne (by omega) (by omega), Builder.patch2_ne (by omega) (by omega), hst4, hen,
        Array.getElem?_push_size]
    · intro x hx; exfalso; have := hx.1; have := hx.2; omega
    · intro u hu1 hu2; omega
  have hit2 : 2 ≤ it.size := by
    have := (Array.getElem?_eq_some_iff.1 h1).1; omega
  rw [Subarray.forIn_eq_forIn_toList, toSubarray_two it hit2] at hloop
  have hstep : ∀ (i : Nat) (m : BuilderM ThompsonRef) (b : PUnit) (st : Builder), (it.toList.drop 2)[i]? = some m →
      AltG Esc un en s4 s8 st → ∀ r' st', (fun (m : BuilderM ThompsonRef) (_ : PUnit) => (do
        let compiled ← m
        Builder.patch un compiled.start
        Builder.patch compiled.end en
        pure (ForInStep.yield PUnit.unit) : BuilderM (ForInStep PUnit))) m b st = .ok (r', st') →
      ∃ b', r' = .yield b' ∧ AltG Esc un en s4 s8 st' := by
    intro i m b st hmem hP r' st' hf'
    have hmem' : it[2 + i]? = some m := by
      rw [List.getElem?_drop] at hmem
      simpa using hmem
    obtain ⟨hx, hA⟩ := altG_step Esc un en s4 s8 (fun y hy => by have := hEsc y hy; omega) (by omega) (by omega)
      (by omega) m (fun a a' ra hr hrun => hit (2 + i) m a a' ra hmem' hr hrun) hP hf'
    exact ⟨PUnit.unit, hx, hA⟩
  have hfin := Builder.forIn_list_ok
    (fun (m : BuilderM ThompsonRef) (_ : PUnit) => (do
      let compiled ← m
      Builder.patch un compiled.start
      Builder.patch compiled.end en
      pure (ForInStep.yield PUnit.unit) : BuilderM (ForInStep PUnit)))
    (fun i _ st => AltG Esc un en s4 s8 st) (it.toList.drop 2) hstep
    (it.toList.drop 2) 0 PUnit.unit s8 _ s'
    (fun j => by simp) hbase hloop
  obtain ⟨hle, hrevF, ⟨k, hk, hUk⟩, hen', hd, hE, hFc⟩ := hfin
  -- the final array
  intro t ht
  show Builder.GotoEndsIn (Builder.patchAt s'.states en t) s.states.size s'.states.size
  have hUW := hUk.patch_ne (f := en) (by omega) t
  have hEnR : Builder.GotoReach (Builder.patchAt s'.states en t) s.states.size s'.states.size en := by
    refine Builder.GotoReach.ofLeave (y := t) ⟨by omega, by omega⟩ ?_ ht
    unfold Builder.gotoAt
    rw [Builder.patchAt_getElem?, Builder.ifPos rfl, hen']
    rfl
  have hMid : ∀ u, u < s4.states.size → u ≠ un.asUsize → s'.states[u]? = s8.states[u]? := hd
  intro x hx
  have hxlo := hx.1
  have hxhi := hx.2
  by_cases hxr : s4.states.size ≤ x.asUsize
  · -- the later members
    refine Builder.GotoEndsIn.lift (W' := s'.states) (a := s4.states.size) (b := s'.states.size) (lo := s.states.size)
      ⟨by omega, Nat.le_refl _⟩ hE ?_ ?_ x ⟨hxr, hxhi⟩
    · intro u hu1 hu2
      rw [Builder.patchAt_getElem?, Builder.ifNeg (by omega)]
    · intro z y hz hy hny
      obtain ⟨stt, hstt, hgs⟩ := Option.bind_eq_some_iff.1 hy
      have hstt' : s'.states[z.asUsize]? = some stt := by
        rw [Builder.patchAt_getElem?, Builder.ifNeg (by have := hz.1; omega)] at hstt
        exact hstt
      rcases hFc z.asUsize hz.1 hz.2 stt hstt' y (Builder.goto_mem_succs hgs) with h | h | h
      · exact absurd h hny
      · subst h; exact Or.inr hEnR
      · left; intro h'; have := hEsc y h; have := h'.1; omega
  by_cases hxu : x.asUsize = un.asUsize
  · refine Builder.GotoReach.ofNone hx ?_
    unfold Builder.gotoAt
    rw [hxu]
    exact hUW.goto_none (by omega)
  by_cases hxe : x.asUsize = en.asUsize
  · have : x = en := Builder.StateID.ext_asUsize' hxe
    subst this; exact hEnR
  by_cases hx1 : x.asUsize < s1.states.size
  · -- the first member
    have key : ∀ u, s.states.size ≤ u → u < s1.states.size →
        s'.states[u]? = (Builder.patchAt s1.states first.end en)[u]? := by
      intro u hu1 hu2
      rw [hMid u (by omega) (by omega), hs8def]
      simp only [Builder.patchAt_getElem?, show ¬ second.end.asUsize = u by omega, show ¬ un.asUsize = u by omega,
        ite_false]
      rw [hs4g u (by omega), C1.frame u hu2]
    refine Builder.GotoEndsIn.lift (W' := Builder.patchAt s1.states first.end en) (a := s.states.size)
      (b := s1.states.size) (lo := s.states.size) (hi := s'.states.size) ⟨Nat.le_refl _, by omega⟩
      (C0.goto en (fun h' => by have := h'.2; omega)) ?_ ?_ x ⟨hxlo, hx1⟩
    · intro u hu1 hu2
      rw [Builder.patchAt_getElem?, Builder.ifNeg (by omega), key u hu1 hu2]
    · intro z y hz hy hny
      obtain ⟨stt, hstt, hgs⟩ := Option.bind_eq_some_iff.1 hy
      have hstt' : (Builder.patchAt s1.states first.end en)[z.asUsize]? = some stt := by
        rw [Builder.patchAt_getElem?, Builder.ifNeg (by have := hz.2; omega), key z.asUsize hz.1 hz.2] at hstt
        exact hstt
      rcases C0.gcl en z.asUsize hz.1 hz.2 stt hstt' y (Builder.goto_mem_succs hgs) with h | h | h
      · exact absurd h hny
      · subst h; exact Or.inr hEnR
      · left; intro h'; have := hEsc y h; have := h'.1; omega
  · -- the second member
    have key : ∀ u, s1.states.size ≤ u → u < s2.states.size →
        s'.states[u]? = (Builder.patchAt s2.states second.end en)[u]? := by
      intro u hu1 hu2
      rw [hMid u (by omega) (by omega), hs8def]
      simp only [Builder.patchAt_getElem?, show ¬ first.end.asUsize = u by omega, show ¬ un.asUsize = u by omega,
        ite_false]
      rw [hs4g u (by omega)]
    refine Builder.GotoEndsIn.lift (W' := Builder.patchAt s2.states second.end en) (a := s1.states.size)
      (b := s2.states.size) (lo := s.states.size) (hi := s'.states.size) ⟨by omega, by omega⟩
      (C1.goto en (fun h' => by have := h'.2; omega)) ?_ ?_ x ⟨by omega, by omega⟩
    · intro u hu1 hu2
      rw [Builder.patchAt_getElem?, Builder.ifNeg (by omega), key u hu1 hu2]
    · intro z y hz hy hny
      obtain ⟨stt, hstt, hgs⟩ := Option.bind_eq_some_iff.1 hy
      have hstt' : (Builder.patchAt s2.states second.end en)[z.asUsize]? = some stt := by
        rw [Builder.patchAt_getElem?, Builder.ifNeg (by have := hz.2; omega), key z.asUsize hz.1 hz.2] at hstt
        exact hstt
      rcases C1.gcl en z.asUsize hz.1 hz.2 stt hstt' y (Builder.goto_mem_succs hgs) with h | h | h
      · exact absurd h hny
      · subst h; exact Or.inr hEnR
      · left; intro h'; have := hEsc y h; have := h'.1; omega

end Compiler
end P20_13t2_13


section P20_13t2_14
/-- Only sparse states were pushed, and nothing below changed. -/
def Builder.Spar (s s' : Builder) : Prop :=
  s.states.size ≤ s'.states.size ∧ (∀ u, u < s.states.size → s'.states[u]? = s.states[u]?) ∧
    s'.reverse = s.reverse ∧
    ∀ u, s.states.size ≤ u → u < s'.states.size → ∃ ts, s'.states[u]? = some (.sparse ts)

namespace Builder

theorem Spar.refl (s : Builder) : Spar s s :=
  ⟨Nat.le_refl _, fun _ _ => rfl, rfl, fun u h1 h2 => by omega⟩

theorem Spar.trans {a b c : Builder} (h1 : Spar a b) (h2 : Spar b c) : Spar a c := by
  obtain ⟨g1, f1, r1, n1⟩ := h1
  obtain ⟨g2, f2, r2, n2⟩ := h2
  refine ⟨by omega, fun u hu => by rw [f2 u (by omega), f1 u hu], by rw [r2, r1], fun u hu1 hu2 => ?_⟩
  by_cases hl : u < b.states.size
  · rw [f2 u hl]; exact n1 u hu1 hl
  · exact n2 u (by omega) hu2

theorem RT_Spar : RT Spar := ⟨Spar.refl, Spar.trans⟩

theorem addSparse_spar (ts : Array Transition) : PresBy Spar (Builder.addSparse ts) := by
  intro s id s' h
  rw [addSparse_eq] at h
  obtain ⟨h1, h2, h3, -⟩ := addSpec_ok h
  refine ⟨by simp [h1], fun u hu => by rw [h1]; exact push_lt_aux hu, h3, fun u hu1 hu2 => ?_⟩
  have : u = s.states.size := by simp [h1] at hu2; omega
  subst this
  exact ⟨ts, by rw [h1, Array.getElem?_push_size]⟩

end Builder

section P20_13t2spar
open Builder (PresBy RT_Spar Spar)

syntax "spar" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| spar) => `(tactic| first
    | with_reducible assumption
    | with_reducible exact PresBy.pure RT_Spar _
    | with_reducible exact Builder.addSparse_spar _
    | (with_reducible refine PresBy.bind RT_Spar ?_ (fun _ => ?_) <;> spar)
    | (with_reducible refine PresBy.forIn_array RT_Spar _ _ _ (fun _ _ _ => ?_); spar)
    | (split <;> spar)
    | (dsimp +zetaHave only; spar))

namespace Compiler

theorem Utf8Compiler.compile_spar (self : Utf8Compiler) (node : Array Transition) :
    PresBy Spar (self.compile node) := by
  unfold Utf8Compiler.compile
  spar

theorem Utf8Compiler.compileFrom_loop_spar (k : Nat) : ∀ (n : Nat) (self : Utf8Compiler) (next : StateID),
    self.uncompiled.size ≤ n →
    PresBy Spar (forIn (m := BuilderM) Lean.Loop.mk (self, next) (Utf8Compiler.compileFromBody k)) := by
  intro n
  induction n with
  | zero =>
    intro self next hn s r s' h
    simp only [ForIn.forIn] at h
    rw [Lean.Loop.forIn_eq_of_monadTail, bind_ok] at h
    obtain ⟨st, s1, h1, h2⟩ := h
    have hc : ¬ (k + 1 < self.uncompiled.size) := by omega
    simp only [Utf8Compiler.compileFromBody, hc, ↓reduceIte] at h1
    rw [pure_ok] at h1
    obtain ⟨rfl, rfl⟩ := h1
    simp only [] at h2
    rw [pure_ok] at h2
    obtain ⟨rfl, rfl⟩ := h2
    exact Builder.Spar.refl _
  | succ n ih =>
    intro self next s r s' hn h
    simp only [ForIn.forIn] at h
    rw [Lean.Loop.forIn_eq_of_monadTail, bind_ok] at h
    obtain ⟨st, s1, h1, h2⟩ := h
    by_cases hc : k + 1 < self.uncompiled.size
    · simp only [Utf8Compiler.compileFromBody, hc, ↓reduceIte] at h1
      rw [bind_ok] at h1
      obtain ⟨⟨id, u2⟩, s2, h3, h4⟩ := h1
      rw [pure_ok] at h4
      obtain ⟨rfl, rfl⟩ := h4
      simp only [] at h2
      have hk := Utf8Compiler.compile_keeps h3
      have hsz : u2.uncompiled.size ≤ n := by
        rw [hk]; simp only [Utf8Compiler.popFreeze, Array.size_pop]; omega
      exact Builder.Spar.trans (Utf8Compiler.compile_spar _ _ _ _ _ h3) (ih _ _ hsz _ _ _ h2)
    · simp only [Utf8Compiler.compileFromBody, hc, ↓reduceIte] at h1
      rw [pure_ok] at h1
      obtain ⟨rfl, rfl⟩ := h1
      simp only [] at h2
      rw [pure_ok] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact Builder.Spar.refl _

theorem Utf8Compiler.compileFrom_spar (self : Utf8Compiler) (fromIdx : Nat) :
    PresBy Spar (self.compileFrom fromIdx) := by
  unfold Utf8Compiler.compileFrom
  refine PresBy.bind Builder.RT_Spar ?_ (fun _ => PresBy.pure Builder.RT_Spar _)
  exact Utf8Compiler.compileFrom_loop_spar fromIdx _ _ _ (Nat.le_refl _)

macro_rules
  | `(tactic| spar) => `(tactic| first
    | with_reducible exact Utf8Compiler.compile_spar _ _
    | with_reducible exact Utf8Compiler.compileFrom_spar _ _)

theorem Utf8Compiler.add_spar (self : Utf8Compiler) (ranges : Array Utf8.Utf8Range) :
    PresBy Spar (self.add ranges) := by
  unfold Utf8Compiler.add
  spar

theorem Utf8Compiler.finish_spar (self : Utf8Compiler) : PresBy Spar self.finish := by
  unfold Utf8Compiler.finish
  spar

macro_rules
  | `(tactic| spar) => `(tactic| first
    | with_reducible exact Utf8Compiler.add_spar _ _
    | with_reducible exact Utf8Compiler.finish_spar _)

end Compiler
end P20_13t2spar
end P20_13t2_14


section P20_13t2_15
open Builder (PresBy RT_Spar Spar)
namespace Compiler

theorem cUnicodeClass_goto (cls : ClassUnicode) {s s' : Builder} {r : ThompsonRef} (hrev : s.reverse = false)
    (hSk : Builder.Skel s s' r) (h : cUnicodeClass cls s = .ok (r, s')) :
    Builder.GotoFrag s'.states r s.states.size s'.states.size := by
  by_cases hasc : cls.isAscii = true
  · rw [cUnicodeClass_ascii cls hasc] at h
    exact cByteClass_goto _ h
  have hasc' : cls.isAscii = false := by simpa using hasc
  unfold cUnicodeClass at h
  simp only [hasc', Bool.false_eq_true, ↓reduceIte] at h
  rw [bind_ok] at h
  obtain ⟨rv, s1, hrv, h⟩ := h
  rw [isReverse_run] at hrv
  obtain ⟨hrv1, hrv2⟩ := Prod.mk.inj (Except.ok.inj hrv)
  subst hrv2
  have hrv3 : rv = false := by rw [← hrv1]; exact hrev
  subst hrv3
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  rw [bind_ok] at h
  obtain ⟨u, s2, hnew, h⟩ := h
  rw [bind_ok] at h
  obtain ⟨u3, s3, hloop, hfin⟩ := h
  obtain ⟨-, n2, -, -, -, -, -⟩ := Utf8Compiler.new_spec hnew
  have hS1 := (PresBy.forIn_array Builder.RT_Spar cls.ranges u _ (by intro a ha b; spar)) s2 u3 s3 hloop
  have hS2 := Utf8Compiler.finish_spar u3 s3 r s' hfin
  have hS := Builder.Spar.trans hS1 hS2
  have hsz2 : s2.states.size = s.states.size + 1 := by rw [n2]; simp
  have hend := hSk.end_mem
  have hns := hSk.end_not_sparse
  unfold Builder.InRange at hend
  have hre : r.end.asUsize = s.states.size := by
    by_cases hq : r.end.asUsize = s.states.size
    · exact hq
    · exfalso
      obtain ⟨ts, hts⟩ := hS.2.2.2 r.end.asUsize (by omega) hend.2
      exact hns ts hts
  apply Builder.GotoFrag.of_shape
  intro u hu1 hu2 hne
  obtain ⟨ts, hts⟩ := hS.2.2.2 u (by omega) hu2
  unfold Builder.gotoN
  rw [hts]
  rfl

end Compiler
end P20_13t2_15


section P20_13t2_16
namespace Compiler

theorem cLiteral_goto (bytes : ByteArray) {s s' : Builder} {r : ThompsonRef} (hrev : s.reverse = false)
    (h : cLiteral bytes s = .ok (r, s')) :
    Builder.GotoFrag s'.states r s.states.size s'.states.size := by
  unfold cLiteral at h
  refine cConcat_goto _ _ (fun i _ a a' ra _ hrun => ?_) hrev h
  have hc := cRange_compiled (default : LookMatcher) ByteArray.empty 0 _ _ hrun
  exact ⟨Builder.Skel.of_compiled hc, cRange_goto _ _ hrun⟩

end Compiler

section P20_13t2b_1

/-- `c` on a well formed HIR, in a forward builder under a forward configuration: the `goto` invariant of the
fragment (the induction of `c_hir`, `c_pre`). -/
theorem Compiler.c_goto (comp : Compiler) (hrevc : comp.config.getReverse = false) (expr : Hir) (hwf : expr.WF)
    {s s' : Builder} {r : ThompsonRef} (hrev : s.reverse = false) (h : comp.c expr s = .ok (r, s')) :
    Builder.GotoFrag s'.states r s.states.size s'.states.size := by
  induction hwf generalizing s s' r with
  | empty =>
    rw [Compiler.c.eq_1] at h
    exact Compiler.cEmpty_goto h
  | literal lit =>
    rw [Compiler.c.eq_2] at h
    exact Compiler.cLiteral_goto _ hrev h
  | classBytes cls hc =>
    rw [Compiler.c.eq_3] at h
    exact Compiler.cByteClass_goto _ h
  | classUnicode cls hc =>
    have hC := Compiler.c_hir comp (default : LookMatcher) ByteArray.empty 0 hrevc _ (Hir.WF.classUnicode cls hc) hrev h
    rw [Compiler.c.eq_4] at h
    exact Compiler.cUnicodeClass_goto cls hrev (Builder.Skel.of_compiled hC.1) h
  | look l =>
    rw [Compiler.c.eq_5] at h
    exact Compiler.cLook_goto _ hrev h
  | repetition rep hm hsub ih =>
    rw [Compiler.c.eq_6] at h
    exact Compiler.cRepetition_goto comp (default : LookMatcher) ByteArray.empty 0 rep (Properties.repetition rep) hm
      (fun a a' ra hr hrun => ⟨Compiler.c_hir comp default ByteArray.empty 0 hrevc _ hsub hr hrun, ih hr hrun⟩) hrev h
  | capture cap hsub ih =>
    obtain ⟨index, name, sub⟩ := cap
    rw [Compiler.c.eq_7] at h
    exact Compiler.cCap_goto_gen comp index name sub
      (fun a a' ra hr hrun => ⟨Builder.Skel.of_compiled
        (Compiler.c_hir comp default ByteArray.empty 0 hrevc _ hsub hr hrun).1, ih hr hrun⟩) hrev h
  | concat subs hsubs ih =>
    rw [Compiler.c.eq_8] at h
    refine Compiler.cConcat_goto subs.size _ (fun i hi a a' ra hr hrun => ?_) hrev h
    simp only [hi, ↓reduceDIte] at hrun
    have hmem := Array.mem_toList_iff.2 (Array.getElem_mem hi)
    exact ⟨Builder.Skel.of_compiled (Compiler.c_hir comp default ByteArray.empty 0 hrevc _ (hsubs _ hmem) hr hrun).1,
      ih subs[i] hmem hr hrun⟩
  | alternation subs hsubs ih =>
    rw [Compiler.c.eq_9] at h
    rw [Compiler.cAltSlice.eq_1] at h
    split at h
    · refine Compiler.cAltIter_goto_gen (subs.map comp.c) (fun _ => False) ?_ hrev (fun y hy => hy.elim) h
      intro i m a a' ra hm hr hrun
      have hi : i < subs.size := by
        have := (Array.getElem?_eq_some_iff.1 hm).1
        simpa using this
      have : m = comp.c subs[i] := by
        rw [Array.getElem?_map, Array.getElem?_eq_getElem hi] at hm
        exact (Option.some.inj hm).symm
      subst this
      have hmem := Array.mem_toList_iff.2 (Array.getElem_mem hi)
      exact Builder.MemP.of_skel (Builder.Skel.of_compiled
        (Compiler.c_hir comp default ByteArray.empty 0 hrevc _ (hsubs _ hmem) hr hrun).1) (ih subs[i] hmem hr hrun)
    · rename_i hcond
      simp only [hrevc, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨t, hw, hr, hacc, hc⟩ := Compiler.trieAlt (Array.filterMap Compiler.altLit subs) h
      exact LiteralTrie.compile_goto t hw hc


/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.Compiler.c_goto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Compiler.c_goto

/-- `cCap 0 none e`, the pattern's fragment inside `compilePattern`: the capture arm of `c_goto`. -/
theorem Compiler.cCap_goto (comp : Compiler) (e : Hir) (hwf : e.WF) (hrevc : comp.config.getReverse = false)
    {s s' : Builder} {r : ThompsonRef} (hrev : s.reverse = false) (h : comp.cCap 0 none e s = .ok (r, s')) :
    Builder.GotoFrag s'.states r s.states.size s'.states.size := by
  exact Compiler.cCap_goto_gen comp 0 none e
    (fun a a' ra hr hrun => ⟨Builder.Skel.of_compiled
      (Compiler.c_hir comp (default : LookMatcher) ByteArray.empty 0 hrevc e hwf hr hrun).1,
      Compiler.c_goto comp hrevc e hwf hr hrun⟩) hrev h


/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.Compiler.cCap_goto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Compiler.cCap_goto

end P20_13t2b_1

/-- The unanchored prefix `(?s-u:.)*?` (`unanchoredPrefix_compiled`, P20.13g): the same invariant. -/
theorem Compiler.unanchoredPrefix_goto (comp : Compiler) {s s' : Builder} {r : ThompsonRef}
    (hrev : s.reverse = false) (h : comp.cAtLeast (Hir.dot .anyByte) false 0 s = .ok (r, s')) :
    Builder.GotoFrag s'.states r s.states.size s'.states.size := by
  obtain ⟨cls, hcls, p, hdot⟩ := Compiler.dot_anyByte
  have hit : Compiler.HitCG comp (default : LookMatcher) ByteArray.empty 0 (Hir.dot .anyByte) := by
    intro a a' ra _ hc
    rw [hdot] at hc ⊢
    rw [Compiler.c.eq_def] at hc
    exact ⟨Compiler.cByteClass_hir _ _ _ cls p
      ⟨fun r hr => by simp [hcls] at hr; subst hr; simp [UInt8.le_iff_toNat_le],
       fun k hk => by simp [hcls] at hk⟩ hc, Compiler.cByteClass_goto _ hc⟩
  exact Compiler.cAtLeast_goto comp _ _ _ (Hir.dot .anyByte) false 0 p hit hrev h

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.Compiler.unanchoredPrefix_goto' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Compiler.unanchoredPrefix_goto
end P20_13t2_16


section P20_13t2b_2

/-- A pattern's compilation, whose `end` is a `match` state: the chains of its range end inside it or leave it. -/
theorem Compiler.compilePattern_goto (comp : Compiler) (e : Hir) (hwf : e.WF)
    (hrevc : comp.config.getReverse = false) {s s' : Builder} {r : ThompsonRef} (hrev : s.reverse = false)
    (hpat : s.patternId = none) (h : comp.compilePattern e s = .ok (r, s')) :
    Builder.GotoEndsIn s'.states s.states.size s'.states.size := by
  unfold Compiler.compilePattern at h
  rw [Compiler.bind_ok] at h
  obtain ⟨pid, s1, h1, h⟩ := h
  rw [Compiler.bind_ok] at h
  obtain ⟨one, s2, h2, h⟩ := h
  rw [Compiler.bind_ok] at h
  obtain ⟨mid, s3, h3, h⟩ := h
  rw [Compiler.bind_ok] at h
  obtain ⟨u4, s4, h4, h⟩ := h
  rw [Compiler.bind_ok] at h
  obtain ⟨pid', s5, h5, h⟩ := h
  rw [Compiler.pure_ok] at h
  obtain ⟨hr, hs5⟩ := h
  subst hr; subst hs5
  obtain ⟨hpid, hpidsz, hs1⟩ := Builder.startPattern_ok hpat h1
  have hs1st : s1.states = s.states := by rw [hs1]
  have hs1rev : s1.reverse = false := by rw [hs1]; exact hrev
  have CC := (Compiler.cCap_hir comp (default : LookMatcher) ByteArray.empty 0 0 none e e.properties
    (fun a a' ra hr hrun => Compiler.c_hir comp default ByteArray.empty 0 hrevc e hwf hr hrun) hs1rev h2)
  have GF := Compiler.cCap_goto comp e hwf hrevc hs1rev h2
  obtain ⟨hPat2, hSP2, hMF⟩ := Compiler.cCap_pre comp e hwf hrevc hs1rev h2
  have hpat2 : s2.patternId = some pid := by rw [hPat2, hs1]
  obtain ⟨hs3st, hmid, hrev3, hlm3, hpat3, hsp3⟩ := Builder.addMatch_ok hpat2 h3
  have hfrag := CC.1.frag
  have hg := CC.1.grows
  have hend := hfrag.end_mem
  have hlo : s1.states.size = s.states.size := by rw [hs1st]
  unfold Builder.InRange at hend
  rw [hs1st] at hg hend
  have hns : ∀ ts, s3.states[one.end.asUsize]? ≠ some (Builder.State.sparse ts) := by
    intro ts hc
    rw [hs3st, Array.getElem?_push, Builder.ifNeg (by omega)] at hc
    exact hfrag.end_not_sparse ts hc
  obtain ⟨hs4st, hrev4, hlm4⟩ := Builder.patch_ok hns h4
  obtain ⟨hpat4, hsp4⟩ := Builder.patch_fields h4
  have hpat4' : s4.patternId = some pid := by rw [hpat4, hpat3, hpat2]
  have hs'def := Builder.finishPattern_ok hpat4' h5
  have hs'st : s'.states = Builder.patchAt (s2.states.push (Builder.State.match pid)) one.end mid := by
    rw [hs'def]; simp only []; rw [hs4st, hs3st]
  have hsz' : s'.states.size = s2.states.size + 1 := by
    rw [hs'st, Builder.patchAt_size]; simp
  have hmidne : one.end.asUsize ≠ mid.asUsize := by omega
  rw [hlo] at GF
  have hmid_out : ¬ Builder.InRange s.states.size s2.states.size mid := by
    unfold Builder.InRange; omega
  have GE := GF mid hmid_out
  have hmatch : s'.states[mid.asUsize]? = some (Builder.State.match pid) := by
    rw [hs'st, Builder.patchAt_getElem?, Builder.ifNeg hmidne, Array.getElem?_push, Builder.ifPos hmid]
  have hagr : ∀ u, u < s2.states.size →
      s'.states[u]? = (Builder.patchAt s2.states one.end mid)[u]? := by
    intro u hu
    have hne : u ≠ s2.states.size := by omega
    simp only [hs'st, Builder.patchAt_getElem?, Array.getElem?_push, hne, ↓reduceIte]
  have hgm : ∀ y : StateID, y.asUsize = s2.states.size → Builder.gotoAt s'.states y = none := by
    intro y hy
    unfold Builder.gotoAt
    rw [hy, ← hmid, hmatch]
    rfl
  intro x hx
  by_cases hxm : x.asUsize = s2.states.size
  · exact Builder.GotoReach.ofNone hx (hgm x hxm)
  · refine Builder.GotoEndsIn.lift (W' := Builder.patchAt s2.states one.end mid) (a := s.states.size)
      (b := s2.states.size) (lo := s.states.size) (hi := s'.states.size) ⟨Nat.le_refl _, by omega⟩ GE
      (fun u _ h2 => hagr u h2) ?_ x ⟨hx.1, by have := hx.2; omega⟩
    intro z y hz hy hny
    by_cases hym : y.asUsize = s2.states.size
    · exact Or.inr (Builder.GotoReach.ofNone ⟨by omega, by omega⟩ (hgm y hym))
    · left
      intro h'
      have := h'.1
      have := h'.2
      have := hny
      unfold Builder.InRange at hny
      omega


/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.Compiler.compilePattern_goto' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Compiler.compilePattern_goto

end P20_13t2b_2


section P20_13t2b_alt
namespace Builder

/-- A member of `cAltIter_goto`'s alternation: the states below were kept, the range holds the fragment's start,
its `end` is a `match` state (so patching it changes nothing), the chains of its range end or leave it, and its
edges stay in its range or are `Esc`. -/
structure MemM (Esc : StateID → Prop) (s s' : Builder) (r : ThompsonRef) : Prop where
  grows : s.states.size ≤ s'.states.size
  frame : ∀ u, u < s.states.size → s'.states[u]? = s.states[u]?
  reverse_eq : s'.reverse = s.reverse
  start_mem : InRange s.states.size s'.states.size r.start
  end_match : ∃ pid, s'.states[r.end.asUsize]? = some (.match pid)
  goto : GotoEndsIn s'.states s.states.size s'.states.size
  edges : ∀ u st, s.states.size ≤ u → u < s'.states.size → s'.states[u]? = some st →
    ∀ n ∈ st.succs, InRange s.states.size s'.states.size n ∨ Esc n

/-- Patching a `match` state leaves the array as it was. -/
theorem patchAt_id_of_match {sts : Array Builder.State} {f t : StateID} {pid : PatternID}
    (h : sts[f.asUsize]? = some (Builder.State.match pid)) : patchAt sts f t = sts :=
  Array.ext_getElem? (fun u => patchAt_match h u)

/-- A fragment whose `end` is a `match` state: its `goto` invariant is the chains of its range. -/
theorem GotoFrag.of_match {W : Array Builder.State} {r : ThompsonRef} {lo hi : Nat}
    (hm : ∃ pid, W[r.end.asUsize]? = some (Builder.State.match pid)) (h : GotoEndsIn W lo hi) :
    GotoFrag W r lo hi := by
  intro t _
  obtain ⟨pid, hp⟩ := hm
  exact h.congr (fun u _ _ => patchAt_match hp u)

end Builder

namespace Compiler

theorem altG_stepM (Esc : StateID → Prop) (un en : StateID) (s4 s8 : Builder)
    (hEsc : ∀ y, Esc y → y.asUsize < s4.states.size) (hen : en.asUsize < s4.states.size)
    (hun : un.asUsize < s4.states.size) (hne : un.asUsize ≠ en.asUsize)
    (m : BuilderM ThompsonRef)
    (hmem : ∀ (a a' : Builder) (ra : ThompsonRef), a.reverse = false → m a = .ok (ra, a') →
      Builder.MemM Esc a a' ra)
    {st st' : Builder} {x : ForInStep PUnit} (hM : AltG Esc un en s4 s8 st)
    (hf : (do
        let compiled ← m
        Builder.patch un compiled.start
        Builder.patch compiled.end en
        pure (ForInStep.yield PUnit.unit) : BuilderM (ForInStep PUnit)) st = .ok (x, st')) :
    x = .yield PUnit.unit ∧ AltG Esc un en s4 s8 st' := by
  obtain ⟨hle, hrev, ⟨k, hk, hUk⟩, hen', hd, hE, hF⟩ := hM
  rw [bind_ok] at hf
  obtain ⟨c, st2, hc, hf⟩ := hf
  rw [bind_ok] at hf
  obtain ⟨_, st3, hq1, hf⟩ := hf
  rw [bind_ok] at hf
  obtain ⟨_, st', hq2, hf⟩ := hf
  rw [pure_ok] at hf
  obtain ⟨hx, hst'⟩ := hf
  subst hx; subst hst'
  have hMem := hmem st st2 c hrev hc
  obtain ⟨hs3, hr3, -⟩ := Builder.patch_meta hq1
  obtain ⟨hs4, hr4, -⟩ := Builder.patch_meta hq2
  have hF' : st'.states = Builder.patchAt (Builder.patchAt st2.states un c.start) c.end en := by
    rw [hs4, hs3]
  have hsz : st'.states.size = st2.states.size := by rw [hF']; simp [Builder.patchAt_size]
  have hg := hMem.grows
  obtain ⟨pid, hpid⟩ := hMem.end_match
  have hunst : un.asUsize ≠ c.end.asUsize := by
    intro heq
    have h1 : st2.states[un.asUsize]? = st.states[un.asUsize]? := hMem.frame _ (by omega)
    have h2 : st2.states[c.end.asUsize]? = st.states[un.asUsize]? := by rw [← heq]; exact h1
    rw [hpid] at h2
    rcases hUk with ⟨a, ha, _⟩ | ⟨a, ha, _⟩
    · rw [ha] at h2; cases h2
    · rw [ha] at h2; cases h2
  have hPt : ∀ u, st'.states[u]? = (Builder.patchAt st2.states un c.start)[u]? := fun u => by
    rw [hF']
    exact Builder.patchAt_match (by rw [Builder.patchAt_getElem?, Builder.ifNeg hunst]; exact hpid) u
  refine ⟨rfl, by omega, by rw [hr4, hr3, hMem.reverse_eq]; exact hrev, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨k + 1, by omega, ?_⟩
    exact (((hUk.congr (hMem.frame _ (by omega))).patch_self c.start)).congr (hPt _)
  · rw [hPt, Builder.patchAt_getElem?, Builder.ifNeg hne, hMem.frame _ (by omega)]
    exact hen'
  · intro u hu hu'
    rw [hPt, Builder.patchAt_getElem?, Builder.ifNeg (fun h => hu' h.symm), hMem.frame _ (by omega)]
    exact hd u hu hu'
  · -- the chains
    have hRm : ∀ x, Builder.InRange s4.states.size st.states.size x →
        Builder.GotoReach st'.states s4.states.size st'.states.size x := by
      refine Builder.GotoEndsIn.lift (W' := st.states) ⟨Nat.le_refl _, by omega⟩ hE ?_ ?_
      · intro u hu1 hu2
        rw [hPt, Builder.patchAt_getElem?, Builder.ifNeg (by omega), hMem.frame _ hu2]
      · intro z y hz hy hny
        obtain ⟨stt, hstt, hgs⟩ := Option.bind_eq_some_iff.1 hy
        have hstt' : st.states[z.asUsize]? = some stt := by
          rw [hPt, Builder.patchAt_getElem?, Builder.ifNeg (by have := hz.1; omega), hMem.frame _ hz.2] at hstt
          exact hstt
        rcases hF z.asUsize hz.1 hz.2 stt hstt' y (Builder.goto_mem_succs hgs) with h | h | h
        · exact absurd h hny
        · left; subst h; intro h'; have := h'.1; omega
        · left; intro h'; have := hEsc y h; have := h'.1; omega
    have hBl : ∀ x, Builder.InRange st.states.size st2.states.size x →
        Builder.GotoReach st'.states s4.states.size st'.states.size x := by
      refine Builder.GotoEndsIn.lift (W' := st2.states) (a := st.states.size)
        (b := st2.states.size) ⟨hle, by omega⟩ hMem.goto ?_ ?_
      · intro u hu1 hu2
        rw [hPt, Builder.patchAt_getElem?, Builder.ifNeg (by omega)]
      · intro z y hz hy hny
        obtain ⟨stt, hstt, hgs⟩ := Option.bind_eq_some_iff.1 hy
        have hstt' : st2.states[z.asUsize]? = some stt := by
          rw [hPt, Builder.patchAt_getElem?, Builder.ifNeg (by have := hz.1; omega)] at hstt
          exact hstt
        rcases hMem.edges z.asUsize stt hz.1 hz.2 hstt' y (Builder.goto_mem_succs hgs) with h | h
        · exact absurd h hny
        · left; intro h'; have := hEsc y h; have := h'.1; omega
    intro x hx
    by_cases hxl : x.asUsize < st.states.size
    · exact hRm x ⟨hx.1, hxl⟩
    · exact hBl x ⟨by omega, by have := hx.2; omega⟩
  · intro u hu1 hu2 stt hstt n hn
    rw [hsz] at hu2
    by_cases hul : u < st.states.size
    · rw [hPt, Builder.patchAt_getElem?, Builder.ifNeg (by omega), hMem.frame _ hul] at hstt
      rcases hF u hu1 hul stt hstt n hn with h | h | h
      · exact Or.inl ⟨h.1, by have := h.2; omega⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · have hstt' : st2.states[u]? = some stt := by
        rw [hPt, Builder.patchAt_getElem?, Builder.ifNeg (by omega)] at hstt
        exact hstt
      rcases hMem.edges u stt (by omega) hu2 hstt' n hn with h | h
      · exact Or.inl ⟨by have := h.1; omega, by have := h.2; omega⟩
      · exact Or.inr (Or.inr h)

theorem cAltIter_gotoM (it : Array (BuilderM ThompsonRef)) (Esc : StateID → Prop)
    (hit : ∀ (i : Nat) (m : BuilderM ThompsonRef) (a a' : Builder) (ra : ThompsonRef), it[i]? = some m →
      a.reverse = false → m a = .ok (ra, a') → Builder.MemM Esc a a' ra)
    {s s' : Builder} {r : ThompsonRef} (hrev : s.reverse = false)
    (hEsc : ∀ y, Esc y → y.asUsize < s.states.size)
    (h : cAltIter it s = .ok (r, s')) :
    Builder.GotoFrag s'.states r s.states.size s'.states.size := by
  unfold cAltIter at h
  rcases h0 : it[0]? with _ | m0
  · rw [h0] at h
    simp only at h
    exact cFail_goto h
  rw [h0] at h
  simp only at h
  rw [bind_ok] at h
  obtain ⟨first, s1, hf, h⟩ := h
  have C0 := hit 0 m0 s s1 first h0 hrev hf
  have hrev1 : s1.reverse = false := by rw [C0.reverse_eq]; exact hrev
  rcases h1 : it[1]? with _ | m1
  · rw [h1] at h
    simp only at h
    rw [pure_ok] at h
    obtain ⟨hr, hs'⟩ := h
    subst hr; subst hs'
    exact Builder.GotoFrag.of_match C0.end_match C0.goto
  rw [h1] at h
  simp only at h
  rw [bind_ok] at h
  obtain ⟨second, s2, hs2, h⟩ := h
  rw [bind_ok] at h
  obtain ⟨un, s3, hu, h⟩ := h
  rw [bind_ok] at h
  obtain ⟨en, s4, he, h⟩ := h
  rw [bind_ok] at h
  obtain ⟨_, s5, hp1, h⟩ := h
  rw [bind_ok] at h
  obtain ⟨_, s6, hp2, h⟩ := h
  rw [bind_ok] at h
  obtain ⟨_, s7, hp3, h⟩ := h
  rw [bind_ok] at h
  obtain ⟨_, s8, hp4, h⟩ := h
  rw [bind_ok] at h
  obtain ⟨_, s', hloop, h⟩ := h
  rw [pure_ok] at h
  obtain ⟨hr, hs'⟩ := h
  subst hr; subst hs'
  have C1 := hit 1 m1 s1 s2 second h1 hrev1 hs2
  have hrev2 : s2.reverse = false := by rw [C1.reverse_eq]; exact hrev1
  rw [Builder.addUnion_eq] at hu
  obtain ⟨hst3, hun, hrev3, -⟩ := Builder.addSpec_ok hu
  rw [Builder.addEmpty_eq] at he
  obtain ⟨hst4, hen, hrev4, -⟩ := Builder.addSpec_ok he
  obtain ⟨hs5, hr5, -⟩ := Builder.patch_meta hp1
  obtain ⟨hs6, hr6, -⟩ := Builder.patch_meta hp2
  obtain ⟨hs7, hr7, -⟩ := Builder.patch_meta hp3
  obtain ⟨hs8, hr8, -⟩ := Builder.patch_meta hp4
  have hsz3 : s3.states.size = s2.states.size + 1 := by simp [hst3]
  have hsz4 : s4.states.size = s3.states.size + 1 := by simp [hst4]
  have hs8def : s8.states = Builder.patchAt (Builder.patchAt (Builder.patchAt (Builder.patchAt s4.states un first.start)
      first.end en) un second.start) second.end en := by rw [hs8, hs7, hs6, hs5]
  have hsz8 : s8.states.size = s4.states.size := by rw [hs8def]; simp [Builder.patchAt_size]
  obtain ⟨pf, hpf⟩ := C0.end_match
  obtain ⟨ps, hps⟩ := C1.end_match
  have hfe : first.end.asUsize < s1.states.size := (Array.getElem?_eq_some_iff.1 hpf).1
  have hse : second.end.asUsize < s2.states.size := (Array.getElem?_eq_some_iff.1 hps).1
  have hfs := C0.start_mem
  have hss := C1.start_mem
  have hg0 := C0.grows
  have hg1 := C1.grows
  unfold Builder.InRange at hfs hss
  have hs3f : ∀ u, u < s2.states.size → s3.states[u]? = s2.states[u]? := by
    intro u hu'; rw [hst3]; exact Builder.push_lt_aux hu'
  have hs4f : ∀ u, u < s3.states.size → s4.states[u]? = s3.states[u]? := by
    intro u hu'; rw [hst4]; exact Builder.push_lt_aux hu'
  have hs4g : ∀ u, u < s2.states.size → s4.states[u]? = s2.states[u]? := fun u hu' => by
    rw [hs4f u (by omega), hs3f u hu']
  have hA : (Builder.patchAt s4.states un first.start)[first.end.asUsize]? = some (Builder.State.match pf) := by
    rw [Builder.patchAt_getElem?, Builder.ifNeg (by omega), hs4g _ (by omega), C1.frame _ hfe]
    exact hpf
  have hB : (Builder.patchAt (Builder.patchAt s4.states un first.start) un second.start)[second.end.asUsize]? =
      some (Builder.State.match ps) := by
    rw [Builder.patchAt_getElem?, Builder.ifNeg (by omega), Builder.patchAt_getElem?, Builder.ifNeg (by omega),
      hs4g _ hse]
    exact hps
  have hs8def' : s8.states = Builder.patchAt (Builder.patchAt s4.states un first.start) un second.start := by
    rw [hs8def, Builder.patchAt_id_of_match hA, Builder.patchAt_id_of_match hB]
  -- the loop
  have hbase : AltG Esc un en s4 s8 s8 := by
    refine ⟨by omega, ?_, ⟨2, Nat.le_refl _, ?_⟩, ?_, fun u _ _ => rfl, ?_, ?_⟩
    · rw [hr8, hr7, hr6, hr5, hrev4, hrev3, C1.reverse_eq]; exact hrev1
    · rw [hs8def']
      have a3 : Builder.UnionN s3.states un.asUsize 0 := by
        rw [hun]; exact Builder.UnionN.push_new (W := s2.states) (Or.inl hst3)
      have a4 : Builder.UnionN s4.states un.asUsize 0 := a3.congr (hs4f _ (by omega))
      exact (a4.patch_self first.start).patch_self second.start
    · rw [hs8def', Builder.patchAt_getElem?, Builder.ifNeg (by omega), Builder.patchAt_getElem?,
        Builder.ifNeg (by omega), hst4, hen, Array.getElem?_push_size]
    · intro x hx; exfalso; have := hx.1; have := hx.2; omega
    · intro u hu1 hu2; omega
  have hit2 : 2 ≤ it.size := by
    have := (Array.getElem?_eq_some_iff.1 h1).1; omega
  rw [Subarray.forIn_eq_forIn_toList, toSubarray_two it hit2] at hloop
  have hstep : ∀ (i : Nat) (m : BuilderM ThompsonRef) (b : PUnit) (st : Builder), (it.toList.drop 2)[i]? = some m →
      AltG Esc un en s4 s8 st → ∀ r' st', (fun (m : BuilderM ThompsonRef) (_ : PUnit) => (do
        let compiled ← m
        Builder.patch un compiled.start
        Builder.patch compiled.end en
        pure (ForInStep.yield PUnit.unit) : BuilderM (ForInStep PUnit))) m b st = .ok (r', st') →
      ∃ b', r' = .yield b' ∧ AltG Esc un en s4 s8 st' := by
    intro i m b st hmem hP r' st' hf'
    have hmem' : it[2 + i]? = some m := by
      rw [List.getElem?_drop] at hmem
      simpa using hmem
    obtain ⟨hx, hA⟩ := altG_stepM Esc un en s4 s8 (fun y hy => by have := hEsc y hy; omega) (by omega) (by omega)
      (by omega) m (fun a a' ra hr hrun => hit (2 + i) m a a' ra hmem' hr hrun) hP hf'
    exact ⟨PUnit.unit, hx, hA⟩
  have hfin := Builder.forIn_list_ok
    (fun (m : BuilderM ThompsonRef) (_ : PUnit) => (do
      let compiled ← m
      Builder.patch un compiled.start
      Builder.patch compiled.end en
      pure (ForInStep.yield PUnit.unit) : BuilderM (ForInStep PUnit)))
    (fun i _ st => AltG Esc un en s4 s8 st) (it.toList.drop 2) hstep
    (it.toList.drop 2) 0 PUnit.unit s8 _ s'
    (fun j => by simp) hbase hloop
  obtain ⟨hle, hrevF, ⟨k, hk, hUk⟩, hen', hd, hE, hFc⟩ := hfin
  -- the final array
  intro t ht
  show Builder.GotoEndsIn (Builder.patchAt s'.states en t) s.states.size s'.states.size
  have hUW := hUk.patch_ne (f := en) (by omega) t
  have hEnR : Builder.GotoReach (Builder.patchAt s'.states en t) s.states.size s'.states.size en := by
    refine Builder.GotoReach.ofLeave (y := t) ⟨by omega, by omega⟩ ?_ ht
    unfold Builder.gotoAt
    rw [Builder.patchAt_getElem?, Builder.ifPos rfl, hen']
    rfl
  have hMid : ∀ u, u < s4.states.size → u ≠ un.asUsize → s'.states[u]? = s8.states[u]? := hd
  intro x hx
  have hxlo := hx.1
  have hxhi := hx.2
  by_cases hxr : s4.states.size ≤ x.asUsize
  · -- the later members
    refine Builder.GotoEndsIn.lift (W' := s'.states) (a := s4.states.size) (b := s'.states.size) (lo := s.states.size)
      ⟨by omega, Nat.le_refl _⟩ hE ?_ ?_ x ⟨hxr, hxhi⟩
    · intro u hu1 hu2
      rw [Builder.patchAt_getElem?, Builder.ifNeg (by omega)]
    · intro z y hz hy hny
      obtain ⟨stt, hstt, hgs⟩ := Option.bind_eq_some_iff.1 hy
      have hstt' : s'.states[z.asUsize]? = some stt := by
        rw [Builder.patchAt_getElem?, Builder.ifNeg (by have := hz.1; omega)] at hstt
        exact hstt
      rcases hFc z.asUsize hz.1 hz.2 stt hstt' y (Builder.goto_mem_succs hgs) with h | h | h
      · exact absurd h hny
      · subst h; exact Or.inr hEnR
      · left; intro h'; have := hEsc y h; have := h'.1; omega
  by_cases hxu : x.asUsize = un.asUsize
  · refine Builder.GotoReach.ofNone hx ?_
    unfold Builder.gotoAt
    rw [hxu]
    exact hUW.goto_none (by omega)
  by_cases hxe : x.asUsize = en.asUsize
  · have : x = en := Builder.StateID.ext_asUsize' hxe
    subst this; exact hEnR
  by_cases hx1 : x.asUsize < s1.states.size
  · -- the first member
    have key : ∀ u, s.states.size ≤ u → u < s1.states.size → s'.states[u]? = s1.states[u]? := by
      intro u hu1 hu2
      rw [hMid u (by omega) (by omega), hs8def', Builder.patchAt_getElem?, Builder.ifNeg (by omega),
        Builder.patchAt_getElem?, Builder.ifNeg (by omega), hs4g u (by omega), C1.frame u hu2]
    refine Builder.GotoEndsIn.lift (W' := s1.states) (a := s.states.size)
      (b := s1.states.size) (lo := s.states.size) (hi := s'.states.size) ⟨Nat.le_refl _, by omega⟩
      C0.goto ?_ ?_ x ⟨hxlo, hx1⟩
    · intro u hu1 hu2
      rw [Builder.patchAt_getElem?, Builder.ifNeg (by omega), key u hu1 hu2]
    intro z y hz hy hny
    obtain ⟨stt, hstt, hgs⟩ := Option.bind_eq_some_iff.1 hy
    have hstt' : s1.states[z.asUsize]? = some stt := by
      rw [Builder.patchAt_getElem?, Builder.ifNeg (by have := hz.2; omega), key z.asUsize hz.1 hz.2] at hstt
      exact hstt
    rcases C0.edges z.asUsize stt hz.1 hz.2 hstt' y (Builder.goto_mem_succs hgs) with h | h
    · exact absurd h hny
    · left; intro h'; have := hEsc y h; have := h'.1; omega
  · -- the second member
    have key : ∀ u, s1.states.size ≤ u → u < s2.states.size → s'.states[u]? = s2.states[u]? := by
      intro u hu1 hu2
      rw [hMid u (by omega) (by omega), hs8def', Builder.patchAt_getElem?, Builder.ifNeg (by omega),
        Builder.patchAt_getElem?, Builder.ifNeg (by omega), hs4g u (by omega)]
    refine Builder.GotoEndsIn.lift (W' := s2.states) (a := s1.states.size)
      (b := s2.states.size) (lo := s.states.size) (hi := s'.states.size) ⟨by omega, by omega⟩
      C1.goto ?_ ?_ x ⟨by omega, by omega⟩
    · intro u hu1 hu2
      rw [Builder.patchAt_getElem?, Builder.ifNeg (by omega), key u hu1 hu2]
    intro z y hz hy hny
    obtain ⟨stt, hstt, hgs⟩ := Option.bind_eq_some_iff.1 hy
    have hstt' : s2.states[z.asUsize]? = some stt := by
      rw [Builder.patchAt_getElem?, Builder.ifNeg (by have := hz.2; omega), key z.asUsize hz.1 hz.2] at hstt
      exact hstt
    rcases C1.edges z.asUsize stt hz.1 hz.2 hstt' y (Builder.goto_mem_succs hgs) with h | h
    · exact absurd h hny
    · left; intro h'; have := hEsc y h; have := h'.1; omega

end Compiler
end P20_13t2b_alt

section P20_13t2b_3

/-- `cAltIter` over fragments that end at `match` states (the patterns' alternation of `compileStarts`, after a
prefix of at least one state): each member's chains end inside its range or leave it, its edges stay in its range
or go to `ZERO` (state 0, outside the alternation's range because the prefix is before it), and then the
alternation's range, with its `end` patched to any `t` outside it, has the same property: the union has at least
two alternates, and the `end` leads out. The hypotheses are `cAltIter_accepting`'s (P20.13s), with the `goto`
property in place of the language. -/
theorem Compiler.cAltIter_goto (it : Array (BuilderM ThompsonRef))
    (hit : ∀ (i : Nat) (m : BuilderM ThompsonRef) (a a' : Builder) (ra : ThompsonRef), it[i]? = some m →
      a.reverse = false → m a = .ok (ra, a') →
      Builder.GotoEndsIn a'.states a.states.size a'.states.size ∧
        (∃ pid, a'.states[ra.end.asUsize]? = some (Builder.State.match pid)) ∧
        Builder.InRange a.states.size a'.states.size ra.start ∧
        (∀ (u : Nat) (st : Builder.State), a.states.size ≤ u → u < a'.states.size → a'.states[u]? = some st →
          ∀ n ∈ st.succs, Builder.InRange a.states.size a'.states.size n ∨ n.asUsize = 0) ∧
        a.states.size ≤ a'.states.size ∧ (∀ u, u < a.states.size → a'.states[u]? = a.states[u]?) ∧
        a'.reverse = a.reverse)
    {s s' : Builder} {r : ThompsonRef} (hrev : s.reverse = false) (hlo : 0 < s.states.size)
    (h : Compiler.cAltIter it s = .ok (r, s')) :
    Builder.GotoFrag s'.states r s.states.size s'.states.size := by
  refine Compiler.cAltIter_gotoM it (fun y => y.asUsize = 0) ?_ hrev (fun y (hy : y.asUsize = 0) => by omega) h
  intro i m a a' ra hm hr hrun
  obtain ⟨hge, hend, hst, hed, hgr, hfr, hrv⟩ := hit i m a a' ra hm hr hrun
  exact ⟨hgr, hfr, hrv, hst, hend, hge, hed⟩


/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.Compiler.cAltIter_goto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Compiler.cAltIter_goto

end P20_13t2b_3

-- ===== P20.13t3a: helpers for `compileStarts_spec` =====

section P20_13t3
namespace Compiler

theorem startPattern_none {s s1 : Builder} {pid : PatternID}
    (h : Builder.startPattern s = .ok (pid, s1)) : s.patternId = none := by
  unfold Builder.startPattern at h
  cases hp : s.patternId with
  | none => rfl
  | some p =>
    simp only [hp, Option.isSome_some, ↓reduceIte] at h
    exact absurd h (by
      simp only [Bind.bind, Except.bind]
      intro h'
      cases h')

theorem setSizeLimit_ok {l : Option Nat} {s s' : Builder} {w : Unit}
    (h : Builder.setSizeLimit l s = .ok (w, s')) : s' = { s with sizeLimit := l } := by
  unfold Builder.setSizeLimit at h
  simp only [Bind.bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · injection h with h; injection h with _ h2; exact h2.symm

theorem compileStarts_decomp (comp : Compiler) (exprs : Array Hir)
    (hrevc : comp.config.getReverse = false) (hpre : comp.config.getUnanchoredPrefix = true)
    {b0 b : Builder} {a u : StateID}
    (h : comp.compileStarts exprs b0 = .ok ((a, u), b)) :
    ∃ (s0 s1 s2 : Builder) (pr ca : ThompsonRef) (anch : Bool),
      (∃ l, s0 = { b0 with sizeLimit := l }) ∧
      (anch = true ↔ ∀ e ∈ exprs.toList, e.properties.lookSetPrefix.contains .start = true) ∧
      (if anch then Compiler.cEmpty s0 else comp.cAtLeast (Hir.dot .anyByte) false 0 s0) = .ok (pr, s1) ∧
      Compiler.cAltIter (exprs.map comp.compilePattern) s1 = .ok (ca, s2) ∧
      Builder.patch pr.end ca.start s2 = .ok (PUnit.unit, b) ∧ a = ca.start ∧ u = pr.start := by
  unfold Compiler.compileStarts at h
  simp only [hrevc, hpre, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.false_or] at h
  rw [Compiler.bind_ok] at h
  obtain ⟨_, s0, h0, h⟩ := h
  have hiff : ((exprs.all fun a => a.properties.lookSetPrefix.contains Look.start) = true) ↔
      ∀ e ∈ exprs.toList, e.properties.lookSetPrefix.contains .start = true := by
    simp only [Array.all_eq_true_iff_forall_mem, Array.mem_toList_iff]
  by_cases hall : (exprs.all fun a => a.properties.lookSetPrefix.contains Look.start) = true
  · simp only [hall, ↓reduceIte] at h
    rw [Compiler.bind_ok] at h
    obtain ⟨pr, s1, h1, h⟩ := h
    rw [Compiler.bind_ok] at h
    obtain ⟨ca, s2, h2, h⟩ := h
    rw [Compiler.bind_ok] at h
    obtain ⟨_, s3, h3, h⟩ := h
    rw [Compiler.pure_ok] at h
    obtain ⟨h4, h5⟩ := h
    injection h4 with h4a h4b
    subst h5
    refine ⟨s0, s1, s2, pr, ca, true, ?_, ⟨fun _ => hiff.1 hall, fun _ => rfl⟩, by simpa using h1, h2, h3, h4a, h4b⟩
    exact ⟨_, setSizeLimit_ok h0⟩
  · simp only [hall, Bool.false_eq_true, ↓reduceIte] at h
    rw [Compiler.bind_ok] at h
    obtain ⟨pr, s1, h1, h⟩ := h
    rw [Compiler.bind_ok] at h
    obtain ⟨ca, s2, h2, h⟩ := h
    rw [Compiler.bind_ok] at h
    obtain ⟨_, s3, h3, h⟩ := h
    rw [Compiler.pure_ok] at h
    obtain ⟨h4, h5⟩ := h
    injection h4 with h4a h4b
    subst h5
    refine ⟨s0, s1, s2, pr, ca, false, ?_, ⟨fun h => (by cases h), fun h => absurd (hiff.2 h) hall⟩, by simpa using h1, h2, h3, h4a, h4b⟩
    exact ⟨_, setSizeLimit_ok h0⟩


/-- A pattern's compilation keeps every edge of the states it pushes inside them (`compilePattern_accepting`'s
`Accepting.closed` allows the `ZERO` of an alternation's end; a pattern has none of these). -/
theorem compilePattern_closed (comp : Compiler) (lm : LookMatcher) (hay : ByteArray) (hs : Nat)
    (e : Hir) (hwf : e.WF) (hrevc : comp.config.getReverse = false) {s s' : Builder} {r : ThompsonRef}
    (hrev : s.reverse = false) (hpat : s.patternId = none)
    (h : comp.compilePattern e s = .ok (r, s')) :
    ∀ (u : Nat) (st : Builder.State), s.states.size ≤ u → u < s'.states.size → s'.states[u]? = some st →
      ∀ n ∈ st.succs, s.states.size ≤ n.asUsize ∧ n.asUsize < s'.states.size := by
  unfold Compiler.compilePattern at h
  rw [Compiler.bind_ok] at h
  obtain ⟨pid, s1, h1, h⟩ := h
  rw [Compiler.bind_ok] at h
  obtain ⟨one, s2, h2, h⟩ := h
  rw [Compiler.bind_ok] at h
  obtain ⟨mid, s3, h3, h⟩ := h
  rw [Compiler.bind_ok] at h
  obtain ⟨u4, s4, h4, h⟩ := h
  rw [Compiler.bind_ok] at h
  obtain ⟨pid', s5, h5, h⟩ := h
  rw [Compiler.pure_ok] at h
  obtain ⟨hr, hs5⟩ := h
  subst hr; subst hs5
  obtain ⟨hpid, hpidsz, hs1⟩ := Builder.startPattern_ok hpat h1
  have hs1st : s1.states = s.states := by rw [hs1]
  have hs1rev : s1.reverse = false := by rw [hs1]; exact hrev
  have CC := (Compiler.cCap_hir comp lm hay hs 0 none e e.properties
    (fun a a' ra hr hrun => Compiler.c_hir comp lm hay hs hrevc e hwf hr hrun) hs1rev h2)
  have CI : Builder.CompiledS lm hay hs (Matches lm hay hs e) s1 s2 one :=
    CC.congr (fun a b => matches_capture_iff (cap := ⟨0, none, e⟩) (p := e.properties))
  have PR := Compiler.cCap_pre comp e hwf hrevc hs1rev h2
  obtain ⟨hPat2, hSP2, hMF⟩ := PR
  have hpat2 : s2.patternId = some pid := by rw [hPat2, hs1]
  obtain ⟨hs3st, hmid, hrev3, hlm3, hpat3, hsp3⟩ := Builder.addMatch_ok hpat2 h3
  have hfrag := CI.1.frag
  have hg := CI.1.grows
  have hend := hfrag.end_mem
  have hstart := hfrag.start_mem
  unfold Builder.InRange at hend hstart
  rw [hs1st] at hg hend hstart
  have hlo : s1.states.size = s.states.size := by rw [hs1st]
  have hns : ∀ ts, s3.states[one.end.asUsize]? ≠ some (Builder.State.sparse ts) := by
    intro ts hc
    rw [hs3st, Array.getElem?_push, Builder.ifNeg (by omega)] at hc
    exact hfrag.end_not_sparse ts hc
  obtain ⟨hs4st, hrev4, hlm4⟩ := Builder.patch_ok hns h4
  obtain ⟨hpat4, hsp4⟩ := Builder.patch_fields h4
  have hpat4' : s4.patternId = some pid := by rw [hpat4, hpat3, hpat2]
  have hs'def := Builder.finishPattern_ok hpat4' h5
  have hs'st : s'.states = Builder.patchAt (s2.states.push (Builder.State.match pid)) one.end mid := by
    rw [hs'def]; simp only []; rw [hs4st, hs3st]
  have hsz' : s'.states.size = s2.states.size + 1 := by
    rw [hs'st, Builder.patchAt_size]; simp
  have hagr : ∀ u, u < s2.states.size →
      s'.states[u]? = (Builder.patchAt s2.states one.end mid)[u]? := by
    intro u hu
    have hne : u ≠ s2.states.size := by omega
    simp only [hs'st, Builder.patchAt_getElem?, Array.getElem?_push, hne, ↓reduceIte]
  have hmatch : s'.states[mid.asUsize]? = some (Builder.State.match pid) := by
    have hmidne : one.end.asUsize ≠ mid.asUsize := by omega
    rw [hs'st, Builder.patchAt_getElem?, Builder.ifNeg hmidne, Array.getElem?_push, Builder.ifPos hmid]
  rw [hlo] at hfrag
  intro u st hlo' hhi hst n hn
  have hu : u < s2.states.size := by
    by_cases hlt : u < s2.states.size
    · exact hlt
    · exfalso
      have hu' : u = mid.asUsize := by omega
      rw [hu', hmatch] at hst
      cases hst
      simp [Builder.State.succs] at hn
  have := hfrag.closed mid u hlo' hu st (by rw [← hagr u hu]; exact hst) n hn
  rcases this with h | h
  · unfold Builder.InRange at h; omega
  · rw [h]; constructor <;> omega



/-- What `cAltIter_acceptingI` carries besides `AltInv`: the pattern frame (`patternId` is none and `k` more start
patterns than `s`), the union's alternates are in the range and are not `en`, and every state but `en` has its edges in the
range and not at `en`. -/
def Compiler.AltExtra (s : Builder) (un en : StateID) (k : Nat) (st : Builder) : Prop :=
  st.patternId = none ∧ st.startPatterns.size = s.startPatterns.size + k ∧
  (∀ alts : Array StateID, st.states[un.asUsize]? = some (Builder.State.union alts) →
      ∀ y ∈ alts.toList, s.states.size ≤ y.asUsize ∧ y.asUsize < st.states.size ∧ y.asUsize ≠ en.asUsize) ∧
  (∀ (u : Nat) (stu : Builder.State), s.states.size ≤ u → u < st.states.size → u ≠ en.asUsize →
      st.states[u]? = some stu → ∀ n ∈ stu.succs,
        s.states.size ≤ n.asUsize ∧ n.asUsize < st.states.size ∧ n.asUsize ≠ en.asUsize)

theorem Compiler.AltExtra.step {lm : LookMatcher} {hay : ByteArray} {hs : Nat}
    {R : Nat → PatternID → Nat → Nat → Prop} {s : Builder} {un en : StateID} {k : Nat}
    {st st2 st3 st4 : Builder} {c : ThompsonRef} {pid : PatternID}
    (hI : Compiler.AltInv lm hay hs R s un en k st) (hX : Compiler.AltExtra s un en k st)
    (hsm : st.states.size ≤ c.start.asUsize ∧ c.start.asUsize < st2.states.size)
    (hM : st2.states[c.end.asUsize]? = some (Builder.State.match pid))
    (_hg : st.states.size ≤ st2.states.size)
    (hF : ∀ u, u < st.states.size → st2.states[u]? = st.states[u]?)
    (_hV : st2.reverse = st.reverse)
    (hC : ∀ (u : Nat) (stc : Builder.State), st.states.size ≤ u → u < st2.states.size →
      st2.states[u]? = some stc → ∀ n ∈ stc.succs, st.states.size ≤ n.asUsize ∧ n.asUsize < st2.states.size)
    (hPI : st2.patternId = none) (hSZ : st2.startPatterns.size = st.startPatterns.size + 1)
    (hp3 : Builder.patch un c.start st2 = .ok (PUnit.unit, st3))
    (hp4 : Builder.patch c.end en st3 = .ok (PUnit.unit, st4)) :
    Compiler.AltExtra s un en (k + 1) st4 := by
  obtain ⟨hPI0, hSZ0, hX1, hX2⟩ := hX
  obtain ⟨hrev, hlm, hlo, hsz, hfr, hsp, hen, alts, ra, lob, hib, hun, -⟩ := hI
  obtain ⟨hs3, -, -⟩ := Builder.patch_meta hp3
  obtain ⟨hs4, -, -⟩ := Builder.patch_meta hp4
  obtain ⟨hpa3, hqa3⟩ := Builder.patch_fields hp3
  obtain ⟨hpa4, hqa4⟩ := Builder.patch_fields hp4
  have hunlt : un.asUsize < st.states.size := (Array.getElem?_eq_some_iff.1 hun).1
  have henlt : en.asUsize < st.states.size := (Array.getElem?_eq_some_iff.1 hen).1
  have hun2 : st2.states[un.asUsize]? = some (Builder.State.union alts) := by
    rw [hF _ hunlt]; exact hun
  obtain ⟨hZ1, hZ2, hZ3⟩ := Builder.reg_states (en := en) (cs := c.start) hun2 hM
  have hY : st4.states = Builder.patchAt (Builder.patchAt st2.states un c.start) c.end en := by
    rw [hs4, hs3]
  rw [← hY] at hZ1 hZ2 hZ3
  have hsz4 : st4.states.size = st2.states.size := by rw [hZ1]
  refine ⟨by rw [hpa4, hpa3, hPI], by rw [hqa4, hqa3, hSZ, hSZ0]; omega, ?_, ?_⟩
  · intro alts' hun' y hy
    rw [hZ2] at hun'
    have : alts' = alts.push c.start := by
      injection hun' with h; injection h with h; exact h.symm
    subst this
    rw [Array.toList_push, List.mem_append] at hy
    rcases hy with hy | hy
    · obtain ⟨h1, h2, h3⟩ := hX1 alts hun y hy
      exact ⟨h1, by omega, h3⟩
    · have := List.mem_singleton.1 hy
      subst this
      exact ⟨by omega, by omega, by omega⟩
  · intro u stu h1 h2 h3 h4 n hn
    by_cases hu : u = un.asUsize
    · subst hu
      rw [hZ2] at h4
      cases h4
      simp only [Builder.State.succs, Array.toList_push, List.mem_append] at hn
      rcases hn with hn | hn
      · obtain ⟨a1, a2, a3⟩ := hX1 alts hun n hn
        exact ⟨a1, by omega, a3⟩
      · have := List.mem_singleton.1 hn
        subst this
        exact ⟨by omega, by omega, by omega⟩
    · by_cases hlt : u < st.states.size
      · rw [hZ3 u hu, hF u hlt] at h4
        obtain ⟨a1, a2, a3⟩ := hX2 u stu h1 hlt h3 h4 n hn
        exact ⟨a1, by omega, a3⟩
      · rw [hZ3 u hu] at h4
        obtain ⟨a1, a2⟩ := hC u stu (by omega) (by omega) h4 n hn
        exact ⟨by omega, by omega, by omega⟩

theorem Compiler.cAltIter_acceptingI (lm : LookMatcher) (hay : ByteArray) (hs : Nat)
    (it : Array (BuilderM ThompsonRef)) (R : Nat → PatternID → Nat → Nat → Prop)
    {s s' : Builder} {r : ThompsonRef} (hrev : s.reverse = false) (hpat : s.patternId = none)
    (hit : ∀ (i : Nat) (m : BuilderM ThompsonRef) (a a' : Builder) (ra : ThompsonRef), it[i]? = some m →
      a.reverse = false → a.patternId = none → a.startPatterns.size = s.startPatterns.size + i →
      m a = .ok (ra, a') →
      Builder.Accepting lm hay hs a'.states ra a.states.size a'.states.size (R i) ∧
        (∃ pid, a'.states[ra.end.asUsize]? = some (Builder.State.match pid)) ∧
        a.states.size ≤ a'.states.size ∧ (∀ u, u < a.states.size → a'.states[u]? = a.states[u]?) ∧
        a'.reverse = a.reverse ∧ a'.lookMatcher = a.lookMatcher ∧
        (Builder.SparseSorted a.states → Builder.SparseSorted a'.states) ∧
        (∀ (u : Nat) (st : Builder.State), a.states.size ≤ u → u < a'.states.size →
          a'.states[u]? = some st → ∀ n ∈ st.succs, a.states.size ≤ n.asUsize ∧ n.asUsize < a'.states.size) ∧
        a'.patternId = none ∧ a'.startPatterns.size = a.startPatterns.size + 1)
    (h : Compiler.cAltIter it s = .ok (r, s')) :
    Builder.Accepting lm hay hs s'.states r s.states.size s'.states.size
      (fun pid a b => ∃ i, i < it.size ∧ R i pid a b) ∧
      s.states.size ≤ s'.states.size ∧ (∀ u, u < s.states.size → s'.states[u]? = s.states[u]?) ∧
      s'.reverse = s.reverse ∧ s'.lookMatcher = s.lookMatcher ∧
      (Builder.SparseSorted s.states → Builder.SparseSorted s'.states) ∧
      ((∃ X : StateID → Prop, X r.start ∧ (∀ y, X y → s.states.size ≤ y.asUsize ∧ y.asUsize < s'.states.size) ∧
          (∀ y, X y → ∀ st, s'.states[y.asUsize]? = some st → ∀ n ∈ st.succs, X n)) ∧
        s'.patternId = none ∧ s'.startPatterns.size = s.startPatterns.size + it.size) := by
  unfold Compiler.cAltIter at h
  rcases h0 : it[0]? with _ | m0
  · rw [h0] at h
    simp only at h
    have hsz0 : it.size = 0 := by
      have := Array.getElem?_eq_none_iff.1 h0
      omega
    unfold Compiler.cFail at h
    rw [Compiler.bind_ok] at h
    obtain ⟨id, s1, h1, h2⟩ := h
    rw [Compiler.pure_ok] at h2
    obtain ⟨hr, hs'⟩ := h2
    subst hr; subst hs'
    rw [Builder.addFail_eq] at h1
    obtain ⟨hst, hid, hrev', hlm⟩ := Builder.addSpec_ok h1
    have hsz : s'.states.size = s.states.size + 1 := by simp [hst]
    have hget : s'.states[id.asUsize]? = some Builder.State.fail := by simp [hst, hid]
    have hext : (∃ X : StateID → Prop, X (⟨id, id⟩ : ThompsonRef).start ∧
          (∀ y, X y → s.states.size ≤ y.asUsize ∧ y.asUsize < s'.states.size) ∧
          (∀ y, X y → ∀ st, s'.states[y.asUsize]? = some st → ∀ n ∈ st.succs, X n)) ∧
        s'.patternId = none ∧ s'.startPatterns.size = s.startPatterns.size + it.size := by
      obtain ⟨hp1, hq1, -⟩ := Builder.addSpec_pre0 (st := .fail) (fun pid => by simp) s id s' h1
      refine ⟨⟨fun y => y = id, rfl, fun y hy => ?_, fun y hy st hst' n hn => ?_⟩, hp1.trans hpat,
        by rw [hq1]; omega⟩
      · subst hy; omega
      · subst hy; rw [hget] at hst'; cases hst'; simp [Builder.State.succs] at hn
    refine ⟨⟨Nat.le_refl _, ⟨by show _ ≤ id.asUsize; omega, by show id.asUsize < _; omega⟩, ?_, ?_⟩,
      by omega, ?_, hrev', hlm, fun hsp => by rw [hst]; exact hsp.push (fun ts h => by cases h), hext⟩
    · intro u st hlo hhi hst' n hn
      have hu : u = id.asUsize := by omega
      subst hu
      rw [hget] at hst'
      cases hst'
      simp [Builder.State.succs] at hn
    · intro sts' hag pid s0 e
      have h1' : sts'[id.asUsize]? = some Builder.State.fail := by
        rw [hag _ (by omega) (by omega)]; exact hget
      constructor
      · rintro ⟨m, hp, hm⟩
        exfalso
        cases hp with
        | refl => rw [h1'] at hm; cases hm
        | step _ y _ hy _ =>
          obtain ⟨st, hst', hv⟩ := hy.succ
          rw [h1'] at hst'
          cases hst'
          simp [Builder.State.succs] at hv
      · rintro ⟨i, hi, -⟩; omega
    · intro u hu; simp [hst, Array.getElem?_push, show u ≠ s.states.size by omega]
  · rw [h0] at h
    simp only at h
    rw [Compiler.bind_ok] at h
    obtain ⟨first, s1, hf, h⟩ := h
    have hi0 : 0 < it.size := (Array.getElem?_eq_some_iff.1 h0).1
    obtain ⟨A0, M0, G0, F0, V0, L0, P0, C0, PI0, SZ0⟩ := hit 0 m0 s s1 first h0 hrev hpat (by simp) hf
    have hrev1 : s1.reverse = false := by rw [V0]; exact hrev
    rcases h1 : it[1]? with _ | m1
    · rw [h1] at h
      simp only at h
      rw [Compiler.pure_ok] at h
      obtain ⟨hr, hs'⟩ := h
      subst hr; subst hs'
      have hsz1 : it.size = 1 := by
        have := Array.getElem?_eq_none_iff.1 h1
        omega
      refine ⟨A0.congr (fun pid a b => ?_), G0, F0, V0, L0, P0,
        ⟨⟨fun y => s.states.size ≤ y.asUsize ∧ y.asUsize < s'.states.size, A0.start_mem, fun y hy => hy,
          fun y hy st hst n hn => C0 y.asUsize st hy.1 hy.2 hst n hn⟩, PI0, by rw [SZ0]; omega⟩⟩
      constructor
      · intro hm; exact ⟨0, hi0, hm⟩
      · rintro ⟨i, hi, hm⟩
        have : i = 0 := by omega
        subst this
        exact hm
    · rw [h1] at h
      simp only at h
      rw [Compiler.bind_ok] at h
      obtain ⟨second, s2, hs2, h⟩ := h
      rw [Compiler.bind_ok] at h
      obtain ⟨un, s3, hu, h⟩ := h
      rw [Compiler.bind_ok] at h
      obtain ⟨en, s4, he, h⟩ := h
      rw [Compiler.bind_ok] at h
      obtain ⟨_, s5, hp1, h⟩ := h
      rw [Compiler.bind_ok] at h
      obtain ⟨_, s6, hp2, h⟩ := h
      rw [Compiler.bind_ok] at h
      obtain ⟨_, s7, hp3, h⟩ := h
      rw [Compiler.bind_ok] at h
      obtain ⟨_, s8, hp4, h⟩ := h
      rw [Compiler.bind_ok] at h
      obtain ⟨_, s9, hloop, h⟩ := h
      rw [Compiler.pure_ok] at h
      obtain ⟨hr, hs'⟩ := h
      subst hr; subst hs'
      have hi1 : 1 < it.size := (Array.getElem?_eq_some_iff.1 h1).1
      obtain ⟨A1, M1, G1, F1, V1, L1, P1, C1, PI1, SZ1⟩ := hit 1 m1 s1 s2 second h1 hrev1 PI0 SZ0 hs2
      have hrev2 : s2.reverse = false := by rw [V1]; exact hrev1
      rw [Builder.addUnion_eq] at hu
      obtain ⟨hst3, hid3, hrev3, hlm3⟩ := Builder.addSpec_ok hu
      rw [Builder.addEmpty_eq] at he
      obtain ⟨hst4, hid4, hrev4, hlm4⟩ := Builder.addSpec_ok he
      obtain ⟨hs5, hr5, hl5⟩ := Builder.patch_meta hp1
      obtain ⟨hs6, hr6, hl6⟩ := Builder.patch_meta hp2
      obtain ⟨hs7, hr7, hl7⟩ := Builder.patch_meta hp3
      obtain ⟨hs8, hr8, hl8⟩ := Builder.patch_meta hp4
      obtain ⟨pid0, hM0⟩ := M0
      obtain ⟨pid1, hM1⟩ := M1
      have hsz3 : s3.states.size = s2.states.size + 1 := by simp [hst3]
      have hsz4 : s4.states.size = s2.states.size + 2 := by simp [hst4, hsz3]
      have hZu : s4.states[un.asUsize]? = some (Builder.State.union #[]) := by
        rw [hid3]
        simp [hst4, hst3, Array.getElem?_push]
      have hZe : s4.states[en.asUsize]? = some (Builder.State.empty .ZERO) := by
        rw [hid4, hst4, Array.getElem?_push_size]
      have hag4 : ∀ i, i < s2.states.size → s4.states[i]? = s2.states[i]? := by
        intro i hi
        simp [hst4, hst3, Array.getElem?_push, show i ≠ s2.states.size by omega]
        intro h; omega
      have hag41 : ∀ i, i < s1.states.size → s4.states[i]? = s1.states[i]? :=
        fun i hi => (hag4 i (by omega)).trans (F1 i hi)
      have hfe : first.end.asUsize < s1.states.size := (Array.getElem?_eq_some_iff.1 hM0).1
      have hse : second.end.asUsize < s2.states.size := (Array.getElem?_eq_some_iff.1 hM1).1
      have hM0' : s4.states[first.end.asUsize]? = some (Builder.State.match pid0) := by
        rw [hag41 _ hfe]; exact hM0
      have hM1' : s4.states[second.end.asUsize]? = some (Builder.State.match pid1) := by
        rw [hag4 _ hse]; exact hM1
      have hunv : un.asUsize = s2.states.size := hid3
      have henv : en.asUsize = s2.states.size + 1 := by rw [hid4, hsz3]
      have hS6 : s6.states = Builder.patchAt (Builder.patchAt s4.states un first.start) first.end en := by
        rw [hs6, hs5]
      obtain ⟨Z1, Z2, Z3⟩ := Builder.reg_states (en := en) (cs := first.start) hZu hM0'
      rw [← hS6] at Z1 Z2 Z3
      have hM1'' : s6.states[second.end.asUsize]? = some (Builder.State.match pid1) := by
        rw [Z3 _ (by omega)]; exact hM1'
      have hS8 : s8.states = Builder.patchAt (Builder.patchAt s6.states un second.start) second.end en := by
        rw [hs8, hs7]
      obtain ⟨Y1, Y2, Y3⟩ := Builder.reg_states (en := en) (cs := second.start) Z2 hM1''
      rw [← hS8] at Y1 Y2 Y3
      have hsz8 : s8.states.size = s2.states.size + 2 := by rw [Y1, Z1, hsz4]
      have hag8 : ∀ i, i ≠ un.asUsize → i < s2.states.size → s8.states[i]? = s2.states[i]? :=
        fun i hi1 hi2 => by rw [Y3 i hi1, Z3 i hi1, hag4 i hi2]
      have hbase : Compiler.AltInv lm hay hs R s un en 2 s8 := by
        have hrs8 : s8.reverse = s.reverse := by
          rw [hr8, hr7, hr6, hr5, hrev4, hrev3, V1, V0]
        have hsm0 := A0.start_mem
        have hsm1 := A1.start_mem
        refine ⟨by rw [hrs8]; exact hrev, ?_, by omega, by omega, ?_, ?_, ?_, ?_⟩
        · rw [hl8, hl7, hl6, hl5, hlm4, hlm3, L1, L0]
        · intro u hu
          rw [hag8 u (by omega) (by omega), F1 u (by omega), F0 u hu]
        · intro hsp
          rw [hS8, hS6, hst4, hst3]
          exact ((((((P1 (P0 hsp)).push (fun ts h => by cases h)).push
            (fun ts h => by cases h)).patchAt _ _).patchAt _ _).patchAt _ _).patchAt _ _
        · rw [Y3 _ (by omega), Z3 _ (by omega)]
          exact hZe
        · refine ⟨((#[] : Array StateID).push first.start).push second.start,
            fun i => if i = 0 then first else second,
            fun i => if i = 0 then s.states.size else s1.states.size,
            fun i => if i = 0 then s1.states.size else s2.states.size, Y2, ?_, ?_, ?_, ?_⟩
          · intro a ha
            simp only [Array.toList_push, List.nil_append, List.mem_append,
              List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl
            · exact ⟨0, by omega, by simp⟩
            · exact ⟨1, by omega, by simp⟩
          · intro i hi
            rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp
          · intro i hi
            rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
            · simp only [ite_true]
              refine ⟨A0.mono (by omega) (fun u h1 h2 => ?_), Nat.le_refl _, fun u h1 h2 => by omega⟩
              rw [hag8 u (by omega) (by omega), F1 u h2]
            · simp only [show (1 : Nat) ≠ 0 by omega, ite_false]
              refine ⟨A1.mono (by omega) (fun u h1 h2 => ?_), by omega, fun u h1 h2 => by omega⟩
              rw [hag8 u (by omega) h2]
          · intro u stu h1 h2 h3 n hn
            by_cases hu : u = un.asUsize
            · subst hu
              rw [Y2] at h3
              cases h3
              simp only [Builder.State.succs, Array.toList_push, List.nil_append,
                List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hn
              rcases hn with rfl | rfl
              · left; omega
              · left; omega
            · by_cases hu2 : u = en.asUsize
              · subst hu2
                rw [Y3 _ hu, Z3 _ hu, hZe] at h3
                cases h3
                simp only [Builder.State.succs, List.mem_singleton] at hn
                subst hn
                right; rfl
              · have hlt : u < s2.states.size := by omega
                rw [hag8 u hu hlt] at h3
                by_cases hl1 : u < s1.states.size
                · rw [F1 u hl1] at h3
                  rcases A0.closed u stu h1 hl1 h3 n hn with h | h
                  · left; omega
                  · right; exact h
                · rcases A1.closed u stu (by omega) hlt h3 n hn with h | h
                  · left; omega
                  · right; exact h
      have hbaseX : Compiler.AltExtra s un en 2 s8 := by
        obtain ⟨hp3a, hq3a, -⟩ := Builder.addSpec_pre0 (st := .union #[]) (fun pid => by simp) s2 un s3 hu
        obtain ⟨hp4a, hq4a, -⟩ := Builder.addSpec_pre0 (st := .empty .ZERO) (fun pid => by simp) s3 en s4 he
        obtain ⟨hp5a, hq5a⟩ := Builder.patch_fields hp1
        obtain ⟨hp6a, hq6a⟩ := Builder.patch_fields hp2
        obtain ⟨hp7a, hq7a⟩ := Builder.patch_fields hp3
        obtain ⟨hp8a, hq8a⟩ := Builder.patch_fields hp4
        have hsm0 := A0.start_mem
        have hsm1 := A1.start_mem
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hp8a, hp7a, hp6a, hp5a, hp4a, hp3a, PI1]
        · rw [hq8a, hq7a, hq6a, hq5a, hq4a, hq3a, SZ1, SZ0]
        · intro alts' hun' y hy
          rw [Y2] at hun'
          have : alts' = ((#[] : Array StateID).push first.start).push second.start := by
            injection hun' with h; injection h with h; exact h.symm
          subst this
          simp only [Array.toList_push, List.nil_append, List.mem_append,
            List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl
          · exact ⟨hsm0.1, by omega, by omega⟩
          · exact ⟨by omega, by omega, by omega⟩
        · intro u stu h1 h2 h3 h4 n hn
          by_cases hu : u = un.asUsize
          · subst hu
            rw [Y2] at h4
            cases h4
            simp only [Builder.State.succs, Array.toList_push, List.nil_append,
              List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hn
            rcases hn with rfl | rfl
            · exact ⟨hsm0.1, by omega, by omega⟩
            · exact ⟨by omega, by omega, by omega⟩
          · have hlt : u < s2.states.size := by omega
            rw [hag8 u hu hlt] at h4
            by_cases hl1 : u < s1.states.size
            · rw [F1 u hl1] at h4
              have := C0 u stu h1 hl1 h4 n hn
              exact ⟨this.1, by omega, by omega⟩
            · have := C1 u stu (by omega) hlt h4 n hn
              exact ⟨by omega, by omega, by omega⟩
      have hit2 : 2 ≤ it.size := by omega
      rw [Subarray.forIn_eq_forIn_toList, Compiler.toSubarray_two it hit2] at hloop
      have hfin := Builder.forIn_list_ok
        (fun (m : BuilderM ThompsonRef) (_ : PUnit) => (do
          let compiled ← m
          Builder.patch un compiled.start
          Builder.patch compiled.end en
          pure (ForInStep.yield PUnit.unit) : BuilderM (ForInStep PUnit)))
        (fun i _ st => Compiler.AltInv lm hay hs R s un en (2 + i) st ∧ Compiler.AltExtra s un en (2 + i) st) (it.toList.drop 2) ?_
        (it.toList.drop 2) 0 PUnit.unit s8 _ s'
        (fun j => by simp) (by simpa using And.intro hbase hbaseX) hloop
      · have hlen : 2 + (0 + (it.toList.drop 2).length) = it.size := by simp; omega
        rw [hlen] at hfin
        obtain ⟨hI, hX⟩ := hfin
        obtain ⟨hrevF, hlmF, -, hszF, hfrF, -, -⟩ := id hI
        refine ⟨Compiler.AltInv.final hI, hszF, hfrF, hrevF.trans hrev.symm, hlmF, hI.2.2.2.2.2.1, ?_⟩
        have hun0 : s.states.size ≤ un.asUsize ∧ un.asUsize < s'.states.size := by
          obtain ⟨_, _, hlo, _, _, _, _, _, _, _, _, hun, _⟩ := hI
          exact ⟨hlo, (Array.getElem?_eq_some_iff.1 hun).1⟩
        have hene : un.asUsize ≠ en.asUsize := by
          obtain ⟨_, _, _, _, _, _, hen, _, _, _, _, hun, _⟩ := hI
          intro h; rw [h, hen] at hun; cases hun
        refine ⟨⟨fun y => s.states.size ≤ y.asUsize ∧ y.asUsize < s'.states.size ∧ y.asUsize ≠ en.asUsize,
          ⟨hun0.1, hun0.2, hene⟩, fun y hy => ⟨hy.1, hy.2.1⟩, fun y hy st hst n hn => ?_⟩, hX.1, hX.2.1⟩
        exact hX.2.2.2 y.asUsize st hy.1 hy.2.1 hy.2.2 hst n hn
      · intro i m b st hmem hP r st' hf
        have hmem' : it[2 + i]? = some m := by
          rw [List.getElem?_drop] at hmem
          simpa using hmem
        rw [Compiler.bind_ok] at hf
        obtain ⟨c, st2, hc, hf⟩ := hf
        rw [Compiler.bind_ok] at hf
        obtain ⟨_, st3, hq1, hf⟩ := hf
        rw [Compiler.bind_ok] at hf
        obtain ⟨_, st4, hq2, hf⟩ := hf
        rw [Compiler.pure_ok] at hf
        obtain ⟨hr, hst'⟩ := hf
        subst hst'
        obtain ⟨hPI, hPX⟩ := hP
        obtain ⟨A, M, G, F, V, L, P, C, PIc, SZc⟩ := hit (2 + i) m st st2 c hmem' hPI.1 hPX.1 hPX.2.1 hc
        obtain ⟨pid, hMp⟩ := M
        exact ⟨PUnit.unit, hr, Compiler.AltInv.step hPI A hMp G F V L P hq1 hq2,
          Compiler.AltExtra.step hPI hPX A.start_mem hMp G F V C PIc SZc hq1 hq2⟩



theorem pid_roundtrip (pid : PatternID) : PatternID.newUnchecked pid.asUsize = pid := by
  obtain ⟨⟨v⟩⟩ := pid
  simp [PatternID.newUnchecked, PatternID.asUsize, SmallIndex.newUnchecked, SmallIndex.asUsize, Nat.toUInt32]

/-- What `cAltIter_acceptingI` asks of a member that is `compilePattern e`: the pattern frame, the id it gets and its
fragment. -/
theorem compilePattern_member (comp : Compiler) (lm : LookMatcher) (hay : ByteArray) (hs : Nat)
    (e : Hir) (hwf : e.WF) (hrevc : comp.config.getReverse = false) {a a' : Builder} {ra : ThompsonRef}
    (hrev : a.reverse = false) (h : comp.compilePattern e a = .ok (ra, a')) :
    a.patternId = none ∧
    Builder.Accepting lm hay hs a'.states ra a.states.size a'.states.size
      (fun pid x y => pid = PatternID.newUnchecked a.startPatterns.size ∧ pid.asUsize = a.startPatterns.size ∧
        Matches lm hay hs e x y) ∧
      (∃ pid, a'.states[ra.end.asUsize]? = some (Builder.State.match pid)) ∧
      a.states.size ≤ a'.states.size ∧ (∀ u, u < a.states.size → a'.states[u]? = a.states[u]?) ∧
      a'.reverse = a.reverse ∧ a'.lookMatcher = a.lookMatcher ∧
      (Builder.SparseSorted a.states → Builder.SparseSorted a'.states) ∧
      (∀ (u : Nat) (st : Builder.State), a.states.size ≤ u → u < a'.states.size →
        a'.states[u]? = some st → ∀ n ∈ st.succs, a.states.size ≤ n.asUsize ∧ n.asUsize < a'.states.size) ∧
      a'.patternId = none ∧ a'.startPatterns.size = a.startPatterns.size + 1 := by
  have hpat : a.patternId = none := by
    unfold Compiler.compilePattern at h
    rw [Compiler.bind_ok] at h
    obtain ⟨pid, s1, h1, -⟩ := h
    exact startPattern_none h1
  have hpid : (PatternID.newUnchecked a.startPatterns.size).asUsize = a.startPatterns.size := by
    unfold Compiler.compilePattern at h
    rw [Compiler.bind_ok] at h
    obtain ⟨pid, s1, h1, -⟩ := h
    obtain ⟨e1, e2, -⟩ := Builder.startPattern_ok hpat h1
    rw [← e1]; exact e2
  obtain ⟨hp', hsp, hg, hfr, hrv, hlm, hmatch, hacc, hspar⟩ :=
    Compiler.compilePattern_accepting comp lm hay hs e hwf hrevc hrev hpat h
  refine ⟨hpat, hacc.congr (fun pid x y => ?_), ⟨_, hmatch⟩, hg, hfr, hrv, hlm, hspar,
    compilePattern_closed comp lm hay hs e hwf hrevc hrev hpat h, hp', by rw [hsp]; simp⟩
  · constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h1]; exact hpid, h2⟩
    · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩


/-- The lazy prefix `(?s-u:.)*?` as `compileStarts` builds it: one union state `un` is its start and its end, the first
state it pushes, and it has one alternate, the body's start. -/
theorem unanchoredPrefix_shape (comp : Compiler) {s s' : Builder} {r : ThompsonRef}
    (hrev : s.reverse = false) (h : comp.cAtLeast (Hir.dot .anyByte) false 0 s = .ok (r, s')) :
    r.start = r.end ∧ r.start.asUsize = s.states.size ∧ s.states.size < s'.states.size ∧
      ∃ x, s'.states[r.start.asUsize]? = some (Builder.State.unionReverse #[x]) := by
  obtain ⟨cls, hcls, p, hdot⟩ := Compiler.dot_anyByte
  have hit : ∀ (a a' : Builder) (ra : ThompsonRef), a.reverse = false → comp.c (Hir.dot .anyByte) a = .ok (ra, a') →
      Builder.CompiledS (default : LookMatcher) ByteArray.empty 0 (Matches default ByteArray.empty 0 (Hir.dot .anyByte)) a a' ra := by
    intro a a' ra _ hc
    rw [hdot] at hc ⊢
    rw [Compiler.c.eq_def] at hc
    exact Compiler.cByteClass_hir _ _ _ cls p
      ⟨fun r hr => by simp [hcls] at hr; subst hr; simp [UInt8.le_iff_toNat_le],
       fun k hk => by simp [hcls] at hk⟩ hc
  unfold Compiler.cAtLeast at h
  simp only [beq_self_eq_true, ite_true] at h
  have hmin : Option.any (fun x => decide (x > 0)) (Hir.dot .anyByte).properties.minimumLen = true := by decide
  simp only [hmin, ite_true, Bool.false_eq_true, ite_false] at h
  rw [Compiler.bind_ok] at h
  obtain ⟨un, s1, h1, h⟩ := h
  rw [Compiler.bind_ok] at h
  obtain ⟨cr, s2, h2, h⟩ := h
  rw [Compiler.bind_ok] at h
  obtain ⟨_, s3, hp1, h⟩ := h
  rw [Compiler.bind_ok] at h
  obtain ⟨_, s4, hp2, h⟩ := h
  rw [Compiler.pure_ok] at h
  obtain ⟨hr, hs'⟩ := h
  subst hr; subst hs'
  rw [Builder.addUnionReverse_eq] at h1
  obtain ⟨hU, hun, hrev1, -⟩ := Builder.addSpec_ok h1
  have hs1 : s1.states.size = s.states.size + 1 := by simp [hU]
  have hC := hit s1 s2 cr (by rw [hrev1]; exact hrev) h2
  obtain ⟨hs3, -, -⟩ := Builder.patch_meta hp1
  obtain ⟨hs4, -, -⟩ := Builder.patch_meta hp2
  have hce := hC.1.frag.end_mem
  have hcs := hC.1.frag.start_mem
  have hg12 := hC.1.grows
  unfold Builder.InRange at hce hcs
  rw [hs1] at hce hcs
  have hF : s'.states = Builder.patchAt (Builder.patchAt s2.states un cr.start) cr.end un := by
    rw [hs4, hs3]
  have hszF : s'.states.size = s2.states.size := by rw [hF]; simp [Builder.patchAt_size]
  show un = un ∧ un.asUsize = s.states.size ∧ s.states.size < s'.states.size ∧
    ∃ x, s'.states[un.asUsize]? = some (Builder.State.unionReverse #[x])
  refine ⟨rfl, hun, by omega, cr.start, ?_⟩
  rw [hF, Builder.patchAt_ne (by omega), Builder.patchAt_getElem?]
  have e1 : s2.states[un.asUsize]? = s1.states[un.asUsize]? := hC.1.frame _ (by omega)
  rw [Builder.ifPos rfl, e1, hU, hun, Array.getElem?_push_size]
  simp [Builder.patchState]

end Compiler
end P20_13t3

-- ===== P20.13t3b: the compiler's functions for any `P` with `Compiler.CLeaves P` =====

/-- `Builder.Leaves P`, and the two facts about `isReverse` the compiler's functions use: `isReverse` itself,
and that the reverse branch of `if ← isReverse` is never taken from a forward builder. -/
structure Compiler.CLeaves (P : Builder → Builder → Prop) : Prop extends Builder.Leaves P where
  isReverse : Builder.PresBy P Compiler.isReverse
  revBranch : ∀ {α : Type} {A B : BuilderM α}, Builder.PresBy P B →
    Builder.PresBy P (Compiler.isReverse >>= fun b => if b = true then A else B)

section P20_13t3b
open Builder (PresBy)
variable {P : Builder → Builder → Prop} (L : Compiler.CLeaves P)
include L

namespace Compiler


theorem cEmpty_G : PresBy P cEmpty := by
  unfold cEmpty
  exact PresBy.bind L.rt L.addEmpty (fun _ => PresBy.pure L.rt _)

theorem cFail_G : PresBy P cFail := by
  unfold cFail
  exact PresBy.bind L.rt L.addFail (fun _ => PresBy.pure L.rt _)

theorem cRange_G (start «end» : UInt8) : PresBy P (cRange start «end») := by
  unfold cRange
  exact PresBy.bind L.rt (L.addRange _) (fun _ => PresBy.pure L.rt _)

theorem cLook_G (look : Look) : PresBy P (cLook look) := by
  unfold cLook
  exact PresBy.bind L.rt L.isReverse (fun b =>
    PresBy.bind L.rt (L.addLook _ _) (fun _ => PresBy.pure L.rt _))

theorem cByteClass_G (cls : ClassBytes) : PresBy P (cByteClass cls) := by
  unfold cByteClass
  exact PresBy.bind L.rt L.addEmpty (fun _ =>
    PresBy.bind L.rt (L.addSparse _) (fun _ => PresBy.pure L.rt _))

end Compiler

end P20_13t3b

section P20_13t3b
open Builder (PresBy)
variable {P : Builder → Builder → Prop} (L : Compiler.CLeaves P)
include L

/-- Closes a goal `PresBy P m` for a do-block `m` built from the lemmas `PresBy P` below (a leaf the context
or a `_pre` lemma proves, `pure`, `bind`, `if`/`match`, the `for` loops). -/
syntax "presG" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| presG) => `(tactic| first
    | with_reducible assumption
    | with_reducible exact hit _
    | with_reducible exact hc
    | with_reducible exact hE _
    | with_reducible exact PresBy.pure L.rt _
    | with_reducible exact L.addEmpty
    | with_reducible exact L.addFail
    | with_reducible exact L.addRange _
    | with_reducible exact L.addLook _ _
    | with_reducible exact L.addUnion _
    | with_reducible exact L.addUnionReverse _
    | with_reducible exact L.addSparse _
    | with_reducible exact L.addCaptureStart _ _ _
    | with_reducible exact L.addCaptureEnd _ _
    | with_reducible exact L.patch _ _
    | with_reducible exact L.isReverse
    | with_reducible exact Compiler.cEmpty_G L
    | with_reducible exact Compiler.cFail_G L
    | with_reducible exact Compiler.cRange_G L _ _
    | with_reducible exact Compiler.cLook_G L _
    | (with_reducible refine PresBy.bind L.rt ?_ (fun _ => ?_) <;> presG)
    | (with_reducible refine PresBy.forIn_range L.rt _ _ _ _ (fun _ _ => ?_); presG)
    | (with_reducible refine PresBy.forIn_array L.rt _ _ _ (fun _ _ _ => ?_); presG)
    | (split <;> presG)
    | (dsimp +zetaHave only; presG))

namespace Compiler

theorem cConcat_G (n : Nat) (it : Nat → BuilderM ThompsonRef) (hit : ∀ i, PresBy P (it i)) :
    PresBy P (cConcat n it) := by
  unfold cConcat
  presG


theorem cAltIter_G (it : Array (BuilderM ThompsonRef)) (hit : ∀ m ∈ it.toList, PresBy P m) :
    PresBy P (cAltIter it) := by
  have hg : ∀ i m, it[i]? = some m → PresBy P m := fun i m h =>
    hit m (Array.mem_toList_iff.2 (Array.mem_of_getElem? h))
  unfold cAltIter
  split
  · rename_i firstM h0
    have := hg 0 firstM h0
    refine PresBy.bind L.rt this (fun first => ?_)
    split
    · rename_i secondM h1
      have := hg 1 secondM h1
      refine PresBy.bind L.rt this (fun second => ?_)
      refine PresBy.bind L.rt (L.addUnion _) (fun union => ?_)
      refine PresBy.bind L.rt L.addEmpty (fun endId => ?_)
      refine PresBy.bind L.rt (L.patch _ _) (fun _ => ?_)
      refine PresBy.bind L.rt (L.patch _ _) (fun _ => ?_)
      refine PresBy.bind L.rt (L.patch _ _) (fun _ => ?_)
      refine PresBy.bind L.rt (L.patch _ _) (fun _ => ?_)
      refine PresBy.bind L.rt ?_ (fun _ => PresBy.pure L.rt _)
      refine PresBy.forIn_subarray L.rt _ _ _ (fun m hm _ => ?_)
      have := hit m (mem_toSubarray _ _ _ _ hm)
      presG
    · presG
  · presG

end Compiler

end P20_13t3b

section P20_13t3b
open Builder (PresBy)
variable {P : Builder → Builder → Prop} (L : Compiler.CLeaves P)
include L
namespace Compiler

theorem Utf8Compiler.new_G : PresBy P Utf8Compiler.new := by
  unfold Utf8Compiler.new
  presG

theorem Utf8Compiler.compile_G (self : Utf8Compiler) (node : Array Transition) :
    PresBy P (self.compile node) := by
  unfold Utf8Compiler.compile
  presG


end Compiler
end P20_13t3b

section P20_13t3b
open Builder (PresBy)
variable {P : Builder → Builder → Prop} (L : Compiler.CLeaves P)
include L
namespace Compiler

theorem Utf8Compiler.compileFrom_loop_G (k : Nat) : ∀ (n : Nat) (self : Utf8Compiler) (next : StateID),
    self.uncompiled.size ≤ n →
    PresBy P (forIn (m := BuilderM) Lean.Loop.mk (self, next) (Utf8Compiler.compileFromBody k)) := by
  intro n
  induction n with
  | zero =>
    intro self next hn s r s' h
    simp only [ForIn.forIn] at h
    rw [Lean.Loop.forIn_eq_of_monadTail, bind_ok] at h
    obtain ⟨st, s1, h1, h2⟩ := h
    have hc : ¬ (k + 1 < self.uncompiled.size) := by omega
    simp only [Utf8Compiler.compileFromBody, hc, ↓reduceIte] at h1
    rw [pure_ok] at h1
    obtain ⟨rfl, rfl⟩ := h1
    simp only [] at h2
    rw [pure_ok] at h2
    obtain ⟨rfl, rfl⟩ := h2
    exact L.rt.refl _
  | succ n ih =>
    intro self next s r s' hn h
    simp only [ForIn.forIn] at h
    rw [Lean.Loop.forIn_eq_of_monadTail, bind_ok] at h
    obtain ⟨st, s1, h1, h2⟩ := h
    by_cases hc : k + 1 < self.uncompiled.size
    · simp only [Utf8Compiler.compileFromBody, hc, ↓reduceIte] at h1
      rw [bind_ok] at h1
      obtain ⟨⟨id, u2⟩, s2, h3, h4⟩ := h1
      rw [pure_ok] at h4
      obtain ⟨rfl, rfl⟩ := h4
      simp only [] at h2
      have hk := Utf8Compiler.compile_keeps h3
      have hsz : u2.uncompiled.size ≤ n := by
        rw [hk]; simp only [Utf8Compiler.popFreeze, Array.size_pop]; omega
      exact L.rt.trans (Utf8Compiler.compile_G L _ _ _ _ _ h3) (ih _ _ hsz _ _ _ h2)
    · simp only [Utf8Compiler.compileFromBody, hc, ↓reduceIte] at h1
      rw [pure_ok] at h1
      obtain ⟨rfl, rfl⟩ := h1
      simp only [] at h2
      rw [pure_ok] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact L.rt.refl _

theorem Utf8Compiler.compileFrom_G (self : Utf8Compiler) (fromIdx : Nat) :
    PresBy P (self.compileFrom fromIdx) := by
  unfold Utf8Compiler.compileFrom
  refine PresBy.bind L.rt ?_ (fun _ => PresBy.pure L.rt _)
  exact Utf8Compiler.compileFrom_loop_G L fromIdx _ _ _ (Nat.le_refl _)

set_option hygiene false in
macro_rules
  | `(tactic| presG) => `(tactic| first
    | with_reducible exact Utf8Compiler.new_G L
    | with_reducible exact Utf8Compiler.compile_G L _ _
    | with_reducible exact Utf8Compiler.compileFrom_G L _ _)

theorem Utf8Compiler.add_G (self : Utf8Compiler) (ranges : Array Utf8.Utf8Range) :
    PresBy P (self.add ranges) := by
  unfold Utf8Compiler.add
  presG

theorem Utf8Compiler.finish_G (self : Utf8Compiler) : PresBy P self.finish := by
  unfold Utf8Compiler.finish
  presG

set_option hygiene false in
macro_rules
  | `(tactic| presG) => `(tactic| first
    | with_reducible exact Utf8Compiler.add_G L _ _
    | with_reducible exact Utf8Compiler.finish_G L _)

theorem cLiteral_G (bytes : ByteArray) : PresBy P (cLiteral bytes) := by
  unfold cLiteral
  exact cConcat_G L _ _ (fun _ => cRange_G L _ _)

end Compiler
end P20_13t3b

section P20_13t3b
open Builder (PresBy)
variable {P : Builder → Builder → Prop} (L : Compiler.CLeaves P)
include L
namespace Compiler


theorem cUnicodeClass_G (cls : ClassUnicode) : PresBy P (cUnicodeClass cls) := by
  unfold cUnicodeClass
  split
  · presG
  · refine L.revBranch ?_
    presG

end Compiler
end P20_13t3b

section P20_13t3b
open Builder (PresBy)
variable {P : Builder → Builder → Prop} (L : Compiler.CLeaves P)
include L
namespace Compiler

set_option hygiene false in
macro_rules
  | `(tactic| presG) => `(tactic| first
    | with_reducible exact cUnicodeClass_G L _
    | with_reducible exact cLiteral_G L _
    | with_reducible exact cByteClass_G L _
    | with_reducible exact cConcat_G L _ _ (fun _ => by assumption))

theorem cZeroOrOne_G (comp : Compiler) (expr : Hir) (greedy : Bool) (hc : PresBy P (comp.c expr)) :
    PresBy P (comp.cZeroOrOne expr greedy) := by
  unfold cZeroOrOne
  presG

theorem cExactly_G (comp : Compiler) (expr : Hir) (n : UInt32) (hc : PresBy P (comp.c expr)) :
    PresBy P (comp.cExactly expr n) := by
  unfold cExactly
  exact cConcat_G L _ _ (fun _ => hc)

theorem cBounded_G (comp : Compiler) (expr : Hir) (greedy : Bool) (min max : UInt32)
    (hc : PresBy P (comp.c expr)) : PresBy P (comp.cBounded expr greedy min max) := by
  have hE := cExactly_G L comp expr min hc
  unfold cBounded
  presG

theorem cAtLeast_G (comp : Compiler) (expr : Hir) (greedy : Bool) (n : UInt32)
    (hc : PresBy P (comp.c expr)) : PresBy P (comp.cAtLeast expr greedy n) := by
  have hE : ∀ k, PresBy P (comp.cExactly expr k) := fun k => cExactly_G L comp expr k hc
  unfold cAtLeast
  presG

theorem cRepetition_G (comp : Compiler) (rep : Hir.Repetition) (hc : PresBy P (comp.c rep.sub)) :
    PresBy P (comp.cRepetition rep) := by
  unfold cRepetition
  split
  · split
    · exact cZeroOrOne_G L comp _ _ hc
    · split
      · exact cExactly_G L comp _ _ hc
      · exact cBounded_G L comp _ _ _ _ hc
  · exact cAtLeast_G L comp _ _ _ hc

theorem cCap_G (comp : Compiler) (index : UInt32) (name : Option String) (expr : Hir)
    (hc : PresBy P (comp.c expr)) : PresBy P (comp.cCap index name expr) := by
  unfold cCap
  presG

end Compiler
end P20_13t3b

section P20_13t3b
open Builder (PresBy)
variable {P : Builder → Builder → Prop} (L : Compiler.CLeaves P)
include L
namespace Compiler

theorem cAltSlice_G (comp : Compiler) (subs : Array Hir) (hrevc : comp.config.getReverse = false)
    (hit : ∀ x ∈ subs.toList, PresBy P (comp.c x)) : PresBy P (comp.cAltSlice subs) := by
  intro s a s' h
  rw [cAltSlice.eq_1] at h
  split at h
  · refine cAltIter_G L (subs.map comp.c) (fun m hm => ?_) s a s' h
    have hm' : m ∈ subs.toList.map comp.c := by simpa using hm
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm'
    exact hit x hx
  · simp only [hrevc, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨t, hw, -, -, hc⟩ := trieAlt (Array.filterMap altLit subs) h
    exact LiteralTrie.compile_G L.toLeaves t hw s a s' hc

/-- `c` for every well formed HIR, by the induction of `c_hir` (P20.13o), with `PresBy P (comp.c sub)` for the
sub-HIRs: the compiler keeps the pattern frame and adds no `match` state (from a forward builder). -/
theorem c_G (comp : Compiler) (hrevc : comp.config.getReverse = false) (expr : Hir) (hwf : expr.WF) :
    PresBy P (comp.c expr) := by
  induction hwf with
  | empty => rw [c.eq_1]; exact cEmpty_G L
  | literal lit => rw [c.eq_2]; exact cLiteral_G L _
  | classBytes cls hc => rw [c.eq_3]; exact cByteClass_G L _
  | classUnicode cls hc => rw [c.eq_4]; exact cUnicodeClass_G L _
  | look l => rw [c.eq_5]; exact cLook_G L _
  | repetition rep hm hsub ih => rw [c.eq_6]; exact cRepetition_G L comp rep ih
  | capture cap hsub ih =>
    obtain ⟨index, name, sub⟩ := cap
    rw [c.eq_7]
    exact cCap_G L comp index name sub ih
  | concat subs hsubs ih =>
    rw [c.eq_8]
    refine cConcat_G L _ _ (fun i => ?_)
    by_cases hi : i < subs.size
    · simp only [hi, ↓reduceDIte]
      exact ih _ (Array.mem_toList_iff.2 (Array.getElem_mem hi))
    · simp only [hi, ↓reduceDIte]
      exact cEmpty_G L
  | alternation subs hsubs ih =>
    rw [c.eq_9]
    exact cAltSlice_G L comp subs hrevc ih

end Compiler
end P20_13t3b

section P20_13t3b
open Builder (PresBy)
variable {P : Builder → Builder → Prop} (L : Compiler.CLeaves P)
include L
namespace Compiler

theorem compilePattern_G (comp : Compiler) (hrevc : comp.config.getReverse = false) (e : Hir)
    (hwf : e.WF) : PresBy P (comp.compilePattern e) := by
  unfold Compiler.compilePattern
  refine PresBy.bind L.rt L.startPattern (fun _ => ?_)
  refine PresBy.bind L.rt (cCap_G L comp 0 none e (c_G L comp hrevc e hwf)) (fun one => ?_)
  refine PresBy.bind L.rt L.addMatch (fun _ => ?_)
  refine PresBy.bind L.rt (L.patch _ _) (fun _ => ?_)
  refine PresBy.bind L.rt (L.finishPattern _) (fun _ => ?_)
  exact PresBy.pure L.rt _

theorem compileStarts_G (comp : Compiler) (hrevc : comp.config.getReverse = false) (exprs : Array Hir)
    (hwf : ∀ h ∈ exprs.toList, h.WF) : PresBy P (comp.compileStarts exprs) := by
  have hdot : PresBy P (comp.c (Hir.dot .anyByte)) := by
    obtain ⟨cls, -, p, hd⟩ := Compiler.dot_anyByte
    rw [hd, Compiler.c.eq_3]
    exact cByteClass_G L cls
  have hall : PresBy P (cAltIter (exprs.map comp.compilePattern)) := by
    refine cAltIter_G L _ (fun m hm => ?_)
    have hm' : m ∈ exprs.toList.map comp.compilePattern := by simpa using hm
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm'
    exact compilePattern_G L comp hrevc x (hwf x hx)
  unfold Compiler.compileStarts
  refine PresBy.bind L.rt (L.setSizeLimit _) (fun _ => ?_)
  dsimp +zetaHave only
  simp only [hrevc, Bool.false_eq_true, ↓reduceIte]
  split
  · refine PresBy.bind L.rt (cEmpty_G L) (fun pr => ?_)
    refine PresBy.bind L.rt hall (fun ca => ?_)
    refine PresBy.bind L.rt (L.patch _ _) (fun _ => ?_)
    exact PresBy.pure L.rt _
  · refine PresBy.bind L.rt (cAtLeast_G L comp _ _ _ hdot) (fun pr => ?_)
    refine PresBy.bind L.rt hall (fun ca => ?_)
    refine PresBy.bind L.rt (L.patch _ _) (fun _ => ?_)
    exact PresBy.pure L.rt _

end Compiler
end P20_13t3b

theorem Compiler.CLeaves.utf : Compiler.CLeaves Builder.UtfF where
  toLeaves := Builder.Leaves.utf
  isReverse := by
    intro s a s' h
    rw [Compiler.isReverse_run] at h
    injection h with h; injection h with _ h2
    rw [← h2]; exact Builder.UtfF.refl _
  revBranch := by
    intro α A B hB s a s' h hs
    rw [Compiler.bind_ok] at h
    obtain ⟨b, s1, h1, h2⟩ := h
    rw [Compiler.isReverse_run] at h1
    injection h1 with h1; injection h1 with hb h1'
    have hb' : b = false := by rw [← hb]; exact hs
    subst hb'
    subst h1'
    simpa using hB s a s' h2 hs

/-- `compileStarts` leaves the builder's `utf8` flag as it found it. No fragment lemma says it (`Builder.Compiled`
and `Builder.Pre` keep `reverse`, `lookMatcher`, the pattern frame and the `match` states, not `utf8`; only
`Builder.setUtf8` writes it, and the compiler never calls that), so `build_shape`'s `nfa.utf8 = b.utf8` would not give
`compile_spec` the configured value without it. A forward builder under a forward configuration, well formed HIRs
(`c` reads `isReverse` and the HIR's shape). -/
theorem Compiler.compileStarts_utf8 (comp : Compiler) (exprs : Array Hir)
    (hwf : ∀ h ∈ exprs.toList, h.WF) (hrevc : comp.config.getReverse = false)
    {b0 b : Builder} {a u : StateID} (hrev : b0.reverse = false)
    (h : comp.compileStarts exprs b0 = .ok ((a, u), b)) : b.utf8 = b0.utf8 := by
  exact (Compiler.compileStarts_G Compiler.CLeaves.utf comp hrevc exprs hwf b0 (a, u) b h hrev).1

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.Compiler.compileStarts_utf8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Compiler.compileStarts_utf8

-- ===== P20.13t3c: `compileStarts_spec` =====

namespace Builder

theorem patchAt_id_of_fixed {sts : Array Builder.State} {f t : StateID} {st : Builder.State}
    (h : sts[f.asUsize]? = some st) (hf : Builder.patchState t st = st) : Builder.patchAt sts f t = sts := by
  apply Array.ext_getElem?
  intro u
  rw [Builder.patchAt_getElem?]
  by_cases hu : f.asUsize = u
  · subst hu; rw [Builder.ifPos rfl, h]; simp [hf]
  · rw [Builder.ifNeg hu]

end Builder

section P20_13t3c
namespace Compiler

/-- What `cAltIter_acceptingS` carries besides `AltInv` and `AltExtra`: the start pattern of member `i` (`i < k`) is the
start of a fragment that accepts `R i` in the current states, not at the union, and `Q` holds of its index. -/
def Compiler.AltSP (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (R : Nat → PatternID → Nat → Nat → Prop)
    (Q : Nat → Prop) (s : Builder) (un : StateID) (k : Nat) (st : Builder) : Prop :=
  ∀ i, i < k → ∃ (ra : ThompsonRef) (lo hi : Nat), st.startPatterns[s.startPatterns.size + i]? = some ra.start ∧
    s.states.size ≤ lo ∧ Builder.Accepting lm hay hs st.states ra lo hi (R i) ∧
    (∀ u, lo ≤ u → u < hi → u ≠ un.asUsize) ∧ Q (s.startPatterns.size + i)

theorem Compiler.AltSP.step {lm : LookMatcher} {hay : ByteArray} {hs : Nat}
    {R : Nat → PatternID → Nat → Nat → Prop} {Q : Nat → Prop} {s : Builder} {un en : StateID} {k : Nat}
    {st st2 st3 st4 : Builder} {c : ThompsonRef} {pid : PatternID}
    (hI : Compiler.AltInv lm hay hs R s un en k st) (hX : Compiler.AltExtra s un en k st)
    (hS : Compiler.AltSP lm hay hs R Q s un k st)
    (hA : Builder.Accepting lm hay hs st2.states c st.states.size st2.states.size (R k))
    (hM : st2.states[c.end.asUsize]? = some (Builder.State.match pid))
    (hG : st.states.size ≤ st2.states.size)
    (hF : ∀ u, u < st.states.size → st2.states[u]? = st.states[u]?)
    (hSP : st2.startPatterns = st.startPatterns.push c.start) (hQ : Q st.startPatterns.size)
    (hp3 : Builder.patch un c.start st2 = .ok (PUnit.unit, st3))
    (hp4 : Builder.patch c.end en st3 = .ok (PUnit.unit, st4)) :
    Compiler.AltSP lm hay hs R Q s un (k + 1) st4 := by
  obtain ⟨hrev, hlm, hlo, hsz, hfr, hsp, hen, alts, ra, lob, hib, hun, -⟩ := hI
  obtain ⟨hs3, -, -⟩ := Builder.patch_meta hp3
  obtain ⟨hs4, -, -⟩ := Builder.patch_meta hp4
  obtain ⟨hpa3, hqa3⟩ := Builder.patch_fields hp3
  obtain ⟨hpa4, hqa4⟩ := Builder.patch_fields hp4
  have hunlt : un.asUsize < st.states.size := (Array.getElem?_eq_some_iff.1 hun).1
  have hun2 : st2.states[un.asUsize]? = some (Builder.State.union alts) := by
    rw [hF _ hunlt]; exact hun
  obtain ⟨hZ1, hZ2, hZ3⟩ := Builder.reg_states (en := en) (cs := c.start) hun2 hM
  have hY : st4.states = Builder.patchAt (Builder.patchAt st2.states un c.start) c.end en := by
    rw [hs4, hs3]
  rw [← hY] at hZ1 hZ2 hZ3
  have hsz4 : st4.states.size = st2.states.size := by rw [hZ1]
  have hsp4 : st4.startPatterns = st.startPatterns.push c.start := by rw [hqa4, hqa3, hSP]
  have hcnt := hX.2.1
  have hg := hA.hi_le
  intro i hi
  by_cases hik : i = k
  · subst hik
    refine ⟨c, st.states.size, st2.states.size, ?_, hsz, ?_, fun u h1 h2 => by omega, ?_⟩
    · rw [hsp4, ← hcnt, Array.getElem?_push_size]
    · exact hA.mono (by omega) (fun u h1 h2 => hZ3 u (by omega))
    · rw [← hcnt]; exact hQ
  · obtain ⟨rb, lo, hi', hq, hlo', hAi, hne, hQi⟩ := hS i (by omega)
    refine ⟨rb, lo, hi', ?_, hlo', ?_, hne, hQi⟩
    · rw [hsp4, Array.getElem?_push, Builder.ifNeg (by omega)]; exact hq
    · exact hAi.mono (by have := hAi.hi_le; omega) (fun u h1 h2 => by
        rw [hZ3 u (hne u h1 h2), hF u (Nat.lt_of_lt_of_le h2 hAi.hi_le)])

theorem Compiler.cAltIter_acceptingS (lm : LookMatcher) (hay : ByteArray) (hs : Nat)
    (it : Array (BuilderM ThompsonRef)) (R : Nat → PatternID → Nat → Nat → Prop) (Q : Nat → Prop)
    {s s' : Builder} {r : ThompsonRef} (hrev : s.reverse = false) (hpat : s.patternId = none)
    (hit : ∀ (i : Nat) (m : BuilderM ThompsonRef) (a a' : Builder) (ra : ThompsonRef), it[i]? = some m →
      a.reverse = false → a.patternId = none → a.startPatterns.size = s.startPatterns.size + i →
      m a = .ok (ra, a') →
      Builder.Accepting lm hay hs a'.states ra a.states.size a'.states.size (R i) ∧
        (∃ pid, a'.states[ra.end.asUsize]? = some (Builder.State.match pid)) ∧
        a.states.size ≤ a'.states.size ∧ (∀ u, u < a.states.size → a'.states[u]? = a.states[u]?) ∧
        a'.reverse = a.reverse ∧ a'.lookMatcher = a.lookMatcher ∧
        (Builder.SparseSorted a.states → Builder.SparseSorted a'.states) ∧
        (∀ (u : Nat) (st : Builder.State), a.states.size ≤ u → u < a'.states.size →
          a'.states[u]? = some st → ∀ n ∈ st.succs, a.states.size ≤ n.asUsize ∧ n.asUsize < a'.states.size) ∧
        a'.patternId = none ∧ a'.startPatterns.size = a.startPatterns.size + 1 ∧
        a'.startPatterns = a.startPatterns.push ra.start ∧ Q a.startPatterns.size)
    (h : Compiler.cAltIter it s = .ok (r, s')) :
    Builder.Accepting lm hay hs s'.states r s.states.size s'.states.size
      (fun pid a b => ∃ i, i < it.size ∧ R i pid a b) ∧
      s.states.size ≤ s'.states.size ∧ (∀ u, u < s.states.size → s'.states[u]? = s.states[u]?) ∧
      s'.reverse = s.reverse ∧ s'.lookMatcher = s.lookMatcher ∧
      (Builder.SparseSorted s.states → Builder.SparseSorted s'.states) ∧
      ((∃ X : StateID → Prop, X r.start ∧ (∀ y, X y → s.states.size ≤ y.asUsize ∧ y.asUsize < s'.states.size) ∧
          (∀ y, X y → ∀ st, s'.states[y.asUsize]? = some st → ∀ n ∈ st.succs, X n)) ∧
        s'.patternId = none ∧ s'.startPatterns.size = s.startPatterns.size + it.size) ∧
      (Builder.patchAt s'.states r.end .ZERO = s'.states ∧
        ∀ i, i < it.size → ∃ (ra : ThompsonRef) (lo hi : Nat),
          s'.startPatterns[s.startPatterns.size + i]? = some ra.start ∧ s.states.size ≤ lo ∧
          Builder.Accepting lm hay hs s'.states ra lo hi (R i) ∧ Q (s.startPatterns.size + i)) := by
  unfold Compiler.cAltIter at h
  rcases h0 : it[0]? with _ | m0
  · rw [h0] at h
    simp only at h
    have hsz0 : it.size = 0 := by
      have := Array.getElem?_eq_none_iff.1 h0
      omega
    unfold Compiler.cFail at h
    rw [Compiler.bind_ok] at h
    obtain ⟨id, s1, h1, h2⟩ := h
    rw [Compiler.pure_ok] at h2
    obtain ⟨hr, hs'⟩ := h2
    subst hr; subst hs'
    rw [Builder.addFail_eq] at h1
    obtain ⟨hst, hid, hrev', hlm⟩ := Builder.addSpec_ok h1
    have hsz : s'.states.size = s.states.size + 1 := by simp [hst]
    have hget : s'.states[id.asUsize]? = some Builder.State.fail := by simp [hst, hid]
    have hext : (∃ X : StateID → Prop, X (⟨id, id⟩ : ThompsonRef).start ∧
          (∀ y, X y → s.states.size ≤ y.asUsize ∧ y.asUsize < s'.states.size) ∧
          (∀ y, X y → ∀ st, s'.states[y.asUsize]? = some st → ∀ n ∈ st.succs, X n)) ∧
        s'.patternId = none ∧ s'.startPatterns.size = s.startPatterns.size + it.size := by
      obtain ⟨hp1, hq1, -⟩ := Builder.addSpec_pre0 (st := .fail) (fun pid => by simp) s id s' h1
      refine ⟨⟨fun y => y = id, rfl, fun y hy => ?_, fun y hy st hst' n hn => ?_⟩, hp1.trans hpat,
        by rw [hq1]; omega⟩
      · subst hy; omega
      · subst hy; rw [hget] at hst'; cases hst'; simp [Builder.State.succs] at hn
    refine ⟨⟨Nat.le_refl _, ⟨by show _ ≤ id.asUsize; omega, by show id.asUsize < _; omega⟩, ?_, ?_⟩,
      by omega, ?_, hrev', hlm, fun hsp => by rw [hst]; exact hsp.push (fun ts h => by cases h), hext,
      Builder.patchAt_id_of_fixed (st := .fail) hget rfl, fun i hi => absurd hi (by omega)⟩
    · intro u st hlo hhi hst' n hn
      have hu : u = id.asUsize := by omega
      subst hu
      rw [hget] at hst'
      cases hst'
      simp [Builder.State.succs] at hn
    · intro sts' hag pid s0 e
      have h1' : sts'[id.asUsize]? = some Builder.State.fail := by
        rw [hag _ (by omega) (by omega)]; exact hget
      constructor
      · rintro ⟨m, hp, hm⟩
        exfalso
        cases hp with
        | refl => rw [h1'] at hm; cases hm
        | step _ y _ hy _ =>
          obtain ⟨st, hst', hv⟩ := hy.succ
          rw [h1'] at hst'
          cases hst'
          simp [Builder.State.succs] at hv
      · rintro ⟨i, hi, -⟩; omega
    · intro u hu; simp [hst, Array.getElem?_push, show u ≠ s.states.size by omega]
  · rw [h0] at h
    simp only at h
    rw [Compiler.bind_ok] at h
    obtain ⟨first, s1, hf, h⟩ := h
    have hi0 : 0 < it.size := (Array.getElem?_eq_some_iff.1 h0).1
    obtain ⟨A0, M0, G0, F0, V0, L0, P0, C0, PI0, SZ0, SPa0, Q0⟩ := hit 0 m0 s s1 first h0 hrev hpat (by simp) hf
    have hrev1 : s1.reverse = false := by rw [V0]; exact hrev
    rcases h1 : it[1]? with _ | m1
    · rw [h1] at h
      simp only at h
      rw [Compiler.pure_ok] at h
      obtain ⟨hr, hs'⟩ := h
      subst hr; subst hs'
      have hsz1 : it.size = 1 := by
        have := Array.getElem?_eq_none_iff.1 h1
        omega
      refine ⟨A0.congr (fun pid a b => ?_), G0, F0, V0, L0, P0,
        ⟨⟨fun y => s.states.size ≤ y.asUsize ∧ y.asUsize < s'.states.size, A0.start_mem, fun y hy => hy,
          fun y hy st hst n hn => C0 y.asUsize st hy.1 hy.2 hst n hn⟩, PI0, by rw [SZ0]; omega⟩,
        ⟨Builder.patchAt_id_of_match M0.choose_spec, fun i hi => ?_⟩⟩
      constructor
      · intro hm; exact ⟨0, hi0, hm⟩
      · rintro ⟨i, hi, hm⟩
        have : i = 0 := by omega
        subst this
        exact hm
      have : i = 0 := by omega
      subst this
      exact ⟨r, s.states.size, s'.states.size, by rw [SPa0]; simp, Nat.le_refl _, A0, by simpa using Q0⟩
    · rw [h1] at h
      simp only at h
      rw [Compiler.bind_ok] at h
      obtain ⟨second, s2, hs2, h⟩ := h
      rw [Compiler.bind_ok] at h
      obtain ⟨un, s3, hu, h⟩ := h
      rw [Compiler.bind_ok] at h
      obtain ⟨en, s4, he, h⟩ := h
      rw [Compiler.bind_ok] at h
      obtain ⟨_, s5, hp1, h⟩ := h
      rw [Compiler.bind_ok] at h
      obtain ⟨_, s6, hp2, h⟩ := h
      rw [Compiler.bind_ok] at h
      obtain ⟨_, s7, hp3, h⟩ := h
      rw [Compiler.bind_ok] at h
      obtain ⟨_, s8, hp4, h⟩ := h
      rw [Compiler.bind_ok] at h
      obtain ⟨_, s9, hloop, h⟩ := h
      rw [Compiler.pure_ok] at h
      obtain ⟨hr, hs'⟩ := h
      subst hr; subst hs'
      have hi1 : 1 < it.size := (Array.getElem?_eq_some_iff.1 h1).1
      obtain ⟨A1, M1, G1, F1, V1, L1, P1, C1, PI1, SZ1, SPa1, Q1⟩ := hit 1 m1 s1 s2 second h1 hrev1 PI0 SZ0 hs2
      have hrev2 : s2.reverse = false := by rw [V1]; exact hrev1
      rw [Builder.addUnion_eq] at hu
      obtain ⟨hst3, hid3, hrev3, hlm3⟩ := Builder.addSpec_ok hu
      rw [Builder.addEmpty_eq] at he
      obtain ⟨hst4, hid4, hrev4, hlm4⟩ := Builder.addSpec_ok he
      obtain ⟨hs5, hr5, hl5⟩ := Builder.patch_meta hp1
      obtain ⟨hs6, hr6, hl6⟩ := Builder.patch_meta hp2
      obtain ⟨hs7, hr7, hl7⟩ := Builder.patch_meta hp3
      obtain ⟨hs8, hr8, hl8⟩ := Builder.patch_meta hp4
      obtain ⟨pid0, hM0⟩ := M0
      obtain ⟨pid1, hM1⟩ := M1
      have hsz3 : s3.states.size = s2.states.size + 1 := by simp [hst3]
      have hsz4 : s4.states.size = s2.states.size + 2 := by simp [hst4, hsz3]
      have hZu : s4.states[un.asUsize]? = some (Builder.State.union #[]) := by
        rw [hid3]
        simp [hst4, hst3, Array.getElem?_push]
      have hZe : s4.states[en.asUsize]? = some (Builder.State.empty .ZERO) := by
        rw [hid4, hst4, Array.getElem?_push_size]
      have hag4 : ∀ i, i < s2.states.size → s4.states[i]? = s2.states[i]? := by
        intro i hi
        simp [hst4, hst3, Array.getElem?_push, show i ≠ s2.states.size by omega]
        intro h; omega
      have hag41 : ∀ i, i < s1.states.size → s4.states[i]? = s1.states[i]? :=
        fun i hi => (hag4 i (by omega)).trans (F1 i hi)
      have hfe : first.end.asUsize < s1.states.size := (Array.getElem?_eq_some_iff.1 hM0).1
      have hse : second.end.asUsize < s2.states.size := (Array.getElem?_eq_some_iff.1 hM1).1
      have hM0' : s4.states[first.end.asUsize]? = some (Builder.State.match pid0) := by
        rw [hag41 _ hfe]; exact hM0
      have hM1' : s4.states[second.end.asUsize]? = some (Builder.State.match pid1) := by
        rw [hag4 _ hse]; exact hM1
      have hunv : un.asUsize = s2.states.size := hid3
      have henv : en.asUsize = s2.states.size + 1 := by rw [hid4, hsz3]
      have hS6 : s6.states = Builder.patchAt (Builder.patchAt s4.states un first.start) first.end en := by
        rw [hs6, hs5]
      obtain ⟨Z1, Z2, Z3⟩ := Builder.reg_states (en := en) (cs := first.start) hZu hM0'
      rw [← hS6] at Z1 Z2 Z3
      have hM1'' : s6.states[second.end.asUsize]? = some (Builder.State.match pid1) := by
        rw [Z3 _ (by omega)]; exact hM1'
      have hS8 : s8.states = Builder.patchAt (Builder.patchAt s6.states un second.start) second.end en := by
        rw [hs8, hs7]
      obtain ⟨Y1, Y2, Y3⟩ := Builder.reg_states (en := en) (cs := second.start) Z2 hM1''
      rw [← hS8] at Y1 Y2 Y3
      have hsz8 : s8.states.size = s2.states.size + 2 := by rw [Y1, Z1, hsz4]
      have hag8 : ∀ i, i ≠ un.asUsize → i < s2.states.size → s8.states[i]? = s2.states[i]? :=
        fun i hi1 hi2 => by rw [Y3 i hi1, Z3 i hi1, hag4 i hi2]
      have hbase : Compiler.AltInv lm hay hs R s un en 2 s8 := by
        have hrs8 : s8.reverse = s.reverse := by
          rw [hr8, hr7, hr6, hr5, hrev4, hrev3, V1, V0]
        have hsm0 := A0.start_mem
        have hsm1 := A1.start_mem
        refine ⟨by rw [hrs8]; exact hrev, ?_, by omega, by omega, ?_, ?_, ?_, ?_⟩
        · rw [hl8, hl7, hl6, hl5, hlm4, hlm3, L1, L0]
        · intro u hu
          rw [hag8 u (by omega) (by omega), F1 u (by omega), F0 u hu]
        · intro hsp
          rw [hS8, hS6, hst4, hst3]
          exact ((((((P1 (P0 hsp)).push (fun ts h => by cases h)).push
            (fun ts h => by cases h)).patchAt _ _).patchAt _ _).patchAt _ _).patchAt _ _
        · rw [Y3 _ (by omega), Z3 _ (by omega)]
          exact hZe
        · refine ⟨((#[] : Array StateID).push first.start).push second.start,
            fun i => if i = 0 then first else second,
            fun i => if i = 0 then s.states.size else s1.states.size,
            fun i => if i = 0 then s1.states.size else s2.states.size, Y2, ?_, ?_, ?_, ?_⟩
          · intro a ha
            simp only [Array.toList_push, List.nil_append, List.mem_append,
              List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl
            · exact ⟨0, by omega, by simp⟩
            · exact ⟨1, by omega, by simp⟩
          · intro i hi
            rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp
          · intro i hi
            rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
            · simp only [ite_true]
              refine ⟨A0.mono (by omega) (fun u h1 h2 => ?_), Nat.le_refl _, fun u h1 h2 => by omega⟩
              rw [hag8 u (by omega) (by omega), F1 u h2]
            · simp only [show (1 : Nat) ≠ 0 by omega, ite_false]
              refine ⟨A1.mono (by omega) (fun u h1 h2 => ?_), by omega, fun u h1 h2 => by omega⟩
              rw [hag8 u (by omega) h2]
          · intro u stu h1 h2 h3 n hn
            by_cases hu : u = un.asUsize
            · subst hu
              rw [Y2] at h3
              cases h3
              simp only [Builder.State.succs, Array.toList_push, List.nil_append,
                List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hn
              rcases hn with rfl | rfl
              · left; omega
              · left; omega
            · by_cases hu2 : u = en.asUsize
              · subst hu2
                rw [Y3 _ hu, Z3 _ hu, hZe] at h3
                cases h3
                simp only [Builder.State.succs, List.mem_singleton] at hn
                subst hn
                right; rfl
              · have hlt : u < s2.states.size := by omega
                rw [hag8 u hu hlt] at h3
                by_cases hl1 : u < s1.states.size
                · rw [F1 u hl1] at h3
                  rcases A0.closed u stu h1 hl1 h3 n hn with h | h
                  · left; omega
                  · right; exact h
                · rcases A1.closed u stu (by omega) hlt h3 n hn with h | h
                  · left; omega
                  · right; exact h
      have hbaseX : Compiler.AltExtra s un en 2 s8 := by
        obtain ⟨hp3a, hq3a, -⟩ := Builder.addSpec_pre0 (st := .union #[]) (fun pid => by simp) s2 un s3 hu
        obtain ⟨hp4a, hq4a, -⟩ := Builder.addSpec_pre0 (st := .empty .ZERO) (fun pid => by simp) s3 en s4 he
        obtain ⟨hp5a, hq5a⟩ := Builder.patch_fields hp1
        obtain ⟨hp6a, hq6a⟩ := Builder.patch_fields hp2
        obtain ⟨hp7a, hq7a⟩ := Builder.patch_fields hp3
        obtain ⟨hp8a, hq8a⟩ := Builder.patch_fields hp4
        have hsm0 := A0.start_mem
        have hsm1 := A1.start_mem
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hp8a, hp7a, hp6a, hp5a, hp4a, hp3a, PI1]
        · rw [hq8a, hq7a, hq6a, hq5a, hq4a, hq3a, SZ1, SZ0]
        · intro alts' hun' y hy
          rw [Y2] at hun'
          have : alts' = ((#[] : Array StateID).push first.start).push second.start := by
            injection hun' with h; injection h with h; exact h.symm
          subst this
          simp only [Array.toList_push, List.nil_append, List.mem_append,
            List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl
          · exact ⟨hsm0.1, by omega, by omega⟩
          · exact ⟨by omega, by omega, by omega⟩
        · intro u stu h1 h2 h3 h4 n hn
          by_cases hu : u = un.asUsize
          · subst hu
            rw [Y2] at h4
            cases h4
            simp only [Builder.State.succs, Array.toList_push, List.nil_append,
              List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hn
            rcases hn with rfl | rfl
            · exact ⟨hsm0.1, by omega, by omega⟩
            · exact ⟨by omega, by omega, by omega⟩
          · have hlt : u < s2.states.size := by omega
            rw [hag8 u hu hlt] at h4
            by_cases hl1 : u < s1.states.size
            · rw [F1 u hl1] at h4
              have := C0 u stu h1 hl1 h4 n hn
              exact ⟨this.1, by omega, by omega⟩
            · have := C1 u stu (by omega) hlt h4 n hn
              exact ⟨by omega, by omega, by omega⟩
      have hbaseS : Compiler.AltSP lm hay hs R Q s un 2 s8 := by
        obtain ⟨hp3a, hq3a, -⟩ := Builder.addSpec_pre0 (st := .union #[]) (fun pid => by simp) s2 un s3 hu
        obtain ⟨hp4a, hq4a, -⟩ := Builder.addSpec_pre0 (st := .empty .ZERO) (fun pid => by simp) s3 en s4 he
        obtain ⟨hp5a, hq5a⟩ := Builder.patch_fields hp1
        obtain ⟨hp6a, hq6a⟩ := Builder.patch_fields hp2
        obtain ⟨hp7a, hq7a⟩ := Builder.patch_fields hp3
        obtain ⟨hp8a, hq8a⟩ := Builder.patch_fields hp4
        have hsp8 : s8.startPatterns = (s.startPatterns.push first.start).push second.start := by
          rw [hq8a, hq7a, hq6a, hq5a, hq4a, hq3a, SPa1, SPa0]
        have hsz0 : s1.startPatterns.size = s.startPatterns.size + 1 := SZ0
        intro i hi
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · refine ⟨first, s.states.size, s1.states.size, ?_, Nat.le_refl _, ?_, fun u h1 h2 => by omega, by simpa using Q0⟩
          · rw [hsp8]; simp [Array.getElem?_push]
          · exact A0.mono (by omega) (fun u h1 h2 => by rw [hag8 u (by omega) (by omega), F1 u h2])
        · refine ⟨second, s1.states.size, s2.states.size, ?_, by omega, ?_, fun u h1 h2 => by omega, ?_⟩
          · rw [hsp8]
            have h := @Array.getElem?_push_size _ (s.startPatterns.push first.start) second.start
            simpa [Array.size_push] using h
          · exact A1.mono (by omega) (fun u h1 h2 => by rw [hag8 u (by omega) h2])
          · rw [hsz0] at Q1; exact Q1
      have hit2 : 2 ≤ it.size := by omega
      rw [Subarray.forIn_eq_forIn_toList, Compiler.toSubarray_two it hit2] at hloop
      have hfin := Builder.forIn_list_ok
        (fun (m : BuilderM ThompsonRef) (_ : PUnit) => (do
          let compiled ← m
          Builder.patch un compiled.start
          Builder.patch compiled.end en
          pure (ForInStep.yield PUnit.unit) : BuilderM (ForInStep PUnit)))
        (fun i _ st => Compiler.AltInv lm hay hs R s un en (2 + i) st ∧ Compiler.AltExtra s un en (2 + i) st ∧
          Compiler.AltSP lm hay hs R Q s un (2 + i) st) (it.toList.drop 2) ?_
        (it.toList.drop 2) 0 PUnit.unit s8 _ s'
        (fun j => by simp) (by simpa using And.intro hbase (And.intro hbaseX hbaseS)) hloop
      · have hlen : 2 + (0 + (it.toList.drop 2).length) = it.size := by simp; omega
        rw [hlen] at hfin
        obtain ⟨hI, hX, hS⟩ := hfin
        obtain ⟨hrevF, hlmF, -, hszF, hfrF, -, -⟩ := id hI
        refine ⟨Compiler.AltInv.final hI, hszF, hfrF, hrevF.trans hrev.symm, hlmF, hI.2.2.2.2.2.1, ?_⟩
        have hun0 : s.states.size ≤ un.asUsize ∧ un.asUsize < s'.states.size := by
          obtain ⟨_, _, hlo, _, _, _, _, _, _, _, _, hun, _⟩ := hI
          exact ⟨hlo, (Array.getElem?_eq_some_iff.1 hun).1⟩
        have hene : un.asUsize ≠ en.asUsize := by
          obtain ⟨_, _, _, _, _, _, hen, _, _, _, _, hun, _⟩ := hI
          intro h; rw [h, hen] at hun; cases hun
        have hextra : Builder.patchAt s'.states (⟨un, en⟩ : ThompsonRef).end .ZERO = s'.states ∧
            ∀ i, i < it.size → ∃ (ra : ThompsonRef) (lo hi : Nat),
              s'.startPatterns[s.startPatterns.size + i]? = some ra.start ∧ s.states.size ≤ lo ∧
              Builder.Accepting lm hay hs s'.states ra lo hi (R i) ∧ Q (s.startPatterns.size + i) :=
          ⟨Builder.patchAt_id_of_fixed (st := .empty .ZERO) hI.2.2.2.2.2.2.1 rfl, fun i hi => by
            obtain ⟨ra, lo, hi', hq, hlo', hAi, -, hQi⟩ := hS i hi
            exact ⟨ra, lo, hi', hq, hlo', hAi, hQi⟩⟩
        refine ⟨⟨⟨fun y => s.states.size ≤ y.asUsize ∧ y.asUsize < s'.states.size ∧ y.asUsize ≠ en.asUsize,
          ⟨hun0.1, hun0.2, hene⟩, fun y hy => ⟨hy.1, hy.2.1⟩, fun y hy st hst n hn => ?_⟩, hX.1, hX.2.1⟩, hextra⟩
        exact hX.2.2.2 y.asUsize st hy.1 hy.2.1 hy.2.2 hst n hn
      · intro i m b st hmem hP r st' hf
        have hmem' : it[2 + i]? = some m := by
          rw [List.getElem?_drop] at hmem
          simpa using hmem
        rw [Compiler.bind_ok] at hf
        obtain ⟨c, st2, hc, hf⟩ := hf
        rw [Compiler.bind_ok] at hf
        obtain ⟨_, st3, hq1, hf⟩ := hf
        rw [Compiler.bind_ok] at hf
        obtain ⟨_, st4, hq2, hf⟩ := hf
        rw [Compiler.pure_ok] at hf
        obtain ⟨hr, hst'⟩ := hf
        subst hst'
        obtain ⟨hPI, hPX, hPS⟩ := hP
        obtain ⟨A, M, G, F, V, L, P, C, PIc, SZc, SPc, Qc⟩ := hit (2 + i) m st st2 c hmem' hPI.1 hPX.1 hPX.2.1 hc
        obtain ⟨pid, hMp⟩ := M
        exact ⟨PUnit.unit, hr, Compiler.AltInv.step hPI A hMp G F V L P hq1 hq2,
          Compiler.AltExtra.step hPI hPX A.start_mem hMp G F V C PIc SZc hq1 hq2,
          Compiler.AltSP.step hPI hPX hPS A hMp G F SPc Qc hq1 hq2⟩

/-- The prefix `compileStarts` builds, from a builder with no states: its range is the whole array, it is its first
state, which is its start and its end, it holds no `match` state, and `GotoFrag` and `Frag` hold of it (the language
is the empty path, or, unanchored, any positions up to the haystack's end). -/
theorem prefix_bundle (comp : Compiler) (anch : Bool)
    {s0 s1 : Builder} {pr : ThompsonRef} (hs0 : s0.states = #[]) (hrev : s0.reverse = false)
    (h : (if anch then Compiler.cEmpty s0 else comp.cAtLeast (Hir.dot .anyByte) false 0 s0) = .ok (pr, s1)) :
    0 < s1.states.size ∧ pr.start = pr.end ∧ pr.start.asUsize = 0 ∧ s1.reverse = false ∧
    s1.lookMatcher = s0.lookMatcher ∧ s1.patternId = s0.patternId ∧ s1.startPatterns = s0.startPatterns ∧
    (∀ (u : Nat) (pid : PatternID), s1.states[u]? ≠ some (Builder.State.match pid)) ∧
    Builder.SparseSorted s1.states ∧
    (∀ (lm : LookMatcher) (hay : ByteArray) (hs : Nat), Builder.Frag lm hay hs s1.states pr 0 s1.states.size
        (fun x y => y = x ∨ (anch = false ∧ x ≤ y ∧ y ≤ hay.size))) ∧
    Builder.GotoFrag s1.states pr 0 s1.states.size ∧
    ((anch = true ∧ s1.states[0]? = some (Builder.State.empty .ZERO)) ∨
      (anch = false ∧ ∃ x, s1.states[0]? = some (Builder.State.unionReverse #[x]))) := by
  have h0 : s0.states.size = 0 := by rw [hs0]; rfl
  have hnomatch : ∀ (hP : Builder.Pre s0 s1), ∀ (u : Nat) (pid : PatternID),
      s1.states[u]? ≠ some (Builder.State.match pid) := by
    intro hP u pid hm
    have := hP.2.2 u pid hm
    rw [hs0] at this
    simp at this
  cases anch with
  | true =>
    simp only [↓reduceIte] at h
    have hP := cEmpty_pre s0 pr s1 h hrev
    have hC := cEmpty_compiled (default : LookMatcher) ByteArray.empty 0 h
    have hst : s1.states = #[Builder.State.empty .ZERO] ∧ pr.start = pr.end ∧ pr.start.asUsize = 0 := by
      unfold cEmpty at h
      rw [bind_ok] at h
      obtain ⟨id, s1', h1, h2⟩ := h
      rw [pure_ok] at h2
      obtain ⟨hr, hs'⟩ := h2
      subst hr; subst hs'
      rw [Builder.addEmpty_eq] at h1
      obtain ⟨hst, hid, -, -⟩ := Builder.addSpec_ok h1
      exact ⟨by rw [hst, hs0]; rfl, rfl, by rw [hid, h0]⟩
    obtain ⟨hst, hse, hz⟩ := hst
    refine ⟨by rw [hst]; decide, hse, hz, hP.2, hC.lookMatcher_eq, hP.1.1, hP.1.2.1,
      hnomatch hP.1, fun u ts hu => by rw [hst] at hu; cases u <;> simp at hu, ?_, ?_, Or.inl ⟨rfl, by rw [hst]; rfl⟩⟩
    · intro lm hay hs
      have := (cEmpty_compiled lm hay hs h).frag
      rw [h0] at this
      exact this.congr (fun a b => by simp)
    · have := cEmpty_goto h
      rw [h0] at this
      exact this
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have hdot : Builder.Pres (comp.c (Hir.dot .anyByte)) := by
      obtain ⟨cls, -, p, hd⟩ := Compiler.dot_anyByte
      rw [hd, Compiler.c.eq_3]
      exact cByteClass_pre cls
    have hP := cAtLeast_pre comp (Hir.dot .anyByte) false 0 hdot s0 pr s1 h hrev
    have hC := unanchoredPrefix_compiled comp (default : LookMatcher) ByteArray.empty 0 hrev h
    obtain ⟨hse, hz, hlt, x, hx⟩ := unanchoredPrefix_shape comp hrev h
    rw [h0] at hz
    refine ⟨by omega, hse, hz, hP.2, hC.1.lookMatcher_eq, hP.1.1, hP.1.2.1,
      hnomatch hP.1, hC.2 (fun u ts hu => by rw [hs0] at hu; simp at hu), ?_, ?_, Or.inr ⟨rfl, x, by rw [← hz]; exact hx⟩⟩
    · intro lm hay hs
      have := (unanchoredPrefix_compiled comp lm hay hs hrev h).1.frag
      rw [h0] at this
      exact this.congr (fun a b => by simp)
    · have := unanchoredPrefix_goto comp hrev h
      rw [h0] at this
      exact this

theorem compilePattern_pid (comp : Compiler) (e : Hir) {a a' : Builder} {ra : ThompsonRef}
    (hpat : a.patternId = none) (h : comp.compilePattern e a = .ok (ra, a')) :
    (PatternID.newUnchecked a.startPatterns.size).asUsize = a.startPatterns.size := by
  unfold Compiler.compilePattern at h
  rw [Compiler.bind_ok] at h
  obtain ⟨pid, s1, h1, -⟩ := h
  obtain ⟨e1, e2, -⟩ := Builder.startPattern_ok hpat h1
  rw [← e1]; exact e2

/-- The language `cAltIter_acceptingS` is asked for in `compileStarts_spec`: member `i` accepts, with the pattern id
`i`, what the `i`-th pattern matches. -/
def startsR (exprs : Array Hir) (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (i : Nat) (pid : PatternID)
    (x y : Nat) : Prop :=
  ∃ e, exprs[i]? = some e ∧ pid = PatternID.newUnchecked i ∧ pid.asUsize = i ∧ Matches lm hay hs e x y

/-- The index fact the per-pattern start needs: a pattern id built from `k` reads back as `k`. -/
def pidQ (k : Nat) : Prop := (PatternID.newUnchecked k).asUsize = k

/-- Patching never makes a `match` state. -/
theorem Builder.patchAt_match_inv {sts : Array Builder.State} {f t : StateID} {u : Nat} {pid : PatternID}
    (h : (Builder.patchAt sts f t)[u]? = some (Builder.State.match pid)) :
    sts[u]? = some (Builder.State.match pid) := by
  rw [Builder.patchAt_getElem?] at h
  by_cases hu : f.asUsize = u
  · rw [Builder.ifPos hu] at h
    cases hs : sts[u]? with
    | none => rw [hs] at h; simp at h
    | some st =>
      rw [hs] at h
      simp only [Option.map_some, Option.some.injEq] at h
      cases st <;> simp [Builder.patchState] at h ⊢ <;> simp_all
  · rw [Builder.ifNeg hu] at h; exact h

/-- A path from inside a region `X` to a state outside it, where every move out of the region goes to `q`, first
arrives at `q` (`Builder.PathTo.split` for `Path`: the target is any state outside the region). -/
theorem path_cut {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {sts : Array Builder.State}
    (X : StateID → Prop) (q : StateID) (hq : ¬ X q)
    (hX : ∀ u i v j, X u → Builder.Step lm hay hs sts (u, i) (v, j) → X v ∨ v = q)
    {x z : StateID × Nat} (hx : X x.1) (hz : ¬ X z.1) (h : Builder.Path lm hay hs sts x z) :
    ∃ k, Builder.PathTo lm hay hs sts q x k ∧ Builder.Path lm hay hs sts (q, k) z := by
  induction h with
  | refl x => exact absurd hx hz
  | step x y z h1 h2 ih =>
    rcases hX x.1 x.2 y.1 y.2 hx h1 with h' | h'
    · obtain ⟨k, hk1, hk2⟩ := ih h' hz
      exact ⟨k, .step x y k (fun hc => hq (hc ▸ hx)) h1 hk1, hk2⟩
    · obtain ⟨y1, y2⟩ := y
      simp only at h'
      subst h'
      exact ⟨y2, .last x y2 (fun hc => hq (hc ▸ hx)) h1, h2⟩

end Compiler
end P20_13t3c

/-- The first half of `compile`, for a forward configuration with the unanchored prefix, from a cleared
builder: the builder's states are closed and sorted; `a` accepts what the patterns match, `u` (the
unanchored start) what they match from any start at or after it that the prefix can reach (it reads any bytes that exist, or none); each pattern's own start accepts that
pattern alone; and `a` and `u` are different builder states unless `u` is an `empty` state leading to `a`,
and then every match starts at the haystack's logical start (the compiler adds no prefix only when every
pattern begins with `\A`: `props_sound`, P20.3). -/
theorem Compiler.compileStarts_spec (comp : Compiler) (exprs : Array Hir)
    (hwf : ∀ h ∈ exprs.toList, h.WF) (hrevc : comp.config.getReverse = false)
    (hpre : comp.config.getUnanchoredPrefix = true) {b0 b : Builder} {a u : StateID}
    (hb0 : b0.states = #[] ∧ b0.startPatterns = #[] ∧ b0.patternId = none ∧ b0.reverse = false)
    (h : comp.compileStarts exprs b0 = .ok ((a, u), b)) :
    Builder.Closed b.states ∧ Builder.GotoEnds b.states ∧ Builder.SparseSorted b.states ∧
      a.asUsize < b.states.size ∧
      u.asUsize < b.states.size ∧ b.patternId = none ∧ b.startPatterns.size = exprs.size ∧
      (∀ x ∈ b.startPatterns.toList, x.asUsize < b.states.size) ∧ b.lookMatcher = b0.lookMatcher ∧
      b.utf8 = b0.utf8 ∧ b.reverse = b0.reverse ∧
      (∀ (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (pid : PatternID) (s e : Nat),
        Builder.Accepts lm hay hs b.states a pid s e ↔
          ∃ hp : pid.asUsize < exprs.size, Matches lm hay hs exprs[pid.asUsize] s e) ∧
      (∀ (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (pid : PatternID) (s0 e : Nat), hs ≤ s0 →
        (Builder.Accepts lm hay hs b.states u pid s0 e ↔
          ∃ hp : pid.asUsize < exprs.size, ∃ s, s0 ≤ s ∧ (s = s0 ∨ s ≤ hay.size) ∧
            Matches lm hay hs exprs[pid.asUsize] s e)) ∧
      (∀ (k : Nat) (hk : k < b.startPatterns.size) (lm : LookMatcher) (hay : ByteArray) (hs : Nat)
          (pid : PatternID) (s e : Nat),
        Builder.Accepts lm hay hs b.states b.startPatterns[k] pid s e ↔
          pid = PatternID.newUnchecked k ∧ ∃ hp : k < exprs.size, Matches lm hay hs exprs[k] s e) ∧
      ((b.states[u.asUsize]? = some (Builder.State.empty a) ∧
          ∀ (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (pid : PatternID) (s e : Nat),
            Builder.Accepts lm hay hs b.states a pid s e → s = hs) ∨
        ((∃ x y : StateID, b.states[u.asUsize]? = some (Builder.State.unionReverse #[x, y])) ∧
          ∀ z : StateID, Builder.GotoPath b.states a z → z.asUsize ≠ u.asUsize)) := by
  obtain ⟨s0, s1, s2, pr, ca, anch, ⟨l, hs0def⟩, hanch, hpr, hca, hpatch, rfl, rfl⟩ :=
    Compiler.compileStarts_decomp comp exprs hrevc hpre h
  obtain ⟨hb0s, hb0sp, hb0pat, hb0rev⟩ := hb0
  have hs0s : s0.states = #[] := by rw [hs0def]; exact hb0s
  have hs0rev : s0.reverse = false := by rw [hs0def]; exact hb0rev
  obtain ⟨hN1, hprse, hpr0, hrev1, hlm1, hpat1', hsp1', hnomatch, hss1, hPF, hPG, hPlast⟩ :=
    Compiler.prefix_bundle comp anch hs0s hs0rev hpr
  have hpat1 : s1.patternId = none := by rw [hpat1', hs0def]; exact hb0pat
  have hsp1 : s1.startPatterns = #[] := by rw [hsp1', hs0def]; exact hb0sp
  have hitS : ∀ (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (i : Nat) (m : BuilderM ThompsonRef)
      (a a' : Builder) (ra : ThompsonRef), (exprs.map comp.compilePattern)[i]? = some m → a.reverse = false →
      a.patternId = none → a.startPatterns.size = s1.startPatterns.size + i → m a = .ok (ra, a') →
      Builder.Accepting lm hay hs a'.states ra a.states.size a'.states.size (Compiler.startsR exprs lm hay hs i) ∧
        (∃ pid, a'.states[ra.end.asUsize]? = some (Builder.State.match pid)) ∧
        a.states.size ≤ a'.states.size ∧ (∀ u, u < a.states.size → a'.states[u]? = a.states[u]?) ∧
        a'.reverse = a.reverse ∧ a'.lookMatcher = a.lookMatcher ∧
        (Builder.SparseSorted a.states → Builder.SparseSorted a'.states) ∧
        (∀ (u : Nat) (st : Builder.State), a.states.size ≤ u → u < a'.states.size →
          a'.states[u]? = some st → ∀ n ∈ st.succs, a.states.size ≤ n.asUsize ∧ n.asUsize < a'.states.size) ∧
        a'.patternId = none ∧ a'.startPatterns.size = a.startPatterns.size + 1 ∧
        a'.startPatterns = a.startPatterns.push ra.start ∧ Compiler.pidQ a.startPatterns.size := by
    intro lm hay hs i m a a' ra hm hr hp hsz hrun
    obtain ⟨e, he, rfl⟩ : ∃ e, exprs[i]? = some e ∧ comp.compilePattern e = m := by
      simpa [Array.getElem?_map] using hm
    have hwe : e.WF := hwf e (Array.mem_toList_iff.2 (Array.mem_of_getElem? he))
    obtain ⟨-, hacc, hmatch, hg, hfr, hrv, hlm, hspar, hcl, hpat', hsz'⟩ :=
      Compiler.compilePattern_member comp lm hay hs e hwe hrevc hr hrun
    obtain ⟨-, hsp', -⟩ := Compiler.compilePattern_accepting comp lm hay hs e hwe hrevc hr hp hrun
    have hia : a.startPatterns.size = i := by rw [hsz, hsp1]; simp
    refine ⟨hacc.congr (fun pid x y => ?_), hmatch, hg, hfr, hrv, hlm, hspar, hcl, hpat', hsz', hsp',
      Compiler.compilePattern_pid comp e hp hrun⟩
    rw [hia]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨e, he, h1, h2, h3⟩
    · rintro ⟨e', he', h1, h2, h3⟩
      rw [he] at he'
      cases he'
      exact ⟨h1, h2, h3⟩
  obtain ⟨hAcc, hG2, hF2, hV2, hL2, hP2, ⟨hX0, hPat2, hSz2⟩, hid2, hmem2⟩ :=
    Compiler.cAltIter_acceptingS default ByteArray.empty 0 (exprs.map comp.compilePattern)
      (Compiler.startsR exprs default ByteArray.empty 0) Compiler.pidQ hrev1 hpat1
      (hitS default ByteArray.empty 0) hca
  obtain ⟨X, hXca, hXrng, hXcl⟩ := hX0
  obtain ⟨hbst, hbrev, hblm⟩ := Builder.patch_meta hpatch
  obtain ⟨hbpat, hbsp⟩ := Builder.patch_fields hpatch
  have hitsz : (exprs.map comp.compilePattern).size = exprs.size := by simp
  have hNa := hAcc.start_mem
  have hbsz : b.states.size = s2.states.size := by rw [hbst, Builder.patchAt_size]
  have hpe : pr.end.asUsize = 0 := by rw [← hprse]; exact hpr0
  have hagr : ∀ u, u ≠ 0 → b.states[u]? = s2.states[u]? := by
    intro u hu
    rw [hbst, Builder.patchAt_getElem?, hpe, Builder.ifNeg (Ne.symm hu)]
  have hagP : ∀ u, u < s1.states.size → b.states[u]? = (Builder.patchAt s1.states pr.end ca.start)[u]? := by
    intro u hu
    rw [hbst, Builder.patchAt_getElem?, Builder.patchAt_getElem?, hF2 u hu]
  have hclP : ∀ u, u < s1.states.size → ∀ st, b.states[u]? = some st → ∀ n ∈ st.succs,
      n.asUsize < s1.states.size ∨ n = ca.start := by
    intro u hu st hst n hn
    rw [hagP u hu] at hst
    rcases (hPF default ByteArray.empty 0).closed ca.start u (Nat.zero_le _) hu st hst n hn with h | h
    · exact Or.inl h.2
    · exact Or.inr h
  have hbSz : b.startPatterns.size = exprs.size := by rw [hbsp, hSz2, hsp1, hitsz]; simp
  have hAS := fun (lm : LookMatcher) (hay : ByteArray) (hs : Nat) =>
    Compiler.cAltIter_acceptingS lm hay hs (exprs.map comp.compilePattern) (Compiler.startsR exprs lm hay hs)
      Compiler.pidQ hrev1 hpat1 (hitS lm hay hs) hca
  have hlangA : ∀ (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (pid : PatternID) (s e : Nat),
      Builder.Accepts lm hay hs b.states ca.start pid s e ↔
        ∃ hp : pid.asUsize < exprs.size, Matches lm hay hs exprs[pid.asUsize] s e := by
    intro lm hay hs pid s e
    rw [(hAS lm hay hs).1.sem b.states (fun u h1 h2 => hagr u (by omega)) pid s e]
    constructor
    · rintro ⟨i, hi, e', he', hpid, hpid', hm⟩
      simp only [Array.size_map] at hi
      subst hpid'
      rw [Array.getElem?_eq_getElem hi] at he'
      cases Option.some.inj he'
      exact ⟨hi, hm⟩
    · rintro ⟨hp, hm⟩
      exact ⟨pid.asUsize, by simpa using hp, exprs[pid.asUsize], Array.getElem?_eq_getElem hp,
        (Compiler.pid_roundtrip pid).symm, rfl, hm⟩
  have hclosed : Builder.Closed b.states := by
    intro sid st hst n hn
    rw [hbsz]
    by_cases hlt : sid < s1.states.size
    · rcases hclP sid hlt st hst n hn with h | h
      · omega
      · rw [h]; omega
    · have hne : sid ≠ 0 := by omega
      rw [hagr sid hne] at hst
      have : sid < s2.states.size := by
        have := (Array.getElem?_eq_some_iff.1 hst).1
        omega
      rcases hAcc.closed sid st (by omega) this hst n hn with h | h
      · omega
      · omega
  have hXpath : ∀ x z, Builder.GotoPath b.states x z → X x → X z := by
    intro x z hp
    induction hp with
    | refl x => exact id
    | step x y z hg hp2 ih =>
      intro hx
      apply ih
      obtain ⟨st, hst, hgs⟩ := Option.bind_eq_some_iff.1 hg
      have hxr := hXrng x hx
      rw [hagr x.asUsize (by omega)] at hst
      exact hXcl x hx st hst y (Builder.goto_mem_succs hgs)
  have hnotca : ¬ Builder.InRange 0 s1.states.size ca.start := fun h => by
    have := hNa.1; have := h.2; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hclosed
  · -- GotoEnds
    have hmemb : ∀ (i : Nat) (m : BuilderM ThompsonRef), (exprs.map comp.compilePattern)[i]? = some m →
        ∃ e, exprs[i]? = some e ∧ comp.compilePattern e = m := by
      intro i m hm
      simpa [Array.getElem?_map] using hm
    have hAG : Builder.GotoEndsIn b.states s1.states.size s2.states.size := by
      have hgf := Compiler.cAltIter_goto (exprs.map comp.compilePattern) (fun i m a a' ra hm hr hrun => by
        obtain ⟨e, he, rfl⟩ := hmemb i m hm
        have hwe : e.WF := hwf e (Array.mem_toList_iff.2 (Array.mem_of_getElem? he))
        obtain ⟨hpat0, hacc, hmatch, hg, hfr, hrv, -⟩ :=
          Compiler.compilePattern_member comp default ByteArray.empty 0 e hwe hrevc hr hrun
        exact ⟨Compiler.compilePattern_goto comp e hwe hrevc hr hpat0 hrun, hmatch, hacc.start_mem,
          fun u st h1 h2 h3 n hn => hacc.closed u st h1 h2 h3 n hn, hg, hfr, hrv⟩) hrev1 hN1 hca
      have h0 : StateID.ZERO.asUsize = 0 := rfl
      have := hgf .ZERO (fun hz => by have := hz.1; omega)
      rw [hid2] at this
      exact this.congr (fun u h1 h2 => hagr u (by omega))
    have hCa : Builder.GotoReach b.states 0 s2.states.size ca.start := by
      obtain ⟨z, hzp, hz⟩ := hAG ca.start ⟨hNa.1, hNa.2⟩
      have hXz : X z := hXpath ca.start z (Builder.GotoPath_of_in hzp) hXca
      have hzr := hXrng z hXz
      refine ⟨z, hzp.mono (fun y hy => ⟨Nat.zero_le _, hy.2⟩), ?_⟩
      rcases hz with hz | ⟨y, hy, hny⟩
      · exact Or.inl hz
      · exfalso
        apply hny
        obtain ⟨st, hst, hgs⟩ := Option.bind_eq_some_iff.1 hy
        rw [hagr z.asUsize (by omega)] at hst
        have := hXrng y (hXcl z hXz st hst y (Builder.goto_mem_succs hgs))
        exact ⟨this.1, this.2⟩
    have hPre : ∀ x, Builder.InRange 0 s1.states.size x → Builder.GotoReach b.states 0 s2.states.size x := by
      refine Builder.GotoEndsIn.liftX (W' := Builder.patchAt s1.states pr.end ca.start) (a := 0)
        (b := s1.states.size) (lo := 0) (hi := s2.states.size) (X := ca.start) ⟨Nat.le_refl _, by omega⟩
        (hPG ca.start hnotca) (fun u _ hu => hagP u hu) ?_ (fun _ => hCa)
      intro u _ hu st hst n hn
      rcases hclP u hu st hst n hn with h | h
      · exact Or.inl ⟨Nat.zero_le _, h⟩
      · exact Or.inr h
    have hAlt : ∀ x, Builder.InRange s1.states.size s2.states.size x →
        Builder.GotoReach b.states 0 s2.states.size x := by
      refine Builder.GotoEndsIn.lift (W := b.states) (W' := b.states) (a := s1.states.size)
        (b := s2.states.size) (lo := 0) (hi := s2.states.size) ⟨Nat.zero_le _, Nat.le_refl _⟩ hAG
        (fun _ _ _ => rfl) ?_
      intro z y hz hy hny
      obtain ⟨st, hst, hgs⟩ := Option.bind_eq_some_iff.1 hy
      rw [hagr z.asUsize (by have := hz.1; omega)] at hst
      rcases hAcc.closed z.asUsize st hz.1 hz.2 hst y (Builder.goto_mem_succs hgs) with h | h
      · exact absurd h hny
      · right; exact hPre y ⟨Nat.zero_le _, by omega⟩
    have hGE : Builder.GotoEndsIn b.states 0 b.states.size := by
      rw [hbsz]
      intro x hx
      by_cases hxl : x.asUsize < s1.states.size
      · exact hPre x ⟨Nat.zero_le _, hxl⟩
      · exact hAlt x ⟨by omega, hx.2⟩
    exact Builder.GotoEnds_of_ends hclosed hGE
  · -- SparseSorted
    rw [hbst]
    exact (hP2 hss1).patchAt _ _
  · rw [hbsz]; exact hNa.2
  · rw [hbsz]; omega
  · rw [hbpat]; exact hPat2
  · rw [hbsp, hSz2, hsp1, hitsz]; simp
  · intro x hx
    rw [hbsz]
    obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.1 hx
    have hi1 : i < b.startPatterns.size := by simpa using hi
    have hi2 : i < exprs.size := by rw [← hbSz]; exact hi1
    obtain ⟨-, -, -, -, -, -, -, -, hmem⟩ := hAS default ByteArray.empty 0
    obtain ⟨ra, lo, hi3, hq, hlo, hA, hQ⟩ := hmem i (by rw [hitsz]; exact hi2)
    have hq' : b.startPatterns[i]? = some ra.start := by
      rw [hbsp]; simpa [hsp1] using hq
    rw [Array.getElem?_eq_getElem hi1] at hq'
    have hxe : x = ra.start := by
      rw [← hix]; simpa [Array.getElem_toList] using Option.some.inj hq'
    rw [hxe]
    have := hA.start_mem
    have := hA.hi_le
    omega
  · rw [hblm, hL2, hlm1, hs0def]
  · exact Compiler.compileStarts_utf8 comp exprs hwf hrevc hb0rev h
  · rw [hbrev, hV2, hrev1]; exact hb0rev.symm
  · exact hlangA
  · -- the language of `u`
    intro lm hay hs pid t0 e hhs
    have hstep : ∀ (u : StateID) (i : Nat) (v : StateID) (j : Nat), Builder.InRange 0 s1.states.size u →
        Builder.Step lm hay hs b.states (u, i) (v, j) →
        Builder.InRange 0 s1.states.size v ∨ v = ca.start := by
      intro u i v j hu hst
      obtain ⟨st, hst', hv⟩ := hst.succ
      rcases hclP u.asUsize hu.2 st hst' v hv with h | h
      · exact Or.inl ⟨Nat.zero_le _, h⟩
      · exact Or.inr h
    have hsem := (hPF lm hay hs).sem ca.start b.states hnotca (fun u _ hu => hagP u hu)
    constructor
    · rintro ⟨m, hp, hmm⟩
      have hm : ¬ Builder.InRange 0 s1.states.size m := by
        intro hmr
        rw [hagP m.asUsize hmr.2] at hmm
        exact hnomatch m.asUsize pid (Builder.patchAt_match_inv hmm)
      obtain ⟨k, hpt, hrest⟩ := path_cut (Builder.InRange 0 s1.states.size) ca.start hnotca hstep
        (x := (pr.start, t0)) (z := (m, e)) ⟨Nat.zero_le _, by show pr.start.asUsize < _; omega⟩ hm hp
      have hR := (hsem t0 k).1 hpt
      obtain ⟨hpa, hmt⟩ := (hlangA lm hay hs pid k e).1 ⟨m, hrest, hmm⟩
      rcases hR with h1 | ⟨-, h1, h2⟩
      · exact ⟨hpa, k, by omega, Or.inl h1, hmt⟩
      · exact ⟨hpa, k, h1, Or.inr h2, hmt⟩
    · rintro ⟨hp, k, hk0, hk1, hmt⟩
      have hRk : k = t0 ∨ (anch = false ∧ t0 ≤ k ∧ k ≤ hay.size) := by
        rcases hk1 with h | h
        · exact Or.inl h
        · by_cases hat : anch = true
          · left
            have hmem : exprs[pid.asUsize] ∈ exprs.toList := Array.mem_toList_iff.2 (Array.getElem_mem hp)
            have := (props_sound _ (hwf _ hmem) lm hay hs k e hmt).2.2.1 Look.start (hanch.1 hat _ hmem)
            have hkhs : k = hs := by simpa [LookMatcher.matches, LookMatcher.isStart] using this
            omega
          · right; exact ⟨by simpa using hat, hk0, h⟩
      have hpt := (hsem t0 k).2 hRk
      obtain ⟨m, hpm, hmm⟩ := (hlangA lm hay hs pid k e).2 ⟨hp, hmt⟩
      exact ⟨m, Builder.Path.trans' hpt.toPath hpm, hmm⟩
  · intro k hk lm hay hs pid s e
    have hk' : k < exprs.size := by rw [← hbSz]; exact hk
    obtain ⟨hAcc', -, -, -, -, -, -, -, hmem⟩ := hAS lm hay hs
    obtain ⟨ra, lo, hi3, hq, hlo, hA, hQ⟩ := hmem k (by rw [hitsz]; exact hk')
    have hq' : b.startPatterns[k]? = some ra.start := by
      rw [hbsp]; simpa [hsp1] using hq
    rw [Array.getElem?_eq_getElem hk] at hq'
    have hbk : b.startPatterns[k] = ra.start := Option.some.inj hq'
    rw [hbk, hA.sem b.states (fun u h1 h2 => hagr u (by omega)) pid s e]
    constructor
    · rintro ⟨e', he', hpid, hpid', hm⟩
      rw [Array.getElem?_eq_getElem hk'] at he'
      cases Option.some.inj he'
      exact ⟨hpid, hk', hm⟩
    · rintro ⟨hpid, hp, hm⟩
      exact ⟨exprs[k], Array.getElem?_eq_getElem hp, hpid, by rw [hpid]; simpa [hsp1, Compiler.pidQ] using hQ, hm⟩
  · -- the last disjunct
    rcases hPlast with ⟨hat, h0⟩ | ⟨haf, x, h0⟩
    · left
      refine ⟨?_, ?_⟩
      · rw [hpr0, hbst, Builder.patchAt_getElem?, hpe, Builder.ifPos rfl, hF2 0 hN1, h0]
        simp [Builder.patchState]
      · intro lm hay hs pid s e hacc
        obtain ⟨hp, hm⟩ := (hlangA lm hay hs pid s e).1 hacc
        have hmem : exprs[pid.asUsize] ∈ exprs.toList := Array.mem_toList_iff.2 (Array.getElem_mem hp)
        have := (props_sound _ (hwf _ hmem) lm hay hs s e hm).2.2.1 Look.start (hanch.1 hat _ hmem)
        simpa [LookMatcher.matches, LookMatcher.isStart] using this
    · right
      refine ⟨⟨x, ca.start, ?_⟩, ?_⟩
      · rw [hpr0, hbst, Builder.patchAt_getElem?, hpe, Builder.ifPos rfl, hF2 0 hN1, h0]
        simp [Builder.patchState]
      · intro z hz
        have := hXrng z (hXpath ca.start z hz hXca)
        rw [hpr0]; omega

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.Compiler.compileStarts_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Compiler.compileStarts_spec

-- ===== P20.13t4: `compileStarts_size` and `compileStarts_patterns` =====

theorem Compiler.CLeaves.size : Compiler.CLeaves Builder.SizeW where
  toLeaves := Builder.Leaves.size
  isReverse := by
    intro s a s' h
    rw [Compiler.isReverse_run] at h
    injection h with h; injection h with _ h2
    rw [← h2]; exact Builder.SizeW.refl _
  revBranch := by
    intro α A B hB s a s' h hs
    rw [Compiler.bind_ok] at h
    obtain ⟨b, s1, h1, h2⟩ := h
    rw [Compiler.isReverse_run] at h1
    injection h1 with h1; injection h1 with hb h1'
    have hb' : b = false := by rw [← hb]; exact hs
    subst hb'
    subst h1'
    simpa using hB s a s' h2 hs

theorem Compiler.CLeaves.pat : Compiler.CLeaves Builder.PatW where
  toLeaves := Builder.Leaves.pat
  isReverse := by
    intro s a s' h
    rw [Compiler.isReverse_run] at h
    injection h with h; injection h with _ h2
    rw [← h2]; exact Builder.PatW.refl _
  revBranch := by
    intro α A B hB s a s' h hs
    rw [Compiler.bind_ok] at h
    obtain ⟨b, s1, h1, h2⟩ := h
    rw [Compiler.isReverse_run] at h1
    injection h1 with h1; injection h1 with hb h1'
    have hb' : b = false := by rw [← hb]; exact hs
    subst hb'
    subst h1'
    simpa using hB s a s' h2 hs

/-- A `compileStarts` that succeeds from a builder of at most `StateID.LIMIT` states leaves one of at most
`StateID.LIMIT`: every state it pushes goes through `Builder.add`. `compile` (P20.13r) runs it from the cleared
builder (no states), so the builder it hands to `Builder.build` meets `hsz` of `build_shape` (P20.13p) and
`build_spec` (P20.13q): this is where PR-35's bound is discharged. -/
theorem Compiler.compileStarts_size (comp : Compiler) (exprs : Array Hir)
    (hwf : ∀ h ∈ exprs.toList, h.WF) (hrevc : comp.config.getReverse = false)
    {b0 b : Builder} {a u : StateID} (hrev : b0.reverse = false)
    (hb0 : b0.states.size ≤ StateID.LIMIT) (h : comp.compileStarts exprs b0 = .ok ((a, u), b)) :
    b.states.size ≤ StateID.LIMIT := by
  exact (Compiler.compileStarts_G Compiler.CLeaves.size comp hrevc exprs hwf b0 (a, u) b h hrev).1 hb0

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.Compiler.compileStarts_size' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Compiler.compileStarts_size

/-- A `compileStarts` that succeeds from a builder of at most `PatternID.LIMIT` start patterns leaves one of at most
`PatternID.LIMIT`: every start pattern it pushes goes through `Builder.startPattern`, which checks `PatternID.new` first
(PR-41). -/
theorem Compiler.compileStarts_patterns (comp : Compiler) (exprs : Array Hir)
    (hwf : ∀ h ∈ exprs.toList, h.WF) (hrevc : comp.config.getReverse = false)
    {b0 b : Builder} {a u : StateID} (hrev : b0.reverse = false)
    (hb0 : b0.startPatterns.size ≤ PatternID.LIMIT) (h : comp.compileStarts exprs b0 = .ok ((a, u), b)) :
    b.startPatterns.size ≤ PatternID.LIMIT := by
  exact (Compiler.compileStarts_G Compiler.CLeaves.pat comp hrevc exprs hwf b0 (a, u) b h hrev).1 hb0

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.Compiler.compileStarts_patterns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Compiler.compileStarts_patterns

-- ===== P20.14: `compile_spec` =====

theorem Compiler.run'_ok {β : Type} {m : BuilderM β} {s : Builder} {x : β}
    (h : StateT.run' m s = .ok x) : ∃ s', m s = .ok (x, s') := by
  simp only [StateT.run'] at h
  cases hm : m s with
  | error e => rw [hm] at h; cases h
  | ok p =>
    rcases p with ⟨y, s'⟩
    rw [hm] at h
    cases h
    exact ⟨s', rfl⟩

theorem Compiler.modify_ok {f : Builder → Builder} {s s1 : Builder} {u : Unit}
    (h : (modify f : BuilderM Unit) s = .ok (u, s1)) : s1 = f s := by
  injection h with h; injection h with _ h; exact h.symm

theorem Compiler.compile_ok_decomp (comp : Compiler) (hirs : Array Hir) (nfa : NFA)
    (hok : comp.compile hirs = .ok nfa) (hrev : comp.config.getReverse = false) :
    ∃ (a u : StateID) (b : Builder),
      comp.compileStarts hirs
        ((Builder.new.clear.setUtf8 comp.config.getUtf8).setReverse false
          |>.setLookMatcher comp.config.getLookMatcher) = .ok ((a, u), b) ∧
      b.build a u = .ok nfa := by
  rw [Compiler.compile_eq] at hok
  by_cases h1 : hirs.size > PatternID.LIMIT
  · simp only [h1, ↓reduceIte] at hok; cases hok
  · simp only [h1, hrev, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hok
    obtain ⟨s', hs'⟩ := Compiler.run'_ok hok
    rw [Compiler.bind_ok] at hs'
    obtain ⟨_, s1, h1, h2⟩ := hs'
    rw [Compiler.bind_ok] at h2
    obtain ⟨⟨a, u⟩, s2, h3, h4⟩ := h2
    have hs1 := Compiler.modify_ok h1
    subst hs1
    refine ⟨a, u, s2, h3, ?_⟩
    simp only [Builder.buildM] at h4
    cases hb : s2.build a u with
    | error e => rw [hb] at h4; cases h4
    | ok n => rw [hb] at h4; injection h4 with h4; injection h4 with h4 _; rw [h4]

/-- primary-spec (A1): the forward Thompson NFA accepts exactly what its HIRs match. -/
theorem Compiler.compile_spec (comp : Compiler) (hirs : Array Hir) (hwf : ∀ h ∈ hirs.toList, h.WF) (nfa : NFA)
    (hok : comp.compile hirs = .ok nfa) (hrev : comp.config.getReverse = false)
    (hpre : comp.config.getUnanchoredPrefix = true) :
    nfa.WF ∧ nfa.patternLen = hirs.size ∧ nfa.lookMatcher = comp.config.getLookMatcher ∧
      nfa.utf8 = comp.config.getUtf8 ∧
      (∀ (hay : ByteArray) (hs pid s e : Nat) (hp : pid < hirs.size),
        (∃ sid, nfa.startPattern (PatternID.newUnchecked pid) = some sid ∧
            NFA.AcceptsFrom nfa hay hs sid (PatternID.newUnchecked pid) s e) ↔
          Matches nfa.lookMatcher hay hs hirs[pid] s e) ∧
      (∀ (hay : ByteArray) (hs s e : Nat) (pid : PatternID),
        NFA.AcceptsFrom nfa hay hs nfa.startAnchored pid s e ↔
          ∃ hp : pid.asUsize < hirs.size, Matches nfa.lookMatcher hay hs hirs[pid.asUsize] s e) ∧
      (∀ (hay : ByteArray) (hs s0 e : Nat) (pid : PatternID), hs ≤ s0 →
        (NFA.AcceptsFrom nfa hay hs nfa.startUnanchored pid s0 e ↔
          ∃ hp : pid.asUsize < hirs.size, ∃ s, s0 ≤ s ∧ (s = s0 ∨ s ≤ hay.size) ∧ Matches nfa.lookMatcher hay hs hirs[pid.asUsize] s e)) ∧
      (nfa.startAnchored = nfa.startUnanchored → ∀ (hay : ByteArray) (hs s e : Nat) (pid : PatternID),
        NFA.AcceptsFrom nfa hay hs nfa.startAnchored pid s e → s = hs) := by
  obtain ⟨a, u, b, hcs, hbuild⟩ := Compiler.compile_ok_decomp comp hirs nfa hok hrev
  have hb0 : ((Builder.new.clear.setUtf8 comp.config.getUtf8).setReverse false
        |>.setLookMatcher comp.config.getLookMatcher).states = #[] ∧
      ((Builder.new.clear.setUtf8 comp.config.getUtf8).setReverse false
        |>.setLookMatcher comp.config.getLookMatcher).startPatterns = #[] ∧
      ((Builder.new.clear.setUtf8 comp.config.getUtf8).setReverse false
        |>.setLookMatcher comp.config.getLookMatcher).patternId = none ∧
      ((Builder.new.clear.setUtf8 comp.config.getUtf8).setReverse false
        |>.setLookMatcher comp.config.getLookMatcher).reverse = false := ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨hcl, hge, hss, ha, hu, -, hsp', hsp, hlm, hutf, -, hA, hU, hP, hlast⟩ :=
    Compiler.compileStarts_spec comp hirs hwf hrev hpre hb0 hcs
  have hsz : b.states.size ≤ StateID.LIMIT :=
    Compiler.compileStarts_size comp hirs hwf hrev rfl (Nat.zero_le _) hcs
  have hpn : b.startPatterns.size ≤ PatternID.LIMIT :=
    Compiler.compileStarts_patterns comp hirs hwf hrev rfl (Nat.zero_le _) hcs
  obtain ⟨hwfN, hpl, hAn, hUn, hPn⟩ :=
    Builder.build_spec b a u nfa hbuild hcl hge hsz hpn hss ha hu hsp
  obtain ⟨rm, -, hSA, hSU, -, hL, hUt, -, -, hgo, honto, hinj⟩ :=
    Builder.build_shape b a u nfa hbuild hcl hge hsz
  have hsh : Builder.Shaped b.states nfa rm := by
    refine ⟨?_, ?_, honto⟩
    · intro sid n st hst hg
      have := hgo sid st hst
      rw [hg] at this
      exact this
    · intro sid st hst hg
      have := hgo sid st hst
      rw [hg] at this
      exact this
  have hLM : nfa.lookMatcher = comp.config.getLookMatcher := hL.trans hlm
  refine ⟨hwfN, ?_, hLM, hUt.trans hutf, ?_, ?_, ?_, ?_⟩
  · rw [hpl]; simp [Builder.patternLen, hsp']
  · intro hay hs pid s e hp
    have hk : pid < b.startPatterns.size := by rw [hsp']; exact hp
    obtain ⟨sid, hsid, hacc⟩ := hPn pid hk
    rw [hLM]
    constructor
    · rintro ⟨sid', hsid', hac⟩
      rw [hsid] at hsid'
      cases hsid'
      have := (hacc hay hs _ s e).1 hac
      rw [hlm] at this
      have := (hP pid hk _ hay hs _ s e).1 this
      obtain ⟨-, hp', hm⟩ := this
      exact hm
    · intro hm
      refine ⟨sid, hsid, (hacc hay hs _ s e).2 ?_⟩
      rw [hlm]
      exact (hP pid hk _ hay hs _ s e).2 ⟨rfl, hp, hm⟩
  · intro hay hs s e pid
    rw [hLM, hAn hay hs pid s e, hlm]
    exact hA _ hay hs pid s e
  · intro hay hs s0 e pid hle
    rw [hLM, hUn hay hs pid s0 e, hlm]
    exact hU _ hay hs pid s0 e hle
  · intro heq hay hs s e pid hac
    rcases hlast with ⟨-, hall⟩ | ⟨⟨x, y, hxy⟩, hne⟩
    · rw [hAn hay hs pid s e] at hac
      exact hall _ hay hs pid s e hac
    · exfalso
      obtain ⟨z, hz, hzl, hzn⟩ := hge a ha
      obtain ⟨sz, hsz'⟩ : ∃ sz, b.states[z.asUsize]? = some sz := ⟨_, Array.getElem?_eq_getElem hzl⟩
      rw [hsz'] at hzn
      have hsu : (Builder.State.unionReverse #[x, y]).goto = none := by simp [Builder.State.goto]
      have h1 : rm[z.asUsize]! = rm[u.asUsize]! := by
        rw [← hsh.gotoPath_eq hz, ← hSA, heq, hSU]
      exact hne z hz (hinj _ _ sz _ hsz' hxy hzn hsu h1)

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.Compiler.compile_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Compiler.compile_spec

end Leangrep.RegexAutomata.Nfa.Thompson
