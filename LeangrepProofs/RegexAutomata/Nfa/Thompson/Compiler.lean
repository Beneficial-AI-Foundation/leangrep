import Leangrep.RegexAutomata.Nfa.Thompson.Compiler
import LeangrepProofs.RegexAutomata.Nfa.Thompson.Builder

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

end Leangrep.RegexAutomata.Nfa.Thompson
