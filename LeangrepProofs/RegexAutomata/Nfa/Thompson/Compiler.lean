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

end Leangrep.RegexAutomata.Nfa.Thompson
