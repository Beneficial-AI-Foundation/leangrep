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

end Compiler
end Leangrep.RegexAutomata.Nfa.Thompson
