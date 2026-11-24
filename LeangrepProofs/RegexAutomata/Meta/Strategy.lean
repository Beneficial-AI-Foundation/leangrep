import Leangrep.RegexAutomata.Meta.Strategy
import LeangrepProofs.Basic

/-!
# Proofs about `Leangrep/RegexAutomata/Meta/Strategy.lean` (PLAN.md P13.14, P13.30 and their tasks)

`Core.search` tries the lazy DFA and, when it quits or gives up, runs the PikeVM (the search that
cannot fail) on the original input and the cache the lazy DFA left. `Core.search_eq_nofail` says
that the result is the PikeVM's, whatever the lazy DFA does, and that the cache stays valid. It is
relative to `Hyp`, which packs the two facts that are not proved here (the lazy DFA agrees with
the PikeVM when it answers; the PikeVM's answer is the same on every valid cache) and the two
that say a search keeps a cache valid. The oracle suites keep testing them (`automata-meta`,
including `searchEqNofail`).

`Core.searchHalf` and `Core.isMatch` run only the forward half of the lazy DFA (a half match or a
Boolean needs the end of the match only) and fall back to the PikeVM (`searchHalfNofail`,
`isMatchNofail`) the same way. `Core.searchHalf_eq_nofail` and `Core.isMatch_eq_nofail` say that
the result is the PikeVM's whatever the forward lazy DFA does, and that the cache stays valid; their
hypotheses, `HypHalf` and `HypIsMatch`, are `Hyp`'s facts restated for the forward search
(`automata-meta`'s `halfAndIsMatchEqNofail` tests them).

Main theorems: `Core.search_eq_nofail`, `Core.searchHalf_eq_nofail`, `Core.isMatch_eq_nofail`.
-/
namespace Leangrep.RegexAutomata.Meta
open Leangrep.RegexAutomata Leangrep.RegexAutomata.Meta

/-- What the wiring theorem is relative to, for a set `Valid` of caches (those `createCache` of this
regex makes and its searches leave). Not proved today: the oracle suites check `agrees`. -/
structure Hyp (core : Core) (Valid : Cache → Prop) : Prop where
  create : Valid core.createCache
  hybrid_keeps : ∀ (h : Hybrid.Regex) (input : Input) (c : Cache), core.hybrid = some h → Valid c →
    Valid ((Core.withHybrid (h.trySearch input)).run c).2
  nofail_keeps : ∀ (input : Input) (c : Cache), Valid c → Valid ((core.searchNofail input).run c).2
  /-- When the lazy DFA answers, it answers as the PikeVM does. -/
  agrees : ∀ (h : Hybrid.Regex) (input : Input) (c : Cache) (m : Option Match), core.hybrid = some h →
    Valid c → ((Core.withHybrid (h.trySearch input)).run c).1 = .ok m →
    ((core.searchNofail input).run c).1 = m
  /-- The PikeVM's answer does not depend on which valid cache it runs on (reuse across searches). -/
  independent : ∀ (input : Input) (c c' : Cache), Valid c → Valid c' →
    ((core.searchNofail input).run c).1 = ((core.searchNofail input).run c').1

/-- `search` returns the PikeVM's leftmost-first match whatever the lazy DFA does (it answers,
quits or gives up), and leaves a valid cache. -/
theorem Core.search_eq_nofail (core : Core) (Valid : Cache → Prop) (hyp : Hyp core Valid)
    (input : Input) (c : Cache) (hc : Valid c) :
    ((core.search input).run c).1 = ((core.searchNofail input).run c).1 ∧
      Valid ((core.search input).run c).2 := by
  unfold Core.search
  cases hh : core.hybrid with
  | none =>
    simp only []
    simpa using hyp.nofail_keeps input c hc
  | some h =>
    simp only []
    rw [StateT.run_bind]
    have hk := hyp.hybrid_keeps h input c hh hc
    generalize hw : (Core.withHybrid (h.trySearch input)).run c = w at hk
    obtain ⟨r, c1⟩ := w
    cases r with
    | ok m =>
      have := hyp.agrees h input c m hh hc (by rw [hw])
      simpa using ⟨this.symm, hk⟩
    | error e =>
      have hk : Valid c1 := hk
      simp only [bind]
      exact ⟨hyp.independent input c1 c hk hc, hyp.nofail_keeps input c1 hk⟩

/-- info: 'Leangrep.RegexAutomata.Meta.Core.search_eq_nofail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Core.search_eq_nofail

/-- What `Core.searchHalf_eq_nofail` is relative to: `Hyp`'s facts for the forward lazy DFA alone
(`Core.searchHalf` runs `h.forward.trySearchFwd` on the forward half of the lazy DFA's cache) and the
PikeVM's half search. Not proved today: the oracle suites check `agrees`. -/
structure HypHalf (core : Core) (Valid : Cache → Prop) : Prop where
  create : Valid core.createCache
  fwd_keeps : ∀ (h : Hybrid.Regex) (input : Input) (c : Cache), core.hybrid = some h → Valid c →
    Valid ((Core.withHybrid (Hybrid.Regex.onForward (h.forward.trySearchFwd input))).run c).2
  nofail_keeps : ∀ (input : Input) (c : Cache), Valid c → Valid ((core.searchHalfNofail input).run c).2
  /-- When the forward lazy DFA answers, it answers as the PikeVM's half search does. -/
  agrees : ∀ (h : Hybrid.Regex) (input : Input) (c : Cache) (m : Option HalfMatch), core.hybrid = some h →
    Valid c → ((Core.withHybrid (Hybrid.Regex.onForward (h.forward.trySearchFwd input))).run c).1 = .ok m →
    ((core.searchHalfNofail input).run c).1 = m
  independent : ∀ (input : Input) (c c' : Cache), Valid c → Valid c' →
    ((core.searchHalfNofail input).run c).1 = ((core.searchHalfNofail input).run c').1

/-- `searchHalf` returns the PikeVM's half match whatever the forward lazy DFA does, and leaves a valid cache. -/
theorem Core.searchHalf_eq_nofail (core : Core) (Valid : Cache → Prop) (hyp : HypHalf core Valid)
    (input : Input) (c : Cache) (hc : Valid c) :
    ((core.searchHalf input).run c).1 = ((core.searchHalfNofail input).run c).1 ∧
      Valid ((core.searchHalf input).run c).2 := by
  unfold Core.searchHalf
  cases hh : core.hybrid with
  | none =>
    simp only []
    simpa using hyp.nofail_keeps input c hc
  | some h =>
    simp only []
    rw [StateT.run_bind]
    have hk := hyp.fwd_keeps h input c hh hc
    generalize hw : (Core.withHybrid (Hybrid.Regex.onForward (h.forward.trySearchFwd input))).run c = w at hk
    obtain ⟨r, c1⟩ := w
    cases r with
    | ok m =>
      have := hyp.agrees h input c m hh hc (by rw [hw])
      simpa using ⟨this.symm, hk⟩
    | error e =>
      have hk : Valid c1 := hk
      simp only [bind]
      exact ⟨hyp.independent input c1 c hk hc, hyp.nofail_keeps input c1 hk⟩

/-- What `Core.isMatch_eq_nofail` is relative to: as `HypHalf`, for the Boolean `is_match`. -/
structure HypIsMatch (core : Core) (Valid : Cache → Prop) : Prop where
  create : Valid core.createCache
  fwd_keeps : ∀ (h : Hybrid.Regex) (input : Input) (c : Cache), core.hybrid = some h → Valid c →
    Valid ((Core.withHybrid (Hybrid.Regex.onForward (h.forward.trySearchFwd input))).run c).2
  nofail_keeps : ∀ (input : Input) (c : Cache), Valid c → Valid ((core.isMatchNofail input).run c).2
  /-- When the forward lazy DFA answers, a match exists exactly when the PikeVM's `is_match` says so. -/
  agrees : ∀ (h : Hybrid.Regex) (input : Input) (c : Cache) (m : Option HalfMatch), core.hybrid = some h →
    Valid c → ((Core.withHybrid (Hybrid.Regex.onForward (h.forward.trySearchFwd input))).run c).1 = .ok m →
    ((core.isMatchNofail input).run c).1 = m.isSome
  independent : ∀ (input : Input) (c c' : Cache), Valid c → Valid c' →
    ((core.isMatchNofail input).run c).1 = ((core.isMatchNofail input).run c').1

/-- `isMatch` returns the PikeVM's answer whatever the forward lazy DFA does, and leaves a valid cache. -/
theorem Core.isMatch_eq_nofail (core : Core) (Valid : Cache → Prop) (hyp : HypIsMatch core Valid)
    (input : Input) (c : Cache) (hc : Valid c) :
    ((core.isMatch input).run c).1 = ((core.isMatchNofail input).run c).1 ∧
      Valid ((core.isMatch input).run c).2 := by
  unfold Core.isMatch
  cases hh : core.hybrid with
  | none =>
    simp only []
    simpa using hyp.nofail_keeps input c hc
  | some h =>
    simp only []
    rw [StateT.run_bind]
    have hk := hyp.fwd_keeps h input c hh hc
    generalize hw : (Core.withHybrid (Hybrid.Regex.onForward (h.forward.trySearchFwd input))).run c = w at hk
    obtain ⟨r, c1⟩ := w
    cases r with
    | ok m =>
      have := hyp.agrees h input c m hh hc (by rw [hw])
      simpa using ⟨this.symm, hk⟩
    | error e =>
      have hk : Valid c1 := hk
      simp only [bind]
      exact ⟨hyp.independent input c1 c hk hc, hyp.nofail_keeps input c1 hk⟩

/-- info: 'Leangrep.RegexAutomata.Meta.Core.searchHalf_eq_nofail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Core.searchHalf_eq_nofail

/-- info: 'Leangrep.RegexAutomata.Meta.Core.isMatch_eq_nofail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Core.isMatch_eq_nofail

end Leangrep.RegexAutomata.Meta
