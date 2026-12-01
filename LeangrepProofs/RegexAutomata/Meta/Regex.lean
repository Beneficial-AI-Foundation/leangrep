import Leangrep.RegexAutomata.Meta.Regex
import LeangrepProofs.GrepRegex.NonMatching
import LeangrepProofs.RegexAutomata.Hybrid.Search
import LeangrepProofs.RegexAutomata.Meta.Literal
import LeangrepProofs.RegexAutomata.Meta.Strategy
import LeangrepProofs.RegexAutomata.Nfa.Thompson.Compiler
import LeangrepProofs.RegexAutomata.Nfa.Thompson.PikeVM
import LeangrepProofs.RegexAutomata.Util.Prefilter

/-!
# Proofs about `Leangrep/RegexAutomata/Meta/Regex.lean` and `Meta/Strategy.lean` (PLAN.md P20.19)

The Rust files are `regex-automata` `src/meta/regex.rs` and `src/meta/strategy.rs`. The module is built in pieces
(PLAN.md P20.19a to P20.19f), each appending to it; P20.19f proves the two closing theorems,
`Regex.searchHalfWith_spec` and `Regex.isMatchWith_spec`: the meta regex's half search and `isMatch`, on every cache
its own searches make and leave (`Regex.CacheOf`), meet the specification on the HIRs.

Piece a (this section so far): `TwoWayAgrees`, the tested hypothesis that Memchr's Two-Way search agrees with the naive
one on the finders `Finder.new` builds (PR-60), and what it gives the prefilter proofs of Phase 13:
`TwoWayAgrees.hTW`, `Choice.find_start_ge` (A-48, PR-39 option X), `Prefilter.new_mono` (the `hmono` of
`PikeVM.search_spec`) and `prefixPrefilter_skips` (the `PrefilterSkips` that `DFA.trySearchFwd_spec` and
`PikeVM.search_spec` take, for the prefilter `Core` builds from the prefix literals).
-/

namespace Leangrep.RegexAutomata.Meta
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir
open Leangrep.RegexAutomata.Util.Look (LookMatcher)
open Leangrep.RegexAutomata.Nfa.Thompson (PikeVM NFA Compiler PrefilterSkips)

/-- Memchr's Two-Way search agrees with the naive one on every finder `Finder.new` builds, on every haystack a `USize` can index:
tested, not proved (PLAN.md Phase 13, `hTW`; PR-60). -/
def TwoWayAgrees : Prop :=
  ∀ (needle h : ByteArray) (start stop : Nat), 0 < needle.size → h.size < USize.size →
    (Memchr.memmem.Finder.new needle).find h start stop = Memchr.memmem.findNaive h needle start stop
/-- `TwoWayAgrees` gives the local `hTW` of `Choice.find_exact` and `Choice.find_start_ge`, for a choice `Choice.new` built (PR-60). -/
theorem TwoWayAgrees.hTW (htw : TwoWayAgrees) (kind : MatchKind) (needles : Array ByteArray)
    (c : Util.Prefilter.Choice) (hc : Util.Prefilter.Choice.new kind needles = some c) :
    ∀ finder : Memchr.memmem.Finder, c = .memmem finder → ∀ (h : ByteArray) (start stop : Nat),
      h.size < USize.size → finder.find h start stop = Memchr.memmem.findNaive h finder.needle start stop := by 
  intro finder hcf h start stop hsz
  subst hcf
  obtain ⟨_, hne, hf⟩ := Util.Choice.new_eq_memmem kind needles finder hc
  rw [hf]
  exact htw needles[0]! h start stop hne hsz

/-- info: 'Leangrep.RegexAutomata.Meta.TwoWayAgrees.hTW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TwoWayAgrees.hTW

/-- The caches a regex's own searches make and leave. -/
inductive Regex.CacheOf (re : Regex) : Cache → Prop
  | create : Regex.CacheOf re re.createCache
  | searchHalf (input : Input) (hsz : input.haystack.size < USize.size) (c : Cache) (h : Regex.CacheOf re c)
      (hno : input.anchored = .no) :
      Regex.CacheOf re ((re.searchHalfWith input).run c).2
  | isMatch (input : Input) (hsz : input.haystack.size < USize.size) (c : Cache) (h : Regex.CacheOf re c)
      (hno : input.anchored = .no) :
      Regex.CacheOf re ((re.isMatchWith input).run c).2
  | search (input : Input) (hsz : input.haystack.size < USize.size) (c : Cache) (h : Regex.CacheOf re c)
      (hno : input.anchored = .no) :
      Regex.CacheOf re ((re.searchWith input).run c).2
  | searchSlots (input : Input) (hsz : input.haystack.size < USize.size) (slots : Array (Option Nat)) (c : Cache)
      (h : Regex.CacheOf re c) (hno : input.anchored = .no) :
      Regex.CacheOf re ((re.searchSlotsWith input slots).run c).2

end Leangrep.RegexAutomata.Meta

namespace Leangrep.RegexAutomata.Util

theorem Choice.find_start_ge (kind : MatchKind) (needles : Array ByteArray) (c : Prefilter.Choice)
    (hc : Prefilter.Choice.new kind needles = some c) (hay : ByteArray) (span sp : Span)
    (hsz : hay.size < USize.size)
    (hTW : ∀ finder : Memchr.memmem.Finder, c = .memmem finder → ∀ (h : ByteArray) (start stop : Nat),
      h.size < USize.size → finder.find h start stop = Memchr.memmem.findNaive h finder.needle start stop)
    (h : c.find hay span = some sp) : span.start ≤ sp.start := by
  obtain ⟨id, _, hocc, _⟩ := (Choice.find_exact kind needles c hc hay span sp hsz hTW).1 h
  exact hocc.1

/-- info: 'Leangrep.RegexAutomata.Util.Choice.find_start_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Choice.find_start_ge


end Leangrep.RegexAutomata.Util

namespace Leangrep.RegexAutomata.Meta
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir
open Leangrep.RegexAutomata.Util.Look (LookMatcher)
open Leangrep.RegexAutomata.Nfa.Thompson (PikeVM NFA Compiler PrefilterSkips)

/-- The prefilter `Prefilter.new` builds never returns a start before the span's, on a haystack a `USize` can index
(A-48, PR-39 option X: `PikeVM.search_spec`'s `hmono`, for `Core`'s prefilter). -/
theorem Prefilter.new_mono (htw : TwoWayAgrees) (kind : MatchKind) (needles : Array ByteArray)
    (pf : Util.Prefilter) (hpf : Util.Prefilter.new kind needles = some pf) :
    ∀ (hay : ByteArray) (span sp : Span), hay.size < USize.size → pf.find hay span = some sp →
      span.start ≤ sp.start := by
  intro hay span sp hsz hf
  unfold Util.Prefilter.new at hpf
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hpf
  exact Util.Choice.find_start_ge kind needles c hc hay span sp hsz (htw.hTW kind needles c hc) hf

/-- info: 'Leangrep.RegexAutomata.Meta.Prefilter.new_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Prefilter.new_mono


/-- The prefilter built from the prefix literals skips only where no match starts (`PrefilterSkips`, for `Core`'s
prefilter), on an input a `USize` can index; `Starts` is any set of positions where a match of the HIRs starts inside
the search. -/
theorem prefixPrefilter_skips (htw : TwoWayAgrees) (hirs : Array Hir) (hwf : ∀ h ∈ hirs.toList, h.WF)
    (lits : Array Hir.Literal.Literal) (hl : (Util.Prefilter.prefixes .leftmostFirst hirs).literals = some lits)
    (pf : Util.Prefilter) (hpf : Util.Prefilter.new .leftmostFirst (Util.Prefilter.needles lits) = some pf)
    (lm : LookMatcher) (input : Input) (hin : input.Valid) (Starts : Nat → Prop)
    (hS : ∀ p, Starts p → ∃ pid e, InputMatch lm hirs input pid p e) :
    PrefilterSkips pf input Starts := by
  unfold Util.Prefilter.new at hpf
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hpf
  have hsz := hin.size_lt
  have hTW := htw.hTW .leftmostFirst (Util.Prefilter.needles lits) c hc
  -- a position where a match starts is where a needle occurs
  have key : ∀ pos p, pos ≤ p → Starts p →
      ∃ id, id < (Util.Prefilter.needles lits).size ∧
        Util.OccursIn (Util.Prefilter.needles lits)[id]! input.haystack ⟨pos, input.end⟩ p := by
    intro pos p hp hSt
    obtain ⟨pid, e, hpid, hst, hen, -, hmatch⟩ := hS p hSt
    obtain ⟨lit, hlit, hle, hb⟩ := Util.Prefilter.prefixes_sound hirs hwf lits hl pid hpid lm input.haystack
      input.haystackStart p e hmatch
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hlit
    have hi' : i < lits.size := by simpa using hi
    have hnd : (Util.Prefilter.needles lits)[i]! = lits[i].bytes := by
      simp [Util.Prefilter.needles, Hir.Literal.Literal.asBytes, hi']
    refine ⟨i, by simpa [Util.Prefilter.needles] using hi', ?_⟩
    rw [hnd]
    refine ⟨hp, ?_, fun j hj => ?_⟩
    · have := hin.end_le
      simp only [Array.getElem_toList] at hle
      dsimp only
      omega
    · have := Leangrep.GrepRegex.bytesAt_get hb j (by simpa using hj)
      rw [this]
      rw [getElem!_pos lits[i].bytes j hj]
      simp
      rfl
  intro pos hlo hhi
  dsimp only [Util.Prefilter.find, Util.Prefilter.fromChoice]
  cases hf : c.find input.haystack ⟨pos, input.end⟩ with
  | none =>
    intro p hp hSt
    obtain ⟨id, hid, hocc⟩ := key pos p hp hSt
    obtain ⟨sp, hsp, -⟩ := Util.Choice.find_sound_skip .leftmostFirst (Util.Prefilter.needles lits) c hc
      input.haystack ⟨pos, input.end⟩ p id hid hocc hsz hTW
    rw [hf] at hsp
    cases hsp
  | some sp =>
    refine ⟨Util.Choice.find_start_ge .leftmostFirst (Util.Prefilter.needles lits) c hc input.haystack
      ⟨pos, input.end⟩ sp hsz hTW hf, fun p hp hlt hSt => ?_⟩
    obtain ⟨id, hid, hocc⟩ := key pos p hp hSt
    obtain ⟨sp', hsp, hle⟩ := Util.Choice.find_sound_skip .leftmostFirst (Util.Prefilter.needles lits) c hc
      input.haystack ⟨pos, input.end⟩ p id hid hocc hsz hTW
    rw [hf] at hsp
    cases hsp
    omega

/-- info: 'Leangrep.RegexAutomata.Meta.prefixPrefilter_skips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prefixPrefilter_skips

end Leangrep.RegexAutomata.Meta
