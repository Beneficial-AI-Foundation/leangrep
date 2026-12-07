import CODE.Leangrep.RegexAutomata.Meta.Regex
import PROOF.LeangrepProofs.GrepRegex.NonMatching
import PROOF.LeangrepProofs.RegexAutomata.Hybrid.SearchRO
import PROOF.LeangrepProofs.RegexAutomata.Meta.Literal
import PROOF.LeangrepProofs.RegexAutomata.Meta.Strategy
import PROOF.LeangrepProofs.RegexAutomata.Nfa.Thompson.Compiler
import PROOF.LeangrepProofs.RegexAutomata.Nfa.Thompson.PikeVM
import PROOF.LeangrepProofs.RegexAutomata.Util.Prefilter
import SPEC.LeangrepSpec.Defs.RegexAutomata.Meta.Regex

/-!
# Proofs about `Leangrep/RegexAutomata/Meta/Regex.lean` and `Meta/Strategy.lean` (PLAN.md P20.19)

The Rust files are `regex-automata` `src/meta/regex.rs` and `src/meta/strategy.rs`. The module is built in pieces
(PLAN.md P20.19a to P20.19f), each appending to it; P20.19f proves the two closing theorems,
`Regex.searchHalfWith_spec` and `Regex.isMatchWith_spec`: the meta regex's half search and `isMatch`, on every cache
its own searches make and leave (`Regex.CacheOf`), meet the specification on the HIRs.

Piece a (this section so far): `TwoWayAgrees`, the tested hypothesis that Memchr's Two-Way search agrees with the naive
one on the finders `Finder.new` builds (PR-60), and what it gives the prefilter proofs of Phase 13:
`TwoWayAgrees.hTW`, `Choice.find_start_ge` (A-48, PR-39 option X), `Prefilter.new_mono` (the `hmono` of
`PikeVM.search_spec`) and `prefixPrefilter_skips` (the `PrefilterSkipsH` that `DFA.trySearchFwd_spec` and
`PikeVM.search_spec` take, for the prefilter `Core` builds from the prefix literals).
-/

namespace Leangrep.RegexAutomata.Meta
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir
open Leangrep.RegexAutomata.Util.Look (LookMatcher)
open Leangrep.RegexAutomata.Nfa.Thompson (PikeVM NFA Compiler PrefilterSkipsH)

-- (a definition the specs are stated with: moved to `SPEC/LeangrepSpec/Defs/RegexAutomata/Meta/Regex.lean`)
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

-- (a definition the specs are stated with: moved to `SPEC/LeangrepSpec/Defs/RegexAutomata/Meta/Regex.lean`)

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
open Leangrep.RegexAutomata.Nfa.Thompson (PikeVM NFA Compiler PrefilterSkipsH)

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


/-- The prefilter built from the prefix literals skips only where no match starts (`PrefilterSkipsH`, for `Core`'s
prefilter), on an input a `USize` can index; `StartsH` is any set of positions where a match of the HIRs starts inside
the search. -/
theorem prefixPrefilter_skips (htw : TwoWayAgrees) (hirs : Array Hir) (hwf : ∀ h ∈ hirs.toList, h.WF)
    (lits : Array Hir.Literal.Literal) (hl : (Util.Prefilter.prefixes .leftmostFirst hirs).literals = some lits)
    (pf : Util.Prefilter) (hpf : Util.Prefilter.new .leftmostFirst (Util.Prefilter.needles lits) = some pf)
    (lm : LookMatcher) (input : Input) (hin : input.ValidH) (StartsH : Nat → Prop)
    (hS : ∀ p, StartsH p → ∃ pid e, InputMatchH lm hirs input pid p e) :
    PrefilterSkipsH pf input StartsH := by
  unfold Util.Prefilter.new at hpf
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hpf
  have hsz := hin.size_lt
  have hTW := htw.hTW .leftmostFirst (Util.Prefilter.needles lits) c hc
  -- a position where a match starts is where a needle occurs
  have key : ∀ pos p, pos ≤ p → StartsH p →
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


/-! ### Piece b (P20.19b): the `Pre` strategy -/

/-- `LitChildren`'s sequence: the children match one after the other exactly where their bytes stand. -/
theorem LitChildren.seq_iff {subs : List Hir} {bs : List UInt8} (h : LitChildren subs bs) (lm : LookMatcher)
    (hay : ByteArray) (hs : Nat) : ∀ s e, MatchesSeq lm hay hs subs s e ↔ BytesAt hay s bs ∧ e = s + bs.length := by
  induction h with
  | nil =>
    intro s e
    rw [seq_nil_iff]
    have : BytesAt hay s [] := by simp [BytesAt]
    simp [this, eq_comm]
  | cons x lit rest bs hk _ ih =>
    intro s e
    obtain ⟨k, p⟩ := x
    simp only at hk
    subst hk
    rw [seq_cons_iff]
    simp only [matches_literal_iff, ih, bytesAt_append, List.length_append]
    have hl := toList_eq_data lit.bytes
    rw [hl]
    simp only [Array.length_toList, ByteArray.size_data]
    constructor
    · rintro ⟨m, ⟨h1, rfl⟩, h2, h3⟩
      exact ⟨⟨h1, h2⟩, by omega⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨s + lit.bytes.size, ⟨h1, rfl⟩, h2, by omega⟩

/-- An alternate that denotes the bytes `bs` (`AltDenotes`, P18.6i) matches exactly the occurrences of `bs`
(A-38's link, tested until now). -/
theorem AltDenotes.matches_iff {alt : Hir} {bs : List UInt8} (h : AltDenotes alt bs) (lm : LookMatcher)
    (hay : ByteArray) (hs s e : Nat) : Matches lm hay hs alt s e ↔ BytesAt hay s bs ∧ e = s + bs.length := by
  cases h with
  | literal lit hk =>
    obtain ⟨k, p⟩ := alt
    simp only at hk
    subst hk
    rw [matches_literal_iff, toList_eq_data]
    simp only [Array.length_toList, ByteArray.size_data]
  | concat subs bs hk hl =>
    obtain ⟨k, p⟩ := alt
    simp only at hk
    subst hk
    rw [matches_concat_iff]
    exact hl.seq_iff lm hay hs s e

/-- info: 'Leangrep.RegexAutomata.Meta.AltDenotes.matches_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AltDenotes.matches_iff


/-- A `Pre` answers an unanchored half search as `HalfSpecH` says when the `find` of its choice, on the input's span, either
returns a span that is the leftmost match (a match of pattern 0 that no match starts before), or returns none and there is
no match at all. -/
theorem Pre.half_of_find (pre : Pre) (hirs : Array Hir) (lm : LookMatcher) (input : Input)
    (hno : input.anchored = .no)
    (hsome : ∀ sp, pre.pre.find input.haystack input.span = some sp → sp.start ≤ sp.end ∧
      InputMatchH lm hirs input 0 sp.start sp.end ∧
      ∀ pid s e, InputMatchH lm hirs input pid s e → sp.start ≤ s)
    (hnone : pre.pre.find input.haystack input.span = none → ∀ pid s e, ¬ InputMatchH lm hirs input pid s e) :
    HalfSpecH lm hirs input ((pre.search input).map fun m => HalfMatch.new m.pattern m.end) := by
  unfold Pre.search
  by_cases hd : input.isDone = true
  · simp only [hd, ite_true, Option.map_none]
    intro pid s e hm
    obtain ⟨_, h1, h2, -, hmt⟩ := hm
    have := Matches.le hmt
    simp only [Input.isDone, Input.start, Input.end, decide_eq_true_eq] at hd h1 h2
    omega
  · have hd' : input.isDone = false := by simpa using hd
    have hna : input.getAnchored.isAnchored = false := by
      simp [Input.getAnchored, hno, Anchored.isAnchored]
    simp only [hd', hna, Bool.false_eq_true, ite_false]
    cases hf : pre.pre.find input.haystack input.getSpan with
    | none => exact hnone hf
    | some sp =>
      obtain ⟨hle, hm, hmin⟩ := hsome sp hf
      simp only [Option.map_some, Match.new, hle, ite_true, Match.end]
      exact ⟨sp.start, hm, hmin⟩


/-- The bytes of a ByteArray stand in `hay` at `s` when the bytes of `hay` agree and there is room. -/
theorem bytesAt_of_get {hay : ByteArray} {s : Nat} {w : List UInt8} (hb : s + w.length ≤ hay.size)
    (h : ∀ j (hj : j < w.length), hay[s + j]! = w[j]) : BytesAt hay s w := by
  unfold BytesAt
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, Array.length_toList]
    have : hay.data.size = hay.size := rfl
    omega
  · intro j h1 h2
    rw [List.getElem_take, List.getElem_drop]
    have := h j h2
    rw [getElem!_pos hay (s + j) (by omega)] at this
    rw [Array.getElem_toList]
    exact this

/-- `Occurs` (Rabin-Karp's specification) for a stop inside the haystack is room and `BytesAt`. -/
theorem occurs_iff_bytesAt (w hay : ByteArray) (s stop : Nat) (hst : stop ≤ hay.size) :
    Leangrep.AhoCorasick.Packed.Occurs w hay s stop ↔ s + w.size ≤ stop ∧ BytesAt hay s w.toList := by
  have hl : w.toList.length = w.size := by simp [toList_eq_data]
  unfold Leangrep.AhoCorasick.Packed.Occurs
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, bytesAt_of_get (by omega) fun j hj => ?_⟩
    have hj' : j < w.size := by omega
    rw [h2 j hj', getElem!_pos w j hj']
    simp only [toList_eq_data, Array.getElem_toList]
    rfl
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun j hj => ?_⟩
    rw [Leangrep.GrepRegex.bytesAt_get h2 j (by omega), getElem!_pos w j hj]
    simp only [toList_eq_data, Array.getElem_toList]
    rfl

/-- What a `Pre` from `Pre.fromPrefixes` says of its inputs. -/
theorem Pre.fromPrefixes_some (info : RegexInfo) (prefixes : Hir.Literal.Seq) (pre : Pre)
    (h : Pre.fromPrefixes info prefixes = some pre) :
    ∃ lits choice, prefixes.isExact = true ∧ info.patternLen = 1 ∧ info.props[0]!.lookSet.isEmpty = true ∧
      info.config.matchKind = .leftmostFirst ∧ prefixes.literals = some lits ∧
      Util.Prefilter.Choice.new .leftmostFirst (Util.Prefilter.needles lits) = some choice ∧ pre = Pre.new choice := by
  unfold Pre.fromPrefixes at h
  simp only [guard, Option.bind_eq_bind, failure] at h
  have c1 : prefixes.isExact = true := Classical.byContradiction fun c => by simp [c] at h
  have c2 : (info.patternLen == 1) = true := Classical.byContradiction fun c => by simp [c1, c] at h
  have c3 : (info.props[0]!.explicitCapturesLen == 0) = true :=
    Classical.byContradiction fun c => by simp [c1, c2, c] at h
  have c4 : info.props[0]!.lookSet.isEmpty = true := Classical.byContradiction fun c => by simp [c1, c2, c3, c] at h
  have c5 : (info.config.matchKind == MatchKind.leftmostFirst) = true :=
    Classical.byContradiction fun c => by simp [c1, c2, c3, c4, c] at h
  simp only [c1, c2, c3, c4, c5, ite_true, Option.pure_def, Option.bind_some] at h
  have c5' : info.config.matchKind = .leftmostFirst := by
    revert c5
    cases info.config.matchKind
    · intro c
      exact absurd c (by decide)
    · intro _
      rfl
  rw [c5'] at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨lits, hl, choice, hc, hp⟩ := h
  exact ⟨lits, choice, c1, beq_iff_eq.1 c2, c4, c5', hl, hc, (Option.some.inj hp).symm⟩

/-- `Pre` from `Pre.fromPrefixes` answers a half search as the HIRs' specification says. -/
theorem Pre.fromPrefixes_half (htw : TwoWayAgrees) (cfg : Config) (hirs : Array Hir)
    (hwf : ∀ h ∈ hirs.toList, h.WF) (pre : Pre)
    (h : Pre.fromPrefixes (RegexInfo.new cfg hirs) (Util.Prefilter.prefixes (RegexInfo.new cfg hirs).config.matchKind hirs) = some pre)
    (lm : LookMatcher) (input : Input) (hin : input.ValidH) (hno : input.anchored = .no) :
    HalfSpecH lm hirs input ((pre.search input).map fun m => HalfMatch.new m.pattern m.end) := by
  obtain ⟨lits, choice, hx, hlen, hlook, hkind, hl, hc, rfl⟩ := Pre.fromPrefixes_some _ _ pre h
  have hsz1 : hirs.size = 1 := by simpa [RegexInfo.patternLen, RegexInfo.new] using hlen
  obtain ⟨hir, hh⟩ := Array.size_eq_one_iff.mp hsz1
  subst hh
  have e : (RegexInfo.new cfg #[hir]).config.matchKind = .leftmostFirst := hkind
  rw [e] at hx hl
  have hlook' : hir.props.lookSet.isEmpty = true := by simpa [RegexInfo.new, Hir.properties] using hlook
  have hwf1 : hir.WF := hwf hir (by simp)
  have hpre : (Pre.new choice).pre = choice := Pre.new_pre choice
  have hsz := hin.size_lt
  have hend := hin.end_le
  have hTW := htw.hTW .leftmostFirst (Util.Prefilter.needles lits) choice hc
  have hnd : ∀ i (hi : i < lits.size), (Util.Prefilter.needles lits)[i]! = lits[i].bytes := by
    intro i hi
    simp [Util.Prefilter.needles, Hir.Literal.Literal.asBytes, hi]
  have hns : (Util.Prefilter.needles lits).size = lits.size := by simp [Util.Prefilter.needles]
  have K : ∀ pid s e, InputMatchH lm #[hir] input pid s e →
      pid = 0 ∧ input.start ≤ s ∧ e ≤ input.end ∧ Matches lm input.haystack input.haystackStart hir s e := by
    intro pid s e hm
    obtain ⟨hp, h1, h2, -, hm⟩ := hm
    have hp0 : pid = 0 := by
      have : pid < 1 := hp
      omega
    subst hp0
    exact ⟨rfl, h1, h2, hm⟩
  -- a match is a needle occurrence in the search's span
  have hocc : ∀ s e, InputMatchH lm #[hir] input 0 s e →
      ∃ id, id < (Util.Prefilter.needles lits).size ∧
        Util.OccursIn (Util.Prefilter.needles lits)[id]! input.haystack input.span s := by
    intro s e hm
    obtain ⟨-, h1, h2, hmt⟩ := K 0 s e hm
    obtain ⟨lit, hlit, hle, hb⟩ := Util.Prefilter.prefixes_sound #[hir] (by simpa using hwf1) lits hl 0
      (by simp) lm input.haystack input.haystackStart s e hmt
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hlit
    have hi' : i < lits.size := by simpa using hi
    refine ⟨i, by simpa [Util.Prefilter.needles] using hi', ?_⟩
    rw [hnd i hi']
    have e1 : input.end = input.span.end := rfl
    have e2 : input.start = input.span.start := rfl
    refine ⟨by omega, ?_, fun j hj => ?_⟩
    · simp only [Array.getElem_toList] at hle
      omega
    · have := Leangrep.GrepRegex.bytesAt_get hb j (by simpa using hj)
      rw [this, getElem!_pos lits[i].bytes j hj]
      simp
      rfl
  apply Pre.half_of_find (Pre.new choice) #[hir] lm input hno
  · intro sp hsp
    rw [hpre] at hsp
    obtain ⟨id, hid, hoccIn, hsp_end, -, -⟩ :=
      (Util.Choice.find_exact .leftmostFirst (Util.Prefilter.needles lits) choice hc input.haystack input.span sp
        hsz hTW).1 hsp
    have hi' : id < lits.size := by omega
    rw [hnd id hi'] at hoccIn hsp_end
    obtain ⟨o1, o2, o3⟩ := hoccIn
    have e1 : input.end = input.span.end := rfl
    have e2 : input.start = input.span.start := rfl
    have hOc : Leangrep.AhoCorasick.Packed.Occurs lits[id].bytes input.haystack sp.start
        (min input.span.end input.haystack.size) := ⟨o2, o3⟩
    obtain ⟨-, hb⟩ := (occurs_iff_bytesAt _ _ _ _ (Nat.min_le_right _ _)).1 hOc
    rw [toList_eq_data] at hb
    have hmt := Util.Prefilter.prefixes_exact hir hwf1 lits hl hx hlook' lits[id]
      (List.getElem_mem (by simpa using hi')) lm input.haystack input.haystackStart sp.start hb
    refine ⟨by omega, ⟨by simp, by omega, by omega, by simp only [hno], ?_⟩, ?_⟩
    · have : sp.end = sp.start + lits[id].bytes.size := hsp_end
      rw [this]
      exact hmt
    · intro pid s e hme
      obtain ⟨hp0, -⟩ := K pid s e hme
      subst hp0
      obtain ⟨id', hid', hoc⟩ := hocc s e hme
      obtain ⟨sp', hsp', hle⟩ := Util.Choice.find_sound_skip .leftmostFirst (Util.Prefilter.needles lits) choice hc
        input.haystack input.span s id' hid' hoc hsz hTW
      rw [hsp] at hsp'
      cases hsp'
      exact hle
  · intro hf
    rw [hpre] at hf
    intro pid s e hme
    obtain ⟨id, hid, hocc1⟩ := hocc s e (by obtain ⟨hp0, _⟩ := K pid s e hme; subst hp0; exact hme)
    obtain ⟨sp, hsp, -⟩ := Util.Choice.find_sound_skip .leftmostFirst (Util.Prefilter.needles lits) choice hc
      input.haystack input.span s id hid hocc1 hsz hTW
    rw [hf] at hsp
    cases hsp

/-- info: 'Leangrep.RegexAutomata.Meta.Pre.fromPrefixes_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pre.fromPrefixes_half

/-- `Pre` from `Pre.fromAlternationLiterals` answers a half search as the HIRs' specification says. -/
theorem Pre.fromAlternationLiterals_half (cfg : Config) (hirs : Array Hir) (pre : Pre)
    (h : Pre.fromAlternationLiterals (RegexInfo.new cfg hirs) hirs = some pre)
    (lm : LookMatcher) (input : Input) (hin : input.ValidH) (hno : input.anchored = .no) :
    HalfSpecH lm hirs input ((pre.search input).map fun m => HalfMatch.new m.pattern m.end) := by
  obtain ⟨lits, rk, hl, hrk, -, hfind, -⟩ := Pre.fromAlternationLiterals_spec (RegexInfo.new cfg hirs) hirs pre h
  obtain ⟨hir, alts, hh, hk, hsz1, h3000, hAlt⟩ := alternationLiterals_spec _ hirs lits hl
  subst hh
  obtain ⟨k, p⟩ := hir
  simp only at hk
  subst hk
  have hend := hin.end_le
  have hmin : min input.end input.haystack.size = input.end := by omega
  have E : ∀ pid s e, InputMatchH lm #[⟨.alternation alts, p⟩] input pid s e ↔
      pid = 0 ∧ input.start ≤ s ∧ e ≤ input.end ∧
        ∃ i, ∃ hi : i < lits.size, BytesAt input.haystack s lits[i].toList ∧ e = s + lits[i].size := by
    intro pid s e
    unfold InputMatchH
    simp only [hno]
    constructor
    · rintro ⟨hp, h1, h2, hm⟩
      have hp0 : pid = 0 := by
        have : pid < 1 := hp
        omega
      subst hp0
      have hm' : Matches lm input.haystack input.haystackStart ⟨.alternation alts, p⟩ s e := hm.2
      rw [matches_alternation_iff] at hm'
      obtain ⟨x, hx, hxm⟩ := hm'
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
      have hi' : i < alts.size := by simpa using hi
      have hil : i < lits.size := by omega
      have := (AltDenotes.matches_iff (hAlt i hi' hil) lm input.haystack input.haystackStart s e).1 (by simpa using hxm)
      refine ⟨rfl, h1, h2, i, hil, this.1, ?_⟩
      simpa [toList_eq_data] using this.2
    · rintro ⟨rfl, h1, h2, i, hil, hb, he⟩
      have hi' : i < alts.size := by omega
      refine ⟨by simp, h1, h2, trivial, ?_⟩
      show Matches lm input.haystack input.haystackStart ⟨.alternation alts, p⟩ s e
      rw [matches_alternation_iff]
      refine ⟨alts[i], by simp, ?_⟩
      exact (AltDenotes.matches_iff (hAlt i hi' hil) lm input.haystack input.haystackStart s e).2
        ⟨hb, by simpa [toList_eq_data] using he⟩
  have hmm : min (min input.span.end input.haystack.size) input.haystack.size = input.end := by
    have e1 : input.end = input.span.end := rfl
    omega
  have hmm' : min input.span.end input.haystack.size = input.end := by
    have e1 : input.end = input.span.end := rfl
    omega
  -- an occurrence of a literal, as `Occurs`
  have hO : ∀ i (hi : i < lits.size) (s : Nat), BytesAt input.haystack s lits[i].toList →
      s + lits[i].size ≤ input.end →
      Leangrep.AhoCorasick.Packed.Occurs lits[i]! input.haystack s input.end := by
    intro i hi s hb hle
    rw [getElem!_pos lits i hi, occurs_iff_bytesAt _ _ _ _ hend]
    exact ⟨hle, hb⟩
  apply Pre.half_of_find pre _ lm input hno
  · intro sp hsp
    rw [hfind] at hsp
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 hsp
    have hlf := (Leangrep.AhoCorasick.Packed.findAt_spec lits rk hrk input.haystack input.span.start
      (min input.span.end input.haystack.size) m).1 hm
    rw [hmm] at hlf
    obtain ⟨hid, hge, hstop, hoc, hleft, -⟩ := hlf
    have hoc' : lits[m.id]! = lits[m.id] := getElem!_pos lits m.id hid
    rw [hoc', occurs_iff_bytesAt _ _ _ _ hend] at hoc
    rw [hoc'] at hstop
    refine ⟨by simp only; omega, ?_, ?_⟩
    · refine (E 0 m.start m.stop).2 ⟨rfl, hge, by omega, m.id, hid, hoc.2, hstop⟩
    · intro pid s e hme
      obtain ⟨-, h1, h2, i, hil, hb, he⟩ := (E pid s e).1 hme
      refine Classical.byContradiction fun hlt => ?_
      have hlt' : s < m.start := by simp only at hlt; omega
      exact hleft s i h1 hlt' hil (hO i hil s hb (by omega))
  · intro hf
    rw [hfind, Option.map_eq_none_iff,
      Leangrep.AhoCorasick.Packed.findAt_none_spec lits rk hrk, hmm] at hf
    intro pid s e hme
    obtain ⟨-, h1, h2, i, hil, hb, he⟩ := (E pid s e).1 hme
    exact hf s i h1 hil (hO i hil s hb (by omega))

/-- info: 'Leangrep.RegexAutomata.Meta.Pre.fromAlternationLiterals_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Pre.fromAlternationLiterals_half

end Leangrep.RegexAutomata.Meta

namespace Leangrep.RegexAutomata.Meta
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir
open Leangrep.RegexAutomata.Util.Look (LookMatcher)
open Leangrep.RegexAutomata.Nfa.Thompson (PikeVM NFA Compiler PrefilterSkipsH)

-- ===== P20.19c: the compiler's NFA, seen from the HIRs =====

/-- A forward NFA the compiler built is forward. -/
theorem compile_reverse (comp : Compiler) (hirs : Array Hir) (hwf : ∀ h ∈ hirs.toList, h.WF)
    (hrevc : comp.config.getReverse = false) (nfa : NFA) (hcomp : comp.compile hirs = .ok nfa) :
    nfa.reverse = false := by
  obtain ⟨a, u, b, hcs, hbuild⟩ := Compiler.compile_ok_decomp comp hirs nfa hcomp hrevc
  have hb0 : ((Nfa.Thompson.Builder.new.clear.setUtf8 comp.config.getUtf8).setReverse false
        |>.setLookMatcher comp.config.getLookMatcher).states = #[] ∧
      ((Nfa.Thompson.Builder.new.clear.setUtf8 comp.config.getUtf8).setReverse false
        |>.setLookMatcher comp.config.getLookMatcher).startPatterns = #[] ∧
      ((Nfa.Thompson.Builder.new.clear.setUtf8 comp.config.getUtf8).setReverse false
        |>.setLookMatcher comp.config.getLookMatcher).patternId = none ∧
      ((Nfa.Thompson.Builder.new.clear.setUtf8 comp.config.getUtf8).setReverse false
        |>.setLookMatcher comp.config.getLookMatcher).reverse = false := ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨hcl, hge, -⟩ := Hybrid.compileStarts_closedAny comp hirs hwf hrevc hb0 hcs
  have hsz : b.states.size ≤ StateID.LIMIT :=
    Compiler.compileStarts_size comp hirs hwf hrevc rfl (Nat.zero_le _) hcs
  obtain ⟨rm, -, -, -, -, -, -, hrev, -⟩ := Nfa.Thompson.Builder.build_shape b a u nfa hbuild hcl hge hsz
  have hbr : b.reverse = false :=
    (Compiler.compileStarts_G Nfa.Thompson.Compiler.CLeaves.utf comp hrevc hirs hwf _ (a, u) b hcs rfl).2
  rw [hrev, hbr]

/-- info: 'Leangrep.RegexAutomata.Meta.compile_reverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms compile_reverse

/-- `DFA.trySearchFwd_spec`'s `hun`: from `compile_spec`'s anchored and unanchored conjuncts. -/
theorem compile_hun (comp : Compiler) (hirs : Array Hir) (hwf : ∀ h ∈ hirs.toList, h.WF) (nfa : NFA)
    (hcomp : comp.compile hirs = .ok nfa) (hrevc : comp.config.getReverse = false)
    (hpre : comp.config.getUnanchoredPrefix = true) :
    ∀ (hay : ByteArray) (hs s0 e : Nat) (pid : PatternID), hs ≤ s0 →
      (NFA.AcceptsFrom nfa hay hs nfa.startUnanchored pid s0 e ↔
        ∃ s, s0 ≤ s ∧ (s = s0 ∨ s ≤ hay.size) ∧ NFA.AcceptsFrom nfa hay hs nfa.startAnchored pid s e) := by
  obtain ⟨-, -, -, -, -, hA, hU, -⟩ := Compiler.compile_spec comp hirs hwf nfa hcomp hrevc hpre
  intro hay hs s0 e pid hle
  rw [hU hay hs s0 e pid hle]
  constructor
  · rintro ⟨hp, s, h1, h2, hm⟩
    exact ⟨s, h1, h2, (hA hay hs s e pid).2 ⟨hp, hm⟩⟩
  · rintro ⟨s, h1, h2, hacc⟩
    obtain ⟨hp, hm⟩ := (hA hay hs s e pid).1 hacc
    exact ⟨hp, s, h1, h2, hm⟩

/-- info: 'Leangrep.RegexAutomata.Meta.compile_hun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms compile_hun

/-- The link behind `DFA.trySearchFwd_spec`'s `hapre`: a forward NFA with one start state for both searches was compiled
from HIRs that all begin with `\A` (the compiler adds the unanchored prefix, a union state, unless every pattern's prefix
look set has `Start`; `build_shape`'s renumbering keeps the two starts apart). -/
theorem compile_starts_eq (comp : Compiler) (hirs : Array Hir) (hwf : ∀ h ∈ hirs.toList, h.WF) (nfa : NFA)
    (hcomp : comp.compile hirs = .ok nfa) (hrevc : comp.config.getReverse = false)
    (hpre : comp.config.getUnanchoredPrefix = true) (heq : nfa.startAnchored = nfa.startUnanchored) :
    ∀ h ∈ hirs.toList, h.properties.lookSetPrefix.contains .start = true := by
  obtain ⟨a, u, b, hcs, hbuild⟩ := Compiler.compile_ok_decomp comp hirs nfa hcomp hrevc
  have hb0 : ((Nfa.Thompson.Builder.new.clear.setUtf8 comp.config.getUtf8).setReverse false
        |>.setLookMatcher comp.config.getLookMatcher).states = #[] ∧
      ((Nfa.Thompson.Builder.new.clear.setUtf8 comp.config.getUtf8).setReverse false
        |>.setLookMatcher comp.config.getLookMatcher).startPatterns = #[] ∧
      ((Nfa.Thompson.Builder.new.clear.setUtf8 comp.config.getUtf8).setReverse false
        |>.setLookMatcher comp.config.getLookMatcher).patternId = none ∧
      ((Nfa.Thompson.Builder.new.clear.setUtf8 comp.config.getUtf8).setReverse false
        |>.setLookMatcher comp.config.getLookMatcher).reverse = false := ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨s0, s1, s2, pr, ca, anch, ⟨l, hs0def⟩, hanch, hpr, hca, hpatch, hau, huu⟩ :=
    Hybrid.compileStarts_decompAny comp hirs hrevc hcs
  by_cases hat : anch = true
  · rcases hanch.1 hat with h | h
    · rw [hpre] at h; cases h
    · exact h
  exfalso
  have hanf : anch = false := by simpa using hat
  subst hanf
  obtain ⟨hb0s, hb0sp, hb0pat, hb0rev⟩ := id hb0
  have hs0s : s0.states = #[] := by rw [hs0def]; exact hb0s
  have hs0rev : s0.reverse = false := by rw [hs0def]; exact hb0rev
  obtain ⟨hN1, hprse, hpr0, hrev1, -, hpat1', hsp1', -, -, -, -, hPlast⟩ :=
    Compiler.prefix_bundle comp false hs0s hs0rev hpr
  have hpat1 : s1.patternId = none := by rw [hpat1', hs0def]; exact hb0pat
  have hsp1 : s1.startPatterns = #[] := by rw [hsp1', hs0def]; exact hb0sp
  obtain ⟨-, -, hF2⟩ := Hybrid.compileStarts_altFrame comp hirs hwf hrevc hrev1 hpat1 hsp1 hca
  obtain ⟨hbst, -, -⟩ := Nfa.Thompson.Builder.patch_meta hpatch
  have hpe : pr.end.asUsize = 0 := by rw [← hprse]; exact hpr0
  rcases hPlast with ⟨h, -⟩ | ⟨-, x, h0⟩
  · cases h
  have hbu : b.states[u.asUsize]? = some (Nfa.Thompson.Builder.State.unionReverse #[x, ca.start]) := by
    rw [huu, hpr0, hbst, Nfa.Thompson.Builder.patchAt_getElem?, hpe, Nfa.Thompson.Builder.ifPos rfl, hF2 0 hN1, h0]
    simp [Nfa.Thompson.Builder.patchState]
  obtain ⟨hcl, hge, hss, ha, hu, -, hsp', hsp, hlm, hutf, -, hA, hU, hP, hlast⟩ :=
    Compiler.compileStarts_spec comp hirs hwf hrevc hpre hb0 hcs
  have hsz : b.states.size ≤ StateID.LIMIT :=
    Compiler.compileStarts_size comp hirs hwf hrevc rfl (Nat.zero_le _) hcs
  obtain ⟨rm, -, hSA, hSU, -, hL, hUt, -, -, hgo, honto, hinj⟩ :=
    Nfa.Thompson.Builder.build_shape b a u nfa hbuild hcl hge hsz
  have hsh : Nfa.Thompson.Builder.Shaped b.states nfa rm := by
    refine ⟨?_, ?_, honto⟩
    · intro sid n st hst hg
      have := hgo sid st hst
      rw [hg] at this
      exact this
    · intro sid st hst hg
      have := hgo sid st hst
      rw [hg] at this
      exact this
  rcases hlast with ⟨hu1, -⟩ | ⟨-, hne⟩
  · cases Option.some.inj (hbu.symm.trans hu1)
  · obtain ⟨z, hz, hzl, hzn⟩ := hge a ha
    obtain ⟨sz, hsz'⟩ : ∃ sz, b.states[z.asUsize]? = some sz := ⟨_, Array.getElem?_eq_getElem hzl⟩
    rw [hsz'] at hzn
    have hsu : (Nfa.Thompson.Builder.State.unionReverse #[x, ca.start]).goto = none := by
      simp [Nfa.Thompson.Builder.State.goto]
    have h1 : rm[z.asUsize]! = rm[u.asUsize]! := by
      rw [← hsh.gotoPath_eq hz, ← hSA, heq, hSU]
    exact hne z hz (hinj _ _ sz _ hsz' hbu hzn hsu h1)

/-- info: 'Leangrep.RegexAutomata.Meta.compile_starts_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms compile_starts_eq

/-- `Start` is bit 0, so a bit set in both words survives the `&&&` (the bit test of `LookSet.contains .start`). -/
theorem uint32_and_one_testBit (x : UInt32) : (x &&& 1 = 0) ↔ x.toNat.testBit 0 = false := by
  have h1 : UInt32.toNat 1 = 1 := rfl
  have h0 : UInt32.toNat 0 = 0 := rfl
  constructor
  · intro h
    have := congrArg UInt32.toNat h
    rw [UInt32.toNat_and, h1, h0, Nat.and_one_is_mod] at this
    rw [Nat.testBit_zero]; simpa using this
  · intro h
    apply UInt32.toNat_inj.1
    rw [UInt32.toNat_and, h1, h0, Nat.and_one_is_mod]
    rw [Nat.testBit_zero] at h; simpa using h

/-- `LookSet.intersect` keeps `Start` when both sets have it (the converse of `LookSet.contains_intersect`, for `Start`). -/
theorem lookSet_contains_start_intersect {a b : LookSet}
    (ha : a.contains .start = true) (hb : b.contains .start = true) :
    (a.intersect b).contains .start = true := by
  simp only [LookSet.contains, LookSet.intersect, bne_iff_ne, ne_eq, Look.asRepr] at ha hb ⊢
  rw [uint32_and_one_testBit] at ha hb ⊢
  rw [UInt32.toNat_and, Nat.testBit_and]
  simp_all

/-- `Properties.union`'s prefix look set has `Start` when the array is not empty and every member's has (the fold of
`union_inv` read in the other direction: it starts at `LookSet.full` and intersects). -/
theorem union_prefix_start (props : Array Properties) (hne : props ≠ #[])
    (h : ∀ q ∈ props.toList, q.lookSetPrefix.contains .start = true) :
    (Properties.union props).lookSetPrefix.contains .start = true := by
  simp only [Properties.union, Id.run, bind, pure, ← Array.forIn_toList]
  refine forIn_post _ (fun (l : List Properties) (b r : Properties × Bool × Bool) => b.1.lookSetPrefix.contains .start = true →
      (∀ q ∈ l, q.lookSetPrefix.contains .start = true) → r.1.lookSetPrefix.contains .start = true)
    ?_ ?_ ?_ _ _ (fun (r : Properties × Bool × Bool) => r.1.lookSetPrefix.contains .start = true) ?_
  · intro b hb _
    exact hb
  · intro x xs b b' r hf hr hb hq
    have key : b'.1.lookSetPrefix = b.1.lookSetPrefix.intersect x.lookSetPrefix := by
      clear hr hb hq
      repeat' split at hf
      all_goals (cases hf; simp_all)
    apply hr
    · rw [key]
      exact lookSet_contains_start_intersect hb (hq x (List.mem_cons_self ..))
    · exact fun q hq' => hq q (List.mem_cons_of_mem _ hq')
  · intro x xs b b' hf
    repeat' split at hf
    all_goals simp at hf
  · intro r hr
    apply hr _ h
    have : props.isEmpty = false := by simpa [Array.isEmpty_iff] using hne
    simp [this]
    decide

/-- `RegexInfo.isAlwaysAnchoredStart` is the conjunction of the patterns' own (and false for no pattern). -/
theorem RegexInfo.isAlwaysAnchoredStart_of (config : Config) (hirs : Array Hir) (hne : hirs ≠ #[])
    (h : ∀ h ∈ hirs.toList, h.properties.lookSetPrefix.contains .start = true) :
    (RegexInfo.new config hirs).isAlwaysAnchoredStart = true := by
  unfold RegexInfo.isAlwaysAnchoredStart RegexInfo.new
  refine union_prefix_start _ ?_ ?_
  · intro h0
    apply hne
    exact Array.eq_empty_of_size_eq_zero (by simpa using congrArg Array.size h0)
  · intro q hq
    obtain ⟨x, hx, rfl⟩ : ∃ a, a ∈ hirs ∧ a.properties = q := by simpa [Array.toList_map] using hq
    exact h x (by simpa using hx)

/-- info: 'Leangrep.RegexAutomata.Meta.RegexInfo.isAlwaysAnchoredStart_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms RegexInfo.isAlwaysAnchoredStart_of

/-- The NFA's `InputMatchH` is the HIRs' (`compile_spec`'s anchored conjunct), for an unanchored search. -/
theorem NFA.inputMatch_iff (comp : Compiler) (hirs : Array Hir) (hwf : ∀ h ∈ hirs.toList, h.WF) (nfa : NFA)
    (hcomp : comp.compile hirs = .ok nfa) (hrevc : comp.config.getReverse = false)
    (hpre : comp.config.getUnanchoredPrefix = true) (input : Input) (hno : input.anchored = .no)
    (pid : PatternID) (s e : Nat) :
    nfa.InputMatchH input pid s e ↔ InputMatchH nfa.lookMatcher hirs input pid.asUsize s e := by
  obtain ⟨-, -, -, -, -, hA, -, -⟩ := Compiler.compile_spec comp hirs hwf nfa hcomp hrevc hpre
  simp only [NFA.InputMatchH, InputMatchH, hno]
  rw [hA input.haystack input.haystackStart s e pid]
  constructor
  · rintro ⟨h1, h2, hp, hm⟩
    exact ⟨hp, h1, h2, trivial, hm⟩
  · rintro ⟨hp, h1, h2, -, hm⟩
    exact ⟨h1, h2, hp, hm⟩

/-- info: 'Leangrep.RegexAutomata.Meta.NFA.inputMatch_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NFA.inputMatch_iff

/-- A pattern index below `PatternID.LIMIT` survives `PatternID.newUnchecked` and `asUsize`. -/
theorem patternID_asUsize_newUnchecked {k : Nat} (h : k < PatternID.LIMIT) :
    (PatternID.newUnchecked k).asUsize = k := by
  simp [PatternID.newUnchecked, Leangrep.RegexAutomata.SmallIndex.newUnchecked, PatternID.asUsize,
    Leangrep.RegexAutomata.SmallIndex.asUsize]
  have : PatternID.LIMIT ≤ 4294967296 := by decide
  omega

/-- A successful compile has at most `PatternID.LIMIT` patterns (`Compiler.compile` checks it first). -/
theorem compile_pats_le (comp : Compiler) (hirs : Array Hir) (nfa : NFA) (hcomp : comp.compile hirs = .ok nfa) :
    hirs.size ≤ PatternID.LIMIT := by
  refine Nat.le_of_not_gt (fun h1' => ?_)
  rw [Compiler.compile_eq] at hcomp
  simp only [h1', ↓reduceIte] at hcomp
  cases hcomp

/-- A half search's answer that meets the NFA's specification meets the HIRs'. -/
theorem NFA.halfSpec_meta (comp : Compiler) (hirs : Array Hir) (hwf : ∀ h ∈ hirs.toList, h.WF) (nfa : NFA)
    (hcomp : comp.compile hirs = .ok nfa) (hrevc : comp.config.getReverse = false)
    (hpre : comp.config.getUnanchoredPrefix = true) (input : Input) (hno : input.anchored = .no)
    (m : Option HalfMatch) (h : nfa.HalfSpecH input m) : HalfSpecH nfa.lookMatcher hirs input m := by
  have hle := compile_pats_le comp hirs nfa hcomp
  have hiff := fun pid s e => NFA.inputMatch_iff comp hirs hwf nfa hcomp hrevc hpre input hno pid s e
  have hback : ∀ (pid : Nat) s e, InputMatchH nfa.lookMatcher hirs input pid s e →
      nfa.InputMatchH input (PatternID.newUnchecked pid) s e := by
    intro pid s e hm
    obtain ⟨hp, -⟩ := id hm
    rw [hiff, patternID_asUsize_newUnchecked (by omega)]
    exact hm
  cases m with
  | none => intro pid s e hm; exact h _ s e (hback pid s e hm)
  | some hm =>
    obtain ⟨s, h1, h2⟩ := h
    exact ⟨s, (hiff _ _ _).1 h1, fun pid s' e' hm' => h2 _ s' e' (hback pid s' e' hm')⟩

/-- info: 'Leangrep.RegexAutomata.Meta.NFA.halfSpec_meta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NFA.halfSpec_meta

end Leangrep.RegexAutomata.Meta

namespace Leangrep.RegexAutomata.Meta
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir
open Leangrep.RegexAutomata.Util.Look (LookMatcher)
open Leangrep.RegexAutomata.Nfa.Thompson (PikeVM NFA Compiler PrefilterSkipsH)

/-! ### P20.19d: what the port builds (`strategyNew`, `Core.new`, `hybridEngineNew`, `trySearch`)

Structural facts, read off the port's text: the `do` blocks of `strategyNew` and `Core.new` unfold in the `Except`
monad, and `Hybrid.Regex.trySearch` returns the forward cache its forward search left in every branch. `prefixes_nil`
evaluates the extractor's optimisation of the empty sequence. -/

/-- A `mapError` that gives `ok a` leaves the unmapped result the same `ok a`. -/
theorem mapError_eq_ok {ε ε' α : Type} {f : ε → ε'} {e : Except ε α} {a : α}
    (h : Except.mapError f e = .ok a) : e = .ok a := by
  cases e <;> simp_all [Except.mapError]

/-- The prefilter `Core.new` keeps is its argument. -/
theorem Core.new_pre (info : RegexInfo) (pre : Option Util.Prefilter) (hirs : Array Hir) (core : Core)
    (h : Core.new info pre hirs = .ok core) : core.pre = pre := by
  unfold Core.new at h
  dsimp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h; rfl
      · split at h
        · cases h
        · cases h; rfl

theorem minimize_nil_true : Hir.Literal.PreferenceTrie.minimize #[] true = #[] := by
  simp [Hir.Literal.PreferenceTrie.minimize]

theorem seqEmpty_optimizeForPrefixByPreference :
    Hir.Literal.Seq.empty.optimizeForPrefixByPreference = Hir.Literal.Seq.empty := by
  simp [Hir.Literal.Seq.optimizeForPrefixByPreference, Hir.Literal.Seq.optimizeByPreference,
    Hir.Literal.Seq.empty, Hir.Literal.Seq.len, Hir.Literal.Seq.minLiteralLen, minimize_nil_true,
    Hir.Literal.Seq.longestCommonPrefix, Hir.Literal.Seq.isExact, Hir.Literal.Seq.isFinite]
  split
  · rename_i hh
    obtain ⟨i, x, -⟩ := hh
    simp at x
  · rfl

theorem prefixes_nil_aux (kind : MatchKind) (lits : Array Hir.Literal.Literal)
    (h : (Util.Prefilter.prefixes kind #[]).literals = some lits) : lits = #[] := by
  unfold Util.Prefilter.prefixes at h
  simp only [Array.foldl_empty] at h
  cases kind
  · have : Hir.Literal.Seq.empty.sort.dedup = Hir.Literal.Seq.empty := by
      simp [Hir.Literal.Seq.sort, Hir.Literal.Seq.dedup, Hir.Literal.Seq.empty, Array.qsort]
    simp only [this] at h
    simpa [Hir.Literal.Seq.empty, eq_comm] using h
  · simp only [seqEmpty_optimizeForPrefixByPreference] at h
    simpa [Hir.Literal.Seq.empty, eq_comm] using h

/-- What `strategyNew` gives `Core.new` as its prefilter: none when every pattern begins with `\A` (or there is no
pattern), else one built from the prefix literals. -/
def CorePre (info : RegexInfo) (hirs : Array Hir) (pre : Option Util.Prefilter) : Prop :=
  ((info.isAlwaysAnchoredStart = true ∨ hirs = #[]) → pre = none) ∧
  ∀ pf, pre = some pf → ∃ lits c, (Util.Prefilter.prefixes info.config.matchKind hirs).literals = some lits ∧
    Util.Prefilter.Choice.new info.config.matchKind (Util.Prefilter.needles lits) = some c ∧ pf.pre = c

/-- No prefilter meets `CorePre`. -/
theorem CorePre.none (info : RegexInfo) (hirs : Array Hir) : CorePre info hirs none :=
  ⟨fun _ => rfl, fun _ h => by cases h⟩

/-- The strategy `strategyNew` builds is a `Pre` (from the prefixes or from an alternation of literals) or a `Core`
with the prefilter `CorePre` describes. -/
theorem strategyNew_cases (cfg : Config) (hirs : Array Hir) (strat : Strategy)
    (h : strategyNew (RegexInfo.new cfg hirs) hirs = .ok strat) :
    (∃ p, strat = .pre p ∧
      (Pre.fromPrefixes (RegexInfo.new cfg hirs) (Util.Prefilter.prefixes cfg.matchKind hirs) = some p ∨
        Pre.fromAlternationLiterals (RegexInfo.new cfg hirs) hirs = some p)) ∨
    ∃ core, strat = .core core ∧ Core.new (RegexInfo.new cfg hirs) core.pre hirs = .ok core ∧
      CorePre (RegexInfo.new cfg hirs) hirs core.pre := by 
  unfold strategyNew at h
  dsimp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · split at h
    · cases h
    · rename_i core hc
      cases h
      have hp := Core.new_pre _ _ _ _ hc
      exact Or.inr ⟨core, rfl, by rw [hp]; exact hc, by rw [hp]; exact CorePre.none _ _⟩
  · rename_i hna
    split at h
    · split at h
      · rename_i p hp
        cases h
        exact Or.inl ⟨p, rfl, Or.inl hp⟩
      · split at h
        · rename_i p hp
          cases h
          exact Or.inl ⟨p, rfl, Or.inr hp⟩
        · split at h
          · cases h
          · rename_i core hc
            cases h
            have hp := Core.new_pre _ _ _ _ hc
            refine Or.inr ⟨core, rfl, by rw [hp]; exact hc, ?_⟩
            rw [hp]
            refine ⟨?_, ?_⟩
            · rintro (ha | hh)
              · exact absurd ha hna
              · subst hh
                cases hl : (Util.Prefilter.prefixes (RegexInfo.new cfg #[]).config.matchKind #[]).literals with
                | none => rfl
                | some lits =>
                  have := prefixes_nil_aux _ _ hl
                  subst this
                  simp [Util.Prefilter.new, Util.Prefilter.Choice.new, Util.Prefilter.needles]
            · intro pf hpf
              obtain ⟨lits, hl, hn⟩ := Option.bind_eq_some_iff.1 hpf
              obtain ⟨c, hcc, hpc⟩ := Option.map_eq_some_iff.1 hn
              subst hpc
              exact ⟨lits, c, hl, hcc, rfl⟩
    · split at h
      · cases h
      · rename_i core hc
        cases h
        have hp := Core.new_pre _ _ _ _ hc
        exact Or.inr ⟨core, rfl, by rw [hp]; exact hc, by rw [hp]; exact CorePre.none _ _⟩

/-- info: 'Leangrep.RegexAutomata.Meta.strategyNew_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms strategyNew_cases

/-- The prefix literals of no pattern are no needle, so there is no prefilter. -/
theorem prefixes_nil (kind : MatchKind) (lits : Array Hir.Literal.Literal)
    (h : (Util.Prefilter.prefixes kind #[]).literals = some lits) : lits = #[] := by 
  exact prefixes_nil_aux kind lits h

/-- info: 'Leangrep.RegexAutomata.Meta.prefixes_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prefixes_nil

/-- What `Core.new` builds: the compiler's configuration, its NFA, the PikeVM, the lazy DFA's NFA. -/
theorem Core.new_facts (info : RegexInfo) (pre : Option Util.Prefilter) (hirs : Array Hir) (core : Core)
    (h : Core.new info pre hirs = .ok core) :
    core.info = info ∧ core.pre = pre ∧
    ∃ comp : Compiler, comp.compile hirs = .ok core.nfa ∧ comp.config.getReverse = false ∧
      comp.config.getUnanchoredPrefix = true ∧ comp.config.getUtf8 = info.config.utf8Empty ∧
      comp.config.getLookMatcher = ({} : LookMatcher).setLineTerminator info.config.lineTerminator ∧
      (PikeVM.Builder.new.configure { matchKind := some info.config.matchKind, pre := some pre }).buildFromNfa core.nfa
        = .ok core.pikevm ∧
      ∀ hy, core.hybrid = some hy → ∃ nfarev, hybridEngineNew info pre core.nfa nfarev = some hy := by 
  unfold Core.new at h
  dsimp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · rename_i nfa hn
    split at h
    · cases h
    · rename_i pv hpv
      split at h
      · cases h
        refine ⟨rfl, rfl, _, mapError_eq_ok hn, rfl, rfl, rfl, rfl, mapError_eq_ok hpv, ?_⟩
        intro hy hh
        simp at hh
      · split at h
        · cases h
        · rename_i v hv
          cases h
          refine ⟨rfl, rfl, _, mapError_eq_ok hn, rfl, rfl, rfl, rfl, mapError_eq_ok hpv, ?_⟩
          intro hy hh
          obtain ⟨nr, -, hnr⟩ := Option.bind_eq_some_iff.1 hh
          exact ⟨nr, hnr⟩

/-- info: 'Leangrep.RegexAutomata.Meta.Core.new_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Core.new_facts

/-- The forward lazy DFA of `hybridEngineNew` is built from the NFA by `buildFromNfa` with a configuration that has the
regex's match kind and `Core`'s prefilter. -/
theorem hybridEngineNew_forward (info : RegexInfo) (pre : Option Util.Prefilter) (nfa nfarev : NFA)
    (hy : Hybrid.Regex) (h : hybridEngineNew info pre nfa nfarev = some hy) :
    ∃ cfg : Hybrid.Config, (Hybrid.Builder.new.configure cfg).buildFromNfa nfa = .ok hy.forward ∧
      cfg.getMatchKind = info.config.matchKind ∧ cfg.getPrefilter = pre := by 
  unfold hybridEngineNew at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · rename_i f r hf hr
      cases h
      exact ⟨_, hf, rfl, rfl⟩
    · cases h

/-- info: 'Leangrep.RegexAutomata.Meta.hybridEngineNew_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hybridEngineNew_forward

/-- The lazy DFA's `trySearch` leaves the forward cache as its forward search does (the reverse search has a cache of
its own). -/
theorem Hybrid.Regex.trySearch_forward (hy : Hybrid.Regex) (input : Input) (rc : Hybrid.Regex.Cache) :
    (Hybrid.Regex.M.runOn (hy.trySearch input) rc).2.forward = ((hy.forward.trySearchFwd input).runOn rc.forward).2 := by
  obtain ⟨f, r⟩ := rc
  unfold Hybrid.Regex.M.runOn Hybrid.Regex.trySearch
  simp only [ExceptT.run, ExceptT.mk, StateT.run]
  generalize (hy.forward.trySearchFwd input).runOn f = s
  obtain ⟨res, fc⟩ := s
  rcases res with e | _ | hm
  · rfl
  · rfl
  · dsimp only
    split
    · rfl
    · split
      · rfl
      · generalize (hy.reverse.trySearchRev _).runOn r = t
        obtain ⟨res2, rc2⟩ := t
        rcases res2 with e | _ | st <;> rfl

/-- info: 'Leangrep.RegexAutomata.Meta.Hybrid.Regex.trySearch_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hybrid.Regex.trySearch_forward

end Leangrep.RegexAutomata.Meta

namespace Leangrep.RegexAutomata.Meta
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir
open Leangrep.RegexAutomata.Util.Look (LookMatcher)
open Leangrep.RegexAutomata.Nfa.Thompson (PikeVM NFA Compiler PrefilterSkipsH)

/-! ### P20.19e: `Core.spec`

`Core`'s four searches, from the two engines it holds. The PikeVM's cache invariant is `PikeVM.Cache.Wf` itself (not
the `∃ Inv` of `PikeVM.search_spec`, which says nothing of `isMatch`, and `Core`'s `isMatchNofail` runs it):
`Core.pike_parts` repeats that theorem's proof with `Cache.Wf`, adding `isMatch`'s keeping it. The lazy DFA's is the
`∃ Inv` of `DFA.trySearchFwd_spec` (`Core.dfa_parts`). `Core.Parts` bundles what the two give in the HIRs' terms;
`Core.CInv` is the invariant on `Core`'s cache; every call of the lazy DFA in `Core` is on the caller's input, which is
unanchored (the anchored copy of `searchSlots` goes to the PikeVM only). -/

section
set_option linter.unusedSimpArgs false


/-- `Core`'s prefilter never returns a start before the span's. -/
theorem CorePre.mono (htw : TwoWayAgrees) {info : RegexInfo} {hirs : Array Hir} {pre : Option Util.Prefilter}
    (h : CorePre info hirs pre) :
    ∀ p, pre = some p → ∀ (hay : ByteArray) (span sp : Span), hay.size < USize.size →
      p.find hay span = some sp → span.start ≤ sp.start := by
  intro p hp hay span sp hsz hf
  obtain ⟨lits, c, -, hc, hpc⟩ := h.2 p hp
  have hfc : p.find hay span = c.find hay span := by simp [Util.Prefilter.find, hpc]
  rw [hfc] at hf
  exact Util.Choice.find_start_ge _ _ c hc hay span sp hsz (htw.hTW _ _ c hc) hf

/-- `Core`'s prefilter skips only where no match starts. -/
theorem CorePre.skips (htw : TwoWayAgrees) {info : RegexInfo} {hirs : Array Hir} {pre : Option Util.Prefilter}
    (hwf : ∀ h ∈ hirs.toList, h.WF) (h : CorePre info hirs pre) (hk : info.config.matchKind = .leftmostFirst)
    (lm : LookMatcher) (input : Input) (hin : input.ValidH) (StartsH : Nat → Prop)
    (hS : ∀ p, StartsH p → ∃ pid e, InputMatchH lm hirs input pid p e) :
    ∀ p, pre = some p → PrefilterSkipsH p input StartsH := by
  intro p hp
  obtain ⟨lits, c, hl, hc, hpc⟩ := h.2 p hp
  rw [hk] at hl hc
  have hpf : Util.Prefilter.new .leftmostFirst (Util.Prefilter.needles lits) =
      some (Util.Prefilter.fromChoice c ((Util.Prefilter.needles lits).foldl (fun m n => max m n.size) 0)) := by
    simp [Util.Prefilter.new, hc]
  have := prefixPrefilter_skips htw hirs hwf lits hl _ hpf lm input hin StartsH hS
  simpa [PrefilterSkipsH, Util.Prefilter.find, Util.Prefilter.fromChoice, hpc] using this

/-- The NFA's and the HIRs' matches exist together. -/
theorem NFA.exists_inputMatch_meta (comp : Compiler) (hirs : Array Hir) (hwf : ∀ h ∈ hirs.toList, h.WF) (nfa : NFA)
    (hcomp : comp.compile hirs = .ok nfa) (hrevc : comp.config.getReverse = false)
    (hpre : comp.config.getUnanchoredPrefix = true) (input : Input) (hno : input.anchored = .no) :
    (∃ pid s e, nfa.InputMatchH input pid s e) ↔ ∃ pid s e, InputMatchH nfa.lookMatcher hirs input pid s e := by
  have hle := compile_pats_le comp hirs nfa hcomp
  have hiff := fun pid s e => NFA.inputMatch_iff comp hirs hwf nfa hcomp hrevc hpre input hno pid s e
  constructor
  · rintro ⟨pid, s, e, h⟩
    exact ⟨_, s, e, (hiff pid s e).1 h⟩
  · rintro ⟨pid, s, e, hm⟩
    obtain ⟨hp, -⟩ := id hm
    refine ⟨PatternID.newUnchecked pid, s, e, ?_⟩
    rw [hiff, patternID_asUsize_newUnchecked (by omega)]
    exact hm

/-- The facts about the NFA of a `Core` that both engines use. -/
theorem Core.nfa_facts (cfg : Config) (hirs : Array Hir) (hwf : ∀ h ∈ hirs.toList, h.WF)
    (hutf8 : cfg.utf8Empty = false) (core : Core)
    (hcore : Core.new (RegexInfo.new cfg hirs) core.pre hirs = .ok core) :
    ∃ comp : Compiler, comp.compile hirs = .ok core.nfa ∧ comp.config.getReverse = false ∧
      comp.config.getUnanchoredPrefix = true ∧ core.nfa.WF ∧ core.nfa.StartsAnchored ∧ core.nfa.utf8 = false ∧
      core.nfa.lookMatcher = ({} : LookMatcher).setLineTerminator cfg.lineTerminator ∧
      core.nfa.states.size ≤ StateID.LIMIT := by
  obtain ⟨-, -, comp, hcomp, hrevc, hupf, hutfc, hlmc, -, -⟩ := Core.new_facts _ _ _ _ hcore
  obtain ⟨hwfN, -, hLM, hutfN, -, -, -, hsa⟩ := Compiler.compile_spec comp hirs hwf core.nfa hcomp hrevc hupf
  refine ⟨comp, hcomp, hrevc, hupf, hwfN, hsa, ?_, hLM.trans hlmc, Hybrid.compile_size comp hirs hwf hrevc core.nfa hcomp⟩
  rw [hutfN, hutfc]
  exact hutf8

/-- `Core`'s prefilter skips only where no match of its NFA starts. -/
theorem Core.pre_skips (htw : TwoWayAgrees) (cfg : Config) (hirs : Array Hir) (hwf : ∀ h ∈ hirs.toList, h.WF)
    (hutf8 : cfg.utf8Empty = false) (hkind : cfg.matchKind = .leftmostFirst) (core : Core)
    (hcore : Core.new (RegexInfo.new cfg hirs) core.pre hirs = .ok core)
    (hpre : CorePre (RegexInfo.new cfg hirs) hirs core.pre) (input : Input) (hv : input.ValidH)
    (hno : input.anchored = .no) :
    ∀ p, core.pre = some p → PrefilterSkipsH p input (core.nfa.StartsH input) := by
  obtain ⟨comp, hcomp, hrevc, hupf, hwfN, hsa, hutfN, hLM, hsz⟩ := Core.nfa_facts cfg hirs hwf hutf8 core hcore
  intro p hpp
  refine CorePre.skips htw hwf hpre hkind (({} : LookMatcher).setLineTerminator cfg.lineTerminator) input hv _ ?_ p hpp
  intro q ⟨pid, e, hm⟩
  exact ⟨pid.asUsize, e, by
    have := (NFA.inputMatch_iff comp hirs hwf core.nfa hcomp hrevc hupf input hno pid q e).1 hm
    rwa [hLM] at this⟩

/-- The PikeVM of a `Core`, in the HIRs' terms: `PikeVM.search_spec`'s proof with the invariant `Cache.Wf` itself, which
`isMatch` also keeps. -/
theorem Core.pike_parts (htw : TwoWayAgrees) (cfg : Config) (hirs : Array Hir) (hwf : ∀ h ∈ hirs.toList, h.WF)
    (hutf8 : cfg.utf8Empty = false) (hkind : cfg.matchKind = .leftmostFirst) (core : Core)
    (hcore : Core.new (RegexInfo.new cfg hirs) core.pre hirs = .ok core)
    (hpre : CorePre (RegexInfo.new cfg hirs) hirs core.pre) :
    PikeVM.Cache.Wf core.pikevm.nfa core.pikevm.createCache ∧
    (∀ input slots c, PikeVM.Cache.Wf core.pikevm.nfa c → input.haystack.size < USize.size →
      PikeVM.Cache.Wf core.pikevm.nfa ((core.pikevm.searchSlots input slots).run c).2) ∧
    (∀ input c, PikeVM.Cache.Wf core.pikevm.nfa c → input.haystack.size < USize.size →
      PikeVM.Cache.Wf core.pikevm.nfa ((core.pikevm.searchHalf input).run c).2) ∧
    (∀ input c, PikeVM.Cache.Wf core.pikevm.nfa c → input.haystack.size < USize.size →
      PikeVM.Cache.Wf core.pikevm.nfa ((core.pikevm.isMatch input).run c).2) ∧
    (∀ input c, PikeVM.Cache.Wf core.pikevm.nfa c → input.ValidH → input.anchored = .no → input.earliest = false →
      HalfSpecH (({} : LookMatcher).setLineTerminator cfg.lineTerminator) hirs input ((core.pikevm.searchHalf input).run c).1) ∧
    (∀ input c, PikeVM.Cache.Wf core.pikevm.nfa c → input.ValidH → input.anchored = .no →
      (((core.pikevm.isMatch input).run c).1 = true ↔
        ∃ pid s e, InputMatchH (({} : LookMatcher).setLineTerminator cfg.lineTerminator) hirs input pid s e)) := by
  obtain ⟨comp, hcomp, hrevc, hupf, hwfN, hsa, hutfN, hLM, hsz⟩ := Core.nfa_facts cfg hirs hwf hutf8 core hcore
  obtain ⟨-, -, -, -, -, -, -, -, hpb, -⟩ := Core.new_facts _ _ _ _ hcore
  obtain ⟨hn, hk, hp⟩ := PikeVM.buildFromNfa_facts _ _ _ hpb
  have hkind' : core.pikevm.config.getMatchKind = .leftmostFirst := by rw [hk]; exact hkind
  have hmono : ∀ p, core.pikevm.config.getPrefilter = some p → ∀ (hay : ByteArray) (span sp : Span),
      hay.size < USize.size → p.find hay span = some sp → span.start ≤ sp.start := by
    intro p hpp
    rw [hp] at hpp
    exact CorePre.mono htw hpre p hpp
  have hskip : ∀ (input : Input), input.ValidH → input.anchored = .no →
      ∀ p, core.pikevm.config.getPrefilter = some p → PrefilterSkipsH p input (core.pikevm.nfa.StartsH input) := by
    intro input hv hno p hpp
    rw [hp] at hpp
    rw [hn]
    exact Core.pre_skips htw cfg hirs hwf hutf8 hkind core hcore hpre input hv hno p hpp
  have hsz' : core.pikevm.nfa.states.size ≤ StateID.LIMIT := by rw [hn]; exact hsz
  have hwf' : core.pikevm.nfa.WF := by rw [hn]; exact hwfN
  have hsa' : core.pikevm.nfa.StartsAnchored := by rw [hn]; exact hsa
  have hu' : core.pikevm.nfa.utf8 = false := by rw [hn]; exact hutfN
  refine ⟨PikeVM.createCache_wf core.pikevm hsz', ?_, ?_, ?_, ?_, ?_⟩
  · intro input slots c hc hsize
    rw [PikeVM.searchSlots_eq core.pikevm input slots c hu']
    exact PikeVM.searchImp_inv_inp core.pikevm input.toEnd slots c hwf' hsz' hkind'
      (fun p hpp span sp hf => hmono p hpp _ _ _ (Nat.lt_of_le_of_lt (Input.toEnd_size_le input) hsize) hf) hc
  · intro input c hc hsize
    rw [PikeVM.searchHalf_eq core.pikevm input c hu']
    exact PikeVM.searchImp_inv_inp core.pikevm input.toEnd #[] c hwf' hsz' hkind'
      (fun p hpp span sp hf => hmono p hpp _ _ _ (Nat.lt_of_le_of_lt (Input.toEnd_size_le input) hsize) hf) hc
  · intro input c hc hsize
    rw [PikeVM.isMatch_eq core.pikevm input c hu']
    exact PikeVM.searchImp_inv_inp core.pikevm (input.setEarliest true).toEnd #[] c hwf' hsz' hkind'
      (fun p hpp span sp hf => hmono p hpp _ _ _
        (Nat.lt_of_le_of_lt (Input.toEnd_size_le (input.setEarliest true)) hsize) hf) hc
  · intro input c hc hv hno hearl
    rw [PikeVM.searchHalf_eq core.pikevm input c hu', hv.toEnd]
    have := (PikeVM.searchImp_half core.pikevm input c hwf' hsz' hsa' hkind' hv hno hc (hskip input hv hno)).1 hearl
    rw [hn] at this
    have := NFA.halfSpec_meta comp hirs hwf core.nfa hcomp hrevc hupf input hno _ this
    rwa [hLM] at this
  · intro input c hc hv hno
    have hv' : (input.setEarliest true).ValidH := ⟨hv.end_le, hv.hs_le, hv.size_lt, hv.noEnd⟩
    rw [PikeVM.isMatch_eq core.pikevm input c hu', hv'.toEnd]
    have := (PikeVM.searchImp_half core.pikevm (input.setEarliest true) c hwf' hsz' hsa' hkind'
      hv' hno hc (hskip input hv hno)).2 rfl
    rw [hn] at this
    refine this.trans ((NFA.exists_inputMatch_meta comp hirs hwf core.nfa hcomp hrevc hupf input hno).trans ?_)
    rw [hLM]

/-- The forward lazy DFA of a `Core`, in the HIRs' terms (`DFA.trySearchFwd_spec`). -/
theorem Core.dfa_parts (htw : TwoWayAgrees) (cfg : Config) (hirs : Array Hir) (hwf : ∀ h ∈ hirs.toList, h.WF)
    (hutf8 : cfg.utf8Empty = false) (hkind : cfg.matchKind = .leftmostFirst) (core : Core)
    (hcore : Core.new (RegexInfo.new cfg hirs) core.pre hirs = .ok core)
    (hpre : CorePre (RegexInfo.new cfg hirs) hirs core.pre) (hy : Hybrid.Regex) (hh : core.hybrid = some hy) :
    ∃ DInv : Hybrid.Cache → Prop, DInv (Hybrid.Cache.new hy.forward) ∧
      (∀ input fc, DInv fc → input.anchored = .no → DInv ((hy.forward.trySearchFwd input).run fc).2) ∧
      (∀ input fc, DInv fc → input.anchored = .no → input.ValidH → ∀ m, ((hy.forward.trySearchFwd input).run fc).1 = .ok m →
        (input.earliest = false →
          HalfSpecH (({} : LookMatcher).setLineTerminator cfg.lineTerminator) hirs input m) ∧
        (m.isSome = true ↔
          ∃ pid s e, InputMatchH (({} : LookMatcher).setLineTerminator cfg.lineTerminator) hirs input pid s e)) := by
  obtain ⟨comp, hcomp, hrevc, hupf, hwfN, hsa, hutfN, hLM, hsz⟩ := Core.nfa_facts cfg hirs hwf hutf8 core hcore
  obtain ⟨-, -, -, -, -, -, -, -, -, hhy⟩ := Core.new_facts _ _ _ _ hcore
  obtain ⟨nr, hnr⟩ := hhy hy hh
  obtain ⟨cfgH, hbuild, hmk, hpf⟩ := hybridEngineNew_forward _ _ _ _ _ hnr
  have hkindH : cfgH.getMatchKind = .leftmostFirst := hmk.trans hkind
  have hapre : core.nfa.startAnchored = core.nfa.startUnanchored → cfgH.getPrefilter = none := by
    intro heq
    have hall := compile_starts_eq comp hirs hwf core.nfa hcomp hrevc hupf heq
    rw [hpf]
    by_cases hne : hirs = #[]
    · exact hpre.1 (Or.inr hne)
    · exact hpre.1 (Or.inl (RegexInfo.isAlwaysAnchoredStart_of cfg hirs hne hall))
  obtain ⟨DInv, d0, hD⟩ := Hybrid.DFA.trySearchFwd_specH comp hirs cfgH core.nfa hy.forward hcomp hwf hrevc hbuild hwfN hsa
    hapre hutfN (compile_reverse comp hirs hwf hrevc core.nfa hcomp) hkindH
    (compile_hun comp hirs hwf core.nfa hcomp hrevc hupf)
  refine ⟨DInv, d0, fun input fc h hno => (hD input fc h hno).1, ?_⟩
  intro input fc h hno hv m hm
  have hsk : ∀ pre, cfgH.getPrefilter = some pre → PrefilterSkipsH pre input (core.nfa.StartsH input) := by
    intro p hp
    rw [hpf] at hp
    exact Core.pre_skips htw cfg hirs hwf hutf8 hkind core hcore hpre input hv hno p hp
  obtain ⟨h1, h2⟩ := (hD input fc h hno).2 hv hsk m hm
  refine ⟨fun he => ?_, ?_⟩
  · have := NFA.halfSpec_meta comp hirs hwf core.nfa hcomp hrevc hupf input hno m (h1 he)
    rwa [hLM] at this
  · refine h2.trans ((NFA.exists_inputMatch_meta comp hirs hwf core.nfa hcomp hrevc hupf input hno).trans ?_)
    rw [hLM]

theorem Core.searchHalfNofail_run (core : Core) (input : Input) (c : Cache) :
    ((core.searchHalfNofail input).run c) =
      (((core.pikevm.searchHalf input).run c.pikevm).1,
       { c with pikevm := ((core.pikevm.searchHalf input).run c.pikevm).2, nofail := c.nofail + 1 }) := by
  simp only [Core.searchHalfNofail, StateT.run, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, modify, bind, StateT.bind, pure, StateT.pure, get]
  generalize core.pikevm.searchHalf input c.pikevm = p
  obtain ⟨r, pc⟩ := p
  rfl

theorem Core.isMatchNofail_run (core : Core) (input : Input) (c : Cache) :
    ((core.isMatchNofail input).run c) =
      (((core.pikevm.isMatch input).run c.pikevm).1,
       { c with pikevm := ((core.pikevm.isMatch input).run c.pikevm).2, nofail := c.nofail + 1 }) := by
  simp only [Core.isMatchNofail, StateT.run, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, modify, bind, StateT.bind, pure, StateT.pure, get]
  generalize core.pikevm.isMatch input c.pikevm = p
  obtain ⟨r, pc⟩ := p
  rfl

theorem Core.searchSlotsNofail_run (core : Core) (input : Input) (slots : Array (Option Nat)) (c : Cache) :
    ((core.searchSlotsNofail input slots).run c) =
      (((core.pikevm.searchSlots input slots).run c.pikevm).1,
       { c with pikevm := ((core.pikevm.searchSlots input slots).run c.pikevm).2, nofail := c.nofail + 1 }) := by
  simp only [Core.searchSlotsNofail, StateT.run, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, modify, bind, StateT.bind, pure, StateT.pure, get]
  generalize core.pikevm.searchSlots input slots c.pikevm = p
  obtain ⟨r, pc⟩ := p
  rfl

theorem Core.searchNofail_run (core : Core) (input : Input) (c : Cache) :
    ∃ cap nf, ((core.searchNofail input).run c).2 =
       { c with pikevm := ((core.pikevm.searchSlots input c.capmatches.slots).run c.pikevm).2, capmatches := cap, nofail := nf } := by
  simp only [Core.searchNofail, StateT.run, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, modify, bind, StateT.bind, pure, StateT.pure, get]
  generalize core.pikevm.searchSlots input c.capmatches.slots c.pikevm = p
  obtain ⟨⟨pid, sl⟩, pc⟩ := p
  exact ⟨_, _, rfl⟩

theorem Core.withHybrid_run {α : Type} (act : Hybrid.Regex.M MatchError α) (c : Cache) (hc : Hybrid.Regex.Cache)
    (h : c.hybrid = some hc) :
    ((Core.withHybrid act).run c) =
      ((Hybrid.Regex.M.runOn act hc).1.mapError RetryFailError.ofMatchError,
       { c with hybrid := some (Hybrid.Regex.M.runOn act hc).2 }) := by
  simp only [Core.withHybrid, StateT.run, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, modify, bind, StateT.bind, pure, StateT.pure, get, h]

theorem Hybrid.Regex.onForward_runOn {α : Type} (act : Hybrid.LazyM MatchError α) (hc : Hybrid.Regex.Cache) :
    Hybrid.Regex.M.runOn (Hybrid.Regex.onForward act) hc =
      ((act.runOn hc.forward).1, { hc with forward := (act.runOn hc.forward).2 }) := by
  simp only [Hybrid.Regex.M.runOn, Hybrid.Regex.onForward, ExceptT.run, ExceptT.mk, StateT.run, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, bind, StateT.bind, pure, StateT.pure]

theorem Core.searchHalf_run_some (core : Core) (hy : Hybrid.Regex) (hh : core.hybrid = some hy) (input : Input)
    (c : Cache) (hcache : Hybrid.Regex.Cache) (hc : c.hybrid = some hcache) :
    (core.searchHalf input).run c =
      match (hy.forward.trySearchFwd input).runOn hcache.forward with
      | (.ok m, f) => (m, { c with hybrid := some { hcache with forward := f } })
      | (.error _, f) => (core.searchHalfNofail input).run { c with hybrid := some { hcache with forward := f } } := by
  simp only [Core.searchHalf, hh, StateT.run, bind, StateT.bind, pure, StateT.pure]
  have hw := Core.withHybrid_run (Hybrid.Regex.onForward (hy.forward.trySearchFwd input)) c hcache hc
  simp only [StateT.run] at hw
  rw [hw, Hybrid.Regex.onForward_runOn]
  generalize (hy.forward.trySearchFwd input).runOn hcache.forward = p
  obtain ⟨r, f⟩ := p
  cases r <;> rfl


theorem Core.isMatch_run_some (core : Core) (hy : Hybrid.Regex) (hh : core.hybrid = some hy) (input : Input)
    (c : Cache) (hcache : Hybrid.Regex.Cache) (hc : c.hybrid = some hcache) :
    (core.isMatch input).run c =
      match (hy.forward.trySearchFwd input).runOn hcache.forward with
      | (.ok m, f) => (m.isSome, { c with hybrid := some { hcache with forward := f } })
      | (.error _, f) => (core.isMatchNofail input).run { c with hybrid := some { hcache with forward := f } } := by
  simp only [Core.isMatch, hh, StateT.run, bind, StateT.bind, pure, StateT.pure]
  have hw := Core.withHybrid_run (Hybrid.Regex.onForward (hy.forward.trySearchFwd input)) c hcache hc
  simp only [StateT.run] at hw
  rw [hw, Hybrid.Regex.onForward_runOn]
  generalize (hy.forward.trySearchFwd input).runOn hcache.forward = p
  obtain ⟨r, f⟩ := p
  cases r <;> rfl

theorem Core.search_run_some (core : Core) (hy : Hybrid.Regex) (hh : core.hybrid = some hy) (input : Input)
    (c : Cache) (hcache : Hybrid.Regex.Cache) (hc : c.hybrid = some hcache) :
    (core.search input).run c =
      match Hybrid.Regex.M.runOn (hy.trySearch input) hcache with
      | (.ok m, rc) => (m, { c with hybrid := some rc })
      | (.error _, rc) => (core.searchNofail input).run { c with hybrid := some rc } := by
  simp only [Core.search, hh, StateT.run, bind, StateT.bind, pure, StateT.pure]
  have hw := Core.withHybrid_run (hy.trySearch input) c hcache hc
  simp only [StateT.run] at hw
  rw [hw]
  generalize Hybrid.Regex.M.runOn (hy.trySearch input) hcache = p
  obtain ⟨r, f⟩ := p
  cases r <;> rfl

theorem Core.trySearchMayfail_run_some (core : Core) (hy : Hybrid.Regex) (hh : core.hybrid = some hy) (input : Input)
    (c : Cache) (hcache : Hybrid.Regex.Cache) (hc : c.hybrid = some hcache) :
    (core.trySearchMayfail input).run c =
      (some (Except.mapError RetryFailError.ofMatchError (Hybrid.Regex.M.runOn (hy.trySearch input) hcache).1),
       { c with hybrid := some (Hybrid.Regex.M.runOn (hy.trySearch input) hcache).2 }) := by
  simp only [Core.trySearchMayfail, hh, StateT.run, bind, StateT.bind, pure, StateT.pure]
  have hw := Core.withHybrid_run (hy.trySearch input) c hcache hc
  simp only [StateT.run] at hw
  rw [hw]

/-- What `Core.spec` needs of a `Core`'s two engines, in the HIRs' terms: a PikeVM cache invariant `PInv` and, when
there is a lazy DFA, a forward cache invariant `DInv`. -/
structure Core.Parts (core : Core) (lm : LookMatcher) (hirs : Array Hir) (PInv : PikeVM.Cache → Prop)
    (DInv : Hybrid.Cache → Prop) : Prop where
  p0 : PInv core.pikevm.createCache
  pslots : ∀ input slots c, PInv c → input.haystack.size < USize.size →
    PInv ((core.pikevm.searchSlots input slots).run c).2
  phalf : ∀ input c, PInv c → input.haystack.size < USize.size → PInv ((core.pikevm.searchHalf input).run c).2
  pkeep : ∀ input c, PInv c → input.haystack.size < USize.size → PInv ((core.pikevm.isMatch input).run c).2
  pspec : ∀ input c, PInv c → input.ValidH → input.anchored = .no → input.earliest = false →
    HalfSpecH lm hirs input ((core.pikevm.searchHalf input).run c).1
  pmatch : ∀ input c, PInv c → input.ValidH → input.anchored = .no →
    (((core.pikevm.isMatch input).run c).1 = true ↔ ∃ pid s e, InputMatchH lm hirs input pid s e)
  d0 : ∀ hy, core.hybrid = some hy → DInv (Hybrid.Cache.new hy.forward)
  dkeep : ∀ hy, core.hybrid = some hy → ∀ input fc, DInv fc → input.anchored = .no →
    DInv ((hy.forward.trySearchFwd input).run fc).2
  dspec : ∀ hy, core.hybrid = some hy → ∀ input fc, DInv fc → input.anchored = .no → input.ValidH →
    ∀ m, ((hy.forward.trySearchFwd input).run fc).1 = .ok m →
      (input.earliest = false → HalfSpecH lm hirs input m) ∧
      (m.isSome = true ↔ ∃ pid s e, InputMatchH lm hirs input pid s e)

/-- `Core.spec`'s invariant on a cache: the PikeVM's, and the lazy DFA's forward cache's, when there is a lazy DFA. -/
def Core.CInv (core : Core) (PInv : PikeVM.Cache → Prop) (DInv : Hybrid.Cache → Prop) (c : Cache) : Prop :=
  PInv c.pikevm ∧ ∀ hy, core.hybrid = some hy → ∃ hc, c.hybrid = some hc ∧ DInv hc.forward

theorem Core.CInv.create {core : Core} {lm : LookMatcher} {hirs : Array Hir} {PInv : PikeVM.Cache → Prop}
    {DInv : Hybrid.Cache → Prop} (hp : Core.Parts core lm hirs PInv DInv) : Core.CInv core PInv DInv core.createCache := by
  refine ⟨hp.p0, fun hy hh => ⟨Hybrid.Regex.Cache.new hy, ?_, hp.d0 hy hh⟩⟩
  simp [Core.createCache, hh, Hybrid.Regex.createCache]

theorem Core.CInv.searchHalf {core : Core} {lm : LookMatcher} {hirs : Array Hir} {PInv : PikeVM.Cache → Prop}
    {DInv : Hybrid.Cache → Prop} (hp : Core.Parts core lm hirs PInv DInv) (input : Input) (c : Cache)
    (hc : Core.CInv core PInv DInv c) (hsz : input.haystack.size < USize.size) (hno : input.anchored = .no) :
    Core.CInv core PInv DInv ((core.searchHalf input).run c).2 ∧
      (input.ValidH → input.earliest = false → HalfSpecH lm hirs input ((core.searchHalf input).run c).1) := by
  rcases hh : core.hybrid with _ | hy
  · have : core.searchHalf input = core.searchHalfNofail input := by simp [Core.searchHalf, hh]
    rw [this, Core.searchHalfNofail_run]
    exact ⟨⟨hp.phalf _ _ hc.1 hsz, hc.2⟩, fun hv he => hp.pspec input c.pikevm hc.1 hv hno he⟩
  · obtain ⟨hcache, hcc, hD⟩ := hc.2 hy hh
    rw [Core.searchHalf_run_some core hy hh input c hcache hcc]
    rcases hr : (hy.forward.trySearchFwd input).runOn hcache.forward with ⟨res, f⟩
    have hd : DInv f := by
      have := hp.dkeep hy hh input hcache.forward hD hno
      have e : ((hy.forward.trySearchFwd input).run hcache.forward) = (hy.forward.trySearchFwd input).runOn hcache.forward := rfl
      rw [e, hr] at this
      exact this
    have hcache' : ∀ hy', core.hybrid = some hy' → ∃ hc', (some { hcache with forward := f } : Option Hybrid.Regex.Cache) = some hc' ∧ DInv hc'.forward := by
      intro hy' hh'
      rw [hh] at hh'
      cases hh'
      exact ⟨_, rfl, hd⟩
    cases res with
    | ok m =>
      refine ⟨⟨hc.1, hcache'⟩, fun hv he => ?_⟩
      have hm : ((hy.forward.trySearchFwd input).run hcache.forward).1 = .ok m := by
        have e : ((hy.forward.trySearchFwd input).run hcache.forward) = (hy.forward.trySearchFwd input).runOn hcache.forward := rfl
        rw [e, hr]
      exact ((hp.dspec hy hh input hcache.forward hD hno hv m hm).1 he)
    | error e =>
      simp only [Core.searchHalfNofail_run]
      exact ⟨⟨hp.phalf _ _ hc.1 hsz, hcache'⟩, fun hv he => hp.pspec input c.pikevm hc.1 hv hno he⟩

theorem Core.CInv.isMatch {core : Core} {lm : LookMatcher} {hirs : Array Hir} {PInv : PikeVM.Cache → Prop}
    {DInv : Hybrid.Cache → Prop} (hp : Core.Parts core lm hirs PInv DInv) (input : Input) (c : Cache)
    (hc : Core.CInv core PInv DInv c) (hsz : input.haystack.size < USize.size) (hno : input.anchored = .no) :
    Core.CInv core PInv DInv ((core.isMatch input).run c).2 ∧
      (input.ValidH → (((core.isMatch input).run c).1 = true ↔ ∃ pid s e, InputMatchH lm hirs input pid s e)) := by
  rcases hh : core.hybrid with _ | hy
  · have : core.isMatch input = core.isMatchNofail input := by simp [Core.isMatch, hh]
    rw [this, Core.isMatchNofail_run]
    exact ⟨⟨hp.pkeep _ _ hc.1 hsz, hc.2⟩, fun hv => hp.pmatch input c.pikevm hc.1 hv hno⟩
  · obtain ⟨hcache, hcc, hD⟩ := hc.2 hy hh
    rw [Core.isMatch_run_some core hy hh input c hcache hcc]
    rcases hr : (hy.forward.trySearchFwd input).runOn hcache.forward with ⟨res, f⟩
    have hd : DInv f := by
      have := hp.dkeep hy hh input hcache.forward hD hno
      have e : ((hy.forward.trySearchFwd input).run hcache.forward) = (hy.forward.trySearchFwd input).runOn hcache.forward := rfl
      rw [e, hr] at this
      exact this
    have hcache' : ∀ hy', core.hybrid = some hy' → ∃ hc', (some { hcache with forward := f } : Option Hybrid.Regex.Cache) = some hc' ∧ DInv hc'.forward := by
      intro hy' hh'
      rw [hh] at hh'
      cases hh'
      exact ⟨_, rfl, hd⟩
    cases res with
    | ok m =>
      refine ⟨⟨hc.1, hcache'⟩, fun hv => ?_⟩
      have hm : ((hy.forward.trySearchFwd input).run hcache.forward).1 = .ok m := by
        have e : ((hy.forward.trySearchFwd input).run hcache.forward) = (hy.forward.trySearchFwd input).runOn hcache.forward := rfl
        rw [e, hr]
      exact ((hp.dspec hy hh input hcache.forward hD hno hv m hm).2)
    | error e =>
      simp only [Core.isMatchNofail_run]
      exact ⟨⟨hp.pkeep _ _ hc.1 hsz, hcache'⟩, fun hv => hp.pmatch input c.pikevm hc.1 hv hno⟩

theorem Core.CInv.searchNofail {core : Core} {lm : LookMatcher} {hirs : Array Hir} {PInv : PikeVM.Cache → Prop}
    {DInv : Hybrid.Cache → Prop} (hp : Core.Parts core lm hirs PInv DInv) (input : Input) (c : Cache)
    (hc : Core.CInv core PInv DInv c) (hsz : input.haystack.size < USize.size) :
    Core.CInv core PInv DInv ((core.searchNofail input).run c).2 := by
  obtain ⟨cap, nf, h⟩ := Core.searchNofail_run core input c
  rw [h]
  exact ⟨hp.pslots _ _ _ hc.1 hsz, hc.2⟩

theorem Core.CInv.searchSlotsNofail {core : Core} {lm : LookMatcher} {hirs : Array Hir} {PInv : PikeVM.Cache → Prop}
    {DInv : Hybrid.Cache → Prop} (hp : Core.Parts core lm hirs PInv DInv) (input : Input)
    (slots : Array (Option Nat)) (c : Cache)
    (hc : Core.CInv core PInv DInv c) (hsz : input.haystack.size < USize.size) :
    Core.CInv core PInv DInv ((core.searchSlotsNofail input slots).run c).2 := by
  rw [Core.searchSlotsNofail_run]
  exact ⟨hp.pslots _ _ _ hc.1 hsz, hc.2⟩

/-- The lazy DFA's cache after one of its regex's searches: the forward half is as the forward search leaves it. -/
theorem Core.CInv.withHybridCache {core : Core} {PInv : PikeVM.Cache → Prop} {DInv : Hybrid.Cache → Prop}
    {c : Cache} (hc : Core.CInv core PInv DInv c) (rc : Hybrid.Regex.Cache) (hrc : DInv rc.forward) : Core.CInv core PInv DInv { c with hybrid := some rc } := by
  refine ⟨hc.1, fun _ _ => ⟨rc, rfl, hrc⟩⟩

theorem Core.CInv.search {core : Core} {lm : LookMatcher} {hirs : Array Hir} {PInv : PikeVM.Cache → Prop}
    {DInv : Hybrid.Cache → Prop} (hp : Core.Parts core lm hirs PInv DInv) (input : Input) (c : Cache)
    (hc : Core.CInv core PInv DInv c) (hsz : input.haystack.size < USize.size) (hno : input.anchored = .no) :
    Core.CInv core PInv DInv ((core.search input).run c).2 := by
  rcases hh : core.hybrid with _ | hy
  · have : core.search input = core.searchNofail input := by simp [Core.search, hh]
    rw [this]
    exact Core.CInv.searchNofail hp input c hc hsz
  · obtain ⟨hcache, hcc, hD⟩ := hc.2 hy hh
    rw [Core.search_run_some core hy hh input c hcache hcc]
    have hfw := Hybrid.Regex.trySearch_forward hy input hcache
    have hd : DInv (Hybrid.Regex.M.runOn (hy.trySearch input) hcache).2.forward := by
      rw [hfw]
      exact hp.dkeep hy hh input hcache.forward hD hno
    rcases hr : Hybrid.Regex.M.runOn (hy.trySearch input) hcache with ⟨res, rc⟩
    rw [hr] at hd
    have hc' := Core.CInv.withHybridCache hc rc hd
    cases res with
    | ok m => exact hc'
    | error e => exact Core.CInv.searchNofail hp input _ hc' hsz

theorem Core.CInv.trySearchMayfail {core : Core} {lm : LookMatcher} {hirs : Array Hir} {PInv : PikeVM.Cache → Prop}
    {DInv : Hybrid.Cache → Prop} (hp : Core.Parts core lm hirs PInv DInv) (input : Input) (c : Cache)
    (hc : Core.CInv core PInv DInv c) (hno : input.anchored = .no) :
    Core.CInv core PInv DInv ((core.trySearchMayfail input).run c).2 := by
  rcases hh : core.hybrid with _ | hy
  · have : core.trySearchMayfail input = pure none := by simp [Core.trySearchMayfail, hh]
    rw [this]
    exact hc
  · obtain ⟨hcache, hcc, hD⟩ := hc.2 hy hh
    rw [Core.trySearchMayfail_run_some core hy hh input c hcache hcc]
    refine Core.CInv.withHybridCache hc _ ?_
    rw [Hybrid.Regex.trySearch_forward hy input hcache]
    exact hp.dkeep hy hh input hcache.forward hD hno

theorem Core.CInv.searchSlots {core : Core} {lm : LookMatcher} {hirs : Array Hir} {PInv : PikeVM.Cache → Prop}
    {DInv : Hybrid.Cache → Prop} (hp : Core.Parts core lm hirs PInv DInv) (input : Input)
    (slots : Array (Option Nat)) (c : Cache)
    (hc : Core.CInv core PInv DInv c) (hsz : input.haystack.size < USize.size) (hno : input.anchored = .no) :
    Core.CInv core PInv DInv ((core.searchSlots input slots).run c).2 := by
  unfold Core.searchSlots
  split
  · have h1 : Core.CInv core PInv DInv (core.search input c).2 := Core.CInv.search hp input c hc hsz hno
    simp only [StateT.run, bind, StateT.bind, pure, StateT.pure]
    generalize core.search input c = r at h1 ⊢
    obtain ⟨res, s1⟩ := r
    cases res <;> exact h1
  · have h1 : Core.CInv core PInv DInv (core.trySearchMayfail input c).2 := Core.CInv.trySearchMayfail hp input c hc hno
    simp only [StateT.run, bind, StateT.bind, pure, StateT.pure]
    generalize core.trySearchMayfail input c = r at h1 ⊢
    obtain ⟨res, s1⟩ := r
    rcases res with _ | _ | _ | m
    · exact Core.CInv.searchSlotsNofail hp input slots s1 h1 hsz
    · exact Core.CInv.searchSlotsNofail hp input slots s1 h1 hsz
    · exact h1
    · have h2 := Core.CInv.searchSlotsNofail hp
        { input with span := ⟨m.start, m.end⟩, anchored := .pattern m.pattern } slots s1 h1 hsz
      simp only [StateT.run, bind, StateT.bind, pure, StateT.pure] at h2 ⊢
      generalize core.searchSlotsNofail { input with span := ⟨m.start, m.end⟩, anchored := .pattern m.pattern } slots s1 = r2 at h2 ⊢
      obtain ⟨⟨pid, sl⟩, s2⟩ := r2
      dsimp only
      split
      · simp only [StateT.bind, panicWithPosWithDecl, panicWithPos, panic, panicCore, default, Inhabited.default, pure, StateT.pure]
        exact h2
      · exact h2

/-- `Core.spec`, from the parts. -/
theorem Core.spec_of {core : Core} {lm : LookMatcher} {hirs : Array Hir} {PInv : PikeVM.Cache → Prop}
    {DInv : Hybrid.Cache → Prop} (hp : Core.Parts core lm hirs PInv DInv) :
    ∃ Inv : Cache → Prop, Inv core.createCache ∧
      ∀ (input : Input) (c : Cache), Inv c → input.haystack.size < USize.size → input.anchored = .no →
        Inv ((core.searchHalf input).run c).2 ∧ Inv ((core.isMatch input).run c).2 ∧
        Inv ((core.search input).run c).2 ∧ (∀ slots, Inv ((core.searchSlots input slots).run c).2) ∧
        (input.ValidH → input.earliest = false → HalfSpecH lm hirs input ((core.searchHalf input).run c).1) ∧
        (input.ValidH → (((core.isMatch input).run c).1 = true ↔ ∃ pid s e, InputMatchH lm hirs input pid s e)) :=
  ⟨Core.CInv core PInv DInv, Core.CInv.create hp, fun input c hc hsz hno =>
    ⟨(Core.CInv.searchHalf hp input c hc hsz hno).1, (Core.CInv.isMatch hp input c hc hsz hno).1,
      Core.CInv.search hp input c hc hsz hno, fun slots => Core.CInv.searchSlots hp input slots c hc hsz hno,
      (Core.CInv.searchHalf hp input c hc hsz hno).2, (Core.CInv.isMatch hp input c hc hsz hno).2⟩⟩

/-- primary-spec (regex-automata): `Core`'s half search and `isMatch` meet the HIR's specification on every cache its
searches leave (the lazy DFA when it answers, the PikeVM otherwise); for `search` and `searchSlots` it proves only that
the cache stays valid.
`Core`'s searches, from its pieces: the forward lazy DFA when it answers (`DFA.trySearchFwd_spec`), the PikeVM
otherwise (`PikeVM.search_spec`), on the caches that keep both their invariants. -/
theorem Core.spec (htw : TwoWayAgrees) (cfg : Config) (hirs : Array Hir) (hwf : ∀ h ∈ hirs.toList, h.WF)
    (hutf8 : cfg.utf8Empty = false) (hkind : cfg.matchKind = .leftmostFirst) (core : Core)
    (hcore : Core.new (RegexInfo.new cfg hirs) core.pre hirs = .ok core)
    (hpre : CorePre (RegexInfo.new cfg hirs) hirs core.pre) :
    ∃ Inv : Cache → Prop, Inv core.createCache ∧
      ∀ (input : Input) (c : Cache), Inv c → input.haystack.size < USize.size → input.anchored = .no →
        Inv ((core.searchHalf input).run c).2 ∧ Inv ((core.isMatch input).run c).2 ∧
        Inv ((core.search input).run c).2 ∧ (∀ slots, Inv ((core.searchSlots input slots).run c).2) ∧
        (input.ValidH → input.earliest = false →
          HalfSpecH (({} : LookMatcher).setLineTerminator cfg.lineTerminator) hirs input ((core.searchHalf input).run c).1) ∧
        (input.ValidH → (((core.isMatch input).run c).1 = true ↔
          ∃ pid s e, InputMatchH (({} : LookMatcher).setLineTerminator cfg.lineTerminator) hirs input pid s e)) := by
  obtain ⟨pw0, pw1, pw2, pw3, pw4, pw5⟩ := Core.pike_parts htw cfg hirs hwf hutf8 hkind core hcore hpre
  rcases hh : core.hybrid with _ | hy
  · exact Core.spec_of (PInv := PikeVM.Cache.Wf core.pikevm.nfa) (DInv := fun _ => True)
      ⟨pw0, pw1, pw2, pw3, pw4, pw5, (fun _ h => by rw [hh] at h; cases h),
        (fun _ h => by rw [hh] at h; cases h), (fun _ h => by rw [hh] at h; cases h)⟩
  · obtain ⟨DInv, d0, dkeep, dspec⟩ := Core.dfa_parts htw cfg hirs hwf hutf8 hkind core hcore hpre hy hh
    have hyeq : ∀ hy', core.hybrid = some hy' → hy' = hy := fun hy' h => by rw [hh] at h; cases h; rfl
    exact Core.spec_of (PInv := PikeVM.Cache.Wf core.pikevm.nfa) (DInv := DInv)
      ⟨pw0, pw1, pw2, pw3, pw4, pw5, (fun hy' h => by obtain rfl := hyeq hy' h; exact d0),
        (fun hy' h => by obtain rfl := hyeq hy' h; exact dkeep),
        (fun hy' h => by obtain rfl := hyeq hy' h; exact dspec)⟩

/-- info: 'Leangrep.RegexAutomata.Meta.Core.spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Core.spec

end

end Leangrep.RegexAutomata.Meta

namespace Leangrep.RegexAutomata.Meta
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir
open Leangrep.RegexAutomata.Util.Look (LookMatcher)
open Leangrep.RegexAutomata.Nfa.Thompson (PikeVM NFA Compiler PrefilterSkipsH)

/-! ### P20.19f: `Regex.spec`, `Regex.CacheOf.inv` and the two primary theorems

`Regex.searchHalfWith`, `Regex.isMatchWith` and the two searches not proved here are `isImpossible` (P20.4) and then the
strategy (`Regex.spec_of_strat`: `Input.ValidH` and `InputMatchH` do not read `earliest`, so `input.setEarliest true` is as
`input`). `strategyNew_cases` gives the strategy: `Pre`, whose cache is untouched (the invariant is `True`) and whose answer is
`Pre.fromPrefixes_half` or `Pre.fromAlternationLiterals_half`; or `Core`, `Core.spec`. `Regex.CacheOf.inv` is induction on the
history; the two closing theorems read `Regex.spec`'s last two conjuncts on the invariant it gives. -/

section
set_option linter.unusedSimpArgs false

theorem Regex.searchHalfWith_run (re : Regex) (input : Input) (c : Cache) :
    (re.searchHalfWith input).run c =
      if re.info.isImpossible input.toEnd = true then (none, c) else (re.strat.searchHalf input.toEnd).run c := by
  unfold Regex.searchHalfWith
  dsimp only
  split <;> rfl

theorem Regex.isMatchWith_run (re : Regex) (input : Input) (c : Cache) :
    (re.isMatchWith input).run c =
      if re.info.isImpossible (input.setEarliest true).toEnd = true then (false, c)
      else (re.strat.isMatch (input.setEarliest true).toEnd).run c := by
  unfold Regex.isMatchWith
  dsimp only
  split <;> rfl

theorem Regex.searchWith_run (re : Regex) (input : Input) (c : Cache) :
    (re.searchWith input).run c =
      if re.info.isImpossible input.toEnd = true then (none, c) else (re.strat.search input.toEnd).run c := by
  unfold Regex.searchWith
  dsimp only
  split <;> rfl

theorem Regex.searchSlotsWith_run (re : Regex) (input : Input) (slots : Array (Option Nat)) (c : Cache) :
    (re.searchSlotsWith input slots).run c =
      if re.info.isImpossible input.toEnd = true then ((none, slots), c)
      else (re.strat.searchSlots input.toEnd slots).run c := by
  unfold Regex.searchSlotsWith
  dsimp only
  split <;> rfl

theorem valid_setEarliest {input : Input} (h : input.ValidH) (b : Bool) : (input.setEarliest b).ValidH :=
  ⟨h.end_le, h.hs_le, h.size_lt, h.noEnd⟩

/-- `Regex.searchHalfWith` on a valid input is `Regex.searchHalfWith` on its cut (P21.19, A-80). -/
theorem Regex.searchHalfWith_cut (re : Regex) (input : Input) (h : input.haystackEnd ≤ input.haystack.size) :
    re.searchHalfWith input = re.searchHalfWith input.cut := by
  unfold Regex.searchHalfWith
  rw [Input.toEnd_eq_cut input h, Input.toEnd_cut]

/-- `Regex.isMatchWith` on a valid input is `Regex.isMatchWith` on its cut (P21.19, A-80). -/
theorem Regex.isMatchWith_cut (re : Regex) (input : Input) (h : input.haystackEnd ≤ input.haystack.size) :
    re.isMatchWith input = re.isMatchWith input.cut := by
  unfold Regex.isMatchWith
  rw [Input.toEnd_eq_cut (input.setEarliest true) h,
    Input.toEnd_self (input.cut.setEarliest true) (Input.cut_haystackEnd input)]
  rfl

/-- `Regex.spec`, from the strategy: the `isImpossible` layer. -/
theorem Regex.spec_of_strat (cfg : Config) (hirs : Array Hir) (hwf : ∀ h ∈ hirs.toList, h.WF) (re : Regex)
    (hinfo : re.info = RegexInfo.new cfg hirs)
    (hS : ∃ Inv : Cache → Prop, Inv re.createCache ∧
      ∀ (input : Input) (c : Cache), Inv c → input.haystack.size < USize.size → input.anchored = .no →
        Inv ((re.strat.searchHalf input).run c).2 ∧ Inv ((re.strat.isMatch input).run c).2 ∧
        Inv ((re.strat.search input).run c).2 ∧ (∀ slots, Inv ((re.strat.searchSlots input slots).run c).2) ∧
        (input.ValidH → input.earliest = false →
          HalfSpecH (({} : LookMatcher).setLineTerminator cfg.lineTerminator) hirs input ((re.strat.searchHalf input).run c).1) ∧
        (input.ValidH → (((re.strat.isMatch input).run c).1 = true ↔
          ∃ pid s e, InputMatchH (({} : LookMatcher).setLineTerminator cfg.lineTerminator) hirs input pid s e))) :
    ∃ Inv : Cache → Prop, Inv re.createCache ∧
      ∀ (input : Input) (c : Cache), Inv c → input.haystack.size < USize.size → input.anchored = .no →
        Inv ((re.searchHalfWith input).run c).2 ∧ Inv ((re.isMatchWith input).run c).2 ∧
        Inv ((re.searchWith input).run c).2 ∧ (∀ slots, Inv ((re.searchSlotsWith input slots).run c).2) ∧
        (input.ValidH → input.earliest = false →
          HalfSpecH (({} : LookMatcher).setLineTerminator cfg.lineTerminator) hirs input ((re.searchHalfWith input).run c).1) ∧
        (input.ValidH → (((re.isMatchWith input).run c).1 = true ↔
          ∃ pid s e, InputMatchH (({} : LookMatcher).setLineTerminator cfg.lineTerminator) hirs input pid s e)) := by
  obtain ⟨Inv, h0, hk⟩ := hS
  refine ⟨Inv, h0, fun input c hc hsz hno => ?_⟩
  obtain ⟨k1, -, k3, k4, k5, -⟩ := hk input.toEnd c hc (Nat.lt_of_le_of_lt (Input.toEnd_size_le _) hsz)
    ((Input.toEnd_anchored _).trans hno)
  obtain ⟨-, m2, -, -, -, m6⟩ := hk (input.setEarliest true).toEnd c hc (Nat.lt_of_le_of_lt (Input.toEnd_size_le _) hsz)
    ((Input.toEnd_anchored _).trans hno)
  have himp : ∀ inp : Input, inp.ValidH → re.info.isImpossible inp = true →
      ∀ pid s e, ¬ InputMatchH (({} : LookMatcher).setLineTerminator cfg.lineTerminator) hirs inp pid s e :=
    fun inp hv h => by
      rw [hinfo] at h
      exact fun pid s e hm => RegexInfo.isImpossible_spec cfg hirs hwf inp hv.valid h _ pid s e
        ((inputMatch_iff hv.noEnd).mpr hm)
  refine ⟨?_, ?_, ?_, fun slots => ?_, ?_, ?_⟩
  · rw [Regex.searchHalfWith_run]
    split
    · exact hc
    · exact k1
  · rw [Regex.isMatchWith_run]
    split
    · exact hc
    · exact m2
  · rw [Regex.searchWith_run]
    split
    · exact hc
    · exact k3
  · rw [Regex.searchSlotsWith_run]
    split
    · exact hc
    · exact k4 slots
  · intro hv he
    rw [hv.toEnd] at k5
    rw [Regex.searchHalfWith_run, hv.toEnd]
    split
    · rename_i hi
      exact himp input hv hi
    · exact k5 hv he
  · intro hv
    have hv' := valid_setEarliest hv true
    rw [hv'.toEnd] at m6
    rw [Regex.isMatchWith_run, hv'.toEnd]
    split
    · rename_i hi
      constructor
      · intro h; cases h
      · rintro ⟨pid, s, e, hm⟩
        exact absurd hm (himp _ hv' hi pid s e)
    · exact m6 hv'

theorem Pre.isSome_iff (p : Pre) (hirs : Array Hir) (lm : LookMatcher) (input : Input)
    (hs : HalfSpecH lm hirs input ((p.search input).map fun m => HalfMatch.new m.pattern m.end)) :
    (p.search input).isSome = true ↔ ∃ pid s e, InputMatchH lm hirs input pid s e := by
  cases h : p.search input with
  | none =>
    rw [h] at hs
    exact ⟨fun h => by simp at h, fun ⟨pid, s, e, hm⟩ => absurd hm (hs pid s e)⟩
  | some m =>
    rw [h] at hs
    obtain ⟨s, hm, -⟩ := hs
    exact ⟨fun _ => ⟨_, s, _, hm⟩, fun _ => rfl⟩

/-- The whole regex: `isImpossible`, then the strategy. -/
theorem Regex.spec (cfg : Config) (hirs : Array Hir) (hwf : ∀ h ∈ hirs.toList, h.WF) (re : Regex)
    (hok : (Regex.builder.configure cfg).buildManyFromHir hirs = .ok re)
    (hutf8 : cfg.utf8Empty = false) (hkind : cfg.matchKind = .leftmostFirst) (htw : TwoWayAgrees) :
    ∃ Inv : Cache → Prop, Inv re.createCache ∧
      ∀ (input : Input) (c : Cache), Inv c → input.haystack.size < USize.size → input.anchored = .no →
        Inv ((re.searchHalfWith input).run c).2 ∧ Inv ((re.isMatchWith input).run c).2 ∧
        Inv ((re.searchWith input).run c).2 ∧ (∀ slots, Inv ((re.searchSlotsWith input slots).run c).2) ∧
        (input.ValidH → input.earliest = false →
          HalfSpecH (({} : LookMatcher).setLineTerminator cfg.lineTerminator) hirs input ((re.searchHalfWith input).run c).1) ∧
        (input.ValidH → (((re.isMatchWith input).run c).1 = true ↔
          ∃ pid s e, InputMatchH (({} : LookMatcher).setLineTerminator cfg.lineTerminator) hirs input pid s e)) := by
  obtain ⟨strat, info⟩ := re
  have hbuild : info = RegexInfo.new cfg hirs ∧ strategyNew (RegexInfo.new cfg hirs) hirs = .ok strat := by
    unfold Regex.Builder.buildManyFromHir at hok
    cases hs : strategyNew (RegexInfo.new cfg hirs) hirs with
    | error e =>
      simp [Regex.builder, Regex.Builder.new, Regex.Builder.configure, hs] at hok
      cases hok
    | ok s =>
      simp [Regex.builder, Regex.Builder.new, Regex.Builder.configure, hs] at hok
      obtain ⟨rfl, rfl⟩ := hok
      exact ⟨rfl, rfl⟩
  obtain ⟨hinfo, hst⟩ := hbuild
  refine Regex.spec_of_strat cfg hirs hwf ⟨strat, info⟩ hinfo ?_
  rcases strategyNew_cases cfg hirs strat hst with ⟨p, rfl, hp⟩ | ⟨core, rfl, hcore, hpre⟩
  · refine ⟨fun _ => True, trivial, fun input c _ hsz hno => ⟨trivial, trivial, trivial, fun _ => trivial, ?_, ?_⟩⟩
    · intro hv _
      show HalfSpecH _ hirs input ((p.search input).map fun m => HalfMatch.new m.pattern m.end)
      rcases hp with h | h
      · exact Pre.fromPrefixes_half htw cfg hirs hwf p h _ input hv hno
      · exact Pre.fromAlternationLiterals_half cfg hirs p h _ input hv hno
    · intro hv
      show (p.search input).isSome = true ↔ _
      apply Pre.isSome_iff
      rcases hp with h | h
      · exact Pre.fromPrefixes_half htw cfg hirs hwf p h _ input hv hno
      · exact Pre.fromAlternationLiterals_half cfg hirs p h _ input hv hno
  · exact Core.spec htw cfg hirs hwf hutf8 hkind core hcore hpre

/-- info: 'Leangrep.RegexAutomata.Meta.Regex.spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Regex.spec


/-- A property that holds of a regex's fresh cache and that its searches keep holds of every `Regex.CacheOf` cache. -/
theorem Regex.CacheOf.inv (re : Regex) (Inv : Cache → Prop) (hcreate : Inv re.createCache)
    (hkeep : ∀ (input : Input) (c : Cache), Inv c → input.haystack.size < USize.size → input.anchored = .no →
      Inv ((re.searchHalfWith input).run c).2 ∧ Inv ((re.isMatchWith input).run c).2 ∧
        Inv ((re.searchWith input).run c).2 ∧ (∀ slots, Inv ((re.searchSlotsWith input slots).run c).2))
    (c : Cache) (hc : re.CacheOf c) : Inv c := by
  induction hc with
  | create => exact hcreate
  | searchHalf input hsz c _ hno ih => exact (hkeep input c ih hsz hno).1
  | isMatch input hsz c _ hno ih => exact (hkeep input c ih hsz hno).2.1
  | search input hsz c _ hno ih => exact (hkeep input c ih hsz hno).2.2.1
  | searchSlots input hsz slots c _ hno ih => exact (hkeep input c ih hsz hno).2.2.2 slots

/-- info: 'Leangrep.RegexAutomata.Meta.Regex.CacheOf.inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Regex.CacheOf.inv


/-- `Regex.searchHalfWith_spec`'s proof on the haystack itself (`Input.ValidH`, P21.19). The meta regex's half search finds the end of a match that starts where the leftmost matches start, or says there is
none. Part of `Regex.searchHalfWith_isMatchWith_spec` (A-71). -/
theorem Regex.searchHalfWith_specImp (cfg : Config) (hirs : Array Hir) (hwf : ∀ h ∈ hirs.toList, h.WF) (re : Regex)
    (hok : (Regex.builder.configure cfg).buildManyFromHir hirs = .ok re)
    (hutf8 : cfg.utf8Empty = false) (hkind : cfg.matchKind = .leftmostFirst) (htw : TwoWayAgrees)
    (input : Input) (hin : input.ValidH) (hno : input.anchored = .no) (hearly : input.earliest = false)
    (c : Cache) (hc : re.CacheOf c) :
    HalfSpecH (({} : LookMatcher).setLineTerminator cfg.lineTerminator) hirs input
      ((re.searchHalfWith input).run c).1 := by
  obtain ⟨Inv, h0, hk⟩ := Regex.spec cfg hirs hwf re hok hutf8 hkind htw
  have hinv : Inv c := Regex.CacheOf.inv re Inv h0 (fun i c' hi hsz' hno' =>
    let r := hk i c' hi hsz' hno'
    ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1⟩) c hc
  exact (hk input c hinv hin.size_lt hno).2.2.2.2.1 hin hearly

/-- info: 'Leangrep.RegexAutomata.Meta.Regex.searchHalfWith_specImp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Regex.searchHalfWith_specImp

/-- `Regex.isMatchWith_spec`'s proof on the haystack itself (`Input.ValidH`, P21.19). The meta regex's `isMatch` says whether a match exists. Part of `Regex.searchHalfWith_isMatchWith_spec` (A-71). -/
theorem Regex.isMatchWith_specImp (cfg : Config) (hirs : Array Hir) (hwf : ∀ h ∈ hirs.toList, h.WF) (re : Regex)
    (hok : (Regex.builder.configure cfg).buildManyFromHir hirs = .ok re)
    (hutf8 : cfg.utf8Empty = false) (hkind : cfg.matchKind = .leftmostFirst) (htw : TwoWayAgrees)
    (input : Input) (hin : input.ValidH) (hno : input.anchored = .no) (c : Cache) (hc : re.CacheOf c) :
    ((re.isMatchWith input).run c).1 = true ↔
      ∃ pid s e, InputMatchH (({} : LookMatcher).setLineTerminator cfg.lineTerminator) hirs input pid s e := by
  obtain ⟨Inv, h0, hk⟩ := Regex.spec cfg hirs hwf re hok hutf8 hkind htw
  have hinv : Inv c := Regex.CacheOf.inv re Inv h0 (fun i c' hi hsz' hno' =>
    let r := hk i c' hi hsz' hno'
    ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1⟩) c hc
  exact (hk input c hinv hin.size_lt hno).2.2.2.2.2 hin

/-- info: 'Leangrep.RegexAutomata.Meta.Regex.isMatchWith_specImp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Regex.isMatchWith_specImp

/-- The meta regex's half search finds the end of a match that starts where the leftmost matches start, or says there is
none. Part of `Regex.searchHalfWith_isMatchWith_spec` (A-71). -/
theorem Regex.searchHalfWith_spec (cfg : Config) (hirs : Array Hir) (hwf : ∀ h ∈ hirs.toList, h.WF) (re : Regex)
    (hok : (Regex.builder.configure cfg).buildManyFromHir hirs = .ok re)
    (hutf8 : cfg.utf8Empty = false) (hkind : cfg.matchKind = .leftmostFirst) (htw : TwoWayAgrees)
    (input : Input) (hin : input.Valid) (hno : input.anchored = .no) (hearly : input.earliest = false)
    (c : Cache) (hc : re.CacheOf c) :
    HalfSpec (({} : LookMatcher).setLineTerminator cfg.lineTerminator) hirs input
      ((re.searchHalfWith input).run c).1 := by
  rw [Regex.searchHalfWith_cut re input hin.hend_le]
  exact halfSpec_cut.mpr
    (Regex.searchHalfWith_specImp cfg hirs hwf re hok hutf8 hkind htw input.cut hin.cut hno hearly c hc)

/-- info: 'Leangrep.RegexAutomata.Meta.Regex.searchHalfWith_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Regex.searchHalfWith_spec

/-- The meta regex's `isMatch` says whether a match exists. Part of `Regex.searchHalfWith_isMatchWith_spec` (A-71). -/
theorem Regex.isMatchWith_spec (cfg : Config) (hirs : Array Hir) (hwf : ∀ h ∈ hirs.toList, h.WF) (re : Regex)
    (hok : (Regex.builder.configure cfg).buildManyFromHir hirs = .ok re)
    (hutf8 : cfg.utf8Empty = false) (hkind : cfg.matchKind = .leftmostFirst) (htw : TwoWayAgrees)
    (input : Input) (hin : input.Valid) (hno : input.anchored = .no) (c : Cache) (hc : re.CacheOf c) :
    ((re.isMatchWith input).run c).1 = true ↔
      ∃ pid s e, InputMatch (({} : LookMatcher).setLineTerminator cfg.lineTerminator) hirs input pid s e := by
  rw [Regex.isMatchWith_cut re input hin.hend_le]
  exact (Regex.isMatchWith_specImp cfg hirs hwf re hok hutf8 hkind htw input.cut hin.cut hno c hc).trans
    (exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => inputMatch_cut.symm)

/-- info: 'Leangrep.RegexAutomata.Meta.Regex.isMatchWith_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Regex.isMatchWith_spec

/-- `Regex.searchHalfWith_spec` for an input with no end but its haystack's size (`Input.ValidH`), on the haystack:
the form the matcher's proofs read. -/
theorem Regex.searchHalfWith_specH (cfg : Config) (hirs : Array Hir) (hwf : ∀ h ∈ hirs.toList, h.WF) (re : Regex)
    (hok : (Regex.builder.configure cfg).buildManyFromHir hirs = .ok re)
    (hutf8 : cfg.utf8Empty = false) (hkind : cfg.matchKind = .leftmostFirst) (htw : TwoWayAgrees)
    (input : Input) (hin : input.ValidH) (hno : input.anchored = .no) (hearly : input.earliest = false)
    (c : Cache) (hc : re.CacheOf c) :
    HalfSpecH (({} : LookMatcher).setLineTerminator cfg.lineTerminator) hirs input
      ((re.searchHalfWith input).run c).1 := by
  have h := Regex.searchHalfWith_spec cfg hirs hwf re hok hutf8 hkind htw input hin.valid hno hearly c hc
  rw [halfSpec_cut, Input.cut_eq input hin.noEnd] at h
  exact h

/-- info: 'Leangrep.RegexAutomata.Meta.Regex.searchHalfWith_specH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Regex.searchHalfWith_specH

/-- primary-spec (closing): the meta regex's half search finds the end of a match that starts where the leftmost matches
start, or says there is none, and its `isMatch` says whether a match exists: the union of `Regex.searchHalfWith_spec`
and `Regex.isMatchWith_spec`. -/
theorem Regex.searchHalfWith_isMatchWith_spec (cfg : Config) (hirs : Array Hir) (hwf : ∀ h ∈ hirs.toList, h.WF)
    (re : Regex) (hok : (Regex.builder.configure cfg).buildManyFromHir hirs = .ok re)
    (hutf8 : cfg.utf8Empty = false) (hkind : cfg.matchKind = .leftmostFirst) (htw : TwoWayAgrees)
    (input : Input) (hin : input.Valid) (hno : input.anchored = .no) (c : Cache) (hc : re.CacheOf c) :
    (input.earliest = false →
      HalfSpec (({} : LookMatcher).setLineTerminator cfg.lineTerminator) hirs input
        ((re.searchHalfWith input).run c).1) ∧
    (((re.isMatchWith input).run c).1 = true ↔
      ∃ pid s e, InputMatch (({} : LookMatcher).setLineTerminator cfg.lineTerminator) hirs input pid s e) :=
  ⟨fun hearly => Regex.searchHalfWith_spec cfg hirs hwf re hok hutf8 hkind htw input hin hno hearly c hc,
    Regex.isMatchWith_spec cfg hirs hwf re hok hutf8 hkind htw input hin hno c hc⟩

/-- info: 'Leangrep.RegexAutomata.Meta.Regex.searchHalfWith_isMatchWith_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Regex.searchHalfWith_isMatchWith_spec


end

end Leangrep.RegexAutomata.Meta
