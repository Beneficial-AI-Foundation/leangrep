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


/-- A `Pre` answers an unanchored half search as `HalfSpec` says when the `find` of its choice, on the input's span, either
returns a span that is the leftmost match (a match of pattern 0 that no match starts before), or returns none and there is
no match at all. -/
theorem Pre.half_of_find (pre : Pre) (hirs : Array Hir) (lm : LookMatcher) (input : Input)
    (hno : input.anchored = .no)
    (hsome : ∀ sp, pre.pre.find input.haystack input.span = some sp → sp.start ≤ sp.end ∧
      InputMatch lm hirs input 0 sp.start sp.end ∧
      ∀ pid s e, InputMatch lm hirs input pid s e → sp.start ≤ s)
    (hnone : pre.pre.find input.haystack input.span = none → ∀ pid s e, ¬ InputMatch lm hirs input pid s e) :
    HalfSpec lm hirs input ((pre.search input).map fun m => HalfMatch.new m.pattern m.end) := by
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
    (lm : LookMatcher) (input : Input) (hin : input.Valid) (hno : input.anchored = .no) :
    HalfSpec lm hirs input ((pre.search input).map fun m => HalfMatch.new m.pattern m.end) := by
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
  have K : ∀ pid s e, InputMatch lm #[hir] input pid s e →
      pid = 0 ∧ input.start ≤ s ∧ e ≤ input.end ∧ Matches lm input.haystack input.haystackStart hir s e := by
    intro pid s e hm
    obtain ⟨hp, h1, h2, -, hm⟩ := hm
    have hp0 : pid = 0 := by
      have : pid < 1 := hp
      omega
    subst hp0
    exact ⟨rfl, h1, h2, hm⟩
  -- a match is a needle occurrence in the search's span
  have hocc : ∀ s e, InputMatch lm #[hir] input 0 s e →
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
    (lm : LookMatcher) (input : Input) (hin : input.Valid) (hno : input.anchored = .no) :
    HalfSpec lm hirs input ((pre.search input).map fun m => HalfMatch.new m.pattern m.end) := by
  obtain ⟨lits, rk, hl, hrk, -, hfind, -⟩ := Pre.fromAlternationLiterals_spec (RegexInfo.new cfg hirs) hirs pre h
  obtain ⟨hir, alts, hh, hk, hsz1, h3000, hAlt⟩ := alternationLiterals_spec _ hirs lits hl
  subst hh
  obtain ⟨k, p⟩ := hir
  simp only at hk
  subst hk
  have hend := hin.end_le
  have hmin : min input.end input.haystack.size = input.end := by omega
  have E : ∀ pid s e, InputMatch lm #[⟨.alternation alts, p⟩] input pid s e ↔
      pid = 0 ∧ input.start ≤ s ∧ e ≤ input.end ∧
        ∃ i, ∃ hi : i < lits.size, BytesAt input.haystack s lits[i].toList ∧ e = s + lits[i].size := by
    intro pid s e
    unfold InputMatch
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
