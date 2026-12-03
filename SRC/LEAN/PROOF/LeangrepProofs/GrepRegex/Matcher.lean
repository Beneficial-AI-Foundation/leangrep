import CODE.Leangrep.GrepRegex.Matcher
import PROOF.LeangrepProofs.GrepRegex.Literal
import PROOF.LeangrepProofs.GrepRegex.Bytes
import PROOF.LeangrepProofs.GrepRegex.LiteralBytes
import PROOF.LeangrepProofs.GrepRegex.NonMatching
import PROOF.LeangrepProofs.RegexAutomata.Meta.Regex

/-!
# Proofs about `Leangrep/GrepRegex/Matcher.lean` (PLAN.md P20.20)

The Rust file is `grep-regex` `src/matcher.rs`. The module is built in pieces (PLAN.md P20.20a to P20.20e).

Piece a (P20.20a): `RegexMatcher.Built` (what `buildMany` makes of one HIR; `buildMany_built` is P20.20e's, and goes between
`Built` and `CacheOf`), `RegexMatcher.CacheOf` (the caches the matcher's own searches make and leave) and its `bridge` to
`Meta.Regex.CacheOf` for the two `Meta.Cache`s (PR-61: session 437 proved it in `.lake/p20/R20/BridgeR20.lean`), and the
two closing theorems, `RegexMatcher.findCandidateLineWindow_spec` and `RegexMatcher.shortestMatchAt_spec`, which are
P20.19's `Regex.searchHalfWith_spec` on the matcher's regexes (the window `hay[pos..]`, `haystackStart := pos`, for the
candidate-line search; `(Input.new hay).setRange pos` for `shortestMatchAt`), plus `candidate_core`, the combinatorics of
the `.candidate` branch: the leftmost occurrence of an inner literal and a match that contains one leave no byte `b` of
`Built.fast`'s byte clause before the candidate.
-/

namespace Leangrep.GrepRegex
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir Leangrep.RegexAutomata
open Leangrep.RegexAutomata.Util.Look (LookMatcher)

/-- What `buildMany` makes of one HIR (`buildMany_built`): the main regex, the regex of inner
literals, and the line terminator guarantee. -/
structure RegexMatcher.Built (m : RegexMatcher) (hir : Hir) : Prop where
  wf : hir.WF
  regex : ∃ cfg : RegexAutomata.Config, cfg.utf8Empty = false ∧ cfg.matchKind = .leftmostFirst ∧
    cfg.lineTerminator = '\n'.toUInt8 ∧ (Meta.Regex.builder.configure cfg).buildManyFromHir #[hir] = .ok m.regex
  fast : ∀ re, m.fastLineRegex = some re → ∃ (lits : Array ByteArray) (cfg : RegexAutomata.Config),
    cfg.utf8Empty = false ∧ cfg.matchKind = .leftmostFirst ∧ InnerSound hir lits ∧
    (∀ lit ∈ lits.toList, ∀ x ∈ lit.data.toList, m.nonMatchingBytes.contains x = false ∧
      ∀ lt, m.config.lineTerminator = some lt → x ≠ lt.asByte) ∧
    (Meta.Regex.builder.configure cfg).buildManyFromHir #[Hir.alternation (lits.map Hir.literal)] = .ok re
  lineTerm : ∀ lt, m.config.lineTerminator = some lt → ∀ (lm : LookMatcher) (hay : ByteArray) (hs s e : Nat),
    Matches lm hay hs hir s e → ∀ j, s ≤ j → j < e → hay[j]! ≠ lt.asByte
  nonMatching : ∀ (lm : LookMatcher) (hay : ByteArray) (hs s e : Nat), Matches lm hay hs hir s e →
    ∀ j, s ≤ j → j < e → m.nonMatchingBytes.contains hay[j]! = false
/-- `buildMany_built`'s content for one wrapped configured HIR `c'`: the regexes `toRegex` and `oneRegex` made, and the line terminator `c'` supports. -/
theorem built_aux (c' : ConfiguredHIR) (cfg0 : Config) (hwf : c'.hir.WF)
    (hbytes : ∀ lt, c'.lineTerminator = some lt → HirBytes (· ≠ lt.asByte) c'.hir)
    (re : Meta.Regex) (hre : c'.toRegex = .ok re) (fre : Option Meta.Regex)
    (hfre : (InnerLiterals.new c' re).oneRegex = .ok fre) :
    RegexMatcher.Built (RegexMatcher.mk { cfg0 with lineTerminator := c'.lineTerminator } re fre c'.nonMatchingBytes)
      c'.hir where
  wf := hwf
  regex := ConfiguredHIR.toRegex_spec c' re hre
  fast := by
    intro re' hre'
    have hre'' : fre = some re' := hre'
    subst hre''
    obtain ⟨lits, cfg, h0, h1, h2, h3, h4⟩ := InnerLiterals.oneRegex_spec c' re re' hwf hfre
    refine ⟨lits.map (·.bytes), cfg, ?_, ?_, ?_, ?_, ?_⟩
    · exact h1
    · exact h2
    · exact h3
    · intro lit hlit x hx
      simp only [Array.toList_map, List.mem_map] at hlit
      obtain ⟨l, hl, rfl⟩ := hlit
      refine ⟨Extractor.extractUntagged_bytes (fun x => (nonMatchingBytes c'.hir).contains x = false) c'.hir
        (nonMatchingBytes_hirBytes c'.hir hwf) lits h0 l hl x hx, ?_⟩
      intro lt hlt
      exact Extractor.extractUntagged_bytes (· ≠ lt.asByte) c'.hir (hbytes lt hlt) lits h0 l hl x hx
    · exact h4
  lineTerm := fun lt hlt lm hay hs s e hm j h1 h2 =>
    HirBytes.matches _ c'.hir (hbytes lt hlt) lm hay hs s e hm j h1 h2
  nonMatching := fun lm hay hs s e hm j h1 h2 => nonMatchingBytes_spec c'.hir hwf lm hay hs s e hm j h1 h2

/-- primary-spec (A3, A4): a matcher `buildMany` makes is `Built` from the HIR its configuration gives. -/
theorem RegexMatcherBuilder.buildMany_built (htr : TranslatesWF) (b : RegexMatcherBuilder) (patterns : Array String)
    (m : RegexMatcher) (hok : b.buildMany patterns = .ok m) :
    ∃ chir : ConfiguredHIR, b.config.buildMany patterns = .ok chir ∧
      m.Built (if chir.config.wholeLine then chir.intoWholeLine.hir
               else if chir.config.word then chir.intoWord.hir else chir.hir) := by
  unfold RegexMatcherBuilder.buildMany at hok
  simp only [bind, Except.bind, pure, Except.pure] at hok
  cases hc : b.config.buildMany patterns with
  | error e => rw [hc] at hok; cases hok
  | ok chir =>
    rw [hc] at hok
    have hnew : ConfiguredHIR.new b.config patterns = .ok chir := hc
    obtain ⟨hwf, _⟩ := ConfiguredHIR.new_wf htr _ _ chir hnew
    refine ⟨chir, rfl, ?_⟩
    dsimp only at hok
    by_cases hw : chir.config.wholeLine = true
    · simp only [hw, ite_true] at hok ⊢
      split at hok
      · cases hok
      · rename_i re hre
        split at hok
        · cases hok
        · rename_i fre hfre
          have hm := Except.ok.inj hok
          subst hm
          refine built_aux chir.intoWholeLine b.config (ConfiguredHIR.wrapped_wf chir hwf _ _) ?_ re hre fre hfre
          intro lt hlt
          exact ConfiguredHIR.wrapped_bytes _ chir hwf _ _
            (ConfiguredHIR.new_bytes htr _ _ chir hnew lt (lineTerminator_config chir.intoWholeLine lt hlt))
    · by_cases hd : chir.config.word = true
      · simp only [hw, hd, ite_true, Bool.false_eq_true, ite_false] at hok ⊢
        split at hok
        · cases hok
        · rename_i re hre
          split at hok
          · cases hok
          · rename_i fre hfre
            have hm := Except.ok.inj hok
            subst hm
            refine built_aux chir.intoWord b.config (ConfiguredHIR.wrapped_wf chir hwf _ _) ?_ re hre fre hfre
            intro lt hlt
            exact ConfiguredHIR.wrapped_bytes _ chir hwf _ _
              (ConfiguredHIR.new_bytes htr _ _ chir hnew lt (lineTerminator_config chir.intoWord lt hlt))
      · simp only [hw, hd, Bool.false_eq_true, ite_false] at hok ⊢
        split at hok
        · cases hok
        · rename_i re hre
          split at hok
          · cases hok
          · rename_i fre hfre
            have hm := Except.ok.inj hok
            subst hm
            refine built_aux chir b.config hwf ?_ re hre fre hfre
            intro lt hlt
            exact ConfiguredHIR.new_bytes htr _ _ chir hnew lt (lineTerminator_config chir lt hlt)

/-- info: 'Leangrep.GrepRegex.RegexMatcherBuilder.buildMany_built' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RegexMatcherBuilder.buildMany_built
/-- The caches the matcher's own searches make and leave (`Matcher` methods only). -/
inductive RegexMatcher.CacheOf (m : RegexMatcher) : RegexCache → Prop
  | create : RegexMatcher.CacheOf m (Matcher.newCache m)
  | findAt (hay : ByteArray) (pos : Nat) (hsz : hay.size < USize.size) (c : RegexCache) (h : RegexMatcher.CacheOf m c) :
      RegexMatcher.CacheOf m (Matcher.findAt m hay pos c).1
  | shortestMatchAt (hay : ByteArray) (pos : Nat) (hsz : hay.size < USize.size) (c : RegexCache) (h : RegexMatcher.CacheOf m c) :
      RegexMatcher.CacheOf m (Matcher.shortestMatchAt m hay pos c).1
  | capturesAt (hay : ByteArray) (pos : Nat) (hsz : hay.size < USize.size) (caps : RegexCaptures) (c : RegexCache)
      (h : RegexMatcher.CacheOf m c) : RegexMatcher.CacheOf m (Matcher.capturesAt m hay pos caps c).1
  | findWindow (hay : ByteArray) (start : Nat) (hsz : hay.size < USize.size) (c : RegexCache) (h : RegexMatcher.CacheOf m c) :
      RegexMatcher.CacheOf m (Matcher.findWindow m hay start c).1
  | findCandidateLineWindow (hay : ByteArray) (start : Nat) (hsz : hay.size < USize.size) (c : RegexCache)
        (h : RegexMatcher.CacheOf m c) :
      RegexMatcher.CacheOf m (Matcher.findCandidateLineWindow m hay start c).1
/-- The inputs the matcher builds are valid and unanchored. -/
theorem inputNew_ok (hay : ByteArray) (pos : Nat) (hsz : hay.size < USize.size) :
    ((Input.new hay).setRange pos).haystack.size < USize.size ∧ ((Input.new hay).setRange pos).anchored = .no := by
  unfold Input.setRange Input.setSpan
  split
  · exact ⟨hsz, rfl⟩
  · exact ⟨(by show 0 < USize.size; exact Nat.two_pow_pos _), rfl⟩

/-- info: 'Leangrep.GrepRegex.inputNew_ok' depends on axioms: [propext] -/
#guard_msgs in
#print axioms inputNew_ok

theorem window_ok (hay : ByteArray) (pos : Nat) (hsz : hay.size < USize.size) :
    ({ (Input.new hay).setRange pos with haystackStart := pos } : Input).haystack.size < USize.size ∧
    ({ (Input.new hay).setRange pos with haystackStart := pos } : Input).anchored = .no := by
  exact inputNew_ok hay pos hsz

/-- info: 'Leangrep.GrepRegex.window_ok' depends on axioms: [propext] -/
#guard_msgs in
#print axioms window_ok

/-- The history of a matcher's cache is a history of each regex's cache (PR-61): the main regex's, and the fast line regex's when
the matcher has one. -/
theorem RegexMatcher.CacheOf.bridge (m : RegexMatcher) (c : RegexCache) (h : m.CacheOf c) :
    Meta.Regex.CacheOf m.regex c.regex ∧
    ∀ re, m.fastLineRegex = some re → ∃ fc, c.fastLine = some fc ∧ Meta.Regex.CacheOf re fc := by
  obtain ⟨cfg, rg, fl, nm⟩ := m
  induction h with
  | create =>
    refine ⟨.create, fun re hre => ?_⟩
    simp only [] at hre
    show ∃ fc, fl.map (·.createCache) = some fc ∧ _
    rw [hre]
    exact ⟨_, rfl, .create⟩
  | findAt hay pos hsz c h ih =>
    obtain ⟨h1, h2⟩ := inputNew_ok hay pos hsz
    exact ⟨.search _ h1 _ ih.1 h2, ih.2⟩
  | shortestMatchAt hay pos hsz c h ih =>
    obtain ⟨h1, h2⟩ := inputNew_ok hay pos hsz
    exact ⟨.searchHalf _ h1 _ ih.1 h2, ih.2⟩
  | capturesAt hay pos hsz caps c h ih =>
    obtain ⟨h1, h2⟩ := inputNew_ok hay pos hsz
    exact ⟨.searchSlots _ h1 _ _ ih.1 h2, ih.2⟩
  | findWindow hay start hsz c h ih =>
    obtain ⟨h1, h2⟩ := window_ok hay start hsz
    exact ⟨.search _ h1 _ ih.1 h2, ih.2⟩
  | findCandidateLineWindow hay start hsz c h ih =>
    obtain ⟨h1, h2⟩ := window_ok hay start hsz
    cases fl with
    | none =>
      exact ⟨.searchHalf _ h1 _ ih.1 h2, fun re hre => by cases hre⟩
    | some re0 =>
      refine ⟨ih.1, fun re hre => ?_⟩
      have hre0 : re0 = re := Option.some.inj hre
      subst hre0
      obtain ⟨fc, hfc, hcc⟩ := ih.2 re0 rfl
      cases c with
      | mk cr cfl =>
        simp only [] at hfc
        subst hfc
        exact ⟨_, rfl, .searchHalf _ h1 _ hcc h2⟩

/-- info: 'Leangrep.GrepRegex.RegexMatcher.CacheOf.bridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RegexMatcher.CacheOf.bridge

/-- `hir` matches `[s, e)` of `hay` read from `pos` on (the window `hay[pos..]`). -/
def WindowMatch (hir : Hir) (hay : ByteArray) (pos s e : Nat) : Prop :=
  pos ≤ s ∧ e ≤ hay.size ∧ Matches ({} : LookMatcher) hay pos hir s e
theorem setRange_eq (hay : ByteArray) (pos : Nat) (hpos : pos ≤ hay.size) :
    (Input.new hay).setRange pos =
      { haystack := hay, span := ⟨pos, hay.size⟩, anchored := .no, earliest := false, haystackStart := 0 } := by
  unfold Input.setRange Input.setSpan
  split
  · rfl
  · rename_i hn
    exfalso; apply hn
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (Nat.le_refl _), decide_eq_true (by show pos ≤ hay.size + 1; omega)⟩

/-- info: 'Leangrep.GrepRegex.setRange_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms setRange_eq

theorem inputRange_valid (hay : ByteArray) (pos : Nat) (hpos : pos ≤ hay.size) (hsz : hay.size < USize.size) :
    ((Input.new hay).setRange pos).Valid ∧ ((Input.new hay).setRange pos).earliest = false := by
  rw [setRange_eq hay pos hpos]
  exact ⟨⟨by show hay.size ≤ hay.size; omega, by show 0 ≤ pos; omega, hsz⟩, rfl⟩

/-- info: 'Leangrep.GrepRegex.inputRange_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms inputRange_valid

theorem window_valid (hay : ByteArray) (pos : Nat) (hpos : pos ≤ hay.size) (hsz : hay.size < USize.size) :
    ({ (Input.new hay).setRange pos with haystackStart := pos } : Input).Valid ∧
    ({ (Input.new hay).setRange pos with haystackStart := pos } : Input).earliest = false := by
  rw [setRange_eq hay pos hpos]
  exact ⟨⟨by show hay.size ≤ hay.size; omega, by show pos ≤ pos; omega, hsz⟩, rfl⟩

/-- info: 'Leangrep.GrepRegex.window_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms window_valid

/-- `InputMatch` on the two inputs, for one HIR and the default look matcher. -/
theorem lm_newline : ({} : LookMatcher).setLineTerminator '\n'.toUInt8 = {} := by
  rfl

/-- info: 'Leangrep.GrepRegex.lm_newline' does not depend on any axioms -/
#guard_msgs in
#print axioms lm_newline

theorem inputMatch_range_iff (lm : LookMatcher) (hir : Hir) (hay : ByteArray) (pos : Nat) (hpos : pos ≤ hay.size)
    (pid s e : Nat) :
    Meta.InputMatch lm #[hir] ((Input.new hay).setRange pos) pid s e ↔
      pid = 0 ∧ pos ≤ s ∧ e ≤ hay.size ∧ Matches lm hay 0 hir s e := by
  rw [setRange_eq hay pos hpos]
  unfold Meta.InputMatch
  constructor
  · rintro ⟨hp, h1, h2, -, h4⟩
    have : pid = 0 := by simp at hp; omega
    subst this
    exact ⟨rfl, h1, h2, h4⟩
  · rintro ⟨rfl, h1, h2, h4⟩
    exact ⟨by simp, h1, h2, trivial, h4⟩

/-- info: 'Leangrep.GrepRegex.inputMatch_range_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms inputMatch_range_iff

theorem inputMatch_window_iff (lm : LookMatcher) (hir : Hir) (hay : ByteArray) (pos : Nat) (hpos : pos ≤ hay.size)
    (pid s e : Nat) :
    Meta.InputMatch lm #[hir] ({ (Input.new hay).setRange pos with haystackStart := pos } : Input) pid s e ↔
      pid = 0 ∧ pos ≤ s ∧ e ≤ hay.size ∧ Matches lm hay pos hir s e := by
  rw [setRange_eq hay pos hpos]
  unfold Meta.InputMatch
  constructor
  · rintro ⟨hp, h1, h2, -, h4⟩
    have : pid = 0 := by simp at hp; omega
    subst this
    exact ⟨rfl, h1, h2, h4⟩
  · rintro ⟨rfl, h1, h2, h4⟩
    exact ⟨by simp, h1, h2, trivial, h4⟩

/-- info: 'Leangrep.GrepRegex.inputMatch_window_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms inputMatch_window_iff

/-- An alternation of literals matches the occurrences of its literals. -/
theorem litAlt_spec (lits : Array ByteArray) :
    (Hir.alternation (lits.map Hir.literal)).WF ∧ ∀ (lm : LookMatcher) (hay : ByteArray) (hs s e : Nat),
      Matches lm hay hs (Hir.alternation (lits.map Hir.literal)) s e ↔
        ∃ lit ∈ lits.toList, BytesAt hay s lit.data.toList ∧ e = s + lit.size := by
  have hw : ∀ x ∈ (lits.map Hir.literal).toList, x.WF := by
    intro x hx
    rw [Array.toList_map, List.mem_map] at hx
    obtain ⟨l, -, rfl⟩ := hx
    exact (literal_spec l).1
  obtain ⟨hwf, hm⟩ := alternation_spec _ hw
  refine ⟨hwf, fun lm hay hs s e => ?_⟩
  rw [hm]
  constructor
  · rintro ⟨x, hx, hxm⟩
    rw [Array.toList_map, List.mem_map] at hx
    obtain ⟨l, hl, rfl⟩ := hx
    exact ⟨l, hl, ((literal_spec l).2 lm hay hs s e).1 hxm⟩
  · rintro ⟨l, hl, hb⟩
    refine ⟨Hir.literal l, ?_, ((literal_spec l).2 lm hay hs s e).2 hb⟩
    rw [Array.toList_map]
    exact List.mem_map_of_mem hl

/-- info: 'Leangrep.GrepRegex.litAlt_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms litAlt_spec

/-- The candidate branch's combinatorics: the leftmost occurrence `[s0, i)` of a literal, and a match that contains one
of them, leave no byte `b` in `[s, i)` when no match and no literal has `b`. -/
theorem candidate_core (hir : Hir) (lits : Array ByteArray) (hsound : InnerSound hir lits)
    (hay : ByteArray) (pos : Nat) (b : UInt8)
    (hlit : ∀ lit ∈ lits.toList, ∀ x ∈ lit.data.toList, x ≠ b)
    (hmatch : ∀ s e, WindowMatch hir hay pos s e → ∀ j, s ≤ j → j < e → hay[j]! ≠ b)
    (s0 : Nat) (lit0 : ByteArray) (hl0 : lit0 ∈ lits.toList) (hocc0 : BytesAt hay s0 lit0.data.toList)
    (hleft : ∀ lit ∈ lits.toList, ∀ s', pos ≤ s' → s' + lit.size ≤ hay.size →
      BytesAt hay s' lit.data.toList → s0 ≤ s') :
    ∀ s e, WindowMatch hir hay pos s e → s < s0 + lit0.size → ∀ j, s ≤ j → j < s0 + lit0.size → hay[j]! ≠ b := by
  intro s e hw hlt j hj1 hj2
  obtain ⟨h1, h2, h3⟩ := hw
  obtain ⟨lit, hl, k, hk1, hk2, hk3⟩ := hsound _ hay pos s e h3
  have hk0 : s0 ≤ k := hleft lit hl k (by omega) (by omega) hk3
  by_cases hje : j < e
  · exact hmatch s e ⟨h1, h2, h3⟩ j hj1 hje
  · have hs0j : s0 ≤ j := by omega
    have hlen : lit0.data.toList.length = lit0.size := rfl
    have hget := bytesAt_get hocc0 (j - s0) (by omega)
    have hjs : s0 + (j - s0) = j := by omega
    rw [hjs] at hget
    rw [hget]
    exact hlit lit0 hl0 _ (List.getElem_mem _)

/-- info: 'Leangrep.GrepRegex.candidate_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms candidate_core

/-- primary-spec (closing): the candidate-line search finds the first line with a match, or a candidate no matching line precedes. -/
theorem RegexMatcher.findCandidateLineWindow_spec (m : RegexMatcher) (hir : Hir) (hb : m.Built hir)
    (htw : Meta.TwoWayAgrees) (b : UInt8)
    (hlb : (∃ lt, m.config.lineTerminator = some lt ∧ lt.asByte = b) ∨ m.nonMatchingBytes.contains b = true)
    (hay : ByteArray) (pos : Nat) (hpos : pos ≤ hay.size) (hsz : hay.size < USize.size)
    (c : RegexCache) (hc : m.CacheOf c) :
    match (Matcher.findCandidateLineWindow m hay pos c).2 with
    | .ok none => ∀ s e, ¬ WindowMatch hir hay pos s e
    | .ok (some (.confirmed i)) => ∃ s, WindowMatch hir hay pos s i ∧ ∀ s' e', WindowMatch hir hay pos s' e' → s ≤ s'
    | .ok (some (.candidate i)) => pos ≤ i ∧ i ≤ hay.size ∧
        ∀ s e, WindowMatch hir hay pos s e → s < i → ∀ j, s ≤ j → j < i → hay[j]! ≠ b
    | .error _ => False := by
  obtain ⟨cfg, hu, hk, hlt, hbuild⟩ := hb.regex
  obtain ⟨hc1, hc2⟩ := RegexMatcher.CacheOf.bridge m c hc
  obtain ⟨hv, he⟩ := window_valid hay pos hpos hsz
  obtain ⟨_, hno⟩ := window_ok hay pos hsz
  have hfast := hb.fast
  have hlineTerm := hb.lineTerm
  have hnonMatching := hb.nonMatching
  have hwf := hb.wf
  obtain ⟨config, rg, fl, nm⟩ := m
  dsimp only at hc1 hc2 hlb hfast hlineTerm hnonMatching hbuild
  cases fl with
  | none =>
    have hspec := Meta.Regex.searchHalfWith_spec cfg #[hir] (by simpa using hwf) rg hbuild hu hk htw _ hv hno he c.regex hc1
    rw [hlt, lm_newline] at hspec
    have hrun : (Matcher.findCandidateLineWindow (⟨config, rg, none, nm⟩ : RegexMatcher) hay pos c).2 =
        .ok (((rg.searchHalfWith ({ (Input.new hay).setRange pos with haystackStart := pos } : Input)).run c.regex).1.map
          (fun x => Matcher.LineMatchKind.confirmed x.offset)) := by
      cases c; rfl
    rw [hrun]
    generalize ((rg.searchHalfWith ({ (Input.new hay).setRange pos with haystackStart := pos } : Input)).run c.regex).1 = r at hspec ⊢
    cases r with
    | none =>
      intro s e ⟨h1, h2, h3⟩
      exact hspec 0 s e ((inputMatch_window_iff _ _ hay pos hpos 0 s e).2 ⟨rfl, h1, h2, h3⟩)
    | some hm =>
      obtain ⟨s, hs, hmin⟩ := hspec
      obtain ⟨hp, h1, h2, h3⟩ := (inputMatch_window_iff _ _ hay pos hpos _ s hm.offset).1 hs
      refine ⟨s, ⟨h1, h2, h3⟩, fun s' e' ⟨a, b', c'⟩ => ?_⟩
      exact hmin 0 s' e' ((inputMatch_window_iff _ _ hay pos hpos 0 s' e').2 ⟨rfl, a, b', c'⟩)
  | some re =>
    obtain ⟨fc, hfc, hcc⟩ := hc2 re rfl
    obtain ⟨lits, cfg2, hu2, hk2, hsound, hbytes, hbuild2⟩ := hfast re rfl
    obtain ⟨hwfA, hmA⟩ := litAlt_spec lits
    have hspec := Meta.Regex.searchHalfWith_spec cfg2 #[Hir.alternation (lits.map Hir.literal)] (by simpa using hwfA) re hbuild2 hu2 hk2 htw
      _ hv hno he fc hcc
    have hrun : (Matcher.findCandidateLineWindow (⟨config, rg, some re, nm⟩ : RegexMatcher) hay pos c).2 =
        .ok (((re.searchHalfWith ({ (Input.new hay).setRange pos with haystackStart := pos } : Input)).run fc).1.map
          (fun x => Matcher.LineMatchKind.candidate x.offset)) := by
      cases c with
      | mk cr cfl =>
        simp only [] at hfc
        subst hfc
        rfl
    rw [hrun]
    generalize ((re.searchHalfWith ({ (Input.new hay).setRange pos with haystackStart := pos } : Input)).run fc).1 = r at hspec ⊢
    have hIM : ∀ (lm : LookMatcher) (pid s e : Nat), Meta.InputMatch lm #[Hir.alternation (lits.map Hir.literal)]
        ({ (Input.new hay).setRange pos with haystackStart := pos } : Input) pid s e ↔
        pid = 0 ∧ pos ≤ s ∧ e ≤ hay.size ∧ ∃ lit ∈ lits.toList, BytesAt hay s lit.data.toList ∧ e = s + lit.size := by
      intro lm pid s e
      rw [inputMatch_window_iff lm _ hay pos hpos pid s e, hmA]
    cases r with
    | none =>
      intro s e ⟨h1, h2, h3⟩
      obtain ⟨lit, hl, k, hk1, hk2, hk3⟩ := hsound _ hay pos s e h3
      exact hspec 0 k (k + lit.size) ((hIM _ 0 k _).2 ⟨rfl, by omega, by omega, lit, hl, hk3, rfl⟩)
    | some hm =>
      obtain ⟨s0, hs0, hmin⟩ := hspec
      obtain ⟨-, h1, h2, lit0, hl0, hocc0, hoff⟩ := (hIM _ _ s0 hm.offset).1 hs0
      have hsize : lit0.size ≥ 0 := Nat.zero_le _
      refine ⟨by omega, h2, ?_⟩
      have hlit : ∀ lit ∈ lits.toList, ∀ x ∈ lit.data.toList, x ≠ b := by
        intro lit hl x hx
        obtain ⟨hnm, hl2⟩ := hbytes lit hl x hx
        rcases hlb with ⟨lt, hlt', rfl⟩ | hnb
        · exact hl2 lt hlt'
        · rintro rfl; rw [hnm] at hnb; exact Bool.noConfusion hnb
      have hmatch : ∀ s e, WindowMatch hir hay pos s e → ∀ j, s ≤ j → j < e → hay[j]! ≠ b := by
        intro s e ⟨h1, h2, h3⟩ j hj1 hj2
        rcases hlb with ⟨lt, hlt', rfl⟩ | hnb
        · exact hlineTerm lt hlt' _ hay pos s e h3 j hj1 hj2
        · intro hjb; have := hnonMatching _ hay pos s e h3 j hj1 hj2; rw [hjb, hnb] at this; exact Bool.noConfusion this
      have hleft : ∀ lit ∈ lits.toList, ∀ s', pos ≤ s' → s' + lit.size ≤ hay.size →
          BytesAt hay s' lit.data.toList → s0 ≤ s' := fun lit hl s' a b' c' =>
        hmin 0 s' (s' + lit.size) ((hIM _ 0 s' _).2 ⟨rfl, a, b', lit, hl, c', rfl⟩)
      rw [hoff]
      exact candidate_core hir lits hsound hay pos b hlit hmatch s0 lit0 hl0 hocc0 hleft

/-- info: 'Leangrep.GrepRegex.RegexMatcher.findCandidateLineWindow_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms RegexMatcher.findCandidateLineWindow_spec

/-- primary-spec (closing): `shortestMatchAt`, which `isMatch` and `shortestMatch` call on a line, meets the HIR's specification. -/
theorem RegexMatcher.shortestMatchAt_spec (m : RegexMatcher) (hir : Hir) (hb : m.Built hir)
    (htw : Meta.TwoWayAgrees) (hay : ByteArray) (pos : Nat) (hpos : pos ≤ hay.size) (hsz : hay.size < USize.size)
    (c : RegexCache) (hc : m.CacheOf c) :
    match (Matcher.shortestMatchAt m hay pos c).2 with
    | .ok none => ∀ s e, pos ≤ s → e ≤ hay.size → ¬ Matches ({} : LookMatcher) hay 0 hir s e
    | .ok (some i) => ∃ s, pos ≤ s ∧ Matches ({} : LookMatcher) hay 0 hir s i ∧
        ∀ s' e', pos ≤ s' → e' ≤ hay.size → Matches ({} : LookMatcher) hay 0 hir s' e' → s ≤ s'
    | .error _ => False := by
  obtain ⟨cfg, hu, hk, hlt, hbuild⟩ := hb.regex
  have hc1 := (RegexMatcher.CacheOf.bridge m c hc).1
  obtain ⟨hv, he⟩ := inputRange_valid hay pos hpos hsz
  obtain ⟨_, hno⟩ := inputNew_ok hay pos hsz
  have hspec := Meta.Regex.searchHalfWith_spec cfg #[hir] (by simpa using hb.wf) m.regex hbuild hu hk htw _ hv hno he c.regex hc1
  rw [hlt, lm_newline] at hspec
  have hrun : (Matcher.shortestMatchAt m hay pos c).2 =
      .ok (((m.regex.searchHalfWith ((Input.new hay).setRange pos)).run c.regex).1.map (·.offset)) := by
    cases c; rfl
  rw [hrun]
  generalize ((m.regex.searchHalfWith ((Input.new hay).setRange pos)).run c.regex).1 = r at hspec ⊢
  cases r with
  | none =>
    intro s e h1 h2 hm
    exact hspec 0 s e ((inputMatch_range_iff _ _ hay pos hpos 0 s e).2 ⟨rfl, h1, h2, hm⟩)
  | some hm =>
    obtain ⟨s, hs, hmin⟩ := hspec
    obtain ⟨hp, h1, h2, h3⟩ := (inputMatch_range_iff _ _ hay pos hpos _ s hm.offset).1 hs
    refine ⟨s, h1, h3, fun s' e' a b c' => ?_⟩
    exact hmin 0 s' e' ((inputMatch_range_iff _ _ hay pos hpos 0 s' e').2 ⟨rfl, a, b, c'⟩)

/-- info: 'Leangrep.GrepRegex.RegexMatcher.shortestMatchAt_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RegexMatcher.shortestMatchAt_spec


end Leangrep.GrepRegex
