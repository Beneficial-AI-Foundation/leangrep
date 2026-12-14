import PROOF.LeangrepProofs.GrepRegex.Config
import PROOF.LeangrepProofs.GrepRegex.Literal

/-!
# What the matcher builds (PLAN.md P20.20b)

The Rust files are grep-regex `config.rs` (`ConfiguredHIR::new`, `into_whole_line`, `into_word`, `to_regex`) and `literal.rs`
(`InnerLiterals::new`, `one_regex`). These are the facts `RegexMatcher.Built` (`Matcher.lean`, P20.20a) needs about the HIR
and the regexes the matcher's builder makes: `ConfiguredHIR.new_wf` (the configured HIR is well formed, and `new` keeps its
configuration), `ConfiguredHIR.wrapped_wf` (`-x` and `-w` wrap it between two looks and stay well formed),
`ConfiguredHIR.toRegex_spec` (`toRegex` is `buildManyFromHir #[hir]` under a meta configuration with `utf8Empty = false`, the
default match kind and the default line terminator) and `InnerLiterals.oneRegex_spec` (`oneRegex` builds the alternation of
the extracted literals, and the extractor ran on the HIR: `Extractor.extractUntagged_sound`, P20.12).

`new_wf` follows `ConfiguredHIR.new_lineTerminator`'s unfolding (P20.9, `Config.lean`): the fixed-strings branch is
`Hir.alternation` of `Hir.literal`s (`alternation_spec`, `literal_spec`), and the other branch is `TranslatesWFOn` (A-88) for the
translator's HIR, with `Ban.check` returning it unchanged and `stripFromMatch_avoid`'s well-formedness conjunct for the
stripped one.
-/

namespace Leangrep.GrepRegex
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir Leangrep.RegexAutomata
open Leangrep.RegexAutomata.Util.Look (LookMatcher)

theorem fixed_wf (patterns : Array String) : (Hir.alternation (patterns.map (Hir.literal ·.toUTF8))).WF := by
  refine (alternation_spec _ ?_).1
  intro x hx
  simp only [Array.toList_map, List.mem_map] at hx
  obtain ⟨p, _, rfl⟩ := hx
  exact (literal_spec _).1

/-- The configured HIR is well formed, and `new` keeps the configuration. -/
theorem ConfiguredHIR.new_wf (config : Config) (patterns : Array String) (htr : TranslatesWFOn config patterns)
    (chir : ConfiguredHIR) (hok : ConfiguredHIR.new config patterns = .ok chir) :
    chir.hir.WF ∧ chir.config = config := by
  unfold ConfiguredHIR.new at hok
  split at hok
  · have hc := Except.ok.inj hok
    subst hc
    exact ⟨fixed_wf patterns, rfl⟩
  · simp only [bind, Except.bind, pure, Except.pure, Except.mapError] at hok
    split at hok
    · cases hok
    · rename_i ast hast
      have hpa := mapError_ok _ _ _ hast
      split at hok
      · cases hok
      · rename_i hir hhir
        have htra := mapError_ok _ _ _ hhir
        have hw := htr _ _ _ _ hpa htra
        split at hok
        · split at hok
          · cases hok
          · cases hl : config.lineTerminator with
            | none =>
              rw [hl] at hok
              dsimp only at hok
              have hc := Except.ok.inj hok
              subst hc
              exact ⟨hw, rfl⟩
            | some lt0 =>
              rw [hl] at hok
              dsimp only at hok
              split at hok
              · cases hok
              · rename_i v hv
                have hc := Except.ok.inj hok
                subst hc
                exact ⟨(stripFromMatch_avoid hir v hw _ hv).1, rfl⟩
        · cases hl : config.lineTerminator with
          | none =>
            rw [hl] at hok
            dsimp only at hok
            have hc := Except.ok.inj hok
            subst hc
            exact ⟨hw, rfl⟩
          | some lt0 =>
            rw [hl] at hok
            dsimp only at hok
            split at hok
            · cases hok
            · rename_i v hv
              have hc := Except.ok.inj hok
              subst hc
              exact ⟨(stripFromMatch_avoid hir v hw _ hv).1, rfl⟩

/-- info: 'Leangrep.GrepRegex.ConfiguredHIR.new_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ConfiguredHIR.new_wf

/-- primary-spec (A3): the configured HIR is well formed and keeps the configuration, and with a line terminator no
match of it contains the terminator: the union of `ConfiguredHIR.new_wf` and `ConfiguredHIR.new_lineTerminator`; that
the HIR means the patterns is assumed, and that it is well formed (`TranslatesWFOn`, A-88). -/
theorem ConfiguredHIR.new_spec (config : Config) (patterns : Array String) (htr : TranslatesWFOn config patterns)
    (chir : ConfiguredHIR) (hok : ConfiguredHIR.new config patterns = .ok chir) :
    chir.hir.WF ∧ chir.config = config ∧
      ∀ (lt : Matcher.LineTerminator), chir.lineTerminator = some lt → ∀ (lm : LookMatcher) (hay : ByteArray)
        (hs s e : Nat), Matches lm hay hs chir.hir s e → ∀ (j : Nat), s ≤ j → j < e →
        hay[j]! ≠ lt.asByte :=
  ⟨(ConfiguredHIR.new_wf config patterns htr chir hok).1, (ConfiguredHIR.new_wf config patterns htr chir hok).2,
    ConfiguredHIR.new_lineTerminator config patterns htr chir hok⟩

/-- info: 'Leangrep.GrepRegex.ConfiguredHIR.new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ConfiguredHIR.new_spec

/-- The wrapped HIR (`intoWholeLine`, `intoWord`) is well formed. -/
theorem ConfiguredHIR.wrapped_wf (chir : ConfiguredHIR) (hwf : chir.hir.WF) (a b : Look) :
    (Hir.concat #[Hir.look a, chir.hir, Hir.look b]).WF := by
  refine (concat_spec _ ?_).1
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact (look_spec a).1
  · exact hwf
  · exact (look_spec b).1

/-- info: 'Leangrep.GrepRegex.ConfiguredHIR.wrapped_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ConfiguredHIR.wrapped_wf

/-- primary-spec (grep-regex): `toRegex` builds the meta regex of the HIR with leftmost-first matching, `utf8Empty` off
and `\n` as the line terminator.
`toRegex` is `buildManyFromHir #[hir]` under the matcher's meta configuration. -/
theorem ConfiguredHIR.toRegex_spec (chir : ConfiguredHIR) (re : Meta.Regex) (hok : chir.toRegex = .ok re) :
    ∃ cfg : RegexAutomata.Config, cfg.utf8Empty = false ∧ cfg.matchKind = .leftmostFirst ∧
      cfg.lineTerminator = '\n'.toUInt8 ∧ (Meta.Regex.builder.configure cfg).buildManyFromHir #[chir.hir] = .ok re := by
  unfold ConfiguredHIR.toRegex at hok
  simp only [Except.mapError] at hok
  exact ⟨_, rfl, rfl, rfl, mapError_ok _ _ _ hok⟩

/-- info: 'Leangrep.GrepRegex.ConfiguredHIR.toRegex_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ConfiguredHIR.toRegex_spec

theorem new_literals (chir : ConfiguredHIR) (re0 : Meta.Regex) (lits : Array Hir.Literal.Literal)
    (h : (InnerLiterals.new chir re0).seq.literals = some lits) :
    (Extractor.new.extractUntagged chir.hir).literals = some lits := by
  unfold InnerLiterals.new at h
  split at h
  · simp [InnerLiterals.none, Literal.Seq.infinite] at h
  · split at h
    · simp [InnerLiterals.none, Literal.Seq.infinite] at h
    · split at h
      · simp [InnerLiterals.none, Literal.Seq.infinite] at h
      · exact h

/-- primary-spec (grep-regex): the inner-literal regex is built from an alternation of literals that occur inside every
match of the HIR.
`oneRegex` builds the alternation of the extracted literals; the extractor ran on the HIR (A4's `InnerSound`). -/
theorem InnerLiterals.oneRegex_spec (chir : ConfiguredHIR) (re0 re : Meta.Regex) (hwf : chir.hir.WF)
    (hok : (InnerLiterals.new chir re0).oneRegex = .ok (some re)) :
    ∃ (lits : Array Hir.Literal.Literal) (cfg : RegexAutomata.Config),
      (Extractor.new.extractUntagged chir.hir).literals = some lits ∧ cfg.utf8Empty = false ∧ cfg.matchKind = .leftmostFirst ∧
      InnerSound chir.hir (lits.map (·.bytes)) ∧
      (Meta.Regex.builder.configure cfg).buildManyFromHir #[Hir.alternation ((lits.map (·.bytes)).map Hir.literal)] = .ok re := by
  unfold InnerLiterals.oneRegex at hok
  simp only [bind, Except.bind, pure, Except.pure, Except.mapError] at hok
  split at hok
  · rename_i _ lits heq
    have hl := new_literals chir re0 lits heq
    by_cases hemp : lits.isEmpty = true
    · simp [hemp] at hok
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hok
      split at hok
      · cases hok
      · rename_i v hv
        have hv' := mapError_ok _ _ _ hv
        have hre := Except.ok.inj hok
        simp only [Option.some.injEq] at hre
        subst hre
        refine ⟨lits, ({ utf8Empty := false } : RegexAutomata.Config), hl, rfl, rfl, Extractor.extractUntagged_sound chir.hir hwf lits hl, ?_⟩
        rw [Array.map_map]
        exact hv'
  · cases hok

/-- info: 'Leangrep.GrepRegex.InnerLiterals.oneRegex_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms InnerLiterals.oneRegex_spec

end Leangrep.GrepRegex
