import PROOF.LeangrepProofs.GrepRegex.Strip
import CODE.Leangrep.GrepRegex.Config
import SPEC.LeangrepSpec.Defs.GrepRegex.Config

/-!
# Proofs about `Leangrep/GrepRegex/Config.lean` (PLAN.md P20.9)

The Rust file is `grep-regex/src/config.rs`. `ConfiguredHIR.new_lineTerminator` (A3): with a line terminator,
no match of the configured HIR contains it.

The fixed-strings path: `fixed_aux` reads `isFixedStrings`'s `true` (its `for` loop, `fixed_loop`) as "no
pattern has a terminator byte" (`hasLineTerminator`, `hasLT_false`), and `fixed_avoid` takes a match of the
alternation of literals (P20.7) to a match of one literal. The other path: `TranslatesWFOn` (A-88) makes the
translator's HIR well formed, `Ban.check` leaves it as it is, and `stripFromMatch_avoid` is
`stripFromMatchAscii_spec` (P20.8) once for a one-byte terminator, twice (`\r`, then `\n`, `asByte` of CRLF)
for CRLF. `mapError_ok` peels `Except.mapError` from the `do` block's binds.
-/

namespace Leangrep.GrepRegex
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir
open Leangrep.RegexAutomata.Util.Look (LookMatcher)

theorem fixed_loop (lt : Matcher.LineTerminator) (l : List String) :
    ((forIn (m := Id) l ((none : Option Bool), ()) fun p __s =>
                if p.any isMetaCharacter = true then (ForInStep.done (some false, ()))
                else
                  if hasLineTerminator lt p = true then (ForInStep.done (some false, ()))
                  else (ForInStep.yield (none, ()))).1 = none ∧ ∀ p ∈ l, hasLineTerminator lt p = false) ∨
    (forIn (m := Id) l ((none : Option Bool), ()) fun p __s =>
                if p.any isMetaCharacter = true then (ForInStep.done (some false, ()))
                else
                  if hasLineTerminator lt p = true then (ForInStep.done (some false, ()))
                  else (ForInStep.yield (none, ()))).1 = some false := by
  induction l with
  | nil => exact Or.inl ⟨rfl, by simp⟩
  | cons a l ih =>
    simp only [List.forIn_cons]
    by_cases h1 : a.any isMetaCharacter = true
    · simp [h1] <;> rfl
    · by_cases h2 : hasLineTerminator lt a = true
      · simp [h1, h2] <;> rfl
      · simp only [h1, h2]
        simp only [Bool.not_eq_true] at h2
        rcases ih with ⟨i1, i2⟩ | i
        · left
          refine ⟨i1, fun p hp => ?_⟩
          rcases List.mem_cons.1 hp with rfl | hp
          · simpa using h2
          · exact i2 p hp
        · right; exact i

theorem fixed_aux (config : Config) (patterns : Array String) (lt : Matcher.LineTerminator)
    (hlt : config.lineTerminator = some lt) (h : config.isFixedStrings patterns = true) :
    ∀ p ∈ patterns.toList, hasLineTerminator lt p = false := by
  unfold Config.isFixedStrings at h
  simp [hlt] at h
  split at h
  · simp at h
  · split at h
    · split at h
      · simp at h
      · rename_i _ _ hn
        intro p hp
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
        cases hb : hasLineTerminator lt patterns[i]
        · simpa using hb
        · exact absurd ⟨i, by simpa using hi, hb⟩ hn
    · simp only [Id.run, bind, Bind.bind, pure, Pure.pure] at h
      rw [← Array.forIn_toList] at h
      rcases fixed_loop lt patterns.toList with ⟨h1, h2⟩ | h1
      · exact h2
      · rw [h1] at h
        simp at h
theorem hasLT_false {lt : Matcher.LineTerminator} {p : String} (h : hasLineTerminator lt p = false) :
    ¬ p.toUTF8.toList.contains lt.asByte = true := by
  unfold hasLineTerminator at h
  cases hc : lt.isCrlf
  · rw [hc] at h; simpa using h
  · rw [hc] at h
    have hb : lt.asByte = '\n'.toUInt8 := by
      cases lt with
      | byte b => simp [Matcher.LineTerminator.isCrlf] at hc
      | crlf => rfl
    rw [hb]
    intro hcon
    simp only [ite_true] at h
    have := List.any_eq_false.1 h _ (List.contains_iff_mem.1 hcon)
    simp at this

theorem fixed_avoid (patterns : Array String) (lt : Matcher.LineTerminator)
    (hp : ∀ p ∈ patterns.toList, hasLineTerminator lt p = false) (lm : LookMatcher) (hay : ByteArray)
    (hs s e : Nat) (hm : Matches lm hay hs (Hir.alternation (patterns.map (Hir.literal ·.toUTF8))) s e)
    (j : Nat) (hj1 : s ≤ j) (hj2 : j < e) : hay[j]! ≠ lt.asByte := by
  have hwf : ∀ x ∈ (patterns.map (Hir.literal ·.toUTF8)).toList, x.WF := by
    intro x hx
    simp only [Array.toList_map, List.mem_map] at hx
    obtain ⟨p, _, rfl⟩ := hx
    exact (literal_spec _).1
  obtain ⟨x, hx, hmx⟩ := ((alternation_spec _ hwf).2 lm hay hs s e).1 hm
  simp only [Array.toList_map, List.mem_map] at hx
  obtain ⟨p, hpm, rfl⟩ := hx
  obtain ⟨hba, he⟩ := ((literal_spec p.toUTF8).2 lm hay hs s e).1 hmx
  have hk : j - s < p.toUTF8.data.toList.length := by
    rw [Array.length_toList]; change j - s < p.toUTF8.size; omega
  have := bytesAt_get hba (j - s) hk
  rw [show s + (j - s) = j by omega] at this
  rw [this]
  intro heq
  apply hasLT_false (hp p hpm)
  rw [toList_eq_data]
  exact List.contains_iff_mem.mpr (heq ▸ List.getElem_mem hk)

theorem stripFromMatch_avoid (h h' : Hir) (hwf : h.WF) (lt : Matcher.LineTerminator)
    (hok : stripFromMatch h lt = .ok h') :
    h'.WF ∧ ∀ (lm : LookMatcher) (hay : ByteArray) (hs s e : Nat),
      Matches lm hay hs h' s e → ∀ j, s ≤ j → j < e → hay[j]! ≠ lt.asByte := by
  unfold stripFromMatch at hok
  cases hc : lt.isCrlf
  · rw [hc] at hok
    obtain ⟨hw, hm⟩ := stripFromMatchAscii_spec h h' hwf _ hok
    exact ⟨hw, fun lm hay hs s e hme => ((hm lm hay hs s e).1 hme).2⟩
  · rw [hc] at hok
    simp only [ite_true] at hok
    cases h1 : stripFromMatchAscii h '\r'.toUInt8 with
    | error err => rw [h1] at hok; cases hok
    | ok h1' =>
      rw [h1] at hok
      have hb : lt.asByte = '\n'.toUInt8 := by
        cases lt with
        | byte b => simp [Matcher.LineTerminator.isCrlf] at hc
        | crlf => rfl
      obtain ⟨hw1, _⟩ := stripFromMatchAscii_spec h h1' hwf _ h1
      obtain ⟨hw, hm⟩ := stripFromMatchAscii_spec h1' h' hw1 _ hok
      rw [hb]
      exact ⟨hw, fun lm hay hs s e hme => ((hm lm hay hs s e).1 hme).2⟩

theorem lineTerminator_config (chir : ConfiguredHIR) (lt : Matcher.LineTerminator)
    (h : chir.lineTerminator = some lt) : chir.config.lineTerminator = some lt := by
  unfold ConfiguredHIR.lineTerminator at h
  split at h
  · cases h
  · exact h

theorem mapError_ok {ε ε' α : Type} (r : Except ε α) (f : ε → ε') (a : α)
    (h : (match r with | Except.error err => Except.error (f err) | Except.ok v => Except.ok v) = Except.ok a) :
    r = Except.ok a := by
  cases r with
  | error err => cases h
  | ok v => cases h; rfl

/-- With a line terminator, no match of the configured HIR contains it. Part of `ConfiguredHIR.new_spec` (A-71). -/
theorem ConfiguredHIR.new_lineTerminator (config : Config) (patterns : Array String) (htr : TranslatesWFOn config patterns)
    (chir : ConfiguredHIR) (hok : ConfiguredHIR.new config patterns = .ok chir) (lt : Matcher.LineTerminator)
    (hlt : chir.lineTerminator = some lt) (lm : LookMatcher) (hay : ByteArray) (hs s e : Nat)
    (hm : Matches lm hay hs chir.hir s e) (j : Nat) (hj1 : s ≤ j) (hj2 : j < e) :
    hay[j]! ≠ lt.asByte := by

  have hlt' := lineTerminator_config chir lt hlt
  unfold ConfiguredHIR.new at hok
  split at hok
  · have hc := Except.ok.inj hok
    subst hc
    exact fixed_avoid patterns lt (fixed_aux config patterns lt hlt' ‹_›) lm hay hs s e hm j hj1 hj2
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
              change config.lineTerminator = some lt at hlt'
              rw [hl] at hlt'
              cases hlt'
            | some lt0 =>
              rw [hl] at hok
              dsimp only at hok
              split at hok
              · cases hok
              · rename_i v hv
                have hc := Except.ok.inj hok
                subst hc
                change config.lineTerminator = some lt at hlt'
                rw [hl] at hlt'
                cases hlt'
                exact (stripFromMatch_avoid hir v hw _ hv).2 lm hay hs s e hm j hj1 hj2
        · cases hl : config.lineTerminator with
          | none =>
            rw [hl] at hok
            dsimp only at hok
            have hc := Except.ok.inj hok
            subst hc
            change config.lineTerminator = some lt at hlt'
            rw [hl] at hlt'
            cases hlt'
          | some lt0 =>
            rw [hl] at hok
            dsimp only at hok
            split at hok
            · cases hok
            · rename_i v hv
              have hc := Except.ok.inj hok
              subst hc
              change config.lineTerminator = some lt at hlt'
              rw [hl] at hlt'
              cases hlt'
              exact (stripFromMatch_avoid hir v hw _ hv).2 lm hay hs s e hm j hj1 hj2

/-- info: 'Leangrep.GrepRegex.ConfiguredHIR.new_lineTerminator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ConfiguredHIR.new_lineTerminator

end Leangrep.GrepRegex
