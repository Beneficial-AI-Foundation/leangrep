import PROOF.LeangrepProofs.GrepRegex.Build
import PROOF.LeangrepProofs.GrepRegex.HirBytesCtor
import PROOF.LeangrepProofs.GrepRegex.NonMatching
import PROOF.LeangrepProofs.GrepRegex.Strip
import PROOF.LeangrepProofs.GrepRegex.Config

/-!
# Where `HirBytes` comes from (PLAN.md P20.20d2)

The facts `Built.fast`'s byte clause needs about where the extracted literals come from (`RegexMatcher.Built`,
`Matcher.lean`, P20.20a; grep-regex `non_matching.rs`, `strip.rs`, `config.rs`). `HirBytes P h` (P20.20b) says every byte a
leaf of `h` can consume satisfies `P`.

`nonMatchingBytes_hirBytes`: `rmb_bytes` shows the HIR's leaf bytes are removed from any starting set, by induction on `WF`
as `rmb_spec` (P20.5): a leaf's own bytes by `foldl_hit` and `Utf8.byte_covered`, the siblings of a concatenation or an
alternation by `rmb_mono`, the predicate widened by `HirBytes.mono`. `stripFromMatchAscii_bytes`: `strip_bytes_aux`, induction
as `strip_aux` (P20.8): a kept literal does not contain the byte (the `if`), a class lost it (`has_diffB`, `has_diffU`;
`enc_ne_byte`, from `enc_ascii` and `enc_big`), and a rebuilt HIR keeps the property by the smart constructors of P20.20d1
(`hirBytes_concat`, `hirBytes_alternation`, `hirBytes_class`, `hirBytes_repetition`), the stripped sub-terms being well formed
(`strip_aux`, `f2_all`). `ConfiguredHIR.new_bytes` follows `ConfiguredHIR.new_lineTerminator`'s unfolding (P20.9): the
fixed-strings alternation of literals has no terminator byte (`fixed_aux`, `hasLT_false`: `fixed_bytes`), the other branch is
`stripFromMatch_bytes` (for CRLF only the second strip, of `\n`, which is `asByte`, is needed). `wrapped_bytes`: the two looks
consume nothing (`HirBytes.look`).

No lean-regex file is followed (PLAN.md Phase 20 rule 3: a module that follows none cites none).
-/

namespace Leangrep.GrepRegex
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir Leangrep.RegexAutomata
open Leangrep.RegexAutomata.Util.Look (LookMatcher)

/-- `HirBytes` is monotone in the predicate. -/
theorem HirBytes.mono {P Q : UInt8 → Prop} (hPQ : ∀ b, P b → Q b) {h : Hir} (hb : HirBytes P h) :
    HirBytes Q h := by
  induction hb with
  | empty p => exact .empty p
  | look l p => exact .look l p
  | literal lit p hp => exact .literal lit p (fun x hx => hPQ x (hp x hx))
  | classBytes cls p hp => exact .classBytes cls p (fun b hb => hPQ b (hp b hb))
  | classUnicode cls p hp => exact .classUnicode cls p (fun c hc x hx => hPQ x (hp c hc x hx))
  | repetition rep p _ ih => exact .repetition rep p ih
  | capture cap p _ ih => exact .capture cap p ih
  | concat subs p _ ih => exact .concat subs p ih
  | alternation subs p _ ih => exact .alternation subs p ih

/-- Every leaf byte is removed from any starting set (`rmb_spec`'s leaf lemmas of P20.5, at the leaf's own bytes). -/
theorem rmb_bytes (h : Hir) (hwf : h.WF) :
    HirBytes (fun b => ∀ set : Leangrep.Matcher.ByteSet, (removeMatchingBytes h set).contains b = false) h := by
  induction hwf with
  | empty => exact .empty _
  | look l => exact .look _ _
  | literal lit =>
    refine .literal lit _ (fun x hx set => ?_)
    rw [rmb_literal, bytearray_foldl_eq]
    exact foldl_hit _ _ _ _ hx (fun x _ s hs => contains_remove_mono s x _ hs)
      (fun s => contains_remove_self s _) set
  | classBytes cls _ =>
    refine .classBytes cls _ (fun b ⟨r, hr, hr1, hr2⟩ set => ?_)
    rw [rmb_classBytes]
    exact foldl_arr_hit (α := ClassBytesRange) b (fun set r => set.removeAll r.start r.end) cls.ranges r hr
      (fun r' _ s' hs' => removeAll_mono s' r'.start r'.end b hs')
      (fun s' => removeAll_hit s' r.start r.end b hr1 hr2) set
  | classUnicode cls _ =>
    refine .classUnicode cls _ (fun c ⟨r, hr, hr1, hr2⟩ bb hbb set => ?_)
    obtain ⟨sq, hsq, rg, hrg, hg1, hg2⟩ := Utf8.byte_covered r.start r.end c hr1 hr2 bb hbb
    rw [rmb_classUnicode]
    refine foldl_arr_hit (α := ClassUnicodeRange) bb _ cls.ranges r hr ?_ ?_ set
    · intro r' _ s' hs'
      refine foldl_arr_mono _ _ _ ?_ s' hs'
      intro q _ s'' hs''
      exact foldl_arr_mono _ _ _ (fun r'' _ s3 hs3 => removeAll_mono s3 _ _ _ hs3) s'' hs''
    · intro s'
      show (Array.foldl _ s' (Utf8.Utf8Sequences.new r.start r.end).toArrayFast).contains _ = false
      rw [Utf8.toArrayFast_eq]
      refine foldl_arr_hit _ _ _ sq hsq ?_ ?_ s'
      · intro q _ s'' hs''
        exact foldl_arr_mono _ _ _ (fun r'' _ s3 hs3 => removeAll_mono s3 _ _ _ hs3) s'' hs''
      · intro s''
        exact foldl_arr_hit (α := Utf8.Utf8Range) bb (fun set br => set.removeAll br.start br.end) sq.asSlice rg hrg
          (fun r'' _ s3 hs3 => removeAll_mono s3 r''.start r''.end bb hs3)
          (fun s3 => removeAll_hit s3 rg.start rg.end bb hg1 hg2) s''
  | repetition rep _ _ ih =>
    refine .repetition rep _ (HirBytes.mono (fun b hb set => ?_) ih)
    rw [rmb_repetition]; exact hb set
  | capture cap _ ih =>
    refine .capture cap _ (HirBytes.mono (fun b hb set => ?_) ih)
    rw [rmb_capture]; exact hb set
  | concat subs hsubs ih =>
    refine .concat subs _ (fun x hx => HirBytes.mono (fun b hb set => ?_) (ih x hx))
    rw [rmb_concat]
    exact foldl_arr_hit b _ subs x hx (fun y hy s hs => rmb_mono b y (hsubs y hy) s hs) (fun s => hb s) set
  | alternation subs hsubs ih =>
    refine .alternation subs _ (fun x hx => HirBytes.mono (fun b hb set => ?_) (ih x hx))
    rw [rmb_alternation]
    exact foldl_arr_hit b _ subs x hx (fun y hy s hs => rmb_mono b y (hsubs y hy) s hs) (fun s => hb s) set

/-- `nonMatchingBytes` removes every byte a leaf can consume (P20.5's `rmb_spec`, leaf by leaf). -/
theorem nonMatchingBytes_hirBytes (h : Hir) (hwf : h.WF) :
    HirBytes (fun x => (nonMatchingBytes h).contains x = false) h := by
  exact HirBytes.mono (fun b hb => hb Leangrep.Matcher.ByteSet.full) (rmb_bytes h hwf)

/-- info: 'Leangrep.GrepRegex.nonMatchingBytes_hirBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nonMatchingBytes_hirBytes
theorem f2_all {P : Hir → Hir → Prop} (Q : Hir → Prop) (hPQ : ∀ x c, P x c → Q c) {L L' : List Hir}
    (h : F2 P L L') : ∀ c ∈ L', Q c := by
  induction h with
  | nil => simp
  | @cons x c xs cs hc _ ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hPQ _ _ hc
    · exact ih y hy

/-- A byte of 128 or more is no ASCII scalar's encoding; an ASCII scalar's encoding is its one byte. -/
theorem enc_ne_byte (c ch : Char) (byte : UInt8) (hb : byte.toNat < 128) (hch : ch.toNat = byte.toNat)
    (hne : c ≠ ch) : ∀ x ∈ String.utf8EncodeChar c, x ≠ byte := by
  intro x hx heq
  by_cases hc : c.toNat ≤ 127
  · rw [enc_ascii c hc] at hx
    have hx' : x = c.toNat.toUInt8 := by simpa using hx
    rw [hx'] at heq
    have := (toUInt8_eq_iff _ (by omega) byte).1 heq
    apply hne
    exact Char.ext (UInt32.toNat_inj.mp (by
      have h1 : c.val.toNat = c.toNat := rfl
      have h2 : ch.val.toNat = ch.toNat := rfl
      omega))
  · have := enc_big c (by omega) x hx
    rw [heq] at this
    omega

theorem strip_bytes_aux (byte : UInt8) (h : Hir) (hwf : h.WF) :
    ∀ h', stripFromMatchAscii h byte = .ok h' → HirBytes (· ≠ byte) h' := by
  induction hwf with
  | empty =>
    intro h' hok
    have hb := strip_lt _ _ _ hok
    rw [strip_empty byte hb] at hok
    have he : Hir.empty = h' := by injection hok
    subst he
    exact hirBytes_empty _
  | literal lit =>
    intro h' hok
    have hb := strip_lt _ _ _ hok
    rw [strip_literal byte hb] at hok
    split at hok
    · cases hok
    · rename_i hn
      have he : Hir.literal lit.bytes = h' := by injection hok
      subst he
      refine hirBytes_literal _ _ (fun x hx heq => hn ?_)
      rw [toList_eq_data]
      exact List.contains_iff_mem.mpr (heq ▸ hx)
  | classBytes cls hcan =>
    intro h' hok
    have hb := strip_lt _ _ _ hok
    rw [strip_bytes byte hb] at hok
    split at hok
    · rename_i he
      have he' : Hir.class (.bytes cls) = h' := by injection hok
      subst he'
      exact hirBytes_class _ (.bytes cls) hcan (fun b hh => absurd hh (not_hasB_of_empty he b))
    · split at hok
      · cases hok
      · have he' : Hir.class (.bytes (cls.difference (ClassBytes.new #[ClassBytesRange.new byte byte]))) = h' := by
          injection hok
        subst he'
        have hcan' : CanonB (cls.difference (ClassBytes.new #[ClassBytesRange.new byte byte])).ranges :=
          canonB_difference cls.set _ hcan (canon_oneB byte)
        exact hirBytes_class _ (.bytes _) hcan' (fun b hh => ((has_diffB cls hcan byte b).mp hh).2)
  | classUnicode cls hcan =>
    intro h' hok
    have hb := strip_lt _ _ _ hok
    rw [strip_unicode byte hb] at hok
    have hch : (Char.ofNat byte.toNat).toNat = byte.toNat := char_ascii_ofNat _ (by omega)
    split at hok
    · rename_i he
      have he' : Hir.class (.unicode cls) = h' := by injection hok
      subst he'
      exact hirBytes_class _ (.unicode cls) hcan (fun c hh => absurd hh (not_hasU_of_empty he c))
    · split at hok
      · cases hok
      · have he' : Hir.class (.unicode (cls.difference (ClassUnicode.new
            #[ClassUnicodeRange.new (Char.ofNat byte.toNat) (Char.ofNat byte.toNat)]))) = h' := by
          injection hok
        subst he'
        have hcan' : CanonU (cls.difference (ClassUnicode.new
            #[ClassUnicodeRange.new (Char.ofNat byte.toNat) (Char.ofNat byte.toNat)])).ranges :=
          canonU_difference cls.set _ hcan (canon_oneU _)
        exact hirBytes_class _ (.unicode _) hcan' (fun c hh =>
          enc_ne_byte c _ byte hb hch ((has_diffU cls hcan _ c).mp hh).2)
  | look l =>
    intro h' hok
    have hb := strip_lt _ _ _ hok
    rw [strip_look byte hb] at hok
    have he : Hir.look l = h' := by injection hok
    subst he
    exact HirBytes.look _ _
  | repetition rep hm hsub ih =>
    intro h' hok
    have hb := strip_lt _ _ _ hok
    rw [strip_rep byte hb] at hok
    cases hs : stripFromMatchAscii rep.sub byte with
    | error e => rw [hs] at hok; cases hok
    | ok sub' =>
      rw [hs] at hok
      have he : Hir.repetition { rep with sub := sub' } = h' := by injection hok
      subst he
      exact hirBytes_repetition _ _ (ih sub' hs)
  | capture cap hsub ih =>
    intro h' hok
    have hb := strip_lt _ _ _ hok
    rw [strip_capture byte hb] at hok
    cases hs : stripFromMatchAscii cap.sub byte with
    | error e => rw [hs] at hok; cases hok
    | ok sub' =>
      rw [hs] at hok
      have he : Hir.capture { cap with sub := sub' } = h' := by injection hok
      subst he
      exact HirBytes.capture _ _ (ih sub' hs)
  | concat subs hsubs ih =>
    intro h' hok
    have hb := strip_lt _ _ _ hok
    rw [strip_concat byte hb] at hok
    cases hs : subs.mapM (stripFromMatchAscii · byte) with
    | error e => rw [hs] at hok; cases hok
    | ok subs' =>
      rw [hs] at hok
      have he : Hir.concat subs' = h' := by injection hok
      subst he
      have hf := array_mapM_ok (stripFromMatchAscii · byte) (fun x c => c.WF ∧ HirBytes (· ≠ byte) c) subs
        (fun x hx c hc => ⟨(strip_aux byte x (hsubs x hx) c hc).1, ih x hx c hc⟩) subs' hs
      exact hirBytes_concat _ subs' (f2_all (·.WF) (fun _ _ h => h.1) hf)
        (f2_all (HirBytes (· ≠ byte)) (fun _ _ h => h.2) hf)
  | alternation subs hsubs ih =>
    intro h' hok
    have hb := strip_lt _ _ _ hok
    rw [strip_alternation byte hb] at hok
    cases hs : subs.mapM (stripFromMatchAscii · byte) with
    | error e => rw [hs] at hok; cases hok
    | ok subs' =>
      rw [hs] at hok
      have he : Hir.alternation subs' = h' := by injection hok
      subst he
      have hf := array_mapM_ok (stripFromMatchAscii · byte) (fun x c => c.WF ∧ HirBytes (· ≠ byte) c) subs
        (fun x hx c hc => ⟨(strip_aux byte x (hsubs x hx) c hc).1, ih x hx c hc⟩) subs' hs
      exact hirBytes_alternation _ subs' (f2_all (·.WF) (fun _ _ h => h.1) hf)
        (f2_all (HirBytes (· ≠ byte)) (fun _ _ h => h.2) hf)

/-- A stripped HIR has no leaf that can consume the byte; the configured HIR no leaf with the line terminator. -/
theorem stripFromMatchAscii_bytes (h h' : Hir) (hwf : h.WF) (byte : UInt8)
    (hok : stripFromMatchAscii h byte = .ok h') : HirBytes (· ≠ byte) h' := by
  exact strip_bytes_aux byte h hwf h' hok

/-- info: 'Leangrep.GrepRegex.stripFromMatchAscii_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms stripFromMatchAscii_bytes

theorem fixed_bytes (patterns : Array String) (lt : Matcher.LineTerminator)
    (hp : ∀ p ∈ patterns.toList, hasLineTerminator lt p = false) :
    HirBytes (· ≠ lt.asByte) (Hir.alternation (patterns.map (Hir.literal ·.toUTF8))) := by
  have hwf : ∀ x ∈ (patterns.map (Hir.literal ·.toUTF8)).toList, x.WF := by
    intro x hx
    simp only [Array.toList_map, List.mem_map] at hx
    obtain ⟨p, _, rfl⟩ := hx
    exact (literal_spec _).1
  refine hirBytes_alternation _ _ hwf (fun x hx => ?_)
  simp only [Array.toList_map, List.mem_map] at hx
  obtain ⟨p, hpm, rfl⟩ := hx
  refine hirBytes_literal _ _ (fun y hy heq => hasLT_false (hp p hpm) ?_)
  rw [toList_eq_data]
  exact List.contains_iff_mem.mpr (heq ▸ hy)

theorem stripFromMatch_bytes (h h' : Hir) (hwf : h.WF) (lt : Matcher.LineTerminator)
    (hok : stripFromMatch h lt = .ok h') : HirBytes (· ≠ lt.asByte) h' := by
  unfold stripFromMatch at hok
  cases hc : lt.isCrlf
  · rw [hc] at hok
    exact stripFromMatchAscii_bytes h h' hwf _ hok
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
      rw [hb]
      exact stripFromMatchAscii_bytes h1' h' hw1 _ hok

theorem ConfiguredHIR.new_bytes (config : Config) (patterns : Array String) (htr : TranslatesWFOn config patterns)
    (chir : ConfiguredHIR) (hok : ConfiguredHIR.new config patterns = .ok chir) (lt : Matcher.LineTerminator)
    (hlt : chir.config.lineTerminator = some lt) : HirBytes (· ≠ lt.asByte) chir.hir := by
  have hlt' := hlt
  unfold ConfiguredHIR.new at hok
  split at hok
  · have hc := Except.ok.inj hok
    subst hc
    exact fixed_bytes patterns lt (fixed_aux config patterns lt hlt' ‹_›)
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
                exact stripFromMatch_bytes hir v hw _ hv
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
              exact stripFromMatch_bytes hir v hw _ hv

/-- info: 'Leangrep.GrepRegex.ConfiguredHIR.new_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ConfiguredHIR.new_bytes

/-- The wrapper keeps `HirBytes` (the looks consume nothing). -/
theorem ConfiguredHIR.wrapped_bytes (P : UInt8 → Prop) (chir : ConfiguredHIR) (hwf : chir.hir.WF) (a b : Look)
    (h : HirBytes P chir.hir) :
    HirBytes P (Hir.concat #[Hir.look a, chir.hir, Hir.look b]) := by
  refine hirBytes_concat P _ ?_ ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact (look_spec a).1
    · exact hwf
    · exact (look_spec b).1
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact HirBytes.look _ _
    · exact h
    · exact HirBytes.look _ _

/-- info: 'Leangrep.GrepRegex.ConfiguredHIR.wrapped_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ConfiguredHIR.wrapped_bytes

end Leangrep.GrepRegex
