import PROOF.LeangrepProofs.GrepRegex.HirBytes
import PROOF.LeangrepProofs.GrepRegex.Literal

/-!
# The bytes of the extracted literals (PLAN.md P20.20c)

The Rust file is `grep-regex/src/literal.rs`. `Extractor.extractUntagged_bytes`: if every byte any leaf of the HIR can
consume satisfies `P` (`HirBytes P h`, P20.20b), so does every byte of every literal of the inner-literal extractor's
result. It is the byte clause of `RegexMatcher.Built.fast` (P20.20e); an extracted literal can be unreachable (`a\bb`
extracts `ab`), so this is about where the literals come from, not about matches.

`Sub old new`: each literal of `new` is a prefix of one of `old` (the converse of P20.10's `Refines`); `SeqSub s t`
says it of the literals of two sequences. It holds for `makeInexact`, `keepFirstBytes`, `dedup`, `minimize` and the
whole of `optimizeForPrefixByPreference` (`optimizeByPreference_sub`, by the proof of P20.10's
`optimizeByPreference_refines` with `SeqSub s` for `SeqRel Refines s`). `LitsP P l` and `SeqP P s`: every byte of
every literal satisfies `P`. A `Sub` result keeps it; `crossForward` (`crossLit`: concatenation), `union` and `push`
keep it from their arguments'. The extractor's induction is `HirBytes`'s (not `Hir.WF`'s): the class loops are
P20.12's `classBytes_spec` and `classUnicode_spec`, the three loops of `extractConcat`, `extractAlternation` and
`extractRepetition` run under `bind_forIn_inv` with `TSeq`'s `SeqP` as the invariant (no spans, no matches).
-/

namespace Leangrep.GrepRegex
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir Leangrep.RegexAutomata
open Leangrep.RegexAutomata.Util.Look (LookMatcher)
open Leangrep.RegexSyntax.Hir.Literal (Seq PreferenceTrie)

/-- Every byte of every literal of `l` satisfies `P`. -/
def LitsP (P : UInt8 → Prop) (l : Array Hir.Literal.Literal) : Prop :=
  ∀ x ∈ l.toList, ∀ b ∈ x.bytes.data.toList, P b

/-- Every byte of every literal of the (finite) sequence satisfies `P`. -/
def SeqP (P : UInt8 → Prop) (s : Seq) : Prop := ∀ l, s.literals = some l → LitsP P l

/-- Each literal of `new` is a prefix of one of `old`. -/
def Sub (old new : Array Hir.Literal.Literal) : Prop :=
  ∀ y ∈ new.toList, ∃ x ∈ old.toList, y.bytes.data.toList <+: x.bytes.data.toList

/-- `Sub` on the literals of two sequences: a finite `t` comes from a finite `s`. -/
def SeqSub (s t : Seq) : Prop := ∀ l', t.literals = some l' → ∃ l, s.literals = some l ∧ Sub l l'

theorem Sub.refl (a : Array Hir.Literal.Literal) : Sub a a :=
  fun y hy => ⟨y, hy, List.prefix_refl _⟩

theorem Sub.trans {a b c : Array Hir.Literal.Literal} (h1 : Sub a b) (h2 : Sub b c) : Sub a c := by
  intro z hz
  obtain ⟨y, hy, hp⟩ := h2 z hz
  obtain ⟨x, hx, hq⟩ := h1 y hy
  exact ⟨x, hx, hp.trans hq⟩

theorem SeqSub.refl (s : Seq) : SeqSub s s := fun l hl => ⟨l, hl, Sub.refl l⟩

theorem SeqSub.trans {s t u : Seq} (h1 : SeqSub s t) (h2 : SeqSub t u) : SeqSub s u := by
  intro l hl
  obtain ⟨l1, hl1, hs1⟩ := h2 l hl
  obtain ⟨l0, hl0, hs0⟩ := h1 l1 hl1
  exact ⟨l0, hl0, hs0.trans hs1⟩

theorem LitsP.sub {P : UInt8 → Prop} {old new : Array Hir.Literal.Literal} (h : LitsP P old) (hs : Sub old new) :
    LitsP P new := by
  intro y hy b hb
  obtain ⟨x, hx, hp⟩ := hs y hy
  exact h x hx b (hp.subset hb)

theorem SeqP.sub {P : UInt8 → Prop} {s t : Seq} (h : SeqP P s) (hs : SeqSub s t) : SeqP P t := by
  intro l' hl'
  obtain ⟨l, hl, hsl⟩ := hs l' hl'
  exact (h l hl).sub hsl

theorem SeqP.infinite (P : UInt8 → Prop) : SeqP P Seq.infinite := by
  intro l hl; simp [Seq.infinite] at hl

theorem SeqP.empty (P : UInt8 → Prop) : SeqP P Seq.empty := by
  intro l hl
  simp only [Seq.empty, Option.some.injEq] at hl
  subst hl
  intro x hx; simp at hx

theorem SeqP.singleton {P : UInt8 → Prop} (lit : Hir.Literal.Literal) (h : ∀ b ∈ lit.bytes.data.toList, P b) :
    SeqP P (Seq.singleton lit) := by
  intro l hl
  simp only [Seq.singleton, Option.some.injEq] at hl
  subst hl
  intro x hx
  have : x = lit := by simpa using hx
  subst this
  exact h

/-! ### The operations that only cut literals -/

theorem makeInexact_sub (s : Seq) : SeqSub s s.makeInexact := by
  intro l' hl'
  cases hs : s.literals with
  | none => simp [Seq.makeInexact, hs] at hl'
  | some l =>
    simp only [Seq.makeInexact, hs, Option.map_some, Option.some.injEq] at hl'
    subst hl'
    refine ⟨l, rfl, fun y hy => ?_⟩
    rw [Array.toList_map, List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, hx, List.prefix_refl _⟩

theorem keepFirstBytes_sub (s : Seq) (n : Nat) : SeqSub s (s.keepFirstBytes n) := by
  intro l' hl'
  cases hs : s.literals with
  | none => simp [Seq.keepFirstBytes, hs] at hl'
  | some l =>
    simp only [Seq.keepFirstBytes, hs, Option.map_some, Option.some.injEq] at hl'
    subst hl'
    refine ⟨l, rfl, fun y hy => ?_⟩
    rw [Array.toList_map, List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, hx, keepFirstBytes_prefix x n⟩

theorem dedup_sub (s : Seq) : SeqSub s s.dedup := by
  intro l' hl'
  cases hs : s.literals with
  | none => simp [Seq.dedup, hs] at hl'
  | some lits =>
    simp only [Seq.dedup, hs, Option.map_some, Option.some.injEq] at hl'
    have e : Array.foldl dedupStep #[] lits = l' := hl'
    rw [← Array.foldl_toList] at e
    refine ⟨lits, rfl, ?_⟩
    have := dedup_fold lits.toList [] #[] ⟨by simp, by simp⟩
    rw [e] at this
    intro y hy
    obtain ⟨x, hx, e1, _⟩ := (by simpa using this : DedupRel lits.toList l'.toList).2 y hy
    exact ⟨x, hx, e1 ▸ List.prefix_refl _⟩

theorem mem_modify {α : Type} (f : α → α) (l : List α) (i : Nat) {y : α} (h : y ∈ l.modify i f) :
    y ∈ l ∨ ∃ x ∈ l, y = f x := by
  induction l generalizing i with
  | nil => simp at h
  | cons a l ih =>
    cases i with
    | zero =>
      simp only [List.modify_zero_cons, List.mem_cons] at h
      rcases h with rfl | h
      · exact Or.inr ⟨a, by simp, rfl⟩
      · exact Or.inl (List.mem_cons_of_mem _ h)
    | succ i =>
      simp only [List.modify_succ_cons, List.mem_cons] at h
      rcases h with rfl | h
      · exact Or.inl (by simp)
      · rcases ih i h with h | ⟨x, hx, rfl⟩
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, rfl⟩

theorem modifyInexact_sub {old a : Array Hir.Literal.Literal} (h : Sub old a) (i : Nat) :
    Sub old (a.modify i Hir.Literal.Literal.makeInexact) := by
  intro y hy
  rw [Array.toList_modify] at hy
  rcases mem_modify _ _ _ hy with hy | ⟨x, hx, rfl⟩
  · exact h y hy
  · obtain ⟨z, hz, hp⟩ := h x hx
    exact ⟨z, hz, hp⟩

theorem modify_loop (lits : Array Hir.Literal.Literal) (l : List Nat) :
    ∀ a : Array Hir.Literal.Literal, Sub lits a →
      Sub lits (forIn (m := Id) l a (fun i r => pure (ForInStep.yield (r.modify i Hir.Literal.Literal.makeInexact)))) := by
  induction l with
  | nil => intro a h; exact h
  | cons i l ih =>
    intro a h
    rw [List.forIn_cons]
    exact ih _ (modifyInexact_sub h i)

theorem minimize_sub (lits : Array Hir.Literal.Literal) (k : Bool) : Sub lits (PreferenceTrie.minimize lits k) := by
  unfold PreferenceTrie.minimize
  dsimp only
  rw [← Array.forIn_toList]
  refine bind_forIn_inv2 (G := fun x => Sub lits (Id.run x)) lits.toList
    (fun pre (st : PreferenceTrie × Array Hir.Literal.Literal × Array Nat) =>
      ∀ y ∈ st.2.1.toList, y ∈ pre) (fun _ => False) _ _ ?_ ?_ ?_ ?_
  · intro y hy; simp at hy
  · intro pre lit rest st hfull hI
    rcases st with ⟨trie, kept, mi⟩
    simp only at hI
    rcases hins : trie.insert lit.asBytes with ⟨r, t⟩
    simp only []
    cases r with
    | ok a =>
      simp only []
      intro y hy
      rw [Array.toList_push, List.mem_append] at hy
      rcases hy with hy | hy
      · exact List.mem_append_left _ (hI y hy)
      · have : y = lit := by simpa using hy
        subst this
        simp
    | error i =>
      cases k <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;>
        exact fun y hy => List.mem_append_left _ (hI y hy)
  · intro st hst
    rcases hst with hf | hI
    · cases hf
    · rcases st with ⟨trie, kept, mi⟩
      simp only [] at hI
      simp only [Id.run_bind, Id.run_pure]
      rw [← Array.forIn_toList]
      exact modify_loop lits mi.toList kept (fun y hy => ⟨y, hI y hy, List.prefix_refl _⟩)

theorem minSeq_sub (x : Seq) : SeqSub x ⟨x.literals.map (PreferenceTrie.minimize · true)⟩ := by
  intro l' hl'
  cases hx : x.literals with
  | none => simp [hx] at hl'
  | some l =>
    simp only [hx, Option.map_some, Option.some.injEq] at hl'
    exact ⟨l, rfl, hl' ▸ minimize_sub l true⟩

theorem optimizeByPreference_sub (s : Seq) :
    SeqSub s (s.optimizeByPreference true) := by
  have QK : ∀ x n, SeqSub s x → SeqSub s (x.keepFirstBytes n) := fun x n hx =>
    SeqSub.trans hx (keepFirstBytes_sub x n)
  have QD : ∀ x, SeqSub s x → SeqSub s x.dedup := fun x hx => SeqSub.trans hx (dedup_sub x)
  have QM : ∀ x, SeqSub s x → SeqSub s ⟨x.literals.map (PreferenceTrie.minimize · true)⟩ :=
    fun x hx => SeqSub.trans hx (minSeq_sub x)
  have Qinf : SeqSub s Seq.infinite := fun l hl => by simp [Seq.infinite] at hl
  have Qself : SeqSub s s := SeqSub.refl s
  have QA := QM s Qself
  unfold Seq.optimizeByPreference
  simp only [↓reduceIte]
  generalize (⟨Option.map (fun x => PreferenceTrie.minimize x true) s.literals⟩ : Seq) = A at QA ⊢
  split
  · split
    · exact Qinf
    · generalize A.longestCommonPrefix = fx
      rcases fx with _ | fix
      · dsimp only
        apply bind_forIn_inv (Q := fun r => SeqSub s r)
        · exact QA
        · intro a b hb
          cases hl : b.len with
          | none => simp only []; exact hb
          | some len =>
            simp only []
            by_cases hle : len ≤ a.snd
            · simp only [hle, ↓reduceIte]; exact hb
            · simp only [hle, ↓reduceIte]; exact QM _ (QK _ _ hb)
        · intro r hr
          have hXs := QA
          generalize A = X at hXs ⊢
          repeat' split
          all_goals first
            | exact Qinf
            | exact hr
            | exact hXs
            | (have h := opt_exact ‹(if _ = true then some _ else none) = some _›
               subst h; exact hXs)
      · dsimp only
        split
        · exact QD _ (QK _ _ QA)
        · split
          · apply bind_forIn_inv (Q := fun r => SeqSub s r)
            · exact QD _ (QK _ _ QA)
            · intro a b hb
              cases hl : b.len with
              | none => simp only []; exact hb
              | some len =>
                simp only []
                by_cases hle : len ≤ a.snd
                · simp only [hle, ↓reduceIte]; exact hb
                · simp only [hle, ↓reduceIte]; exact QM _ (QK _ _ hb)
            · intro r hr
              have hXs := QD _ (QK _ fix.size QA)
              generalize (A.keepFirstBytes fix.size).dedup = X at hXs ⊢
              repeat' split
              all_goals first
                | exact Qinf
                | exact hr
                | exact hXs
                | (have h := opt_exact ‹(if _ = true then some _ else none) = some _›
                   subst h; exact hXs)
          · apply bind_forIn_inv (Q := fun r => SeqSub s r)
            · exact QA
            · intro a b hb
              cases hl : b.len with
              | none => simp only []; exact hb
              | some len =>
                simp only []
                by_cases hle : len ≤ a.snd
                · simp only [hle, ↓reduceIte]; exact hb
                · simp only [hle, ↓reduceIte]; exact QM _ (QK _ _ hb)
            · intro r hr
              have hXs := QA
              generalize A = X at hXs ⊢
              repeat' split
              all_goals first
                | exact Qinf
                | exact hr
                | exact hXs
                | (have h := opt_exact ‹(if _ = true then some _ else none) = some _›
                   subst h; exact hXs)
  · exact Qself

/-! ### The operations that build literals from others -/

theorem SeqP.makeInexact {P : UInt8 → Prop} {s : Seq} (h : SeqP P s) : SeqP P s.makeInexact :=
  h.sub (makeInexact_sub s)

theorem SeqP.keepFirstBytes {P : UInt8 → Prop} {s : Seq} (h : SeqP P s) (n : Nat) : SeqP P (s.keepFirstBytes n) :=
  h.sub (keepFirstBytes_sub s n)

theorem SeqP.dedup {P : UInt8 → Prop} {s : Seq} (h : SeqP P s) : SeqP P s.dedup :=
  h.sub (dedup_sub s)

theorem SeqP.optimize {P : UInt8 → Prop} {s : Seq} (h : SeqP P s) : SeqP P s.optimizeForPrefixByPreference :=
  h.sub (optimizeByPreference_sub s)

theorem SeqP.union {P : UInt8 → Prop} {s o : Seq} (h1 : SeqP P s) (h2 : SeqP P o) : SeqP P (s.union o) := by
  unfold Seq.union
  cases ho : o.literals with
  | none => simpa [Seq.infinite] using SeqP.infinite P
  | some l2 =>
    cases hs : s.literals with
    | none => simpa [ho, hs] using h1
    | some l1 =>
      refine SeqP.sub ?_ (dedup_sub _)
      intro l hl
      simp only [Option.some.injEq] at hl
      subst hl
      intro x hx b hb
      rw [Array.toList_append, List.mem_append] at hx
      rcases hx with hx | hx
      · exact h1 l1 hs x hx b hb
      · exact h2 l2 ho x hx b hb

theorem SeqP.push {P : UInt8 → Prop} {s : Seq} (h : SeqP P s) (lit : Hir.Literal.Literal)
    (hl : ∀ b ∈ lit.bytes.data.toList, P b) : SeqP P (s.push lit) := by
  unfold Seq.push
  cases hs : s.literals with
  | none => simpa [hs] using h
  | some l =>
    simp only
    split
    · simpa [hs] using h
    · intro l' hl'
      simp only [Option.some.injEq] at hl'
      subst hl'
      intro x hx
      rw [Array.toList_push, List.mem_append] at hx
      rcases hx with hx | hx
      · exact h l hs x hx
      · have : x = lit := by simpa using hx
        subst this
        exact hl

theorem SeqP.crossForward {P : UInt8 → Prop} {s o : Seq} (h1 : SeqP P s) (h2 : SeqP P o) :
    SeqP P (s.crossForward o) := by
  unfold Seq.crossForward Seq.crossPreamble
  cases ho : o.literals with
  | none =>
    simp only
    split
    · exact SeqP.infinite P
    · exact h1.makeInexact
  | some l2 =>
    cases hs : s.literals with
    | none => simpa [ho, hs] using h1
    | some l1 =>
      refine SeqP.sub ?_ (dedup_sub _)
      intro l hl
      simp only [Option.some.injEq] at hl
      subst hl
      intro x hx b hb
      rw [crossOut_toList, List.mem_flatMap] at hx
      obtain ⟨a, ha, hx⟩ := hx
      unfold crossList at hx
      split at hx
      · rw [List.mem_map] at hx
        obtain ⟨c, hc, rfl⟩ := hx
        rw [(crossLit_spec a c).1, List.mem_append] at hb
        rcases hb with hb | hb
        · exact h1 l1 hs a ha b hb
        · exact h2 l2 ho c hc b hb
      · have : x = a := by simpa using hx
        subst this
        exact h1 l1 hs x ha b hb

/-! ### The extractor's operations -/

theorem Extractor.enforceLiteralLen_bytes (self : Extractor) {P : UInt8 → Prop} {t : TSeq} (h : SeqP P t.seq) :
    SeqP P (self.enforceLiteralLen t).seq :=
  h.keepFirstBytes _

theorem Extractor.cross_bytes (self : Extractor) {P : UInt8 → Prop} {t1 t2 : TSeq} (h1 : SeqP P t1.seq)
    (h2 : SeqP P t2.seq) : SeqP P (self.cross t1 t2).seq := by
  by_cases hp : t2.prefix = true
  · obtain ⟨s2', hs2, he⟩ := self.cross_eq t1 t2 hp
    rw [he]
    have h3 : SeqP P s2' := by
      rcases hs2 with rfl | rfl
      · exact h2
      · exact SeqP.infinite P
    exact (h1.crossForward h3).keepFirstBytes _
  · have hp' : t2.prefix = false := by simpa using hp
    have e1 : self.cross t1 t2 = t1.choose t2 := by
      unfold Extractor.cross
      simp only [hp', Bool.not_false, ↓reduceIte]
    rw [e1]
    rcases TSeq.choose_cases t1 t2 with e | e <;> rw [e]
    · exact h1.makeInexact
    · exact h2.makeInexact

theorem Extractor.union_bytes (self : Extractor) {P : UInt8 → Prop} {t1 t2 : TSeq} (h1 : SeqP P t1.seq)
    (h2 : SeqP P t2.seq) : SeqP P (self.union t1 t2).seq := by
  unfold Extractor.union
  simp only [Id.run, pure]
  have k1 : SeqP P (t1.seq.keepFirstBytes 4).dedup := (h1.keepFirstBytes 4).dedup
  have k2 : SeqP P (t2.seq.keepFirstBytes 4).dedup := (h2.keepFirstBytes 4).dedup
  split
  · split
    · exact k1.union (SeqP.infinite P)
    · exact k1.union k2
  · exact h1.union h2

/-- A `forIn` loop in `Id` whose every step keeps the invariant (`done` or `yield`), then a continuation. -/
theorem bind_forIn_Q {α β γ : Type} (Q : β → Prop) (G : γ → Prop) (l : List α)
    (f : α → β → Id (ForInStep β)) (init : β) (h0 : Q init)
    (hf : ∀ a b, a ∈ l → Q b → match (f a b : ForInStep β) with | .done b' => Q b' | .yield b' => Q b')
    (k : β → Id γ) (hk : ∀ r, Q r → G (k r)) : G (bind (forIn (m := Id) l init f) k) :=
  bind_forIn_inv2 l (fun _ st => Q st) Q G f init h0
    (fun pre a rest st hfull hI => hf a st (by rw [hfull]; simp) hI) k
    (fun st h => hk st (h.elim id id))

/-! ### The classes -/

theorem Extractor.extractClassBytes_bytes (self : Extractor) {P : UInt8 → Prop} (cls : ClassBytes)
    (hc : ∀ b, cls.Has b → P b) : SeqP P (self.extractClassBytes cls).seq := by
  rcases self.classBytes_spec cls with h | ⟨s, hsp, he⟩
  · rw [h]; exact SeqP.infinite P
  · rw [he]
    obtain ⟨l, hl, h1, -⟩ := hsp
    refine SeqP.keepFirstBytes (s := s) ?_ _
    intro l' hl'
    rw [hl] at hl'
    cases hl'
    intro x hx b hb
    obtain ⟨-, c, hcb, hw⟩ := h1 x hx
    rw [hw] at hb
    simp only [List.mem_singleton] at hb
    subst hb
    exact hc _ hcb

theorem Extractor.extractClassUnicode_bytes (self : Extractor) {P : UInt8 → Prop} (cls : ClassUnicode)
    (hc : ∀ c, cls.Has c → ∀ x ∈ String.utf8EncodeChar c, P x) : SeqP P (self.extractClassUnicode cls).seq := by
  rcases self.classUnicode_spec cls with h | ⟨s, hsp, he⟩
  · rw [h]; exact SeqP.infinite P
  · rw [he]
    obtain ⟨l, hl, h1, -⟩ := hsp
    refine SeqP.keepFirstBytes (s := s) ?_ _
    intro l' hl'
    rw [hl] at hl'
    cases hl'
    intro x hx b hb
    obtain ⟨-, c, hcb, hw⟩ := h1 x hx
    rw [hw] at hb
    exact hc c hcb b hb

/-! ### Alternation, concatenation, repetition -/

theorem Extractor.extractAlternation_bytes (self : Extractor) {P : UInt8 → Prop} (hirs : Array Hir)
    (ih : ∀ x ∈ hirs.toList, SeqP P (self.extract x).seq) : SeqP P (self.extractAlternation hirs).seq := by
  rw [Extractor.extractAlternation.eq_def]
  simp only [Id.run, ← Array.forIn_toList]
  refine bind_forIn_Q (fun st : TSeq => SeqP P st.seq) (fun t : TSeq => SeqP P t.seq) hirs.toList _ _
    (SeqP.empty P) ?_ _ (fun r hr => hr)
  intro a st ha hst
  by_cases hin : (!st.seq.isFinite) = true
  · simp only [hin, ↓reduceIte]
    exact hst
  · simp only [hin, Bool.false_eq_true, ↓reduceIte]
    exact self.union_bytes hst (ih a ha)

theorem Extractor.extractConcat_bytes (self : Extractor) {P : UInt8 → Prop} (hirs : Array Hir)
    (ih : ∀ x ∈ hirs.toList, SeqP P (self.extract x).seq) : SeqP P (self.extractConcat hirs).seq := by
  have hs0 : SeqP P (TSeq.singleton (Hir.Literal.Literal.exact? ByteArray.empty)).seq :=
    SeqP.singleton _ (by simp [Hir.Literal.Literal.exact?])
  rw [Extractor.extractConcat.eq_def]
  simp only [Id.run, ← Array.forIn_toList]
  refine bind_forIn_Q
    (fun st : Option TSeq × TSeq × Option TSeq =>
      (∀ t, st.1 = some t → SeqP P t.seq) ∧ SeqP P st.2.1.seq ∧ ∀ p, st.2.2 = some p → SeqP P p.seq)
    (fun t : TSeq => SeqP P t.seq) hirs.toList _ _ ?_ ?_ _ ?_
  · exact ⟨fun t ht => (by cases ht), hs0, fun p hp => (by cases hp)⟩
  · intro a st ha hI
    obtain ⟨r, seq, prev⟩ := st
    obtain ⟨hr, hst, hpv⟩ := hI
    dsimp only at hr hst hpv ⊢
    by_cases hin : seq.seq.isInexact = true
    · simp only [hin, ↓reduceIte]
      by_cases hem : seq.seq.isEmpty = true
      · simp only [hem, ↓reduceIte]
        exact ⟨fun t ht => by simp only [Option.some.injEq] at ht; subst ht; exact hst, hst, hpv⟩
      · simp only [hem, Bool.false_eq_true, ↓reduceIte]
        by_cases hrg : seq.isReallyGood = true
        · simp only [hrg, ↓reduceIte]
          exact ⟨fun t ht => by simp only [Option.some.injEq] at ht; subst ht; exact hst, hst, hpv⟩
        · simp only [hrg, Bool.false_eq_true, ↓reduceIte]
          refine ⟨fun t ht => absurd ht (by simp), self.cross_bytes hs0 (ih a ha), ?_⟩
          intro p hp
          cases prev with
          | none =>
            simp only [Option.some.injEq] at hp
            subst hp
            exact hst
          | some q =>
            simp only [Option.some.injEq] at hp
            subst hp
            rcases TSeq.choose_cases q seq with e | e <;> rw [e]
            · exact (hpv q rfl).makeInexact
            · exact hst.makeInexact
    · simp only [hin, Bool.false_eq_true, ↓reduceIte]
      exact ⟨fun t ht => absurd ht (by simp), self.cross_bytes hst (ih a ha), hpv⟩
  · rintro ⟨r, seq, prev⟩ ⟨hr, hst, hpv⟩
    dsimp only at hr hst hpv ⊢
    cases r with
    | some t => exact hr t rfl
    | none =>
      dsimp only
      cases prev with
      | none => exact hst
      | some p =>
        dsimp only
        rcases TSeq.choose_cases p seq with e | e <;> rw [e]
        · exact (hpv p rfl).makeInexact
        · exact hst.makeInexact

theorem Extractor.extractRepetition_bytes (self : Extractor) {P : UInt8 → Prop} (rep : Repetition)
    (ih : SeqP P (self.extract rep.sub).seq) : SeqP P (self.extractRepetition rep).seq := by
  have hs0 : SeqP P (TSeq.singleton (Hir.Literal.Literal.exact? ByteArray.empty)).seq :=
    SeqP.singleton _ (by simp [Hir.Literal.Literal.exact?])
  rcases rep with ⟨mn, mx, gr, sub⟩
  rw [Extractor.extractRepetition.eq_def]
  simp only [Id.run]
  by_cases hmn : (mn == 0) = true
  · simp only [hmn, ↓reduceIte]
    have h1 : SeqP P (if (mx != some 1) = true then (self.extract sub).makeInexact else self.extract sub).seq := by
      by_cases hmx : (mx != some 1) = true
      · simp only [hmx, ↓reduceIte]; exact ih.makeInexact
      · simp only [hmx, Bool.false_eq_true, ↓reduceIte]; exact ih
    by_cases hgr : gr = true
    · simp only [hgr, ↓reduceIte]
      exact self.union_bytes h1 hs0
    · simp only [hgr, Bool.false_eq_true, ↓reduceIte]
      exact self.union_bytes hs0 h1
  · simp only [hmn, Bool.false_eq_true, ↓reduceIte]
    cases mx with
    | none => exact ih.makeInexact
    | some max =>
      rw [Std.Legacy.Range.forIn_eq_forIn_range']
      refine bind_forIn_Q (fun st : TSeq => SeqP P st.seq) (fun t : TSeq => SeqP P t.seq) _ _ _ hs0 ?_ _ ?_
      · intro a st ha hst
        by_cases hin : st.seq.isInexact = true
        · simp only [hin, ↓reduceIte]
          exact hst
        · simp only [hin, Bool.false_eq_true, ↓reduceIte]
          exact self.cross_bytes hst ih
      · intro st hst
        split
        · exact hst
        · exact hst.makeInexact

/-! ### The extractor -/

theorem Extractor.extract_bytes (self : Extractor) {P : UInt8 → Prop} {h : Hir} (hb : HirBytes P h) :
    SeqP P (self.extract h).seq := by
  have hs0 : SeqP P (TSeq.singleton (Hir.Literal.Literal.exact? ByteArray.empty)).seq :=
    SeqP.singleton _ (by simp [Hir.Literal.Literal.exact?])
  induction hb with
  | empty p => rw [Extractor.extract.eq_def]; exact hs0
  | look l p => rw [Extractor.extract.eq_def]; exact hs0
  | literal lit p hp =>
    rw [Extractor.extract.eq_def]
    exact self.enforceLiteralLen_bytes (SeqP.singleton _ hp)
  | classBytes cls p hc =>
    rw [Extractor.extract.eq_def]
    exact self.extractClassBytes_bytes cls hc
  | classUnicode cls p hc =>
    rw [Extractor.extract.eq_def]
    exact self.extractClassUnicode_bytes cls hc
  | repetition rep p _ ih =>
    rw [Extractor.extract.eq_def]
    exact self.extractRepetition_bytes rep ih
  | capture cap p _ ih =>
    rcases cap with ⟨ci, cn, csub⟩
    rw [Extractor.extract.eq_def]
    exact ih
  | concat subs p _ ih =>
    rw [Extractor.extract.eq_def]
    exact self.extractConcat_bytes subs ih
  | alternation subs p _ ih =>
    rw [Extractor.extract.eq_def]
    exact self.extractAlternation_bytes subs ih

/-- The extractor's literals only have bytes of the HIR's leaves. -/
theorem Extractor.extractUntagged_bytes (P : UInt8 → Prop) (h : Hir) (hb : HirBytes P h)
    (lits : Array Hir.Literal.Literal) (hl : (Extractor.new.extractUntagged h).literals = some lits) :
    ∀ lit ∈ lits.toList, ∀ x ∈ lit.bytes.data.toList, P x := by
  have h1 : SeqP P (Extractor.new.extract h).seq := Extractor.new.extract_bytes hb
  unfold Extractor.extractUntagged at hl
  dsimp only at hl
  split at hl
  · intro lit hlit x hx
    have := (SeqP.optimize h1) lits hl
    exact this lit hlit x hx
  · simp [Seq.infinite] at hl


/-- info: 'Leangrep.GrepRegex.Extractor.extractUntagged_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Extractor.extractUntagged_bytes

end Leangrep.GrepRegex
