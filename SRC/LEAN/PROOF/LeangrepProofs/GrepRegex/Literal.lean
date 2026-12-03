import PROOF.LeangrepProofs.RegexSyntax.Hir.Literal
import CODE.Leangrep.GrepRegex.Literal

/-!
# Proofs about `Leangrep/GrepRegex/Literal.lean` (PLAN.md P20.12)

The Rust file is `grep-regex/src/literal.rs`. `Extractor.extractUntagged_sound` (A4): every literal of the
inner-literal extractor's result occurs inside every match of a well-formed HIR (`InnerSound`).

grep-regex's `Extractor` is its own copy of regex-syntax's, with a `prefix` tag on a sequence (`TSeq`), so
P20.11's lemmas are used for `Seq` only (`crossForward_covers`, `union_covers`, `keepFirstBytes_keeps`,
`makeInexact_covers`, `optimizeForPrefixByPreference_refines`, ...), and the extractor's induction is redone.
`Occ hay lits s e`: one of the literals occurs inside the span `[s, e]`; `Cont` and `SeqCont` say it of every
span of a relation. `Inv hay t R` for a tagged sequence `t` and a relation `R` on spans: `t` has `Cont`, and
if it is tagged as a prefix it also `Covers` the matches (P20.10, P20.11's `MR`). `RunInv` adds: a sequence
with an exact literal covers the matches whatever its tag.

A not-prefix sequence has only `Cont`, so `Extractor.cross` (a product with such a second factor is
replaced by the better of the two, `TSeq.choose`, made inexact) and `Extractor.union` are proved for `Inv`
(`cross_inv`, `union_inv`; `choose_cases`: `choose` returns one of its arguments made inexact). In
`extractConcat` the running product `seq` has started at some member: `St pre seq` says it covers the matches
of the members `L` with `pre = X ++ L`, and is tagged a prefix only if `X = []`; the set-aside product `prev`
is `Pv`, about members `L` inside `X ++ L ++ Y`. A span of the whole concatenation contains a span of `L`
(`seq_sub3`), and an inexact product for a prefix of the concatenation (`X = []`) is one for the whole.
`extractRepetition` and `extractAlternation` follow P20.11's inductions with `Inv`. The class loops are
grep-regex's own copies, so `classBytes_spec` and `classUnicode_spec` restate P20.11's specs for them.
-/

namespace Leangrep.GrepRegex
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir
open Leangrep.RegexAutomata.Util.Look (LookMatcher)

/-- Every match of `h` contains one of the literals. -/
def InnerSound (h : Hir) (lits : Array ByteArray) : Prop :=
  ∀ (lm : LookMatcher) (hay : ByteArray) (hs s e : Nat), Matches lm hay hs h s e →
    ∃ lit ∈ lits.toList, ∃ k, s ≤ k ∧ k + lit.size ≤ e ∧ BytesAt hay k lit.data.toList

/-! ### Containment -/

open Leangrep.RegexSyntax.Hir.Literal (Seq)

/-- One of the literals occurs inside the span `[s, e]`. -/
def Occ (hay : ByteArray) (lits : Array Hir.Literal.Literal) (s e : Nat) : Prop :=
  ∃ lit ∈ lits.toList, ∃ k, s ≤ k ∧ k + lit.bytes.size ≤ e ∧ BytesAt hay k lit.bytes.data.toList

theorem Occ.mono {hay : ByteArray} {lits : Array Hir.Literal.Literal} {s e s' e' : Nat}
    (h : Occ hay lits s' e') (h1 : s ≤ s') (h2 : e' ≤ e) : Occ hay lits s e := by
  obtain ⟨lit, hl, k, hk1, hk2, hk3⟩ := h
  exact ⟨lit, hl, k, by omega, by omega, hk3⟩

/-- Each span of `R` has one of the literals inside it. -/
def Cont (hay : ByteArray) (lits : Array Hir.Literal.Literal) (R : Nat → Nat → Prop) : Prop :=
  ∀ s e, R s e → Occ hay lits s e

def SeqCont (hay : ByteArray) (s : Seq) (R : Nat → Nat → Prop) : Prop :=
  ∀ l, s.literals = some l → Cont hay l R

theorem bytesAt_prefix {hay : ByteArray} {k : Nat} {w w' : List UInt8} (h : BytesAt hay k w)
    (hp : w' <+: w) : BytesAt hay k w' := by
  obtain ⟨t, rfl⟩ := hp
  unfold BytesAt at h ⊢
  have := congrArg (List.take w'.length) h
  rw [List.take_take, List.take_left] at this
  have e : min w'.length (w' ++ t).length = w'.length := by simp
  rw [e] at this
  exact this

theorem Occ.refines {hay : ByteArray} {old new : Array Hir.Literal.Literal} {s e : Nat}
    (h : Occ hay old s e) (hr : Refines old new) : Occ hay new s e := by
  obtain ⟨lit, hl, k, hk1, hk2, hk3⟩ := h
  obtain ⟨l', hl', hp⟩ := hr.1 lit hl
  have hlen := hp.length_le
  have e1 : lit.bytes.data.toList.length = lit.bytes.size := rfl
  have e2 : l'.bytes.data.toList.length = l'.bytes.size := rfl
  exact ⟨l', hl', k, hk1, by omega, bytesAt_prefix hk3 hp⟩

theorem Cont.refines {hay : ByteArray} {old new : Array Hir.Literal.Literal} {R : Nat → Nat → Prop}
    (h : Cont hay old R) (hr : Refines old new) : Cont hay new R :=
  fun s e hm => (h s e hm).refines hr

theorem Cont.sub {hay : ByteArray} {lits : Array Hir.Literal.Literal} {R R' : Nat → Nat → Prop}
    (h : Cont hay lits R) (hsub : ∀ s e, R' s e → ∃ s' e', R s' e' ∧ s ≤ s' ∧ e' ≤ e) :
    Cont hay lits R' := by
  intro s e hm
  obtain ⟨s', e', hr, h1, h2⟩ := hsub s e hm
  exact (h s' e' hr).mono h1 h2

theorem SeqCont.refines {hay : ByteArray} {s t : Seq} {R : Nat → Nat → Prop}
    (h : SeqCont hay s R) (hr : SeqRel Refines s t) : SeqCont hay t R := by
  intro l' hl'
  obtain ⟨l, hl, hrl⟩ := hr l' hl'
  exact (h l hl).refines hrl

theorem Cont.of_covers {hay : ByteArray} {lits : Array Hir.Literal.Literal} {R : Nat → Nat → Prop}
    (hsp : Spans hay R) (h : Covers lits (MR hay R)) : Cont hay lits R := by
  intro s e hm
  obtain ⟨lit, hl, hp, -⟩ := h s _ ⟨e, hm, rfl⟩
  obtain ⟨h1, h2⟩ := prefix_span (hsp s e hm).1 (hsp s e hm).2 hp
  have e1 : lit.bytes.data.toList.length = lit.bytes.size := rfl
  exact ⟨lit, hl, s, Nat.le_refl _, by omega, h2⟩

theorem SeqCont.of_covers {hay : ByteArray} {s : Seq} {R : Nat → Nat → Prop}
    (hsp : Spans hay R) (h : SeqCovers s (MR hay R)) : SeqCont hay s R :=
  fun l hl => Cont.of_covers hsp (h l hl)

theorem SeqCont.infinite (hay : ByteArray) (R : Nat → Nat → Prop) : SeqCont hay Seq.infinite R := by
  intro l hl; simp [Seq.infinite] at hl

/-! ### The invariant of a tagged sequence -/

/-- A tagged sequence `t` for a relation `R` on spans: one of its literals occurs inside every span of `R`,
and if it is tagged as a prefix it covers the matches (`Covers`). -/
def Inv (hay : ByteArray) (t : TSeq) (R : Nat → Nat → Prop) : Prop :=
  SeqCont hay t.seq R ∧ (t.prefix = true → SeqCovers t.seq (MR hay R))

/-- `Inv`, and a sequence with an exact literal covers the matches whatever its tag. -/
def RunInv (hay : ByteArray) (t : TSeq) (R : Nat → Nat → Prop) : Prop :=
  Inv hay t R ∧ (t.seq.isInexact = false → SeqCovers t.seq (MR hay R))

theorem makeInexact_isInexact (s : Seq) : s.makeInexact.isInexact = true :=
  (isInexact_iff _).2 (fun _ hl => makeInexact_lits hl)

theorem Inv.of_covers {hay : ByteArray} {t : TSeq} {R : Nat → Nat → Prop} (hsp : Spans hay R)
    (hc : SeqCovers t.seq (MR hay R)) : Inv hay t R :=
  ⟨SeqCont.of_covers hsp hc, fun _ => hc⟩

theorem Inv.mono {hay : ByteArray} {t : TSeq} {R R' : Nat → Nat → Prop} (h : Inv hay t R)
    (hR : ∀ s e, R' s e → R s e) : Inv hay t R' := by
  refine ⟨fun l hl s e hm => h.1 l hl s e (hR s e hm), fun hp => (h.2 hp).mono ?_⟩
  rintro st w ⟨e, hr, rfl⟩
  exact ⟨e, hR _ _ hr, rfl⟩

theorem Inv.makeInexact {hay : ByteArray} {t : TSeq} {R : Nat → Nat → Prop} (h : Inv hay t R) :
    Inv hay t.makeInexact R :=
  ⟨h.1.refines (makeInexact_keeps t.seq).keeps_refines,
    fun hp => makeInexact_covers (h.2 hp) (fun _ w hm => ⟨w, List.prefix_refl _, hm⟩)⟩

/-- An inexact sequence for `R` is one for every `R'` whose spans contain, and extend, those of `R`. -/
theorem Inv.weak {hay : ByteArray} {t : TSeq} {R R' : Nat → Nat → Prop} (h : Inv hay t R)
    (hsp : Spans hay R)
    (hsub : ∀ s e, R' s e → ∃ s' e', R s' e' ∧ s ≤ s' ∧ e' ≤ e)
    (hext : t.prefix = true → ∀ s e, R' s e → ∃ m, R s m ∧ m ≤ e)
    (hin : t.seq.isInexact = true) : Inv hay t R' :=
  ⟨fun l hl => (h.1 l hl).sub hsub,
    fun hp => SeqCovers.of_isInexact (h.2 hp) hin (mr_ext hsp (hext hp))⟩

theorem Inv.weakMk {hay : ByteArray} {t : TSeq} {R R' : Nat → Nat → Prop} (h : Inv hay t R)
    (hsp : Spans hay R)
    (hsub : ∀ s e, R' s e → ∃ s' e', R s' e' ∧ s ≤ s' ∧ e' ≤ e)
    (hext : t.prefix = true → ∀ s e, R' s e → ∃ m, R s m ∧ m ≤ e) :
    Inv hay t.makeInexact R' :=
  h.makeInexact.weak hsp hsub hext (makeInexact_isInexact _)

theorem Inv.infinite {hay : ByteArray} {t : TSeq} (R : Nat → Nat → Prop) (h : t.seq.literals = none) :
    Inv hay t R := by
  refine ⟨fun l hl => ?_, fun _ l hl => ?_⟩ <;> (rw [h] at hl; cases hl)

theorem TSeq.choose_cases (t u : TSeq) : t.choose u = t.makeInexact ∨ t.choose u = u.makeInexact := by
  unfold TSeq.choose
  simp only [Id.run, pure]
  repeat' split
  all_goals first | exact Or.inl rfl | exact Or.inr rfl

theorem Spans.comp {hay : ByteArray} {R R1 R2 : Nat → Nat → Prop} (h1 : Spans hay R1) (h2 : Spans hay R2)
    (hR : ∀ s e, R s e → ∃ m, R1 s m ∧ R2 m e) : Spans hay R := by
  intro s e hr
  obtain ⟨m, a, b⟩ := hR s e hr
  have := h1 s m a
  have := h2 m e b
  omega

/-! ### The extractor's operations -/

theorem Extractor.enforceLiteralLen_inv (self : Extractor) {hay : ByteArray} {t : TSeq}
    {R : Nat → Nat → Prop} (h : Inv hay t R) : Inv hay (self.enforceLiteralLen t) R :=
  ⟨h.1.refines (keepFirstBytes_keeps t.seq _).keeps_refines,
    fun hp => (keepFirstBytes_keeps t.seq _).covers (h.2 hp)⟩

theorem Extractor.union_eq (self : Extractor) (t1 t2 : TSeq) :
    ∃ a b, SeqRel Keeps t1.seq a ∧ (SeqRel Keeps t2.seq b ∨ b = Seq.infinite) ∧
      self.union t1 t2 = { seq := a.union b, «prefix» := t1.prefix && t2.prefix } := by
  unfold Extractor.union
  have k1 : SeqRel Keeps t1.seq (t1.seq.keepFirstBytes 4).dedup :=
    SeqRel.trans (R := Keeps) Keeps.trans (keepFirstBytes_keeps t1.seq 4) (dedup_keeps _)
  have k2 : SeqRel Keeps t2.seq (t2.seq.keepFirstBytes 4).dedup :=
    SeqRel.trans (R := Keeps) Keeps.trans (keepFirstBytes_keeps t2.seq 4) (dedup_keeps _)
  simp only [Id.run, pure]
  split
  · split
    · exact ⟨_, _, k1, Or.inr rfl, rfl⟩
    · exact ⟨_, _, k1, Or.inl k2, rfl⟩
  · exact ⟨t1.seq, t2.seq, SeqRel.refl Keeps.refl _, Or.inl (SeqRel.refl Keeps.refl _), rfl⟩

theorem union_cont {hay : ByteArray} {s o : Seq} {R R1 R2 : Nat → Nat → Prop} (h1 : SeqCont hay s R1)
    (h2 : SeqCont hay o R2) (hM : ∀ a b, R a b → R1 a b ∨ R2 a b) : SeqCont hay (s.union o) R := by
  intro l hl
  obtain ⟨l1, l2, l0, hs, ho, rfl, hk⟩ := union_rel hl
  refine Cont.refines ?_ hk.refines
  intro a b hm
  rcases hM a b hm with h | h
  · obtain ⟨lit, hlit, r⟩ := h1 l1 hs a b h
    exact ⟨lit, by simp [Array.toList_append, hlit], r⟩
  · obtain ⟨lit, hlit, r⟩ := h2 l2 ho a b h
    exact ⟨lit, by simp [Array.toList_append, hlit], r⟩

theorem Extractor.union_inv (self : Extractor) {hay : ByteArray} {t1 t2 : TSeq} {R R1 R2 : Nat → Nat → Prop}
    (h1 : Inv hay t1 R1) (h2 : Inv hay t2 R2) (hM : ∀ a b, R a b → R1 a b ∨ R2 a b) :
    Inv hay (self.union t1 t2) R := by
  obtain ⟨a, b, ha, hb, he⟩ := self.union_eq t1 t2
  rw [he]
  have hb' : SeqCont hay b R2 := by
    rcases hb with hb | rfl
    · exact h2.1.refines hb.keeps_refines
    · exact SeqCont.infinite _ _
  refine ⟨union_cont (h1.1.refines ha.keeps_refines) hb' hM, ?_⟩
  intro hp
  have hp' : t1.prefix = true ∧ t2.prefix = true := by simpa using hp
  have c2 : SeqCovers b (MR hay R2) := by
    rcases hb with hb | rfl
    · exact hb.covers (h2.2 hp'.2)
    · exact infinite_covers _
  exact union_covers (ha.covers (h1.2 hp'.1)) c2 (mr_union hM)

theorem Extractor.cross_eq (self : Extractor) (t1 t2 : TSeq) (hp : t2.prefix = true) :
    ∃ s2', (s2' = t2.seq ∨ s2' = Seq.infinite) ∧
      self.cross t1 t2 =
        { seq := (t1.seq.crossForward s2').keepFirstBytes self.limitLiteralLen, «prefix» := t1.prefix } := by
  unfold Extractor.cross
  simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Extractor.enforceLiteralLen]
  split
  · exact ⟨_, Or.inr rfl, rfl⟩
  · exact ⟨_, Or.inl rfl, rfl⟩

theorem Extractor.cross_prefix (self : Extractor) (t1 t2 : TSeq) (h : (self.cross t1 t2).prefix = true) :
    t1.prefix = true := by
  by_cases hp : t2.prefix = true
  · obtain ⟨s2', -, he⟩ := self.cross_eq t1 t2 hp
    rw [he] at h
    exact h
  · have hp' : t2.prefix = false := by simpa using hp
    unfold Extractor.cross at h
    simp only [hp', Bool.not_false, ↓reduceIte] at h
    rcases TSeq.choose_cases t1 t2 with e | e <;> rw [e] at h
    · exact h
    · exact absurd h (by simp [TSeq.makeInexact, hp'])

theorem Extractor.cross_inv (self : Extractor) {hay : ByteArray} {t1 t2 : TSeq}
    {R R1 R2 : Nat → Nat → Prop} (h1 : RunInv hay t1 R1) (h2 : Inv hay t2 R2)
    (hin : t1.seq.isInexact = false) (sp1 : Spans hay R1) (sp2 : Spans hay R2)
    (hM : ∀ s e, R s e → ∃ m, R1 s m ∧ R2 m e) : RunInv hay (self.cross t1 t2) R := by
  have spR : Spans hay R := Spans.comp sp1 sp2 hM
  by_cases hp : t2.prefix = true
  · obtain ⟨s2', hs2, he⟩ := self.cross_eq t1 t2 hp
    rw [he]
    have c2 : SeqCovers s2' (MR hay R2) := by
      rcases hs2 with rfl | rfl
      · exact h2.2 hp
      · exact infinite_covers _
    have cv : SeqCovers ((t1.seq.crossForward s2').keepFirstBytes self.limitLiteralLen) (MR hay R) :=
      (keepFirstBytes_keeps _ _).covers (crossForward_covers (h1.2 hin) c2 (mr_cross sp1 sp2 hM))
    exact ⟨Inv.of_covers spR cv, fun _ => cv⟩
  · have hp' : t2.prefix = false := by simpa using hp
    have e1 : self.cross t1 t2 = t1.choose t2 := by
      unfold Extractor.cross
      simp only [hp', Bool.not_false, ↓reduceIte]
    rw [e1]
    have i1 : Inv hay t1.makeInexact R := by
      refine h1.1.weakMk sp1 ?_ ?_
      · intro s e hr
        obtain ⟨m, a, b⟩ := hM s e hr
        have := sp2 m e b
        exact ⟨s, m, a, Nat.le_refl _, by omega⟩
      · intro _ s e hr
        obtain ⟨m, a, b⟩ := hM s e hr
        exact ⟨m, a, (sp2 m e b).1⟩
    have i2 : Inv hay t2.makeInexact R := by
      refine h2.makeInexact.weak sp2 ?_ ?_ (makeInexact_isInexact _)
      · intro s e hr
        obtain ⟨m, a, b⟩ := hM s e hr
        have := sp1 s m a
        exact ⟨m, e, b, this.1, Nat.le_refl _⟩
      · intro hq
        exact absurd hq (by simp [TSeq.makeInexact, hp'])
    have inx : ∀ t : TSeq, t.makeInexact.seq.isInexact = false → SeqCovers t.makeInexact.seq (MR hay R) := by
      intro t ht
      rw [show t.makeInexact.seq = t.seq.makeInexact from rfl, makeInexact_isInexact] at ht
      cases ht
    rcases TSeq.choose_cases t1 t2 with e | e <;> rw [e]
    · exact ⟨i1, inx t1⟩
    · exact ⟨i2, inx t2⟩

/-! ### Alternation -/

theorem Extractor.extractAlternation_inv (self : Extractor) (lm : LookMatcher) (hay : ByteArray) (hs : Nat)
    (hirs : Array Hir) (ih : ∀ x ∈ hirs.toList, Inv hay (self.extract x) (Matches lm hay hs x)) :
    Inv hay (self.extractAlternation hirs) (fun s e => ∃ x ∈ hirs.toList, Matches lm hay hs x s e) := by
  have sp : ∀ L : List Hir, Spans hay (fun s e => ∃ x ∈ L, Matches lm hay hs x s e) := by
    rintro L s e ⟨x, -, hm⟩; exact Matches.span hm
  rw [Extractor.extractAlternation.eq_def]
  simp only [Id.run, ← Array.forIn_toList]
  refine bind_forIn_inv2 hirs.toList
    (fun pre st => Inv hay st (fun s e => ∃ x ∈ pre, Matches lm hay hs x s e))
    (fun st => Inv hay st (fun s e => ∃ x ∈ hirs.toList, Matches lm hay hs x s e))
    (fun t : TSeq => Inv hay t (fun s e => ∃ x ∈ hirs.toList, Matches lm hay hs x s e)) _ _ ?_ ?_ _ ?_
  · exact Inv.of_covers (sp []) (empty_covers (by rintro st w ⟨e, ⟨x, hx, _⟩, _⟩; simp at hx))
  · intro pre a rest st hfull hI
    have hx : a ∈ hirs.toList := by rw [hfull]; simp
    by_cases hin : (!st.seq.isFinite) = true
    · simp only [hin, ↓reduceIte]
      refine Inv.infinite _ ?_
      cases hl : st.seq.literals with
      | none => rfl
      | some l => simp [Seq.isFinite, hl] at hin
    · simp only [hin, Bool.false_eq_true, ↓reduceIte]
      refine self.union_inv hI (ih a hx) ?_
      rintro s e ⟨x, hx', h⟩
      rw [List.mem_append, List.mem_singleton] at hx'
      rcases hx' with hx' | rfl
      · exact Or.inl ⟨x, hx', h⟩
      · exact Or.inr h
  · intro st h
    rcases h with h | h <;> exact h

/-! ### Concatenation -/

/-- The running product of `extractConcat` after the members `pre`: it started at the member after `X`
and covers the matches of the members `L` (`pre = X ++ L`); only the first product is tagged a prefix. -/
def St (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (pre : List Hir) (t : TSeq) : Prop :=
  ∃ X L, X ++ L = pre ∧ RunInv hay t (MatchesSeq lm hay hs L) ∧ (t.prefix = true → X = [])

/-- A set-aside product: it is about members `L` inside `pre = X ++ L ++ Y`. -/
def Pv (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (pre : List Hir) (t : TSeq) : Prop :=
  ∃ X L Y, X ++ L ++ Y = pre ∧ Inv hay t (MatchesSeq lm hay hs L) ∧ (t.prefix = true → X = [])

theorem St.pv {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {pre : List Hir} {t : TSeq}
    (h : St lm hay hs pre t) : Pv lm hay hs pre t := by
  obtain ⟨X, L, hXL, hr, hx⟩ := h
  exact ⟨X, L, [], by rw [List.append_nil]; exact hXL, hr.1, hx⟩

theorem Pv.snoc {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {pre : List Hir} {t : TSeq} (a : Hir)
    (h : Pv lm hay hs pre t) : Pv lm hay hs (pre ++ [a]) t := by
  obtain ⟨X, L, Y, hXLY, hi, hx⟩ := h
  exact ⟨X, L, Y ++ [a], by rw [← hXLY]; simp, hi, hx⟩

theorem Pv.makeInexact {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {pre : List Hir} {t : TSeq}
    (h : Pv lm hay hs pre t) : Pv lm hay hs pre t.makeInexact := by
  obtain ⟨X, L, Y, hXLY, hi, hx⟩ := h
  exact ⟨X, L, Y, hXLY, hi.makeInexact, hx⟩

theorem seq_sub3 {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {X L Z : List Hir} {s e : Nat}
    (hr : MatchesSeq lm hay hs (X ++ L ++ Z) s e) :
    ∃ m m2, MatchesSeq lm hay hs X s m ∧ MatchesSeq lm hay hs L m m2 ∧ MatchesSeq lm hay hs Z m2 e := by
  obtain ⟨m2, h12, h3⟩ := seq_split.1 hr
  obtain ⟨m, h1, h2⟩ := seq_split.1 h12
  exact ⟨m, m2, h1, h2, h3⟩

/-- A set-aside, or stopped, inexact product is a sequence for the whole concatenation. -/
theorem Pv.inv_inexact {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {pre rest full : List Hir} {t : TSeq}
    (h : Pv lm hay hs pre t) (hin : t.seq.isInexact = true) (hfull : pre ++ rest = full) :
    Inv hay t (MatchesSeq lm hay hs full) := by
  obtain ⟨X, L, Y, hXLY, hi, hx⟩ := h
  have hf : X ++ L ++ (Y ++ rest) = full := by rw [← hfull, ← hXLY]; simp
  refine hi.weak (spans_seq lm hay hs L) ?_ ?_ hin
  · intro s e hr
    rw [← hf] at hr
    obtain ⟨m, m2, h1, h2, h3⟩ := seq_sub3 hr
    exact ⟨m, m2, h2, (spans_seq lm hay hs _ s m h1).1, (spans_seq lm hay hs _ m2 e h3).1⟩
  · intro hp s e hr
    have := hx hp
    subst this
    rw [← hf] at hr
    obtain ⟨m, m2, h1, h2, h3⟩ := seq_sub3 hr
    have := seq_nil_iff.1 h1
    subst this
    exact ⟨m2, h2, (spans_seq lm hay hs _ m2 e h3).1⟩

/-- At the end of the loop the running product is a sequence for the whole concatenation. -/
theorem St.inv {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {full : List Hir} {t : TSeq}
    (h : St lm hay hs full t) : Inv hay t (MatchesSeq lm hay hs full) := by
  obtain ⟨X, L, hXL, hr, hx⟩ := h
  refine ⟨fun l hl s e hm => ?_, fun hp => ?_⟩
  · rw [← hXL] at hm
    obtain ⟨m, h1, h2⟩ := seq_split.1 hm
    exact (hr.1.1 l hl m e h2).mono (spans_seq lm hay hs _ s m h1).1 (Nat.le_refl _)
  · have := hx hp
    subst this
    rw [List.nil_append] at hXL
    subst hXL
    exact hr.1.2 hp

theorem St.cross {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {pre : List Hir} {t : TSeq} (self : Extractor)
    (a : Hir) (h : St lm hay hs pre t) (ha : Inv hay (self.extract a) (Matches lm hay hs a))
    (hin : t.seq.isInexact = false) :
    St lm hay hs (pre ++ [a]) (self.cross t (self.extract a)) := by
  obtain ⟨X, L, hXL, hr, hx⟩ := h
  refine ⟨X, L ++ [a], by rw [← List.append_assoc, hXL], ?_, fun hp => hx (self.cross_prefix _ _ hp)⟩
  exact self.cross_inv hr ha hin (spans_seq lm hay hs L) (spans_matches lm hay hs a)
    (fun s e h => seq_append.1 h)

theorem empty_covers_seq (lm : LookMatcher) (hay : ByteArray) (hs : Nat) :
    SeqCovers (Seq.singleton (Hir.Literal.Literal.exact? ByteArray.empty)) (MR hay (MatchesSeq lm hay hs [])) := by
  apply singleton_covers_exact
  rintro st w ⟨e, hr, rfl⟩
  cases hr
  have : ByteArray.empty.data.toList = [] := rfl
  rw [this]; simp [spanBytes]

theorem St.fresh {lm : LookMatcher} {hay : ByteArray} {hs : Nat} (pre : List Hir) :
    St lm hay hs pre (TSeq.singleton (Hir.Literal.Literal.exact? ByteArray.empty)).makeNotPrefix := by
  refine ⟨pre, [], by simp, ⟨Inv.of_covers (spans_seq lm hay hs []) (empty_covers_seq lm hay hs),
    fun _ => empty_covers_seq lm hay hs⟩, fun h => ?_⟩
  simp [TSeq.makeNotPrefix] at h

theorem Extractor.extractConcat_inv (self : Extractor) (lm : LookMatcher) (hay : ByteArray) (hs : Nat)
    (hirs : Array Hir) (ih : ∀ x ∈ hirs.toList, Inv hay (self.extract x) (Matches lm hay hs x)) :
    Inv hay (self.extractConcat hirs) (MatchesSeq lm hay hs hirs.toList) := by
  rw [Extractor.extractConcat.eq_def]
  simp only [Id.run, ← Array.forIn_toList]
  refine bind_forIn_inv2 hirs.toList
    (fun pre (st : Option TSeq × TSeq × Option TSeq) =>
      st.1 = none ∧ St lm hay hs pre st.2.1 ∧ ∀ p, st.2.2 = some p → Pv lm hay hs pre p)
    (fun st => ∃ t, st.1 = some t ∧ Inv hay t (MatchesSeq lm hay hs hirs.toList))
    (fun t : TSeq => Inv hay t (MatchesSeq lm hay hs hirs.toList)) _ _ ?_ ?_ _ ?_
  · refine ⟨rfl, ⟨[], [], rfl, ⟨Inv.of_covers (spans_seq lm hay hs []) (empty_covers_seq lm hay hs),
      fun _ => empty_covers_seq lm hay hs⟩, fun _ => rfl⟩, ?_⟩
    intro p hp; cases hp
  · intro pre a rest st hfull hI
    obtain ⟨r, seq, prev⟩ := st
    obtain ⟨rfl, hst, hpv⟩ := hI
    dsimp only at hst hpv ⊢
    have hx : a ∈ hirs.toList := by rw [hfull]; simp
    by_cases hin : seq.seq.isInexact = true
    · simp only [hin, ↓reduceIte]
      by_cases hem : seq.seq.isEmpty = true
      · simp only [hem, ↓reduceIte]
        exact ⟨seq, rfl, hst.pv.inv_inexact hin hfull.symm⟩
      · simp only [hem, Bool.false_eq_true, ↓reduceIte]
        by_cases hrg : seq.isReallyGood = true
        · simp only [hrg, ↓reduceIte]
          exact ⟨seq, rfl, hst.pv.inv_inexact hin hfull.symm⟩
        · simp only [hrg, Bool.false_eq_true, ↓reduceIte]
          refine ⟨rfl, ?_, ?_⟩
          · exact (St.fresh pre).cross self a (ih a hx) (by
              simp [TSeq.makeNotPrefix, TSeq.singleton, Seq.singleton, Seq.isInexact, Hir.Literal.Literal.exact?,
                Hir.Literal.Literal.isExact])
          · intro p hp
            refine Pv.snoc a ?_
            cases prev with
            | none =>
              simp only [Option.some.injEq] at hp
              subst hp
              exact hst.pv
            | some q =>
              simp only [Option.some.injEq] at hp
              subst hp
              rcases TSeq.choose_cases q seq with e | e <;> rw [e]
              · exact (hpv q rfl).makeInexact
              · exact hst.pv.makeInexact
    · simp only [hin, Bool.false_eq_true, ↓reduceIte]
      refine ⟨rfl, ?_, fun p hp => (hpv p hp).snoc a⟩
      exact hst.cross self a (ih a hx) (by simpa using hin)
  · rintro ⟨r, seq, prev⟩ (⟨t, hr, hinv⟩ | ⟨hr, hst, hpv⟩)
    · dsimp only at hr
      simp only [hr]
      exact hinv
    · dsimp only at hr hst hpv
      simp only [hr]
      cases prev with
      | none => exact hst.inv
      | some p =>
        dsimp only
        have hp := hpv p rfl
        rcases TSeq.choose_cases p seq with e | e <;> rw [e]
        · exact hp.makeInexact.inv_inexact (makeInexact_isInexact _) (List.append_nil _)
        · exact hst.pv.makeInexact.inv_inexact (makeInexact_isInexact _) (List.append_nil _)

/-! ### Repetition -/

theorem Extractor.extractRepetition_inv (self : Extractor) (lm : LookMatcher) (hay : ByteArray) (hs : Nat)
    (rep : Repetition) (ih : Inv hay (self.extract rep.sub) (Matches lm hay hs rep.sub)) :
    Inv hay (self.extractRepetition rep) (RepR lm hay hs rep) := by
  rcases rep with ⟨mn, mx, gr, sub⟩
  rw [Extractor.extractRepetition.eq_def]
  simp only [Id.run]
  by_cases hmn : (mn == 0) = true
  · simp only [hmn, ↓reduceIte]
    let R1 : Nat → Nat → Prop := fun s e => ∃ n, 1 ≤ n ∧ (∀ m, mx = some m → n ≤ m.toNat) ∧
      MatchesRep lm hay hs sub n s e
    have hsplit : ∀ st e, RepR lm hay hs ⟨mn, mx, gr, sub⟩ st e → R1 st e ∨ e = st := by
      rintro st e ⟨n, -, hn2, hr⟩
      cases n with
      | zero => exact Or.inr (rep_zero_iff.1 hr).symm
      | succ n => exact Or.inl ⟨n + 1, by omega, hn2, hr⟩
    have h1 : Inv hay (if (mx != some 1) = true then (self.extract sub).makeInexact else self.extract sub)
        R1 := by
      by_cases hmx : (mx != some 1) = true
      · simp only [hmx, ↓reduceIte]
        refine ih.weakMk (spans_matches lm hay hs sub) ?_ ?_
        · rintro s e ⟨n, hn1, -, hr⟩
          obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
          obtain ⟨m, hx, hr'⟩ := rep_succ_iff.1 hr
          exact ⟨s, m, hx, Nat.le_refl _, (MatchesRep.span hr').1⟩
        · rintro _ s e ⟨n, hn1, -, hr⟩
          obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
          obtain ⟨m, hx, hr'⟩ := rep_succ_iff.1 hr
          exact ⟨m, hx, (MatchesRep.span hr').1⟩
      · simp only [hmx, Bool.false_eq_true, ↓reduceIte]
        have hmx1 : mx = some 1 := by simpa using hmx
        refine ih.mono ?_
        rintro st e ⟨n, hn1, hn2, hr⟩
        have : n = 1 := by have := hn2 1 hmx1; simp at this; omega
        subst this
        obtain ⟨m, hx, hr'⟩ := rep_succ_iff.1 hr
        have := rep_zero_iff.1 hr'
        subst this
        exact hx
    have h0 : Inv hay (TSeq.singleton (Hir.Literal.Literal.exact? ByteArray.empty)) (fun s e => e = s) := by
      refine Inv.of_covers (fun s e h => by omega) ?_
      apply singleton_covers_exact
      rintro st w ⟨e, hr, rfl⟩
      subst hr
      have : ByteArray.empty.data.toList = [] := rfl
      rw [this]; simp [spanBytes]
    by_cases hgr : gr = true
    · simp only [hgr, ↓reduceIte]
      exact self.union_inv h1 h0 (fun s e h => hsplit s e h)
    · simp only [hgr, Bool.false_eq_true, ↓reduceIte]
      exact self.union_inv h0 h1 (fun s e h => (hsplit s e h).symm)
  · simp only [hmn, Bool.false_eq_true, ↓reduceIte]
    have hmn0 : mn.toNat ≠ 0 := by
      intro h; apply hmn; simp only [beq_iff_eq]; exact UInt32.toNat_inj.1 (by simpa using h)
    cases mx with
    | none =>
      refine ih.weakMk (spans_matches lm hay hs sub) ?_ ?_
      · rintro s e ⟨n, hn1, -, hr⟩
        dsimp only at hn1
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        obtain ⟨m, hx, hr'⟩ := rep_succ_iff.1 hr
        exact ⟨s, m, hx, Nat.le_refl _, (MatchesRep.span hr').1⟩
      · rintro _ s e ⟨n, hn1, -, hr⟩
        dsimp only at hn1
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        obtain ⟨m, hx, hr'⟩ := rep_succ_iff.1 hr
        exact ⟨m, hx, (MatchesRep.span hr').1⟩
    | some max =>
      rw [Std.Legacy.Range.forIn_eq_forIn_range']
      generalize hlim : min self.limitRepeat (UInt32.size - 1) = limit
      have hext : ∀ k, k ≤ min mn.toNat limit → ∀ st e, RepR lm hay hs ⟨mn, some max, gr, sub⟩ st e →
          ∃ m, MatchesRep lm hay hs sub k st m ∧ m ≤ e := by
        intro k hk st e ⟨n, hn1, hn2, hr⟩
        obtain ⟨m, h1, h2⟩ := rep_split (a := k) (b := n - k)
          (by rw [Nat.add_sub_cancel' (by simp at hn1 hk; omega)]; exact hr)
        exact ⟨m, h1, (MatchesRep.span h2).1⟩
      refine bind_forIn_inv2 (List.range' ([:min mn.toNat limit] : Std.Legacy.Range).start
          ([:min mn.toNat limit] : Std.Legacy.Range).size ([:min mn.toNat limit] : Std.Legacy.Range).step)
        (fun pre st => RunInv hay st (fun s e => MatchesRep lm hay hs sub pre.length s e))
        (fun st => ∃ k, k ≤ min mn.toNat limit ∧
          RunInv hay st (fun s e => MatchesRep lm hay hs sub k s e) ∧ st.seq.isInexact = true)
        (fun t : TSeq => Inv hay t (RepR lm hay hs ⟨mn, some max, gr, sub⟩)) _ _ ?_ ?_ _ ?_
      · have c0 : SeqCovers (Seq.singleton (Hir.Literal.Literal.exact? ByteArray.empty))
            (MR hay (fun s e => MatchesRep lm hay hs sub 0 s e)) := by
          apply singleton_covers_exact
          rintro st w ⟨e, hr, rfl⟩
          have := rep_zero_iff.1 hr
          subst this
          have : ByteArray.empty.data.toList = [] := rfl
          rw [this]; simp [spanBytes]
        exact ⟨Inv.of_covers (spans_rep lm hay hs sub 0) c0, fun _ => c0⟩
      · intro pre a rest st hfull hI
        have hlen : (List.range' ([:min mn.toNat limit] : Std.Legacy.Range).start
            ([:min mn.toNat limit] : Std.Legacy.Range).size ([:min mn.toNat limit] : Std.Legacy.Range).step).length =
            min mn.toNat limit := by simp [Std.Legacy.Range.size]
        have hlen2 := congrArg List.length hfull
        rw [hlen] at hlen2
        simp only [List.length_append, List.length_cons] at hlen2
        by_cases hin : st.seq.isInexact = true
        · simp only [hin, ↓reduceIte]
          exact ⟨pre.length, by omega, hI, hin⟩
        · simp only [hin, Bool.false_eq_true, ↓reduceIte]
          rw [List.length_append, List.length_singleton]
          exact self.cross_inv hI ih (by simpa using hin) (spans_rep lm hay hs sub _)
            (spans_matches lm hay hs sub) (fun s e hr => rep_snoc.1 hr)
      · intro st h
        have hlen : (List.range' ([:min mn.toNat limit] : Std.Legacy.Range).start
            ([:min mn.toNat limit] : Std.Legacy.Range).size ([:min mn.toNat limit] : Std.Legacy.Range).step).length =
            min mn.toNat limit := by simp [Std.Legacy.Range.size]
        have hmi : ∀ k, k ≤ min mn.toNat limit → Inv hay st (fun s e => MatchesRep lm hay hs sub k s e) →
            Inv hay st.makeInexact (RepR lm hay hs ⟨mn, some max, gr, sub⟩) := fun k hk hc =>
          hc.weakMk (spans_rep lm hay hs sub k)
            (fun s e hr => by obtain ⟨m, h1, h2⟩ := hext k hk s e hr; exact ⟨s, m, h1, Nat.le_refl _, h2⟩)
            (fun _ s e hr => hext k hk s e hr)
        by_cases hc : (mn == max && decide (mn.toNat ≤ limit)) = true
        · simp only [hc, ↓reduceIte]
          rcases h with ⟨k, hk, hcv, hin⟩ | h
          · exact hcv.1.weak (spans_rep lm hay hs sub k)
              (fun s e hr => by obtain ⟨m, h1, h2⟩ := hext k hk s e hr; exact ⟨s, m, h1, Nat.le_refl _, h2⟩)
              (fun _ s e hr => hext k hk s e hr) hin
          · rw [hlen] at h
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
            obtain ⟨hmx, hle⟩ := hc
            refine h.1.mono ?_
            rintro st' e ⟨n, hn1, hn2, hr⟩
            dsimp only at hn1 hn2
            have hn3 := hn2 max rfl
            subst hmx
            have : n = min mn.toNat limit := by omega
            exact this ▸ hr
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]
          rcases h with ⟨k, hk, hcv, hin⟩ | h
          · exact hmi k hk hcv.1
          · rw [hlen] at h
            exact hmi _ (Nat.le_refl _) h.1

/-! ### Classes: grep-regex's own copy of the class loops -/

theorem Extractor.classBytes_spec (self : Extractor) (cls : ClassBytes) :
    self.extractClassBytes cls = TSeq.infinite ∨
    ∃ s, AllExact s (fun w => ∃ b, cls.Has b ∧ w = [b]) ∧
      self.extractClassBytes cls = self.enforceLiteralLen { seq := s } := by
  rw [Extractor.extractClassBytes.eq_def]
  simp only [Id.run, ← Array.forIn_toList]
  split
  · left; rfl
  · right
    refine ⟨_, ?_, rfl⟩
    refine (allExact_forIn cls.ranges.toList _ Seq.empty
      (fun pre w => ∃ b, (∃ r ∈ pre, r.start ≤ b ∧ b ≤ r.end) ∧ w = [b])
      (AllExact.empty.iff (by simp)) ?_).iff ?_
    · intro pre r rest st hfull hI
      refine ⟨_, rfl, ?_⟩
      rw [Std.Legacy.Range.forIn_eq_forIn_range']
      refine (allExact_forIn _ _ st
        (fun pre2 w => (∃ b, (∃ r ∈ pre, r.start ≤ b ∧ b ≤ r.end) ∧ w = [b]) ∨
          ∃ n ∈ pre2, w = [n.toUInt8]) (hI.iff (by simp)) ?_).iff ?_
      · intro pre2 n rest2 st2 hfull2 hI2
        refine ⟨_, rfl, ?_⟩
        refine (hI2.push (Hir.Literal.Literal.ofByte n.toUInt8) rfl).iff ?_
        intro w
        simp [Hir.Literal.Literal.ofByte, Hir.Literal.Literal.exact?, or_assoc]
      · intro w
        have e : List.range' [r.start.toNat:r.end.toNat + 1].start [r.start.toNat:r.end.toNat + 1].size
            [r.start.toNat:r.end.toNat + 1].step = List.range' r.start.toNat (r.end.toNat + 1 - r.start.toNat) 1 := by
          simp [Std.Legacy.Range.size]
        rw [e, byte_range_iff]
        simp only [List.mem_append, List.mem_singleton]
        constructor
        · rintro (⟨b, ⟨q, hq, h1, h2⟩, hw⟩ | ⟨b, h, hw⟩)
          · exact ⟨b, ⟨q, Or.inl hq, h1, h2⟩, hw⟩
          · exact ⟨b, ⟨r, Or.inr rfl, h⟩, hw⟩
        · rintro ⟨b, ⟨q, hq | hq, h1, h2⟩, hw⟩
          · exact Or.inl ⟨b, ⟨q, hq, h1, h2⟩, hw⟩
          · subst hq; exact Or.inr ⟨b, ⟨h1, h2⟩, hw⟩
    · intro w
      simp [ClassBytes.Has]

theorem Extractor.classUnicode_spec (self : Extractor) (cls : ClassUnicode) :
    self.extractClassUnicode cls = TSeq.infinite ∨
    ∃ s, AllExact s (fun w => ∃ c, cls.Has c ∧ w = String.utf8EncodeChar c) ∧
      self.extractClassUnicode cls = self.enforceLiteralLen { seq := s } := by
  rw [Extractor.extractClassUnicode.eq_def]
  simp only [Id.run, ← Array.forIn_toList]
  split
  · left; rfl
  · right
    refine ⟨_, ?_, rfl⟩
    refine (allExact_forIn cls.ranges.toList _ Seq.empty
      (fun pre w => ∃ c, (∃ r ∈ pre, r.start ≤ c ∧ c ≤ r.end) ∧ w = String.utf8EncodeChar c)
      (AllExact.empty.iff (by simp)) ?_).iff ?_
    · intro pre r rest st hfull hI
      refine ⟨_, rfl, ?_⟩
      rw [Std.Legacy.Range.forIn_eq_forIn_range']
      refine (allExact_forIn _ _ st
        (fun pre2 w => (∃ c, (∃ r ∈ pre, r.start ≤ c ∧ c ≤ r.end) ∧ w = String.utf8EncodeChar c) ∨
          ∃ n ∈ pre2, (n < 55296 ∨ 57343 < n) ∧ w = String.utf8EncodeChar (Char.ofNat n))
        (hI.iff (by simp)) ?_).iff ?_
      · intro pre2 n rest2 st2 hfull2 hI2
        by_cases hc : (n < 55296 ∨ 57343 < n)
        · refine ⟨st2.push (Hir.Literal.Literal.ofChar (Char.ofNat n)), by simp [hc] <;> rfl, ?_⟩
          refine (hI2.push (Hir.Literal.Literal.ofChar (Char.ofNat n)) rfl).iff ?_
          intro w
          simp only [Hir.Literal.Literal.ofChar, Hir.Literal.Literal.exact?, toUTF8_singleton, List.mem_append,
            List.mem_singleton]
          constructor
          · rintro ((h | ⟨m, hm, h⟩) | h)
            · exact Or.inl h
            · exact Or.inr ⟨m, Or.inl hm, h⟩
            · exact Or.inr ⟨n, Or.inr rfl, hc, h⟩
          · rintro (h | ⟨m, hm | rfl, h⟩)
            · exact Or.inl (Or.inl h)
            · exact Or.inl (Or.inr ⟨m, hm, h⟩)
            · exact Or.inr h.2
        · refine ⟨st2, by simp [hc] <;> rfl, ?_⟩
          refine hI2.iff ?_
          intro w
          simp [hc]
      · intro w
        have e : List.range' [r.start.toNat:r.end.toNat + 1].start [r.start.toNat:r.end.toNat + 1].size
            [r.start.toNat:r.end.toNat + 1].step = List.range' r.start.toNat (r.end.toNat + 1 - r.start.toNat) 1 := by
          simp [Std.Legacy.Range.size]
        have key : (∃ n, n ∈ List.range' r.start.toNat (r.end.toNat + 1 - r.start.toNat) 1 ∧
            (n < 55296 ∨ 57343 < n) ∧ w = String.utf8EncodeChar (Char.ofNat n)) ↔
            ∃ c, (r.start ≤ c ∧ c ≤ r.end) ∧ w = String.utf8EncodeChar c := unicode_range_iff _ _ _
        rw [e]
        simp only [List.mem_append, List.mem_singleton]
        constructor
        · rintro (⟨b, ⟨q, hq, h1, h2⟩, hw⟩ | h)
          · exact ⟨b, ⟨q, Or.inl hq, h1, h2⟩, hw⟩
          · obtain ⟨c, hc, hw⟩ := key.1 h
            exact ⟨c, ⟨r, Or.inr rfl, hc⟩, hw⟩
        · rintro ⟨b, ⟨q, hq | hq, h1, h2⟩, hw⟩
          · exact Or.inl ⟨b, ⟨q, hq, h1, h2⟩, hw⟩
          · subst hq
            obtain ⟨n, hn, hs, hw'⟩ := key.2 ⟨b, ⟨h1, h2⟩, hw⟩
            exact Or.inr ⟨n, hn, hs, hw'⟩
    · intro w
      simp [ClassUnicode.Has]

/-! ### The extractor -/

theorem Extractor.extract_inv (self : Extractor) (lm : LookMatcher) (hay : ByteArray) (hs : Nat) {h : Hir}
    (hw : WF h) : Inv hay (self.extract h) (Matches lm hay hs h) := by
  induction hw with
  | empty =>
    rw [Extractor.extract.eq_def]
    refine Inv.of_covers (spans_matches lm hay hs _) ?_
    apply singleton_covers_exact
    rintro st w ⟨e, hm, rfl⟩
    cases hm
    have : ByteArray.empty.data.toList = [] := rfl
    rw [this]; simp [spanBytes]
  | look l =>
    rw [Extractor.extract.eq_def]
    refine Inv.of_covers (spans_matches lm hay hs _) ?_
    apply singleton_covers_exact
    rintro st w ⟨e, hm, rfl⟩
    cases hm
    have : ByteArray.empty.data.toList = [] := rfl
    rw [this]; simp [spanBytes]
  | literal lit =>
    rw [Extractor.extract.eq_def]
    refine self.enforceLiteralLen_inv (Inv.of_covers (spans_matches lm hay hs _) ?_)
    apply singleton_covers_exact
    rintro st w ⟨e, hm, rfl⟩
    cases hm with
    | literal _ _ _ hb =>
      have := spanBytes_of_bytesAt hb
      rw [show lit.bytes.data.toList.length = lit.bytes.size from rfl] at this
      exact this
  | classBytes cls hc =>
    rw [Extractor.extract.eq_def]
    rcases self.classBytes_spec cls with h | ⟨s, hsp, he⟩
    · show Inv hay (self.extractClassBytes cls) _
      rw [h]; exact Inv.infinite _ rfl
    · show Inv hay (self.extractClassBytes cls) _
      rw [he]
      refine self.enforceLiteralLen_inv (Inv.of_covers (spans_matches lm hay hs _) (hsp.covers ?_))
      rintro st w ⟨e, hm, rfl⟩
      cases hm with
      | classBytes _ _ _ b hb hcl => exact ⟨b, hcl, spanBytes_of_bytesAt hb⟩
  | classUnicode cls hc =>
    rw [Extractor.extract.eq_def]
    rcases self.classUnicode_spec cls with h | ⟨s, hsp, he⟩
    · show Inv hay (self.extractClassUnicode cls) _
      rw [h]; exact Inv.infinite _ rfl
    · show Inv hay (self.extractClassUnicode cls) _
      rw [he]
      refine self.enforceLiteralLen_inv (Inv.of_covers (spans_matches lm hay hs _) (hsp.covers ?_))
      rintro st w ⟨e, hm, rfl⟩
      cases hm with
      | classUnicode _ _ _ c hb hcl => exact ⟨c, hcl, spanBytes_of_bytesAt hb⟩
  | repetition rep hm hsub ih =>
    rw [Extractor.extract.eq_def]
    show Inv hay (self.extractRepetition rep) _
    refine (self.extractRepetition_inv lm hay hs rep ih).mono ?_
    intro s e hm
    cases hm with
    | repetition _ _ _ _ n hmin hmax hr => exact ⟨n, hmin, hmax, hr⟩
  | capture cap hsub ih =>
    rcases cap with ⟨ci, cn, csub⟩
    rw [Extractor.extract.eq_def]
    show Inv hay (self.extract csub) _
    refine ih.mono ?_
    intro s e hm
    cases hm with
    | capture _ _ _ _ hr => exact hr
  | concat subs hsubs ih =>
    rw [Extractor.extract.eq_def]
    show Inv hay (self.extractConcat subs) _
    refine (self.extractConcat_inv lm hay hs subs ih).mono ?_
    intro s e hm
    cases hm with
    | concat _ _ _ _ hr => exact hr
  | alternation subs hsubs ih =>
    rw [Extractor.extract.eq_def]
    show Inv hay (self.extractAlternation subs) _
    refine (self.extractAlternation_inv lm hay hs subs ih).mono ?_
    intro s e hm
    cases hm with
    | alternation _ _ _ _ x hx hr => exact ⟨x, hx, hr⟩

/-- info: 'Leangrep.GrepRegex.Extractor.extract_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Extractor.extract_inv

/-- primary-spec (A4): grep-regex's inner literals occur inside every match. -/
theorem Extractor.extractUntagged_sound (h : Hir) (hwf : h.WF) (lits : Array Hir.Literal.Literal)
    (hl : (Extractor.new.extractUntagged h).literals = some lits) :
    InnerSound h (lits.map (·.bytes)) := by
  intro lm hay hs s e hm
  have hI := Extractor.new.extract_inv lm hay hs hwf
  have hcont : SeqCont hay (Extractor.new.extract h).seq.optimizeForPrefixByPreference
      (Matches lm hay hs h) := hI.1.refines (optimizeForPrefixByPreference_refines _)
  unfold Extractor.extractUntagged at hl
  dsimp only at hl
  split at hl
  · obtain ⟨lit, hlit, k, hk1, hk2, hk3⟩ := hcont lits hl s e hm
    exact ⟨lit.bytes, by rw [Array.toList_map]; exact List.mem_map_of_mem hlit, k, hk1, hk2, hk3⟩
  · simp [Seq.infinite] at hl

/-- info: 'Leangrep.GrepRegex.Extractor.extractUntagged_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Extractor.extractUntagged_sound

end Leangrep.GrepRegex
