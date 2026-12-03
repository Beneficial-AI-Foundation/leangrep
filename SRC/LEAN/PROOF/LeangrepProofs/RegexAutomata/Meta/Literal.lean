import CODE.Leangrep.RegexAutomata.Meta.Strategy
import PROOF.LeangrepProofs.Basic
import PROOF.LeangrepProofs.RegexAutomata.Util.Prefilter
import PROOF.LeangrepProofs.AhoCorasick.Packed.RabinKarp

/-!
# Proofs about `alternationLiterals` and `Pre.fromAlternationLiterals` (PLAN.md P18.6i, step 4)

`alternationLiterals` (`Leangrep/RegexAutomata/Meta/Strategy.lean`, `meta/literal.rs`) reads the
literals of a plain alternation out of its `Hir`: a literal is its bytes, a concatenation of
literals is their bytes joined. `AltDenotes` says, on its own (it calls no function of the port),
which bytes an alternate stands for. `alternationLiterals_spec`: a successful extraction is one
alternation of at least 3,000 alternates, and the literal at each index is what the alternate at
that index denotes, so the order and the duplicates are kept.

`Pre.fromAlternationLiterals_spec` composes this with P18.6h-prep's contracts
(`Choice.fromRabinKarp_find`, `Choice.fromRabinKarp_prefix`): the choice the `Pre` holds searches as
the packed Rabin-Karp searcher built from those literals, and `Pre.fromAlternationLiterals_find`
takes `find` down to the leftmost-first match of the literals (`IsLeftmostFirst`).

Not proved: that the regex engine's (`Core`'s) match of the alternation is that leftmost-first
literal. That link is tested (`Tests/AutomataPrefilter.lean`, `alternationLiterals`; the CLI cases of
`testdata/diff/needles.sh`): DECISIONS.md A-38, Q-41.

P18.6i2 (A-39): `Pre.fromAlternationLiterals` gives a `Pre` only over Aho-Corasick (`Pre.ofAhoCorasick`),
none above the byte budget; `Pre.ofAhoCorasick_some` and `Pre.fromAlternationLiterals_ahoCorasick` say so,
and the three theorems below keep their statements.

Main theorems: `alternationLiterals_spec`, `Pre.fromAlternationLiterals_spec`,
`Pre.fromAlternationLiterals_find`, `Pre.ofAhoCorasick_some`, `Pre.fromAlternationLiterals_ahoCorasick`.
-/
namespace Leangrep.RegexAutomata.Meta
open Leangrep.RegexSyntax Leangrep.RegexAutomata Leangrep.AhoCorasick.Packed

/-- `ByteArray.toList`'s loop, against the list of the underlying array. -/
theorem toList_loop (a : ByteArray) : ∀ (n i : Nat) (r : List UInt8), a.size - i = n →
    ByteArray.toList.loop a i r = r.reverse ++ a.data.toList.drop i := by
  intro n
  induction n with
  | zero =>
    intro i r hn
    rw [ByteArray.toList.loop]
    have : ¬ i < a.size := by omega
    simp only [this, ite_false]
    have hs : a.data.toList.length = a.size := Array.length_toList
    have : a.data.toList.length ≤ i := by omega
    simp [List.drop_eq_nil_of_le this]
  | succ n ih =>
    intro i r hn
    rw [ByteArray.toList.loop]
    have hi : i < a.size := by omega
    simp only [hi, ite_true]
    rw [ih (i + 1) _ (by omega)]
    have hs : a.data.toList.length = a.size := Array.length_toList
    have hi' : i < a.data.toList.length := by omega
    rw [List.drop_eq_getElem_cons hi']
    have : a.get! i = a.data[i] := getElem!_pos a.data i hi
    simp [this]

/-- `ByteArray.toList` is the list of the underlying array (core has no lemma for it). -/
theorem toList_eq_data (a : ByteArray) : a.toList = a.data.toList := by
  unfold ByteArray.toList
  rw [toList_loop a _ 0 [] rfl]; simp

/-- A successful `List.mapM` in `Option` keeps the length and succeeds at each index. -/
theorem list_mapM_some {α β : Type} (f : α → Option β) : ∀ (l : List α) (r : List β),
    l.mapM f = some r → r.length = l.length ∧
      ∀ (i : Nat) (hi : i < l.length) (hr : i < r.length), f l[i] = some r[i] := by
  intro l
  induction l with
  | nil => intro r h; simp at h; subst h; simp
  | cons a l ih =>
    intro r h
    rw [List.mapM_cons] at h
    simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨b, hb, rs, hrs, rfl⟩ := h
    obtain ⟨h1, h2⟩ := ih rs hrs
    refine ⟨by simp [h1], ?_⟩
    intro i hi hr
    cases i with
    | zero => simpa using hb
    | succ i => simpa using h2 i (by simpa using hi) (by simpa using hr)

/-- The children of a concatenation are all literals, and their stored bytes, in order, are `bs`. -/
inductive LitChildren : List Hir → List UInt8 → Prop
  | nil : LitChildren [] []
  | cons (e : Hir) (lit : Hir.Literal) (rest : List Hir) (bs : List UInt8) :
      e.kind = .literal lit → LitChildren rest bs → LitChildren (e :: rest) (lit.bytes.toList ++ bs)

/-- The alternate `alt` is a plain literal string `bs`: one literal, or a concatenation of literals.
No other shape has a derivation. It is defined by the kind of the `Hir` alone: it calls neither
`alternationLiterals` nor any function one calls. -/
inductive AltDenotes : Hir → List UInt8 → Prop
  | literal (alt : Hir) (lit : Hir.Literal) :
      alt.kind = .literal lit → AltDenotes alt lit.bytes.toList
  | concat (alt : Hir) (subs : Array Hir) (bs : List UInt8) :
      alt.kind = .concat subs → LitChildren subs.toList bs → AltDenotes alt bs

/-- The accumulator form of the concatenation case: a fold whose step succeeds only on literals and
that succeeds saw literal children, and appended their bytes in order. -/
theorem foldlM_lit (f : ByteArray → Hir → Option ByteArray)
    (hf : ∀ acc e r, f acc e = some r → ∃ lit, e.kind = .literal lit ∧ r = acc ++ lit.bytes) :
    ∀ (exprs : List Hir) (acc r : ByteArray), exprs.foldlM f acc = some r →
      ∃ bs, LitChildren exprs bs ∧ r.toList = acc.toList ++ bs := by
  intro exprs
  induction exprs with
  | nil => intro acc r h; simp at h; subst h; exact ⟨[], .nil, by simp⟩
  | cons e rest ih =>
    intro acc r h
    rw [List.foldlM_cons] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨acc', hacc, hr⟩ := h
    obtain ⟨lit, hk, rfl⟩ := hf acc e acc' hacc
    obtain ⟨bs, hbs, hl⟩ := ih _ r hr
    refine ⟨lit.bytes.toList ++ bs, .cons e lit rest bs hk hbs, ?_⟩
    rw [hl, toList_eq_data, toList_eq_data, toList_eq_data]
    simp

/-- A successful extraction: one pattern, an alternation of at least 3,000 alternates, and the literal
at each index is the bytes that the alternate at that index denotes (order and duplicates kept). The
equation is the only hypothesis. -/
theorem alternationLiterals_spec (info : RegexInfo) (hirs : Array Hir) (lits : Array ByteArray)
    (h : alternationLiterals info hirs = some lits) :
    ∃ (hir : Hir) (alts : Array Hir), hirs = #[hir] ∧ hir.kind = .alternation alts ∧
      lits.size = alts.size ∧ 3000 ≤ alts.size ∧
      ∀ (i : Nat) (hi : i < alts.size) (hl : i < lits.size), AltDenotes alts[i] lits[i].toList := by
  unfold alternationLiterals at h
  simp only [guard, Option.bind_eq_bind, failure] at h
  have c1 : (hirs.size == 1) = true := Classical.byContradiction fun c => by simp [c] at h
  have c2 : info.props[0]!.lookSet.isEmpty = true := Classical.byContradiction fun c => by simp [c1, c] at h
  have c3 : (info.props[0]!.explicitCapturesLen == 0) = true := Classical.byContradiction fun c => by simp [c1, c2, c] at h
  have c4 : info.props[0]!.isAlternationLiteral = true := Classical.byContradiction fun c => by simp [c1, c2, c3, c] at h
  have c5 : (info.config.matchKind == MatchKind.leftmostFirst) = true := Classical.byContradiction fun c => by simp [c1, c2, c3, c4, c] at h
  simp only [c1, c2, c3, c4, c5, ite_true, Option.pure_def, Option.bind_some] at h
  split at h
  case h_2 => simp at h
  case h_1 _ alts hk =>
  have c6 : alts.size ≥ 3000 := Classical.byContradiction fun c => by simp [c] at h
  simp only [c6, ite_true, Option.bind_some] at h
  rw [Array.mapM_eq_mapM_toList] at h
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp (by simpa using h)
  obtain ⟨hlen, hidx⟩ := list_mapM_some _ _ _ hr
  obtain ⟨hir, hhir⟩ := Array.size_eq_one_iff.mp (beq_iff_eq.mp c1)
  subst hhir
  refine ⟨hir, alts, rfl, by simpa using hk, by simpa using hlen, c6, ?_⟩
  intro i hi hl
  have := hidx i (by simpa using hi) (by simpa using hl)
  have e1 : alts.toList[i] = alts[i] := by simp
  have e2 : r.toArray[i] = r[i] := by simp
  rw [e1] at this
  rw [e2]
  split at this
  · next _ lit hk' =>
    have h1 : lit.bytes = r[i] := Option.some.inj this
    rw [← h1]; exact .literal _ lit hk'
  · next _ exprs hk' =>
    rw [← Array.foldlM_toList] at this
    obtain ⟨bs, hbs, hl⟩ := foldlM_lit _ (by
      intro acc e r hr
      split at hr
      · next _ lit hk'' => exact ⟨lit, hk'', (Option.some.inj hr).symm⟩
      · simp at hr) _ _ _ this
    rw [hl, ByteArray.toList_empty, List.nil_append]
    exact .concat _ exprs bs hk' hbs
  · simp at this

/-- info: 'Leangrep.RegexAutomata.Meta.alternationLiterals_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms alternationLiterals_spec

/-- The `GroupInfo` of one implicit group is valid (`Pre.new`'s panic is not taken); decided by the kernel. -/
theorem groupInfo_ok : (match Leangrep.RegexAutomata.Util.Captures.GroupInfo.new #[#[none]] with | .ok _ => true | .error _ => false) = true := by
  decide +kernel

/-- `Pre.new` keeps the choice it is given. -/
theorem Pre.new_pre (c : Leangrep.RegexAutomata.Util.Prefilter.Choice) : (Pre.new c).pre = c := by
  unfold Pre.new
  split
  · rfl
  · rename_i e he
    have := groupInfo_ok
    rw [he] at this
    simp at this

/-- `ofAhoCorasick` gives a `Pre` only for an Aho-Corasick choice, and the `Pre` holds that choice. -/
theorem Pre.ofAhoCorasick_some (choice : Util.Prefilter.Choice) (pre : Pre)
    (h : Pre.ofAhoCorasick choice = some pre) :
    pre.pre = choice ∧ ∃ ac rk, choice = Util.Prefilter.Choice.ahoCorasick ac rk := by
  unfold Pre.ofAhoCorasick at h
  split at h
  · next ac rk =>
    have h1 : Pre.new (Util.Prefilter.Choice.ahoCorasick ac rk) = pre := Option.some.inj h
    subst h1
    exact ⟨Pre.new_pre _, ac, rk, rfl⟩
  · simp at h

/-- info: 'Leangrep.RegexAutomata.Meta.Pre.ofAhoCorasick_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pre.ofAhoCorasick_some

/-- A `Pre` from `Pre.fromAlternationLiterals` holds (in its field `pre`) `Choice.fromRabinKarp rk` for
the packed searcher `rk` of the extracted literals, so its `find` is `rk.findAt` and its `prefix` is
`rk.matchAt` on the clipped range (P18.6h-prep's `Choice.fromRabinKarp_find` and `_prefix`). -/
theorem Pre.fromAlternationLiterals_spec (info : RegexInfo) (hirs : Array Hir) (pre : Pre)
    (h : Pre.fromAlternationLiterals info hirs = some pre) :
    ∃ (lits : Array ByteArray) (rk : RabinKarp),
      alternationLiterals info hirs = some lits ∧ RabinKarp.new lits = some rk ∧
      pre.pre = Leangrep.RegexAutomata.Util.Prefilter.Choice.fromRabinKarp rk ∧
      (∀ (hay : ByteArray) (span : Span), pre.pre.find hay span =
        (rk.findAt hay span.start (min span.end hay.size)).map fun m => (⟨m.start, m.stop⟩ : Span)) ∧
      (∀ (hay : ByteArray) (span : Span), pre.pre.«prefix» hay span =
        (rk.matchAt hay span.start (min span.end hay.size)).map fun m => (⟨m.start, m.stop⟩ : Span)) := by
  unfold Pre.fromAlternationLiterals at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨lits, hl, rk, hrk, h'⟩ := h
  have hp := (Pre.ofAhoCorasick_some _ pre h').1
  refine ⟨lits, rk, hl, hrk, hp, ?_, ?_⟩
  · intro hay span
    rw [hp]
    exact Leangrep.RegexAutomata.Util.Choice.fromRabinKarp_find lits rk hrk _ _ hay span
  · intro hay span
    rw [hp]
    exact Leangrep.RegexAutomata.Util.Choice.fromRabinKarp_prefix rk _ _ hay span

/-- info: 'Leangrep.RegexAutomata.Meta.Pre.fromAlternationLiterals_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Pre.fromAlternationLiterals_spec

/-- The statement of both: for a `Pre` from `Pre.fromAlternationLiterals`, the alternation's alternates
denote the literals `lits` and `find` returns exactly the span of the leftmost-first match of `lits`
on the clipped range. -/
theorem Pre.fromAlternationLiterals_find (info : RegexInfo) (hirs : Array Hir) (pre : Pre)
    (h : Pre.fromAlternationLiterals info hirs = some pre) :
    ∃ (hir : Hir) (alts : Array Hir) (lits : Array ByteArray), hirs = #[hir] ∧ hir.kind = .alternation alts ∧
      lits.size = alts.size ∧ 3000 ≤ alts.size ∧
      (∀ (i : Nat) (hi : i < alts.size) (hl : i < lits.size), AltDenotes alts[i] lits[i].toList) ∧
      ∀ (hay : ByteArray) (span : Span) (sp : Span),
        pre.pre.find hay span = some sp ↔
          ∃ m, IsLeftmostFirst lits hay span.start (min span.end hay.size) m ∧ sp = ⟨m.start, m.stop⟩ := by
  obtain ⟨lits, rk, hl, hrk, -, hfind, -⟩ := Pre.fromAlternationLiterals_spec info hirs pre h
  obtain ⟨hir, alts, h1, h2, h3, h4, h5⟩ := alternationLiterals_spec info hirs lits hl
  refine ⟨hir, alts, lits, h1, h2, h3, h4, h5, ?_⟩
  intro hay span sp
  rw [hfind hay span, Option.map_eq_some_iff]
  have hm : min (min span.end hay.size) hay.size = min span.end hay.size := by omega
  constructor
  · rintro ⟨m, hm', rfl⟩
    refine ⟨m, ?_, rfl⟩
    have := (findAt_spec lits rk hrk hay span.start (min span.end hay.size) m).mp hm'
    rwa [hm] at this
  · rintro ⟨m, hm', rfl⟩
    refine ⟨m, ?_, rfl⟩
    apply (findAt_spec lits rk hrk hay span.start (min span.end hay.size) m).mpr
    rwa [hm]

/-- info: 'Leangrep.RegexAutomata.Meta.Pre.fromAlternationLiterals_find' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Pre.fromAlternationLiterals_find

/-- P18.6i2: the `Pre` of a plain alternation never holds the rolling scan. -/
theorem Pre.fromAlternationLiterals_ahoCorasick (info : RegexInfo) (hirs : Array RegexSyntax.Hir) (pre : Pre)
    (h : Pre.fromAlternationLiterals info hirs = some pre) :
    ∃ ac rk, pre.pre = Util.Prefilter.Choice.ahoCorasick ac rk := by
  unfold Pre.fromAlternationLiterals at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨lits, hl, rk, hrk, h'⟩ := h
  obtain ⟨h1, ac, rk', h2⟩ := Pre.ofAhoCorasick_some _ pre h'
  exact ⟨ac, rk', h1.trans h2⟩

/-- info: 'Leangrep.RegexAutomata.Meta.Pre.fromAlternationLiterals_ahoCorasick' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Pre.fromAlternationLiterals_ahoCorasick

end Leangrep.RegexAutomata.Meta
