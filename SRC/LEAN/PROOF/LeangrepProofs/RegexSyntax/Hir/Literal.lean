import PROOF.LeangrepProofs.RegexSyntax.Hir
import CODE.Leangrep.RegexSyntax.Hir.Literal

/-!
# What the operations of a literal sequence keep (PLAN.md P20.10)

Proofs about `Leangrep/RegexSyntax/Hir/Literal.lean` (Rust: `regex-syntax-0.8.11/src/hir/literal.rs`):
`Seq`, its operations, `PreferenceTrie.minimize` and `Seq.optimizeByPreference`. They are the helpers
of P20.11 (`prefixes_sound`, `prefixes_exact`: regex-automata's `prefixes`) and of P20.12
(`extractUntagged_sound`: grep-regex's inner literals).

Two layers, because the preference trie breaks one clause of the invariant:
* **While extracting.** `Covers lits M` (the invariant of PLAN.md's task text): each match of the set
  `M` begins with one of the literals, and with an exact one only if that literal is the whole match.
  `Keeps old new` says an operation keeps every `Covers` (and every exact literal of `new` is, byte
  for byte, an exact literal of `old`). `makeInexact`, `keepFirstBytes`, `dedup` keep it; `union` and
  `crossForward` (and the extractor's `cross` and `union` with their limits) map `Covers` of the parts
  to `Covers` of the union and of the concatenation of the match sets.
* **After extraction.** `PreferenceTrie.minimize _ true` does not keep the exact clause: with
  `#[exact "a", exact "ab"]` it drops `"ab"` (an earlier literal is its prefix) and keeps `exact "a"`,
  a strict prefix of the match `"ab"` (`#eval` in PROGRESS.md session 283). What it keeps is
  `Refines old new`: every literal of `old` has a prefix in `new`, and every exact literal of `new` is
  an exact literal of `old`. `optimizeByPreference true` is a chain of `minimize`, `keepFirstBytes`
  and `dedup`, so it satisfies `Refines`, and so do prefix coverage (`PrefixCovers`) and
  "exact literals are matches" (`ExactIs`), which is all P20.11 needs after extraction.

Each statement about a `Seq` is stated as `SeqRel R s t`: if `t` is finite then so is `s`, and
`R` holds of their literal arrays. An infinite sequence satisfies every `SeqCovers` and `SeqExactIs`
(it says nothing), so the lemmas read as the operations do, with no case split on finiteness.

Main lemmas (the interface of P20.11 and P20.12):
* the relations: `Keeps.trans`, `Refines.trans`, `Keeps.refines`, `Keeps.covers`, `Refines.prefixCovers`,
  `ExactSub.exactIs` and their `SeqRel` forms (`SeqRel.covers`, `SeqRel.prefixCovers`, `SeqRel.exactIs`);
* extraction: `makeInexact_keeps`, `keepFirstBytes_keeps`, `dedup_keeps` (all `SeqRel Keeps`),
  `union_covers`/`union_exactIs`, `crossForward_covers`/`crossForward_exactIs`, `push_covers`/`push_exactIs`,
  the extractor's `Literal.Extractor.cross_covers`/`cross_exactIs`/`union_covers`/`union_exactIs`/
  `enforceLiteralLen_keeps` for `kind = .prefix`, and for the extractor's `break` on an inexact sequence
  `isInexact_iff`, `SeqCovers.of_isInexact` and `makeInexact_covers` (a sequence of inexact literals
  covers every extension of what it covers); `isExact_iff`, `empty_*` and `singleton_*` are the base cases;
* after extraction: `insert_spec` (the preference trie's `insert`: by a ghost labelling of its states, a
  rejected literal has an earlier kept literal as a prefix), `minimize_refines` (`minimize _ true`),
  `optimizeByPreference_refines` and `optimizeForPrefixByPreference_refines` (`SeqRel Refines`: the
  heuristics are a chain of `minimize`, `keepFirstBytes` and `dedup`; `longestCommonPrefix`, `rank` and
  the poisonous check are only branch conditions, so they are never unfolded).

P20.11 adds the extractor's induction (the end of the file; Rust's `Extractor::extract`, `kind = .prefix`).
`spanBytes hay s e` is the haystack's bytes from `s` to `e`, `MR hay R` the match set of a relation `R` on spans.
`Literal.Extractor.extract_covers`: for a `WF` HIR, `SeqCovers (extract h) (MR hay (Matches lm hay hs h))`, by
induction on `WF` with one lemma per loop of the extractor (`extractConcat_covers`, `extractAlternation_covers`,
`extractRepetition_covers`, and `extractClassBytes_spec`/`extractClassUnicode_spec` for the class loops, by `AllExact`).
`Literal.Extractor.extract_exactIs`: with an empty look set (`concat_lookSet`, `alternation_lookSet`,
`repetition_lookSet`, `look_lookSet`), `SeqExactIs (extract h) (Everywhere h)`: an exact literal's bytes, wherever they
stand in a haystack, are a match of `h` (`EverySeq`, `EveryRep`, `EveryR` for concatenations and repetitions).

Not covered, as not needed: `Seq.sort`, `crossReverse`, `keepLastBytes`, the suffix side and
`optimizeByPreference false` (suffix extraction and `MatchKind.all` are in no statement of the phase).
-/
namespace Leangrep.RegexSyntax.Hir
open Leangrep.RegexAutomata.Util.Look (LookMatcher)
open Leangrep.RegexSyntax.Hir.Literal (Seq Extractor PreferenceTrie)

/-- What a finite literal sequence says of a set of matches `M` (start, bytes): each match begins with
one of the literals, and with an exact one only if that literal is the whole match. -/
def Covers (lits : Array Hir.Literal.Literal) (M : Nat → List UInt8 → Prop) : Prop :=
  ∀ s w, M s w → ∃ lit ∈ lits.toList, lit.bytes.data.toList <+: w ∧ (lit.exact → lit.bytes.data.toList = w)

/-- The prefix half of `Covers`: each match begins with one of the literals. -/
def PrefixCovers (lits : Array Hir.Literal.Literal) (M : Nat → List UInt8 → Prop) : Prop :=
  ∀ s w, M s w → ∃ lit ∈ lits.toList, lit.bytes.data.toList <+: w

/-- Every exact literal's bytes satisfy `P` (P20.11: "an occurrence of it is a match"). -/
def ExactIs (lits : Array Hir.Literal.Literal) (P : List UInt8 → Prop) : Prop :=
  ∀ lit ∈ lits.toList, lit.exact = true → P lit.bytes.data.toList

/-- `new` keeps every literal of `old` in a form that is `Covers`-preserving: a prefix of it, exact only
if it is the same exact literal. -/
def Finer (old new : Array Hir.Literal.Literal) : Prop :=
  ∀ l ∈ old.toList, ∃ l' ∈ new.toList, l'.bytes.data.toList <+: l.bytes.data.toList ∧
    (l'.exact = true → l.exact = true ∧ l'.bytes.data.toList = l.bytes.data.toList)

/-- Every exact literal of `new` is, byte for byte, an exact literal of `old`. -/
def ExactSub (old new : Array Hir.Literal.Literal) : Prop :=
  ∀ l' ∈ new.toList, l'.exact = true → ∃ l ∈ old.toList, l.exact = true ∧ l.bytes.data.toList = l'.bytes.data.toList

/-- What the operations used while extracting keep. -/
def Keeps (old new : Array Hir.Literal.Literal) : Prop := Finer old new ∧ ExactSub old new

/-- What `optimizeByPreference` keeps (the trie breaks `Finer`'s exact clause): every literal of
`old` has a prefix in `new`, and every exact literal of `new` is an exact literal of `old`. -/
def Refines (old new : Array Hir.Literal.Literal) : Prop :=
  (∀ l ∈ old.toList, ∃ l' ∈ new.toList, l'.bytes.data.toList <+: l.bytes.data.toList) ∧ ExactSub old new

/-- `t` is finite only if `s` is, and then `R` relates their literals. -/
def SeqRel (R : Array Hir.Literal.Literal → Array Hir.Literal.Literal → Prop) (s t : Seq) : Prop :=
  ∀ l', t.literals = some l' → ∃ l, s.literals = some l ∧ R l l'

def SeqCovers (s : Seq) (M : Nat → List UInt8 → Prop) : Prop :=
  ∀ l, s.literals = some l → Covers l M

def SeqPrefixCovers (s : Seq) (M : Nat → List UInt8 → Prop) : Prop :=
  ∀ l, s.literals = some l → PrefixCovers l M

def SeqExactIs (s : Seq) (P : List UInt8 → Prop) : Prop :=
  ∀ l, s.literals = some l → ExactIs l P

section algebra
variable {old mid new : Array Hir.Literal.Literal} {M M' : Nat → List UInt8 → Prop} {P Q : List UInt8 → Prop}

theorem Covers.prefixCovers (h : Covers old M) : PrefixCovers old M := by
  intro s w hm
  obtain ⟨l, hl, hp, _⟩ := h s w hm
  exact ⟨l, hl, hp⟩

theorem Covers.mono (h : Covers old M) (hM : ∀ s w, M' s w → M s w) : Covers old M' :=
  fun s w hm => h s w (hM s w hm)

theorem PrefixCovers.mono (h : PrefixCovers old M) (hM : ∀ s w, M' s w → M s w) : PrefixCovers old M' :=
  fun s w hm => h s w (hM s w hm)

theorem ExactIs.mono (h : ExactIs old P) (hP : ∀ w, P w → Q w) : ExactIs old Q :=
  fun l hl he => hP _ (h l hl he)

theorem Finer.refl (a : Array Hir.Literal.Literal) : Finer a a :=
  fun l hl => ⟨l, hl, List.prefix_refl _, fun he => ⟨he, rfl⟩⟩

theorem ExactSub.refl (a : Array Hir.Literal.Literal) : ExactSub a a :=
  fun l hl he => ⟨l, hl, he, rfl⟩

theorem Keeps.refl (a : Array Hir.Literal.Literal) : Keeps a a := ⟨Finer.refl a, ExactSub.refl a⟩

theorem Finer.trans (h1 : Finer old mid) (h2 : Finer mid new) : Finer old new := by
  intro l hl
  obtain ⟨m, hm, hp, hx⟩ := h1 l hl
  obtain ⟨n, hn, hp', hx'⟩ := h2 m hm
  refine ⟨n, hn, hp'.trans hp, fun he => ?_⟩
  obtain ⟨hme, hmb⟩ := hx' he
  obtain ⟨hle, hlb⟩ := hx hme
  exact ⟨hle, hmb.trans hlb⟩

theorem ExactSub.trans (h1 : ExactSub old mid) (h2 : ExactSub mid new) : ExactSub old new := by
  intro n hn he
  obtain ⟨m, hm, hme, hmb⟩ := h2 n hn he
  obtain ⟨l, hl, hle, hlb⟩ := h1 m hm hme
  exact ⟨l, hl, hle, hlb.trans hmb⟩

theorem Keeps.trans (h1 : Keeps old mid) (h2 : Keeps mid new) : Keeps old new :=
  ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

/-- info: 'Leangrep.RegexSyntax.Hir.Keeps.trans' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Keeps.trans

theorem Refines.trans (h1 : Refines old mid) (h2 : Refines mid new) : Refines old new := by
  refine ⟨fun l hl => ?_, h1.2.trans h2.2⟩
  obtain ⟨m, hm, hp⟩ := h1.1 l hl
  obtain ⟨n, hn, hp'⟩ := h2.1 m hm
  exact ⟨n, hn, hp'.trans hp⟩

/-- info: 'Leangrep.RegexSyntax.Hir.Refines.trans' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Refines.trans

theorem Refines.refl (a : Array Hir.Literal.Literal) : Refines a a :=
  ⟨fun l hl => ⟨l, hl, List.prefix_refl _⟩, ExactSub.refl a⟩

theorem Keeps.refines (h : Keeps old new) : Refines old new :=
  ⟨fun l hl => by
    obtain ⟨l', hl', hp, _⟩ := h.1 l hl
    exact ⟨l', hl', hp⟩, h.2⟩

/-- info: 'Leangrep.RegexSyntax.Hir.Keeps.refines' does not depend on any axioms -/
#guard_msgs in
#print axioms Keeps.refines

theorem Keeps.covers (h : Keeps old new) (hc : Covers old M) : Covers new M := by
  intro s w hm
  obtain ⟨l, hl, hp, hx⟩ := hc s w hm
  obtain ⟨l', hl', hp', hx'⟩ := h.1 l hl
  refine ⟨l', hl', hp'.trans hp, fun he => ?_⟩
  obtain ⟨hle, hlb⟩ := hx' he
  exact hlb.trans (hx hle)

/-- info: 'Leangrep.RegexSyntax.Hir.Keeps.covers' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Keeps.covers

theorem Refines.prefixCovers (h : Refines old new) (hc : PrefixCovers old M) : PrefixCovers new M := by
  intro s w hm
  obtain ⟨l, hl, hp⟩ := hc s w hm
  obtain ⟨l', hl', hp'⟩ := h.1 l hl
  exact ⟨l', hl', hp'.trans hp⟩

/-- info: 'Leangrep.RegexSyntax.Hir.Refines.prefixCovers' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Refines.prefixCovers

theorem ExactSub.exactIs (h : ExactSub old new) (hc : ExactIs old P) : ExactIs new P := by
  intro l' hl' he
  obtain ⟨l, hl, hle, hlb⟩ := h l' hl' he
  exact hlb ▸ hc l hl hle

/-- info: 'Leangrep.RegexSyntax.Hir.ExactSub.exactIs' does not depend on any axioms -/
#guard_msgs in
#print axioms ExactSub.exactIs

theorem SeqRel.trans {R : Array Hir.Literal.Literal → Array Hir.Literal.Literal → Prop}
    (hR : ∀ {a b c}, R a b → R b c → R a c) {s t u : Seq} (h1 : SeqRel R s t) (h2 : SeqRel R t u) :
    SeqRel R s u := by
  intro l' hl'
  obtain ⟨m, hm, hmn⟩ := h2 l' hl'
  obtain ⟨l, hl, hlm⟩ := h1 m hm
  exact ⟨l, hl, hR hlm hmn⟩

/-- info: 'Leangrep.RegexSyntax.Hir.SeqRel.trans' does not depend on any axioms -/
#guard_msgs in
#print axioms SeqRel.trans

theorem SeqRel.refl {R : Array Hir.Literal.Literal → Array Hir.Literal.Literal → Prop}
    (hR : ∀ a, R a a) (s : Seq) : SeqRel R s s :=
  fun l' hl' => ⟨l', hl', hR l'⟩

theorem SeqRel.mono {R R' : Array Hir.Literal.Literal → Array Hir.Literal.Literal → Prop}
    (hR : ∀ {a b}, R a b → R' a b) {s t : Seq} (h : SeqRel R s t) : SeqRel R' s t := by
  intro l' hl'
  obtain ⟨l, hl, hr⟩ := h l' hl'
  exact ⟨l, hl, hR hr⟩

theorem SeqRel.covers {s t : Seq} (h : SeqRel Keeps s t) (hc : SeqCovers s M) : SeqCovers t M := by
  intro l' hl'
  obtain ⟨l, hl, hk⟩ := h l' hl'
  exact hk.covers (hc l hl)

/-- info: 'Leangrep.RegexSyntax.Hir.SeqRel.covers' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SeqRel.covers

theorem SeqRel.prefixCovers {s t : Seq} (h : SeqRel Refines s t) (hc : SeqPrefixCovers s M) :
    SeqPrefixCovers t M := by
  intro l' hl'
  obtain ⟨l, hl, hk⟩ := h l' hl'
  exact hk.prefixCovers (hc l hl)

/-- info: 'Leangrep.RegexSyntax.Hir.SeqRel.prefixCovers' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SeqRel.prefixCovers

theorem SeqRel.exactIs {s t : Seq} (h : SeqRel Refines s t) (hc : SeqExactIs s P) : SeqExactIs t P := by
  intro l' hl'
  obtain ⟨l, hl, hk⟩ := h l' hl'
  exact hk.2.exactIs (hc l hl)

/-- info: 'Leangrep.RegexSyntax.Hir.SeqRel.exactIs' does not depend on any axioms -/
#guard_msgs in
#print axioms SeqRel.exactIs

theorem SeqRel.keeps_refines {s t : Seq} (h : SeqRel Keeps s t) : SeqRel Refines s t :=
  h.mono Keeps.refines

/-- info: 'Leangrep.RegexSyntax.Hir.SeqRel.keeps_refines' does not depend on any axioms -/
#guard_msgs in
#print axioms SeqRel.keeps_refines

theorem SeqCovers.mono {s : Seq} (h : SeqCovers s M) (hM : ∀ st w, M' st w → M st w) : SeqCovers s M' :=
  fun l hl => (h l hl).mono hM

theorem SeqCovers.prefixCovers {s : Seq} (h : SeqCovers s M) : SeqPrefixCovers s M :=
  fun l hl => (h l hl).prefixCovers

theorem SeqExactIs.mono {s : Seq} (h : SeqExactIs s P) (hP : ∀ w, P w → Q w) : SeqExactIs s Q :=
  fun l hl => (h l hl).mono hP

end algebra

section ops
open Leangrep.RegexSyntax.Hir.Literal

theorem keeps_map (g : Hir.Literal.Literal → Hir.Literal.Literal) (l : Array Hir.Literal.Literal)
    (hp : ∀ x, (g x).bytes.data.toList <+: x.bytes.data.toList)
    (he : ∀ x, (g x).exact = true → (g x).bytes.data.toList = x.bytes.data.toList ∧ x.exact = true) :
    Keeps l (l.map g) := by
  constructor
  · intro x hx
    refine ⟨g x, ?_, hp x, fun h => ?_⟩
    · rw [Array.toList_map]; exact List.mem_map_of_mem hx
    · obtain ⟨a, b⟩ := he x h; exact ⟨b, a⟩
  · intro y hy hex
    rw [Array.toList_map, List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨a, b⟩ := he x hex
    exact ⟨x, hx, b, a.symm⟩

theorem keepFirstBytes_prefix (l : Hir.Literal.Literal) (n : Nat) :
    (l.keepFirstBytes n).bytes.data.toList <+: l.bytes.data.toList := by
  unfold Literal.Literal.keepFirstBytes
  split
  · exact List.prefix_refl _
  · simp [ByteArray.data_extract, Array.toList_extract]
    exact List.take_prefix _ _

theorem keepFirstBytes_exact (l : Hir.Literal.Literal) (n : Nat) (h : (l.keepFirstBytes n).exact = true) :
    l.keepFirstBytes n = l := by
  by_cases hn : n ≥ l.len
  · simp [Literal.Literal.keepFirstBytes, hn]
  · simp [Literal.Literal.keepFirstBytes, hn] at h

theorem seqRel_map (g : Hir.Literal.Literal → Hir.Literal.Literal) (s : Seq)
    (hp : ∀ x, (g x).bytes.data.toList <+: x.bytes.data.toList)
    (he : ∀ x, (g x).exact = true → (g x).bytes.data.toList = x.bytes.data.toList ∧ x.exact = true) :
    SeqRel Keeps s ⟨s.literals.map (·.map g)⟩ := by
  intro l' hl'
  cases hs : s.literals with
  | none => simp [hs] at hl'
  | some l =>
    simp only [hs, Option.map_some, Option.some.injEq] at hl'
    exact ⟨l, rfl, hl' ▸ keeps_map g l hp he⟩

/-- `Seq.makeInexact` keeps `Covers`: dropping exactness only weakens the exact clause. -/
theorem makeInexact_keeps (s : Seq) : SeqRel Keeps s s.makeInexact :=
  seqRel_map (fun x => x.makeInexact) s (fun _ => List.prefix_refl _) (fun x h => by simp [Literal.Literal.makeInexact] at h)

/-- info: 'Leangrep.RegexSyntax.Hir.makeInexact_keeps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms makeInexact_keeps

/-- `Seq.keepFirstBytes` keeps `Covers`: a trimmed literal becomes inexact. -/
theorem keepFirstBytes_keeps (s : Seq) (n : Nat) : SeqRel Keeps s (s.keepFirstBytes n) :=
  seqRel_map (fun x => x.keepFirstBytes n) s (keepFirstBytes_prefix · n)
    (fun x h => by rw [keepFirstBytes_exact x n h]; exact ⟨rfl, by rw [← keepFirstBytes_exact x n h]; exact h⟩)

/-- info: 'Leangrep.RegexSyntax.Hir.keepFirstBytes_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms keepFirstBytes_keeps

/-- Replacing the last element: what stays, and what is new. -/
theorem mem_set_last {α : Type} (out : Array α) (prev m : α) (hb : out.back? = some prev) :
    (∀ y ∈ (out.set! (out.size - 1) m).toList, y = m ∨ y ∈ out.toList) ∧
    (∀ y ∈ out.toList, y = prev ∨ y ∈ (out.set! (out.size - 1) m).toList) ∧
    m ∈ (out.set! (out.size - 1) m).toList := by
  rw [Array.back?_eq_getElem?] at hb
  have hlt : out.size - 1 < out.size := by
    rcases Nat.lt_or_ge (out.size - 1) out.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hb; cases hb
  have hget : out[out.size - 1] = prev := by
    rw [Array.getElem?_eq_getElem hlt] at hb
    exact Option.some.inj hb
  rw [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds]
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    rcases List.mem_or_eq_of_mem_set hy with h | h
    · exact Or.inr h
    · exact Or.inl h
  · intro y hy
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    by_cases hjj : j = out.size - 1
    · left; subst hjj; simpa using hget
    · right
      apply List.mem_of_getElem (i := j) (h := by simpa using hj)
      rw [List.getElem_set_ne (by omega)]
  · exact List.mem_set (by simpa using hlt) m

/-- One step of `Seq.dedup`'s fold: merge `lit` into the last literal when their bytes agree. -/
def dedupStep (out : Array Hir.Literal.Literal) (lit : Hir.Literal.Literal) : Array Hir.Literal.Literal :=
  match out.back? with
  | some prev =>
    if prev.bytes.data == lit.bytes.data then
      out.set! (out.size - 1) { prev with exact := prev.exact && lit.exact }
    else out.push lit
  | none => out.push lit

/-- `dedup` relates the literals bytes for bytes: each source has a result with its bytes and no more
exactness, and each result has a source likewise. -/
def DedupRel (S : List Hir.Literal.Literal) (T : List Hir.Literal.Literal) : Prop :=
  (∀ x ∈ S, ∃ y ∈ T, y.bytes.data.toList = x.bytes.data.toList ∧ (y.exact = true → x.exact = true)) ∧
  (∀ y ∈ T, ∃ x ∈ S, x.bytes.data.toList = y.bytes.data.toList ∧ (y.exact = true → x.exact = true))

theorem dedupStep_rel (S : List Hir.Literal.Literal) (out : Array Hir.Literal.Literal)
    (a : Hir.Literal.Literal) (h : DedupRel S out.toList) :
    DedupRel (S ++ [a]) (dedupStep out a).toList := by
  unfold dedupStep
  cases hb : out.back? with
  | none =>
    simp only [Array.toList_push]
    constructor
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨y, hy, e⟩ := h.1 x hx
        exact ⟨y, List.mem_append_left _ hy, e⟩
      · have : x = a := by simpa using hx
        subst this
        exact ⟨x, by simp, rfl, id⟩
    · intro y hy
      rcases List.mem_append.1 hy with hy | hy
      · obtain ⟨x, hx, e⟩ := h.2 y hy
        exact ⟨x, List.mem_append_left _ hx, e⟩
      · have : y = a := by simpa using hy
        subst this
        exact ⟨y, by simp, rfl, id⟩
  | some prev =>
    by_cases hbeq : (prev.bytes.data == a.bytes.data) = true
    · dsimp only
      simp only [hbeq, ↓reduceIte]
      obtain ⟨h1, h2, h3⟩ := mem_set_last out prev { prev with exact := prev.exact && a.exact } hb
      have hbytes : prev.bytes.data.toList = a.bytes.data.toList := by
        rw [beq_iff_eq.1 hbeq]
      constructor
      · intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · obtain ⟨y, hy, e1, e2⟩ := h.1 x hx
          rcases h2 y hy with rfl | hy'
          · exact ⟨_, h3, e1, fun he => e2 (by simp at he; exact he.1)⟩
          · exact ⟨y, hy', e1, e2⟩
        · have : x = a := by simpa using hx
          subst this
          exact ⟨_, h3, hbytes, fun he => by simp at he; exact he.2⟩
      · intro y hy
        rcases h1 y hy with rfl | hy'
        · exact ⟨a, by simp, hbytes.symm, fun he => by simp at he; exact he.2⟩
        · obtain ⟨x, hx, e⟩ := h.2 y hy'
          exact ⟨x, List.mem_append_left _ hx, e⟩
    · have hbf : (prev.bytes.data == a.bytes.data) = false := by simpa using hbeq
      dsimp only
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, Array.toList_push]
      constructor
      · intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · obtain ⟨y, hy, e⟩ := h.1 x hx
          exact ⟨y, List.mem_append_left _ hy, e⟩
        · have : x = a := by simpa using hx
          subst this
          exact ⟨x, by simp, rfl, id⟩
      · intro y hy
        rcases List.mem_append.1 hy with hy | hy
        · obtain ⟨x, hx, e⟩ := h.2 y hy
          exact ⟨x, List.mem_append_left _ hx, e⟩
        · have : y = a := by simpa using hy
          subst this
          exact ⟨y, by simp, rfl, id⟩

theorem dedup_fold (l : List Hir.Literal.Literal) : ∀ (S : List Hir.Literal.Literal) (out : Array Hir.Literal.Literal),
    DedupRel S out.toList → DedupRel (S ++ l) (l.foldl dedupStep out).toList := by
  induction l with
  | nil => intro S out h; simpa using h
  | cons a l ih =>
    intro S out h
    have := ih (S ++ [a]) (dedupStep out a) (dedupStep_rel S out a h)
    simpa [List.append_assoc] using this

theorem DedupRel.keeps {old new : Array Hir.Literal.Literal} (h : DedupRel old.toList new.toList) : Keeps old new := by
  constructor
  · intro x hx
    obtain ⟨y, hy, e1, e2⟩ := h.1 x hx
    exact ⟨y, hy, e1 ▸ List.prefix_refl _, fun he => ⟨e2 he, e1⟩⟩
  · intro y hy he
    obtain ⟨x, hx, e1, e2⟩ := h.2 y hy
    exact ⟨x, hx, e2 he, e1⟩

/-- `Seq.dedup` keeps `Covers` and exactness: it only merges adjacent literals with equal bytes. -/
theorem dedup_keeps (s : Seq) : SeqRel Keeps s s.dedup := by
  intro l' hl'
  cases hs : s.literals with
  | none => simp [Seq.dedup, hs] at hl'
  | some lits =>
    simp only [Seq.dedup, hs, Option.map_some, Option.some.injEq] at hl'
    have e : Array.foldl dedupStep #[] lits = l' := hl'
    rw [← Array.foldl_toList] at e
    refine ⟨lits, rfl, DedupRel.keeps ?_⟩
    have := dedup_fold lits.toList [] #[] ⟨by simp, by simp⟩
    rw [e] at this
    simpa using this

/-- info: 'Leangrep.RegexSyntax.Hir.dedup_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dedup_keeps

theorem union_rel {s o : Seq} {l : Array Hir.Literal.Literal} (h : (s.union o).literals = some l) :
    ∃ l1 l2 l0, s.literals = some l1 ∧ o.literals = some l2 ∧ l0 = l1 ++ l2 ∧ Keeps l0 l := by
  unfold Seq.union at h
  cases ho : o.literals with
  | none => simp [ho, Seq.infinite] at h
  | some l2 =>
    cases hs : s.literals with
    | none => simp [ho, hs] at h
    | some l1 =>
      simp only [ho, hs] at h
      obtain ⟨l0, hl0, hk⟩ := dedup_keeps ⟨some (l1 ++ l2)⟩ l h
      simp only [Option.some.injEq] at hl0
      exact ⟨l1, l2, l0, rfl, rfl, hl0.symm, hk⟩

/-- `Seq.union`: the union of two finite sequences covers the union of their match sets. -/
theorem union_covers {s o : Seq} {M M1 M2 : Nat → List UInt8 → Prop} (h1 : SeqCovers s M1)
    (h2 : SeqCovers o M2) (hM : ∀ st w, M st w → M1 st w ∨ M2 st w) : SeqCovers (s.union o) M := by
  intro l hl
  obtain ⟨l1, l2, l0, hs, ho, rfl, hk⟩ := union_rel hl
  refine hk.covers ?_
  intro st w hm
  rcases hM st w hm with h | h
  · obtain ⟨x, hx, e⟩ := h1 l1 hs st w h
    exact ⟨x, by simp [Array.toList_append, hx], e⟩
  · obtain ⟨x, hx, e⟩ := h2 l2 ho st w h
    exact ⟨x, by simp [Array.toList_append, hx], e⟩

/-- info: 'Leangrep.RegexSyntax.Hir.union_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms union_covers

/-- `Seq.union`: an exact literal of the union is an exact literal of one of the two. -/
theorem union_exactIs {s o : Seq} {P1 P2 : List UInt8 → Prop} (h1 : SeqExactIs s P1)
    (h2 : SeqExactIs o P2) : SeqExactIs (s.union o) (fun w => P1 w ∨ P2 w) := by
  intro l hl
  obtain ⟨l1, l2, l0, hs, ho, rfl, hk⟩ := union_rel hl
  refine hk.2.exactIs ?_
  intro x hx he
  have hx' : x ∈ l1.toList ∨ x ∈ l2.toList := by simpa [Array.toList_append] using hx
  rcases hx' with hx | hx
  · exact Or.inl (h1 l1 hs x hx he)
  · exact Or.inr (h2 l2 ho x hx he)

/-- info: 'Leangrep.RegexSyntax.Hir.union_exactIs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms union_exactIs

/-- The literal `crossForward` builds from an exact `a` of `self` and a `b` of `other`. -/
def crossLit (a b : Hir.Literal.Literal) : Hir.Literal.Literal :=
  let newlit := ((Literal.Literal.exact? .empty).extend a).extend b
  if !b.isExact then newlit.makeInexact else newlit

/-- What `crossForward` pushes for one literal `a` of `self`. -/
def crossList (lits2 : Array Hir.Literal.Literal) (a : Hir.Literal.Literal) : List Hir.Literal.Literal :=
  if a.exact = true then lits2.toList.map (crossLit a) else [a]

theorem crossLit_spec (a b : Hir.Literal.Literal) :
    (crossLit a b).bytes.data.toList = a.bytes.data.toList ++ b.bytes.data.toList ∧
      (crossLit a b).exact = b.exact := by
  unfold crossLit
  cases hb : b.exact <;>
    simp [Literal.Literal.extend, Literal.Literal.exact?, Literal.Literal.makeInexact,
      Literal.Literal.isExact, hb, ByteArray.data_append]

/-- `crossForward`'s nested fold, as a list. -/
theorem crossOut_toList (lits1 lits2 : Array Hir.Literal.Literal) :
    (lits1.foldl (init := Array.mkEmpty (lits1.size * lits2.size)) fun out selflit =>
      if !selflit.isExact then out.push selflit
      else lits2.foldl (init := out) fun out otherlit =>
        let newlit := ((Literal.Literal.exact? .empty).extend selflit).extend otherlit
        out.push (if !otherlit.isExact then newlit.makeInexact else newlit)).toList =
      lits1.toList.flatMap (crossList lits2) := by
  rw [← Array.foldl_toList]
  suffices H : ∀ (L : List Hir.Literal.Literal) (out : Array Hir.Literal.Literal),
      (L.foldl (fun out selflit =>
        if !selflit.isExact then out.push selflit
        else lits2.foldl (init := out) fun out otherlit =>
          let newlit := ((Literal.Literal.exact? .empty).extend selflit).extend otherlit
          out.push (if !otherlit.isExact then newlit.makeInexact else newlit)) out).toList =
        out.toList ++ L.flatMap (crossList lits2) by
    simpa using H lits1.toList (Array.mkEmpty (lits1.size * lits2.size))
  intro L
  induction L with
  | nil => intro out; simp
  | cons a L ih =>
    intro out
    rw [List.foldl_cons, ih]
    cases ha : a.exact with
    | false =>
      simp [crossList, Literal.Literal.isExact, ha]
    | true =>
      have inner : ∀ (L2 : List Hir.Literal.Literal) (o : Array Hir.Literal.Literal),
          (L2.foldl (fun out otherlit =>
            let newlit := ((Literal.Literal.exact? .empty).extend a).extend otherlit
            out.push (if !otherlit.isExact then newlit.makeInexact else newlit)) o).toList =
            o.toList ++ L2.map (crossLit a) := by
        intro L2
        induction L2 with
        | nil => intro o; simp
        | cons b L2 ih2 => intro o; rw [List.foldl_cons, ih2]; simp [crossLit]
      have hc : crossList lits2 a = lits2.toList.map (crossLit a) := by simp [crossList, ha]
      have hx : (!a.isExact) = false := by simp [Literal.Literal.isExact, ha]
      simp only [hx, Bool.false_eq_true, ↓reduceIte, ← Array.foldl_toList]
      rw [inner, List.flatMap_cons, hc, List.append_assoc]

theorem crossForward_cases {s o : Seq} {l : Array Hir.Literal.Literal}
    (h : (s.crossForward o).literals = some l) :
    (o.literals = none ∧ s.makeInexact.literals = some l) ∨
    ∃ l1 l2 l0, s.literals = some l1 ∧ o.literals = some l2 ∧
      l0.toList = l1.toList.flatMap (crossList l2) ∧ Keeps l0 l := by
  unfold Seq.crossForward Seq.crossPreamble at h
  cases ho : o.literals with
  | none =>
    simp only [ho] at h
    left
    refine ⟨rfl, ?_⟩
    split at h
    · simp [Seq.infinite] at h
    · exact h
  | some l2 =>
    cases hs : s.literals with
    | none => simp [ho, hs] at h
    | some l1 =>
      simp only [ho, hs] at h
      right
      obtain ⟨l0, hl0, hk⟩ := dedup_keeps _ l h
      simp only [Option.some.injEq] at hl0
      exact ⟨l1, l2, l0, rfl, rfl, hl0 ▸ crossOut_toList l1 l2, hk⟩

theorem makeInexact_lits {s : Seq} {l : Array Hir.Literal.Literal} (h : s.makeInexact.literals = some l) :
    ∀ x ∈ l.toList, x.exact = false := by
  intro x hx
  cases hs : s.literals with
  | none => simp [Seq.makeInexact, hs] at h
  | some l1 =>
    simp only [Seq.makeInexact, hs, Option.map_some, Option.some.injEq] at h
    subst h
    rw [Array.toList_map, List.mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx
    rfl

/-- `Seq.crossForward`: the cross of two sequences covers the concatenation of their match sets.
`other` may be infinite (it then says nothing; the result is `self.makeInexact`, which needs nothing
of the second factor). The second factor of a match starts after the first. -/
theorem crossForward_covers {s o : Seq} {M M1 M2 : Nat → List UInt8 → Prop} (h1 : SeqCovers s M1)
    (h2 : SeqCovers o M2)
    (hM : ∀ st w, M st w → ∃ w1 w2, w = w1 ++ w2 ∧ M1 st w1 ∧ M2 (st + w1.length) w2) :
    SeqCovers (s.crossForward o) M := by
  intro l hl
  rcases crossForward_cases hl with ⟨ho, hmi⟩ | ⟨l1, l2, l0, hs, ho, hl0, hk⟩
  · -- `other` is infinite
    have hs' : ∃ l1, s.literals = some l1 ∧ Keeps l1 l := by
      obtain ⟨l1, hl1, hk⟩ := makeInexact_keeps s l hmi
      exact ⟨l1, hl1, hk⟩
    obtain ⟨l1, hs, hk⟩ := hs'
    have hin := makeInexact_lits hmi
    intro st w hm
    obtain ⟨w1, w2, rfl, hm1, _⟩ := hM st w hm
    obtain ⟨a, ha, hp, _⟩ := h1 l1 hs st w1 hm1
    obtain ⟨x, hx, hp', _⟩ := hk.1 a ha
    refine ⟨x, hx, (hp'.trans hp).trans (List.prefix_append _ _), fun he => ?_⟩
    rw [hin x hx] at he
    cases he
  · refine hk.covers ?_
    intro st w hm
    obtain ⟨w1, w2, rfl, hm1, hm2⟩ := hM st w hm
    obtain ⟨a, ha, hp, hx⟩ := h1 l1 hs st w1 hm1
    cases hae : a.exact with
    | false =>
      refine ⟨a, ?_, (hp.trans (List.prefix_append _ _)), fun he => ?_⟩
      · have : a ∈ l0.toList := by
          rw [hl0, List.mem_flatMap]
          exact ⟨a, ha, by simp [crossList, hae]⟩
        exact this
      · rw [hae] at he; cases he
    | true =>
      obtain ⟨b, hb, hpb, hxb⟩ := h2 l2 ho (st + w1.length) w2 hm2
      have hy : crossLit a b ∈ l0.toList := by
        rw [hl0, List.mem_flatMap]
        exact ⟨a, ha, by simp only [crossList, hae, ↓reduceIte]; exact List.mem_map_of_mem hb⟩
      obtain ⟨e1, e2⟩ := crossLit_spec a b
      refine ⟨crossLit a b, hy, ?_, fun he => ?_⟩
      · rw [e1, hx hae]
        obtain ⟨t, ht⟩ := hpb
        exact ⟨t, by rw [List.append_assoc, ht]⟩
      · rw [e1, hx hae, hxb (e2 ▸ he)]

/-- info: 'Leangrep.RegexSyntax.Hir.crossForward_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms crossForward_covers

/-- `Seq.crossForward`: an exact literal of the cross is an exact literal of `self` followed by an exact
literal of `other`. -/
theorem crossForward_exactIs {s o : Seq} {P1 P2 : List UInt8 → Prop} (h1 : SeqExactIs s P1)
    (h2 : SeqExactIs o P2) :
    SeqExactIs (s.crossForward o) (fun w => ∃ w1 w2, w = w1 ++ w2 ∧ P1 w1 ∧ P2 w2) := by
  intro l hl
  rcases crossForward_cases hl with ⟨ho, hmi⟩ | ⟨l1, l2, l0, hs, ho, hl0, hk⟩
  · intro x hx he
    rw [makeInexact_lits hmi x hx] at he
    cases he
  · refine hk.2.exactIs ?_
    intro y hy he
    rw [hl0, List.mem_flatMap] at hy
    obtain ⟨a, ha, hya⟩ := hy
    cases hae : a.exact with
    | false =>
      simp only [crossList, hae, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hya
      subst hya
      rw [hae] at he; cases he
    | true =>
      simp only [crossList, hae, ↓reduceIte, List.mem_map] at hya
      obtain ⟨b, hb, rfl⟩ := hya
      obtain ⟨e1, e2⟩ := crossLit_spec a b
      exact ⟨a.bytes.data.toList, b.bytes.data.toList, e1, h1 l1 hs a ha hae, h2 l2 ho b hb (e2 ▸ he)⟩

/-- info: 'Leangrep.RegexSyntax.Hir.crossForward_exactIs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms crossForward_exactIs

theorem isInexact_iff (s : Seq) :
    s.isInexact = true ↔ ∀ l, s.literals = some l → ∀ x ∈ l.toList, x.exact = false := by
  cases hs : s.literals with
  | none => simp [Seq.isInexact, hs]
  | some l =>
    simp only [Seq.isInexact, hs, Option.all_some, Array.all_eq_true_iff_forall_mem, Option.some.injEq,
      forall_eq', Array.mem_toList_iff]
    constructor
    · intro h x hx; simpa [Literal.Literal.isExact] using h x hx
    · intro h x hx; simp [Literal.Literal.isExact, h x hx]

/-- info: 'Leangrep.RegexSyntax.Hir.isInexact_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms isInexact_iff

theorem infinite_covers (M : Nat → List UInt8 → Prop) : SeqCovers Seq.infinite M := by
  intro l hl; simp [Seq.infinite] at hl

theorem infinite_exactIs (P : List UInt8 → Prop) : SeqExactIs Seq.infinite P := by
  intro l hl; simp [Seq.infinite] at hl

/-- An inexact literal covers every extension of a match it covers. -/
theorem Covers.of_inexact {lits : Array Hir.Literal.Literal} {M M' : Nat → List UInt8 → Prop}
    (h : Covers lits M) (hin : ∀ x ∈ lits.toList, x.exact = false)
    (hM : ∀ st w, M' st w → ∃ w1, w1 <+: w ∧ M st w1) : Covers lits M' := by
  intro st w hm
  obtain ⟨w1, hp, hm1⟩ := hM st w hm
  obtain ⟨x, hx, hpx, _⟩ := h st w1 hm1
  exact ⟨x, hx, hpx.trans hp, fun he => by rw [hin x hx] at he; cases he⟩

/-- `Seq.isInexact` (the extractor's `break`): the sequence covers every extension of what it covers. -/
theorem SeqCovers.of_isInexact {s : Seq} {M M' : Nat → List UInt8 → Prop} (h : SeqCovers s M)
    (hin : s.isInexact = true) (hM : ∀ st w, M' st w → ∃ w1, w1 <+: w ∧ M st w1) : SeqCovers s M' :=
  fun l hl => (h l hl).of_inexact ((isInexact_iff s).1 hin l hl) hM

/-- info: 'Leangrep.RegexSyntax.Hir.SeqCovers.of_isInexact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SeqCovers.of_isInexact

/-- `Seq.makeInexact` covers every extension of what the sequence covers. -/
theorem makeInexact_covers {s : Seq} {M M' : Nat → List UInt8 → Prop} (h : SeqCovers s M)
    (hM : ∀ st w, M' st w → ∃ w1, w1 <+: w ∧ M st w1) : SeqCovers s.makeInexact M' := by
  intro l hl
  refine (makeInexact_keeps s |>.covers h l hl |>.of_inexact (makeInexact_lits hl) hM)

/-- info: 'Leangrep.RegexSyntax.Hir.makeInexact_covers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms makeInexact_covers

theorem Literal.Extractor.cross_eq (self : Extractor) (hk : self.kind = .«prefix») (s1 s2 : Seq) :
    ∃ s2', (s2' = s2 ∨ s2' = Seq.infinite) ∧
      self.cross s1 s2 = (s1.crossForward s2').keepFirstBytes self.limitLiteralLen := by
  unfold Extractor.cross
  simp only [hk, Extractor.enforceLiteralLen]
  split
  · exact ⟨_, Or.inr rfl, rfl⟩
  · exact ⟨_, Or.inl rfl, rfl⟩

theorem Literal.Extractor.union_eq (self : Extractor) (hk : self.kind = .«prefix») (s1 s2 : Seq) :
    ∃ a b, SeqRel Keeps s1 a ∧ (SeqRel Keeps s2 b ∨ b = Seq.infinite) ∧ self.union s1 s2 = a.union b := by
  unfold Extractor.union
  simp only [hk]
  have k1 : SeqRel Keeps s1 (s1.keepFirstBytes 4).dedup :=
    SeqRel.trans (R := Keeps) Keeps.trans (keepFirstBytes_keeps s1 4) (dedup_keeps _)
  have k2 : SeqRel Keeps s2 (s2.keepFirstBytes 4).dedup :=
    SeqRel.trans (R := Keeps) Keeps.trans (keepFirstBytes_keeps s2 4) (dedup_keeps _)
  split
  · split
    · exact ⟨_, _, k1, Or.inr rfl, rfl⟩
    · exact ⟨_, _, k1, Or.inl k2, rfl⟩
  · exact ⟨s1, s2, SeqRel.refl Keeps.refl s1, Or.inl (SeqRel.refl Keeps.refl s2), rfl⟩

/-- The extractor's `cross` (prefix kind, with its total and length limits) keeps `Covers`. -/
theorem Literal.Extractor.cross_covers (self : Extractor) (hk : self.kind = .«prefix») {s1 s2 : Seq}
    {M M1 M2 : Nat → List UInt8 → Prop} (h1 : SeqCovers s1 M1) (h2 : SeqCovers s2 M2)
    (hM : ∀ st w, M st w → ∃ w1 w2, w = w1 ++ w2 ∧ M1 st w1 ∧ M2 (st + w1.length) w2) :
    SeqCovers (self.cross s1 s2) M := by
  obtain ⟨s2', hs2, he⟩ := self.cross_eq hk s1 s2
  rw [he]
  have h2' : SeqCovers s2' M2 := by rcases hs2 with rfl | rfl; exact h2; exact infinite_covers _
  exact (keepFirstBytes_keeps _ _).covers (crossForward_covers h1 h2' hM)

/-- info: 'Leangrep.RegexSyntax.Hir.Literal.Extractor.cross_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Literal.Extractor.cross_covers

/-- The extractor's `cross` (prefix kind): an exact literal of the result is an exact literal of `s1`
followed by one of `s2`. -/
theorem Literal.Extractor.cross_exactIs (self : Extractor) (hk : self.kind = .«prefix») {s1 s2 : Seq}
    {P1 P2 : List UInt8 → Prop} (h1 : SeqExactIs s1 P1) (h2 : SeqExactIs s2 P2) :
    SeqExactIs (self.cross s1 s2) (fun w => ∃ w1 w2, w = w1 ++ w2 ∧ P1 w1 ∧ P2 w2) := by
  obtain ⟨s2', hs2, he⟩ := self.cross_eq hk s1 s2
  rw [he]
  have h2' : SeqExactIs s2' P2 := by rcases hs2 with rfl | rfl; exact h2; exact infinite_exactIs _
  exact ((keepFirstBytes_keeps _ _).keeps_refines).exactIs (crossForward_exactIs h1 h2')

/-- info: 'Leangrep.RegexSyntax.Hir.Literal.Extractor.cross_exactIs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Literal.Extractor.cross_exactIs

/-- The extractor's `union` (prefix kind, with its limits: trimming to 4 bytes, then giving up on `s2`)
keeps `Covers`. -/
theorem Literal.Extractor.union_covers (self : Extractor) (hk : self.kind = .«prefix») {s1 s2 : Seq}
    {M M1 M2 : Nat → List UInt8 → Prop} (h1 : SeqCovers s1 M1) (h2 : SeqCovers s2 M2)
    (hM : ∀ st w, M st w → M1 st w ∨ M2 st w) : SeqCovers (self.union s1 s2) M := by
  obtain ⟨a, b, ha, hb, he⟩ := self.union_eq hk s1 s2
  rw [he]
  have h2' : SeqCovers b M2 := by
    rcases hb with hb | rfl
    · exact hb.covers h2
    · exact infinite_covers _
  exact Hir.union_covers (ha.covers h1) h2' hM

/-- info: 'Leangrep.RegexSyntax.Hir.Literal.Extractor.union_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Literal.Extractor.union_covers

/-- The extractor's `union` (prefix kind): an exact literal of the result is one of `s1` or of `s2`. -/
theorem Literal.Extractor.union_exactIs (self : Extractor) (hk : self.kind = .«prefix») {s1 s2 : Seq}
    {P1 P2 : List UInt8 → Prop} (h1 : SeqExactIs s1 P1) (h2 : SeqExactIs s2 P2) :
    SeqExactIs (self.union s1 s2) (fun w => P1 w ∨ P2 w) := by
  obtain ⟨a, b, ha, hb, he⟩ := self.union_eq hk s1 s2
  rw [he]
  have h2' : SeqExactIs b P2 := by
    rcases hb with hb | rfl
    · exact hb.keeps_refines.exactIs h2
    · exact infinite_exactIs _
  exact Hir.union_exactIs (ha.keeps_refines.exactIs h1) h2'

/-- info: 'Leangrep.RegexSyntax.Hir.Literal.Extractor.union_exactIs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Literal.Extractor.union_exactIs

def TrieInv (lab : Nat → List UInt8) (t : PreferenceTrie) (kept : Array Hir.Literal.Literal) : Prop :=
  t.matches.size = t.states.size ∧ lab 0 = [] ∧
  (∀ sid trans, t.states[sid]? = some trans → ∀ p ∈ trans.toList,
    p.2 < t.states.size ∧ lab p.2 = lab sid ++ [p.1]) ∧
  (∀ sid idx, t.matches[sid]? = some (some idx) →
    1 ≤ idx ∧ ∃ k, kept[idx - 1]? = some k ∧ k.bytes.data.toList = lab sid) ∧
  t.nextLiteralIndex = kept.size + 1

theorem trieInv_empty : TrieInv (fun _ => []) ({} : PreferenceTrie) #[] := by
  refine ⟨rfl, rfl, ?_, ?_, rfl⟩
  · intro sid trans h; simp at h
  · intro sid idx h; simp at h

theorem mem_insertIdx! {α : Type} (a : Array α) (i : Nat) (x p : α) (hi : i ≤ a.size)
    (h : p ∈ (a.insertIdx! i x).toList) : p = x ∨ p ∈ a.toList := by
  simp only [Array.insertIdx!, hi, ↓reduceDIte] at h
  rw [Array.toList_insertIdx hi, List.mem_insertIdx (by simpa using hi)] at h
  exact h

theorem trieInv_addEdge {lab : Nat → List UInt8} {t : PreferenceTrie} {kept : Array Hir.Literal.Literal}
    (h : TrieInv lab t kept) {prev : Nat} (hp : prev < t.states.size) (b : UInt8)
    (X : Array (UInt8 × Nat)) (hX : ∀ p ∈ X.toList, p ∈ t.states[prev].toList ∨ p = (b, t.states.size)) :
    TrieInv (fun n => if n = t.states.size then lab prev ++ [b] else lab n)
      { states := (t.states.push #[]).set! prev X, «matches» := t.matches.push none,
        nextLiteralIndex := t.nextLiteralIndex } kept := by
  obtain ⟨ha, hb, hc, hd, he⟩ := h
  have hne : prev ≠ t.states.size := by omega
  refine ⟨?_, ?_, ?_, ?_, he⟩
  · simp [Array.set!_eq_setIfInBounds, ha]
  · have h0 : (0 : Nat) ≠ t.states.size := by omega
    simp [h0, hb]
  · intro sid trans hs p hpt
    simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, Array.getElem?_push,
      Array.size_push, Array.size_setIfInBounds] at hs ⊢
    by_cases hps : prev = sid
    · subst hps
      simp only [↓reduceIte, Nat.lt_succ_of_lt hp, Option.some.injEq] at hs
      subst hs
      rcases hX p hpt with hold | rfl
      · obtain ⟨h1, h2⟩ := hc prev _ (Array.getElem?_eq_getElem hp) p hold
        have : p.2 ≠ t.states.size := by omega
        simp [this, hne, h2]
        omega
      · simp [hne]
    · simp only [hps, ↓reduceIte] at hs
      by_cases hsz : sid = t.states.size
      · simp only [hsz, ↓reduceIte, Option.some.injEq] at hs
        subst hs
        simp at hpt
      · simp only [hsz, ↓reduceIte] at hs
        obtain ⟨h1, h2⟩ := hc sid trans hs p hpt
        have : p.2 ≠ t.states.size := by omega
        simp [this, hsz, h2]
        omega
  · intro sid idx hm
    simp only [Array.getElem?_push] at hm
    by_cases hsz : sid = t.matches.size
    · simp [hsz] at hm
    · simp only [hsz, ↓reduceIte] at hm
      have hsz' : sid ≠ t.states.size := by omega
      obtain ⟨h1, k, h2, h3⟩ := hd sid idx hm
      exact ⟨h1, k, h2, by simp [hsz', h3]⟩

theorem trieInv_root {lab : Nat → List UInt8} {t : PreferenceTrie} {kept : Array Hir.Literal.Literal}
    (h : TrieInv lab t kept) :
    TrieInv lab t.root.2 kept ∧ t.root.1 = 0 ∧ 0 < t.root.2.states.size := by
  unfold PreferenceTrie.root
  by_cases hs : t.states.isEmpty = true
  · have hs0 : t.states.size = 0 := by simpa using hs
    obtain ⟨ha, hb, hc, hd, he⟩ := h
    simp only [hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte, PreferenceTrie.createState]
    refine ⟨⟨?_, hb, ?_, ?_, he⟩, hs0, by simp⟩
    · simp [ha]
    · intro sid trans hs' p hp
      simp only [Array.getElem?_push, hs0] at hs'
      by_cases h0 : sid = 0
      · simp [h0] at hs'; subst hs'; simp at hp
      · simp only [h0, ↓reduceIte] at hs'
        rw [Array.getElem?_eq_none (by omega)] at hs'
        cases hs'
    · intro sid idx hm
      simp only [Array.getElem?_push] at hm
      by_cases h0 : sid = t.matches.size
      · simp [h0] at hm
      · simp only [h0, ↓reduceIte] at hm
        obtain ⟨h1, k, h2, h3⟩ := hd sid idx hm
        exact ⟨h1, k, h2, h3⟩
  · have hs' : (!t.states.isEmpty) = true := by simpa using hs
    simp only [hs', ↓reduceIte]
    refine ⟨h, trivial, ?_⟩
    have : t.states.size ≠ 0 := fun h0 => hs (by simp [Array.isEmpty, h0])
    omega

theorem forIn_inv2 {α β : Type} (full : List α) (I : List α → β → Prop) (J : β → Prop)
    (f : α → β → Id (ForInStep β)) (init : β) (h0 : I [] init)
    (hf : ∀ pre a rest st, full = pre ++ a :: rest → I pre st →
      match (f a st : ForInStep β) with | .done st' => J st' | .yield st' => I (pre ++ [a]) st') :
    J (forIn (m := Id) full init f) ∨ I full (forIn (m := Id) full init f) := by
  have key : ∀ (rest pre : List α) (st : β), full = pre ++ rest → I pre st →
      J (forIn (m := Id) rest st f) ∨ I full (forIn (m := Id) rest st f) := by
    intro rest
    induction rest with
    | nil => intro pre st hfull hI; rw [List.append_nil] at hfull; subst hfull; exact Or.inr hI
    | cons a rest ih =>
      intro pre st hfull hI
      rw [List.forIn_cons]
      have := hf pre a rest st hfull hI
      revert this
      cases (f a st : ForInStep β) with
      | done b' => intro hb; exact Or.inl hb
      | yield b' =>
        intro hb
        exact ih (pre ++ [a]) b' (by simpa [List.append_assoc] using hfull) hb
  exact key full [] init (by simp) h0

theorem bind_forIn_inv2 {α β γ : Type} (full : List α) (I : List α → β → Prop) (J : β → Prop)
    (G : γ → Prop)
    (f : α → β → Id (ForInStep β)) (init : β) (h0 : I [] init)
    (hf : ∀ pre a rest st, full = pre ++ a :: rest → I pre st →
      match (f a st : ForInStep β) with | .done st' => J st' | .yield st' => I (pre ++ [a]) st')
    (k : β → Id γ) (hk : ∀ st, (J st ∨ I full st) → G (k st)) : G (bind (forIn (m := Id) full init f) k) :=
  hk _ (forIn_inv2 full I J f init h0 hf)

theorem ba_loop {β : Type} {m : Type → Type} [Monad m] [LawfulMonad m] (as : ByteArray) (f : UInt8 → β → m (ForInStep β)) :
    ∀ (i : Nat) (h : i ≤ as.size) (b : β),
      ByteArray.forIn.loop as f i h b = forIn (as.data.toList.drop (as.size - i)) b f := by
  intro i
  induction i with
  | zero => intro h b; rw [ByteArray.forIn.loop.eq_1]; simp [List.drop_of_length_le]
  | succ i ih =>
    intro h b
    rw [ByteArray.forIn.loop.eq_2]
    have hd : as.size - (i+1) < as.data.toList.length := by simp; omega
    have : as.data.toList.drop (as.size - (i+1)) = as.data.toList[as.size - (i+1)] :: as.data.toList.drop (as.size - i) := by
      rw [List.drop_eq_getElem_cons hd]
      congr 2; omega
    rw [this, List.forIn_cons]
    have e : as[as.size - 1 - i] = as.data.toList[as.size - (i+1)] := by
      simp; congr 1; omega
    rw [e]
    congr 1
    funext r
    cases r <;> simp [ih]

theorem ba_forIn {β : Type} {m : Type → Type} [Monad m] [LawfulMonad m] (as : ByteArray) (b : β) (f : UInt8 → β → m (ForInStep β)) :
    forIn as b f = forIn as.data.toList b f := by
  show ByteArray.forIn as b f = _
  unfold ByteArray.forIn
  rw [ba_loop]; simp

/-- The loop invariant of `PreferenceTrie.insert`'s walk after `pre` bytes. -/
def InsLoop (kept : Array Hir.Literal.Literal) (pre : List UInt8)
    (st : (Option (Except Nat Nat × PreferenceTrie) × (PreferenceTrie × Nat))) : Prop :=
  st.fst = none ∧ ∃ lab, TrieInv lab st.snd.fst kept ∧ st.snd.snd < st.snd.fst.states.size ∧ lab st.snd.snd = pre

/-- What an early `error` return of `insert` guarantees. -/
def InsDone (kept : Array Hir.Literal.Literal) (full : List UInt8)
    (st : (Option (Except Nat Nat × PreferenceTrie) × (PreferenceTrie × Nat))) : Prop :=
  ∃ idx t', st.fst = some (.error idx, t') ∧ (∃ lab, TrieInv lab t' kept) ∧
    ∃ k, kept[idx - 1]? = some k ∧ k.bytes.data.toList <+: full

/-- What `insert` promises: an `error idx` result has an earlier kept literal as a prefix of the bytes
and leaves a good trie; an `ok idx` result is the next index and a good trie for the longer `kept`. -/
def InsConcl (kept : Array Hir.Literal.Literal) (bytes : ByteArray) (r : Except Nat Nat)
    (t' : PreferenceTrie) : Prop :=
  (∀ idx, r = .error idx →
      (∃ lab', TrieInv lab' t' kept) ∧
        ∃ k, kept[idx - 1]? = some k ∧ k.bytes.data.toList <+: bytes.data.toList) ∧
  (∀ idx, r = .ok idx → idx = kept.size + 1 ∧
      ∀ lit : Hir.Literal.Literal, lit.bytes.data.toList = bytes.data.toList →
        ∃ lab', TrieInv lab' t' (kept.push lit))

theorem trieInv_finish {lab : Nat → List UInt8} {t : PreferenceTrie} {kept : Array Hir.Literal.Literal}
    (hT : TrieInv lab t kept) {prev : Nat} (hp : prev < t.states.size) (lit : Hir.Literal.Literal)
    (hl : lab prev = lit.bytes.data.toList) :
    TrieInv lab { states := t.states, «matches» := t.matches.set! prev (some t.nextLiteralIndex),
                  nextLiteralIndex := t.nextLiteralIndex + 1 } (kept.push lit) := by
  obtain ⟨ha, hb, hc, hd, he⟩ := hT
  refine ⟨?_, hb, hc, ?_, ?_⟩
  · simp [Array.set!_eq_setIfInBounds, ha]
  · intro sid idx hm
    simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hm
    by_cases hps : prev = sid
    · subst hps
      have hpm : prev < t.matches.size := by omega
      simp only [↓reduceIte, hpm, Option.some.injEq] at hm
      have hidx : idx = kept.size + 1 := by rw [← he]; exact hm.symm
      refine ⟨by omega, lit, ?_, hl.symm⟩
      simp [hidx]
    · simp only [hps, ↓reduceIte] at hm
      obtain ⟨h1, k, hk, hkb⟩ := hd sid idx hm
      refine ⟨h1, k, ?_, hkb⟩
      have hlt : idx - 1 < kept.size := by
        by_cases h : idx - 1 < kept.size
        · exact h
        · rw [Array.getElem?_eq_none (by omega)] at hk; cases hk
      rw [Array.getElem?_push]
      have : idx - 1 ≠ kept.size := by omega
      simp [this, hk]
  · simp [he]

theorem step_create {lab : Nat → List UInt8} {t : PreferenceTrie} {kept : Array Hir.Literal.Literal}
    (hT : TrieInv lab t kept) {prev : Nat} (hp : prev < t.states.size) {pre : List UInt8}
    (hl : lab prev = pre) (b : UInt8) (X : Array (UInt8 × Nat))
    (hX : ∀ p ∈ X.toList, p ∈ t.states[prev].toList ∨ p = (b, t.states.size)) :
    InsLoop kept (pre ++ [b])
      (none, { states := (t.states.push #[]).set! prev X, «matches» := t.matches.push none,
               nextLiteralIndex := t.nextLiteralIndex }, t.states.size) := by
  refine ⟨rfl, _, trieInv_addEdge hT hp b X hX, ?_, ?_⟩
  · simp
  · have hne : prev ≠ t.states.size := by omega
    simp [hl]

theorem insert_spec {lab : Nat → List UInt8} {t : PreferenceTrie} {kept : Array Hir.Literal.Literal}
    (hinv : TrieInv lab t kept) (bytes : ByteArray) (r : Except Nat Nat) (t' : PreferenceTrie)
    (hrt : t.insert bytes = (r, t')) : InsConcl kept bytes r t' := by
  obtain ⟨hr0, hr1, hr2⟩ := trieInv_root hinv
  unfold PreferenceTrie.insert at hrt
  rcases hr : t.root with ⟨root, trie⟩
  rw [hr] at hr0 hr1 hr2
  simp only at hr0 hr1 hr2
  subst hr1
  simp only [hr, ba_forIn] at hrt
  rcases hm : trie.matches[0]! with _ | idx0
  · simp only [hm] at hrt
    revert hrt
    refine bind_forIn_inv2 (G := fun x => Id.run x = (r, t') → InsConcl kept bytes r t') bytes.data.toList
      (InsLoop kept) (InsDone kept bytes.data.toList) _ _ ?_ ?_ ?_ ?_
    · exact ⟨rfl, lab, hr0, hr2, hr0.2.1⟩
    · intro pre b rest st hfull hI
      rcases st with ⟨ret, trie1, prev⟩
      dsimp only [InsLoop] at hI
      obtain ⟨_, lab1, hT, hp, hl⟩ := hI
      dsimp only
      have hget : trie1.states[prev]! = trie1.states[prev] := getElem!_pos trie1.states prev hp
      rw [hget]
      rcases hf : Array.findIdx? (fun x => decide (x.fst ≥ b)) trie1.states[prev] with _ | i
      · simp only [hf]
        refine step_create hT hp hl b _ ?_
        intro p hpp
        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hpp
        exact hpp
      · simp only [hf]
        obtain ⟨hi, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.1 hf
        have hget2 : trie1.states[prev][i]! = trie1.states[prev][i] :=
          getElem!_pos trie1.states[prev] i hi
        rw [hget2]
        by_cases heq : (trie1.states[prev][i].fst == b) = true
        · simp only [heq, ↓reduceIte]
          have hb' : trie1.states[prev][i].fst = b := by simpa using heq
          have hmem : trie1.states[prev][i] ∈ trie1.states[prev].toList := by simp
          obtain ⟨hlt, hlab⟩ := hT.2.2.1 prev trie1.states[prev] (Array.getElem?_eq_getElem hp) _ hmem
          rw [hb', hl] at hlab
          have hmsz : trie1.states[prev][i].snd < trie1.matches.size := by rw [hT.1]; exact hlt
          have hget3 : trie1.matches[trie1.states[prev][i].snd]! =
              trie1.matches[trie1.states[prev][i].snd] := getElem!_pos trie1.matches _ hmsz
          rw [hget3]
          rcases hm2 : trie1.matches[trie1.states[prev][i].snd] with _ | idx
          · simp only []
            exact ⟨rfl, lab1, hT, hlt, hlab⟩
          · simp only []
            have hm3 : trie1.matches[trie1.states[prev][i].snd]? = some (some idx) := by
              rw [Array.getElem?_eq_getElem hmsz, hm2]
            obtain ⟨_, k, hk, hkb⟩ := hT.2.2.2.1 _ idx hm3
            refine ⟨idx, trie1, rfl, ⟨lab1, hT⟩, k, hk, ?_⟩
            rw [hkb, hlab, hfull]
            exact ⟨rest, by simp⟩
        · have heq' : (trie1.states[prev][i].fst == b) = false := by simpa using heq
          simp only [heq', Bool.false_eq_true, ↓reduceIte]
          refine step_create hT hp hl b _ ?_
          intro p hpp
          rcases mem_insertIdx! _ _ _ _ (Nat.le_of_lt hi) hpp with h | h
          · exact Or.inr h
          · exact Or.inl h
    · intro st hst hrt
      rcases hst with hdone | hloop
      · obtain ⟨idx, t0, hs, hlab, k, hk, hpre⟩ := hdone
        rcases st with ⟨ret, trie1, prev⟩
        simp only at hs
        subst hs
        simp at hrt
        obtain ⟨rfl, rfl⟩ := hrt
        refine ⟨fun idx' h => ?_, fun idx' h => (by cases h)⟩
        cases h
        exact ⟨hlab, k, hk, hpre⟩
      · rcases st with ⟨ret, trie1, prev⟩
        obtain ⟨hret, lab1, hT, hp, hl⟩ := hloop
        simp only at hret hT hp hl
        subst hret
        simp at hrt
        obtain ⟨rfl, rfl⟩ := hrt
        refine ⟨fun idx' h => (by cases h), fun idx' h => ?_⟩
        cases h
        exact ⟨hT.2.2.2.2, fun lit hlit => ⟨lab1, trieInv_finish hT hp lit (by rw [hl, hlit])⟩⟩
  · simp only [hm] at hrt
    simp at hrt
    obtain ⟨rfl, rfl⟩ := hrt
    have hmsz : 0 < trie.matches.size := by rw [hr0.1]; exact hr2
    have hm3 : trie.matches[0]? = some (some idx0) := by
      rw [Array.getElem?_eq_getElem hmsz, ← getElem!_pos trie.matches 0 hmsz, hm]
    obtain ⟨_, k, hk, hkb⟩ := hr0.2.2.2.1 0 idx0 hm3
    refine ⟨fun idx' h => ?_, fun idx' h => (by cases h)⟩
    cases h
    rw [hr0.2.1] at hkb
    exact ⟨⟨lab, hr0⟩, k, hk, by rw [hkb]; exact List.nil_prefix⟩

/-- info: 'Leangrep.RegexSyntax.Hir.insert_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms insert_spec

theorem minimize_refines (lits : Array Hir.Literal.Literal) :
    Refines lits (PreferenceTrie.minimize lits true) := by
  unfold PreferenceTrie.minimize
  dsimp only
  rw [← Array.forIn_toList]
  refine bind_forIn_inv2 (G := fun x => Refines lits (Id.run x)) lits.toList
    (fun pre (st : PreferenceTrie × Array Hir.Literal.Literal × Array Nat) =>
      ∃ lab, TrieInv lab st.1 st.2.1 ∧ st.2.2 = #[] ∧
        (∀ x ∈ pre, ∃ y ∈ st.2.1.toList, y.bytes.data.toList <+: x.bytes.data.toList) ∧
        (∀ y ∈ st.2.1.toList, y ∈ pre)) (fun _ => False) _ _ ?_ ?_ ?_ ?_
  · exact ⟨fun _ => [], trieInv_empty, rfl, by simp, by simp⟩
  · intro pre lit rest st hfull hI
    rcases st with ⟨trie, kept, mi⟩
    obtain ⟨lab, hT, hmi, hcov, hsub⟩ := hI
    simp only at hT hmi hcov hsub
    rcases hins : trie.insert lit.asBytes with ⟨r, t⟩
    simp only []
    have hspec := insert_spec hT lit.asBytes r t hins
    cases r with
    | ok a =>
      simp only []
      obtain ⟨_, hok⟩ := hspec
      obtain ⟨_, hlab⟩ := hok a rfl
      obtain ⟨lab', hT'⟩ := hlab lit rfl
      refine ⟨lab', hT', hmi, ?_, ?_⟩
      · intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · obtain ⟨y, hy, e⟩ := hcov x hx
          exact ⟨y, by simp [Array.toList_push, hy], e⟩
        · have : x = lit := by simpa using hx
          subst this
          exact ⟨x, by simp [Array.toList_push], List.prefix_refl _⟩
      · intro y hy
        rw [Array.toList_push, List.mem_append] at hy
        rcases hy with hy | hy
        · exact List.mem_append_left _ (hsub y hy)
        · have : y = lit := by simpa using hy
          subst this
          simp
    | error i =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨herr, _⟩ := hspec
      obtain ⟨⟨lab', hT'⟩, k, hk, hkp⟩ := herr i rfl
      refine ⟨lab', hT', hmi, ?_, ?_⟩
      · intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact hcov x hx
        · have : x = lit := by simpa using hx
          subst this
          exact ⟨k, Array.mem_toList_iff.2 (Array.mem_of_getElem? hk), hkp⟩
      · intro y hy
        exact List.mem_append_left _ (hsub y hy)
  · intro st hst
    rcases hst with hf | ⟨lab, hT, hmi, hcov, hsub⟩
    · cases hf
    · rw [hmi]
      simp only [Id.run_bind, Id.run_pure]
      rw [← Array.forIn_toList]
      simp only [List.forIn_nil]
      exact ⟨fun l hl => by obtain ⟨y, hy, e⟩ := hcov l hl; exact ⟨y, hy, e⟩,
        fun y hy he => ⟨y, hsub y hy, he, rfl⟩⟩


/-- info: 'Leangrep.RegexSyntax.Hir.minimize_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms minimize_refines

theorem minSeq_refines (x : Seq) :
    SeqRel Refines x ⟨x.literals.map (PreferenceTrie.minimize · true)⟩ := by
  intro l' hl'
  cases hx : x.literals with
  | none => simp [hx] at hl'
  | some l =>
    simp only [hx, Option.map_some, Option.some.injEq] at hl'
    exact ⟨l, rfl, hl' ▸ minimize_refines l⟩

/-- The invariant of a `forIn` loop in `Id`, then a continuation that needs it. -/
theorem bind_forIn_inv {α β : Type} (Q : β → Prop) (G : Seq → Prop) (l : List α)
    (f : α → β → Id (ForInStep β)) (init : β) (h0 : Q init)
    (hf : ∀ a b, Q b → match (f a b : ForInStep β) with | .done b' => Q b' | .yield b' => Q b')
    (k : β → Id Seq) (hk : ∀ r, Q r → G (k r)) : G (bind (forIn (m := Id) l init f) k) := by
  have key : ∀ (l : List α) (init : β), Q init → Q (forIn (m := Id) l init f) := by
    intro l
    induction l with
    | nil => intro init h; exact h
    | cons a l ih =>
      intro init h
      rw [List.forIn_cons]
      have := hf a init h
      revert this
      cases (f a init : ForInStep β) with
      | done b' => intro hb; exact hb
      | yield b' => intro hb; exact ih b' hb
  exact hk _ (key l init h0)

theorem opt_exact {X e : Seq} {c : Bool} (h : (if c = true then some X else none) = some e) : e = X := by
  split at h
  · exact (Option.some.inj h).symm
  · cases h

theorem optimizeByPreference_refines (s : Seq) :
    SeqRel Refines s (s.optimizeByPreference true) := by
  have QK : ∀ x n, SeqRel Refines s x → SeqRel Refines s (x.keepFirstBytes n) := fun x n hx =>
    SeqRel.trans (R := Refines) Refines.trans hx (keepFirstBytes_keeps x n).keeps_refines
  have QD : ∀ x, SeqRel Refines s x → SeqRel Refines s x.dedup := fun x hx =>
    SeqRel.trans (R := Refines) Refines.trans hx (dedup_keeps x).keeps_refines
  have QM : ∀ x, SeqRel Refines s x → SeqRel Refines s ⟨x.literals.map (PreferenceTrie.minimize · true)⟩ :=
    fun x hx => SeqRel.trans (R := Refines) Refines.trans hx (minSeq_refines x)
  have Qinf : SeqRel Refines s Seq.infinite := fun l hl => by simp [Seq.infinite] at hl
  have Qself : SeqRel Refines s s := SeqRel.refl Refines.refl s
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
        apply bind_forIn_inv (Q := fun r => SeqRel Refines s r)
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
          · apply bind_forIn_inv (Q := fun r => SeqRel Refines s r)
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
          · apply bind_forIn_inv (Q := fun r => SeqRel Refines s r)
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

/-- info: 'Leangrep.RegexSyntax.Hir.optimizeByPreference_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms optimizeByPreference_refines

/-- `optimizeForPrefixByPreference` (P20.11): a finite result comes from a finite input, and `Refines` it:
every literal of the input has a prefix among the output's, and every exact literal of the output is an
exact literal of the input, byte for byte. -/
theorem optimizeForPrefixByPreference_refines (s : Seq) :
    SeqRel Refines s s.optimizeForPrefixByPreference := optimizeByPreference_refines s

/-- info: 'Leangrep.RegexSyntax.Hir.optimizeForPrefixByPreference_refines' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms optimizeForPrefixByPreference_refines

theorem isExact_iff (s : Seq) :
    s.isExact = true ↔ ∃ l, s.literals = some l ∧ ∀ x ∈ l.toList, x.exact = true := by
  cases hs : s.literals with
  | none => simp [Seq.isExact, hs]
  | some l =>
    simp only [Seq.isExact, hs, Option.any_some, Array.all_eq_true_iff_forall_mem, Option.some.injEq,
      exists_eq_left', Array.mem_toList_iff]
    constructor
    · intro h x hx; simpa [Literal.Literal.isExact] using h x hx
    · intro h x hx; simpa [Literal.Literal.isExact] using h x hx

/-- info: 'Leangrep.RegexSyntax.Hir.isExact_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms isExact_iff

theorem empty_covers {M : Nat → List UInt8 → Prop} (h : ∀ st w, ¬ M st w) : SeqCovers Seq.empty M := by
  intro l hl
  simp only [Seq.empty, Option.some.injEq] at hl
  subst hl
  intro st w hm
  exact absurd hm (h st w)

/-- info: 'Leangrep.RegexSyntax.Hir.empty_covers' depends on axioms: [propext] -/
#guard_msgs in
#print axioms empty_covers

theorem empty_exactIs (P : List UInt8 → Prop) : SeqExactIs Seq.empty P := by
  intro l hl
  simp only [Seq.empty, Option.some.injEq] at hl
  subst hl
  intro x hx
  simp at hx

/-- info: 'Leangrep.RegexSyntax.Hir.empty_exactIs' depends on axioms: [propext] -/
#guard_msgs in
#print axioms empty_exactIs

/-- The one exact literal `bytes` covers the matches that are exactly `bytes`. -/
theorem singleton_covers_exact (bytes : ByteArray) {M : Nat → List UInt8 → Prop}
    (h : ∀ st w, M st w → w = bytes.data.toList) :
    SeqCovers (Seq.singleton (Literal.Literal.exact? bytes)) M := by
  intro l hl
  simp only [Seq.singleton, Option.some.injEq] at hl
  subst hl
  intro st w hm
  exact ⟨Literal.Literal.exact? bytes, by simp, by rw [h st w hm]; exact List.prefix_refl _,
    fun _ => (h st w hm).symm⟩

/-- info: 'Leangrep.RegexSyntax.Hir.singleton_covers_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms singleton_covers_exact

theorem singleton_exactIs (bytes : ByteArray) {P : List UInt8 → Prop} (h : P bytes.data.toList) :
    SeqExactIs (Seq.singleton (Literal.Literal.exact? bytes)) P := by
  intro l hl
  simp only [Seq.singleton, Option.some.injEq] at hl
  subst hl
  intro x hx _
  have : x = Literal.Literal.exact? bytes := by simpa using hx
  subst this
  exact h

/-- info: 'Leangrep.RegexSyntax.Hir.singleton_exactIs' depends on axioms: [propext] -/
#guard_msgs in
#print axioms singleton_exactIs

theorem push_rel {s : Seq} {lit : Hir.Literal.Literal} {l' : Array Hir.Literal.Literal}
    (h : (s.push lit).literals = some l') :
    ∃ l, s.literals = some l ∧
      ((l' = l ∧ ∃ x ∈ l.toList, x.exact = lit.exact ∧ x.bytes.data.toList = lit.bytes.data.toList) ∨
        l' = l.push lit) := by
  unfold Seq.push at h
  cases hs : s.literals with
  | none => simp [hs] at h
  | some l =>
    simp only [hs] at h
    refine ⟨l, rfl, ?_⟩
    by_cases hb : (l.back? == some lit) = true
    · simp only [hb, ↓reduceIte] at h
      left
      refine ⟨by rw [hs] at h; exact (Option.some.inj h).symm, ?_⟩
      cases hb' : l.back? with
      | none => simp [hb'] at hb
      | some x =>
        simp only [hb'] at hb
        have hx : x ∈ l.toList := by
          rw [Array.back?_eq_getElem?] at hb'
          exact Array.mem_toList_iff.2 (Array.mem_of_getElem? hb')
        have hxx : (x.exact == lit.exact && x.bytes.data == lit.bytes.data) = true := hb
        rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hxx
        exact ⟨x, hx, hxx.1, by rw [hxx.2]⟩
    · have hb' : (l.back? == some lit) = false := by simpa using hb
      simp only [hb', Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      right
      rw [← h]

/-- `Seq.push`: pushing a literal covers the matches of the sequence and of the literal. -/
theorem push_covers {s : Seq} {lit : Hir.Literal.Literal} {M M0 M1 : Nat → List UInt8 → Prop}
    (h0 : SeqCovers s M0) (h1 : Covers #[lit] M1) (hM : ∀ st w, M st w → M0 st w ∨ M1 st w) :
    SeqCovers (s.push lit) M := by
  intro l' hl'
  obtain ⟨l, hs, hl⟩ := push_rel hl'
  intro st w hm
  rcases hM st w hm with h | h
  · obtain ⟨x, hx, e⟩ := h0 l hs st w h
    rcases hl with ⟨rfl, _⟩ | rfl
    · exact ⟨x, hx, e⟩
    · exact ⟨x, by simp [Array.toList_push, hx], e⟩
  · obtain ⟨x, hx, e1, e2⟩ := h1 st w h
    have hx' : x = lit := by simpa using hx
    subst hx'
    rcases hl with ⟨rfl, y, hy, hye, hyb⟩ | rfl
    · exact ⟨y, hy, by rw [hyb]; exact e1, fun he => by rw [hyb]; exact e2 (hye ▸ he)⟩
    · exact ⟨x, by simp [Array.toList_push], e1, e2⟩

/-- info: 'Leangrep.RegexSyntax.Hir.push_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms push_covers

/-- `Seq.push`: an exact literal of the result is one of the sequence, or the pushed literal. -/
theorem push_exactIs {s : Seq} {lit : Hir.Literal.Literal} {P : List UInt8 → Prop}
    (h0 : SeqExactIs s P) (hl : lit.exact = true → P lit.bytes.data.toList) :
    SeqExactIs (s.push lit) P := by
  intro l' hl'
  obtain ⟨l, hs, h⟩ := push_rel hl'
  intro x hx he
  rcases h with ⟨he', _⟩ | he'
  · rw [he'] at hx
    exact h0 l hs x hx he
  · rw [he', Array.toList_push, List.mem_append] at hx
    rcases hx with hx | hx
    · exact h0 l hs x hx he
    · have : x = lit := by simpa using hx
      subst this
      exact hl he

/-- info: 'Leangrep.RegexSyntax.Hir.push_exactIs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms push_exactIs

theorem Literal.Extractor.enforceLiteralLen_keeps (self : Extractor) (hk : self.kind = .«prefix») (s : Seq) :
    SeqRel Keeps s (self.enforceLiteralLen s) := by
  unfold Extractor.enforceLiteralLen
  simp only [hk]
  exact keepFirstBytes_keeps s _

/-- info: 'Leangrep.RegexSyntax.Hir.Literal.Extractor.enforceLiteralLen_keeps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Literal.Extractor.enforceLiteralLen_keeps

end ops

/-! ### The extractor covers the matches (P20.11) -/

/-- The bytes of the haystack from `s` to `e`. -/
def spanBytes (hay : ByteArray) (s e : Nat) : List UInt8 := (hay.data.toList.drop s).take (e - s)

/-- A relation on spans stays inside the haystack. -/
def Spans (hay : ByteArray) (R : Nat → Nat → Prop) : Prop := ∀ s e, R s e → s ≤ e ∧ e ≤ max s hay.size

/-- The match set of a relation on spans: start, and the bytes of the span. -/
def MR (hay : ByteArray) (R : Nat → Nat → Prop) : Nat → List UInt8 → Prop :=
  fun s w => ∃ e, R s e ∧ w = spanBytes hay s e

theorem spanBytes_length {hay : ByteArray} {s e : Nat} (h1 : s ≤ e) (h2 : e ≤ max s hay.size) :
    (spanBytes hay s e).length = e - s := by
  simp only [spanBytes, List.length_take, List.length_drop, Array.length_toList]
  have : hay.data.size = hay.size := rfl
  omega

theorem spanBytes_append {hay : ByteArray} {s m e : Nat} (h1 : s ≤ m) (h2 : m ≤ e) :
    spanBytes hay s m ++ spanBytes hay m e = spanBytes hay s e := by
  unfold spanBytes
  have : e - s = (m - s) + (e - m) := by omega
  rw [this, List.take_add, List.drop_drop]
  congr 3
  omega

theorem spanBytes_prefix {hay : ByteArray} {s m e : Nat} (h1 : s ≤ m) (h2 : m ≤ e) :
    spanBytes hay s m <+: spanBytes hay s e :=
  ⟨spanBytes hay m e, spanBytes_append h1 h2⟩

theorem bytesAt_spanBytes {hay : ByteArray} {s e : Nat} (h1 : s ≤ e) (h2 : e ≤ max s hay.size) :
    BytesAt hay s (spanBytes hay s e) := by
  unfold BytesAt
  rw [spanBytes_length h1 h2]
  rfl

theorem spanBytes_of_bytesAt {hay : ByteArray} {s : Nat} {w : List UInt8} (h : BytesAt hay s w) :
    spanBytes hay s (s + w.length) = w := by
  unfold spanBytes; rw [Nat.add_sub_cancel_left]; exact h

/-- A prefix of a span: it is inside the span, and stands in the haystack. -/
theorem prefix_span {hay : ByteArray} {s e : Nat} {lit : List UInt8} (h1 : s ≤ e) (h2 : e ≤ max s hay.size)
    (hp : lit <+: spanBytes hay s e) : s + lit.length ≤ e ∧ BytesAt hay s lit := by
  have hl := hp.length_le
  rw [spanBytes_length h1 h2] at hl
  refine ⟨by omega, ?_⟩
  obtain ⟨t, ht⟩ := hp
  unfold BytesAt
  have e1 : List.take lit.length (List.drop s hay.data.toList) =
      List.take lit.length (List.take (e - s) (List.drop s hay.data.toList)) := by
    rw [List.take_take]; congr 1; omega
  rw [e1]
  have : List.take (e - s) (List.drop s hay.data.toList) = lit ++ t := ht.symm
  rw [this, List.take_left]


theorem mr_cross {hay : ByteArray} {R R1 R2 : Nat → Nat → Prop} (h1 : Spans hay R1) (h2 : Spans hay R2)
    (hR : ∀ st e, R st e → ∃ m, R1 st m ∧ R2 m e) :
    ∀ st w, MR hay R st w → ∃ w1 w2, w = w1 ++ w2 ∧ MR hay R1 st w1 ∧ MR hay R2 (st + w1.length) w2 := by
  rintro st w ⟨e, hr, rfl⟩
  obtain ⟨m, hm1, hm2⟩ := hR st e hr
  have s1 := h1 st m hm1
  have s2 := h2 m e hm2
  have hl : st + (spanBytes hay st m).length = m := by rw [spanBytes_length s1.1 s1.2]; omega
  refine ⟨spanBytes hay st m, spanBytes hay m e, (spanBytes_append s1.1 s2.1).symm, ⟨m, hm1, rfl⟩, ?_⟩
  rw [hl]
  exact ⟨e, hm2, rfl⟩

theorem mr_ext {hay : ByteArray} {R R1 : Nat → Nat → Prop} (h1 : Spans hay R1)
    (hR : ∀ st e, R st e → ∃ m, R1 st m ∧ m ≤ e) :
    ∀ st w, MR hay R st w → ∃ w1, w1 <+: w ∧ MR hay R1 st w1 := by
  rintro st w ⟨e, hr, rfl⟩
  obtain ⟨m, hm1, hm2⟩ := hR st e hr
  exact ⟨spanBytes hay st m, spanBytes_prefix (h1 st m hm1).1 hm2, m, hm1, rfl⟩

theorem mr_union {hay : ByteArray} {R R1 R2 : Nat → Nat → Prop} (hR : ∀ st e, R st e → R1 st e ∨ R2 st e) :
    ∀ st w, MR hay R st w → MR hay R1 st w ∨ MR hay R2 st w := by
  rintro st w ⟨e, hr, rfl⟩
  rcases hR st e hr with h | h
  · exact Or.inl ⟨e, h, rfl⟩
  · exact Or.inr ⟨e, h, rfl⟩

theorem spans_matches (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (h : Hir) :
    Spans hay (Matches lm hay hs h) := fun _ _ hm => Matches.span hm

theorem spans_seq (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (l : List Hir) :
    Spans hay (MatchesSeq lm hay hs l) := fun _ _ hm => MatchesSeq.span hm

theorem spans_rep (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (x : Hir) (n : Nat) :
    Spans hay (fun s e => MatchesRep lm hay hs x n s e) := fun _ _ hm => MatchesRep.span hm

theorem seq_split {lm : LookMatcher} {hay : ByteArray} {hs : Nat} :
    ∀ {L1 L2 : List Hir} {s e : Nat}, MatchesSeq lm hay hs (L1 ++ L2) s e ↔
      ∃ m, MatchesSeq lm hay hs L1 s m ∧ MatchesSeq lm hay hs L2 m e := by
  intro L1
  induction L1 with
  | nil =>
    intro L2 s e
    simp only [List.nil_append, seq_nil_iff]
    constructor
    · intro h; exact ⟨s, rfl, h⟩
    · rintro ⟨m, rfl, h⟩; exact h
  | cons y L ih =>
    intro L2 s e
    simp only [List.cons_append, seq_cons_iff, ih]
    constructor
    · rintro ⟨m, h1, m', h2, h3⟩; exact ⟨m', ⟨m, h1, h2⟩, h3⟩
    · rintro ⟨m', ⟨m, h1, h2⟩, h3⟩; exact ⟨m, h1, m', h2, h3⟩

open Leangrep.RegexSyntax.Hir.Literal in
theorem Literal.Extractor.extractConcat_covers (self : Extractor) (hk : self.kind = .«prefix»)
    (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (hirs : Array Hir)
    (ih : ∀ x ∈ hirs.toList, SeqCovers (self.extract x) (MR hay (Matches lm hay hs x))) :
    SeqCovers (self.extractConcat hirs) (MR hay (MatchesSeq lm hay hs hirs.toList)) := by
  rw [Extractor.extractConcat.eq_def]
  simp only [Id.run, ← Array.forIn_toList]
  refine bind_forIn_inv2 hirs.toList
    (fun pre st => SeqCovers st (MR hay (MatchesSeq lm hay hs pre)))
    (fun st => SeqCovers st (MR hay (MatchesSeq lm hay hs hirs.toList)))
    (fun s : Seq => SeqCovers s (MR hay (MatchesSeq lm hay hs hirs.toList))) _ _ ?_ ?_ _ ?_
  · -- base
    apply singleton_covers_exact
    rintro st w ⟨e, hr, rfl⟩
    cases hr
    have : ByteArray.empty.data.toList = [] := rfl
    rw [this]; simp [spanBytes]
  · intro pre a rest st hfull hI
    have hx : a ∈ hirs.toList := by rw [hfull]; simp
    by_cases hin : st.isInexact = true
    · simp only [hin, ↓reduceIte]
      refine hI.of_isInexact hin (mr_ext (spans_seq lm hay hs pre) ?_)
      intro st' e hr
      rw [hfull, seq_split] at hr
      obtain ⟨m, h1, h2⟩ := hr
      exact ⟨m, h1, (spans_seq lm hay hs _ m e h2).1⟩
    · simp only [hin, Bool.false_eq_true, ↓reduceIte]
      refine Literal.Extractor.cross_covers self hk hI (ih a hx) (mr_cross (spans_seq lm hay hs pre) (spans_matches lm hay hs a) ?_)
      intro st' e hr
      exact seq_append.1 hr
  · intro st h
    rcases h with h | h <;> exact h


/-- Every literal of `s` is exact, and the byte strings of its literals are exactly those satisfying `Q`. -/
def AllExact (s : Seq) (Q : List UInt8 → Prop) : Prop :=
  ∃ l, s.literals = some l ∧ (∀ x ∈ l.toList, x.exact = true ∧ Q x.bytes.data.toList) ∧
    ∀ w, Q w → ∃ x ∈ l.toList, x.bytes.data.toList = w

theorem AllExact.iff {s : Seq} {Q Q' : List UInt8 → Prop} (h : AllExact s Q) (hq : ∀ w, Q w ↔ Q' w) :
    AllExact s Q' := by
  obtain ⟨l, hl, h1, h2⟩ := h
  exact ⟨l, hl, fun x hx => ⟨(h1 x hx).1, (hq _).1 (h1 x hx).2⟩, fun w hw => h2 w ((hq w).2 hw)⟩

theorem AllExact.covers {s : Seq} {Q : List UInt8 → Prop} {M : Nat → List UInt8 → Prop} (h : AllExact s Q)
    (hM : ∀ st w, M st w → Q w) : SeqCovers s M := by
  obtain ⟨l, hl, h1, h2⟩ := h
  intro l' hl'
  rw [hl] at hl'
  cases hl'
  intro st w hm
  obtain ⟨x, hx, e⟩ := h2 w (hM st w hm)
  exact ⟨x, hx, e ▸ List.prefix_refl _, fun _ => e⟩

theorem AllExact.exactIs {s : Seq} {Q P : List UInt8 → Prop} (h : AllExact s Q)
    (hP : ∀ w, Q w → P w) : SeqExactIs s P := by
  obtain ⟨l, hl, h1, h2⟩ := h
  intro l' hl'
  rw [hl] at hl'
  cases hl'
  intro x hx _
  exact hP _ (h1 x hx).2

theorem AllExact.empty : AllExact Seq.empty (fun _ => False) :=
  ⟨#[], rfl, by simp, by simp⟩

theorem AllExact.push {s : Seq} {Q : List UInt8 → Prop} (h : AllExact s Q) (lit : Hir.Literal.Literal)
    (he : lit.exact = true) : AllExact (s.push lit) (fun w => Q w ∨ w = lit.bytes.data.toList) := by
  obtain ⟨l, hl, h1, h2⟩ := h
  obtain ⟨l', hl'⟩ : ∃ l', (s.push lit).literals = some l' := by
    unfold Seq.push; rw [hl]; dsimp only; split
    · exact ⟨l, hl⟩
    · exact ⟨_, rfl⟩
  obtain ⟨l0, hs, hr⟩ := push_rel hl'
  rw [hl] at hs
  cases hs
  refine ⟨l', hl', ?_, ?_⟩
  · intro x hx
    rcases hr with ⟨rfl, y, hy, hye, hyb⟩ | rfl
    · obtain ⟨a, b⟩ := h1 x hx
      exact ⟨a, Or.inl b⟩
    · rw [Array.toList_push, List.mem_append] at hx
      rcases hx with hx | hx
      · obtain ⟨a, b⟩ := h1 x hx
        exact ⟨a, Or.inl b⟩
      · have : x = lit := by simpa using hx
        subst this
        exact ⟨he, Or.inr rfl⟩
  · intro w hw
    rcases hw with hw | hw
    · obtain ⟨x, hx, e⟩ := h2 w hw
      rcases hr with ⟨rfl, _⟩ | rfl
      · exact ⟨x, hx, e⟩
      · exact ⟨x, by rw [Array.toList_push]; exact List.mem_append_left _ hx, e⟩
    · rcases hr with ⟨rfl, y, hy, hye, hyb⟩ | rfl
      · exact ⟨y, hy, by rw [hyb, hw]⟩
      · exact ⟨lit, by simp [Array.toList_push], hw.symm⟩

/-- A `for` loop whose every step yields a pushed literal keeps `AllExact`. -/
theorem allExact_forIn {α : Type} (full : List α) (f : α → Seq → Id (ForInStep Seq)) (init : Seq)
    (Q : List α → List UInt8 → Prop) (h0 : AllExact init (Q []))
    (hf : ∀ pre a rest st, full = pre ++ a :: rest → AllExact st (Q pre) →
      ∃ st', f a st = ForInStep.yield st' ∧ AllExact st' (Q (pre ++ [a]))) :
    AllExact (forIn (m := Id) full init f) (Q full) := by
  have := forIn_inv2 full (fun pre st => AllExact st (Q pre)) (fun _ => False) f init h0 (by
    intro pre a rest st hfull hI
    obtain ⟨st', he, hst⟩ := hf pre a rest st hfull hI
    rw [he]; exact hst)
  rcases this with h | h
  · exact h.elim
  · exact h


theorem byte_range_iff (a z : UInt8) (w : List UInt8) :
    (∃ n, n ∈ List.range' a.toNat (z.toNat + 1 - a.toNat) 1 ∧ w = [n.toUInt8]) ↔
      ∃ b, (a ≤ b ∧ b ≤ z) ∧ w = [b] := by
  constructor
  · rintro ⟨n, hn, rfl⟩
    rw [List.mem_range'_1] at hn
    have hz : z.toNat < 256 := z.toNat_lt
    have hn' : n.toUInt8.toNat = n := by simp; omega
    refine ⟨n.toUInt8, ⟨?_, ?_⟩, rfl⟩
    · rw [UInt8.le_iff_toNat_le, hn']; omega
    · rw [UInt8.le_iff_toNat_le, hn']; omega
  · rintro ⟨b, ⟨h1, h2⟩, rfl⟩
    rw [UInt8.le_iff_toNat_le] at h1 h2
    refine ⟨b.toNat, ?_, by simp⟩
    rw [List.mem_range'_1]; omega

open Leangrep.RegexSyntax.Hir.Literal in
theorem extractClassBytes_spec (self : Extractor) (cls : ClassBytes) :
    self.extractClassBytes cls = Seq.infinite ∨
    ∃ s, AllExact s (fun w => ∃ b, cls.Has b ∧ w = [b]) ∧ self.extractClassBytes cls = self.enforceLiteralLen s := by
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
        refine (hI2.push (Literal.ofByte n.toUInt8) rfl).iff ?_
        intro w
        simp [Literal.ofByte, Literal.exact?, or_assoc]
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



theorem char_nonsurr (c : Char) : c.toNat < 0xD800 ∨ (0xDFFF < c.toNat ∧ c.toNat < 0x110000) := by
  have := c.valid
  rcases this with h | h
  · left; exact h
  · right; exact h


theorem unicode_range_iff (a z : Char) (w : List UInt8) :
    (∃ n, n ∈ List.range' a.toNat (z.toNat + 1 - a.toNat) 1 ∧ (n < 55296 ∨ 57343 < n) ∧
        w = String.utf8EncodeChar (Char.ofNat n)) ↔
      ∃ c, (a ≤ c ∧ c ≤ z) ∧ w = String.utf8EncodeChar c := by
  constructor
  · rintro ⟨n, hn, hs, rfl⟩
    rw [List.mem_range'_1] at hn
    have hz := char_nonsurr z
    have hv : n < 0xD800 ∨ (0xDFFF < n ∧ n < 0x110000) := by omega
    refine ⟨Char.ofNat n, ⟨?_, ?_⟩, rfl⟩
    · rw [char_le_iff, char_toNat_ofNat n hv]; omega
    · rw [char_le_iff, char_toNat_ofNat n hv]; omega
  · rintro ⟨c, ⟨h1, h2⟩, rfl⟩
    rw [char_le_iff] at h1 h2
    have hc := char_nonsurr c
    refine ⟨c.toNat, ?_, by omega, by rw [Char.ofNat_toNat]⟩
    rw [List.mem_range'_1]; omega

open Leangrep.RegexSyntax.Hir.Literal in
theorem extractClassUnicode_spec (self : Extractor) (cls : ClassUnicode) :
    self.extractClassUnicode cls = Seq.infinite ∨
    ∃ s, AllExact s (fun w => ∃ c, cls.Has c ∧ w = String.utf8EncodeChar c) ∧
      self.extractClassUnicode cls = self.enforceLiteralLen s := by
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
        · refine ⟨st2.push (Literal.ofChar (Char.ofNat n)), by simp [hc] <;> rfl, ?_⟩
          refine (hI2.push (Literal.ofChar (Char.ofNat n)) rfl).iff ?_
          intro w
          simp only [Literal.ofChar, Literal.exact?, toUTF8_singleton, List.mem_append, List.mem_singleton]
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


/-- The matches of a repetition, as a relation on spans: some admissible number of copies. -/
def RepR (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (rep : Repetition) : Nat → Nat → Prop :=
  fun s e => ∃ n, rep.min.toNat ≤ n ∧ (∀ m, rep.max = some m → n ≤ m.toNat) ∧
    MatchesRep lm hay hs rep.sub n s e

theorem rep_snoc {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {x : Hir} {k s e : Nat} :
    MatchesRep lm hay hs x (k + 1) s e ↔ ∃ m, MatchesRep lm hay hs x k s m ∧ Matches lm hay hs x m e := by
  constructor
  · intro h
    obtain ⟨m, h1, h2⟩ := rep_split (a := k) (b := 1) h
    obtain ⟨m', hx, hz⟩ := rep_succ_iff.1 h2
    rw [rep_zero_iff] at hz
    subst hz
    exact ⟨m, h1, hx⟩
  · rintro ⟨m, h1, h2⟩
    exact rep_append (b := 1) h1 (rep_succ_iff.2 ⟨e, h2, .zero _ _⟩)

open Leangrep.RegexSyntax.Hir.Literal in
theorem Literal.Extractor.extractRepetition_covers (self : Extractor) (hk : self.kind = .«prefix»)
    (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (rep : Repetition)
    (ih : SeqCovers (self.extract rep.sub) (MR hay (Matches lm hay hs rep.sub))) :
    SeqCovers (self.extractRepetition rep) (MR hay (RepR lm hay hs rep)) := by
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
    have h1 : SeqCovers (if (mx != some 1) = true then (self.extract sub).makeInexact else self.extract sub)
        (MR hay R1) := by
      by_cases hmx : (mx != some 1) = true
      · simp only [hmx, ↓reduceIte]
        refine makeInexact_covers ih (mr_ext (spans_matches lm hay hs sub) ?_)
        rintro st e ⟨n, hn1, -, hr⟩
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        obtain ⟨m, hx, hr'⟩ := rep_succ_iff.1 hr
        exact ⟨m, hx, (MatchesRep.span hr').1⟩
      · simp only [hmx, Bool.false_eq_true, ↓reduceIte]
        have hmx1 : mx = some 1 := by simpa using hmx
        refine ih.mono ?_
        rintro st w ⟨e, ⟨n, hn1, hn2, hr⟩, rfl⟩
        have : n = 1 := by have := hn2 1 hmx1; simp at this; omega
        subst this
        obtain ⟨m, hx, hr'⟩ := rep_succ_iff.1 hr
        have := rep_zero_iff.1 hr'
        subst this
        exact ⟨m, hx, rfl⟩
    have h0 : SeqCovers (Seq.singleton (Literal.exact? ByteArray.empty)) (MR hay (fun s e => e = s)) := by
      apply singleton_covers_exact
      rintro st w ⟨e, hr, rfl⟩
      subst hr
      have : ByteArray.empty.data.toList = [] := rfl
      rw [this]; simp [spanBytes]
    by_cases hgr : gr = true
    · simp only [hgr, ↓reduceIte]
      exact Literal.Extractor.union_covers self hk h1 h0 (mr_union hsplit)
    · simp only [hgr, Bool.false_eq_true, ↓reduceIte]
      exact Literal.Extractor.union_covers self hk h0 h1 (fun st w hm => (mr_union hsplit st w hm).symm)
  · simp only [hmn, Bool.false_eq_true, ↓reduceIte]
    have hmn0 : mn.toNat ≠ 0 := by
      intro h; apply hmn; simp only [beq_iff_eq]; exact UInt32.toNat_inj.1 (by simpa using h)
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    generalize hlim : min self.limitRepeat (UInt32.size - 1) = limit
    have hext : ∀ k, k ≤ min mn.toNat limit → ∀ st e, RepR lm hay hs ⟨mn, mx, gr, sub⟩ st e →
        ∃ m, MatchesRep lm hay hs sub k st m ∧ m ≤ e := by
      intro k hk st e ⟨n, hn1, hn2, hr⟩
      obtain ⟨m, h1, h2⟩ := rep_split (a := k) (b := n - k) (by rw [Nat.add_sub_cancel' (by simp at hn1 hk; omega)]; exact hr)
      exact ⟨m, h1, (MatchesRep.span h2).1⟩
    refine bind_forIn_inv2 (List.range' ([:min mn.toNat limit] : Std.Legacy.Range).start
        ([:min mn.toNat limit] : Std.Legacy.Range).size ([:min mn.toNat limit] : Std.Legacy.Range).step)
      (fun pre st => SeqCovers st (MR hay (fun s e => MatchesRep lm hay hs sub pre.length s e)))
      (fun st => ∃ k, k ≤ min mn.toNat limit ∧ SeqCovers st (MR hay (fun s e => MatchesRep lm hay hs sub k s e)) ∧
        st.isInexact = true)
      (fun s : Seq => SeqCovers s (MR hay (RepR lm hay hs ⟨mn, mx, gr, sub⟩))) _ _ ?_ ?_ _ ?_
    · apply singleton_covers_exact
      rintro st w ⟨e, hr, rfl⟩
      have := rep_zero_iff.1 hr
      subst this
      have : ByteArray.empty.data.toList = [] := rfl
      rw [this]; simp [spanBytes]
    · intro pre a rest st hfull hI
      have hlen : (List.range' ([:min mn.toNat limit] : Std.Legacy.Range).start
          ([:min mn.toNat limit] : Std.Legacy.Range).size ([:min mn.toNat limit] : Std.Legacy.Range).step).length =
          min mn.toNat limit := by simp [Std.Legacy.Range.size]
      have hlen2 := congrArg List.length hfull
      rw [hlen] at hlen2
      simp only [List.length_append, List.length_cons] at hlen2
      by_cases hin : st.isInexact = true
      · simp only [hin, ↓reduceIte]
        exact ⟨pre.length, by omega, hI, hin⟩
      · simp only [hin, Bool.false_eq_true, ↓reduceIte]
        rw [List.length_append, List.length_singleton]
        refine Literal.Extractor.cross_covers self hk hI ih (mr_cross (spans_rep lm hay hs sub _)
          (spans_matches lm hay hs sub) ?_)
        intro st' e hr
        exact rep_snoc.1 hr
    · intro st h
      have hlen : (List.range' ([:min mn.toNat limit] : Std.Legacy.Range).start
          ([:min mn.toNat limit] : Std.Legacy.Range).size ([:min mn.toNat limit] : Std.Legacy.Range).step).length =
          min mn.toNat limit := by simp [Std.Legacy.Range.size]
      have hmi : ∀ k, k ≤ min mn.toNat limit → SeqCovers st (MR hay (fun s e => MatchesRep lm hay hs sub k s e)) →
          SeqCovers st.makeInexact (MR hay (RepR lm hay hs ⟨mn, mx, gr, sub⟩)) := fun k hk hc =>
        makeInexact_covers hc (mr_ext (spans_rep lm hay hs sub k) (hext k hk))
      by_cases hc : (mx == some mn && decide (mn.toNat ≤ limit)) = true
      · simp only [hc, ↓reduceIte]
        rcases h with ⟨k, hk, hcv, hin⟩ | h
        · exact hcv.of_isInexact hin (mr_ext (spans_rep lm hay hs sub k) (hext k hk))
        · rw [hlen] at h
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
          obtain ⟨hmx, hle⟩ := hc
          refine h.mono ?_
          rintro st' w ⟨e, ⟨n, hn1, hn2, hr⟩, rfl⟩
          dsimp only at hn1 hn2
          have hn3 := hn2 mn hmx
          have : n = min mn.toNat limit := by omega
          exact ⟨e, this ▸ hr, rfl⟩
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        rcases h with ⟨k, hk, hcv, hin⟩ | h
        · exact hmi k hk hcv
        · rw [hlen] at h
          exact hmi _ (Nat.le_refl _) h


open Leangrep.RegexSyntax.Hir.Literal in
theorem Literal.Extractor.extractAlternation_covers (self : Extractor) (hk : self.kind = .«prefix»)
    (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (hirs : Array Hir)
    (ih : ∀ x ∈ hirs.toList, SeqCovers (self.extract x) (MR hay (Matches lm hay hs x))) :
    SeqCovers (self.extractAlternation hirs)
      (fun st w => ∃ x ∈ hirs.toList, MR hay (Matches lm hay hs x) st w) := by
  rw [Extractor.extractAlternation.eq_def]
  simp only [Id.run, ← Array.forIn_toList]
  refine bind_forIn_inv2 hirs.toList
    (fun pre st => SeqCovers st (fun st w => ∃ x ∈ pre, MR hay (Matches lm hay hs x) st w))
    (fun st => SeqCovers st (fun st w => ∃ x ∈ hirs.toList, MR hay (Matches lm hay hs x) st w))
    (fun s : Seq => SeqCovers s (fun st w => ∃ x ∈ hirs.toList, MR hay (Matches lm hay hs x) st w)) _ _ ?_ ?_ _ ?_
  · exact empty_covers (by rintro st w ⟨x, hx, _⟩; simp at hx)
  · intro pre a rest st hfull hI
    have hx : a ∈ hirs.toList := by rw [hfull]; simp
    by_cases hin : (!st.isFinite) = true
    · simp only [hin, ↓reduceIte]
      intro l hl
      simp [Seq.isFinite, hl] at hin
    · simp only [hin, Bool.false_eq_true, ↓reduceIte]
      refine Literal.Extractor.union_covers self hk hI (ih a hx) ?_
      rintro st' w ⟨x, hx', h⟩
      rw [List.mem_append, List.mem_singleton] at hx'
      rcases hx' with hx' | rfl
      · exact Or.inl ⟨x, hx', h⟩
      · exact Or.inr h
  · intro st h
    rcases h with h | h <;> exact h


open Leangrep.RegexSyntax.Hir.Literal in
theorem Literal.Extractor.extract_covers (self : Extractor) (hk : self.kind = .«prefix»)
    (lm : LookMatcher) (hay : ByteArray) (hs : Nat) {h : Hir} (hw : WF h) :
    SeqCovers (self.extract h) (MR hay (Matches lm hay hs h)) := by
  induction hw with
  | empty =>
    rw [Extractor.extract.eq_def]
    apply singleton_covers_exact
    rintro st w ⟨e, hm, rfl⟩
    cases hm
    have : ByteArray.empty.data.toList = [] := rfl
    rw [this]; simp [spanBytes]
  | look l =>
    rw [Extractor.extract.eq_def]
    apply singleton_covers_exact
    rintro st w ⟨e, hm, rfl⟩
    cases hm
    have : ByteArray.empty.data.toList = [] := rfl
    rw [this]; simp [spanBytes]
  | literal lit =>
    rw [Extractor.extract.eq_def]
    refine (Literal.Extractor.enforceLiteralLen_keeps self hk _).covers (singleton_covers_exact lit.bytes ?_)
    rintro st w ⟨e, hm, rfl⟩
    cases hm with
    | literal _ _ _ hb =>
      have := spanBytes_of_bytesAt hb
      rw [show lit.bytes.data.toList.length = lit.bytes.size from rfl] at this
      exact this
  | classBytes cls hc =>
    rw [Extractor.extract.eq_def]
    rcases extractClassBytes_spec self cls with h | ⟨s, hs, he⟩
    · show SeqCovers (self.extractClassBytes cls) _
      rw [h]; exact infinite_covers _
    · show SeqCovers (self.extractClassBytes cls) _
      rw [he]
      refine (Literal.Extractor.enforceLiteralLen_keeps self hk _).covers (hs.covers ?_)
      rintro st w ⟨e, hm, rfl⟩
      cases hm with
      | classBytes _ _ _ b hb hcl => exact ⟨b, hcl, spanBytes_of_bytesAt hb⟩
  | classUnicode cls hc =>
    rw [Extractor.extract.eq_def]
    rcases extractClassUnicode_spec self cls with h | ⟨s, hs, he⟩
    · show SeqCovers (self.extractClassUnicode cls) _
      rw [h]; exact infinite_covers _
    · show SeqCovers (self.extractClassUnicode cls) _
      rw [he]
      refine (Literal.Extractor.enforceLiteralLen_keeps self hk _).covers (hs.covers ?_)
      rintro st w ⟨e, hm, rfl⟩
      cases hm with
      | classUnicode _ _ _ c hb hcl => exact ⟨c, hcl, spanBytes_of_bytesAt hb⟩
  | repetition rep hm hsub ih =>
    rw [Extractor.extract.eq_def]
    show SeqCovers (self.extractRepetition rep) _
    refine (Literal.Extractor.extractRepetition_covers self hk lm hay hs rep ih).mono ?_
    rintro st w ⟨e, hm, rfl⟩
    cases hm with
    | repetition _ _ _ _ n hmin hmax hr => exact ⟨e, ⟨n, hmin, hmax, hr⟩, rfl⟩
  | capture cap hsub ih =>
    rcases cap with ⟨ci, cn, csub⟩
    rw [Extractor.extract.eq_def]
    show SeqCovers (self.extract csub) _
    refine ih.mono ?_
    rintro st w ⟨e, hm, rfl⟩
    cases hm with
    | capture _ _ _ _ hr => exact ⟨e, hr, rfl⟩
  | concat subs hsubs ih =>
    rw [Extractor.extract.eq_def]
    show SeqCovers (match self.kind with | .«prefix» => self.extractConcat subs | .suffix => self.extractConcat subs.reverse) _
    rw [hk]
    refine (Literal.Extractor.extractConcat_covers self hk lm hay hs subs ih).mono ?_
    rintro st w ⟨e, hm, rfl⟩
    cases hm with
    | concat _ _ _ _ hr => exact ⟨e, hr, rfl⟩
  | alternation subs hsubs ih =>
    rw [Extractor.extract.eq_def]
    show SeqCovers (self.extractAlternation subs) _
    refine (Literal.Extractor.extractAlternation_covers self hk lm hay hs subs ih).mono ?_
    rintro st w ⟨e, hm, rfl⟩
    cases hm with
    | alternation _ _ _ _ x hx hr => exact ⟨x, hx, e, hr, rfl⟩

/-- info: 'Leangrep.RegexSyntax.Hir.Literal.Extractor.extract_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Literal.Extractor.extract_covers

/-! ### The extractor's exact literals, without look-around (P20.11) -/

theorem LookSet.isEmpty_union {a b : LookSet} (h : (a.union b).isEmpty = true) :
    a.isEmpty = true ∧ b.isEmpty = true := by
  simp only [LookSet.isEmpty, LookSet.union, beq_iff_eq] at h ⊢
  exact UInt32.or_eq_zero_iff.1 h

theorem concat_lookSet (subs : Array Hir) :
    (Properties.concat subs).lookSet.isEmpty = true → ∀ x ∈ subs.toList, x.props.lookSet.isEmpty = true := by
  simp only [Properties.concat, Id.run, bind, pure, ← Array.forIn_toList, Array.toList_reverse]
  refine forIn_chain3 (G := fun (r : Properties) => r.lookSet.isEmpty = true → ∀ x ∈ subs.toList, x.props.lookSet.isEmpty = true)
    _ _ _ _ _ _ _
    (fun l b r => r.lookSet.isEmpty = true → b.lookSet.isEmpty = true ∧ ∀ x ∈ l, x.props.lookSet.isEmpty = true)
    (fun l b r => r.lookSet = b.lookSet)
    (fun l b r => r.lookSet = b.lookSet)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro b h; exact ⟨h, by simp⟩
  · intro x xs b b' r h hr hre
    obtain ⟨hb', hxs⟩ := hr hre
    have hlk : b'.lookSet = b.lookSet.union x.props.lookSet := by
      repeat' split at h
      all_goals first | (cases h; rfl) | (cases h) | simp at h
    rw [hlk] at hb'
    obtain ⟨h1, h2⟩ := LookSet.isEmpty_union hb'
    refine ⟨h1, ?_⟩
    intro y hy
    rw [List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact h2
    · exact hxs y hy
  · intro x xs b b' h
    repeat' split at h
    all_goals simp at h
  · intro b; rfl
  · intro x xs b b' r h hr
    have hlk : b'.lookSet = b.lookSet := by
      repeat' split at h
      all_goals first | (cases h; rfl) | (cases h) | simp at h
    exact hr.trans hlk
  · intro x xs b b' h
    have hlk : b'.lookSet = b.lookSet := by
      repeat' split at h
      all_goals first | (cases h; rfl) | (cases h) | simp at h
    exact hlk
  · intro b; rfl
  · intro x xs b b' r h hr
    have hlk : b'.lookSet = b.lookSet := by
      repeat' split at h
      all_goals first | (cases h; rfl) | (cases h) | simp at h
    exact hr.trans hlk
  · intro x xs b b' h
    have hlk : b'.lookSet = b.lookSet := by
      repeat' split at h
      all_goals first | (cases h; rfl) | (cases h) | simp at h
    exact hlk
  · intro r1 r2 r3 h1 h2 h3 hr3
    rw [h3, h2] at hr3
    obtain ⟨-, hall⟩ := h1 hr3
    exact hall


theorem union_lookSet (props : Array Properties) :
    (Properties.union props).lookSet.isEmpty = true → ∀ q ∈ props.toList, q.lookSet.isEmpty = true := by
  simp only [Properties.union, Id.run, bind, pure, ← Array.forIn_toList]
  refine forIn_post _ (fun l b r => r.1.lookSet.isEmpty = true → b.1.lookSet.isEmpty = true ∧
      ∀ x ∈ l, x.lookSet.isEmpty = true) ?_ ?_ ?_ _ _
    (fun (r : Properties × Bool × Bool) => r.1.lookSet.isEmpty = true → ∀ q ∈ props.toList, q.lookSet.isEmpty = true) ?_
  · intro b h; exact ⟨h, by simp⟩
  · intro x xs b b' r h hr hre
    obtain ⟨hb', hxs⟩ := hr hre
    have hlk : b'.1.lookSet = b.1.lookSet.union x.lookSet := by
      repeat' split at h
      all_goals first | (cases h; rfl) | (cases h) | simp at h
    rw [hlk] at hb'
    obtain ⟨h1, h2⟩ := LookSet.isEmpty_union hb'
    refine ⟨h1, ?_⟩
    intro y hy
    rw [List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact h2
    · exact hxs y hy
  · intro x xs b b' h
    repeat' split at h
    all_goals simp at h
  · intro r hr hre
    obtain ⟨-, hall⟩ := hr hre
    exact hall


theorem alternation_lookSet (alts : Array Hir) :
    (Properties.alternation alts).lookSet.isEmpty = true → ∀ x ∈ alts.toList, x.props.lookSet.isEmpty = true := by
  intro h x hx
  have := union_lookSet _ h x.props (by rw [Array.toList_map]; exact List.mem_map_of_mem hx)
  exact this

theorem repetition_lookSet (rep : Repetition) :
    (Properties.repetition rep).lookSet = rep.sub.props.lookSet := by
  simp only [Properties.repetition, Id.run, pure]
  split <;> split <;> rfl

theorem capture_lookSet (cap : Capture) : (Properties.capture cap).lookSet = cap.sub.props.lookSet := rfl

theorem look_lookSet (l : Look) : (Properties.look l).lookSet.isEmpty = false := by
  cases l <;> decide


/-- `w` stands in the haystack at `s`, and the HIR `h` matches exactly it, wherever it stands: the
exactness predicate of `Seq`'s exact literals when there is no look-around (P20.11). -/
def Everywhere (h : Hir) (w : List UInt8) : Prop :=
  ∀ (lm : LookMatcher) (hay : ByteArray) (hs s : Nat), BytesAt hay s w → Matches lm hay hs h s (s + w.length)

/-- The same for a concatenation. -/
def EverySeq (L : List Hir) (w : List UInt8) : Prop :=
  ∀ (lm : LookMatcher) (hay : ByteArray) (hs s : Nat), BytesAt hay s w → MatchesSeq lm hay hs L s (s + w.length)

/-- The same for `n` copies. -/
def EveryRep (sub : Hir) (n : Nat) (w : List UInt8) : Prop :=
  ∀ (lm : LookMatcher) (hay : ByteArray) (hs s : Nat), BytesAt hay s w → MatchesRep lm hay hs sub n s (s + w.length)

theorem seqExactIs_of_inexact {s : Seq} {P : List UInt8 → Prop} (h : s.isInexact = true) : SeqExactIs s P :=
  fun l hl x hx he => by rw [(isInexact_iff s).1 h l hl x hx] at he; cases he

theorem seqExactIs_makeInexact (s : Seq) (P : List UInt8 → Prop) : SeqExactIs s.makeInexact P :=
  fun l hl x hx he => by rw [makeInexact_lits hl x hx] at he; cases he

theorem Literal.Extractor.extractConcat_exactIs (self : Extractor) (hk : self.kind = .«prefix») (hirs : Array Hir)
    (ih : ∀ x ∈ hirs.toList, SeqExactIs (self.extract x) (Everywhere x)) :
    SeqExactIs (self.extractConcat hirs) (EverySeq hirs.toList) := by
  rw [Extractor.extractConcat.eq_def]
  simp only [Id.run, ← Array.forIn_toList]
  refine bind_forIn_inv2 hirs.toList
    (fun pre st => SeqExactIs st (EverySeq pre))
    (fun st => st.isInexact = true)
    (fun s : Seq => SeqExactIs s (EverySeq hirs.toList)) _ _ ?_ ?_ _ ?_
  · apply singleton_exactIs
    intro lm hay hs s hb
    exact .nil s
  · intro pre a rest st hfull hI
    have hx : a ∈ hirs.toList := by rw [hfull]; simp
    by_cases hin : st.isInexact = true
    · simp only [hin, ↓reduceIte]
      exact hin
    · simp only [hin, Bool.false_eq_true, ↓reduceIte]
      refine (Literal.Extractor.cross_exactIs self hk hI (ih a hx)).mono ?_
      rintro w ⟨w1, w2, rfl, h1, h2⟩ lm hay hs s hb
      obtain ⟨hb1, hb2⟩ := (bytesAt_append hay s w1 w2).1 hb
      rw [List.length_append, ← Nat.add_assoc]
      exact seq_append.2 ⟨s + w1.length, h1 lm hay hs s hb1, h2 lm hay hs _ hb2⟩
  · intro st h
    rcases h with h | h
    · exact seqExactIs_of_inexact h
    · exact h

theorem Literal.Extractor.extractAlternation_exactIs (self : Extractor) (hk : self.kind = .«prefix»)
    (hirs : Array Hir) (ih : ∀ x ∈ hirs.toList, SeqExactIs (self.extract x) (Everywhere x)) :
    SeqExactIs (self.extractAlternation hirs) (fun w => ∃ x ∈ hirs.toList, Everywhere x w) := by
  rw [Extractor.extractAlternation.eq_def]
  simp only [Id.run, ← Array.forIn_toList]
  refine bind_forIn_inv2 hirs.toList
    (fun pre st => SeqExactIs st (fun w => ∃ x ∈ hirs.toList, Everywhere x w))
    (fun st => SeqExactIs st (fun w => ∃ x ∈ hirs.toList, Everywhere x w))
    (fun s : Seq => SeqExactIs s (fun w => ∃ x ∈ hirs.toList, Everywhere x w)) _ _ ?_ ?_ _ ?_
  · exact empty_exactIs _
  · intro pre a rest st hfull hI
    have hx : a ∈ hirs.toList := by rw [hfull]; simp
    by_cases hin : (!st.isFinite) = true
    · simp only [hin, ↓reduceIte]
      intro l hl
      simp [Seq.isFinite, hl] at hin
    · simp only [hin, Bool.false_eq_true, ↓reduceIte]
      refine (Literal.Extractor.union_exactIs self hk hI (ih a hx)).mono ?_
      rintro w (h | h)
      · exact h
      · exact ⟨a, hx, h⟩
  · intro st h
    rcases h with h | h <;> exact h


/-- The same for a repetition, whatever its properties: some admissible number of copies. -/
def EveryR (rep : Repetition) (w : List UInt8) : Prop :=
  ∀ (lm : LookMatcher) (hay : ByteArray) (hs s : Nat), BytesAt hay s w →
    ∃ n, rep.min.toNat ≤ n ∧ (∀ m, rep.max = some m → n ≤ m.toNat) ∧
      MatchesRep lm hay hs rep.sub n s (s + w.length)

theorem Literal.Extractor.extractRepetition_exactIs (self : Extractor) (hk : self.kind = .«prefix»)
    (rep : Repetition) (ih : SeqExactIs (self.extract rep.sub) (Everywhere rep.sub)) :
    SeqExactIs (self.extractRepetition rep) (EveryR rep) := by
  rcases rep with ⟨mn, mx, gr, sub⟩
  rw [Extractor.extractRepetition.eq_def]
  simp only [Id.run]
  by_cases hmn : (mn == 0) = true
  · simp only [hmn, ↓reduceIte]
    have hmn0 : mn.toNat = 0 := by
      simp only [beq_iff_eq] at hmn; subst hmn; rfl
    have h1 : SeqExactIs (if (mx != some 1) = true then (self.extract sub).makeInexact else self.extract sub)
        (EveryR ⟨mn, mx, gr, sub⟩) := by
      by_cases hmx : (mx != some 1) = true
      · simp only [hmx, ↓reduceIte]
        exact seqExactIs_makeInexact _ _
      · simp only [hmx, Bool.false_eq_true, ↓reduceIte]
        have hmx1 : mx = some 1 := by simpa using hmx
        refine ih.mono ?_
        intro w hw lm hay hs s hb
        refine ⟨1, by simp [hmn0], ?_, ?_⟩
        · intro m hm; rw [hmx1] at hm; cases hm; simp
        · exact rep_succ_iff.2 ⟨s + w.length, hw lm hay hs s hb, .zero _ _⟩
    have h0 : SeqExactIs (Seq.singleton (Literal.exact? ByteArray.empty)) (EveryR ⟨mn, mx, gr, sub⟩) := by
      apply singleton_exactIs
      intro lm hay hs s hb
      exact ⟨0, by simp [hmn0], fun m _ => Nat.zero_le _, .zero _ s⟩
    by_cases hgr : gr = true
    · simp only [hgr, ↓reduceIte]
      exact (Literal.Extractor.union_exactIs self hk h1 h0).mono (fun w h => h.elim id id)
    · simp only [hgr, Bool.false_eq_true, ↓reduceIte]
      exact (Literal.Extractor.union_exactIs self hk h0 h1).mono (fun w h => h.elim id id)
  · simp only [hmn, Bool.false_eq_true, ↓reduceIte]
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    generalize hlim : min self.limitRepeat (UInt32.size - 1) = limit
    have hlen : (List.range' ([:min mn.toNat limit] : Std.Legacy.Range).start
        ([:min mn.toNat limit] : Std.Legacy.Range).size ([:min mn.toNat limit] : Std.Legacy.Range).step).length =
        min mn.toNat limit := by simp [Std.Legacy.Range.size]
    refine bind_forIn_inv2 (List.range' ([:min mn.toNat limit] : Std.Legacy.Range).start
        ([:min mn.toNat limit] : Std.Legacy.Range).size ([:min mn.toNat limit] : Std.Legacy.Range).step)
      (fun pre st => SeqExactIs st (EveryRep sub pre.length))
      (fun st => st.isInexact = true)
      (fun s : Seq => SeqExactIs s (EveryR ⟨mn, mx, gr, sub⟩)) _ _ ?_ ?_ _ ?_
    · apply singleton_exactIs
      intro lm hay hs s hb
      exact .zero _ s
    · intro pre a rest st hfull hI
      by_cases hin : st.isInexact = true
      · simp only [hin, ↓reduceIte]
        exact hin
      · simp only [hin, Bool.false_eq_true, ↓reduceIte]
        rw [List.length_append, List.length_singleton]
        refine (Literal.Extractor.cross_exactIs self hk hI ih).mono ?_
        rintro w ⟨w1, w2, rfl, h1, h2⟩ lm hay hs s hb
        obtain ⟨hb1, hb2⟩ := (bytesAt_append hay s w1 w2).1 hb
        rw [List.length_append, ← Nat.add_assoc]
        exact rep_snoc.2 ⟨s + w1.length, h1 lm hay hs s hb1, h2 lm hay hs _ hb2⟩
    · intro st h
      by_cases hc : (mx == some mn && decide (mn.toNat ≤ limit)) = true
      · simp only [hc, ↓reduceIte]
        rcases h with h | h
        · exact seqExactIs_of_inexact h
        · rw [hlen] at h
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
          obtain ⟨hmx, hle⟩ := hc
          refine h.mono ?_
          intro w hw lm hay hs s hb
          refine ⟨min mn.toNat limit, by simp; omega, ?_, hw lm hay hs s hb⟩
          intro m hm; rw [hmx] at hm; cases hm; exact Nat.min_le_left _ _
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        exact seqExactIs_makeInexact _ _


theorem Literal.Extractor.extract_exactIs (self : Extractor) (hk : self.kind = .«prefix») {h : Hir} (hw : WF h) :
    h.props.lookSet.isEmpty = true → SeqExactIs (self.extract h) (Everywhere h) := by
  induction hw with
  | empty =>
    intro _
    rw [Extractor.extract.eq_def]
    apply singleton_exactIs
    intro lm hay hs s hb
    exact .empty _ s
  | look l =>
    intro hl
    rw [look_lookSet] at hl
    cases hl
  | literal lit =>
    intro _
    rw [Extractor.extract.eq_def]
    refine (Literal.Extractor.enforceLiteralLen_keeps self hk _).keeps_refines.exactIs
      (singleton_exactIs lit.bytes ?_)
    intro lm hay hs s hb
    exact .literal lit _ s hb
  | classBytes cls hc =>
    intro _
    rw [Extractor.extract.eq_def]
    rcases extractClassBytes_spec self cls with h | ⟨s, hs, he⟩
    · show SeqExactIs (self.extractClassBytes cls) _
      rw [h]; exact infinite_exactIs _
    · show SeqExactIs (self.extractClassBytes cls) _
      rw [he]
      refine (Literal.Extractor.enforceLiteralLen_keeps self hk _).keeps_refines.exactIs (hs.exactIs ?_)
      rintro w ⟨b, hcl, rfl⟩ lm hay hs s hb
      exact .classBytes cls _ s b hb hcl
  | classUnicode cls hc =>
    intro _
    rw [Extractor.extract.eq_def]
    rcases extractClassUnicode_spec self cls with h | ⟨s, hs, he⟩
    · show SeqExactIs (self.extractClassUnicode cls) _
      rw [h]; exact infinite_exactIs _
    · show SeqExactIs (self.extractClassUnicode cls) _
      rw [he]
      refine (Literal.Extractor.enforceLiteralLen_keeps self hk _).keeps_refines.exactIs (hs.exactIs ?_)
      rintro w ⟨c, hcl, rfl⟩ lm hay hs s hb
      exact .classUnicode cls _ s c hb hcl
  | repetition rep hm hsub ih =>
    intro hl
    rw [Extractor.extract.eq_def]
    show SeqExactIs (self.extractRepetition rep) _
    rw [repetition_lookSet] at hl
    refine (Literal.Extractor.extractRepetition_exactIs self hk rep (ih hl)).mono ?_
    intro w hw lm hay hs s hb
    obtain ⟨n, hn1, hn2, hr⟩ := hw lm hay hs s hb
    exact .repetition rep _ s _ n hn1 hn2 hr
  | capture cap hsub ih =>
    intro hl
    rcases cap with ⟨ci, cn, csub⟩
    rw [Extractor.extract.eq_def]
    show SeqExactIs (self.extract csub) _
    refine (ih hl).mono ?_
    intro w hw lm hay hs s hb
    exact .capture _ _ s _ (hw lm hay hs s hb)
  | concat subs hsubs ih =>
    intro hl
    rw [Extractor.extract.eq_def]
    show SeqExactIs (match self.kind with | .«prefix» => self.extractConcat subs | .suffix => self.extractConcat subs.reverse) _
    rw [hk]
    have hl' := concat_lookSet subs hl
    refine (Literal.Extractor.extractConcat_exactIs self hk subs (fun x hx => ih x hx (hl' x hx))).mono ?_
    intro w hw lm hay hs s hb
    exact .concat subs _ s _ (hw lm hay hs s hb)
  | alternation subs hsubs ih =>
    intro hl
    rw [Extractor.extract.eq_def]
    show SeqExactIs (self.extractAlternation subs) _
    have hl' := alternation_lookSet subs hl
    refine (Literal.Extractor.extractAlternation_exactIs self hk subs (fun x hx => ih x hx (hl' x hx))).mono ?_
    rintro w ⟨x, hx, hw⟩ lm hay hs s hb
    exact .alternation subs _ s _ x hx (hw lm hay hs s hb)

/-- info: 'Leangrep.RegexSyntax.Hir.Literal.Extractor.extract_exactIs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Literal.Extractor.extract_exactIs

open Leangrep.RegexSyntax.Hir.Literal in
/-- primary-spec (regex-syntax): the prefix extractor's literals cover every match, and are exact when the expression
has no look-around: the union of `extract_covers` and `extract_exactIs`; the suffix extractor is not covered. -/
theorem Literal.Extractor.extract_spec (self : Extractor) (hk : self.kind = .«prefix») {h : Hir} (hw : WF h) :
    (∀ (lm : LookMatcher) (hay : ByteArray) (hs : Nat), SeqCovers (self.extract h) (MR hay (Matches lm hay hs h))) ∧
    (h.props.lookSet.isEmpty = true → SeqExactIs (self.extract h) (Everywhere h)) :=
  ⟨fun lm hay hs => Literal.Extractor.extract_covers self hk lm hay hs hw, Literal.Extractor.extract_exactIs self hk hw⟩

/-- info: 'Leangrep.RegexSyntax.Hir.Literal.Extractor.extract_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Literal.Extractor.extract_spec
