import LeangrepProofs.RegexSyntax.Hir
import Leangrep.RegexSyntax.Hir.Literal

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
