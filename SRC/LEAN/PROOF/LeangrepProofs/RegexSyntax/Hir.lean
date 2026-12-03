import CODE.Leangrep.RegexSyntax
import CODE.Leangrep.RegexAutomata.Util.Look
import PROOF.LeangrepProofs.RegexSyntax.Hir.Interval
import PROOF.LeangrepProofs.RegexSyntax.Utf8

/-!
# The meaning of an HIR, over bytes (PLAN.md Phase 20)

The specification every theorem of Phase 20 is stated against. `Matches lm hay hs h s e`: the HIR
`h` matches the bytes `hay[s:e]`; look-around reads the whole haystack, with `hs` as its logical
start (`Input.haystackStart`), and `lm` decides each assertion (the NFA's `LookMatcher`). It is the
language only: which of several matches an engine reports (leftmost-first priority, capture groups)
is PLAN.md NP-7, not this phase.

`matchEndsB` (the block between the marker lines; suite `regex-spec` has the same text, and
`scripts/lint.sh` compares the two) is its runnable form, which the suite runs against the engine;
`matchEndsB_iff` (P20.2) ties them. `WF` is an HIR as the smart constructors build it; the
translator's output is one (`TranslatesWF`: tested by `regex-spec`, not proved).

Structure after lean-regex (`reference/lean-regex`, commit `b268c97`, Apache-2.0):
`correctness/RegexCorrectness/Data/Expr/Semantics/Captures.lean` (`Expr.Captures`, a relation per
constructor) and `correctness/RegexCorrectness/Spec.lean` (`SearchProblem`). Nothing is copied: that
semantics is over `String` positions without priority or look-around matchers, and its library needs
Mathlib (D-020).

Main definitions: `Matches`, `MatchesSeq`, `MatchesRep`, `matchEndsB`, `WF`, `TranslatesWF`.
-/
namespace Leangrep.RegexSyntax.Hir
open Leangrep.RegexAutomata.Util.Look (LookMatcher)

-- BEGIN matchEndsB
/-- The bytes `w` stand in `hay` from offset `s` on (all of them: a short haystack fails). -/
def BytesAt (hay : ByteArray) (s : Nat) (w : List UInt8) : Prop :=
  (hay.data.toList.drop s).take w.length = w

/-- `b` is in one of the class's ranges. -/
def ClassBytes.Has (cls : ClassBytes) (b : UInt8) : Prop :=
  ∃ r ∈ cls.ranges.toList, r.start ≤ b ∧ b ≤ r.end

/-- `c` is in one of the class's ranges. -/
def ClassUnicode.Has (cls : ClassUnicode) (c : Char) : Prop :=
  ∃ r ∈ cls.ranges.toList, r.start ≤ c ∧ c ≤ r.end

/-- The scalar value whose UTF-8 encoding is exactly `w` (one to four bytes), if there is one. The
value is computed from the bytes' payload bits and kept only if it encodes back to `w`. -/
def decodeOne (w : List UInt8) : Option Char :=
  let v : Nat := match w with
    | [b0] => b0.toNat
    | [b0, b1] => b0.toNat % 32 * 64 + b1.toNat % 64
    | [b0, b1, b2] => b0.toNat % 16 * 4096 + b1.toNat % 64 * 64 + b2.toNat % 64
    | [b0, b1, b2, b3] =>
      b0.toNat % 8 * 262144 + b1.toNat % 64 * 4096 + b2.toNat % 64 * 64 + b3.toNat % 64
    | _ => 0
  let c := Char.ofNat v
  if String.utf8EncodeChar c == w then some c else none

/-- The positions after exactly `n` more copies, from the positions `cur` (`f` gives the ends of
one copy from a start). -/
def iterEnds (f : Nat → List Nat) : Nat → List Nat → List Nat
  | 0, cur => cur
  | n + 1, cur => iterEnds f n (cur.flatMap f).eraseDups

/-- `acc` and the positions after one to `j` more copies from `cur`. -/
def moreEnds (f : Nat → List Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc
  | j + 1, cur, acc =>
    let nxt := (cur.flatMap f).eraseDups
    moreEnds f j nxt (acc ++ nxt).eraseDups

/-- The ends of `min` to `max` copies from `s` (none if `max < min`); with no `max`, `min + bound`
copies at most, which is enough when `bound` is at least the bytes left (a copy that matches the
empty string can be dropped above `min`). -/
def repEnds (f : Nat → List Nat) (min : Nat) (max : Option Nat) (bound s : Nat) : List Nat :=
  if max.any (· < min) then [] else
  let base := iterEnds f min [s]
  let extra := match max with
    | some m => Nat.min (m - min) bound
    | none => bound
  moreEnds f extra base base

/-- The runnable form of `Matches`: every `e` with `Matches lm hay hs h s e` (`matchEndsB_iff`),
possibly with repeats. -/
def matchEndsB (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (h : Hir) (s : Nat) : List Nat :=
  match h with
  | ⟨.empty, _⟩ => [s]
  | ⟨.literal lit, _⟩ =>
    if (hay.data.toList.drop s).take lit.bytes.size == lit.bytes.data.toList then [s + lit.bytes.size]
    else []
  | ⟨.class (.bytes cls), _⟩ =>
    match hay.data.toList.drop s with
    | b :: _ => if cls.ranges.toList.any (fun r => r.start ≤ b && b ≤ r.end) then [s + 1] else []
    | [] => []
  | ⟨.class (.unicode cls), _⟩ =>
    (List.range 4).filterMap fun k =>
      let w := (hay.data.toList.drop s).take (k + 1)
      match decodeOne w with
      | some c =>
        if w.length == k + 1 && cls.ranges.toList.any (fun r => r.start ≤ c && c ≤ r.end) then
          some (s + k + 1)
        else none
      | none => none
  | ⟨.look look, _⟩ => if lm.matches look hay s hs then [s] else []
  | ⟨.capture ⟨_, _, sub⟩, _⟩ => matchEndsB lm hay hs sub s
  | ⟨.repetition ⟨min, max, _, sub⟩, _⟩ =>
    repEnds (fun m => matchEndsB lm hay hs sub m) min.toNat (max.map UInt32.toNat)
      (hay.size - s + 1) s
  | ⟨.concat subs, _⟩ =>
    subs.foldl (fun acc x => (acc.flatMap fun m => matchEndsB lm hay hs x m).eraseDups) [s]
  | ⟨.alternation subs, _⟩ => subs.foldl (fun acc x => acc ++ matchEndsB lm hay hs x s) []
-- END matchEndsB

mutual
/-- `h` matches `hay[s:e]`. Look-around reads the whole haystack, with `hs` as its logical start
(`Input.haystackStart`) and `lm` deciding each assertion. Language only: no priority. -/
inductive Matches (lm : LookMatcher) (hay : ByteArray) (hs : Nat) : Hir → Nat → Nat → Prop
  | empty (p : Properties) (s : Nat) : Matches lm hay hs ⟨.empty, p⟩ s s
  | literal (lit : Literal) (p : Properties) (s : Nat) (h : BytesAt hay s lit.bytes.data.toList) :
      Matches lm hay hs ⟨.literal lit, p⟩ s (s + lit.bytes.size)
  | classBytes (cls : ClassBytes) (p : Properties) (s : Nat) (b : UInt8) (hb : BytesAt hay s [b])
      (hc : cls.Has b) : Matches lm hay hs ⟨.class (.bytes cls), p⟩ s (s + 1)
  | classUnicode (cls : ClassUnicode) (p : Properties) (s : Nat) (c : Char)
      (hb : BytesAt hay s (String.utf8EncodeChar c)) (hc : cls.Has c) :
      Matches lm hay hs ⟨.class (.unicode cls), p⟩ s (s + (String.utf8EncodeChar c).length)
  | look (look : Look) (p : Properties) (s : Nat) (h : lm.matches look hay s hs = true) :
      Matches lm hay hs ⟨.look look, p⟩ s s
  | repetition (rep : Repetition) (p : Properties) (s e n : Nat) (hmin : rep.min.toNat ≤ n)
      (hmax : ∀ m, rep.max = some m → n ≤ m.toNat) (h : MatchesRep lm hay hs rep.sub n s e) :
      Matches lm hay hs ⟨.repetition rep, p⟩ s e
  | capture (cap : Capture) (p : Properties) (s e : Nat) (h : Matches lm hay hs cap.sub s e) :
      Matches lm hay hs ⟨.capture cap, p⟩ s e
  | concat (subs : Array Hir) (p : Properties) (s e : Nat) (h : MatchesSeq lm hay hs subs.toList s e) :
      Matches lm hay hs ⟨.concat subs, p⟩ s e
  | alternation (subs : Array Hir) (p : Properties) (s e : Nat) (x : Hir) (hx : x ∈ subs.toList)
      (h : Matches lm hay hs x s e) : Matches lm hay hs ⟨.alternation subs, p⟩ s e
/-- The members of a list match one after the other, from `s` to `e`. -/
inductive MatchesSeq (lm : LookMatcher) (hay : ByteArray) (hs : Nat) : List Hir → Nat → Nat → Prop
  | nil (s : Nat) : MatchesSeq lm hay hs [] s s
  | cons (x : Hir) (xs : List Hir) (s m e : Nat) (h1 : Matches lm hay hs x s m)
      (h2 : MatchesSeq lm hay hs xs m e) : MatchesSeq lm hay hs (x :: xs) s e
/-- `n` copies of `x` match one after the other, from `s` to `e`. -/
inductive MatchesRep (lm : LookMatcher) (hay : ByteArray) (hs : Nat) : Hir → Nat → Nat → Nat → Prop
  | zero (x : Hir) (s : Nat) : MatchesRep lm hay hs x 0 s s
  | succ (x : Hir) (n s m e : Nat) (h1 : Matches lm hay hs x s m) (h2 : MatchesRep lm hay hs x n m e) :
      MatchesRep lm hay hs x (n + 1) s e
end

/-- An HIR as the smart constructors build it: each node's properties are the ones its constructor
computes, each class is canonical (`CanonB`, `CanonU`, P13.33), a repetition's minimum is at most its
maximum. The translator's output is (`TranslatesWF`, tested); the smart constructors keep it (P20.4). -/
inductive WF : Hir → Prop
  | empty : WF ⟨.empty, Properties.empty⟩
  | literal (lit : Literal) : WF ⟨.literal lit, Properties.ofLiteral lit⟩
  | classBytes (cls : ClassBytes) (h : CanonB cls.ranges) :
      WF ⟨.class (.bytes cls), Properties.class (.bytes cls)⟩
  | classUnicode (cls : ClassUnicode) (h : CanonU cls.ranges) :
      WF ⟨.class (.unicode cls), Properties.class (.unicode cls)⟩
  | look (l : Look) : WF ⟨.look l, Properties.look l⟩
  | repetition (rep : Repetition) (hm : ∀ m, rep.max = some m → rep.min ≤ m) (h : WF rep.sub) :
      WF ⟨.repetition rep, Properties.repetition rep⟩
  | capture (cap : Capture) (h : WF cap.sub) : WF ⟨.capture cap, Properties.capture cap⟩
  | concat (subs : Array Hir) (h : ∀ x ∈ subs.toList, WF x) : WF ⟨.concat subs, Properties.concat subs⟩
  | alternation (subs : Array Hir) (h : ∀ x ∈ subs.toList, WF x) :
      WF ⟨.alternation subs, Properties.alternation subs⟩

/-- The translator's output, from the parser's, is well formed: tested (suite `regex-spec`), not proved. -/
def TranslatesWF : Prop :=
  ∀ (pc : ParserConfig) (tc : TranslatorConfig) (pattern : String) (ast : Ast) (h : Hir),
    Ast.parse pc pattern = .ok ast → tc.build.translate pattern ast = .ok h → h.WF

/-! ### `matchEndsB_iff` and `Matches.le` (P20.2) -/

open Leangrep.RegexSyntax.Utf8 (encN encode_map encN_1 encN_2 encN_3 encN_4)

theorem encLen (c : Char) : 1 ≤ (String.utf8EncodeChar c).length ∧ (String.utf8EncodeChar c).length ≤ 4 := by
  have h := congrArg List.length (encode_map c)
  rw [List.length_map] at h
  rw [h]
  by_cases h1 : c.val.toNat ≤ 127
  · rw [encN_1 _ h1]; simp
  by_cases h2 : c.val.toNat ≤ 2047
  · rw [encN_2 _ (by omega) h2]; simp
  by_cases h3 : c.val.toNat ≤ 65535
  · rw [encN_3 _ (by omega) h3]; simp
  · rw [encN_4 _ (by omega)]; simp

theorem BytesAt.bound {hay : ByteArray} {s : Nat} {w : List UInt8} (h : BytesAt hay s w) :
    s + w.length ≤ max s hay.size := by
  have := congrArg List.length h
  simp only [List.length_take, List.length_drop, Array.length_toList] at this
  have hs : hay.data.size = hay.size := rfl
  omega

theorem decodeOne_of_enc (c : Char) : decodeOne (String.utf8EncodeChar c) = some c := by
  have hm := encode_map c
  have hv : c.val.toNat < 0x110000 := by
    have := c.valid
    rcases this with h | h <;> omega
  have hc : Char.ofNat c.val.toNat = c := Char.ofNat_toNat c
  have hct : c.toNat = c.val.toNat := rfl
  unfold decodeOne
  generalize hw : String.utf8EncodeChar c = w at hm ⊢
  by_cases h1 : c.val.toNat ≤ 127
  · rw [encN_1 _ h1] at hm
    rcases w with _ | ⟨b0, _ | ⟨b1, w⟩⟩ <;> simp at hm
    simp [hm, hw]
  by_cases h2 : c.val.toNat ≤ 2047
  · rw [encN_2 _ (by omega) h2] at hm
    rcases w with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, w⟩⟩⟩ <;> simp at hm
    obtain ⟨hm0, hm1⟩ := hm
    have : b0.toNat % 32 * 64 + b1.toNat % 64 = c.val.toNat := by omega
    simp [this, hw]
  by_cases h3 : c.val.toNat ≤ 65535
  · rw [encN_3 _ (by omega) h3] at hm
    rcases w with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, w⟩⟩⟩⟩ <;> simp at hm
    obtain ⟨hm0, hm1, hm2⟩ := hm
    have : b0.toNat % 16 * 4096 + b1.toNat % 64 * 64 + b2.toNat % 64 = c.val.toNat := by omega
    simp [this, hw]
  · rw [encN_4 _ (by omega)] at hm
    rcases w with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, w⟩⟩⟩⟩⟩ <;> simp at hm
    obtain ⟨hm0, hm1, hm2, hm3⟩ := hm
    have : b0.toNat % 8 * 262144 + b1.toNat % 64 * 4096 + b2.toNat % 64 * 64 + b3.toNat % 64 = c.val.toNat := by omega
    simp [this, hw]

theorem decodeOne_some {w : List UInt8} {c : Char} (h : decodeOne w = some c) :
    String.utf8EncodeChar c = w := by
  revert h
  simp only [decodeOne]
  generalize Char.ofNat _ = c0
  split
  · next hb => intro h; cases h; simpa using hb
  · intro h; cases h

mutual
/-- A match runs forward (`s ≤ e`) and stays inside the haystack, or is empty past its end
(`e ≤ max s hay.size`). After lean-regex's `Expr.Captures.le`
(correctness/RegexCorrectness/Data/Expr/Semantics/Captures.lean). -/
theorem Matches.span {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {h : Hir} {s e : Nat}
    (hm : Matches lm hay hs h s e) : s ≤ e ∧ e ≤ max s hay.size :=
  match hm with
  | .empty _ _ => by omega
  | .literal lit _ _ hb => by
    have := hb.bound
    have hl : lit.bytes.data.toList.length = lit.bytes.size := by rw [Array.length_toList]; rfl
    omega
  | .classBytes _ _ _ _ hb _ => by
    have := hb.bound
    simp only [List.length_cons, List.length_nil] at this; omega
  | .classUnicode _ _ _ _ hb _ => by
    have := hb.bound
    omega
  | .look _ _ _ _ => by omega
  | .repetition _ _ _ _ _ _ _ hr => MatchesRep.span hr
  | .capture _ _ _ _ hc => Matches.span hc
  | .concat _ _ _ _ hq => MatchesSeq.span hq
  | .alternation _ _ _ _ _ _ hx => Matches.span hx
theorem MatchesSeq.span {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {l : List Hir} {s e : Nat}
    (hm : MatchesSeq lm hay hs l s e) : s ≤ e ∧ e ≤ max s hay.size :=
  match hm with
  | .nil _ => by omega
  | .cons _ _ _ _ _ h1 h2 => by
    have := Matches.span h1
    have := MatchesSeq.span h2
    omega
theorem MatchesRep.span {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {x : Hir} {n s e : Nat}
    (hm : MatchesRep lm hay hs x n s e) : s ≤ e ∧ e ≤ max s hay.size :=
  match hm with
  | .zero _ _ => by omega
  | .succ _ _ _ _ _ h1 h2 => by
    have := Matches.span h1
    have := MatchesRep.span h2
    omega
end

section rep
variable {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {x : Hir}

theorem rep_zero_iff {s e : Nat} : MatchesRep lm hay hs x 0 s e ↔ s = e :=
  ⟨fun h => by cases h; rfl, fun h => h ▸ .zero x s⟩

theorem rep_succ_iff {n s e : Nat} :
    MatchesRep lm hay hs x (n + 1) s e ↔ ∃ m, Matches lm hay hs x s m ∧ MatchesRep lm hay hs x n m e :=
  ⟨fun h => by cases h with | succ _ _ _ m _ h1 h2 => exact ⟨m, h1, h2⟩,
   fun ⟨m, h1, h2⟩ => .succ x n s m e h1 h2⟩

theorem rep_append {a b s m e : Nat} (h1 : MatchesRep lm hay hs x a s m) (h2 : MatchesRep lm hay hs x b m e) :
    MatchesRep lm hay hs x (a + b) s e :=
  match h1 with
  | .zero _ _ => by simpa using h2
  | .succ _ _ _ _ _ hx hr => by
    rw [Nat.add_right_comm]
    exact .succ _ _ _ _ _ hx (rep_append hr h2)

theorem rep_split {a b s e : Nat} (h : MatchesRep lm hay hs x (a + b) s e) :
    ∃ m, MatchesRep lm hay hs x a s m ∧ MatchesRep lm hay hs x b m e := by
  induction a generalizing s with
  | zero => exact ⟨s, .zero x s, by simpa using h⟩
  | succ a ih =>
    rw [Nat.add_right_comm] at h
    obtain ⟨m, hx, hr⟩ := rep_succ_iff.mp h
    obtain ⟨m', h1, h2⟩ := ih hr
    exact ⟨m', .succ _ _ _ _ _ hx h1, h2⟩

/-- A copy that matches the empty string can be dropped above the minimum. -/
theorem rep_drop {n s e : Nat} (h : MatchesRep lm hay hs x n s e) (mn : Nat) (hmn : mn ≤ n) :
    ∃ n', mn ≤ n' ∧ n' ≤ n ∧ n' ≤ mn + (e - s) ∧ MatchesRep lm hay hs x n' s e :=
  match h with
  | .zero _ _ => ⟨0, hmn, Nat.le_refl _, by omega, .zero _ _⟩
  | .succ _ n s m e hx hr => by
    have hme := (MatchesRep.span hr).1
    have hsm := (Matches.span hx).1
    rcases Nat.eq_or_lt_of_le hsm with rfl | hlt
    · by_cases hc : mn ≤ n
      · obtain ⟨n', h1, h2, h3, h4⟩ := rep_drop hr mn hc
        exact ⟨n', h1, by omega, h3, h4⟩
      · exact ⟨n + 1, hmn, Nat.le_refl _, by omega, .succ _ _ _ _ _ hx hr⟩
    · obtain ⟨n', h1, h2, h3, h4⟩ := rep_drop hr (mn - 1) (by omega)
      exact ⟨n' + 1, by omega, by omega, by omega, .succ _ _ _ _ _ hx h4⟩

theorem mem_next {f : Nat → List Nat} (hf : ∀ m e, e ∈ f m ↔ Matches lm hay hs x m e) {cur : List Nat} {e : Nat} :
    e ∈ (cur.flatMap f).eraseDups ↔ ∃ m ∈ cur, Matches lm hay hs x m e := by
  rw [List.mem_eraseDups, List.mem_flatMap]
  exact ⟨fun ⟨m, hm, he⟩ => ⟨m, hm, (hf m e).mp he⟩, fun ⟨m, hm, he⟩ => ⟨m, hm, (hf m e).mpr he⟩⟩

theorem iterEnds_iff {f : Nat → List Nat} (hf : ∀ m e, e ∈ f m ↔ Matches lm hay hs x m e) (n : Nat) :
    ∀ (cur : List Nat) (e : Nat), e ∈ iterEnds f n cur ↔ ∃ m ∈ cur, MatchesRep lm hay hs x n m e := by
  induction n with
  | zero =>
    intro cur e
    simp only [iterEnds, rep_zero_iff]
    exact ⟨fun h => ⟨e, h, rfl⟩, fun ⟨m, hm, h⟩ => h ▸ hm⟩
  | succ n ih =>
    intro cur e
    simp only [iterEnds, ih, mem_next hf, rep_succ_iff]
    exact ⟨fun ⟨m', ⟨m, hm, hx⟩, hr⟩ => ⟨m, hm, m', hx, hr⟩,
      fun ⟨m, hm, m', hx, hr⟩ => ⟨m', ⟨m, hm, hx⟩, hr⟩⟩

theorem moreEnds_iff {f : Nat → List Nat} (hf : ∀ m e, e ∈ f m ↔ Matches lm hay hs x m e) (j : Nat) :
    ∀ (cur acc : List Nat) (e : Nat), e ∈ moreEnds f j cur acc ↔
      e ∈ acc ∨ ∃ i, 1 ≤ i ∧ i ≤ j ∧ ∃ m ∈ cur, MatchesRep lm hay hs x i m e := by
  induction j with
  | zero =>
    intro cur acc e
    simp only [moreEnds]
    exact ⟨Or.inl, fun h => h.elim id fun ⟨i, h1, h2, _⟩ => absurd h2 (by omega)⟩
  | succ j ih =>
    intro cur acc e
    simp only [moreEnds, ih, List.mem_eraseDups, List.mem_append, mem_next hf]
    constructor
    · rintro ((h | ⟨m, hm, hx⟩) | ⟨i, h1, h2, m', ⟨m, hm, hx⟩, hr⟩)
      · exact Or.inl h
      · exact Or.inr ⟨1, by omega, by omega, m, hm, .succ _ _ _ _ _ hx (.zero _ _)⟩
      · exact Or.inr ⟨i + 1, by omega, by omega, m, hm, .succ _ _ _ _ _ hx hr⟩
    · rintro (h | ⟨i, h1, h2, m, hm, hr⟩)
      · exact Or.inl (Or.inl h)
      · obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        obtain ⟨m', hx, hr'⟩ := rep_succ_iff.mp hr
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · obtain rfl := rep_zero_iff.mp hr'
          exact Or.inl (Or.inr ⟨m, hm, hx⟩)
        · exact Or.inr ⟨i, hi, by omega, m', ⟨m, hm, hx⟩, hr'⟩

theorem moreEnds_base {f : Nat → List Nat} (hf : ∀ m e, e ∈ f m ↔ Matches lm hay hs x m e)
    (mn extra s e : Nat) :
    e ∈ moreEnds f extra (iterEnds f mn [s]) (iterEnds f mn [s]) ↔
      ∃ n, mn ≤ n ∧ n ≤ mn + extra ∧ MatchesRep lm hay hs x n s e := by
  have hb : ∀ m, m ∈ iterEnds f mn [s] ↔ MatchesRep lm hay hs x mn s m := by
    intro m
    rw [iterEnds_iff hf]
    exact ⟨fun ⟨m', hm', h⟩ => by simp at hm'; exact hm' ▸ h, fun h => ⟨s, by simp, h⟩⟩
  rw [moreEnds_iff hf, hb]
  constructor
  · rintro (h | ⟨i, h1, h2, m, hm, hr⟩)
    · exact ⟨mn, Nat.le_refl _, by omega, h⟩
    · obtain hm := (hb m).mp (by simpa [hb] using hm)
      exact ⟨mn + i, by omega, by omega, rep_append hm hr⟩
  · rintro ⟨n, h1, h2, hr⟩
    obtain ⟨i, rfl⟩ : ∃ i, n = mn + i := ⟨n - mn, by omega⟩
    obtain ⟨m, hm, hr'⟩ := rep_split hr
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · obtain rfl := rep_zero_iff.mp hr'
      exact Or.inl hm
    · exact Or.inr ⟨i, hi, by omega, m, (hb m).mpr hm, hr'⟩

theorem repEnds_iff {f : Nat → List Nat} (hf : ∀ m e, e ∈ f m ↔ Matches lm hay hs x m e)
    (mn : Nat) (mx : Option Nat) (s e : Nat) :
    e ∈ repEnds f mn mx (hay.size - s + 1) s ↔
      ∃ n, mn ≤ n ∧ (∀ m, mx = some m → n ≤ m) ∧ MatchesRep lm hay hs x n s e := by
  unfold repEnds
  cases mx with
  | none =>
    simp only [Option.any_none, Bool.false_eq_true, ↓reduceIte]
    rw [moreEnds_base hf]
    constructor
    · rintro ⟨n, h1, h2, h3⟩; exact ⟨n, h1, by simp, h3⟩
    · rintro ⟨n, h1, -, h3⟩
      obtain ⟨n', a1, a2, a3, a4⟩ := rep_drop h3 mn h1
      have := (MatchesRep.span h3).2
      exact ⟨n', a1, by omega, a4⟩
  | some m =>
    by_cases hlt : m < mn
    · simp only [Option.any_some, hlt, decide_true, ↓reduceIte, List.not_mem_nil, false_iff]
      rintro ⟨n, h1, h2, -⟩
      have := h2 m rfl; omega
    · simp only [Option.any_some, hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [moreEnds_base hf]
      constructor
      · rintro ⟨n, h1, h2, h3⟩
        have : Nat.min (m - mn) (hay.size - s + 1) ≤ m - mn := Nat.min_le_left _ _
        exact ⟨n, h1, by intro m' h; cases h; omega, h3⟩
      · rintro ⟨n, h1, h2, h3⟩
        have hn := h2 m rfl
        obtain ⟨n', a1, a2, a3, a4⟩ := rep_drop h3 mn h1
        have := (MatchesRep.span h3).2
        have : n' - mn ≤ Nat.min (m - mn) (hay.size - s + 1) := Nat.le_min.mpr ⟨by omega, by omega⟩
        exact ⟨n', a1, by omega, a4⟩
end rep

theorem seq_nil_iff {lm : LookMatcher} {hay : ByteArray} {hs s e : Nat} :
    MatchesSeq lm hay hs [] s e ↔ s = e :=
  ⟨fun h => by cases h; rfl, fun h => h ▸ .nil s⟩

theorem seq_cons_iff {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {x : Hir} {xs : List Hir} {s e : Nat} :
    MatchesSeq lm hay hs (x :: xs) s e ↔ ∃ m, Matches lm hay hs x s m ∧ MatchesSeq lm hay hs xs m e :=
  ⟨fun h => by cases h with | cons _ _ _ m _ h1 h2 => exact ⟨m, h1, h2⟩,
   fun ⟨m, h1, h2⟩ => .cons x xs s m e h1 h2⟩

theorem foldl_concat {lm : LookMatcher} {hay : ByteArray} {hs : Nat} (F : Hir → Nat → List Nat) (L : List Hir)
    (hF : ∀ x ∈ L, ∀ m e, e ∈ F x m ↔ Matches lm hay hs x m e) :
    ∀ (cur : List Nat) (e : Nat),
      e ∈ L.foldl (fun acc x => (acc.flatMap (F x)).eraseDups) cur ↔ ∃ m ∈ cur, MatchesSeq lm hay hs L m e := by
  induction L with
  | nil =>
    intro cur e
    simp only [List.foldl_nil, seq_nil_iff]
    exact ⟨fun h => ⟨e, h, rfl⟩, fun ⟨m, hm, h⟩ => h ▸ hm⟩
  | cons x xs ih =>
    intro cur e
    simp only [List.foldl_cons]
    rw [ih (fun y hy => hF y (List.mem_cons_of_mem _ hy))]
    simp only [mem_next (hF x (List.mem_cons_self ..)), seq_cons_iff]
    exact ⟨fun ⟨m', ⟨m, hm, hx⟩, hr⟩ => ⟨m, hm, m', hx, hr⟩,
      fun ⟨m, hm, m', hx, hr⟩ => ⟨m', ⟨m, hm, hx⟩, hr⟩⟩

theorem foldl_alt {lm : LookMatcher} {hay : ByteArray} {hs s : Nat} (F : Hir → List Nat) (L : List Hir)
    (hF : ∀ x ∈ L, ∀ e, e ∈ F x ↔ Matches lm hay hs x s e) :
    ∀ (acc : List Nat) (e : Nat),
      e ∈ L.foldl (fun acc x => acc ++ F x) acc ↔ e ∈ acc ∨ ∃ x ∈ L, Matches lm hay hs x s e := by
  induction L with
  | nil => intro acc e; simp
  | cons x xs ih =>
    intro acc e
    simp only [List.foldl_cons]
    rw [ih (fun y hy => hF y (List.mem_cons_of_mem _ hy)), List.mem_append, hF x (List.mem_cons_self ..)]
    constructor
    · rintro ((h | h) | ⟨y, hy, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨x, List.mem_cons_self .., h⟩
      · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, h⟩
    · rintro (h | ⟨y, hy, h⟩)
      · exact Or.inl (Or.inl h)
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨y, hy, h⟩

section inv
variable {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {p : Properties} {s e : Nat}

theorem matches_empty_iff : Matches lm hay hs ⟨.empty, p⟩ s e ↔ e = s :=
  ⟨fun h => by cases h; rfl, fun h => by subst h; exact .empty p _⟩

theorem matches_literal_iff {lit : Literal} :
    Matches lm hay hs ⟨.literal lit, p⟩ s e ↔ BytesAt hay s lit.bytes.data.toList ∧ e = s + lit.bytes.size :=
  ⟨fun h => by cases h with | literal _ _ _ hb => exact ⟨hb, rfl⟩,
   fun ⟨hb, he⟩ => he ▸ .literal lit p s hb⟩

theorem matches_classBytes_iff {cls : ClassBytes} :
    Matches lm hay hs ⟨.class (.bytes cls), p⟩ s e ↔ ∃ b, BytesAt hay s [b] ∧ cls.Has b ∧ e = s + 1 :=
  ⟨fun h => by cases h with | classBytes _ _ _ b hb hc => exact ⟨b, hb, hc, rfl⟩,
   fun ⟨b, hb, hc, he⟩ => he ▸ .classBytes cls p s b hb hc⟩

theorem matches_classUnicode_iff {cls : ClassUnicode} :
    Matches lm hay hs ⟨.class (.unicode cls), p⟩ s e ↔
      ∃ c, BytesAt hay s (String.utf8EncodeChar c) ∧ cls.Has c ∧ e = s + (String.utf8EncodeChar c).length :=
  ⟨fun h => by cases h with | classUnicode _ _ _ c hb hc => exact ⟨c, hb, hc, rfl⟩,
   fun ⟨c, hb, hc, he⟩ => he ▸ .classUnicode cls p s c hb hc⟩

theorem matches_look_iff {l : Look} :
    Matches lm hay hs ⟨.look l, p⟩ s e ↔ lm.matches l hay s hs = true ∧ e = s :=
  ⟨fun h => by cases h with | look _ _ _ hl => exact ⟨hl, rfl⟩,
   fun ⟨hl, he⟩ => he ▸ .look l p s hl⟩

theorem matches_capture_iff {cap : Capture} :
    Matches lm hay hs ⟨.capture cap, p⟩ s e ↔ Matches lm hay hs cap.sub s e :=
  ⟨fun h => by cases h with | capture _ _ _ _ hc => exact hc, fun h => .capture cap p s e h⟩

theorem matches_repetition_iff {rep : Repetition} :
    Matches lm hay hs ⟨.repetition rep, p⟩ s e ↔
      ∃ n, rep.min.toNat ≤ n ∧ (∀ m, rep.max = some m → n ≤ m.toNat) ∧ MatchesRep lm hay hs rep.sub n s e :=
  ⟨fun h => by cases h with | repetition _ _ _ _ n hmin hmax hr => exact ⟨n, hmin, hmax, hr⟩,
   fun ⟨n, hmin, hmax, hr⟩ => .repetition rep p s e n hmin hmax hr⟩

theorem matches_concat_iff {subs : Array Hir} :
    Matches lm hay hs ⟨.concat subs, p⟩ s e ↔ MatchesSeq lm hay hs subs.toList s e :=
  ⟨fun h => by cases h with | concat _ _ _ _ hq => exact hq, fun h => .concat subs p s e h⟩

theorem matches_alternation_iff {subs : Array Hir} :
    Matches lm hay hs ⟨.alternation subs, p⟩ s e ↔ ∃ x ∈ subs.toList, Matches lm hay hs x s e :=
  ⟨fun h => by cases h with | alternation _ _ _ _ x hx h => exact ⟨x, hx, h⟩,
   fun ⟨x, hx, h⟩ => .alternation subs p s e x hx h⟩

theorem hasB_iff {cls : ClassBytes} {b : UInt8} :
    cls.Has b ↔ (cls.ranges.toList.any fun r => decide (r.start ≤ b) && decide (b ≤ r.end)) = true := by
  simp only [ClassBytes.Has, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]

theorem hasU_iff {cls : ClassUnicode} {c : Char} :
    cls.Has c ↔ (cls.ranges.toList.any fun r => decide (r.start ≤ c) && decide (c ≤ r.end)) = true := by
  simp only [ClassUnicode.Has, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]

theorem bytesAt_cons {hay : ByteArray} {s : Nat} {b b' : UInt8} {t : List UInt8}
    (h : List.drop s hay.data.toList = b :: t) : BytesAt hay s [b'] ↔ b = b' := by
  simp [BytesAt, h]
end inv

/-- primary-spec (spec): the runnable form decides the semantics. -/
theorem matchEndsB_iff (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (h : Hir) (s e : Nat) :
    e ∈ matchEndsB lm hay hs h s ↔ Matches lm hay hs h s e := by
  revert e
  induction h, s using matchEndsB.induct lm hay hs
  · intro e; rw [matchEndsB.eq_def]; simp [matches_empty_iff]
  · next s lit props hc =>
    intro e
    rw [matchEndsB.eq_def]
    dsimp only
    simp only [hc, ↓reduceIte]
    have hl : lit.bytes.data.toList.length = lit.bytes.size := by rw [Array.length_toList]; rfl
    have hb : BytesAt hay s lit.bytes.data.toList := by
      unfold BytesAt; rw [hl]; exact beq_iff_eq.mp hc
    rw [matches_literal_iff, List.mem_singleton]
    exact ⟨fun h => ⟨hb, h⟩, fun h => h.2⟩
  · next s lit props hc =>
    intro e
    rw [matchEndsB.eq_def]
    dsimp only
    simp only [hc]
    rw [matches_literal_iff]
    have hl : lit.bytes.data.toList.length = lit.bytes.size := by rw [Array.length_toList]; rfl
    refine ⟨fun h => absurd h (List.not_mem_nil), fun ⟨hb, _⟩ => absurd ?_ hc⟩
    unfold BytesAt at hb; rw [hl] at hb; exact beq_iff_eq.mpr hb
  · next s cls props b t hd hany =>
    intro e
    rw [matchEndsB.eq_def]
    dsimp only
    rw [hd]
    dsimp only
    simp only [hany, ↓reduceIte]
    rw [matches_classBytes_iff, List.mem_singleton]
    exact ⟨fun h => ⟨b, (bytesAt_cons hd).mpr rfl, hasB_iff.mpr hany, h⟩, fun ⟨_, _, _, h⟩ => h⟩
  · next s cls props b t hd hany =>
    intro e
    rw [matchEndsB.eq_def]
    dsimp only
    rw [hd]
    dsimp only
    simp only [hany]
    rw [matches_classBytes_iff]
    refine ⟨fun h => absurd h (List.not_mem_nil), fun ⟨b', hb, hc, _⟩ => absurd ?_ hany⟩
    obtain rfl := (bytesAt_cons hd).mp hb
    exact hasB_iff.mp hc
  · next s cls props hd =>
    intro e
    rw [matchEndsB.eq_def]
    dsimp only
    rw [hd]
    dsimp only
    rw [matches_classBytes_iff]
    refine ⟨fun h => absurd h (List.not_mem_nil), fun ⟨b', hb, _, _⟩ => ?_⟩
    simp [BytesAt, hd] at hb
  · next s cls props =>
    intro e
    rw [matchEndsB.eq_def]
    dsimp only
    rw [List.mem_filterMap, matches_classUnicode_iff]
    constructor
    · rintro ⟨k, hk, hmatch⟩
      rcases hd : decodeOne (List.take (k + 1) (List.drop s hay.data.toList)) with _ | c
      · rw [hd] at hmatch; cases hmatch
      · rw [hd] at hmatch
        dsimp only at hmatch
        split at hmatch
        · next hcond =>
          simp only [Option.some.injEq] at hmatch
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          obtain ⟨hlen, hany⟩ := hcond
          have he := decodeOne_some hd
          refine ⟨c, ?_, hasU_iff.mpr (by simpa using hany), ?_⟩
          · unfold BytesAt; rw [he, hlen]
          · rw [he, hlen]; omega
        · cases hmatch
    · rintro ⟨c, hb, hc, he⟩
      have hL := encLen c
      refine ⟨(String.utf8EncodeChar c).length - 1, List.mem_range.mpr (by omega), ?_⟩
      have hw : List.take ((String.utf8EncodeChar c).length - 1 + 1) (List.drop s hay.data.toList) =
          String.utf8EncodeChar c := by
        have : (String.utf8EncodeChar c).length - 1 + 1 = (String.utf8EncodeChar c).length := by omega
        rw [this]; exact hb
      rw [hw, decodeOne_of_enc]
      dsimp only
      have hcond : ((String.utf8EncodeChar c).length == (String.utf8EncodeChar c).length - 1 + 1 &&
          cls.ranges.toList.any fun r => decide (r.start ≤ c) && decide (c ≤ r.end)) = true := by
        simp only [Bool.and_eq_true, beq_iff_eq]
        exact ⟨by omega, by simpa using hasU_iff.mp hc⟩
      simp only [hcond, ↓reduceIte]
      congr 1
      omega
  · next s look props hl =>
    intro e
    rw [matchEndsB.eq_def]
    dsimp only
    simp only [hl, ↓reduceIte]
    rw [matches_look_iff, List.mem_singleton]
    exact ⟨fun h => ⟨hl, h⟩, fun h => h.2⟩
  · next s look props hl =>
    intro e
    rw [matchEndsB.eq_def]
    dsimp only
    simp only [hl]
    rw [matches_look_iff]
    exact ⟨fun h => absurd h List.not_mem_nil, fun h => absurd h.1 hl⟩
  · next s index name sub props ih =>
    intro e
    rw [matchEndsB.eq_def]
    dsimp only
    rw [matches_capture_iff]
    exact ih e
  · next s mn mx greedy sub props ih =>
    intro e
    rw [matchEndsB.eq_def]
    dsimp only
    rw [matches_repetition_iff, repEnds_iff (fun m e' => ih m e') mn.toNat (mx.map UInt32.toNat) s e]
    constructor <;> rintro ⟨n, h1, h2, h3⟩ <;> refine ⟨n, h1, ?_, h3⟩
    · intro m hm
      have hm' : mx = some m := hm
      exact h2 _ (by rw [hm']; rfl)
    · intro m hm
      obtain ⟨m', hm', rfl⟩ := Option.map_eq_some_iff.mp hm
      exact h2 _ hm'
  · next s subs props ih =>
    intro e
    rw [matchEndsB.eq_def]
    dsimp only
    rw [matches_concat_iff, ← Array.foldl_toList,
      foldl_concat (fun x m => matchEndsB lm hay hs x m) subs.toList
        (fun x hx m e => ih x (Array.mem_toList_iff.mp hx) m e)]
    simp
  · next s subs props ih =>
    intro e
    rw [matchEndsB.eq_def]
    dsimp only
    rw [matches_alternation_iff, ← Array.foldl_toList,
      foldl_alt (fun x => matchEndsB lm hay hs x s) subs.toList
        (fun x hx e => ih x (Array.mem_toList_iff.mp hx) e)]
    simp

/-- info: 'Leangrep.RegexSyntax.Hir.matchEndsB_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms matchEndsB_iff

/-- A match runs forward: `s ≤ e`. After lean-regex's `Expr.Captures.le`
(correctness/RegexCorrectness/Data/Expr/Semantics/Captures.lean). -/
theorem Matches.le {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {h : Hir} {s e : Nat}
    (hm : Matches lm hay hs h s e) : s ≤ e := by
  exact (Matches.span hm).1

/-- info: 'Leangrep.RegexSyntax.Hir.Matches.le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Matches.le

/-! ### `props_sound` (P20.3) -/

/-- What `Properties` says of `h` holds of each of its matches. -/
def PropsSound (h : Hir) : Prop :=
  ∀ (lm : LookMatcher) (hay : ByteArray) (hs s e : Nat), Matches lm hay hs h s e →
    h.props.minimumLen.all (· ≤ e - s) ∧ h.props.maximumLen.all (e - s ≤ ·) ∧
    (∀ l, h.props.lookSetPrefix.contains l = true → lm.matches l hay s hs = true) ∧
    (∀ l, h.props.lookSetSuffix.contains l = true → lm.matches l hay e hs = true)

theorem LookSet.contains_empty (l : Look) : LookSet.empty.contains l = false := by
  simp [LookSet.empty, LookSet.contains]

theorem uint32_or_and (a b r : UInt32) : (a ||| b) &&& r = (a &&& r) ||| (b &&& r) := by
  apply UInt32.toBitVec_inj.mp
  simp [BitVec.and_or_distrib_right]

theorem uint32_and_ne_zero_or {a b r : UInt32} (h : (a ||| b) &&& r ≠ 0) : a &&& r ≠ 0 ∨ b &&& r ≠ 0 := by
  by_cases h1 : a &&& r = 0
  · by_cases h2 : b &&& r = 0
    · exfalso; apply h
      rw [uint32_or_and, h1, h2]
      rfl
    · exact Or.inr h2
  · exact Or.inl h1

theorem LookSet.contains_union {a b : LookSet} {l : Look} (h : (a.union b).contains l = true) :
    a.contains l = true ∨ b.contains l = true := by
  simp only [LookSet.contains, LookSet.union, bne_iff_ne, ne_eq] at h ⊢
  exact uint32_and_ne_zero_or h

theorem LookSet.contains_intersect {a b : LookSet} {l : Look} (h : (a.intersect b).contains l = true) :
    a.contains l = true ∧ b.contains l = true := by
  simp only [LookSet.contains, LookSet.intersect, bne_iff_ne, ne_eq] at h ⊢
  constructor
  · intro h0; apply h
    rw [UInt32.and_comm a.bits b.bits, UInt32.and_assoc, h0]; simp
  · intro h0; apply h
    rw [UInt32.and_assoc, h0]; simp

theorem LookSet.contains_singleton {k l : Look} (h : (LookSet.singleton k).contains l = true) : l = k := by
  cases k <;> cases l <;> first | rfl | (exfalso; revert h; decide)

/-- A `for` loop in `Id`, by induction on the list: `Rel l b r` says `r` is an acceptable result of
running the loop over `l` from `b`. -/
theorem forIn_rel {α β : Type} (f : α → β → Id (ForInStep β)) (Rel : List α → β → β → Prop)
    (hnil : ∀ b, Rel [] b b)
    (hyield : ∀ x xs b b' r, f x b = ForInStep.yield b' → Rel xs b' r → Rel (x :: xs) b r)
    (hdone : ∀ x xs b b', f x b = ForInStep.done b' → Rel (x :: xs) b b') :
    ∀ (l : List α) (b : β), Rel l b (forIn (m := Id) l b f) := by
  intro l
  induction l with
  | nil => intro b; exact hnil b
  | cons x xs ih =>
    intro b
    rw [List.forIn_cons]
    generalize hfx : f x b = r
    cases r with
    | done b' => exact hdone x xs b b' hfx
    | yield b' => exact hyield x xs b b' _ hfx (ih b')


/-- Three `for` loops in a row, each over a list, each with its own `forIn_rel` data. -/
theorem forIn_chain3 {α β : Type} (f1 f2 f3 : α → β → Id (ForInStep β)) (L1 L2 L3 : List α) (b0 : β)
    (Rel1 Rel2 Rel3 : List α → β → β → Prop)
    (hn1 : ∀ b, Rel1 [] b b)
    (hy1 : ∀ x xs b b' r, f1 x b = ForInStep.yield b' → Rel1 xs b' r → Rel1 (x :: xs) b r)
    (hd1 : ∀ x xs b b', f1 x b = ForInStep.done b' → Rel1 (x :: xs) b b')
    (hn2 : ∀ b, Rel2 [] b b)
    (hy2 : ∀ x xs b b' r, f2 x b = ForInStep.yield b' → Rel2 xs b' r → Rel2 (x :: xs) b r)
    (hd2 : ∀ x xs b b', f2 x b = ForInStep.done b' → Rel2 (x :: xs) b b')
    (hn3 : ∀ b, Rel3 [] b b)
    (hy3 : ∀ x xs b b' r, f3 x b = ForInStep.yield b' → Rel3 xs b' r → Rel3 (x :: xs) b r)
    (hd3 : ∀ x xs b b', f3 x b = ForInStep.done b' → Rel3 (x :: xs) b b')
    (G : β → Prop)
    (hG : ∀ r1 r2 r3, Rel1 L1 b0 r1 → Rel2 L2 r1 r2 → Rel3 L3 r2 r3 → G r3) :
    G (forIn (m := Id) L3 (forIn (m := Id) L2 (forIn (m := Id) L1 b0 f1) f2) f3) :=
  hG _ _ _ (forIn_rel f1 Rel1 hn1 hy1 hd1 L1 b0) (forIn_rel f2 Rel2 hn2 hy2 hd2 L2 _)
    (forIn_rel f3 Rel3 hn3 hy3 hd3 L3 _)

theorem seq_append {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {x : Hir} :
    ∀ {L : List Hir} {s e : Nat}, MatchesSeq lm hay hs (L ++ [x]) s e ↔
      ∃ m, MatchesSeq lm hay hs L s m ∧ Matches lm hay hs x m e := by
  intro L
  induction L with
  | nil =>
    intro s e
    simp only [List.nil_append, seq_cons_iff, seq_nil_iff]
    constructor
    · rintro ⟨m, h1, rfl⟩; exact ⟨s, rfl, h1⟩
    · rintro ⟨m, rfl, h⟩; exact ⟨e, h, rfl⟩
  | cons y L ih =>
    intro s e
    simp only [List.cons_append, seq_cons_iff, ih]
    constructor
    · rintro ⟨m, h1, m', h2, h3⟩; exact ⟨m', ⟨m, h1, h2⟩, h3⟩
    · rintro ⟨m', ⟨m, h1, h2⟩, h3⟩; exact ⟨m, h1, m', h2, h3⟩

section concat
variable {lm : LookMatcher} {hay : ByteArray} {hs : Nat}

def MMInv (b : Properties) (s0 s : Nat) : Prop :=
  (∀ m, b.minimumLen = some m → m ≤ s - s0) ∧ (∀ M, b.maximumLen = some M → s - s0 ≤ M)

def PInv (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (b : Properties) (s : Nat) : Prop :=
  ∀ l, b.lookSetPrefix.contains l = true → lm.matches l hay s hs = true

def SInv (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (b : Properties) (s : Nat) : Prop :=
  ∀ l, b.lookSetSuffix.contains l = true → lm.matches l hay s hs = true

theorem PInv.union {b b2 : Properties} {p : LookSet} {s : Nat} (hb : PInv lm hay hs b s)
    (hp : ∀ l, p.contains l = true → lm.matches l hay s hs = true)
    (h : b2.lookSetPrefix = b.lookSetPrefix.union p) : PInv lm hay hs b2 s := by
  intro l hl
  rw [h] at hl
  rcases LookSet.contains_union hl with h | h
  · exact hb l h
  · exact hp l h

theorem SInv.union {b b2 : Properties} {p : LookSet} {s : Nat} (hb : SInv lm hay hs b s)
    (hp : ∀ l, p.contains l = true → lm.matches l hay s hs = true)
    (h : b2.lookSetSuffix = b.lookSetSuffix.union p) : SInv lm hay hs b2 s := by
  intro l hl
  rw [h] at hl
  rcases LookSet.contains_union hl with h | h
  · exact hb l h
  · exact hp l h

/-- A member whose `maximumLen` does not make the loop stop matches the empty string. -/
theorem max_zero {x : Hir} {s m : Nat}
    (hmax : x.props.maximumLen.all (m - s ≤ ·) = true) (hsm : s ≤ m)
    (hc : ¬ (Option.all (fun x => decide (x > 0)) x.props.maximumLen = true)) : m = s := by
  rcases hxm : x.props.maximumLen with _ | k
  · simp [hxm] at hc
  · simp [hxm] at hc hmax
    omega

set_option linter.unusedSimpArgs false in
theorem concat_props (subs : Array Hir) (hps : ∀ x ∈ subs.toList, PropsSound x) :
    PropsSound ⟨.concat subs, Properties.concat subs⟩ := by
  intro lm hay hs s e hm
  have hq := matches_concat_iff.mp hm
  simp only [Properties.concat, Id.run, bind, pure, ← Array.forIn_toList, Array.toList_reverse]
  refine forIn_chain3 (G := fun (r : Properties) => r.minimumLen.all (· ≤ e - s) ∧ r.maximumLen.all (e - s ≤ ·) ∧
    (∀ l, r.lookSetPrefix.contains l = true → lm.matches l hay s hs = true) ∧
    (∀ l, r.lookSetSuffix.contains l = true → lm.matches l hay e hs = true))
    _ _ _ _ _ _ _
    (fun l b r => ∀ s e s0, (∀ x ∈ l, PropsSound x) → MatchesSeq lm hay hs l s e → s0 ≤ s → MMInv b s0 s →
      MMInv r s0 e ∧ r.lookSetPrefix = b.lookSetPrefix ∧ r.lookSetSuffix = b.lookSetSuffix)
    (fun l b r => (r.minimumLen = b.minimumLen ∧ r.maximumLen = b.maximumLen ∧ r.lookSetSuffix = b.lookSetSuffix) ∧
      ∀ s e, (∀ x ∈ l, PropsSound x) → MatchesSeq lm hay hs l s e → PInv lm hay hs b s → PInv lm hay hs r s)
    (fun l b r => (r.minimumLen = b.minimumLen ∧ r.maximumLen = b.maximumLen ∧ r.lookSetPrefix = b.lookSetPrefix) ∧
      ∀ s e, (∀ x ∈ l, PropsSound x) → MatchesSeq lm hay hs l.reverse s e → SInv lm hay hs b e → SInv lm hay hs r e)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro b s e s0 _ hq hle hmm
    cases hq
    exact ⟨hmm, rfl, rfl⟩
  · intro x xs b b' r h hr s e s0 hps hq hle hmm
    obtain ⟨m, hx, hxs⟩ := seq_cons_iff.mp hq
    obtain ⟨hmin, hmax, -, -⟩ := hps x (List.mem_cons_self ..) lm hay hs s m hx
    have hsm := hx.le
    have hb1 : ∀ k, b'.minimumLen = some k → k ≤ m - s0 := by
      clear hr hm hq hps
      obtain ⟨hmm1, hmm2⟩ := hmm
      rcases hmn : b.minimumLen with _ | mn <;> rcases hmx : b.maximumLen with _ | mx <;>
        simp only [hmn, hmx] at h <;> cases h <;> intro k hk <;> dsimp only at hk <;>
        first
        | (exfalso; simp [hmn] at hk; done)
        | (rcases hxm : x.props.minimumLen with _ | xm
           · simp [hxm] at hk
           · simp [hxm] at hk
             have h1 := hmm1 mn hmn
             have h2 : xm ≤ m - s := by simpa [hxm] using hmin
             have h3 : k ≤ mn + xm := by rw [← hk]; exact Nat.min_le_left _ _
             omega)
    have hb2 : ∀ k, b'.maximumLen = some k → m - s0 ≤ k := by
      clear hr hm hq hps
      obtain ⟨hmm1, hmm2⟩ := hmm
      rcases hmn : b.minimumLen with _ | mn <;> rcases hmx : b.maximumLen with _ | mx <;>
        simp only [hmn, hmx] at h <;> cases h <;> intro k hk <;> dsimp only at hk <;>
        first
        | (exfalso; simp [hmx] at hk; done)
        | (rcases hxm : x.props.maximumLen with _ | xm
           · simp [hxm] at hk
           · simp [hxm] at hk
             have h1 := hmm2 mx hmx
             have h2 : m - s ≤ xm := by simpa [hxm] using hmax
             have h3 : k = mx + xm := by
               have : (if mx + xm ≤ Leangrep.RegexSyntax.Hir.Properties.usizeMax then some (mx + xm) else none) = some k := hk
               split at this <;> simp_all
             omega)
    have hb3 : b'.lookSetPrefix = b.lookSetPrefix ∧ b'.lookSetSuffix = b.lookSetSuffix := by
      clear hr hm hq hps
      rcases hmn : b.minimumLen with _ | mn <;> rcases hmx : b.maximumLen with _ | mx <;>
        simp only [hmn, hmx] at h <;> cases h <;> exact ⟨rfl, rfl⟩
    obtain ⟨h1, h2, h3⟩ := hr m e s0 (fun y hy => hps y (List.mem_cons_of_mem _ hy)) hxs (by omega) ⟨hb1, hb2⟩
    exact ⟨h1, h2.trans hb3.1, h3.trans hb3.2⟩
  · intro x xs b b' h
    rcases hmn : b.minimumLen with _ | mn <;> rcases hmx : b.maximumLen with _ | mx <;>
      simp [hmn, hmx] at h
  · intro b
    exact ⟨⟨rfl, rfl, rfl⟩, fun s e _ hq h => by cases hq; exact h⟩
  · intro x xs b b' r h hr
    obtain ⟨⟨hrm, hrM, hrs⟩, hr2⟩ := hr
    split at h
    · cases h
    · cases h
      refine ⟨⟨hrm, hrM, hrs⟩, fun s e hps hq hinv => ?_⟩
      obtain ⟨m, hx, hxs⟩ := seq_cons_iff.mp hq
      obtain ⟨-, hmax, hpre, -⟩ := hps x (List.mem_cons_self ..) lm hay hs s m hx
      have hm0 := max_zero hmax hx.le ‹_›
      subst hm0
      exact hr2 m e (fun y hy => hps y (List.mem_cons_of_mem _ hy)) hxs (hinv.union hpre rfl)
  · intro x xs b b' h
    split at h
    · cases h
      refine ⟨⟨rfl, rfl, rfl⟩, fun s e hps hq hinv => ?_⟩
      obtain ⟨m, hx, hxs⟩ := seq_cons_iff.mp hq
      obtain ⟨-, -, hpre, -⟩ := hps x (List.mem_cons_self ..) lm hay hs s m hx
      exact hinv.union hpre rfl
    · cases h
  · intro b
    exact ⟨⟨rfl, rfl, rfl⟩, fun s e _ hq h => by cases hq; exact h⟩
  · intro x xs b b' r h hr
    obtain ⟨⟨hrm, hrM, hrp⟩, hr2⟩ := hr
    split at h
    · cases h
    · cases h
      refine ⟨⟨hrm, hrM, hrp⟩, fun s e hps hq hinv => ?_⟩
      obtain ⟨m, hq1, hx⟩ := seq_append.mp (by simpa using hq)
      obtain ⟨-, hmax, -, hsuf⟩ := hps x (List.mem_cons_self ..) lm hay hs m e hx
      have hm0 : e = m := max_zero hmax hx.le ‹_›
      have key := hr2 s m (fun y hy => hps y (List.mem_cons_of_mem _ hy)) hq1
        (by rw [← hm0]; exact hinv.union hsuf rfl)
      rw [hm0]; exact key
  · intro x xs b b' h
    split at h
    · cases h
      refine ⟨⟨rfl, rfl, rfl⟩, fun s e hps hq hinv => ?_⟩
      obtain ⟨m, hq1, hx⟩ := seq_append.mp (by simpa using hq)
      obtain ⟨-, -, -, hsuf⟩ := hps x (List.mem_cons_self ..) lm hay hs m e hx
      exact hinv.union hsuf rfl
    · cases h
  · intro r1 r2 r3 h1 h2 h3
    obtain ⟨hmm, hp1, hs1⟩ := h1 s e s hps hq (Nat.le_refl _) ⟨by simp [Properties.empty], by simp [Properties.empty]⟩
    obtain ⟨⟨hm2, hM2, hs2⟩, h2⟩ := h2
    obtain ⟨⟨hm3, hM3, hp3⟩, h3⟩ := h3
    have e1 : r1.lookSetPrefix = LookSet.empty := hp1
    have e2 : r1.lookSetSuffix = LookSet.empty := hs1
    have hP1 : PInv lm hay hs r1 s := fun l hl => by
      rw [e1, LookSet.contains_empty] at hl; cases hl
    have hS1 : SInv lm hay hs r2 e := fun l hl => by
      rw [hs2, e2, LookSet.contains_empty] at hl; cases hl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hm3, hm2]
      rcases hr : r1.minimumLen with _ | k
      · rfl
      · simpa using hmm.1 k hr
    · rw [hM3, hM2]
      rcases hr : r1.maximumLen with _ | k
      · rfl
      · simpa using hmm.2 k hr
    · intro l hl
      rw [hp3] at hl
      exact h2 s e hps hq hP1 l hl
    · intro l hl
      exact h3 s e (fun x hx => hps x (List.mem_reverse.mp hx)) (by simpa using hq) (fun l hl => hS1 l hl) l hl
end concat


def stepMin (pm : Option Nat) (st : Option Nat × Bool) : Option Nat × Bool :=
  if st.2 = false then
    (match pm with
     | some xmin => if st.1.all (xmin < ·) then (some xmin, false) else st
     | none => (none, true))
  else st

def stepMax (pm : Option Nat) (st : Option Nat × Bool) : Option Nat × Bool :=
  if st.2 = false then
    (match pm with
     | some xmax => if st.1.all (xmax > ·) then (some xmax, false) else st
     | none => (none, true))
  else st

theorem stepMin_true (pm : Option Nat) (a : Option Nat) : stepMin pm (a, true) = (a, true) := by
  simp [stepMin]
theorem stepMin_none (a : Option Nat) : stepMin none (a, false) = (none, true) := by simp [stepMin]
theorem stepMin_some (x : Nat) (a : Option Nat) : stepMin (some x) (a, false) =
    if a.all (x < ·) = true then (some x, false) else (a, false) := by simp [stepMin]
theorem stepMax_true (pm : Option Nat) (a : Option Nat) : stepMax pm (a, true) = (a, true) := by
  simp [stepMax]
theorem stepMax_none (a : Option Nat) : stepMax none (a, false) = (none, true) := by simp [stepMax]
theorem stepMax_some (x : Nat) (a : Option Nat) : stepMax (some x) (a, false) =
    if a.all (x > ·) = true then (some x, false) else (a, false) := by simp [stepMax]

theorem minStep_inv {P : List Properties} {p : Properties} {st st' : Option Nat × Bool}
    (hI : (∀ m, st.1 = some m → ∀ q ∈ P, ∃ xm, q.minimumLen = some xm ∧ m ≤ xm) ∧
      (st.2 = false → st.1 = none → P = []) ∧ (st.2 = true → st.1 = none))
    (h : st' = stepMin p.minimumLen st) :
    (∀ m, st'.1 = some m → ∀ q ∈ P ++ [p], ∃ xm, q.minimumLen = some xm ∧ m ≤ xm) ∧
      (st'.2 = false → st'.1 = none → P ++ [p] = []) ∧ (st'.2 = true → st'.1 = none) := by
  obtain ⟨h1, h2, h3⟩ := hI
  obtain ⟨a, f⟩ := st
  dsimp only at h1 h2 h3
  cases f
  · rcases hpm : p.minimumLen with _ | x
    · rw [hpm, stepMin_none] at h
      subst h
      exact ⟨fun m hm => (by cases hm), fun h => (by cases h), fun _ => rfl⟩
    · rw [hpm, stepMin_some] at h
      split at h
      · next hc =>
        subst h
        refine ⟨?_, fun _ h => (by cases h), fun h => by cases h⟩
        intro m hm q hq
        cases hm
        rcases List.mem_append.mp hq with hq | hq
        · rcases ha : a with _ | m'
          · have := h2 rfl ha
            subst this
            simp at hq
          · obtain ⟨xq, hxq, hle⟩ := h1 m' ha q hq
            rw [ha] at hc
            simp at hc
            exact ⟨xq, hxq, by omega⟩
        · have : q = p := by simpa using hq
          subst this
          exact ⟨_, hpm, Nat.le_refl _⟩
      · next hc =>
        subst h
        refine ⟨?_, fun _ h => by rw [show a = none from h] at hc; simp at hc, fun h => by cases h⟩
        intro m hm q hq
        rcases List.mem_append.mp hq with hq | hq
        · exact h1 m hm q hq
        · have : q = p := by simpa using hq
          subst this
          rcases ha : a with _ | m'
          · rw [ha] at hm; cases hm
          · rw [ha] at hc hm
            simp at hc hm
            exact ⟨_, hpm, by omega⟩
  · subst h
    rw [stepMin_true]
    refine ⟨?_, fun h => (by cases h), fun _ => h3 rfl⟩
    intro m hm q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact h1 m hm q hq
    · rw [h3 rfl] at hm; cases hm

theorem maxStep_inv {P : List Properties} {p : Properties} {st st' : Option Nat × Bool}
    (hI : (∀ m, st.1 = some m → ∀ q ∈ P, ∃ xx, q.maximumLen = some xx ∧ xx ≤ m) ∧
      (st.2 = false → st.1 = none → P = []) ∧ (st.2 = true → st.1 = none))
    (h : st' = stepMax p.maximumLen st) :
    (∀ m, st'.1 = some m → ∀ q ∈ P ++ [p], ∃ xx, q.maximumLen = some xx ∧ xx ≤ m) ∧
      (st'.2 = false → st'.1 = none → P ++ [p] = []) ∧ (st'.2 = true → st'.1 = none) := by
  obtain ⟨h1, h2, h3⟩ := hI
  obtain ⟨a, f⟩ := st
  dsimp only at h1 h2 h3
  cases f
  · rcases hpm : p.maximumLen with _ | x
    · rw [hpm, stepMax_none] at h
      subst h
      exact ⟨fun m hm => (by cases hm), fun h => (by cases h), fun _ => rfl⟩
    · rw [hpm, stepMax_some] at h
      split at h
      · next hc =>
        subst h
        refine ⟨?_, fun _ h => (by cases h), fun h => by cases h⟩
        intro m hm q hq
        cases hm
        rcases List.mem_append.mp hq with hq | hq
        · rcases ha : a with _ | m'
          · have := h2 rfl ha
            subst this
            simp at hq
          · obtain ⟨xq, hxq, hle⟩ := h1 m' ha q hq
            rw [ha] at hc
            simp at hc
            exact ⟨xq, hxq, by omega⟩
        · have : q = p := by simpa using hq
          subst this
          exact ⟨_, hpm, Nat.le_refl _⟩
      · next hc =>
        subst h
        refine ⟨?_, fun _ h => by rw [show a = none from h] at hc; simp at hc, fun h => by cases h⟩
        intro m hm q hq
        rcases List.mem_append.mp hq with hq | hq
        · exact h1 m hm q hq
        · have : q = p := by simpa using hq
          subst this
          rcases ha : a with _ | m'
          · rw [ha] at hm; cases hm
          · rw [ha] at hc hm
            simp at hc hm
            exact ⟨_, hpm, by omega⟩
  · subst h
    rw [stepMax_true]
    refine ⟨?_, fun h => (by cases h), fun _ => h3 rfl⟩
    intro m hm q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact h1 m hm q hq
    · rw [h3 rfl] at hm; cases hm

theorem forIn_post {α β : Type} (f : α → β → Id (ForInStep β)) (Rel : List α → β → β → Prop)
    (hnil : ∀ b, Rel [] b b)
    (hyield : ∀ x xs b b' r, f x b = ForInStep.yield b' → Rel xs b' r → Rel (x :: xs) b r)
    (hdone : ∀ x xs b b', f x b = ForInStep.done b' → Rel (x :: xs) b b')
    (l : List α) (b : β) (G : β → Prop) (hG : ∀ r, Rel l b r → G r) :
    G (forIn (m := Id) l b f) := hG _ (forIn_rel f Rel hnil hyield hdone l b)

def UInv (P : List Properties) (b : Properties × Bool × Bool) : Prop :=
  ((∀ m, b.1.minimumLen = some m → ∀ q ∈ P, ∃ xm, q.minimumLen = some xm ∧ m ≤ xm) ∧
    (b.2.1 = false → b.1.minimumLen = none → P = []) ∧ (b.2.1 = true → b.1.minimumLen = none)) ∧
  ((∀ m, b.1.maximumLen = some m → ∀ q ∈ P, ∃ xx, q.maximumLen = some xx ∧ xx ≤ m) ∧
    (b.2.2 = false → b.1.maximumLen = none → P = []) ∧ (b.2.2 = true → b.1.maximumLen = none)) ∧
  (∀ l, b.1.lookSetPrefix.contains l = true → ∀ q ∈ P, q.lookSetPrefix.contains l = true) ∧
  (∀ l, b.1.lookSetSuffix.contains l = true → ∀ q ∈ P, q.lookSetSuffix.contains l = true)

theorem union_inv (props : Array Properties) :
    (∀ m, (Properties.union props).minimumLen = some m → ∀ q ∈ props.toList,
      ∃ xm, q.minimumLen = some xm ∧ m ≤ xm) ∧
    (∀ m, (Properties.union props).maximumLen = some m → ∀ q ∈ props.toList,
      ∃ xx, q.maximumLen = some xx ∧ xx ≤ m) ∧
    (∀ l, (Properties.union props).lookSetPrefix.contains l = true → ∀ q ∈ props.toList,
      q.lookSetPrefix.contains l = true) ∧
    (∀ l, (Properties.union props).lookSetSuffix.contains l = true → ∀ q ∈ props.toList,
      q.lookSetSuffix.contains l = true) := by
  simp only [Properties.union, Id.run, bind, pure, ← Array.forIn_toList]
  refine forIn_post _ (fun l b r => ∀ P, UInv P b → UInv (P ++ l) r) ?_ ?_ ?_ _ _
    (fun (r : Properties × Bool × Bool) => (∀ m, r.1.minimumLen = some m → ∀ q ∈ props.toList,
      ∃ xm, q.minimumLen = some xm ∧ m ≤ xm) ∧
    (∀ m, r.1.maximumLen = some m → ∀ q ∈ props.toList,
      ∃ xx, q.maximumLen = some xx ∧ xx ≤ m) ∧
    (∀ l, r.1.lookSetPrefix.contains l = true → ∀ q ∈ props.toList,
      q.lookSetPrefix.contains l = true) ∧
    (∀ l, r.1.lookSetSuffix.contains l = true → ∀ q ∈ props.toList,
      q.lookSetSuffix.contains l = true)) ?_
  · intro b P hP
    simpa using hP
  · intro x xs b b' r h hr P hP
    have key : (b'.1.minimumLen, b'.2.1) = stepMin x.minimumLen (b.1.minimumLen, b.2.1) ∧
        (b'.1.maximumLen, b'.2.2) = stepMax x.maximumLen (b.1.maximumLen, b.2.2) ∧
        b'.1.lookSetPrefix = b.1.lookSetPrefix.intersect x.lookSetPrefix ∧
        b'.1.lookSetSuffix = b.1.lookSetSuffix.intersect x.lookSetSuffix := by
      clear hr hP
      repeat' split at h
      all_goals (cases h; simp_all [stepMin, stepMax])
    have hU : UInv (P ++ [x]) b' := by
      refine ⟨minStep_inv (st := (b.1.minimumLen, b.2.1)) hP.1 key.1,
        maxStep_inv (st := (b.1.maximumLen, b.2.2)) hP.2.1 key.2.1, ?_, ?_⟩
      · intro l hl q hq
        rw [key.2.2.1] at hl
        obtain ⟨h1, h2⟩ := LookSet.contains_intersect hl
        rcases List.mem_append.mp hq with hq | hq
        · exact hP.2.2.1 l h1 q hq
        · have : q = x := by simpa using hq
          subst this; exact h2
      · intro l hl q hq
        rw [key.2.2.2] at hl
        obtain ⟨h1, h2⟩ := LookSet.contains_intersect hl
        rcases List.mem_append.mp hq with hq | hq
        · exact hP.2.2.2 l h1 q hq
        · have : q = x := by simpa using hq
          subst this; exact h2
    simpa using hr (P ++ [x]) hU
  · intro x xs b b' h
    repeat' split at h
    all_goals simp at h
  · intro r hr
    have := hr [] ⟨⟨fun m hm => (by cases hm), fun _ _ => rfl, fun h => (by cases h)⟩,
      ⟨fun m hm => (by cases hm), fun _ _ => rfl, fun h => (by cases h)⟩,
      fun l hl q hq => (by cases hq), fun l hl q hq => (by cases hq)⟩
    exact ⟨this.1.1, this.2.1.1, this.2.2.1, this.2.2.2⟩

theorem rep_props_min (rep : Repetition) : ∀ k, (Properties.repetition rep).minimumLen = some k →
    ∃ xm, rep.sub.props.minimumLen = some xm ∧ k ≤ xm * rep.min.toNat := by
  intro k hk
  simp only [Properties.repetition, Id.run, pure] at hk
  split at hk <;> split at hk <;> dsimp only at hk <;>
  (rcases hxm : rep.sub.props.minimumLen with _ | xm
   · simp [hxm] at hk
   · simp [hxm] at hk
     exact ⟨xm, rfl, by rw [← hk]; exact Nat.min_le_left _ _⟩)

theorem rep_props_max (rep : Repetition) : ∀ k, (Properties.repetition rep).maximumLen = some k →
    ∃ R xx, rep.max = some R ∧ rep.sub.props.maximumLen = some xx ∧ k = xx * R.toNat := by
  intro k hk
  simp only [Properties.repetition, Id.run, pure] at hk
  split at hk <;> split at hk <;> dsimp only at hk <;>
  (rcases hr : rep.max with _ | R
   · simp [hr] at hk
   · rcases hxm : rep.sub.props.maximumLen with _ | xx
     · simp [hr, hxm] at hk
     · simp [hr, hxm] at hk
       refine ⟨R, xx, rfl, rfl, ?_⟩
       have : (if xx * R.toNat ≤ Leangrep.RegexSyntax.Hir.Properties.usizeMax then some (xx * R.toNat) else none) = some k := hk
       split at this <;> simp_all)

theorem rep_props_pfx (rep : Repetition) : ∀ l, (Properties.repetition rep).lookSetPrefix.contains l = true →
    0 < rep.min.toNat ∧ rep.sub.props.lookSetPrefix.contains l = true := by
  intro l hl
  simp only [Properties.repetition, Id.run, pure] at hl
  split at hl <;> split at hl <;> dsimp only at hl
  all_goals first
    | (exfalso; rw [LookSet.contains_empty] at hl; cases hl)
    | exact ⟨by simp_all [UInt32.lt_iff_toNat_lt], hl⟩

theorem rep_props_sfx (rep : Repetition) : ∀ l, (Properties.repetition rep).lookSetSuffix.contains l = true →
    0 < rep.min.toNat ∧ rep.sub.props.lookSetSuffix.contains l = true := by
  intro l hl
  simp only [Properties.repetition, Id.run, pure] at hl
  split at hl <;> split at hl <;> dsimp only at hl
  all_goals first
    | (exfalso; rw [LookSet.contains_empty] at hl; cases hl)
    | exact ⟨by simp_all [UInt32.lt_iff_toNat_lt], hl⟩

theorem rep_len {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {x : Hir} (hx : PropsSound x)
    {n s e : Nat} (h : MatchesRep lm hay hs x n s e) :
    (∀ xm, x.props.minimumLen = some xm → n * xm ≤ e - s) ∧
    (∀ xx, x.props.maximumLen = some xx → e - s ≤ n * xx) :=
  match h with
  | .zero _ _ => ⟨fun _ _ => by simp, fun _ _ => by simp⟩
  | .succ _ n s m e h1 h2 => by
    have ih := rep_len hx h2
    obtain ⟨hmin, hmax, -, -⟩ := hx lm hay hs s m h1
    have h1' := h1.le
    have h2' := (MatchesRep.span h2).1
    refine ⟨fun xm hm => ?_, fun xx hm => ?_⟩
    · have := ih.1 xm hm
      simp only [hm, Option.all_some, decide_eq_true_eq] at hmin
      rw [Nat.succ_mul]; omega
    · have := ih.2 xx hm
      simp only [hm, Option.all_some, decide_eq_true_eq] at hmax
      rw [Nat.succ_mul]; omega

theorem repetition_props (rep : Repetition) (hsub : PropsSound rep.sub) :
    PropsSound ⟨.repetition rep, Properties.repetition rep⟩ := by
  intro lm hay hs s e hm
  obtain ⟨n, hmin, hmax, hr⟩ := matches_repetition_iff.mp hm
  obtain ⟨hl1, hl2⟩ := rep_len hsub hr
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only
    rcases hk : (Properties.repetition rep).minimumLen with _ | k
    · rfl
    · obtain ⟨xm, hxm, hkx⟩ := rep_props_min rep k hk
      have h1 := hl1 xm hxm
      have h2 : xm * rep.min.toNat ≤ xm * n := Nat.mul_le_mul_left _ hmin
      rw [Nat.mul_comm xm n] at h2
      simp only [Option.all_some, decide_eq_true_eq]
      omega
  · dsimp only
    rcases hk : (Properties.repetition rep).maximumLen with _ | k
    · rfl
    · obtain ⟨R, xx, hR, hxx, hkx⟩ := rep_props_max rep k hk
      have h1 := hl2 xx hxx
      have h2 : n * xx ≤ R.toNat * xx := Nat.mul_le_mul_right _ (hmax R hR)
      rw [Nat.mul_comm xx R.toNat] at hkx
      simp only [Option.all_some, decide_eq_true_eq]
      omega
  · intro l hl
    obtain ⟨hpos, hl'⟩ := rep_props_pfx rep l hl
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    obtain ⟨m, h1, -⟩ := rep_succ_iff.mp hr
    exact (hsub lm hay hs s m h1).2.2.1 l hl'
  · intro l hl
    obtain ⟨hpos, hl'⟩ := rep_props_sfx rep l hl
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    obtain ⟨m, -, h2⟩ := rep_split (a := n') (b := 1) hr
    obtain ⟨m', h3, h4⟩ := rep_succ_iff.mp h2
    have := rep_zero_iff.mp h4
    subst this
    exact (hsub lm hay hs m m' h3).2.2.2 l hl'


theorem utf8Size_mono {a b : Char} (h : a ≤ b) : a.utf8Size ≤ b.utf8Size := by
  have h' : a.val.toNat ≤ b.val.toNat := h
  simp only [Char.utf8Size, UInt32.le_iff_toNat_le, UInt32.toNat_ofNatLT]
  repeat' split
  all_goals omega

theorem classU_min {cls : ClassUnicode} (hc : CanonU cls.ranges) {c : Char} (hh : cls.Has c) :
    ∃ r, cls.ranges[0]? = some r ∧ r.start ≤ c := by
  obtain ⟨r, hr, h1, h2⟩ := hh
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
  have hi' : i < cls.ranges.size := by simpa using hi
  have h0 : 0 < cls.ranges.size := by omega
  refine ⟨cls.ranges[0], by simp [h0], ?_⟩
  have hv := (validU_iff _).mp hc.1 0 h0
  rw [getB _ 0 h0] at hv
  simp only [Array.getElem_toList] at h1
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · exact h1
  · have := canonU_lt _ hc 0 i hpos hi'
    rw [getB _ 0 h0, getB _ i hi'] at this
    have e1 : cls.ranges[0].start.val.toNat ≤ cls.ranges[0].end.val.toNat := hv
    have e2 : cls.ranges[i].start.val.toNat ≤ c.val.toNat := h1
    exact UInt32.le_iff_toNat_le.mpr (by
      have : cls.ranges[0].end.val.toNat < cls.ranges[i].start.val.toNat := this
      omega)

theorem classU_max {cls : ClassUnicode} (hc : CanonU cls.ranges) {c : Char} (hh : cls.Has c) :
    ∃ r, cls.ranges.back? = some r ∧ c ≤ r.end := by
  obtain ⟨r, hr, h1, h2⟩ := hh
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
  have hi' : i < cls.ranges.size := by simpa using hi
  have hl : cls.ranges.size - 1 < cls.ranges.size := by omega
  refine ⟨cls.ranges[cls.ranges.size - 1], by simp [Array.back?_eq_getElem?], ?_⟩
  have hv := (validU_iff _).mp hc.1 (cls.ranges.size - 1) hl
  rw [getB _ _ hl] at hv
  simp only [Array.getElem_toList] at h2
  rcases Nat.lt_or_ge i (cls.ranges.size - 1) with hlt | hge
  · have := canonU_lt _ hc i (cls.ranges.size - 1) hlt hl
    rw [getB _ i hi', getB _ _ hl] at this
    have e1 : cls.ranges[cls.ranges.size - 1].start.val.toNat ≤ cls.ranges[cls.ranges.size - 1].end.val.toNat := hv
    have e2 : c.val.toNat ≤ cls.ranges[i].end.val.toNat := h2
    exact UInt32.le_iff_toNat_le.mpr (by
      have : cls.ranges[i].end.val.toNat < cls.ranges[cls.ranges.size - 1].start.val.toNat := this
      omega)
  · have : i = cls.ranges.size - 1 := by omega
    subst this
    exact h2

theorem no_look {ls : LookSet} (h : ls = LookSet.empty) (l : Look) : ls.contains l ≠ true := by
  rw [h, LookSet.contains_empty]; simp

theorem empty_props : PropsSound ⟨.empty, Properties.empty⟩ := by
  intro lm hay hs s e hm
  have := matches_empty_iff.mp hm
  subst this
  exact ⟨by simp [Properties.empty], by simp [Properties.empty],
    fun l hl => absurd hl (no_look rfl l), fun l hl => absurd hl (no_look rfl l)⟩

theorem literal_props (lit : Literal) : PropsSound ⟨.literal lit, Properties.ofLiteral lit⟩ := by
  intro lm hay hs s e hm
  obtain ⟨-, rfl⟩ := matches_literal_iff.mp hm
  exact ⟨by simp [Properties.ofLiteral], by simp [Properties.ofLiteral],
    fun l hl => absurd hl (no_look rfl l), fun l hl => absurd hl (no_look rfl l)⟩

theorem classBytes_props (cls : ClassBytes) :
    PropsSound ⟨.class (.bytes cls), Properties.class (.bytes cls)⟩ := by
  intro lm hay hs s e hm
  obtain ⟨b, -, hc, rfl⟩ := matches_classBytes_iff.mp hm
  have hne : cls.ranges.isEmpty = false := by
    obtain ⟨r, hr, -⟩ := hc
    cases hh : cls.ranges.isEmpty
    · rfl
    · rw [Array.isEmpty_iff] at hh
      rw [hh] at hr
      simp at hr
  exact ⟨by simp [Properties.class, Class.minimumLen, ClassBytes.minimumLen, hne],
    by simp [Properties.class, Class.maximumLen, ClassBytes.maximumLen, hne],
    fun l hl => absurd hl (no_look rfl l), fun l hl => absurd hl (no_look rfl l)⟩

theorem classUnicode_props (cls : ClassUnicode) (hcan : CanonU cls.ranges) :
    PropsSound ⟨.class (.unicode cls), Properties.class (.unicode cls)⟩ := by
  intro lm hay hs s e hm
  obtain ⟨c, -, hc, rfl⟩ := matches_classUnicode_iff.mp hm
  refine ⟨?_, ?_, fun l hl => absurd hl (no_look rfl l), fun l hl => absurd hl (no_look rfl l)⟩
  · obtain ⟨r, hr, hle⟩ := classU_min hcan hc
    have := utf8Size_mono hle
    simp [Properties.class, Class.minimumLen, ClassUnicode.minimumLen, hr, String.length_utf8EncodeChar]
    exact this
  · obtain ⟨r, hr, hle⟩ := classU_max hcan hc
    have := utf8Size_mono hle
    simp [Properties.class, Class.maximumLen, ClassUnicode.maximumLen, hr, String.length_utf8EncodeChar]
    exact this

theorem look_props (l : Look) : PropsSound ⟨.look l, Properties.look l⟩ := by
  intro lm hay hs s e hm
  obtain ⟨hl, rfl⟩ := matches_look_iff.mp hm
  refine ⟨by simp [Properties.look, Properties.empty], by simp [Properties.look, Properties.empty], ?_, ?_⟩
  · intro l' hl'
    have := LookSet.contains_singleton hl'
    subst this; exact hl
  · intro l' hl'
    have := LookSet.contains_singleton hl'
    subst this; exact hl

theorem capture_props (cap : Capture) (hsub : PropsSound cap.sub) :
    PropsSound ⟨.capture cap, Properties.capture cap⟩ := by
  intro lm hay hs s e hm
  exact hsub lm hay hs s e (matches_capture_iff.mp hm)

theorem all_le_of {o : Option Nat} {n : Nat} (h : ∀ k, o = some k → k ≤ n) : o.all (· ≤ n) = true := by
  cases o <;> simp_all

theorem all_ge_of {o : Option Nat} {n : Nat} (h : ∀ k, o = some k → n ≤ k) : o.all (n ≤ ·) = true := by
  cases o <;> simp_all

theorem alternation_props (subs : Array Hir) (hps : ∀ x ∈ subs.toList, PropsSound x) :
    PropsSound ⟨.alternation subs, Properties.alternation subs⟩ := by
  intro lm hay hs s e hm
  obtain ⟨x, hx, hxm⟩ := matches_alternation_iff.mp hm
  obtain ⟨hmin, hmax, hpre, hsuf⟩ := hps x hx lm hay hs s e hxm
  obtain ⟨u1, u2, u3, u4⟩ := union_inv (subs.map (·.props))
  have hq : x.props ∈ (subs.map (·.props)).toList := by
    rw [Array.toList_map]; exact List.mem_map_of_mem hx
  refine ⟨all_le_of fun k hk => ?_, all_ge_of fun k hk => ?_, ?_, ?_⟩
  · obtain ⟨xm, hxm, hle⟩ := u1 k hk _ hq
    rw [hxm] at hmin
    simp only [Option.all_some, decide_eq_true_eq] at hmin
    omega
  · obtain ⟨xx, hxx, hle⟩ := u2 k hk _ hq
    rw [hxx] at hmax
    simp only [Option.all_some, decide_eq_true_eq] at hmax
    omega
  · intro l hl
    exact hpre l (u3 l hl _ hq)
  · intro l hl
    exact hsuf l (u4 l hl _ hq)

/-- primary-spec (A5): what the properties of a well-formed HIR say holds of each of its matches. -/
theorem props_sound (h : Hir) (hwf : h.WF) : PropsSound h := by
  induction hwf with
  | empty => exact empty_props
  | literal lit => exact literal_props lit
  | classBytes cls _ => exact classBytes_props cls
  | classUnicode cls hc => exact classUnicode_props cls hc
  | look l => exact look_props l
  | repetition rep _ _ ih => exact repetition_props rep ih
  | capture cap _ ih => exact capture_props cap ih
  | concat subs _ ih => exact concat_props subs ih
  | alternation subs _ ih => exact alternation_props subs ih

/-- info: 'Leangrep.RegexSyntax.Hir.props_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms props_sound


/-! ### `eqb_matches` (P20.6) -/

theorem rep_congr {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {x y : Hir}
    (hxy : ∀ s e, Matches lm hay hs x s e ↔ Matches lm hay hs y s e) :
    ∀ n s e, MatchesRep lm hay hs x n s e ↔ MatchesRep lm hay hs y n s e := by
  intro n
  induction n with
  | zero => intro s e; rw [rep_zero_iff, rep_zero_iff]
  | succ n ih =>
    intro s e
    rw [rep_succ_iff, rep_succ_iff]
    exact exists_congr fun m => and_congr (hxy s m) (ih m e)

theorem kindEqb_repetition {r1 r2 : Repetition} :
    HirKind.eqb (.repetition r1) (.repetition r2) = true ↔
      r1.min = r2.min ∧ r1.max = r2.max ∧ r1.greedy = r2.greedy ∧ eqb r1.sub r2.sub = true := by
  obtain ⟨m1, x1, g1, s1⟩ := r1
  obtain ⟨m2, x2, g2, s2⟩ := r2
  simp [HirKind.eqb, and_assoc]

theorem kindEqb_capture {c1 c2 : Capture} :
    HirKind.eqb (.capture c1) (.capture c2) = true ↔
      c1.index = c2.index ∧ c1.name = c2.name ∧ eqb c1.sub c2.sub = true := by
  obtain ⟨i1, n1, s1⟩ := c1
  obtain ⟨i2, n2, s2⟩ := c2
  simp [HirKind.eqb, and_assoc]

theorem eqb_matches_all (lm : LookMatcher) (hay : ByteArray) (hs : Nat) :
    (∀ a b : Hir, eqb a b = true → ∀ s e, Matches lm hay hs a s e ↔ Matches lm hay hs b s e) ∧
    (∀ k1 k2 : HirKind, HirKind.eqb k1 k2 = true → ∀ p1 p2 s e,
      Matches lm hay hs ⟨k1, p1⟩ s e ↔ Matches lm hay hs ⟨k2, p2⟩ s e) ∧
    (∀ xs ys : List Hir, eqbList xs ys = true →
      (∀ s e, MatchesSeq lm hay hs xs s e ↔ MatchesSeq lm hay hs ys s e) ∧
      (∀ s e, (∃ x ∈ xs, Matches lm hay hs x s e) ↔ ∃ y ∈ ys, Matches lm hay hs y s e)) := by
  apply eqb.mutual_induct
  · intro k1 p1 k2 p2 ih h s e
    rw [eqb.eq_1, Bool.and_eq_true] at h
    exact ih h.1 p1 p2 s e
  · intro _ p1 p2 s e
    rw [matches_empty_iff, matches_empty_iff]
  · intro a b h p1 p2 s e
    have hb : a.bytes = b.bytes := by simpa [HirKind.eqb] using h
    rw [matches_literal_iff, matches_literal_iff, hb]
  · intro a b h p1 p2 s e
    cases a with
    | unicode c1 =>
      cases b with
      | unicode c2 =>
        have hr : c1.set.ranges = c2.set.ranges := by simpa [HirKind.eqb, Class.eqb] using h
        have hh : ∀ c, c1.Has c ↔ c2.Has c := fun c => by simp only [ClassUnicode.Has, ClassUnicode.ranges, hr]
        rw [matches_classUnicode_iff, matches_classUnicode_iff]
        exact exists_congr fun c => and_congr Iff.rfl (and_congr (hh c) Iff.rfl)
      | bytes c2 => simp [HirKind.eqb, Class.eqb] at h
    | bytes c1 =>
      cases b with
      | bytes c2 =>
        have hr : c1.set.ranges = c2.set.ranges := by simpa [HirKind.eqb, Class.eqb] using h
        have hh : ∀ c, c1.Has c ↔ c2.Has c := fun c => by simp only [ClassBytes.Has, ClassBytes.ranges, hr]
        rw [matches_classBytes_iff, matches_classBytes_iff]
        exact exists_congr fun c => and_congr Iff.rfl (and_congr (hh c) Iff.rfl)
      | unicode c2 => simp [HirKind.eqb, Class.eqb] at h
  · intro a b h p1 p2 s e
    have hb : a = b := by simpa [HirKind.eqb] using h
    subst hb
    rw [matches_look_iff, matches_look_iff]
  · intro m1 x1 g1 s1 m2 x2 g2 s2 ih h p1 p2 s e
    obtain ⟨hm, hx, -, hs'⟩ := kindEqb_repetition.mp h
    simp only at hm hx hs'
    subst hm hx
    rw [matches_repetition_iff, matches_repetition_iff]
    exact exists_congr fun n => and_congr Iff.rfl (and_congr Iff.rfl (rep_congr (ih hs') n s e))
  · intro i1 n1 s1 i2 n2 s2 ih h p1 p2 s e
    obtain ⟨-, -, hs'⟩ := kindEqb_capture.mp h
    rw [matches_capture_iff, matches_capture_iff]
    exact ih hs' s e
  · intro a b ih h p1 p2 s e
    rw [HirKind.eqb.eq_def] at h
    rw [matches_concat_iff, matches_concat_iff]
    exact (ih h).1 s e
  · intro a b ih h p1 p2 s e
    rw [HirKind.eqb.eq_def] at h
    rw [matches_alternation_iff, matches_alternation_iff]
    exact (ih h).2 s e
  · intro t x h0 h1 h2 h3 h4 h5 h6 h7 h p1 p2 s e
    rcases t with _ | _ | _ | _ | ⟨m1, x1, g1, s1⟩ | ⟨i1, n1, t1⟩ | _ | _ <;>
      rcases x with _ | _ | _ | _ | ⟨m2, x2, g2, s2⟩ | ⟨i2, n2, t2⟩ | _ | _ <;> first
      | exact (h0 rfl rfl).elim
      | exact (h1 _ _ rfl rfl).elim
      | exact (h2 _ _ rfl rfl).elim
      | exact (h3 _ _ rfl rfl).elim
      | exact (h4 _ _ _ _ _ _ _ _ rfl rfl).elim
      | exact (h5 _ _ _ _ _ _ rfl rfl).elim
      | exact (h6 _ _ rfl rfl).elim
      | exact (h7 _ _ rfl rfl).elim
      | (rw [HirKind.eqb.eq_def] at h; exact Bool.noConfusion h)
  · intro _
    exact ⟨fun s e => by rw [seq_nil_iff], fun s e => by simp⟩
  · intro x xs y ys ihx ihxs h
    rw [eqbList.eq_def, Bool.and_eq_true] at h
    obtain ⟨i1, i2⟩ := ihxs h.2
    refine ⟨fun s e => ?_, fun s e => ?_⟩
    · rw [seq_cons_iff, seq_cons_iff]
      exact exists_congr fun m => and_congr (ihx h.1 s m) (i1 m e)
    · constructor
      · rintro ⟨z, hz, hm⟩
        rcases List.mem_cons.mp hz with rfl | hz
        · exact ⟨y, List.mem_cons_self, (ihx h.1 s e).mp hm⟩
        · obtain ⟨w, hw, hw'⟩ := (i2 s e).mp ⟨z, hz, hm⟩
          exact ⟨w, List.mem_cons_of_mem _ hw, hw'⟩
      · rintro ⟨z, hz, hm⟩
        rcases List.mem_cons.mp hz with rfl | hz
        · exact ⟨x, List.mem_cons_self, (ihx h.1 s e).mpr hm⟩
        · obtain ⟨w, hw, hw'⟩ := (i2 s e).mpr ⟨z, hz, hm⟩
          exact ⟨w, List.mem_cons_of_mem _ hw, hw'⟩
  · intro t x h0 h1 h
    rcases t with _ | _ | _ | _ | ⟨m1, x1, g1, s1⟩ | ⟨i1, n1, t1⟩ | _ | _ <;>
      rcases x with _ | _ | _ | _ | ⟨m2, x2, g2, s2⟩ | ⟨i2, n2, t2⟩ | _ | _ <;> first
      | exact (h0 rfl rfl).elim
      | exact (h1 _ _ _ _ rfl rfl).elim
      | (rw [eqbList.eq_def] at h; simp at h)

theorem eqb_matches (a b : Hir) (h : Hir.eqb a b = true) (lm : LookMatcher) (hay : ByteArray) (hs s e : Nat) :
    Matches lm hay hs a s e ↔ Matches lm hay hs b s e := by exact (eqb_matches_all lm hay hs).1 a b h s e

/-- info: 'Leangrep.RegexSyntax.Hir.eqb_matches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eqb_matches


/-! ### The smart constructors mean what they say, and keep `WF` (P20.7) -/

/-- A class is canonical as its kind requires (P13.33's `CanonB`, `CanonU`). -/
def Class.Canon : Class → Prop
  | .bytes c => CanonB c.ranges
  | .unicode c => CanonU c.ranges



theorem empty_spec :
    Hir.empty.WF ∧ ∀ (lm : LookMatcher) (hay : ByteArray) (hs s e : Nat),
      Matches lm hay hs Hir.empty s e ↔ e = s := by
  refine ⟨.empty, fun lm hay hs s e => matches_empty_iff⟩


/-- info: 'Leangrep.RegexSyntax.Hir.empty_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms empty_spec

theorem look_spec (l : Look) :
    (Hir.look l).WF ∧ ∀ (lm : LookMatcher) (hay : ByteArray) (hs s e : Nat),
      Matches lm hay hs (Hir.look l) s e ↔ e = s ∧ lm.matches l hay s hs = true := by
  refine ⟨.look l, fun lm hay hs s e => ?_⟩
  show Matches lm hay hs ⟨.look l, Properties.look l⟩ s e ↔ _
  rw [matches_look_iff]
  exact and_comm


/-- info: 'Leangrep.RegexSyntax.Hir.look_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms look_spec

theorem toUTF8_singleton (c : Char) : (String.singleton c).toUTF8.data.toList = String.utf8EncodeChar c := by
  have : String.singleton c = "".push c := rfl
  rw [this, String.toUTF8, String.toByteArray_push]
  simp [List.utf8Encode]



theorem classBytes_literal {x : ClassBytes} {bytes : ByteArray} (h : x.literal = some bytes) :
    ∃ b, bytes = ⟨#[b]⟩ ∧ ∀ c, x.Has c ↔ c = b := by
  have h' : (match x.ranges with
      | #[r] => if r.start == r.end then some (⟨#[r.start]⟩ : ByteArray) else none
      | _ => none) = some bytes := h
  clear h
  generalize hr : x.ranges = rs at h'
  rcases rs with ⟨_ | ⟨r, _ | ⟨r2, t⟩⟩⟩
  · change none = some bytes at h'; cases h'
  · change (if r.start == r.end then some (⟨#[r.start]⟩ : ByteArray) else none) = some bytes at h'
    split at h'
    · rename_i hse
      have hse : r.start = r.end := by simpa using hse
      cases h'
      refine ⟨r.start, rfl, fun c => ?_⟩
      unfold ClassBytes.Has
      rw [hr]
      simp only [List.toList_toArray, List.mem_singleton, exists_eq_left]
      constructor
      · rintro ⟨h1, h2⟩
        rw [← hse] at h2
        exact UInt8.le_antisymm h2 h1
      · intro h; subst h; exact ⟨UInt8.le_refl _, hse ▸ UInt8.le_refl _⟩
    · cases h'
  · change none = some bytes at h'; cases h'



theorem classUnicode_literal {x : ClassUnicode} {bytes : ByteArray} (h : x.literal = some bytes) :
    ∃ ch, bytes.data.toList = String.utf8EncodeChar ch ∧ ∀ c, x.Has c ↔ c = ch := by
  have h' : (match x.ranges with
      | #[r] => if r.start == r.end then some (String.singleton r.start).toUTF8 else none
      | _ => none) = some bytes := h
  clear h
  generalize hr : x.ranges = rs at h'
  rcases rs with ⟨_ | ⟨r, _ | ⟨r2, t⟩⟩⟩
  · change none = some bytes at h'; cases h'
  · change (if r.start == r.end then some (String.singleton r.start).toUTF8 else none) = some bytes at h'
    split at h'
    · rename_i hse
      have hse : r.start = r.end := by simpa using hse
      cases h'
      refine ⟨r.start, toUTF8_singleton _, fun c => ?_⟩
      unfold ClassUnicode.Has
      rw [hr]
      simp only [List.mem_singleton, exists_eq_left]
      constructor
      · rintro ⟨h1, h2⟩
        rw [← hse] at h2
        exact Char.le_antisymm h2 h1
      · intro h; subst h; exact ⟨Char.le_refl _, hse ▸ Char.le_refl _⟩
    · cases h'
  · change none = some bytes at h'; cases h'



theorem fail_wf : Hir.fail.WF :=
  .classBytes ClassBytes.empty (canonB_new #[] (by intro r hr; simp at hr))



theorem fail_matches (lm : LookMatcher) (hay : ByteArray) (hs s e : Nat) : ¬ Matches lm hay hs Hir.fail s e := by
  intro h
  have h' : Matches lm hay hs ⟨.class (.bytes ClassBytes.empty), Properties.class (.bytes ClassBytes.empty)⟩ s e := h
  rw [matches_classBytes_iff] at h'
  obtain ⟨b, -, ⟨r, hr, -⟩, -⟩ := h'
  have : ClassBytes.empty.ranges = #[] := by decide
  rw [this] at hr; simp at hr


/-- A class is canonical as its kind requires (P13.33's `CanonB`, `CanonU`). -/



theorem literal_aux (bytes : ByteArray) :
    (Hir.literal bytes).WF ∧ ∀ (lm : LookMatcher) (hay : ByteArray) (hs s e : Nat),
      Matches lm hay hs (Hir.literal bytes) s e ↔ BytesAt hay s bytes.data.toList ∧ e = s + bytes.size := by
  unfold Hir.literal
  by_cases hb : bytes.isEmpty = true
  · simp only [hb, ite_true]
    have h0 : bytes.size = 0 := by simpa [ByteArray.isEmpty] using hb
    have h1 : bytes.data.toList = [] :=
      List.eq_nil_of_length_eq_zero (by rw [Array.length_toList]; exact h0)
    refine ⟨.empty, fun lm hay hs s e => ?_⟩
    show Matches lm hay hs ⟨.empty, Properties.empty⟩ s e ↔ _
    rw [matches_empty_iff, h0, h1]
    simp [BytesAt]
  · simp only [hb, Bool.false_eq_true, ite_false]
    exact ⟨.literal ⟨bytes⟩, fun lm hay hs s e => matches_literal_iff⟩



theorem class_spec (cls : Class) (hc : cls.Canon) :
    (Hir.class cls).WF ∧ ∀ (lm : LookMatcher) (hay : ByteArray) (hs s e : Nat),
      Matches lm hay hs (Hir.class cls) s e ↔ Matches lm hay hs ⟨.class cls, Properties.class cls⟩ s e := by
  have hwf : (⟨.class cls, Properties.class cls⟩ : Hir).WF := by
    cases cls with
    | unicode c => exact .classUnicode c hc
    | bytes c => exact .classBytes c hc
  unfold Hir.class
  by_cases he : cls.isEmpty = true
  · simp only [he, ite_true]
    refine ⟨fail_wf, fun lm hay hs s e => ?_⟩
    constructor
    · intro h; exact (fail_matches lm hay hs s e h).elim
    · intro h
      exfalso
      cases cls with
      | unicode c =>
        rw [matches_classUnicode_iff] at h
        obtain ⟨ch, -, hh, -⟩ := h
        exact not_memU_of_isEmpty c.ranges he ch hh
      | bytes c =>
        rw [matches_classBytes_iff] at h
        obtain ⟨b, -, hh, -⟩ := h
        exact not_memB_of_isEmpty c.ranges he b hh
  · simp only [he, Bool.false_eq_true, ite_false]
    rcases hl : cls.literal with _ | bytes
    · simp only [hl]
      exact ⟨hwf, fun _ _ _ _ _ => trivial⟩
    · simp only [hl]
      refine ⟨(literal_aux bytes).1, fun lm hay hs s e => ?_⟩
      rw [(literal_aux bytes).2]
      cases cls with
      | bytes x =>
        obtain ⟨b, rfl, hh⟩ := classBytes_literal hl
        rw [matches_classBytes_iff]
        simp only [hh]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨b, h1, rfl, h2⟩
        · rintro ⟨b', h1, rfl, h2⟩
          exact ⟨h1, h2⟩
      | unicode x =>
        obtain ⟨ch, hb, hh⟩ := classUnicode_literal hl
        rw [matches_classUnicode_iff]
        simp only [hh, hb]
        have hsz : bytes.size = (String.utf8EncodeChar ch).length := by
          rw [← hb, Array.length_toList]; rfl
        rw [hsz]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨ch, h1, rfl, h2⟩
        · rintro ⟨c, h1, rfl, h2⟩
          exact ⟨h1, h2⟩


/-- info: 'Leangrep.RegexSyntax.Hir.class_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms class_spec

theorem u32_min_toNat (a b : UInt32) : (min a b).toNat = min a.toNat b.toNat := by
  show (if a ≤ b then a else b).toNat = _
  split <;> rename_i h <;> rw [UInt32.le_iff_toNat_le] at h <;> omega



section repspec



variable {lm : LookMatcher} {hay : ByteArray} {hs : Nat}



theorem rep_empty_iff {x : Hir} (hsub : ∀ m e, Matches lm hay hs x m e → e = m) :
    ∀ (n s e : Nat), MatchesRep lm hay hs x n s e ↔ e = s ∧ (n = 0 ∨ Matches lm hay hs x s s) := by
  intro n
  induction n with
  | zero =>
    intro s e
    rw [rep_zero_iff]
    exact ⟨fun h => ⟨h.symm, Or.inl rfl⟩, fun h => h.1.symm⟩
  | succ n ih =>
    intro s e
    rw [rep_succ_iff]
    constructor
    · rintro ⟨m, h1, h2⟩
      have := hsub s m h1
      subst this
      exact ⟨((ih _ _).mp h2).1, Or.inr h1⟩
    · rintro ⟨rfl, h | h⟩
      · exact absurd h (Nat.succ_ne_zero n)
      · exact ⟨e, h, (ih e e).mpr ⟨rfl, Or.inr h⟩⟩



theorem rep_sub_empty_matches (rep : Repetition) (p : Properties)
    (hsub : ∀ m e, Matches lm hay hs rep.sub m e → e = m)
    (hm : ∀ m, rep.max = some m → rep.min ≤ m) (s e : Nat) :
    Matches lm hay hs ⟨.repetition rep, p⟩ s e ↔
      e = s ∧ (Matches lm hay hs rep.sub s s ∨ rep.min.toNat = 0) := by
  rw [matches_repetition_iff]
  constructor
  · rintro ⟨n, hmin, hmax, hr⟩
    obtain ⟨he, h⟩ := (rep_empty_iff hsub n s e).mp hr
    refine ⟨he, ?_⟩
    rcases h with h | h
    · right; omega
    · left; exact h
  · rintro ⟨he, h⟩
    subst he
    rcases h with h | h
    · exact ⟨rep.min.toNat, Nat.le_refl _, fun m hmx => UInt32.le_iff_toNat_le.mp (hm m hmx),
        (rep_empty_iff hsub _ _ _).mpr ⟨rfl, Or.inr h⟩⟩
    · exact ⟨0, by omega, fun m _ => Nat.zero_le _, (rep_empty_iff hsub _ _ _).mpr ⟨rfl, Or.inl rfl⟩⟩



end repspec



theorem repetition_core (rep : Repetition) (hwf : rep.sub.WF) (hm : ∀ m, rep.max = some m → rep.min ≤ m) :
    (if (rep.min == 0 && rep.max == some 0) = true then Hir.empty
      else if (rep.min == 1 && rep.max == some 1) = true then rep.sub
      else ⟨.repetition rep, Properties.repetition rep⟩ : Hir).WF ∧
    ∀ (lm : LookMatcher) (hay : ByteArray) (hs s e : Nat),
      Matches lm hay hs (if (rep.min == 0 && rep.max == some 0) = true then Hir.empty
        else if (rep.min == 1 && rep.max == some 1) = true then rep.sub
        else ⟨.repetition rep, Properties.repetition rep⟩ : Hir) s e ↔
      Matches lm hay hs ⟨.repetition rep, Properties.repetition rep⟩ s e := by
  by_cases h0 : (rep.min == 0 && rep.max == some 0) = true
  · simp only [h0, ite_true]
    refine ⟨.empty, fun lm hay hs s e => ?_⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at h0
    obtain ⟨hmin, hmax⟩ := h0
    show Matches lm hay hs ⟨.empty, Properties.empty⟩ s e ↔ _
    rw [matches_empty_iff, matches_repetition_iff]
    have hmin' : rep.min.toNat = 0 := by rw [hmin]; rfl
    constructor
    · intro h
      exact ⟨0, by omega, fun m hm' => by rw [hmax] at hm'; cases hm'; omega, rep_zero_iff.mpr h.symm⟩
    · rintro ⟨n, h1, h2, h3⟩
      have := h2 0 hmax
      have hn : n = 0 := by simp at this; omega
      subst hn
      exact (rep_zero_iff.mp h3).symm
  · simp only [h0, Bool.false_eq_true, ite_false]
    by_cases h1 : (rep.min == 1 && rep.max == some 1) = true
    · simp only [h1, ite_true]
      refine ⟨hwf, fun lm hay hs s e => ?_⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      obtain ⟨hmin, hmax⟩ := h1
      rw [matches_repetition_iff]
      have hmin' : rep.min.toNat = 1 := by rw [hmin]; rfl
      constructor
      · intro h
        refine ⟨1, by omega, fun m hm' => by rw [hmax] at hm'; cases hm'; decide, ?_⟩
        rw [rep_succ_iff]
        exact ⟨e, h, rep_zero_iff.mpr rfl⟩
      · rintro ⟨n, h2, h3, h4⟩
        have := h3 1 hmax
        have hn : n = 1 := by simp at this; omega
        subst hn
        obtain ⟨m, hx, hr⟩ := rep_succ_iff.mp h4
        have := rep_zero_iff.mp hr
        subst this
        exact hx
    · simp only [h1, Bool.false_eq_true, ite_false]
      exact ⟨.repetition rep hm hwf, fun lm hay hs s e => trivial⟩



theorem repetition_spec (rep : Repetition) (hwf : rep.sub.WF) (hm : ∀ m, rep.max = some m → rep.min ≤ m) :
    (Hir.repetition rep).WF ∧ ∀ (lm : LookMatcher) (hay : ByteArray) (hs s e : Nat),
      Matches lm hay hs (Hir.repetition rep) s e ↔
        Matches lm hay hs ⟨.repetition rep, Properties.repetition rep⟩ s e := by
  unfold Hir.repetition
  by_cases hz : (rep.sub.props.maximumLen == some 0) = true
  · simp only [hz, ite_true]
    let rep' : Repetition := { rep with min := min rep.min 1, max := some (match rep.max with
                                                      | some n => min n 1
                                                      | none => 1) }
    have hm' : ∀ m, rep'.max = some m → rep'.min ≤ m := by
      intro m hm0
      have hm' : (some (match rep.max with | some n => min n 1 | none => 1) : Option UInt32) = some m := hm0
      cases hrm : rep.max with
      | none => 
        rw [hrm] at hm'
        cases hm'
        rw [UInt32.le_iff_toNat_le, u32_min_toNat]; exact Nat.min_le_right _ _
      | some n =>
        rw [hrm] at hm'
        cases hm'
        have := hm n hrm
        rw [UInt32.le_iff_toNat_le] at this ⊢
        rw [u32_min_toNat, u32_min_toNat]; omega
    have core := repetition_core rep' hwf hm'
    refine ⟨core.1, fun lm hay hs s e => ?_⟩
    refine (core.2 lm hay hs s e).trans ?_
    have hsub : ∀ m e, Matches lm hay hs rep.sub m e → e = m := by
      intro m e' h
      have h1 := props_sound rep.sub hwf lm hay hs m e' h
      have h2 := (Matches.span h).1
      have : rep.sub.props.maximumLen = some 0 := by simpa using hz
      rw [this] at h1
      have := h1.2.1
      simp at this
      omega
    refine (rep_sub_empty_matches rep' _ hsub hm' s e).trans (Iff.trans ?_ (rep_sub_empty_matches _ _ hsub hm s e).symm)
    show _ ∧ (_ ∨ (min rep.min 1).toNat = 0) ↔ _
    rw [u32_min_toNat]
    simp only [UInt32.toNat_one, Nat.min_def]
    constructor <;> rintro ⟨he, h | h⟩ <;> refine ⟨he, ?_⟩
    · left; exact h
    · right; split at h <;> omega
    · left; exact h
    · right; split <;> omega
  · simp only [hz, Bool.false_eq_true, ite_false]
    exact repetition_core rep hwf hm


/-- info: 'Leangrep.RegexSyntax.Hir.repetition_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms repetition_spec

theorem capture_spec (cap : Capture) (hwf : cap.sub.WF) :
    (Hir.capture cap).WF ∧ ∀ (lm : LookMatcher) (hay : ByteArray) (hs s e : Nat),
      Matches lm hay hs (Hir.capture cap) s e ↔ Matches lm hay hs cap.sub s e := by
  exact ⟨.capture cap hwf, fun lm hay hs s e => matches_capture_iff⟩


/-- info: 'Leangrep.RegexSyntax.Hir.capture_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms capture_spec

theorem literal_spec (bytes : ByteArray) :
    (Hir.literal bytes).WF ∧ ∀ (lm : LookMatcher) (hay : ByteArray) (hs s e : Nat),
      Matches lm hay hs (Hir.literal bytes) s e ↔ BytesAt hay s bytes.data.toList ∧ e = s + bytes.size := by
  exact literal_aux bytes


/-- info: 'Leangrep.RegexSyntax.Hir.literal_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms literal_spec


/-! ### `concat_spec` -/

/-- The inner loop of `Hir.concat`, as the elaborator unfolds it (`concat_eq`). -/
def cInner (sub2 : Hir) (s : Array Hir × Option ByteArray) : ForInStep (Array Hir × Option ByteArray) :=
  match sub2.kind with
  | .literal ⟨bytes⟩ => .yield (s.1, some (s.2.getD ByteArray.empty ++ bytes))
  | _ =>
    match s.2 with
    | some prior => .yield ((s.1.push (Hir.literal prior)).push sub2, none)
    | _ => .yield (s.1.push sub2, s.2)

/-- The outer loop of `Hir.concat`. -/
def cOuter (sub : Hir) (s : Array Hir × Option ByteArray) : ForInStep (Array Hir × Option ByteArray) :=
  match sub.kind with
  | .literal ⟨bytes⟩ => .yield (s.1, some (s.2.getD ByteArray.empty ++ bytes))
  | .concat subs2 => .yield (forIn (m := Id) subs2.toList (s.1, s.2) cInner)
  | .empty => .yield (s.1, s.2)
  | _ =>
    match s.2 with
    | some prior => .yield ((s.1.push (Hir.literal prior)).push sub, none)
    | _ => .yield (s.1.push sub, s.2)

/-- The last `match` of `Hir.concat`. -/
def cTail (new : Array Hir) : Hir :=
  match new with
  | #[] => Hir.empty
  | #[x] => x
  | _ => ⟨.concat new, Properties.concat new⟩

/-- What `Hir.concat` does after its loop: flush the pending literal, then `cTail`. -/
def cFinish (r : Array Hir × Option ByteArray) : Hir :=
  match r.2 with
  | some prior => cTail (r.1.push (Hir.literal prior))
  | _ => cTail r.1

theorem concat_eq (subs : Array Hir) :
    Hir.concat subs = cFinish (forIn (m := Id) subs.toList (#[], none) cOuter) := by
  delta Hir.concat
  simp (config := {iota := false}) only [Id.run, bind, pure, ← Array.forIn_toList]
  rfl

/-- Two lists match the same sequences. -/
def SeqEq (L1 L2 : List Hir) : Prop :=
  ∀ (lm : LookMatcher) (hay : ByteArray) (hs s e : Nat), MatchesSeq lm hay hs L1 s e ↔ MatchesSeq lm hay hs L2 s e

theorem seq_append_iff {lm : LookMatcher} {hay : ByteArray} {hs : Nat} :
    ∀ (A B : List Hir) (s e : Nat), MatchesSeq lm hay hs (A ++ B) s e ↔
      ∃ m, MatchesSeq lm hay hs A s m ∧ MatchesSeq lm hay hs B m e := by
  intro A
  induction A with
  | nil =>
    intro B s e
    simp only [List.nil_append, seq_nil_iff]
    exact ⟨fun h => ⟨s, rfl, h⟩, fun ⟨m, h1, h2⟩ => by subst h1; exact h2⟩
  | cons x A ih =>
    intro B s e
    simp only [List.cons_append, seq_cons_iff, ih]
    constructor
    · rintro ⟨m, h1, m', h2, h3⟩; exact ⟨m', ⟨m, h1, h2⟩, h3⟩
    · rintro ⟨m', ⟨m, h1, h2⟩, h3⟩; exact ⟨m, h1, m', h2, h3⟩

theorem SeqEq.refl (L : List Hir) : SeqEq L L := fun _ _ _ _ _ => Iff.rfl
theorem SeqEq.symm {A B : List Hir} (h : SeqEq A B) : SeqEq B A := fun lm hay hs s e => (h lm hay hs s e).symm
theorem SeqEq.trans {A B C : List Hir} (h1 : SeqEq A B) (h2 : SeqEq B C) : SeqEq A C :=
  fun lm hay hs s e => (h1 lm hay hs s e).trans (h2 lm hay hs s e)
theorem SeqEq.append {A A' B B' : List Hir} (h1 : SeqEq A A') (h2 : SeqEq B B') : SeqEq (A ++ B) (A' ++ B') := by
  intro lm hay hs s e
  rw [seq_append_iff, seq_append_iff]
  exact ⟨fun ⟨m, a, b⟩ => ⟨m, (h1 lm hay hs s m).mp a, (h2 lm hay hs m e).mp b⟩,
    fun ⟨m, a, b⟩ => ⟨m, (h1 lm hay hs s m).mpr a, (h2 lm hay hs m e).mpr b⟩⟩

theorem seq_single {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {x : Hir} {s e : Nat} :
    MatchesSeq lm hay hs [x] s e ↔ Matches lm hay hs x s e := by
  rw [seq_cons_iff]
  exact ⟨fun ⟨m, h1, h2⟩ => by rw [seq_nil_iff] at h2; subst h2; exact h1,
    fun h => ⟨e, h, (seq_nil_iff).mpr rfl⟩⟩

theorem bytesAt_append (hay : ByteArray) (s : Nat) (w1 w2 : List UInt8) :
    BytesAt hay s (w1 ++ w2) ↔ BytesAt hay s w1 ∧ BytesAt hay (s + w1.length) w2 := by
  unfold BytesAt
  have hd : List.drop (s + w1.length) hay.data.toList =
      List.drop w1.length (List.drop s hay.data.toList) := by
    rw [List.drop_drop, Nat.add_comm]
  rw [hd, List.length_append, List.take_add]
  generalize List.drop s hay.data.toList = L
  constructor
  · intro h
    have hl := congrArg List.length h
    simp only [List.length_append, List.length_take, List.length_drop] at hl
    have h1 : (List.take w1.length L).length = w1.length := by
      simp only [List.length_take]; omega
    obtain ⟨a, b⟩ := List.append_inj h h1
    exact ⟨a, b⟩
  · rintro ⟨a, b⟩
    rw [a, b]

/-- The bytes `a` stand at `s`, and `e` is just after them (what a literal matches). -/
def LitSem (hay : ByteArray) (a : ByteArray) (s e : Nat) : Prop :=
  BytesAt hay s a.data.toList ∧ e = s + a.size

theorem litSem_append (hay : ByteArray) (a b : ByteArray) (s e : Nat) :
    LitSem hay (a ++ b) s e ↔ ∃ m, LitSem hay a s m ∧ LitSem hay b m e := by
  unfold LitSem
  have h1 : (a.data.toList).length = a.size := by rw [Array.length_toList]; rfl
  simp only [ByteArray.size_append, ByteArray.data_append, Array.toList_append, bytesAt_append, h1]
  constructor
  · rintro ⟨⟨h2, h3⟩, h4⟩
    exact ⟨s + a.size, ⟨h2, rfl⟩, h3, by omega⟩
  · rintro ⟨m, ⟨h2, h3⟩, h4, h5⟩
    subst h3
    exact ⟨⟨h2, h4⟩, by omega⟩

/-- The pending literal, as a list of HIRs. -/
def pend : Option ByteArray → List Hir
  | none => []
  | some b => [Hir.literal b]

/-- The loop's invariant: what `Hir.concat` has built so far (its array and its pending literal) matches
what the members seen so far match, and the array's members are well formed. -/
def CInv (L : List Hir) (st : Array Hir × Option ByteArray) : Prop :=
  (∀ x ∈ st.1.toList, x.WF) ∧ SeqEq (st.1.toList ++ pend st.2) L

theorem cInv_push_none {L : List Hir} {st : Array Hir × Option ByteArray} (hI : CInv L st)
    (h : st.2 = none) (x : Hir) (hx : x.WF) : CInv (L ++ [x]) (st.1.push x, st.2) := by
  refine ⟨?_, ?_⟩
  · intro y hy
    rw [Array.toList_push, List.mem_append] at hy
    rcases hy with hy | hy
    · exact hI.1 y hy
    · rw [List.mem_singleton.mp hy]; exact hx
  · have := SeqEq.append hI.2 (SeqEq.refl [x])
    simpa [h, pend] using this

theorem cInv_push_some {L : List Hir} {st : Array Hir × Option ByteArray} (hI : CInv L st)
    {prior : ByteArray} (h : st.2 = some prior) (x : Hir) (hx : x.WF) :
    CInv (L ++ [x]) ((st.1.push (Hir.literal prior)).push x, none) := by
  refine ⟨?_, ?_⟩
  · intro y hy
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hy
    rcases hy with (hy | hy) | hy
    · exact hI.1 y hy
    · rw [hy]; exact (literal_spec prior).1
    · rw [hy]; exact hx
  · have := SeqEq.append hI.2 (SeqEq.refl [x])
    simpa [h, pend] using this

theorem cInv_lit {L : List Hir} {st : Array Hir × Option ByteArray} (hI : CInv L st) (bytes : ByteArray)
    (p : Properties) :
    CInv (L ++ [⟨.literal ⟨bytes⟩, p⟩])
      (st.1, some (st.2.getD ByteArray.empty ++ bytes)) := by
  refine ⟨hI.1, ?_⟩
  have key : SeqEq [Hir.literal (st.2.getD ByteArray.empty ++ bytes)]
      (pend st.2 ++ [⟨.literal ⟨bytes⟩, p⟩]) := by
    intro lm hay hs s e
    rw [seq_single]
    rw [(literal_spec _).2 lm hay hs s e]
    cases hp : st.2 with
    | none =>
      simp only [pend, Option.getD_none, List.nil_append, ByteArray.empty_append]
      rw [seq_single, matches_literal_iff]
    | some prior =>
      simp only [pend, Option.getD_some, List.singleton_append]
      rw [seq_cons_iff]
      have : LitSem hay (prior ++ bytes) s e ↔ ∃ m, LitSem hay prior s m ∧ LitSem hay bytes m e :=
        litSem_append hay prior bytes s e
      show LitSem hay _ s e ↔ _
      rw [this]
      constructor
      · rintro ⟨m, h1, h2⟩
        exact ⟨m, (literal_spec prior).2 lm hay hs s m |>.mpr h1,
          seq_single.mpr (matches_literal_iff.mpr h2)⟩
      · rintro ⟨m, h1, h2⟩
        exact ⟨m, ((literal_spec prior).2 lm hay hs s m).mp h1, matches_literal_iff.mp (seq_single.mp h2)⟩
  have h2 := SeqEq.append (SeqEq.refl st.1.toList) key
  have h3 := SeqEq.append hI.2 (SeqEq.refl [(⟨.literal ⟨bytes⟩, p⟩ : Hir)])
  refine h2.trans ?_
  simpa [List.append_assoc] using h3

theorem cInv_empty {L : List Hir} {st : Array Hir × Option ByteArray} (hI : CInv L st) (p : Properties) :
    CInv (L ++ [⟨.empty, p⟩]) st := by
  refine ⟨hI.1, hI.2.trans ?_⟩
  intro lm hay hs s e
  rw [seq_append_iff]
  constructor
  · intro h; exact ⟨e, h, seq_single.mpr (matches_empty_iff.mpr rfl)⟩
  · rintro ⟨m, h1, h2⟩
    have := matches_empty_iff.mp (seq_single.mp h2)
    subst this; exact h1

theorem cInv_concat {L : List Hir} {st : Array Hir × Option ByteArray} (subs2 : Array Hir) (p : Properties)
    (hI : CInv (L ++ subs2.toList) st) : CInv (L ++ [⟨.concat subs2, p⟩]) st := by
  refine ⟨hI.1, hI.2.trans ?_⟩
  intro lm hay hs s e
  rw [seq_append_iff, seq_append_iff]
  constructor
  · rintro ⟨m, h1, h2⟩
    exact ⟨m, h1, seq_single.mpr (matches_concat_iff.mpr h2)⟩
  · rintro ⟨m, h1, h2⟩
    exact ⟨m, h1, matches_concat_iff.mp (seq_single.mp h2)⟩

theorem cInner_step {L : List Hir} {b b' : Array Hir × Option ByteArray} (x : Hir) (hx : x.WF)
    (hI : CInv L b) (h : cInner x b = ForInStep.yield b') : CInv (L ++ [x]) b' := by
  obtain ⟨k, p⟩ := x
  unfold cInner at h
  split at h
  · rename_i bytes hk
    cases h
    simp only at hk
    subst hk
    exact cInv_lit hI bytes p
  · split at h
    · rename_i prior hp
      cases h
      exact cInv_push_some hI hp _ hx
    · rename_i hp
      cases h
      exact cInv_push_none hI (by cases hq : b.2 <;> simp_all) _ hx

theorem cInner_loop (l : List Hir) (hl : ∀ x ∈ l, x.WF) :
    ∀ (L : List Hir) (st : Array Hir × Option ByteArray), CInv L st →
      CInv (L ++ l) (forIn (m := Id) l st cInner) := by
  have := forIn_rel cInner (fun l b r => ∀ L, (∀ x ∈ l, x.WF) → CInv L b → CInv (L ++ l) r)
    (fun b L _ hI => by simpa using hI)
    (fun x xs b b' r h hr L hw hI => by
      have h1 := cInner_step x (hw x (List.mem_cons_self ..)) hI h
      have h2 := hr (L ++ [x]) (fun y hy => hw y (List.mem_cons_of_mem _ hy)) h1
      simpa using h2)
    (fun x xs b b' h => by
      exfalso
      unfold cInner at h
      split at h
      · cases h
      · split at h <;> cases h)
    l
  intro L st hI
  exact this st L hl hI

theorem cOuter_step {L : List Hir} {b b' : Array Hir × Option ByteArray} (x : Hir) (hx : x.WF)
    (hI : CInv L b) (h : cOuter x b = ForInStep.yield b') : CInv (L ++ [x]) b' := by
  obtain ⟨k, p⟩ := x
  unfold cOuter at h
  split at h
  · rename_i bytes hk
    cases h
    simp only at hk
    subst hk
    exact cInv_lit hI bytes p
  · rename_i subs2 hk
    cases h
    simp only at hk
    subst hk
    cases hx with
    | concat _ hw =>
      exact cInv_concat subs2 _ (cInner_loop subs2.toList hw L b hI)
  · rename_i hk
    cases h
    simp only at hk
    subst hk
    exact cInv_empty hI p
  · split at h
    · rename_i prior hp
      cases h
      exact cInv_push_some hI hp _ hx
    · rename_i hp
      cases h
      exact cInv_push_none hI (by cases hq : b.2 <;> simp_all) _ hx

theorem cOuter_loop (l : List Hir) (hl : ∀ x ∈ l, x.WF) :
    ∀ (L : List Hir) (st : Array Hir × Option ByteArray), CInv L st →
      CInv (L ++ l) (forIn (m := Id) l st cOuter) := by
  have := forIn_rel cOuter (fun l b r => ∀ L, (∀ x ∈ l, x.WF) → CInv L b → CInv (L ++ l) r)
    (fun b L _ hI => by simpa using hI)
    (fun x xs b b' r h hr L hw hI => by
      have h1 := cOuter_step x (hw x (List.mem_cons_self ..)) hI h
      have h2 := hr (L ++ [x]) (fun y hy => hw y (List.mem_cons_of_mem _ hy)) h1
      simpa using h2)
    (fun x xs b b' h => by
      exfalso
      unfold cOuter at h
      split at h
      · cases h
      · cases h
      · cases h
      · split at h <;> cases h)
    l
  intro L st hI
  exact this st L hl hI

theorem cTail_spec (new : Array Hir) (hwf : ∀ x ∈ new.toList, x.WF) :
    (cTail new).WF ∧ ∀ (lm : LookMatcher) (hay : ByteArray) (hs s e : Nat),
      Matches lm hay hs (cTail new) s e ↔ MatchesSeq lm hay hs new.toList s e := by
  rcases new with ⟨_ | ⟨x, _ | ⟨y, t⟩⟩⟩
  · have e0 : cTail ⟨[]⟩ = Hir.empty := rfl
    rw [e0]
    refine ⟨.empty, fun lm hay hs s e => ?_⟩
    rw [(empty_spec).2 lm hay hs s e]
    show _ ↔ MatchesSeq lm hay hs [] s e
    rw [seq_nil_iff]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  · have e1 : cTail ⟨[x]⟩ = x := rfl
    rw [e1]
    exact ⟨hwf x (List.mem_cons_self ..), fun lm hay hs s e => seq_single.symm⟩
  · have e2 : cTail ⟨x :: y :: t⟩ = ⟨.concat ⟨x :: y :: t⟩, Properties.concat ⟨x :: y :: t⟩⟩ := rfl
    rw [e2]
    exact ⟨.concat _ hwf, fun lm hay hs s e => matches_concat_iff⟩

theorem cFinish_spec {L : List Hir} {r : Array Hir × Option ByteArray} (hI : CInv L r) :
    (cFinish r).WF ∧ ∀ (lm : LookMatcher) (hay : ByteArray) (hs s e : Nat),
      Matches lm hay hs (cFinish r) s e ↔ MatchesSeq lm hay hs L s e := by
  unfold cFinish
  rcases hp : r.2 with _ | prior
  · simp only [hp]
    have h2 : SeqEq r.1.toList L := by simpa [hp, pend] using hI.2
    refine ⟨(cTail_spec r.1 hI.1).1, fun lm hay hs s e => ?_⟩
    exact ((cTail_spec r.1 hI.1).2 lm hay hs s e).trans (h2 lm hay hs s e)
  · simp only [hp]
    have hw : ∀ x ∈ (r.1.push (Hir.literal prior)).toList, x.WF := by
      intro y hy
      rw [Array.toList_push, List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | hy
      · exact hI.1 y hy
      · rw [hy]; exact (literal_spec prior).1
    have h2 : SeqEq (r.1.push (Hir.literal prior)).toList L := by simpa [hp, pend] using hI.2
    refine ⟨(cTail_spec _ hw).1, fun lm hay hs s e => ?_⟩
    exact ((cTail_spec _ hw).2 lm hay hs s e).trans (h2 lm hay hs s e)

theorem concat_spec (subs : Array Hir) (hwf : ∀ x ∈ subs.toList, x.WF) :
    (Hir.concat subs).WF ∧ ∀ (lm : LookMatcher) (hay : ByteArray) (hs s e : Nat),
      Matches lm hay hs (Hir.concat subs) s e ↔ MatchesSeq lm hay hs subs.toList s e := by
  rw [concat_eq]
  have h0 : CInv ([] : List Hir) ((#[] : Array Hir), (none : Option ByteArray)) :=
    ⟨by intro x hx; simp at hx, by simpa [pend] using SeqEq.refl []⟩
  have := cOuter_loop subs.toList hwf [] _ h0
  rw [List.nil_append] at this
  exact cFinish_spec this


/-- info: 'Leangrep.RegexSyntax.Hir.concat_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms concat_spec

namespace Dec
open Leangrep.Bstr.Utf8
open Leangrep.RegexSyntax.Utf8 (encN encode_map encN_1 encN_2 encN_3 encN_4)
set_option maxRecDepth 100000

theorem go_step (bs : ByteArray) (k state : Nat) (cp : UInt32) (i : Nat) :
    decode.go bs 0 (k + 1) state cp i =
      if (decodeStep state cp bs[0 + i]!).1 = 12 then
        (some (Char.ofNat (decodeStep state cp bs[0 + i]!).2.toNat), i + 1)
      else if (decodeStep state cp bs[0 + i]!).1 = 0 then (none, max 1 (i + 1 - 1))
      else decode.go bs 0 k (decodeStep state cp bs[0 + i]!).1 (decodeStep state cp bs[0 + i]!).2 (i + 1) := by
  rw [decode.go]
  simp only [beq_iff_eq]
  rfl

theorem go_zero (bs : ByteArray) (state : Nat) (cp : UInt32) (i : Nat) :
    decode.go bs 0 0 state cp i = (none, i) := by
  rw [decode.go]


def F12 (n : Nat) : Nat :=
  if n < 128 then 12 else if n < 0xC2 then 0 else if n < 0xE0 then 24 else if n = 0xE0 then 48
  else if n = 0xED then 60 else if n < 0xF0 then 36 else if n = 0xF0 then 72
  else if n < 0xF4 then 84 else if n = 0xF4 then 96 else 0
def Fr (lo hi r : Nat) (n : Nat) : Nat := if lo ≤ n ∧ n < hi then r else 0

theorem ds_fst (st : Nat) (cp cp' : UInt32) (b : UInt8) : (decodeStep st cp b).1 = (decodeStep st cp' b).1 := rfl

theorem ds12 (cp : UInt32) (b : UInt8) : (decodeStep 12 cp b).1 = F12 b.toNat := by
  have h : ∀ n < 256, (decodeStep 12 0 n.toUInt8).1 = F12 n := by decide
  have := h b.toNat b.toNat_lt
  rw [ds_fst _ cp 0]
  simpa [UInt8.ofNat_toNat] using this
theorem ds24 (cp : UInt32) (b : UInt8) : (decodeStep 24 cp b).1 = Fr 128 192 12 b.toNat := by
  have h : ∀ n < 256, (decodeStep 24 0 n.toUInt8).1 = Fr 128 192 12 n := by decide
  have := h b.toNat b.toNat_lt
  rw [ds_fst _ cp 0]
  simpa [UInt8.ofNat_toNat] using this
theorem ds36 (cp : UInt32) (b : UInt8) : (decodeStep 36 cp b).1 = Fr 128 192 24 b.toNat := by
  have h : ∀ n < 256, (decodeStep 36 0 n.toUInt8).1 = Fr 128 192 24 n := by decide
  have := h b.toNat b.toNat_lt
  rw [ds_fst _ cp 0]
  simpa [UInt8.ofNat_toNat] using this
theorem ds48 (cp : UInt32) (b : UInt8) : (decodeStep 48 cp b).1 = Fr 160 192 24 b.toNat := by
  have h : ∀ n < 256, (decodeStep 48 0 n.toUInt8).1 = Fr 160 192 24 n := by decide
  have := h b.toNat b.toNat_lt
  rw [ds_fst _ cp 0]
  simpa [UInt8.ofNat_toNat] using this
theorem ds60 (cp : UInt32) (b : UInt8) : (decodeStep 60 cp b).1 = Fr 128 160 24 b.toNat := by
  have h : ∀ n < 256, (decodeStep 60 0 n.toUInt8).1 = Fr 128 160 24 n := by decide
  have := h b.toNat b.toNat_lt
  rw [ds_fst _ cp 0]
  simpa [UInt8.ofNat_toNat] using this
theorem ds72 (cp : UInt32) (b : UInt8) : (decodeStep 72 cp b).1 = Fr 144 192 36 b.toNat := by
  have h : ∀ n < 256, (decodeStep 72 0 n.toUInt8).1 = Fr 144 192 36 n := by decide
  have := h b.toNat b.toNat_lt
  rw [ds_fst _ cp 0]
  simpa [UInt8.ofNat_toNat] using this
theorem ds84 (cp : UInt32) (b : UInt8) : (decodeStep 84 cp b).1 = Fr 128 192 36 b.toNat := by
  have h : ∀ n < 256, (decodeStep 84 0 n.toUInt8).1 = Fr 128 192 36 n := by decide
  have := h b.toNat b.toNat_lt
  rw [ds_fst _ cp 0]
  simpa [UInt8.ofNat_toNat] using this
theorem ds96 (cp : UInt32) (b : UInt8) : (decodeStep 96 cp b).1 = Fr 128 144 36 b.toNat := by
  have h : ∀ n < 256, (decodeStep 96 0 n.toUInt8).1 = Fr 128 144 36 n := by decide
  have := h b.toNat b.toNat_lt
  rw [ds_fst _ cp 0]
  simpa [UInt8.ofNat_toNat] using this

/-- The payload of a leading byte. -/
def lead (n : Nat) : Nat := if n < 0xE0 then n % 32 else if n < 0xF0 then n % 16 else n % 8

theorem ds_lead (b : UInt8) (h1 : 0xC2 ≤ b.toNat) (h2 : b.toNat ≤ 0xF4) :
    (decodeStep 12 0 b).2.toNat = lead b.toNat := by
  have h : ∀ n < 256, 0xC2 ≤ n → n ≤ 0xF4 → (decodeStep 12 0 n.toUInt8).2.toNat = lead n := by decide
  have := h b.toNat b.toNat_lt h1 h2
  simpa [UInt8.ofNat_toNat] using this

theorem or_shl6 (a c : Nat) (h : a < 64) : a ||| c <<< 6 = a + 64 * c := by
  have h1 : (a ||| c <<< 6) / 2 ^ 6 = c := by
    rw [Nat.or_div_two_pow]
    have : a / 2 ^ 6 = 0 := by omega
    rw [this, Nat.shiftLeft_eq, Nat.mul_div_cancel _ (by omega : 0 < 2 ^ 6)]
    simp
  have h2 : (a ||| c <<< 6) % 2 ^ 6 = a := by
    rw [Nat.or_mod_two_pow]
    have : (c <<< 6) % 2 ^ 6 = 0 := by rw [Nat.shiftLeft_eq]; omega
    rw [this]
    have : a % 2 ^ 6 = a := by omega
    rw [this]; simp
  omega

theorem ds_cont (st : Nat) (cp : UInt32) (b : UInt8) (hst : st ≠ 12) (hcp : cp.toNat < 2 ^ 26) :
    (decodeStep st cp b).2.toNat = b.toNat % 64 + 64 * cp.toNat := by
  unfold decodeStep
  dsimp only
  split
  · rename_i h
    exact (hst (beq_iff_eq.mp h)).elim
  · simp only [UInt32.toNat_or, UInt32.toNat_and, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32]
    have h1 : (63 : UInt32).toNat = 63 := rfl
    have h2 : (6 : UInt32).toNat = 6 := rfl
    rw [h1, h2]
    have h3 : b.toNat &&& 63 = b.toNat % 64 := by
      have := Nat.and_two_pow_sub_one_eq_mod b.toNat 6
      simpa using this
    have h4 : cp.toNat <<< (6 % 32) % 2 ^ 32 = cp.toNat * 64 := by
      rw [Nat.shiftLeft_eq]
      have : cp.toNat * 2 ^ 6 < 2 ^ 32 := by omega
      simpa using Nat.mod_eq_of_lt this
    rw [h3, h4]
    have := or_shl6 (b.toNat % 64) cp.toNat (by omega)
    rw [Nat.shiftLeft_eq] at this
    simpa [Nat.mul_comm] using this



theorem decode_eq_go (bs : ByteArray) (h0 : 0 < bs.size) (hb : ¬ bs[0]! ≤ 127) :
    decode bs = decode.go bs 0 bs.size 12 0 0 := by
  unfold decode
  simp only [Nat.min_self, Nat.sub_zero]
  have : ¬ bs.size ≤ 0 := by omega
  simp only [this, hb, ↓reduceIte]
  rfl

theorem decode_ascii (bs : ByteArray) (h0 : 0 < bs.size) (hb : bs[0]! ≤ 127) :
    decode bs = (some (Char.ofUInt8 bs[0]!), 1) := by
  unfold decode
  simp only [Nat.min_self, Nat.sub_zero]
  have : ¬ bs.size ≤ 0 := by omega
  simp only [this, hb, ↓reduceIte]


theorem lead_lt (n : Nat) : lead n < 32 := by
  unfold lead
  split <;> (try split) <;> omega

theorem F12_cases (n : Nat) (h : 128 ≤ n) :
    F12 n = 0 ∨ (F12 n = 24 ∧ 0xC2 ≤ n ∧ n < 0xE0) ∨ (F12 n = 48 ∧ n = 0xE0) ∨ (F12 n = 60 ∧ n = 0xED) ∨
    (F12 n = 36 ∧ 0xE1 ≤ n ∧ n < 0xF0 ∧ n ≠ 0xED) ∨ (F12 n = 72 ∧ n = 0xF0) ∨
    (F12 n = 84 ∧ 0xF1 ≤ n ∧ n < 0xF4) ∨ (F12 n = 96 ∧ n = 0xF4) := by
  unfold F12
  split <;> try omega
  all_goals (split <;> try omega)
  all_goals (split <;> try omega)
  all_goals (split <;> try omega)
  all_goals (split <;> try omega)
  all_goals (split <;> try omega)
  all_goals (split <;> try omega)
  all_goals (split <;> try omega)
  all_goals (split <;> try omega)

theorem char_val_ofNat (v : Nat) (h : v < 0xD800 ∨ (0xDFFF < v ∧ v < 0x110000)) :
    (Char.ofNat v).val.toNat = v := char_toNat_ofNat v h


theorem lead_of (n : Nat) (h1 : 0xC2 ≤ n) (h2 : n < 0xE0) : lead n = n % 32 := by unfold lead; split <;> omega
theorem lead_of3 (n : Nat) (h1 : 0xE0 ≤ n) (h2 : n < 0xF0) : lead n = n % 16 := by unfold lead; split <;> (try split) <;> omega
theorem lead_of4 (n : Nat) (h1 : 0xF0 ≤ n) : lead n = n % 8 := by unfold lead; split <;> (try split) <;> omega

theorem leaf2 (c0 c1 : UInt8) (ch : Char) (r1 : 0xC2 ≤ c0.toNat) (r2 : c0.toNat < 0xE0)
    (hr1 : 128 ≤ c1.toNat) (hr2 : c1.toNat < 192)
    (h : Char.ofNat (decodeStep 24 (decodeStep 12 0 c0).snd c1).snd.toNat = ch) :
    [c0.toNat, c1.toNat] = encN ch.val.toNat := by
  subst h
  have hl := ds_lead c0 r1 (by omega)
  rw [lead_of _ r1 r2] at hl
  have hc := ds_cont 24 (decodeStep 12 0 c0).snd c1 (by decide) (by omega)
  have hv : (Char.ofNat (decodeStep 24 (decodeStep 12 0 c0).snd c1).snd.toNat).val.toNat =
      c1.toNat % 64 + 64 * (c0.toNat % 32) := by
    rw [hc, hl]
    exact char_val_ofNat _ (by omega)
  rw [hv, encN_2 _ (by omega) (by omega)]
  simp only [List.cons.injEq, and_true]
  omega

theorem leaf3 (S : Nat) (hS : S ≠ 12) (c0 c1 c2 : UInt8) (ch : Char) (r1 : 0xE0 ≤ c0.toNat) (r2 : c0.toNat < 0xF0)
    (a1 : 128 ≤ c1.toNat) (a2 : c1.toNat < 192) (a3 : 128 ≤ c2.toNat) (a4 : c2.toNat < 192)
    (b1 : c0.toNat = 0xE0 → 160 ≤ c1.toNat) (b2 : c0.toNat = 0xED → c1.toNat < 160)
    (h : Char.ofNat (decodeStep 24 (decodeStep S (decodeStep 12 0 c0).snd c1).snd c2).snd.toNat = ch) :
    [c0.toNat, c1.toNat, c2.toNat] = encN ch.val.toNat := by
  subst h
  have hl := ds_lead c0 (by omega) (by omega)
  rw [lead_of3 _ r1 r2] at hl
  have hc1 := ds_cont S (decodeStep 12 0 c0).snd c1 hS (by omega)
  have hc2 := ds_cont 24 (decodeStep S (decodeStep 12 0 c0).snd c1).snd c2 (by decide) (by omega)
  have hv : (Char.ofNat (decodeStep 24 (decodeStep S (decodeStep 12 0 c0).snd c1).snd c2).snd.toNat).val.toNat =
      c2.toNat % 64 + 64 * (c1.toNat % 64 + 64 * (c0.toNat % 16)) := by
    rw [hc2, hc1, hl]
    exact char_val_ofNat _ (by omega)
  rw [hv, encN_3 _ (by omega) (by omega)]
  simp only [List.cons.injEq, and_true]
  omega

theorem leaf4 (S T : Nat) (hS : S ≠ 12) (hT : T ≠ 12) (c0 c1 c2 c3 : UInt8) (ch : Char)
    (r1 : 0xF0 ≤ c0.toNat) (r2 : c0.toNat ≤ 0xF4)
    (a1 : 128 ≤ c1.toNat) (a2 : c1.toNat < 192) (a3 : 128 ≤ c2.toNat) (a4 : c2.toNat < 192)
    (a5 : 128 ≤ c3.toNat) (a6 : c3.toNat < 192)
    (b1 : c0.toNat = 0xF0 → 144 ≤ c1.toNat) (b2 : c0.toNat = 0xF4 → c1.toNat < 144)
    (h : Char.ofNat (decodeStep 24 (decodeStep T (decodeStep S (decodeStep 12 0 c0).snd c1).snd c2).snd c3).snd.toNat = ch) :
    [c0.toNat, c1.toNat, c2.toNat, c3.toNat] = encN ch.val.toNat := by
  subst h
  have hl := ds_lead c0 (by omega) (by omega)
  rw [lead_of4 _ r1] at hl
  have hc1 := ds_cont S (decodeStep 12 0 c0).snd c1 hS (by omega)
  have hc2 := ds_cont T (decodeStep S (decodeStep 12 0 c0).snd c1).snd c2 hT (by omega)
  have hc3 := ds_cont 24 (decodeStep T (decodeStep S (decodeStep 12 0 c0).snd c1).snd c2).snd c3 (by decide) (by omega)
  have hv : (Char.ofNat (decodeStep 24 (decodeStep T (decodeStep S (decodeStep 12 0 c0).snd c1).snd c2).snd c3).snd.toNat).val.toNat =
      c3.toNat % 64 + 64 * (c2.toNat % 64 + 64 * (c1.toNat % 64 + 64 * (c0.toNat % 8))) := by
    rw [hc3, hc2, hc1, hl]
    exact char_val_ofNat _ (by omega)
  rw [hv, encN_4 _ (by omega)]
  simp only [List.cons.injEq, and_true]
  omega

theorem go_sound (bs : ByteArray) (k : Nat) (ch : Char) (m : Nat)
    (h : decode.go bs 0 k 12 0 0 = (some ch, m)) (hb0 : 128 ≤ bs[0]!.toNat) :
    (List.range m).map (fun i => bs[i]!.toNat) = encN ch.val.toNat := by
  rcases k with _ | k1
  · rw [go_zero] at h; simp at h
  rw [go_step] at h
  simp only [ds12, Nat.zero_add] at h
  rcases F12_cases bs[0]!.toNat hb0 with hF | ⟨hF, r1, r2⟩ | ⟨hF, r1⟩ | ⟨hF, r1⟩ | ⟨hF, r1, r2, r3⟩ | ⟨hF, r1⟩ | ⟨hF, r1, r2⟩ | ⟨hF, r1⟩
  · rw [hF] at h; simp at h
  all_goals (rw [hF] at h
             simp (config := {decide := true}) only [↓reduceIte] at h)
  -- S = 24
  · rcases k1 with _ | k2
    · simp [go_zero] at h
    rw [go_step] at h
    simp (config := {decide := true}) only [ds24, ds36, ds48, ds60, ds72, ds84, ds96, Fr, Nat.zero_add, Nat.reduceAdd, ↓reduceIte] at h
    split at h
    · rename_i hC
      simp at h
      obtain ⟨hch, hm⟩ := h
      subst hm
      exact leaf2 bs[0]! bs[1]! ch r1 r2 hC.1 hC.2 hch
    · simp at h
  -- S = 48
  · rcases k1 with _ | k2
    · simp [go_zero] at h
    rw [go_step] at h
    simp (config := {decide := true}) only [ds24, ds36, ds48, ds60, ds72, ds84, ds96, Fr, Nat.zero_add, Nat.reduceAdd, ↓reduceIte] at h
    split at h
    · rename_i hC
      rcases k2 with _ | k3
      · simp [go_zero] at h
      rw [go_step] at h
      simp (config := {decide := true}) only [ds24, ds36, Fr, Nat.zero_add, Nat.reduceAdd, ↓reduceIte] at h
      split at h
      · rename_i hC2
        simp at h
        obtain ⟨hch, hm⟩ := h
        subst hm
        exact leaf3 48 (by decide) bs[0]! bs[1]! bs[2]! ch (by omega) (by omega) (by omega) hC.2 hC2.1 hC2.2
          (fun _ => hC.1) (fun h0 => by omega) hch
      · simp at h
    · simp at h
  -- S = 60
  · rcases k1 with _ | k2
    · simp [go_zero] at h
    rw [go_step] at h
    simp (config := {decide := true}) only [ds24, ds36, ds48, ds60, ds72, ds84, ds96, Fr, Nat.zero_add, Nat.reduceAdd, ↓reduceIte] at h
    split at h
    · rename_i hC
      rcases k2 with _ | k3
      · simp [go_zero] at h
      rw [go_step] at h
      simp (config := {decide := true}) only [ds24, ds36, Fr, Nat.zero_add, Nat.reduceAdd, ↓reduceIte] at h
      split at h
      · rename_i hC2
        simp at h
        obtain ⟨hch, hm⟩ := h
        subst hm
        exact leaf3 60 (by decide) bs[0]! bs[1]! bs[2]! ch (by omega) (by omega) hC.1 (by omega) hC2.1 hC2.2
          (fun h0 => by omega) (fun _ => hC.2) hch
      · simp at h
    · simp at h
  -- S = 36
  · rcases k1 with _ | k2
    · simp [go_zero] at h
    rw [go_step] at h
    simp (config := {decide := true}) only [ds24, ds36, ds48, ds60, ds72, ds84, ds96, Fr, Nat.zero_add, Nat.reduceAdd, ↓reduceIte] at h
    split at h
    · rename_i hC
      rcases k2 with _ | k3
      · simp [go_zero] at h
      rw [go_step] at h
      simp (config := {decide := true}) only [ds24, ds36, Fr, Nat.zero_add, Nat.reduceAdd, ↓reduceIte] at h
      split at h
      · rename_i hC2
        simp at h
        obtain ⟨hch, hm⟩ := h
        subst hm
        exact leaf3 36 (by decide) bs[0]! bs[1]! bs[2]! ch (by omega) (by omega) hC.1 hC.2 hC2.1 hC2.2
          (fun h0 => by omega) (fun h0 => by omega) hch
      · simp at h
    · simp at h
  -- S = 72
  · rcases k1 with _ | k2
    · simp [go_zero] at h
    rw [go_step] at h
    simp (config := {decide := true}) only [ds24, ds36, ds48, ds60, ds72, ds84, ds96, Fr, Nat.zero_add, Nat.reduceAdd, ↓reduceIte] at h
    split at h
    · rename_i hC
      rcases k2 with _ | k3
      · simp [go_zero] at h
      rw [go_step] at h
      simp (config := {decide := true}) only [ds24, ds36, Fr, Nat.zero_add, Nat.reduceAdd, ↓reduceIte] at h
      split at h
      · rename_i hC2
        rcases k3 with _ | k4
        · simp [go_zero] at h
        rw [go_step] at h
        simp (config := {decide := true}) only [ds24, Fr, Nat.zero_add, Nat.reduceAdd, ↓reduceIte] at h
        split at h
        · rename_i hC3
          simp at h
          obtain ⟨hch, hm⟩ := h
          subst hm
          exact leaf4 72 36 (by decide) (by decide) bs[0]! bs[1]! bs[2]! bs[3]! ch (by omega) (by omega)
            (by omega) (by omega) hC2.1 hC2.2 hC3.1 hC3.2 (fun _ => hC.1) (fun h0 => by omega) hch
        · simp at h
      · simp at h
    · simp at h
  -- S = 84
  · rcases k1 with _ | k2
    · simp [go_zero] at h
    rw [go_step] at h
    simp (config := {decide := true}) only [ds24, ds36, ds48, ds60, ds72, ds84, ds96, Fr, Nat.zero_add, Nat.reduceAdd, ↓reduceIte] at h
    split at h
    · rename_i hC
      rcases k2 with _ | k3
      · simp [go_zero] at h
      rw [go_step] at h
      simp (config := {decide := true}) only [ds24, ds36, Fr, Nat.zero_add, Nat.reduceAdd, ↓reduceIte] at h
      split at h
      · rename_i hC2
        rcases k3 with _ | k4
        · simp [go_zero] at h
        rw [go_step] at h
        simp (config := {decide := true}) only [ds24, Fr, Nat.zero_add, Nat.reduceAdd, ↓reduceIte] at h
        split at h
        · rename_i hC3
          simp at h
          obtain ⟨hch, hm⟩ := h
          subst hm
          exact leaf4 84 36 (by decide) (by decide) bs[0]! bs[1]! bs[2]! bs[3]! ch (by omega) (by omega)
            (by omega) (by omega) hC2.1 hC2.2 hC3.1 hC3.2 (fun h0 => by omega) (fun h0 => by omega) hch
        · simp at h
      · simp at h
    · simp at h
  -- S = 96
  · rcases k1 with _ | k2
    · simp [go_zero] at h
    rw [go_step] at h
    simp (config := {decide := true}) only [ds24, ds36, ds48, ds60, ds72, ds84, ds96, Fr, Nat.zero_add, Nat.reduceAdd, ↓reduceIte] at h
    split at h
    · rename_i hC
      rcases k2 with _ | k3
      · simp [go_zero] at h
      rw [go_step] at h
      simp (config := {decide := true}) only [ds24, ds36, Fr, Nat.zero_add, Nat.reduceAdd, ↓reduceIte] at h
      split at h
      · rename_i hC2
        rcases k3 with _ | k4
        · simp [go_zero] at h
        rw [go_step] at h
        simp (config := {decide := true}) only [ds24, Fr, Nat.zero_add, Nat.reduceAdd, ↓reduceIte] at h
        split at h
        · rename_i hC3
          simp at h
          obtain ⟨hch, hm⟩ := h
          subst hm
          exact leaf4 96 36 (by decide) (by decide) bs[0]! bs[1]! bs[2]! bs[3]! ch (by omega) (by omega)
            (by omega) (by omega) hC2.1 hC2.2 hC3.1 hC3.2 (fun h0 => by omega) (fun _ => hC.2) hch
        · simp at h
      · simp at h
    · simp at h

theorem bytes_range (bs : ByteArray) :
    (List.range bs.size).map (fun i => bs[i]!.toNat) = bs.data.toList.map UInt8.toNat := by
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, Array.length_toList]; rfl
  · intro i h1 h2
    have hi : i < bs.size := by simpa using h1
    simp only [List.getElem_map, List.getElem_range, Array.getElem_toList]
    rw [getElem!_pos bs i hi]
    rfl

theorem decode_sound (bs : ByteArray) (ch : Char) (n : Nat) (h : decode bs = (some ch, n))
    (hs : bs.size = ch.utf8Size) : bs.data.toList = String.utf8EncodeChar ch := by
  have hlen : (encN ch.val.toNat).length = ch.utf8Size := by
    rw [← encode_map, List.length_map, String.length_utf8EncodeChar]
  have hpos : 0 < bs.size := by
    rcases Nat.eq_zero_or_pos bs.size with h0 | h0
    · unfold decode at h
      simp [h0] at h
    · exact h0
  have key : bs.data.toList.map UInt8.toNat = encN ch.val.toNat := by
    rw [← bytes_range]
    by_cases hb : bs[0]! ≤ 127
    · rw [decode_ascii bs hpos hb] at h
      have h1 := (Prod.mk.inj h).1
      have hb' : bs[0]!.toNat ≤ 127 := by simpa [UInt8.le_iff_toNat_le] using hb
      have hch : ch = Char.ofUInt8 bs[0]! := (Option.some.inj h1).symm
      have hv : ch.val.toNat = bs[0]!.toNat := by subst hch; simp [Char.ofUInt8]
      rw [hv, encN_1 _ hb'] at hlen ⊢
      have hsz : bs.size = 1 := by simpa using hs.trans hlen.symm
      simp [hsz, List.range_succ]
    · rw [decode_eq_go bs hpos hb] at h
      have hb' : 128 ≤ bs[0]!.toNat := by
        have : ¬ bs[0]!.toNat ≤ 127 := by simpa [UInt8.le_iff_toNat_le] using hb
        omega
      have := go_sound bs bs.size ch n h hb'
      have hn : n = bs.size := by
        have := congrArg List.length this
        simp only [List.length_map, List.length_range] at this
        omega
      subst hn
      exact this
  apply (List.map_inj_right (fun a b h => UInt8.toNat_inj.mp h)).mp
  rw [key, encode_map]

end Dec


/-! ### The singleton alternations -/

theorem mapM_some {α β : Type} (g : α → Option β) : ∀ (l : List α) (cs : List β), l.mapM g = some cs →
    (∀ x ∈ l, ∃ c ∈ cs, g x = some c) ∧ (∀ c ∈ cs, ∃ x ∈ l, g x = some c) := by
  intro l
  induction l with
  | nil =>
    intro cs h
    simp only [List.mapM_nil, pure] at h
    cases h
    simp
  | cons a l ih =>
    intro cs h
    rw [List.mapM_cons] at h
    simp only [bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨c, hc, cs', hcs, rfl⟩ := h
    obtain ⟨h1, h2⟩ := ih cs' hcs
    refine ⟨fun x hx => ?_, fun c' hc' => ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨c, List.mem_cons_self .., hc⟩
      · obtain ⟨c', hc', e⟩ := h1 x hx
        exact ⟨c', List.mem_cons_of_mem _ hc', e⟩
    · rcases List.mem_cons.mp hc' with rfl | hc'
      · exact ⟨a, List.mem_cons_self .., hc⟩
      · obtain ⟨x, hx, e⟩ := h2 c' hc'
        exact ⟨x, List.mem_cons_of_mem _ hx, e⟩

theorem array_mapM_some {α β : Type} (g : α → Option β) (xs : Array α) (cs : Array β) (h : xs.mapM g = some cs) :
    (∀ x ∈ xs.toList, ∃ c ∈ cs.toList, g x = some c) ∧ (∀ c ∈ cs.toList, ∃ x ∈ xs.toList, g x = some c) := by
  rw [Array.mapM_eq_mapM_toList] at h
  simp only [Functor.map, Option.map_eq_some_iff] at h
  obtain ⟨cl, hcl, rfl⟩ := h
  have := mapM_some g xs.toList cl hcl
  simpa using this

/-- `singletonChars`' per-member function, without the `do` plumbing. -/
def elemChar (hir : Hir) : Option Char :=
  match hir.kind with
  | .literal ⟨bytes⟩ =>
    match Bstr.Utf8.decode bytes with
    | (some ch, _) => if (bytes.size != ch.utf8Size) = true then none else some ch
    | _ => none
  | _ => none

theorem singletonChars_eq (hirs : Array Hir) : singletonChars hirs = hirs.mapM elemChar := rfl

theorem elemChar_some {x : Hir} {c : Char} (hx : elemChar x = some c) :
    ∃ bytes p, x = ⟨.literal ⟨bytes⟩, p⟩ ∧ bytes.data.toList = String.utf8EncodeChar c := by
  obtain ⟨k, p⟩ := x
  unfold elemChar at hx
  simp only at hx
  split at hx
  · rename_i _ bytes
    split at hx
    · rename_i ch n hd
      split at hx
      · cases hx
      · rename_i hsz
        simp only [Option.some.injEq] at hx
        subst hx
        have hsz' : bytes.size = ch.utf8Size := by simpa using hsz
        exact ⟨bytes, p, rfl, Dec.decode_sound bytes ch n hd hsz'⟩
    · cases hx
  · cases hx

theorem singletonChars_spec (hirs : Array Hir) (chars : Array Char) (h : singletonChars hirs = some chars)
    (lm : LookMatcher) (hay : ByteArray) (hs s e : Nat) :
    (∃ x ∈ hirs.toList, Matches lm hay hs x s e) ↔
      ∃ c ∈ chars.toList, BytesAt hay s (String.utf8EncodeChar c) ∧ e = s + (String.utf8EncodeChar c).length := by
  rw [singletonChars_eq] at h
  obtain ⟨h1, h2⟩ := array_mapM_some _ _ _ h
  constructor
  · rintro ⟨x, hx, hm⟩
    obtain ⟨c, hc, hxc⟩ := h1 x hx
    obtain ⟨bytes, p, rfl, hb⟩ := elemChar_some hxc
    rw [matches_literal_iff] at hm
    obtain ⟨hm1, rfl⟩ := hm
    have hsz : bytes.size = (String.utf8EncodeChar c).length := by
      rw [← hb, Array.length_toList]; rfl
    refine ⟨c, hc, ?_, by rw [hsz]⟩
    simpa [hb] using hm1
  · rintro ⟨c, hc, hb, he⟩
    obtain ⟨x, hx, hxc⟩ := h2 c hc
    obtain ⟨bytes, p, rfl, hb'⟩ := elemChar_some hxc
    refine ⟨_, hx, ?_⟩
    rw [matches_literal_iff]
    have hsz : bytes.size = (String.utf8EncodeChar c).length := by
      rw [← hb', Array.length_toList]; rfl
    exact ⟨by rw [hb']; exact hb, by rw [hsz]; exact he⟩

/-- `singletonBytes`' per-member function, without the `do` plumbing. -/
def elemByte (hir : Hir) : Option UInt8 :=
  match hir.kind with
  | .literal ⟨bytes⟩ => if (bytes.size != 1) = true then none else some bytes[0]!
  | _ => none

theorem singletonBytes_eq (hirs : Array Hir) : singletonBytes hirs = hirs.mapM elemByte := rfl

theorem elemByte_some {x : Hir} {b : UInt8} (hx : elemByte x = some b) :
    ∃ bytes p, x = ⟨.literal ⟨bytes⟩, p⟩ ∧ bytes.data.toList = [b] := by
  obtain ⟨k, p⟩ := x
  unfold elemByte at hx
  simp only at hx
  split at hx
  · rename_i _ bytes
    split at hx
    · cases hx
    · rename_i hsz
      simp only [Option.some.injEq] at hx
      subst hx
      have hsz' : bytes.size = 1 := by simpa using hsz
      refine ⟨bytes, p, rfl, ?_⟩
      obtain ⟨⟨l⟩⟩ := bytes
      have : l.length = 1 := hsz'
      rcases l with _ | ⟨a, _ | ⟨a', l⟩⟩ <;> simp at this ⊢
      rfl
  · cases hx

theorem singletonBytes_spec (hirs : Array Hir) (bs : Array UInt8) (h : singletonBytes hirs = some bs)
    (lm : LookMatcher) (hay : ByteArray) (hs s e : Nat) :
    (∃ x ∈ hirs.toList, Matches lm hay hs x s e) ↔ ∃ b ∈ bs.toList, BytesAt hay s [b] ∧ e = s + 1 := by
  rw [singletonBytes_eq] at h
  obtain ⟨h1, h2⟩ := array_mapM_some _ _ _ h
  constructor
  · rintro ⟨x, hx, hm⟩
    obtain ⟨c, hc, hxc⟩ := h1 x hx
    obtain ⟨bytes, p, rfl, hb⟩ := elemByte_some hxc
    rw [matches_literal_iff] at hm
    obtain ⟨hm1, rfl⟩ := hm
    have hsz : bytes.size = 1 := by
      have := congrArg List.length hb
      rw [Array.length_toList] at this
      exact this
    refine ⟨c, hc, ?_, by rw [hsz]⟩
    simpa [hb] using hm1
  · rintro ⟨c, hc, hb, he⟩
    obtain ⟨x, hx, hxc⟩ := h2 c hc
    obtain ⟨bytes, p, rfl, hb'⟩ := elemByte_some hxc
    refine ⟨_, hx, ?_⟩
    rw [matches_literal_iff]
    have hsz : bytes.size = 1 := by
      have := congrArg List.length hb'
      rw [Array.length_toList] at this
      exact this
    exact ⟨by rw [hb']; exact hb, by rw [hsz]; exact he⟩

theorem has_singletons_U (chars : Array Char) (c : Char) :
    ClassUnicode.Has (ClassUnicode.new (chars.map fun ch => ⟨ch, ch⟩)) c ↔ c ∈ chars.toList := by
  have hv : ValidU (chars.map fun ch => (⟨ch, ch⟩ : ClassUnicodeRange)) := by
    intro r hr
    simp only [Array.toList_map, List.mem_map] at hr
    obtain ⟨ch, -, rfl⟩ := hr
    exact Char.le_refl _
  show MemU (IntervalSet.new (chars.map fun ch => (⟨ch, ch⟩ : ClassUnicodeRange))).ranges c ↔ _
  rw [memU_new _ hv]
  constructor
  · rintro ⟨r, hr, h1, h2⟩
    simp only [Array.toList_map, List.mem_map] at hr
    obtain ⟨ch, hch, rfl⟩ := hr
    have : c = ch := Char.le_antisymm h2 h1
    rw [this]; exact hch
  · intro hc
    exact ⟨⟨c, c⟩, by simp only [Array.toList_map, List.mem_map]; exact ⟨c, hc, rfl⟩, Char.le_refl _, Char.le_refl _⟩

theorem has_singletons_B (bs : Array UInt8) (c : UInt8) :
    ClassBytes.Has (ClassBytes.new (bs.map fun b => ⟨b, b⟩)) c ↔ c ∈ bs.toList := by
  have hv : ValidB (bs.map fun b => (⟨b, b⟩ : ClassBytesRange)) := by
    intro r hr
    simp only [Array.toList_map, List.mem_map] at hr
    obtain ⟨b, -, rfl⟩ := hr
    exact UInt8.le_refl _
  show MemB (IntervalSet.new (bs.map fun b => (⟨b, b⟩ : ClassBytesRange))).ranges c ↔ _
  rw [memB_new _ hv]
  constructor
  · rintro ⟨r, hr, h1, h2⟩
    simp only [Array.toList_map, List.mem_map] at hr
    obtain ⟨b, hb, rfl⟩ := hr
    have : c = b := UInt8.le_antisymm h2 h1
    rw [this]; exact hb
  · intro hc
    exact ⟨⟨c, c⟩, by simp only [Array.toList_map, List.mem_map]; exact ⟨c, hc, rfl⟩, UInt8.le_refl _, UInt8.le_refl _⟩

theorem singletonChars_class (hirs : Array Hir) (chars : Array Char) (h : singletonChars hirs = some chars) :
    (Hir.class (.unicode (.new (chars.map fun ch => ⟨ch, ch⟩)))).WF ∧
    ∀ (lm : LookMatcher) (hay : ByteArray) (hs s e : Nat),
      Matches lm hay hs (Hir.class (.unicode (.new (chars.map fun ch => ⟨ch, ch⟩)))) s e ↔
        ∃ x ∈ hirs.toList, Matches lm hay hs x s e := by
  have hv : ValidU (chars.map fun ch => (⟨ch, ch⟩ : ClassUnicodeRange)) := by
    intro r hr
    simp only [Array.toList_map, List.mem_map] at hr
    obtain ⟨ch, -, rfl⟩ := hr
    exact Char.le_refl _
  have hc : Class.Canon (.unicode (.new (chars.map fun ch => ⟨ch, ch⟩))) := canonU_new _ hv
  obtain ⟨hw, hm⟩ := class_spec _ hc
  refine ⟨hw, fun lm hay hs s e => ?_⟩
  rw [hm lm hay hs s e, matches_classUnicode_iff, singletonChars_spec hirs chars h lm hay hs s e]
  constructor
  · rintro ⟨c, hb, hh, he⟩
    exact ⟨c, (has_singletons_U chars c).mp hh, hb, he⟩
  · rintro ⟨c, hcm, hb, he⟩
    exact ⟨c, hb, (has_singletons_U chars c).mpr hcm, he⟩

theorem singletonBytes_class (hirs : Array Hir) (bs : Array UInt8) (h : singletonBytes hirs = some bs) :
    (Hir.class (.bytes (.new (bs.map fun b => ⟨b, b⟩)))).WF ∧
    ∀ (lm : LookMatcher) (hay : ByteArray) (hs s e : Nat),
      Matches lm hay hs (Hir.class (.bytes (.new (bs.map fun b => ⟨b, b⟩)))) s e ↔
        ∃ x ∈ hirs.toList, Matches lm hay hs x s e := by
  have hv : ValidB (bs.map fun b => (⟨b, b⟩ : ClassBytesRange)) := by
    intro r hr
    simp only [Array.toList_map, List.mem_map] at hr
    obtain ⟨b, -, rfl⟩ := hr
    exact UInt8.le_refl _
  have hc : Class.Canon (.bytes (.new (bs.map fun b => ⟨b, b⟩))) := canonB_new _ hv
  obtain ⟨hw, hm⟩ := class_spec _ hc
  refine ⟨hw, fun lm hay hs s e => ?_⟩
  rw [hm lm hay hs s e, matches_classBytes_iff, singletonBytes_spec hirs bs h lm hay hs s e]
  constructor
  · rintro ⟨c, hb, hh, he⟩
    exact ⟨c, (has_singletons_B bs c).mp hh, hb, he⟩
  · rintro ⟨c, hcm, hb, he⟩
    exact ⟨c, hb, (has_singletons_B bs c).mpr hcm, he⟩


/-! ### `classChars` and `classBytes` -/

theorem enc_ascii (c : Char) (h : c.toNat ≤ 127) : String.utf8EncodeChar c = [c.toNat.toUInt8] := by
  apply (List.map_inj_right (fun a b h => UInt8.toNat_inj.mp h)).mp
  have := encode_map c
  have hc : c.toNat = c.val.toNat := rfl
  rw [this, hc, encN_1 _ (by omega)]
  simp
  omega

theorem getElem!_mem {α : Type} [Inhabited α] (rs : Array α) (i : Nat) (h : i < rs.size) : rs[i]! ∈ rs.toList := by
  rw [getElem!_pos rs i h]
  exact Array.mem_toList_iff.mpr (Array.getElem_mem h)

theorem mono_end {α : Type} [Inhabited α] (rs : Array α) (en st : α → Nat)
    (hv : ∀ r ∈ rs.toList, st r ≤ en r) (hs : ∀ k, k + 1 < rs.size → en rs[k]! < st rs[k + 1]!) :
    ∀ r ∈ rs.toList, en r ≤ en rs[rs.size - 1]! := by
  intro r hr
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
  have hi' : i < rs.size := by simpa using hi
  have hg : rs.toList[i] = rs[i]! := by
    rw [getElem!_pos rs i hi']; rfl
  have key : ∀ d, i + d < rs.size → en rs[i]! ≤ en rs[i + d]! := by
    intro d
    induction d with
    | zero => intro _; exact Nat.le_refl _
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      have h2 := hs (i + d) (by omega)
      have h4 := hv _ (getElem!_mem rs (i + d + 1) (by omega))
      rw [← Nat.add_assoc]
      omega
  have := key (rs.size - 1 - i) (by omega)
  rw [show i + (rs.size - 1 - i) = rs.size - 1 by omega] at this
  rw [hg]
  exact this

/-- A canonical byte class whose last range ends in ASCII has only ASCII members. -/
theorem ascii_B (rs : Array ClassBytesRange) (hc : CanonB rs) (h : (rs.back?.all (·.end ≤ 0x7F)) = true) :
    ∀ r ∈ rs.toList, r.end.toNat ≤ 127 := by
  intro r hr
  have hm := mono_end rs (fun r => r.end.toNat) (fun r => r.start.toNat)
    (fun r hr => UInt8.le_iff_toNat_le.mp (hc.1 r hr)) (fun k hk => by have := hc.2 k hk; omega) r hr
  have hne : rs.size ≠ 0 := by
    intro h0
    have : rs.toList = [] := List.eq_nil_of_length_eq_zero (by rw [Array.length_toList]; exact h0)
    rw [this] at hr; cases hr
  rw [Array.back?_eq_getElem?, getElem?_pos rs (rs.size - 1) (by omega), Option.all_some] at h
  have h2 : rs[rs.size - 1].end ≤ 0x7F := by simpa using h
  have h3 := UInt8.le_iff_toNat_le.mp h2
  have h4 : rs[rs.size - 1]! = rs[rs.size - 1] := getElem!_pos rs _ (by omega)
  rw [h4] at hm
  have : (0x7F : UInt8).toNat = 127 := rfl
  omega

theorem ascii_U (rs : Array ClassUnicodeRange) (hc : CanonU rs) (h : (rs.back?.all (·.end.val ≤ 0x7F)) = true) :
    ∀ r ∈ rs.toList, r.end.toNat ≤ 127 := by
  intro r hr
  have hm := mono_end rs (fun r => r.end.toNat) (fun r => r.start.toNat)
    (fun r hr => (char_le_iff _ _).mp (hc.1 r hr)) (fun k hk => by have := hc.2 k hk; omega) r hr
  have hne : rs.size ≠ 0 := by
    intro h0
    have : rs.toList = [] := List.eq_nil_of_length_eq_zero (by rw [Array.length_toList]; exact h0)
    rw [this] at hr; cases hr
  rw [Array.back?_eq_getElem?, getElem?_pos rs (rs.size - 1) (by omega), Option.all_some] at h
  have h2 : rs[rs.size - 1].end.val ≤ 0x7F := by simpa using h
  have h3 := UInt32.le_iff_toNat_le.mp h2
  have h4 : rs[rs.size - 1]! = rs[rs.size - 1] := getElem!_pos rs _ (by omega)
  rw [h4] at hm
  have : (0x7F : UInt32).toNat = 127 := rfl
  have h5 : rs[rs.size - 1].end.toNat = rs[rs.size - 1].end.val.toNat := rfl
  omega


theorem char_ascii_ofNat (n : Nat) (h : n ≤ 127) : (Char.ofNat n).toNat = n :=
  char_toNat_ofNat n (Or.inl (by omega))

theorem toUInt8_toNat' (c : Char) : c.toUInt8.toNat = c.toNat % 256 := UInt32.toNat_toUInt8 c.val

/-- A Unicode class and a byte class with the same ASCII members match the same bytes. -/
theorem matches_link (u : ClassUnicode) (cls2 : ClassBytes) (hu : ∀ c, u.Has c → c.toNat ≤ 127)
    (hb : ∀ b, cls2.Has b → b.toNat ≤ 127)
    (hl : ∀ (c : Char) (b : UInt8), c.toNat = b.toNat → c.toNat ≤ 127 → (u.Has c ↔ cls2.Has b))
    (lm : LookMatcher) (hay : ByteArray) (hs s e : Nat) (p p' : Properties) :
    Matches lm hay hs ⟨.class (.unicode u), p⟩ s e ↔ Matches lm hay hs ⟨.class (.bytes cls2), p'⟩ s e := by
  rw [matches_classUnicode_iff, matches_classBytes_iff]
  constructor
  · rintro ⟨c, hbytes, hh, he⟩
    have h127 := hu c hh
    rw [enc_ascii c h127] at hbytes he
    refine ⟨c.toNat.toUInt8, hbytes, ?_, by simpa using he⟩
    have : (c.toNat.toUInt8).toNat = c.toNat := by simp; omega
    exact (hl c _ this.symm h127).mp hh
  · rintro ⟨b, hbytes, hh, he⟩
    have h127 := hb b hh
    have hc : (Char.ofNat b.toNat).toNat = b.toNat := char_ascii_ofNat _ h127
    have hbb : b.toNat.toUInt8 = b := by simp
    refine ⟨Char.ofNat b.toNat, ?_, (hl _ b hc (by omega)).mpr hh, ?_⟩
    · rw [enc_ascii _ (by omega), hc, hbb]; exact hbytes
    · rw [enc_ascii _ (by omega)]; simpa using he

theorem toUnicodeClass_spec (cls2 : ClassBytes) (hc : CanonB cls2.ranges) (u : ClassUnicode)
    (h : cls2.toUnicodeClass = some u) :
    CanonU u.ranges ∧ (∀ c, u.Has c → c.toNat ≤ 127) ∧ (∀ b, cls2.Has b → b.toNat ≤ 127) ∧
    (∀ (c : Char) (b : UInt8), c.toNat = b.toNat → c.toNat ≤ 127 → (u.Has c ↔ cls2.Has b)) := by
  unfold ClassBytes.toUnicodeClass at h
  split at h
  · cases h
  · rename_i hn
    have hasc : (cls2.ranges.back?.all (·.end ≤ 0x7F)) = true := by
      simpa [ClassBytes.isAscii] using hn
    have h127 := ascii_B cls2.ranges hc hasc
    simp only [Option.some.injEq] at h
    subst h
    have hv : ValidU (cls2.ranges.map fun r => (⟨Char.ofNat r.start.toNat, Char.ofNat r.end.toNat⟩ : ClassUnicodeRange)) := by
      intro r hr
      simp only [Array.toList_map, List.mem_map] at hr
      obtain ⟨r0, hr0, rfl⟩ := hr
      have h1 := UInt8.le_iff_toNat_le.mp (hc.1 r0 hr0)
      have h2 := h127 r0 hr0
      show Char.ofNat r0.start.toNat ≤ Char.ofNat r0.end.toNat
      rw [char_le_iff, char_ascii_ofNat _ (by omega), char_ascii_ofNat _ h2]
      exact h1
    have hhas : ∀ c, ClassUnicode.Has (ClassUnicode.new (cls2.ranges.map fun r =>
        (⟨Char.ofNat r.start.toNat, Char.ofNat r.end.toNat⟩ : ClassUnicodeRange))) c ↔
        ∃ r ∈ cls2.ranges.toList, r.start.toNat ≤ c.toNat ∧ c.toNat ≤ r.end.toNat := by
      intro c
      show MemU (IntervalSet.new (cls2.ranges.map fun r =>
        (⟨Char.ofNat r.start.toNat, Char.ofNat r.end.toNat⟩ : ClassUnicodeRange))).ranges c ↔ _
      rw [memU_new _ hv]
      constructor
      · rintro ⟨r', hr', h1, h2⟩
        simp only [Array.toList_map, List.mem_map] at hr'
        obtain ⟨r0, hr0, rfl⟩ := hr'
        have h3 := h127 r0 hr0
        have h4 := UInt8.le_iff_toNat_le.mp (hc.1 r0 hr0)
        rw [char_le_iff, char_ascii_ofNat _ (by omega)] at h1
        rw [char_le_iff, char_ascii_ofNat _ h3] at h2
        exact ⟨r0, hr0, h1, h2⟩
      · rintro ⟨r0, hr0, h1, h2⟩
        have h3 := h127 r0 hr0
        have h4 := UInt8.le_iff_toNat_le.mp (hc.1 r0 hr0)
        refine ⟨_, by simp only [Array.toList_map, List.mem_map]; exact ⟨r0, hr0, rfl⟩, ?_, ?_⟩
        · show Char.ofNat r0.start.toNat ≤ c
          rw [char_le_iff, char_ascii_ofNat _ (by omega)]; exact h1
        · show c ≤ Char.ofNat r0.end.toNat
          rw [char_le_iff, char_ascii_ofNat _ h3]; exact h2
    have hhasB : ∀ b : UInt8, cls2.Has b ↔ ∃ r ∈ cls2.ranges.toList, r.start.toNat ≤ b.toNat ∧ b.toNat ≤ r.end.toNat := by
      intro b
      constructor
      · rintro ⟨r, hr, h1, h2⟩
        exact ⟨r, hr, UInt8.le_iff_toNat_le.mp h1, UInt8.le_iff_toNat_le.mp h2⟩
      · rintro ⟨r, hr, h1, h2⟩
        exact ⟨r, hr, UInt8.le_iff_toNat_le.mpr h1, UInt8.le_iff_toNat_le.mpr h2⟩
    refine ⟨canonU_new _ hv, ?_, ?_, ?_⟩
    · intro c hh
      obtain ⟨r, hr, -, h2⟩ := (hhas c).mp hh
      have := h127 r hr
      omega
    · intro b hh
      obtain ⟨r, hr, -, h2⟩ := (hhasB b).mp hh
      have := h127 r hr
      omega
    · intro c b hcb _
      rw [hhas, hhasB, hcb]

theorem toByteClass_spec (u : ClassUnicode) (hc : CanonU u.ranges) (cls2 : ClassBytes)
    (h : u.toByteClass = some cls2) :
    CanonB cls2.ranges ∧ (∀ c, u.Has c → c.toNat ≤ 127) ∧ (∀ b, cls2.Has b → b.toNat ≤ 127) ∧
    (∀ (c : Char) (b : UInt8), c.toNat = b.toNat → c.toNat ≤ 127 → (u.Has c ↔ cls2.Has b)) := by
  unfold ClassUnicode.toByteClass at h
  split at h
  · cases h
  · rename_i hn
    have hasc : (u.ranges.back?.all (·.end.val ≤ 0x7F)) = true := by
      simpa [ClassUnicode.isAscii] using hn
    have h127 := ascii_U u.ranges hc hasc
    simp only [Option.some.injEq] at h
    subst h
    have hv : ValidB (u.ranges.map fun r => (⟨r.start.toUInt8, r.end.toUInt8⟩ : ClassBytesRange)) := by
      intro r hr
      simp only [Array.toList_map, List.mem_map] at hr
      obtain ⟨r0, hr0, rfl⟩ := hr
      have h1 := (char_le_iff _ _).mp (hc.1 r0 hr0)
      have h2 := h127 r0 hr0
      show r0.start.toUInt8 ≤ r0.end.toUInt8
      rw [UInt8.le_iff_toNat_le, toUInt8_toNat', toUInt8_toNat']
      omega
    have hhas : ∀ b : UInt8, ClassBytes.Has ⟨IntervalSet.new (u.ranges.map fun r =>
        (⟨r.start.toUInt8, r.end.toUInt8⟩ : ClassBytesRange))⟩ b ↔
        ∃ r ∈ u.ranges.toList, r.start.toNat ≤ b.toNat ∧ b.toNat ≤ r.end.toNat := by
      intro b
      show MemB (IntervalSet.new (u.ranges.map fun r =>
        (⟨r.start.toUInt8, r.end.toUInt8⟩ : ClassBytesRange))).ranges b ↔ _
      rw [memB_new _ hv]
      constructor
      · rintro ⟨r', hr', h1, h2⟩
        simp only [Array.toList_map, List.mem_map] at hr'
        obtain ⟨r0, hr0, rfl⟩ := hr'
        have h3 := h127 r0 hr0
        have h4 := (char_le_iff _ _).mp (hc.1 r0 hr0)
        have h1' := UInt8.le_iff_toNat_le.mp h1
        have h2' := UInt8.le_iff_toNat_le.mp h2
        simp only [toUInt8_toNat'] at h1' h2'
        exact ⟨r0, hr0, by omega, by omega⟩
      · rintro ⟨r0, hr0, h1, h2⟩
        have h3 := h127 r0 hr0
        have h4 := (char_le_iff _ _).mp (hc.1 r0 hr0)
        refine ⟨_, by simp only [Array.toList_map, List.mem_map]; exact ⟨r0, hr0, rfl⟩, ?_, ?_⟩
        · show r0.start.toUInt8 ≤ b
          rw [UInt8.le_iff_toNat_le, toUInt8_toNat']; omega
        · show b ≤ r0.end.toUInt8
          rw [UInt8.le_iff_toNat_le, toUInt8_toNat']; omega
    have hhasU : ∀ c : Char, u.Has c ↔ ∃ r ∈ u.ranges.toList, r.start.toNat ≤ c.toNat ∧ c.toNat ≤ r.end.toNat := by
      intro c
      constructor
      · rintro ⟨r, hr, h1, h2⟩
        exact ⟨r, hr, (char_le_iff _ _).mp h1, (char_le_iff _ _).mp h2⟩
      · rintro ⟨r, hr, h1, h2⟩
        exact ⟨r, hr, (char_le_iff _ _).mpr h1, (char_le_iff _ _).mpr h2⟩
    refine ⟨canonB_new _ hv, ?_, ?_, ?_⟩
    · intro c hh
      obtain ⟨r, hr, -, h2⟩ := (hhasU c).mp hh
      have := h127 r hr
      omega
    · intro b hh
      obtain ⟨r, hr, -, h2⟩ := (hhas b).mp hh
      have := h127 r hr
      omega
    · intro c b hcb _
      rw [hhasU, hhas, hcb]


theorem forIn_option {α β : Type} (f : α → β → Option (ForInStep β)) (Rel : List α → β → β → Prop)
    (hnil : ∀ b, Rel [] b b)
    (hyield : ∀ x xs b b' r, f x b = some (ForInStep.yield b') → Rel xs b' r → Rel (x :: xs) b r)
    (hdone : ∀ x xs b b', f x b = some (ForInStep.done b') → Rel (x :: xs) b b') :
    ∀ (l : List α) (b r : β), forIn (m := Option) l b f = some r → Rel l b r := by
  intro l
  induction l with
  | nil =>
    intro b r h
    simp only [List.forIn_nil, pure, Option.some.injEq] at h
    subst h
    exact hnil b
  | cons x xs ih =>
    intro b r h
    rw [List.forIn_cons] at h
    cases hfx : f x b with
    | none => rw [hfx] at h; simp [bind] at h
    | some st =>
      rw [hfx] at h
      cases st with
      | done b' =>
        simp only [bind, pure, Option.bind_some, Option.some.injEq] at h
        subst h
        exact hdone x xs b b' hfx
      | yield b' =>
        simp only [bind, Option.bind_some] at h
        exact hyield x xs b b' r hfx (ih b' r h)

def AccU (seen : List Hir) (c : ClassUnicode) : Prop :=
  CanonU c.ranges ∧ ∀ (lm : LookMatcher) (hay : ByteArray) (hs s e : Nat),
    Matches lm hay hs ⟨.class (.unicode c), Properties.empty⟩ s e ↔ ∃ x ∈ seen, Matches lm hay hs x s e

theorem accU_union {seen : List Hir} {c : ClassUnicode} (hI : AccU seen c) (d : ClassUnicode)
    (hd : CanonU d.ranges) (x : Hir)
    (hx : ∀ (lm : LookMatcher) (hay : ByteArray) (hs s e : Nat),
      Matches lm hay hs ⟨.class (.unicode d), Properties.empty⟩ s e ↔ Matches lm hay hs x s e) :
    AccU (seen ++ [x]) (c.union d) := by
  refine ⟨canonU_union c.set d.set hI.1 hd, fun lm hay hs s e => ?_⟩
  have hhas : ∀ ch, (c.union d).Has ch ↔ c.Has ch ∨ d.Has ch := fun ch =>
    memU_union c.set d.set hI.1.1 hd.1 ch
  rw [matches_classUnicode_iff]
  have h1 := hI.2 lm hay hs s e
  have h2 := hx lm hay hs s e
  rw [matches_classUnicode_iff] at h1 h2
  constructor
  · rintro ⟨ch, hb, hh, he⟩
    rcases (hhas ch).mp hh with hh | hh
    · obtain ⟨y, hy, hm⟩ := h1.mp ⟨ch, hb, hh, he⟩
      exact ⟨y, List.mem_append_left _ hy, hm⟩
    · exact ⟨x, List.mem_append_right _ (List.mem_singleton_self x), h2.mp ⟨ch, hb, hh, he⟩⟩
  · rintro ⟨y, hy, hm⟩
    rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨ch, hb, hh, he⟩ := h1.mpr ⟨y, hy, hm⟩
      exact ⟨ch, hb, (hhas ch).mpr (Or.inl hh), he⟩
    · rw [List.mem_singleton.mp hy] at hm
      obtain ⟨ch, hb, hh, he⟩ := h2.mpr hm
      exact ⟨ch, hb, (hhas ch).mpr (Or.inr hh), he⟩

theorem classChars_spec (hirs : Array Hir) (hwf : ∀ x ∈ hirs.toList, x.WF) (cls : Class)
    (h : classChars hirs = some cls) :
    Class.Canon cls ∧ ∀ (lm : LookMatcher) (hay : ByteArray) (hs s e : Nat),
      Matches lm hay hs ⟨.class cls, Properties.empty⟩ s e ↔ ∃ x ∈ hirs.toList, Matches lm hay hs x s e := by
  unfold classChars at h
  simp only [bind, pure, ← Array.forIn_toList] at h
  obtain ⟨c, hc, hcls⟩ := Option.bind_eq_some_iff.mp h
  cases hcls
  have key := forIn_option _ (fun l b r => ∀ seen, (∀ x ∈ l, x.WF) → AccU seen b → AccU (seen ++ l) r)
    (fun b seen _ hI => by simpa using hI)
    (fun x xs b b' r hf hr seen hw hI => by
      obtain ⟨k, p⟩ := x
      have hxw := hw _ (List.mem_cons_self ..)
      have hrest : ∀ y ∈ xs, y.WF := fun y hy => hw y (List.mem_cons_of_mem _ hy)
      simp only at hf
      have hb' : AccU (seen ++ [⟨k, p⟩]) b' := by
        split at hf
        · rename_i _ cls2
          simp only [Option.some.injEq, ForInStep.yield.injEq] at hf
          subst hf
          cases hxw with
          | classUnicode _ hcan =>
            exact accU_union hI cls2 hcan _ (fun lm hay hs s e => by
              rw [matches_classUnicode_iff, matches_classUnicode_iff])
        · rename_i _ cls2
          cases hu : cls2.toUnicodeClass with
          | none => rw [hu] at hf; simp [bind] at hf
          | some u =>
            rw [hu] at hf
            simp only [Option.bind_some, Option.some.injEq, ForInStep.yield.injEq] at hf
            subst hf
            cases hxw with
            | classBytes _ hcan =>
              obtain ⟨hcu, hu1, hu2, hu3⟩ := toUnicodeClass_spec cls2 hcan u hu
              exact accU_union hI u hcu _ (fun lm hay hs s e =>
                matches_link u cls2 hu1 hu2 hu3 lm hay hs s e _ _)
        · simp [failure] at hf
      have := hr (seen ++ [⟨k, p⟩]) hrest hb'
      simpa using this)
    (fun x xs b b' hd => by
      obtain ⟨k, p⟩ := x
      simp only at hd
      split at hd
      · simp at hd
      · rename_i _ cls2
        cases hu : cls2.toUnicodeClass <;> simp_all [bind]
      · simp [failure] at hd)
    hirs.toList (ClassUnicode.new #[]) c hc
  have h0 : AccU [] (ClassUnicode.new #[]) := by
    refine ⟨canonU_new #[] (by intro r hr; simp at hr), fun lm hay hs s e => ?_⟩
    rw [matches_classUnicode_iff]
    constructor
    · rintro ⟨ch, -, hh, -⟩
      have : MemU (IntervalSet.new (#[] : Array ClassUnicodeRange)).ranges ch := hh
      rw [memU_new _ (by intro r hr; simp at hr)] at this
      obtain ⟨r, hr, -⟩ := this
      simp at hr
    · rintro ⟨y, hy, -⟩; cases hy
  have := key [] hwf h0
  rw [List.nil_append] at this
  exact this


def AccB (seen : List Hir) (c : ClassBytes) : Prop :=
  CanonB c.ranges ∧ ∀ (lm : LookMatcher) (hay : ByteArray) (hs s e : Nat),
    Matches lm hay hs ⟨.class (.bytes c), Properties.empty⟩ s e ↔ ∃ x ∈ seen, Matches lm hay hs x s e

theorem accB_union {seen : List Hir} {c : ClassBytes} (hI : AccB seen c) (d : ClassBytes)
    (hd : CanonB d.ranges) (x : Hir)
    (hx : ∀ (lm : LookMatcher) (hay : ByteArray) (hs s e : Nat),
      Matches lm hay hs ⟨.class (.bytes d), Properties.empty⟩ s e ↔ Matches lm hay hs x s e) :
    AccB (seen ++ [x]) (c.union d) := by
  refine ⟨canonB_union c.set d.set hI.1 hd, fun lm hay hs s e => ?_⟩
  have hhas : ∀ b, (c.union d).Has b ↔ c.Has b ∨ d.Has b := fun b =>
    memB_union c.set d.set hI.1.1 hd.1 b
  rw [matches_classBytes_iff]
  have h1 := hI.2 lm hay hs s e
  have h2 := hx lm hay hs s e
  rw [matches_classBytes_iff] at h1 h2
  constructor
  · rintro ⟨b, hb, hh, he⟩
    rcases (hhas b).mp hh with hh | hh
    · obtain ⟨y, hy, hm⟩ := h1.mp ⟨b, hb, hh, he⟩
      exact ⟨y, List.mem_append_left _ hy, hm⟩
    · exact ⟨x, List.mem_append_right _ (List.mem_singleton_self x), h2.mp ⟨b, hb, hh, he⟩⟩
  · rintro ⟨y, hy, hm⟩
    rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨b, hb, hh, he⟩ := h1.mpr ⟨y, hy, hm⟩
      exact ⟨b, hb, (hhas b).mpr (Or.inl hh), he⟩
    · rw [List.mem_singleton.mp hy] at hm
      obtain ⟨b, hb, hh, he⟩ := h2.mpr hm
      exact ⟨b, hb, (hhas b).mpr (Or.inr hh), he⟩

theorem classBytes_spec (hirs : Array Hir) (hwf : ∀ x ∈ hirs.toList, x.WF) (cls : Class)
    (h : classBytes hirs = some cls) :
    Class.Canon cls ∧ ∀ (lm : LookMatcher) (hay : ByteArray) (hs s e : Nat),
      Matches lm hay hs ⟨.class cls, Properties.empty⟩ s e ↔ ∃ x ∈ hirs.toList, Matches lm hay hs x s e := by
  unfold classBytes at h
  simp only [bind, pure, ← Array.forIn_toList] at h
  obtain ⟨c, hc, hcls⟩ := Option.bind_eq_some_iff.mp h
  cases hcls
  have key := forIn_option _ (fun l b r => ∀ seen, (∀ x ∈ l, x.WF) → AccB seen b → AccB (seen ++ l) r)
    (fun b seen _ hI => by simpa using hI)
    (fun x xs b b' r hf hr seen hw hI => by
      obtain ⟨k, p⟩ := x
      have hxw := hw _ (List.mem_cons_self ..)
      have hrest : ∀ y ∈ xs, y.WF := fun y hy => hw y (List.mem_cons_of_mem _ hy)
      simp only at hf
      have hb' : AccB (seen ++ [⟨k, p⟩]) b' := by
        split at hf
        · rename_i _ cls2
          cases hu : cls2.toByteClass with
          | none => rw [hu] at hf; simp [bind] at hf
          | some u =>
            rw [hu] at hf
            simp only [Option.bind_some, Option.some.injEq, ForInStep.yield.injEq] at hf
            subst hf
            cases hxw with
            | classUnicode _ hcan =>
              obtain ⟨hcu, hu1, hu2, hu3⟩ := toByteClass_spec cls2 hcan u hu
              exact accB_union hI u hcu _ (fun lm hay hs s e =>
                (matches_link cls2 u hu1 hu2 hu3 lm hay hs s e _ _).symm)
        · rename_i _ cls2
          simp only [Option.some.injEq, ForInStep.yield.injEq] at hf
          subst hf
          cases hxw with
          | classBytes _ hcan =>
            exact accB_union hI cls2 hcan _ (fun lm hay hs s e => by
              rw [matches_classBytes_iff, matches_classBytes_iff])
        · simp [failure] at hf
      have := hr (seen ++ [⟨k, p⟩]) hrest hb'
      simpa using this)
    (fun x xs b b' hd => by
      obtain ⟨k, p⟩ := x
      simp only at hd
      split at hd
      · rename_i _ cls2
        cases hu : cls2.toByteClass <;> simp_all [bind]
      · simp at hd
      · simp [failure] at hd)
    hirs.toList (ClassBytes.new #[]) c hc
  have h0 : AccB [] (ClassBytes.new #[]) := by
    refine ⟨canonB_new #[] (by intro r hr; simp at hr), fun lm hay hs s e => ?_⟩
    rw [matches_classBytes_iff]
    constructor
    · rintro ⟨b, -, hh, -⟩
      have : MemB (IntervalSet.new (#[] : Array ClassBytesRange)).ranges b := hh
      rw [memB_new _ (by intro r hr; simp at hr)] at this
      obtain ⟨r, hr, -⟩ := this
      simp at hr
    · rintro ⟨y, hy, -⟩; cases hy
  have := key [] hwf h0
  rw [List.nil_append] at this
  exact this


/-! ### `liftCommonPrefixGo` -/

theorem loop_inv {β : Type} (f : Unit → β → Option (ForInStep β)) (I : β → Prop) (μ : β → Nat)
    (hy : ∀ b b', I b → f () b = some (ForInStep.yield b') → I b' ∧ μ b' < μ b)
    (hd : ∀ b b', I b → f () b = some (ForInStep.done b') → I b') :
    ∀ (n : Nat) (b r : β), μ b = n → I b → forIn (m := Option) Lean.Loop.mk b f = some r → I r := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro b r hn hI h
    simp only [ForIn.forIn] at h
    rw [Lean.Loop.forIn_eq_of_monadTail] at h
    cases hfb : f () b with
    | none => rw [hfb] at h; simp [bind] at h
    | some st =>
      rw [hfb] at h
      cases st with
      | done b' =>
        simp only [bind, pure, Option.bind_some, Option.some.injEq] at h
        subst h
        exact hd b b' hI hfb
      | yield b' =>
        simp only [bind, Option.bind_some] at h
        obtain ⟨h1, h2⟩ := hy b b' hI hfb
        exact ih (μ b') (by omega) b' r rfl h1 (by simpa [ForIn.forIn] using h)

theorem lift_loop_inner (first xs : Array Hir) (len c : Nat)
    (hc : forIn (m := Option) Lean.Loop.mk 0 (fun (_ : Unit) (s1 : Nat) =>
        if (decide (s1 < len) && decide (s1 < xs.size) && Hir.eqb first[s1]! xs[s1]!) = true then
          some (ForInStep.yield (s1 + 1)) else some (ForInStep.done s1)) = some c) :
    c ≤ len ∧ c ≤ xs.size ∧ ∀ j, j < c → Hir.eqb first[j]! xs[j]! = true := by
  refine loop_inv _ (fun c => c ≤ len ∧ c ≤ xs.size ∧ ∀ j, j < c → Hir.eqb first[j]! xs[j]! = true)
    (fun c => len - c) ?_ ?_ (len - 0) 0 c rfl ⟨by omega, by omega, fun j hj => by omega⟩ hc
  · intro b b' hI hf
    split at hf
    · rename_i hcond
      simp only [Option.some.injEq, ForInStep.yield.injEq] at hf
      subst hf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨⟨h1, h2⟩, h3⟩ := hcond
      refine ⟨⟨by omega, by omega, fun j hj => ?_⟩, by omega⟩
      by_cases hjb : j < b
      · exact hI.2.2 j hjb
      · have : j = b := by omega
        subst this; exact h3
    · simp at hf
  · intro b b' hI hf
    split at hf
    · simp at hf
    · simp only [Option.some.injEq, ForInStep.done.injEq] at hf
      subst hf
      exact hI


theorem toSubarray_toList_one (hirs : Array Hir) : (hirs.toSubarray 1).toList = hirs.toList.drop 1 := by
  simp only [Subarray.toList_eq, Array.start_toSubarray, Array.stop_toSubarray, Array.array_toSubarray]
  simp only [Nat.min_self, Array.toList_extract, List.extract_eq_take_drop]
  rcases Nat.eq_zero_or_pos hirs.size with h | h
  · have : hirs.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
    simp [this]
  · rw [Nat.min_eq_left (by omega)]
    exact List.take_of_length_le (by simp)

def LInv (first : Array Hir) (seen : List Hir) (len : Nat) : Prop :=
  len ≤ first.size ∧ ∀ h ∈ seen, ∃ xs p, h = ⟨.concat xs, p⟩ ∧ len ≤ xs.size ∧
    ∀ j, j < len → Hir.eqb first[j]! xs[j]! = true

theorem lift_deconstruct (fuel : Nat) (hirs : Array Hir) (r : Hir)
    (h : liftCommonPrefixGo (fuel + 1) hirs = some r) :
    ∃ first p0 len, hirs[0]! = ⟨.concat first, p0⟩ ∧ 1 < hirs.size ∧ first.isEmpty = false ∧
      LInv first (hirs.toList.drop 1) len ∧
      ∃ G : Hir → Hir, (∀ xs p, G ⟨.concat xs, p⟩ = concat (xs.extract len)) ∧
        r = concat ((first.extract 0 len).push (alternationGo fuel (hirs.map G))) := by
  rw [liftCommonPrefixGo.eq_1] at h
  simp (config := {iota := false}) only [bind, pure, failure, Option.bind_none] at h
  split at h
  · cases h
  rename_i hsz
  obtain ⟨k0, p0, hk0⟩ : ∃ k0 p0, hirs[0]! = ⟨k0, p0⟩ := by
    cases h0 : hirs[0]! with
    | mk k0 p0 => exact ⟨k0, p0, rfl⟩
  rw [hk0] at h
  simp only at h
  split at h
  · rename_i _ first
    split at h
    · cases h
    · rename_i hne
      obtain ⟨len, hlen, hr⟩ := Option.bind_eq_some_iff.mp h
      rw [Subarray.forIn_eq_forIn_toList, toSubarray_toList_one] at hlen
      have key := forIn_option _ (fun l b r => ∀ seen, LInv first seen b → LInv first (seen ++ l) r)
        (fun b seen hI => by simpa using hI)
        (fun x xs b b' r hf hr seen hI => by
          obtain ⟨k, p⟩ := x
          have hb' : LInv first (seen ++ [⟨k, p⟩]) b' := by
            split at hf
            · rename_i xs' hk
              have hk' : k = HirKind.concat xs' := hk
              subst hk'
              obtain ⟨c, hc, hf2⟩ := Option.bind_eq_some_iff.mp hf
              split at hf2
              · simp at hf2
              · simp only [Option.some.injEq, ForInStep.yield.injEq] at hf2
                subst hf2
                obtain ⟨hc1, hc2, hc3⟩ := lift_loop_inner first xs' b c hc
                refine ⟨by have := hI.1; omega, fun h' hh' => ?_⟩
                rcases List.mem_append.mp hh' with hh' | hh'
                · obtain ⟨xs2, p2, rfl, h1, h2⟩ := hI.2 h' hh'
                  exact ⟨xs2, p2, rfl, by omega, fun j hj => h2 j (by omega)⟩
                · rw [List.mem_singleton.mp hh']
                  exact ⟨xs', p, rfl, hc2, hc3⟩
            · simp at hf
          have := hr (seen ++ [⟨k, p⟩]) hb'
          simpa using this)
        (fun x xs b b' hd => by
          obtain ⟨k, p⟩ := x
          split at hd
          · obtain ⟨c, hc, hf2⟩ := Option.bind_eq_some_iff.mp hd
            split at hf2 <;> simp at hf2
          · simp at hd)
        _ _ _ hlen
      have hI := key [] ⟨Nat.le_refl _, fun h' hh' => by cases hh'⟩
      rw [List.nil_append] at hI
      simp only [Option.some.injEq] at hr
      exact ⟨first, p0, len, hk0, by omega, by simpa using hne, hI, _, fun xs p => rfl, hr.symm⟩
  · cases h


theorem extract_toList_drop (xs : Array Hir) (len : Nat) : (xs.extract len).toList = xs.toList.drop len := by
  simp only [Array.toList_extract, List.extract_eq_take_drop]
  exact List.take_of_length_le (by simp)

theorem extract_toList_take (xs : Array Hir) (len : Nat) (h : len ≤ xs.size) :
    (xs.extract 0 len).toList = xs.toList.take len := by
  simp only [Array.toList_extract, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero]

theorem seq_congr : ∀ (A B : List Hir), A.length = B.length →
    (∀ j (hA : j < A.length) (hB : j < B.length), ∀ (lm : LookMatcher) (hay : ByteArray) (hs s e : Nat),
      Matches lm hay hs A[j] s e ↔ Matches lm hay hs B[j] s e) → SeqEq A B := by
  intro A
  induction A with
  | nil =>
    intro B hl _
    have : B = [] := (List.length_eq_zero_iff.mp hl.symm)
    subst this; exact SeqEq.refl _
  | cons a A ih =>
    intro B hl hp
    rcases B with _ | ⟨b, B⟩
    · simp at hl
    · have h0 := hp 0 (by simp) (by simp)
      have h1 : SeqEq A B := ih B (by simpa using hl) (fun j hA hB => hp (j + 1) (by simpa using hA) (by simpa using hB))
      intro lm hay hs s e
      rw [seq_cons_iff, seq_cons_iff]
      constructor
      · rintro ⟨m, h2, h3⟩
        exact ⟨m, (h0 lm hay hs s m).mp h2, (h1 lm hay hs m e).mp h3⟩
      · rintro ⟨m, h2, h3⟩
        exact ⟨m, (h0 lm hay hs s m).mpr h2, (h1 lm hay hs m e).mpr h3⟩

theorem concat_elem_spec (xs : Array Hir) (p : Properties) (hw : (⟨.concat xs, p⟩ : Hir).WF) (len : Nat) :
    (concat (xs.extract len)).WF ∧
    (∀ (lm : LookMatcher) (hay : ByteArray) (hs m e : Nat),
      Matches lm hay hs (concat (xs.extract len)) m e ↔ MatchesSeq lm hay hs (xs.toList.drop len) m e) ∧
    (∀ (lm : LookMatcher) (hay : ByteArray) (hs s e : Nat),
      Matches lm hay hs ⟨.concat xs, p⟩ s e ↔
        ∃ m, MatchesSeq lm hay hs (xs.toList.take len) s m ∧ MatchesSeq lm hay hs (xs.toList.drop len) m e) := by
  cases hw with
  | concat _ hw =>
    have hw' : ∀ x ∈ (xs.extract len).toList, x.WF := by
      intro x hx
      rw [extract_toList_drop] at hx
      exact hw x (List.mem_of_mem_drop hx)
    obtain ⟨h1, h2⟩ := concat_spec (xs.extract len) hw'
    refine ⟨h1, fun lm hay hs m e => ?_, fun lm hay hs s e => ?_⟩
    · rw [h2 lm hay hs m e, extract_toList_drop]
    · rw [matches_concat_iff, ← seq_append_iff, List.take_append_drop]

theorem take_pointwise (first xs : Array Hir) (len : Nat) (h1 : len ≤ first.size) (h2 : len ≤ xs.size)
    (he : ∀ j, j < len → Hir.eqb first[j]! xs[j]! = true) :
    SeqEq (xs.toList.take len) (first.toList.take len) := by
  apply seq_congr
  · simp only [List.length_take, Array.length_toList]; omega
  · intro j hA hB lm hay hs s e
    have hj : j < len := by simp only [List.length_take, Array.length_toList] at hA; omega
    have hjx : j < xs.size := by omega
    have hjf : j < first.size := by omega
    have e1 : (xs.toList.take len)[j] = xs[j]! := by
      rw [List.getElem_take, Array.getElem_toList, getElem!_pos xs j hjx]
    have e2 : (first.toList.take len)[j] = first[j]! := by
      rw [List.getElem_take, Array.getElem_toList, getElem!_pos first j hjf]
    rw [e1, e2]
    exact (eqb_matches _ _ (he j hj) lm hay hs s e).symm

theorem lift_spec (fuel : Nat)
    (ih : ∀ subs : Array Hir, (∀ x ∈ subs.toList, x.WF) → (alternationGo fuel subs).WF ∧
      ∀ (lm : LookMatcher) (hay : ByteArray) (hs s e : Nat),
        Matches lm hay hs (alternationGo fuel subs) s e ↔ ∃ x ∈ subs.toList, Matches lm hay hs x s e)
    (hirs : Array Hir) (hwf : ∀ x ∈ hirs.toList, x.WF) (r : Hir)
    (h : liftCommonPrefixGo (fuel + 1) hirs = some r) :
    r.WF ∧ ∀ (lm : LookMatcher) (hay : ByteArray) (hs s e : Nat),
      Matches lm hay hs r s e ↔ ∃ x ∈ hirs.toList, Matches lm hay hs x s e := by
  obtain ⟨first, p0, len, hk0, hsz, hne, hI, G, hG, rfl⟩ := lift_deconstruct fuel hirs r h
  have hl : hirs.toList = (⟨.concat first, p0⟩ : Hir) :: hirs.toList.drop 1 := by
    have e := @List.getElem_cons_drop _ hirs.toList 0 (by simp; omega)
    have e2 : hirs.toList[0]'(by simp; omega) = hirs[0]! := by
      rw [getElem!_pos hirs 0 (by omega)]; rfl
    rw [e2, hk0] at e
    simpa using e.symm
  have hfirstw : (⟨.concat first, p0⟩ : Hir).WF := hwf _ (by rw [hl]; exact List.mem_cons_self ..)
  have hall : ∀ x ∈ hirs.toList, ∃ xs p, x = ⟨.concat xs, p⟩ ∧ len ≤ xs.size ∧
      SeqEq (xs.toList.take len) (first.toList.take len) := by
    intro x hx
    rw [hl] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨first, p0, rfl, hI.1, SeqEq.refl _⟩
    · obtain ⟨xs, p, rfl, h1, h2⟩ := hI.2 x hx
      exact ⟨xs, p, rfl, h1, take_pointwise first xs len hI.1 h1 h2⟩
  -- the suffix alternatives
  have hmapmem : ∀ y ∈ (hirs.map G).toList,
      ∃ x ∈ hirs.toList, ∃ xs p, x = ⟨.concat xs, p⟩ ∧ y = concat (xs.extract len) := by
    intro y hy
    simp only [Array.toList_map, List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨xs, p, rfl, -, -⟩ := hall x hx
    exact ⟨_, hx, xs, p, rfl, hG xs p⟩
  have hsufw : ∀ y ∈ (hirs.map G).toList, y.WF := by
    intro y hy
    obtain ⟨x, hx, xs, p, rfl, rfl⟩ := hmapmem y hy
    exact (concat_elem_spec xs p (hwf _ hx) len).1
  obtain ⟨halt_wf, halt_m⟩ := ih _ hsufw
  generalize hA : alternationGo fuel (hirs.map G) = alt at halt_wf halt_m ⊢
  have hfw : ∀ y ∈ ((first.extract 0 len).push alt).toList, y.WF := by
    intro y hy
    rw [Array.toList_push, List.mem_append, extract_toList_take first len hI.1] at hy
    rcases hy with hy | hy
    · cases hfirstw with
      | concat _ hw => exact hw y (List.mem_of_mem_take hy)
    · rw [List.mem_singleton.mp hy]; exact halt_wf
  obtain ⟨hw, hm⟩ := concat_spec _ hfw
  refine ⟨hw, fun lm hay hs s e => ?_⟩
  rw [hm lm hay hs s e, Array.toList_push, extract_toList_take first len hI.1, seq_append_iff]
  constructor
  · rintro ⟨m, h1, h2⟩
    rw [seq_single, halt_m lm hay hs m e] at h2
    obtain ⟨y, hy, hym⟩ := h2
    obtain ⟨x, hx, xs, p, rfl, rfl⟩ := hmapmem y hy
    obtain ⟨xs', p', hxx, hlen', hse⟩ := hall _ hx
    have hxx' : (⟨.concat xs, p⟩ : Hir) = ⟨.concat xs', p'⟩ := hxx
    obtain ⟨hk, hp⟩ := Hir.mk.inj hxx'
    have hkk := HirKind.concat.inj hk
    subst hkk
    refine ⟨_, hx, ?_⟩
    rw [(concat_elem_spec xs p (hwf _ hx) len).2.2 lm hay hs s e]
    refine ⟨m, (hse lm hay hs s m).mpr h1, ?_⟩
    rw [← (concat_elem_spec xs p (hwf _ hx) len).2.1 lm hay hs m e]
    exact hym
  · rintro ⟨x, hx, hxm⟩
    obtain ⟨xs, p, rfl, hlen', hse⟩ := hall x hx
    rw [(concat_elem_spec xs p (hwf _ hx) len).2.2 lm hay hs s e] at hxm
    obtain ⟨m, h1, h2⟩ := hxm
    refine ⟨m, (hse lm hay hs s m).mp h1, ?_⟩
    rw [seq_single, halt_m lm hay hs m e]
    refine ⟨concat (xs.extract len), ?_, ?_⟩
    · have : (⟨.concat xs, p⟩ : Hir) ∈ hirs.toList := hx
      rw [Array.toList_map, List.mem_map]
      exact ⟨_, hx, hG xs p⟩
    · rw [(concat_elem_spec xs p (hwf _ hx) len).2.1 lm hay hs m e]
      exact h2


/-! ### `alternationGo` -/

/-- The loop of `alternationGo` that flattens nested alternations, as the elaborator unfolds it. -/
def aStep (sub : Hir) (new : Array Hir) : ForInStep (Array Hir) :=
  match sub.kind with
  | .alternation subs2 => .yield (new ++ subs2)
  | _ => .yield (new.push sub)

/-- What `alternationGo` does after the flattening loop. -/
def aRest (fuel : Nat) (new : Array Hir) : Hir :=
  if (new.size == 0) = true then fail
  else if (new.size == 1) = true then new[0]!
  else
    match singletonChars new with
    | some singletons => «class» (.unicode (.new (singletons.map fun ch => ⟨ch, ch⟩)))
    | _ =>
      match singletonBytes new with
      | some singletons => «class» (.bytes (.new (singletons.map fun b => ⟨b, b⟩)))
      | _ =>
        match classChars new with
        | some cls => «class» cls
        | _ =>
          match classBytes new with
          | some cls => «class» cls
          | _ =>
            match liftCommonPrefixGo fuel new with
            | some hir => hir
            | _ => ⟨.alternation new, Properties.alternation new⟩

theorem alternationGo_eq (fuel : Nat) (subs : Array Hir) :
    alternationGo fuel subs = aRest fuel (forIn (m := Id) subs.toList #[] aStep) := by
  rw [alternationGo]
  simp (config := {iota := false}) only [Id.run, bind, pure, ← Array.forIn_toList]
  rfl

/-- The members match the same as `seen` does. -/
def AltEq (A B : List Hir) : Prop :=
  ∀ (lm : LookMatcher) (hay : ByteArray) (hs s e : Nat),
    (∃ x ∈ A, Matches lm hay hs x s e) ↔ ∃ x ∈ B, Matches lm hay hs x s e

theorem aStep_loop (l : List Hir) (hl : ∀ x ∈ l, x.WF) :
    ∀ (seen : List Hir) (acc : Array Hir), (∀ x ∈ acc.toList, x.WF) → AltEq acc.toList seen →
      (∀ x ∈ (forIn (m := Id) l acc aStep).toList, x.WF) ∧ AltEq (forIn (m := Id) l acc aStep).toList (seen ++ l) := by
  have := forIn_rel aStep (fun l b r => ∀ seen, (∀ x ∈ l, x.WF) → (∀ x ∈ b.toList, x.WF) → AltEq b.toList seen →
      (∀ x ∈ r.toList, x.WF) ∧ AltEq r.toList (seen ++ l))
    (fun b seen _ hb h => ⟨hb, by rw [List.append_nil]; exact h⟩)
    (fun x xs b b' r hf hr seen hw hb h => by
      obtain ⟨k, p⟩ := x
      have hxw := hw _ (List.mem_cons_self ..)
      have hrest : ∀ y ∈ xs, y.WF := fun y hy => hw y (List.mem_cons_of_mem _ hy)
      have key : (∀ y ∈ b'.toList, y.WF) ∧ AltEq b'.toList (seen ++ [⟨k, p⟩]) := by
        unfold aStep at hf
        split at hf
        · rename_i subs2 hk
          have hk' : k = HirKind.alternation subs2 := hk
          subst hk'
          cases hf
          cases hxw with
          | alternation _ hw2 =>
            refine ⟨fun y hy => ?_, fun lm hay hs s e => ?_⟩
            · rw [Array.toList_append, List.mem_append] at hy
              rcases hy with hy | hy
              · exact hb y hy
              · exact hw2 y hy
            · rw [Array.toList_append]
              constructor
              · rintro ⟨y, hy, hm⟩
                rcases List.mem_append.mp hy with hy | hy
                · obtain ⟨z, hz, hzm⟩ := (h lm hay hs s e).mp ⟨y, hy, hm⟩
                  exact ⟨z, List.mem_append_left _ hz, hzm⟩
                · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _),
                    matches_alternation_iff.mpr ⟨y, hy, hm⟩⟩
              · rintro ⟨z, hz, hzm⟩
                rcases List.mem_append.mp hz with hz | hz
                · obtain ⟨y, hy, hm⟩ := (h lm hay hs s e).mpr ⟨z, hz, hzm⟩
                  exact ⟨y, List.mem_append_left _ hy, hm⟩
                · rw [List.mem_singleton.mp hz] at hzm
                  obtain ⟨y, hy, hm⟩ := matches_alternation_iff.mp hzm
                  exact ⟨y, List.mem_append_right _ hy, hm⟩
        · cases hf
          refine ⟨fun y hy => ?_, fun lm hay hs s e => ?_⟩
          · rw [Array.toList_push, List.mem_append] at hy
            rcases hy with hy | hy
            · exact hb y hy
            · rw [List.mem_singleton.mp hy]; exact hxw
          · rw [Array.toList_push]
            constructor
            · rintro ⟨y, hy, hm⟩
              rcases List.mem_append.mp hy with hy | hy
              · obtain ⟨z, hz, hzm⟩ := (h lm hay hs s e).mp ⟨y, hy, hm⟩
                exact ⟨z, List.mem_append_left _ hz, hzm⟩
              · rw [List.mem_singleton.mp hy] at hm
                exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), hm⟩
            · rintro ⟨z, hz, hzm⟩
              rcases List.mem_append.mp hz with hz | hz
              · obtain ⟨y, hy, hm⟩ := (h lm hay hs s e).mpr ⟨z, hz, hzm⟩
                exact ⟨y, List.mem_append_left _ hy, hm⟩
              · rw [List.mem_singleton.mp hz] at hzm
                exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), hzm⟩
      have := hr (seen ++ [⟨k, p⟩]) hrest key.1 key.2
      simpa using this)
    (fun x xs b b' hd => by
      exfalso
      unfold aStep at hd
      split at hd <;> cases hd)
    l
  intro seen acc hb h
  exact this acc seen hl hb h


theorem matches_class_props (cls : Class) (p p' : Properties) (lm : LookMatcher) (hay : ByteArray)
    (hs s e : Nat) : Matches lm hay hs ⟨.class cls, p⟩ s e ↔ Matches lm hay hs ⟨.class cls, p'⟩ s e := by
  cases cls with
  | unicode u => rw [matches_classUnicode_iff, matches_classUnicode_iff]
  | bytes b => rw [matches_classBytes_iff, matches_classBytes_iff]

theorem lift_zero (hirs : Array Hir) : liftCommonPrefixGo 0 hirs = none := by
  rw [liftCommonPrefixGo]
  · rfl
  · intro f h; cases h

theorem aRest_spec (fuel : Nat) (new : Array Hir) (hw : ∀ x ∈ new.toList, x.WF)
    (hl : ∀ r, liftCommonPrefixGo fuel new = some r → r.WF ∧ ∀ (lm : LookMatcher) (hay : ByteArray) (hs s e : Nat),
      Matches lm hay hs r s e ↔ ∃ x ∈ new.toList, Matches lm hay hs x s e) :
    (aRest fuel new).WF ∧ ∀ (lm : LookMatcher) (hay : ByteArray) (hs s e : Nat),
      Matches lm hay hs (aRest fuel new) s e ↔ ∃ x ∈ new.toList, Matches lm hay hs x s e := by
  unfold aRest
  by_cases h0 : (new.size == 0) = true
  · simp only [h0, ite_true]
    have : new.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using h0)
    refine ⟨fail_wf, fun lm hay hs s e => ?_⟩
    rw [this]
    exact ⟨fun h => (fail_matches lm hay hs s e h).elim, fun ⟨x, hx, _⟩ => by cases hx⟩
  · simp only [h0, Bool.false_eq_true, ite_false]
    by_cases h1 : (new.size == 1) = true
    · simp only [h1, ite_true]
      have hsz : new.size = 1 := by simpa using h1
      obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp (by simpa using hsz : new.toList.length = 1)
      have hn : new[0]! = a := by
        rw [getElem!_pos new 0 (by omega)]
        have : new.toList[0]'(by simp [ha]) = a := by simp [ha]
        exact this
      rw [hn]
      refine ⟨hw a (by rw [ha]; exact List.mem_singleton_self a), fun lm hay hs s e => ?_⟩
      rw [ha]
      exact ⟨fun h => ⟨a, List.mem_singleton_self a, h⟩, fun ⟨x, hx, hm⟩ => by
        rw [List.mem_singleton.mp hx] at hm; exact hm⟩
    · simp only [h1, Bool.false_eq_true, ite_false]
      rcases hc : singletonChars new with _ | chars
      · rcases hb : singletonBytes new with _ | bs
        · rcases hcc : classChars new with _ | cls
          · rcases hcb : classBytes new with _ | cls
            · rcases hlf : liftCommonPrefixGo fuel new with _ | r
              · exact ⟨.alternation new hw, fun lm hay hs s e => matches_alternation_iff⟩
              · exact hl r hlf
            · obtain ⟨hcan, hm⟩ := classBytes_spec new hw cls hcb
              obtain ⟨hwf, hcm⟩ := class_spec cls hcan
              refine ⟨hwf, fun lm hay hs s e => ?_⟩
              rw [hcm lm hay hs s e, matches_class_props _ _ Properties.empty, hm lm hay hs s e]
          · obtain ⟨hcan, hm⟩ := classChars_spec new hw cls hcc
            obtain ⟨hwf, hcm⟩ := class_spec cls hcan
            refine ⟨hwf, fun lm hay hs s e => ?_⟩
            rw [hcm lm hay hs s e, matches_class_props _ _ Properties.empty, hm lm hay hs s e]
        · exact singletonBytes_class new bs hb
      · exact singletonChars_class new chars hc

theorem alternationGo_spec : ∀ (fuel : Nat) (subs : Array Hir), (∀ x ∈ subs.toList, x.WF) →
    (alternationGo fuel subs).WF ∧ ∀ (lm : LookMatcher) (hay : ByteArray) (hs s e : Nat),
      Matches lm hay hs (alternationGo fuel subs) s e ↔ ∃ x ∈ subs.toList, Matches lm hay hs x s e := by
  intro fuel
  induction fuel with
  | zero =>
    intro subs hwf
    rw [alternationGo_eq]
    obtain ⟨hw, he⟩ := aStep_loop subs.toList hwf [] #[] (by intro x hx; simp at hx)
      (fun lm hay hs s e => by simp)
    refine (aRest_spec 0 _ hw (fun r hr => by rw [lift_zero] at hr; cases hr)).imp id
      (fun h lm hay hs s e => (h lm hay hs s e).trans (by simpa using he lm hay hs s e))
  | succ f ih =>
    intro subs hwf
    rw [alternationGo_eq]
    obtain ⟨hw, he⟩ := aStep_loop subs.toList hwf [] #[] (by intro x hx; simp at hx)
      (fun lm hay hs s e => by simp)
    refine (aRest_spec (f + 1) _ hw (fun r hr => lift_spec f ih _ hw r hr)).imp id
      (fun h lm hay hs s e => (h lm hay hs s e).trans (by simpa using he lm hay hs s e))

theorem alternation_spec (subs : Array Hir) (hwf : ∀ x ∈ subs.toList, x.WF) :
    (Hir.alternation subs).WF ∧ ∀ (lm : LookMatcher) (hay : ByteArray) (hs s e : Nat),
      Matches lm hay hs (Hir.alternation subs) s e ↔ ∃ x ∈ subs.toList, Matches lm hay hs x s e := by
  exact alternationGo_spec _ subs hwf


/-- info: 'Leangrep.RegexSyntax.Hir.alternation_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms alternation_spec

end Leangrep.RegexSyntax.Hir
