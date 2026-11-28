import Leangrep.RegexSyntax
import Leangrep.RegexAutomata.Util.Look
import LeangrepProofs.RegexSyntax.Hir.Interval
import LeangrepProofs.RegexSyntax.Utf8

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

-- PRIMARY_SPEC (spec): the runnable form decides the semantics.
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

-- PRIMARY_SPEC (A5): what the properties of a well-formed HIR say holds of each of its matches.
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

end Leangrep.RegexSyntax.Hir
