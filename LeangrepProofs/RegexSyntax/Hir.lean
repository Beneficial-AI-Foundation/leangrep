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

end Leangrep.RegexSyntax.Hir
