import Leangrep.Globset
import LeangrepProofs.Basic

/-!
# Proofs about `Leangrep/Globset/Glob.lean` (PLAN.md P13.17)

What a glob's tokens mean, written twice: as a program, `matchesB` (the runnable form: suite `glob`
runs the same text against Rust's recorded answers and against each glob's regex), and as an
inductive, `Matches`, which the proofs use. Main theorems, in plain words:

* `matchesB_iff`: the program and the inductive agree, for every token list without an alternation.
* `matches_literals_iff`: a run of literal tokens matches exactly its own bytes (case-sensitive).
* `literal_spec`: a glob that `Glob.literal` calls a literal matches exactly that path.

Not proved here: that the regex `tokensToRegex` builds, run by the regex engine, decides `Matches`.
That link is tested (suite `glob`, `scripts/difftest.sh`), as DECISIONS.md A-25 says.
-/

namespace Leangrep.Globset

-- BEGIN matchesB (PLAN.md P13.17: the same text in LeangrepProofs/Globset/Glob.lean and Tests/Glob.lean)
/-- ASCII case folding, as `(?i)` does in a `(?-u)` regex. -/
def foldByte (ci : Bool) (b : UInt8) : UInt8 := if ci && 65 ≤ b && b ≤ 90 then b + 32 else b

/-- The byte members of a class, as the `(?-u)` regex reads the escaped text: a bound that is not
ASCII contributes its UTF-8 bytes one by one, and a range runs from the last byte of its start to
the first byte of its end. -/
def classItems (ranges : Array (Char × Char)) : List (UInt8 × UInt8) :=
  ranges.toList.flatMap fun (s, e) =>
    let bs := String.utf8EncodeChar s
    if s == e then bs.map fun b => (b, b)
    else
      let be := String.utf8EncodeChar e
      (bs.dropLast.map fun b => (b, b)) ++ [(bs.getLast!, be.head!)] ++ (be.tail.map fun b => (b, b))

/-- Is the byte in the class? With `ci`, a letter is in if either of its cases is. -/
def classHasB (ci negated : Bool) (ranges : Array (Char × Char)) (x : UInt8) : Bool :=
  let items := classItems ranges
  let inSet := fun (y : UInt8) => items.any fun it => it.1 ≤ y && y ≤ it.2
  let up := 65 ≤ x && x ≤ 90
  let lo := 97 ≤ x && x ≤ 122
  (inSet x || (ci && ((up && inSet (x + 32)) || (lo && inSet (x - 32))))) != negated

/-- Do the tokens match exactly these bytes? One branch per token, every split tried. Token lists
with an alternation are outside this program (it answers `false`). -/
def matchesB (o : GlobOptions) : List Token → List UInt8 → Bool
  | [], w => w.isEmpty
  | .literal c :: ts, w =>
    let u := String.utf8EncodeChar c
    u.length ≤ w.length && (w.take u.length).map (foldByte o.caseInsensitive) == u.map (foldByte o.caseInsensitive) &&
      matchesB o ts (w.drop u.length)
  | .any :: ts, w => match w with
    | b :: r => !(o.literalSeparator && b == 47) && matchesB o ts r
    | [] => false
  | .zeroOrMore :: ts, w => (List.range (w.length + 1)).any fun k =>
      !(o.literalSeparator && (w.take k).contains 47) && matchesB o ts (w.drop k)
  | .recursivePrefix :: ts, w => (List.range (w.length + 1)).any fun k =>
      (k == 0 || (w.take k).getLast? == some 47) && matchesB o ts (w.drop k)
  | .recursiveSuffix :: ts, w => match w with
    | b :: rest => b == 47 && (List.range (rest.length + 1)).any fun k => matchesB o ts (rest.drop k)
    | [] => false
  | .recursiveZeroOrMore :: ts, w => match w with
    | b :: rest => b == 47 && (matchesB o ts rest ||
        (List.range rest.length).any fun k => rest[k]? == some 47 && matchesB o ts (rest.drop (k + 1)))
    | [] => false
  | .class negated ranges :: ts, w => match w with
    | b :: r => classHasB o.caseInsensitive negated ranges b && matchesB o ts r
    | [] => false
  | .alternates _ :: _, _ => false

/-- The glob matches the path, as a program (the glob `**` alone matches everything). -/
def globMatchesB (g : Glob) (p : ByteArray) : Bool :=
  g.tokens == #[.recursivePrefix] || matchesB g.opts g.tokens.toList p.data.toList
-- END matchesB

mutual
/-- The token adds text to the regex (only an alternation can add none). -/
inductive Contributes (o : GlobOptions) : Token → Prop
  | literal (c : Char) : Contributes o (.literal c)
  | any : Contributes o .any
  | zeroOrMore : Contributes o .zeroOrMore
  | recursivePrefix : Contributes o .recursivePrefix
  | recursiveSuffix : Contributes o .recursiveSuffix
  | recursiveZeroOrMore : Contributes o .recursiveZeroOrMore
  | cls (negated : Bool) (ranges : Array (Char × Char)) : Contributes o (.class negated ranges)
  | altsEmptyOk (alts : Array (Array Token)) : o.emptyAlternates = true → 0 < alts.size → Contributes o (.alternates alts)
  | alts (alts : Array (Array Token)) (b : Array Token) : b ∈ alts.toList → Kept o b → Contributes o (.alternates alts)
/-- The branch of an alternation is kept (`tokens_to_regex` drops a branch whose regex is empty). -/
inductive Kept (o : GlobOptions) : Array Token → Prop
  | emptyOk (b : Array Token) : o.emptyAlternates = true → Kept o b
  | tok (b : Array Token) (t : Token) : t ∈ b.toList → Contributes o t → Kept o b
end

/-- The tokens match exactly these bytes. Independent of the regex: read off glob(7) and
globset's documentation, then run against Rust's recorded answers. -/
inductive Matches (o : GlobOptions) : List Token → List UInt8 → Prop
  | nil : Matches o [] []
  | literal (c : Char) (w r : List UInt8) (ts : List Token) :
      w.map (foldByte o.caseInsensitive) = (String.utf8EncodeChar c).map (foldByte o.caseInsensitive) →
      Matches o ts r → Matches o (.literal c :: ts) (w ++ r)
  | any (b : UInt8) (r : List UInt8) (ts : List Token) :
      (o.literalSeparator = true → b ≠ 47) → Matches o ts r → Matches o (.any :: ts) (b :: r)
  | zeroOrMore (w r : List UInt8) (ts : List Token) :
      (o.literalSeparator = true → (47 : UInt8) ∉ w) → Matches o ts r → Matches o (.zeroOrMore :: ts) (w ++ r)
  /-- `**/` at the start: nothing, or anything that ends in `/`. -/
  | recursivePrefix (w r : List UInt8) (ts : List Token) :
      (w = [] ∨ w.getLast? = some 47) → Matches o ts r → Matches o (.recursivePrefix :: ts) (w ++ r)
  /-- `/**` at the end: `/`, then anything. -/
  | recursiveSuffix (w r : List UInt8) (ts : List Token) :
      Matches o ts r → Matches o (.recursiveSuffix :: ts) (47 :: w ++ r)
  /-- `/**/` in the middle: `/`, or `/` anything `/`. -/
  | recursiveZeroOrMoreOne (r : List UInt8) (ts : List Token) :
      Matches o ts r → Matches o (.recursiveZeroOrMore :: ts) (47 :: r)
  | recursiveZeroOrMore (w r : List UInt8) (ts : List Token) :
      Matches o ts r → Matches o (.recursiveZeroOrMore :: ts) (47 :: w ++ 47 :: r)
  | cls (negated : Bool) (ranges : Array (Char × Char)) (b : UInt8) (r : List UInt8) (ts : List Token) :
      classHasB o.caseInsensitive negated ranges b = true → Matches o ts r → Matches o (.class negated ranges :: ts) (b :: r)
  | alts (alts : Array (Array Token)) (b : Array Token) (w : List UInt8) (ts : List Token) :
      b ∈ alts.toList → Kept o b → Matches o (b.toList ++ ts) w → Matches o (.alternates alts :: ts) w
  | altsNone (alts : Array (Array Token)) (w : List UInt8) (ts : List Token) :
      (∀ b, b ∈ alts.toList → ¬ Kept o b) → Matches o ts w → Matches o (.alternates alts :: ts) w

/-- The glob matches the path (the glob `**` alone matches everything). -/
def GlobMatches (g : Glob) (p : ByteArray) : Prop :=
  g.tokens = #[.recursivePrefix] ∨ Matches g.opts g.tokens.toList p.data.toList

/-- The bytes of a run of literal tokens; `none` if a token is not a literal. -/
def litBytes : List Token → Option (List UInt8)
  | [] => some []
  | .literal c :: ts => (litBytes ts).map (String.utf8EncodeChar c ++ ·)
  | _ :: _ => none

/-! ### Inversion lemmas: one per token at the head of the list -/

theorem matches_nil_iff (o : GlobOptions) (w : List UInt8) : Matches o [] w ↔ w = [] := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .nil

theorem matches_literal_cons_iff (o : GlobOptions) (c : Char) (ts : List Token) (v : List UInt8) :
    Matches o (.literal c :: ts) v ↔ ∃ w r, v = w ++ r ∧
      w.map (foldByte o.caseInsensitive) = (String.utf8EncodeChar c).map (foldByte o.caseInsensitive) ∧
      Matches o ts r := by
  constructor
  · intro h; cases h with
    | literal _ w r _ h1 h2 => exact ⟨w, r, rfl, h1, h2⟩
  · rintro ⟨w, r, rfl, h1, h2⟩; exact .literal c w r ts h1 h2

theorem matches_any_cons_iff (o : GlobOptions) (ts : List Token) (v : List UInt8) :
    Matches o (.any :: ts) v ↔ ∃ b r, v = b :: r ∧ (o.literalSeparator = true → b ≠ 47) ∧
      Matches o ts r := by
  constructor
  · intro h; cases h with
    | any b r _ h1 h2 => exact ⟨b, r, rfl, h1, h2⟩
  · rintro ⟨b, r, rfl, h1, h2⟩; exact .any b r ts h1 h2

theorem matches_zeroOrMore_cons_iff (o : GlobOptions) (ts : List Token) (v : List UInt8) :
    Matches o (.zeroOrMore :: ts) v ↔ ∃ w r, v = w ++ r ∧
      (o.literalSeparator = true → (47 : UInt8) ∉ w) ∧ Matches o ts r := by
  constructor
  · intro h; cases h with
    | zeroOrMore w r _ h1 h2 => exact ⟨w, r, rfl, h1, h2⟩
  · rintro ⟨w, r, rfl, h1, h2⟩; exact .zeroOrMore w r ts h1 h2

theorem matches_recursivePrefix_cons_iff (o : GlobOptions) (ts : List Token) (v : List UInt8) :
    Matches o (.recursivePrefix :: ts) v ↔ ∃ w r, v = w ++ r ∧
      (w = [] ∨ w.getLast? = some 47) ∧ Matches o ts r := by
  constructor
  · intro h; cases h with
    | recursivePrefix w r _ h1 h2 => exact ⟨w, r, rfl, h1, h2⟩
  · rintro ⟨w, r, rfl, h1, h2⟩; exact .recursivePrefix w r ts h1 h2

theorem matches_recursiveSuffix_cons_iff (o : GlobOptions) (ts : List Token) (v : List UInt8) :
    Matches o (.recursiveSuffix :: ts) v ↔ ∃ w r, v = 47 :: w ++ r ∧ Matches o ts r := by
  constructor
  · intro h; cases h with
    | recursiveSuffix w r _ h2 => exact ⟨w, r, rfl, h2⟩
  · rintro ⟨w, r, rfl, h2⟩; exact .recursiveSuffix w r ts h2

theorem matches_recursiveZeroOrMore_cons_iff (o : GlobOptions) (ts : List Token) (v : List UInt8) :
    Matches o (.recursiveZeroOrMore :: ts) v ↔
      (∃ r, v = 47 :: r ∧ Matches o ts r) ∨ ∃ w r, v = 47 :: w ++ 47 :: r ∧ Matches o ts r := by
  constructor
  · intro h; cases h with
    | recursiveZeroOrMoreOne r _ h2 => exact .inl ⟨r, rfl, h2⟩
    | recursiveZeroOrMore w r _ h2 => exact .inr ⟨w, r, rfl, h2⟩
  · rintro (⟨r, rfl, h2⟩ | ⟨w, r, rfl, h2⟩)
    · exact .recursiveZeroOrMoreOne r ts h2
    · exact .recursiveZeroOrMore w r ts h2

theorem matches_class_cons_iff (o : GlobOptions) (negated : Bool) (ranges : Array (Char × Char))
    (ts : List Token) (v : List UInt8) :
    Matches o (.class negated ranges :: ts) v ↔ ∃ b r, v = b :: r ∧
      classHasB o.caseInsensitive negated ranges b = true ∧ Matches o ts r := by
  constructor
  · intro h; cases h with
    | cls _ _ b r _ h1 h2 => exact ⟨b, r, rfl, h1, h2⟩
  · rintro ⟨b, r, rfl, h1, h2⟩; exact .cls negated ranges b r ts h1 h2

private theorem any_range_iff (n : Nat) (P : Nat → Bool) :
    (List.range n).any P = true ↔ ∃ k, k < n ∧ P k = true := by simp [List.any_eq_true]

private theorem notSep_iff (ls : Bool) (b : UInt8) :
    (!(ls && b == 47)) = true ↔ (ls = true → b ≠ 47) := by cases ls <;> simp

theorem matchesB_iff (o : GlobOptions) (ts : List Token) (h : ∀ t, t ∈ ts → ∀ alts, t ≠ .alternates alts)
    (w : List UInt8) : matchesB o ts w = true ↔ Matches o ts w := by 
  induction ts generalizing w with
  | nil => simp [matchesB, matches_nil_iff]
  | cons t ts ih =>
    have ih' : ∀ w, matchesB o ts w = true ↔ Matches o ts w :=
      fun w => ih (fun t' ht' => h t' (List.mem_cons_of_mem _ ht')) w
    cases t with
    | literal c =>
      rw [matches_literal_cons_iff]
      simp only [matchesB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, ih']
      constructor
      · rintro ⟨⟨_, h2⟩, h3⟩
        exact ⟨_, _, (List.take_append_drop _ w).symm, h2, h3⟩
      · rintro ⟨x, r, rfl, h1, h2⟩
        have hl : x.length = (String.utf8EncodeChar c).length := by
          simpa using congrArg List.length h1
        refine ⟨⟨by simp [hl], ?_⟩, ?_⟩
        · rw [← hl, List.take_left]; exact h1
        · rw [← hl, List.drop_left]; exact h2
    | any =>
      rw [matches_any_cons_iff]
      cases w with
      | nil => simp [matchesB]
      | cons b r =>
        simp only [matchesB, ih', Bool.and_eq_true, notSep_iff, List.cons.injEq]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨b, r, ⟨rfl, rfl⟩, h1, h2⟩
        · rintro ⟨b', r', ⟨rfl, rfl⟩, h1, h2⟩; exact ⟨h1, h2⟩
    | zeroOrMore =>
      rw [matches_zeroOrMore_cons_iff]
      simp only [matchesB, any_range_iff]
      constructor
      · rintro ⟨k, hk, h1⟩
        rw [Bool.and_eq_true] at h1
        obtain ⟨h1, h2⟩ := h1
        refine ⟨w.take k, w.drop k, (List.take_append_drop _ _).symm, ?_, (ih' _).mp h2⟩
        intro hls hmem
        have : (o.literalSeparator && (w.take k).contains 47) = true := by simp [hls, hmem]
        simp [hls] at h1
        exact h1 hmem
      · rintro ⟨x, r, rfl, h1, h2⟩
        refine ⟨x.length, by simp; omega, ?_⟩
        simp only [List.take_left, List.drop_left, Bool.and_eq_true]
        refine ⟨?_, (ih' _).mpr h2⟩
        cases hls : o.literalSeparator
        · simp
        · have := h1 hls; simp [this]
    | recursivePrefix =>
      rw [matches_recursivePrefix_cons_iff]
      simp only [matchesB, any_range_iff]
      constructor
      · rintro ⟨k, hk, h1⟩
        rw [Bool.and_eq_true] at h1
        obtain ⟨h1, h2⟩ := h1
        refine ⟨w.take k, w.drop k, (List.take_append_drop _ _).symm, ?_, (ih' _).mp h2⟩
        rw [Bool.or_eq_true] at h1
        rcases h1 with h1 | h1
        · left; simp at h1; simp [h1]
        · right; simpa using h1
      · rintro ⟨x, r, rfl, h1, h2⟩
        refine ⟨x.length, by simp; omega, ?_⟩
        simp only [List.take_left, List.drop_left, Bool.and_eq_true]
        refine ⟨?_, (ih' _).mpr h2⟩
        rcases h1 with rfl | h1
        · simp
        · simp [h1]
    | recursiveSuffix =>
      rw [matches_recursiveSuffix_cons_iff]
      cases w with
      | nil => simp [matchesB]
      | cons b rest =>
        simp only [matchesB, Bool.and_eq_true, beq_iff_eq, any_range_iff, ih']
        constructor
        · rintro ⟨rfl, k, hk, h1⟩
          exact ⟨rest.take k, rest.drop k, by simp, h1⟩
        · rintro ⟨x, r, h1, h2⟩
          simp only [List.cons_append, List.cons.injEq] at h1
          obtain ⟨rfl, rfl⟩ := h1
          exact ⟨rfl, x.length, by simp; omega, by simpa using h2⟩
    | recursiveZeroOrMore =>
      rw [matches_recursiveZeroOrMore_cons_iff]
      cases w with
      | nil => simp [matchesB]
      | cons b rest =>
        simp only [matchesB, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, any_range_iff, ih']
        constructor
        · rintro ⟨rfl, h1 | ⟨k, hk, h1⟩⟩
          · exact .inl ⟨rest, rfl, h1⟩
          · obtain ⟨h1, h2⟩ := h1
            refine .inr ⟨rest.take k, rest.drop (k + 1), ?_, h2⟩
            have hd : rest.drop k = 47 :: rest.drop (k + 1) := by
              rw [List.drop_eq_getElem_cons hk]
              simp [List.getElem?_eq_getElem hk] at h1
              simp [h1]
            have hr : rest = rest.take k ++ 47 :: rest.drop (k + 1) := by
              rw [← hd, List.take_append_drop]
            rw [List.cons_append]
            exact congrArg (47 :: ·) hr
        · rintro (⟨r, h1, h2⟩ | ⟨x, r, h1, h2⟩)
          · simp only [List.cons.injEq] at h1
            obtain ⟨rfl, rfl⟩ := h1
            exact ⟨rfl, .inl h2⟩
          · simp only [List.cons_append, List.cons.injEq] at h1
            obtain ⟨rfl, rfl⟩ := h1
            refine ⟨rfl, .inr ⟨x.length, by simp, ?_⟩⟩
            simp [h2]
    | «class» negated ranges =>
      rw [matches_class_cons_iff]
      cases w with
      | nil => simp [matchesB]
      | cons b r =>
        simp only [matchesB, ih', Bool.and_eq_true, List.cons.injEq]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨b, r, ⟨rfl, rfl⟩, h1, h2⟩
        · rintro ⟨b', r', ⟨rfl, rfl⟩, h1, h2⟩; exact ⟨h1, h2⟩
    | alternates alts => exact absurd rfl (h _ (List.mem_cons_self ..) alts)

/-- A run of literals matches exactly its bytes (case-sensitive options). -/
theorem matches_literals_iff (o : GlobOptions) (ho : o.caseInsensitive = false) (ts : List Token) (lit w : List UInt8)
    (h : litBytes ts = some lit) : Matches o ts w ↔ w = lit := by
  have hf : foldByte false = id := funext fun b => by simp [foldByte]
  induction ts generalizing lit w with
  | nil =>
    simp only [litBytes, Option.some.injEq] at h
    subst h
    exact matches_nil_iff o w
  | cons t ts ih =>
    cases t with
    | literal c =>
      simp only [litBytes, Option.map_eq_some_iff] at h
      obtain ⟨l', hl', rfl⟩ := h
      rw [matches_literal_cons_iff]
      simp only [ho, hf, List.map_id]
      constructor
      · rintro ⟨x, r, rfl, h1, h2⟩
        rw [h1, (ih l' r hl').mp h2]
      · intro hw
        exact ⟨_, l', hw, rfl, (ih l' l' hl').mpr rfl⟩
    | any => simp [litBytes] at h
    | zeroOrMore => simp [litBytes] at h
    | recursivePrefix => simp [litBytes] at h
    | recursiveSuffix => simp [litBytes] at h
    | recursiveZeroOrMore => simp [litBytes] at h
    | «class» _ _ => simp [litBytes] at h
    | alternates _ => simp [litBytes] at h

private theorem utf8Encode_singleton (c : Char) : [c].utf8Encode.data.toList = String.utf8EncodeChar c := by
  simp [List.utf8Encode]

private theorem foldlM_literalString (l : List Token) (init s : String)
    (h : l.foldlM (fun lit t => match t with
        | Token.literal c => some (lit.push c)
        | _ => none) init = some s) :
    ∃ l', litBytes l = some l' ∧ s.toUTF8.data.toList = init.toUTF8.data.toList ++ l' := by
  induction l generalizing init with
  | nil =>
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨[], rfl, by simp⟩
  | cons t l ih =>
    cases t with
    | literal c =>
      simp only [List.foldlM_cons] at h
      obtain ⟨l', hl', hs⟩ := ih (init.push c) h
      refine ⟨String.utf8EncodeChar c ++ l', by simp [litBytes, hl'], ?_⟩
      rw [hs]
      have : (init.push c).toUTF8 = init.toUTF8 ++ [c].utf8Encode := String.toByteArray_push
      rw [this]
      simp [utf8Encode_singleton, List.append_assoc]
    | any => simp at h
    | zeroOrMore => simp at h
    | recursivePrefix => simp at h
    | recursiveSuffix => simp at h
    | recursiveZeroOrMore => simp at h
    | «class» _ _ => simp at h
    | alternates _ => simp at h

/-- A run of literal tokens that `literalString` reads is the run `litBytes` reads, with the same bytes. -/
theorem literalString_eq (ts : Array Token) (s : String) (h : literalString ts = some s) :
    litBytes ts.toList = some s.toUTF8.data.toList := by
  unfold literalString at h
  rw [← Array.foldlM_toList] at h
  obtain ⟨l', hl', hs⟩ := foldlM_literalString ts.toList "" s h
  rw [hl', hs]
  simp

theorem literal_spec (g : Glob) (lit : String) (h : g.literal = some lit) (p : ByteArray) :
    GlobMatches g p ↔ p = lit.toUTF8 := by
  have gf : (guard False : Option Unit) = none := rfl
  have gt : (guard True : Option Unit) = some () := rfl
  unfold Glob.literal at h
  have hci : g.opts.caseInsensitive = false := by
    cases hc : g.opts.caseInsensitive
    · rfl
    · simp [hc, gf] at h
  cases hls : literalString g.tokens with
  | none => simp [hci, hls] at h
  | some lit0 =>
    have hlit : lit0 = lit := by
      by_cases he : lit0.isEmpty = true
      · have he' : lit0 = "" := String.isEmpty_iff.mp he
        simp [hci, hls, he', gt] at h
      · have he' : lit0 ≠ "" := fun e => he (String.isEmpty_iff.mpr e)
        simp [hci, hls, he', gt] at h
        exact h
    subst hlit
    have hne : g.tokens ≠ #[.recursivePrefix] := by
      intro he
      rw [he] at hls
      simp [literalString] at hls
    have hb := literalString_eq _ _ hls
    have hm := matches_literals_iff g.opts hci g.tokens.toList _ p.data.toList hb
    unfold GlobMatches
    rw [or_iff_right hne, hm]
    constructor
    · intro e; exact ByteArray.ext (Array.toList_inj.mp e)
    · rintro rfl; rfl

/-- info: 'Leangrep.Globset.matchesB_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms matchesB_iff

/-- info: 'Leangrep.Globset.matches_literals_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms matches_literals_iff

/-- info: 'Leangrep.Globset.literal_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms literal_spec

/-- A run of literals at the head of a token list consumes exactly its bytes (case-sensitive options). -/
theorem matches_run_append (o : GlobOptions) (ho : o.caseInsensitive = false) (run more : List Token)
    (lit : List UInt8) (h : litBytes run = some lit) (w : List UInt8) :
    Matches o (run ++ more) w → ∃ r, w = lit ++ r ∧ Matches o more r := by
  have hf : foldByte false = id := funext fun b => by simp [foldByte]
  induction run generalizing lit w with
  | nil =>
    simp only [litBytes, Option.some.injEq] at h
    subst h
    intro hm
    exact ⟨w, rfl, hm⟩
  | cons t run ih =>
    cases t with
    | literal c =>
      simp only [litBytes, Option.map_eq_some_iff] at h
      obtain ⟨l', hl', rfl⟩ := h
      intro hm
      rw [List.cons_append, matches_literal_cons_iff] at hm
      obtain ⟨x, r', rfl, h1, h2⟩ := hm
      simp only [ho, hf, List.map_id] at h1
      obtain ⟨r, hr, hm'⟩ := ih l' hl' r' h2
      exact ⟨r, by rw [h1, hr, List.append_assoc], hm'⟩
    | any => simp [litBytes] at h
    | zeroOrMore => simp [litBytes] at h
    | recursivePrefix => simp [litBytes] at h
    | recursiveSuffix => simp [litBytes] at h
    | recursiveZeroOrMore => simp [litBytes] at h
    | «class» _ _ => simp [litBytes] at h
    | alternates _ => simp [litBytes] at h

/-- `**/lit…` : a path that matches has `lit` at the start of a component (a filter: the glob's
regex still confirms). `lit` is the run of literals after the `**/`. -/
theorem component_necessary (g : Glob) (run more : List Token) (lit : List UInt8)
    (h : g.tokens.toList = .recursivePrefix :: run ++ more) (hl : litBytes run = some lit)
    (ho : g.opts.caseInsensitive = false) (w : List UInt8) (hm : Matches g.opts g.tokens.toList w) :
    ∃ pre post, w = pre ++ lit ++ post ∧ (pre = [] ∨ pre.getLast? = some 47) := by
  obtain ⟨w1, r, hw, hpre, hr⟩ := (matches_recursivePrefix_cons_iff _ _ _).mp (h ▸ hm)
  obtain ⟨r2, hr2, -⟩ := matches_run_append g.opts ho run more lit hl r hr
  exact ⟨w1, r2, by rw [hw, hr2, List.append_assoc], hpre⟩

/-- info: 'Leangrep.Globset.component_necessary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms component_necessary

end Leangrep.Globset
