import CODE.Leangrep.Globset
import PROOF.LeangrepProofs.Basic

/-!
# Proofs about `Leangrep/Globset/Glob.lean` (PLAN.md P13.17 to P13.19)

What a glob's tokens mean, written twice: as a program, `matchesB` (the runnable form: suite `glob`
runs the same text against Rust's recorded answers and against each glob's regex), and as an
inductive, `Matches`, which the proofs use. Main theorems, in plain words:

* `matchesB_iff`: the program and the inductive agree, for every token list without an alternation.
* `matches_literals_iff`: a run of literal tokens matches exactly its own bytes (case-sensitive).
* `literal_spec`: a glob that `Glob.literal` calls a literal matches exactly that path.
* `component_necessary`: a glob `**/lit…` matches only a path with `lit` at the start of a component.
* `basenameTokens_spec`: a glob `**/rest` that `Glob.basenameTokens` accepts matches a path exactly
  when `rest` matches the text after the path's last `/`; `basePrefix_spec` and `baseSuffix_spec`
  read off from it what `**/lit*` and `**/*lit` mean (`lit` starts, resp. ends, that text).
  The guards of those functions compare tokens with `matches`, not `==`, because `Token`'s derived
  `==` is opaque (DECISIONS.md PR-16, A-26).
* `basenamePrefix_spec`, `basenameSuffix_spec`: the same, for any path, in terms of what P13.20 will
  call: a glob `**/lit*` (resp. `**/*lit`) that `Glob.basenamePrefix` (resp. `basenameSuffix`)
  accepts matches a path exactly when `Strategy.startsWith` (resp. `endsWith`) says `lit` starts
  (resp. ends) `Pathutil.lastComponent` of the path. No path is excluded, `..` included.
* `componentLiteral_spec`: a glob `**/lit…` that `Glob.componentLiteral` accepts matches only a path
  that has `lit` at the start of a component: some `s` that is 0 or follows a `/`, with
  `Strategy.startsWith lit` true of the path from `s` on (necessary, not sufficient).
* `basenameLiteral_spec` (P13.45): a glob `**/lit` that `Glob.basenameLiteral` accepts matches a path
  with a file name (or the empty path: `HasName`) exactly when the candidate's basename is `lit`.
  Helpers: `rfindByteBefore_eq_some`, `rfindByteBefore_eq_none`, `fileName_eq`, `basename_of_hasName`.
* `ext_spec` (P13.46): a glob `**/*.ext` (or `*.ext` without `literal_separator`) that `Glob.ext`
  accepts matches a path with a file name (or the empty path: `HasName`) exactly when the
  candidate's extension is `ext`. The guards of `Glob.ext` compare tokens with `matches` (A-28).
  Helpers: `ext_tokens`, `ext_of_suffix`, `ext_suffix`, `lastComponent_suffix`.
* `prefix_spec`, `prefix_ne_empty` (P13.48): a glob that `MatchStrategy.new` files under `.prefix pre`
  (the literal strategies come first in the cascade) matches a path exactly when `pre` starts it, for
  every path; the prefix of a glob is never empty. Helper: `prefix_tokens`.
* `suffix_spec`, `suffix_ne_empty` (P13.49): a glob that `MatchStrategy.new` files under `.suffix suf comp`
  matches a path exactly when `suf` ends it, or (`comp`, `suf = "/" ++ s`) the path is `s`; the suffix of a
  glob is never empty. Helper: `suffix_tokens`. The guards of `Glob.suffix` compare tokens with `matches` (A-28).
  Other helpers: `startsWith_iff`, `endsWith_iff` (the two functions are list prefix and suffix),
  `afterLastSlash_spec`, `lastComponent_split`, and one `_tokens` lemma per extractor.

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

/-! ### P13.18b: the basename lemmas -/

/-- The token cannot match a `/` (what the loop of `Glob.basenameTokens` lets through). -/
def SepFree (o : GlobOptions) : Token → Prop
  | .literal c => c ≠ '/'
  | .any => o.literalSeparator = true
  | .zeroOrMore => o.literalSeparator = true
  | _ => False

/-- The body of the loop in `Glob.basenameTokens`, as `simp` leaves it. -/
private def sepBody (o : GlobOptions) : Token → PUnit → Option (ForInStep PUnit) := fun t _ =>
  match t with
  | Token.literal '/' => none
  | Token.literal _ => some (ForInStep.yield PUnit.unit)
  | Token.any =>
    (if o.literalSeparator = true then some () else failure).bind fun _ =>
      some (ForInStep.yield PUnit.unit)
  | Token.zeroOrMore =>
    (if o.literalSeparator = true then some () else failure).bind fun _ =>
      some (ForInStep.yield PUnit.unit)
  | _ => none

private theorem sepBody_some (o : GlobOptions) (a : Token) (s : ForInStep PUnit)
    (h : sepBody o a PUnit.unit = some s) : SepFree o a ∧ s = ForInStep.yield PUnit.unit := by
  cases a with
  | literal c =>
    by_cases hc : c = '/'
    · subst hc; simp [sepBody] at h
    · simp [sepBody] at h
      exact ⟨by simpa [SepFree] using hc, h.symm⟩
  | any =>
    by_cases hl : o.literalSeparator = true
    · simp [sepBody, hl] at h
      exact ⟨hl, h.symm⟩
    · simp [sepBody, hl, failure] at h
  | zeroOrMore =>
    by_cases hl : o.literalSeparator = true
    · simp [sepBody, hl] at h
      exact ⟨hl, h.symm⟩
    · simp [sepBody, hl, failure] at h
  | recursivePrefix => simp [sepBody] at h
  | recursiveSuffix => simp [sepBody] at h
  | recursiveZeroOrMore => simp [sepBody] at h
  | «class» _ _ => simp [sepBody] at h
  | alternates _ => simp [sepBody] at h

private theorem loop_sepFree (o : GlobOptions) (l : List Token) (x : PUnit)
    (h : forIn (m := Option) l PUnit.unit (sepBody o) = some x) : ∀ t ∈ l, SepFree o t := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.forIn_cons] at h
    cases hb : sepBody o a PUnit.unit with
    | none => rw [hb] at h; simp at h
    | some s =>
      rw [hb] at h
      obtain ⟨hs, rfl⟩ := sepBody_some o a s hb
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hs
      · exact ih h t ht

/-- What `Glob.basenameTokens` returns: the glob's tokens are `**` then `rest`, no token of `rest`
can match a `/`, and the glob is case-sensitive. -/
theorem basenameTokens_tokens (g : Glob) (rest : Array Token) (h : g.basenameTokens = some rest) :
    g.tokens.toList = .recursivePrefix :: rest.toList ∧ (∀ t ∈ rest.toList, SepFree g.opts t) ∧
      g.opts.caseInsensitive = false := by
  unfold Glob.basenameTokens at h
  simp [guard, Option.bind_eq_some_iff] at h
  obtain ⟨hci, h1, h2, ⟨x, hx⟩, rfl⟩ := h
  rw [← Array.forIn_toList] at hx
  refine ⟨?_, loop_sepFree g.opts _ x hx, hci⟩
  have hex : (g.tokens.extract 1).toList = g.tokens.toList.drop 1 := by
    simp only [Array.toList_extract, List.extract_eq_take_drop]
    have : g.tokens.size - 1 = (g.tokens.toList.drop 1).length := by simp
    rw [this, List.take_length]
  rw [hex]
  have h0 : g.tokens[0]? = g.tokens.toList[0]? := by simp
  rw [h0] at h1
  cases hz : g.tokens.toList with
  | nil => simp [hz] at h1
  | cons a l =>
    rw [hz] at h1
    cases a <;> simp at h1
    simp

/-- No byte of the encoding of a character other than `/` is the byte `/`. -/
theorem not_sep_enc (c : Char) (hc : c ≠ '/') : (47 : UInt8) ∉ String.utf8EncodeChar c := by
  have ofNat_eq_47 (n : Nat) (h : (47 : UInt8) = UInt8.ofNat n) : n % 256 = 47 := by
    have := congrArg UInt8.toNat h
    rw [UInt8.toNat_ofNat] at this
    simpa using this.symm
  intro hmem
  apply hc
  have hlt := c.val.toNat_lt
  have hv : c.val.toNat = 47 := by
    unfold String.utf8EncodeChar at hmem
    dsimp only at hmem
    split at hmem
    · have := ofNat_eq_47 _ (List.mem_singleton.mp hmem)
      omega
    · split at hmem
      · rcases List.mem_cons.mp hmem with h | h
        · have := ofNat_eq_47 _ h; omega
        · have := ofNat_eq_47 _ (List.mem_singleton.mp h); omega
      · split at hmem
        · rcases List.mem_cons.mp hmem with h | h
          · have := ofNat_eq_47 _ h; omega
          · rcases List.mem_cons.mp h with h | h
            · have := ofNat_eq_47 _ h; omega
            · have := ofNat_eq_47 _ (List.mem_singleton.mp h); omega
        · rcases List.mem_cons.mp hmem with h | h
          · have := ofNat_eq_47 _ h; omega
          · rcases List.mem_cons.mp h with h | h
            · have := ofNat_eq_47 _ h; omega
            · rcases List.mem_cons.mp h with h | h
              · have := ofNat_eq_47 _ h; omega
              · have := ofNat_eq_47 _ (List.mem_singleton.mp h); omega
  exact Char.ext (UInt32.toNat_inj.mp (by simpa using hv))

/-- Case folding keeps the byte `/` apart from every other byte. -/
theorem foldByte_eq_47 (ci : Bool) (b : UInt8) : foldByte ci b = 47 ↔ b = 47 := by
  unfold foldByte
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨_, h1⟩, h2⟩ := h
    have a1 := UInt8.le_iff_toNat_le.mp h1
    have a2 := UInt8.le_iff_toNat_le.mp h2
    have e65 : (65 : UInt8).toNat = 65 := rfl
    have e90 : (90 : UInt8).toNat = 90 := rfl
    have e32 : (32 : UInt8).toNat = 32 := rfl
    have e47 : (47 : UInt8).toNat = 47 := rfl
    constructor <;> intro h
    · have := congrArg UInt8.toNat h
      rw [UInt8.toNat_add, e32, e47] at this
      omega
    · subst h; omega
  · simp

/-- Tokens none of which can match a `/` match no text that has a `/`. -/
theorem no_sep_of_matches (o : GlobOptions) (ts : List Token) (w : List UInt8)
    (h : Matches o ts w) : (∀ t ∈ ts, SepFree o t) → (47 : UInt8) ∉ w := by
  induction h with
  | nil => intros; simp
  | literal c w r ts h1 h2 ih =>
    intro hts hmem
    have hc : c ≠ '/' := hts _ (List.mem_cons_self ..)
    have hr := ih (fun t ht => hts t (List.mem_cons_of_mem _ ht))
    rcases List.mem_append.mp hmem with hw | hr'
    · have hf : foldByte o.caseInsensitive 47 ∈ w.map (foldByte o.caseInsensitive) := List.mem_map_of_mem hw
      rw [h1] at hf
      obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hf
      have : foldByte o.caseInsensitive 47 = 47 := (foldByte_eq_47 _ _).mpr rfl
      rw [this] at hfb
      exact not_sep_enc c hc (((foldByte_eq_47 _ _).mp hfb) ▸ hb)
    · exact hr hr'
  | any b r ts h1 h2 ih =>
    intro hts hmem
    have hl : o.literalSeparator = true := hts _ (List.mem_cons_self ..)
    have hr := ih (fun t ht => hts t (List.mem_cons_of_mem _ ht))
    rcases List.mem_cons.mp hmem with hb | hr'
    · exact h1 hl hb.symm
    · exact hr hr'
  | zeroOrMore w r ts h1 h2 ih =>
    intro hts hmem
    have hl : o.literalSeparator = true := hts _ (List.mem_cons_self ..)
    have hr := ih (fun t ht => hts t (List.mem_cons_of_mem _ ht))
    rcases List.mem_append.mp hmem with hw | hr'
    · exact h1 hl hw
    · exact hr hr'
  | recursivePrefix w r ts h1 h2 ih =>
    intro hts; exact absurd (hts _ (List.mem_cons_self ..)) (by simp [SepFree])
  | recursiveSuffix w r ts h2 ih =>
    intro hts; exact absurd (hts _ (List.mem_cons_self ..)) (by simp [SepFree])
  | recursiveZeroOrMoreOne r ts h2 ih =>
    intro hts; exact absurd (hts _ (List.mem_cons_self ..)) (by simp [SepFree])
  | recursiveZeroOrMore w r ts h2 ih =>
    intro hts; exact absurd (hts _ (List.mem_cons_self ..)) (by simp [SepFree])
  | cls negated ranges b r ts h1 h2 ih =>
    intro hts; exact absurd (hts _ (List.mem_cons_self ..)) (by simp [SepFree])
  | alts alts b w ts h1 h2 h3 ih =>
    intro hts; exact absurd (hts _ (List.mem_cons_self ..)) (by simp [SepFree])
  | altsNone alts w ts h1 h2 ih =>
    intro hts; exact absurd (hts _ (List.mem_cons_self ..)) (by simp [SepFree])

/-- When the second part is not empty, the last byte of an append is its last byte. -/
theorem su_aux (pre a' : List UInt8) (ha : a' ≠ []) (x : UInt8) (hl : (pre ++ a').getLast? = some x) : x ∈ a' := by
  rw [List.getLast?_append] at hl
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp (by simpa [List.getLast?_eq_none_iff] using ha : a'.getLast? ≠ none)
  rw [hy] at hl
  simp at hl
  subst hl
  exact List.mem_of_getLast? hy

/-- Two ways to cut `pre ++ base = w ++ r` at a `/` (or at the start) with no `/` after the cut agree. -/
theorem split_unique (pre base w r : List UInt8) (h : pre ++ base = w ++ r)
    (hb : (47 : UInt8) ∉ base) (hr : (47 : UInt8) ∉ r) (hpre : pre = [] ∨ pre.getLast? = some 47)
    (hw : w = [] ∨ w.getLast? = some 47) : w = pre ∧ r = base := by
  rcases List.append_eq_append_iff.mp h with ⟨a', hw', hb'⟩ | ⟨c', hp', hr'⟩
  · by_cases ha : a' = []
    · subst ha; simp at hw' hb'; exact ⟨hw', hb'.symm⟩
    · exfalso
      have hne : w ≠ [] := by rw [hw']; simp [ha]
      have hl : w.getLast? = some 47 := hw.resolve_left hne
      rw [hw'] at hl
      exact hb (hb' ▸ List.mem_append_left r (su_aux pre a' ha 47 hl))
  · by_cases hc : c' = []
    · subst hc; simp at hp' hr'; exact ⟨hp'.symm, hr'⟩
    · exfalso
      have hne : pre ≠ [] := by rw [hp']; simp [hc]
      have hl : pre.getLast? = some 47 := hpre.resolve_left hne
      rw [hp'] at hl
      exact hr (hr' ▸ List.mem_append_left base (su_aux w c' hc 47 hl))

/-- A glob `**/rest` whose `rest` cannot cross a `/` matches a path exactly when `rest` matches
what follows the path's last `/` (run: 0 of 31,901). The new strategies rest on this. -/
theorem basenameTokens_spec (g : Glob) (rest : Array Token) (h : g.basenameTokens = some rest) (pre base : List UInt8)
    (hbase : (47 : UInt8) ∉ base) (hpre : pre = [] ∨ pre.getLast? = some 47) :
    Matches g.opts g.tokens.toList (pre ++ base) ↔ Matches g.opts rest.toList base := by
  obtain ⟨htok, hsf, -⟩ := basenameTokens_tokens g rest h
  rw [htok, matches_recursivePrefix_cons_iff]
  constructor
  · rintro ⟨w, r, hv, hw, hr⟩
    obtain ⟨rfl, rfl⟩ := split_unique pre base w r hv hbase (no_sep_of_matches _ _ _ hr hsf) hpre hw
    exact hr
  · intro hm
    exact ⟨pre, base, rfl, hpre, hm⟩

/-- A run of literals at the head of a token list: the converse of `matches_run_append`. -/
theorem matches_run_append_of (o : GlobOptions) (ho : o.caseInsensitive = false) (run more : List Token)
    (lit : List UInt8) (h : litBytes run = some lit) (r : List UInt8) (hm : Matches o more r) :
    Matches o (run ++ more) (lit ++ r) := by
  have hf : foldByte false = id := funext fun b => by simp [foldByte]
  induction run generalizing lit with
  | nil =>
    simp only [litBytes, Option.some.injEq] at h
    subst h
    exact hm
  | cons t run ih =>
    cases t with
    | literal c =>
      simp only [litBytes, Option.map_eq_some_iff] at h
      obtain ⟨l', hl', rfl⟩ := h
      rw [List.cons_append, matches_literal_cons_iff]
      exact ⟨String.utf8EncodeChar c, l' ++ r, (List.append_assoc _ _ _), by simp [ho, hf], ih l' hl'⟩
    | any => simp [litBytes] at h
    | zeroOrMore => simp [litBytes] at h
    | recursivePrefix => simp [litBytes] at h
    | recursiveSuffix => simp [litBytes] at h
    | recursiveZeroOrMore => simp [litBytes] at h
    | «class» _ _ => simp [litBytes] at h
    | alternates _ => simp [litBytes] at h


/-- The tokens of an array whose last token is `*`: the array without it, then `*`. -/
theorem toList_of_back_eq (rest : Array Token) (t : Token) (hz : rest.back? = some t) :
    rest.toList = rest.pop.toList ++ [t] := by
  rw [Array.toList_pop]
  have : rest.toList.getLast? = some t := by simpa using hz
  have hne : rest.toList ≠ [] := by intro h; simp [h] at this
  have h3 := List.getLast?_eq_some_getLast hne
  rw [this] at h3
  have h4 : rest.toList.getLast hne = t := (Option.some.inj h3).symm
  have h2 := List.dropLast_concat_getLast hne
  rw [h4] at h2
  exact h2.symm

/-- The tokens of an array whose first token is `t`: `t`, then the array without it. -/
theorem toList_of_first_eq (rest : Array Token) (t : Token) (hz : rest[0]? = some t) :
    rest.toList = t :: (rest.extract 1 rest.size).toList := by
  have hex : (rest.extract 1 rest.size).toList = rest.toList.drop 1 := by
    simp only [Array.toList_extract, List.extract_eq_take_drop]
    have : rest.size - 1 = (rest.toList.drop 1).length := by simp
    rw [this, List.take_length]
  rw [hex]
  have h0 : rest[0]? = rest.toList[0]? := by simp
  rw [h0] at hz
  cases hl : rest.toList with
  | nil => simp [hl] at hz
  | cons a l => rw [hl] at hz; simp at hz; simp [hz]

/-- `**/lit*` under `literal_separator`: the text after the last `/` starts with `lit`. -/
theorem basePrefix_spec (g : Glob) (rest : Array Token) (lit : List UInt8) (h : g.basenameTokens = some rest)
    (hz : rest.back? = some .zeroOrMore) (hl : litBytes rest.pop.toList = some lit)
    (pre base : List UInt8) (hbase : (47 : UInt8) ∉ base) (hpre : pre = [] ∨ pre.getLast? = some 47) :
    Matches g.opts g.tokens.toList (pre ++ base) ↔ lit <+: base := by
  obtain ⟨-, hsf, ho⟩ := basenameTokens_tokens g rest h
  rw [basenameTokens_spec g rest h pre base hbase hpre]
  have hrest : rest.toList = rest.pop.toList ++ [.zeroOrMore] := toList_of_back_eq rest _ hz
  have hls : g.opts.literalSeparator = true := by
    apply hsf .zeroOrMore
    rw [hrest]; simp
  rw [hrest]
  constructor
  · intro hm
    obtain ⟨r, hr, -⟩ := matches_run_append g.opts ho _ _ lit hl base hm
    exact ⟨r, hr.symm⟩
  · rintro ⟨t, rfl⟩
    refine matches_run_append_of g.opts ho _ _ lit hl t ?_
    have ht : (47 : UInt8) ∉ t := fun hm => hbase (List.mem_append_right _ hm)
    have := Matches.zeroOrMore (o := g.opts) t [] [] (fun _ => ht) .nil
    simpa using this

/-- `**/*lit` under `literal_separator`: the text after the last `/` ends with `lit`. -/
theorem baseSuffix_spec (g : Glob) (rest : Array Token) (lit : List UInt8) (h : g.basenameTokens = some rest)
    (hz : rest[0]? = some .zeroOrMore) (hl : litBytes (rest.extract 1 rest.size).toList = some lit)
    (pre base : List UInt8) (hbase : (47 : UInt8) ∉ base) (hpre : pre = [] ∨ pre.getLast? = some 47) :
    Matches g.opts g.tokens.toList (pre ++ base) ↔ lit <:+ base := by
  obtain ⟨-, hsf, ho⟩ := basenameTokens_tokens g rest h
  rw [basenameTokens_spec g rest h pre base hbase hpre]
  have hrest : rest.toList = .zeroOrMore :: (rest.extract 1 rest.size).toList := toList_of_first_eq rest _ hz
  rw [hrest, matches_zeroOrMore_cons_iff]
  constructor
  · rintro ⟨w, r, hv, -, hm⟩
    rw [(matches_literals_iff g.opts ho _ lit r hl).mp hm] at hv
    exact ⟨w, hv.symm⟩
  · rintro ⟨s, rfl⟩
    have hs : (47 : UInt8) ∉ s := fun hm => hbase (List.mem_append_left _ hm)
    exact ⟨s, lit, rfl, fun _ => hs, (matches_literals_iff g.opts ho _ lit lit hl).mpr rfl⟩

/-- info: 'Leangrep.Globset.basenameTokens_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms basenameTokens_spec

/-- info: 'Leangrep.Globset.basePrefix_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms basePrefix_spec

/-- info: 'Leangrep.Globset.baseSuffix_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms baseSuffix_spec

/-! ### P13.19: the extractors against the functions P13.20 will call -/

/-- `Strategy.startsWith` is the list prefix relation on the bytes. -/
theorem startsWith_iff (a b : ByteArray) :
    Strategy.startsWith a b = true ↔ a.data.toList <+: b.data.toList := by
  unfold Strategy.startsWith
  rw [List.prefix_iff_getElem, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  simp only [Array.length_toList, ByteArray.size_data, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun i hi => ?_⟩
    have := h2 i hi
    rw [getElem!_pos a i hi, getElem!_pos b i (by omega)] at this
    simpa [ByteArray.getElem_eq_getElem_data] using this
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun i hi => ?_⟩
    rw [getElem!_pos a i hi, getElem!_pos b i (by omega)]
    simpa [ByteArray.getElem_eq_getElem_data] using h2 i hi

/-- `Strategy.endsWith` is the list suffix relation on the bytes. -/
theorem endsWith_iff (a b : ByteArray) :
    Strategy.endsWith a b = true ↔ a.data.toList <:+ b.data.toList := by
  unfold Strategy.endsWith
  rw [List.suffix_iff_getElem, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  simp only [Array.length_toList, ByteArray.size_data, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun i hi => ?_⟩
    have := h2 i hi
    rw [getElem!_pos a i hi, getElem!_pos b _ (by omega)] at this
    have e : b.size - a.size + i = i + b.size - a.size := by omega
    simp only [ByteArray.getElem_eq_getElem_data, e] at this
    simpa using this.symm
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun i hi => ?_⟩
    rw [getElem!_pos a i hi, getElem!_pos b _ (by omega)]
    have e : b.size - a.size + i = i + b.size - a.size := by omega
    have := h2 i hi
    simp only [ByteArray.getElem_eq_getElem_data, e]
    simpa using this.symm

/-- The byte `'/'` is 47. -/
theorem slash_toUInt8 : '/'.toUInt8 = 47 := by decide

/-- `afterLastSlash p i`, for any `i`: at most `i`, no byte 47 from there up to `i`, and either 0 or just after a 47. -/
theorem afterLastSlash_spec (p : ByteArray) : ∀ i : Nat,
    Pathutil.afterLastSlash p i ≤ i ∧
    (∀ j, Pathutil.afterLastSlash p i ≤ j → j < i → p[j]! ≠ 47) ∧
    (Pathutil.afterLastSlash p i = 0 ∨ p[Pathutil.afterLastSlash p i - 1]! = 47) := by
  intro i
  induction i with
  | zero => simp [Pathutil.afterLastSlash]
  | succ i ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    unfold Pathutil.afterLastSlash
    rw [slash_toUInt8]
    by_cases hb : p[i]! = 47
    · have : (p[i]! == 47) = true := by simpa using hb
      simp only [this, ite_true]
      refine ⟨Nat.le_refl _, fun j hj hj' => by omega, Or.inr ?_⟩
      simpa using hb
    · have : (p[i]! == 47) = false := by simpa using hb
      simp only [this, Bool.false_eq_true, ite_false]
      refine ⟨by omega, fun j hj hj' => ?_, h3⟩
      by_cases hji : j = i
      · subst hji; exact hb
      · exact h2 j hj (by omega)

/-- The bytes of `p.extract k p.size` are the bytes of `p` after the first `k`. -/
theorem extract_toList (p : ByteArray) (k : Nat) :
    (p.extract k p.size).data.toList = p.data.toList.drop k := by
  simp [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
  exact List.take_of_length_le (by simp)

/-- The path is some `pre` then its last component, where `pre` is empty or ends in `/`, and the last
component has no `/`. -/
theorem lastComponent_split (p : ByteArray) :
    ∃ pre, p.data.toList = pre ++ (Pathutil.lastComponent p).data.toList ∧
      (pre = [] ∨ pre.getLast? = some 47) ∧ (47 : UInt8) ∉ (Pathutil.lastComponent p).data.toList := by
  obtain ⟨h1, h2, h3⟩ := afterLastSlash_spec p p.size
  generalize hk : Pathutil.afterLastSlash p p.size = k at h1 h2 h3
  have hex : (Pathutil.lastComponent p).data.toList = p.data.toList.drop k := by
    unfold Pathutil.lastComponent
    rw [hk, extract_toList]
  refine ⟨p.data.toList.take k, by rw [hex, List.take_append_drop], ?_, ?_⟩
  · by_cases hk0 : k = 0
    · left; subst hk0; simp
    · right
      have h : p[k - 1]! = 47 := h3.resolve_left hk0
      rw [getElem!_pos p (k - 1) (by omega)] at h
      rw [List.getLast?_eq_getElem?]
      have hl : (List.take k p.data.toList).length = k := by simp; omega
      rw [hl, List.getElem?_take_of_lt (by omega)]
      have hk' : k - 1 < p.data.size := by simp; omega
      simp only [Array.getElem?_toList, Array.getElem?_eq_getElem hk']
      simpa [ByteArray.getElem_eq_getElem_data] using h
  · rw [hex]
    intro hm
    obtain ⟨j, hj, hjj⟩ := List.mem_iff_getElem.mp hm
    simp only [List.length_drop, Array.length_toList, ByteArray.size_data] at hj
    rw [List.getElem_drop] at hjj
    apply h2 (k + j) (by omega) (by omega)
    rw [getElem!_pos p (k + j) (by omega)]
    simpa [ByteArray.getElem_eq_getElem_data] using hjj

/-- The guard `x matches some Token.zeroOrMore` says `x = some .zeroOrMore`. -/
theorem matches_zeroOrMore_eq (o : Option Token) (h : (o matches some Token.zeroOrMore) = true) :
    o = some .zeroOrMore := by
  cases o with
  | none => simp at h
  | some t => cases t <;> simp at h ⊢

/-- The guard `x matches some Token.recursivePrefix` says `x = some .recursivePrefix`. -/
theorem matches_recursivePrefix_eq (o : Option Token) (h : (o matches some Token.recursivePrefix) = true) :
    o = some .recursivePrefix := by
  cases o with
  | none => simp at h
  | some t => cases t <;> simp at h ⊢

/-- What `Glob.basenamePrefix` returns: the tokens after `**` end in `*`, and the literals before it
are `lit`. -/
theorem basenamePrefix_tokens (g : Glob) (lit : String) (h : g.basenamePrefix = some lit) :
    ∃ rest, g.basenameTokens = some rest ∧ rest.back? = some .zeroOrMore ∧
      litBytes rest.pop.toList = some lit.toUTF8.data.toList := by
  unfold Glob.basenamePrefix at h
  simp [guard, Option.bind_eq_some_iff] at h
  obtain ⟨rest, hr, hz, hl, -⟩ := h
  exact ⟨rest, hr, matches_zeroOrMore_eq _ hz, literalString_eq _ _ hl⟩

/-- What `Glob.basenameSuffix` returns: the tokens after `**` start with `*`, and the literals after
it are `lit`. -/
theorem basenameSuffix_tokens (g : Glob) (lit : String) (h : g.basenameSuffix = some lit) :
    ∃ rest, g.basenameTokens = some rest ∧ rest[0]? = some .zeroOrMore ∧
      litBytes (rest.extract 1 rest.size).toList = some lit.toUTF8.data.toList := by
  unfold Glob.basenameSuffix at h
  simp [guard, Option.bind_eq_some_iff] at h
  obtain ⟨rest, hr, hz, hl, -⟩ := h
  exact ⟨rest, hr, matches_zeroOrMore_eq _ hz, literalString_eq _ _ hl⟩

/-- A glob `**/rest` with `rest` not empty is not the glob `**` alone: it matches a path exactly when
its tokens match the path's bytes. -/
theorem matches_basename (g : Glob) (rest : Array Token) (h : g.basenameTokens = some rest)
    (hne : rest.toList ≠ []) (p : ByteArray) :
    GlobMatches g p ↔ Matches g.opts g.tokens.toList p.data.toList := by
  obtain ⟨htok, -, -⟩ := basenameTokens_tokens g rest h
  unfold GlobMatches
  have hne' : g.tokens ≠ #[.recursivePrefix] := by
    intro he
    rw [he] at htok
    simp at htok
    subst htok
    exact hne rfl
  rw [or_iff_right hne']

/-- What `Glob.componentLiteral` returns: the glob is case-sensitive, its tokens are `**`, a run of
literals that spell `lit`, then more; and it is not the glob `**` alone. -/
theorem componentLiteral_tokens (g : Glob) (lit : String) (h : g.componentLiteral = some lit) :
    ∃ run more, g.tokens.toList = .recursivePrefix :: run ++ more ∧
      litBytes run = some lit.toUTF8.data.toList ∧ g.opts.caseInsensitive = false ∧
      g.tokens ≠ #[.recursivePrefix] := by
  unfold Glob.componentLiteral at h
  simp [guard, Option.bind_eq_some_iff] at h
  obtain ⟨hci, h0, hl, hne⟩ := h
  have h0' := matches_recursivePrefix_eq _ h0
  have hrest := toList_of_first_eq g.tokens _ h0'
  have htw : ∀ (f : Token → Bool) (a : Array Token), (a.takeWhile f).toList = a.toList.takeWhile f := by
    intro f a
    obtain ⟨l⟩ := a
    simp [List.takeWhile_toArray]
  refine ⟨_, (g.tokens.extract 1 g.tokens.size).toList.dropWhile (fun t => match t with
    | .literal _ => true
    | _ => false), ?_, literalString_eq _ _ hl, hci, ?_⟩
  · rw [hrest, htw]
    rw [List.cons_append]
    exact congrArg _ List.takeWhile_append_dropWhile.symm
  · intro he
    rw [he] at hl
    have e : (#[Token.recursivePrefix].extract 1) = #[] := rfl
    rw [e] at hl
    have e3 : ∀ f : Token → Bool, Array.takeWhile f (#[] : Array Token) = #[] := fun f =>
      Array.toList_inj.mp (by rw [htw]; rfl)
    have e2 : literalString (#[] : Array Token) = some "" := rfl
    rw [e3 _, e2] at hl
    exact hne (Option.some.inj hl).symm

/-- `**/lit*`: exactly the paths whose text after the last `/` starts with `lit`. No hypothesis on
the path: `lastComponent` gives a last component `..` as it is (run: 0 of 11,096, `..` included). -/
theorem basenamePrefix_spec (g : Glob) (lit : String) (h : g.basenamePrefix = some lit) (p : ByteArray) :
    GlobMatches g p ↔ Strategy.startsWith lit.toUTF8 (Pathutil.lastComponent p) = true := by
  obtain ⟨rest, hr, hz, hl⟩ := basenamePrefix_tokens g lit h
  have hne : rest.toList ≠ [] := by
    intro he
    have : rest = #[] := Array.toList_inj.mp he
    simp [this] at hz
  rw [matches_basename g rest hr hne p, startsWith_iff]
  obtain ⟨pre, hp, hpre, hbase⟩ := lastComponent_split p
  rw [hp]
  exact basePrefix_spec g rest _ hr hz hl pre _ hbase hpre

/-- `**/*lit`: exactly the paths whose text after the last `/` ends with `lit` (run: 0 of 13,870). -/
theorem basenameSuffix_spec (g : Glob) (lit : String) (h : g.basenameSuffix = some lit) (p : ByteArray) :
    GlobMatches g p ↔ Strategy.endsWith lit.toUTF8 (Pathutil.lastComponent p) = true := by
  obtain ⟨rest, hr, hz, hl⟩ := basenameSuffix_tokens g lit h
  have hne : rest.toList ≠ [] := by
    intro he
    have : rest = #[] := Array.toList_inj.mp he
    simp [this] at hz
  rw [matches_basename g rest hr hne p, endsWith_iff]
  obtain ⟨pre, hp, hpre, hbase⟩ := lastComponent_split p
  rw [hp]
  exact baseSuffix_spec g rest _ hr hz hl pre _ hbase hpre

/-- `**/lit…`: a path that matches has `lit` at the start of a component (run: 0 of 45,771). The
strategy tries the glob's regex only at such paths, so it loses no match. -/
theorem componentLiteral_spec (g : Glob) (lit : String) (h : g.componentLiteral = some lit) (p : ByteArray)
    (hm : GlobMatches g p) :
    ∃ s, s ≤ p.size ∧ (s = 0 ∨ p[s - 1]! = 47) ∧ Strategy.startsWith lit.toUTF8 (p.extract s p.size) = true := by
  obtain ⟨run, more, htok, hl, ho, hne⟩ := componentLiteral_tokens g lit h
  have hm' : Matches g.opts g.tokens.toList p.data.toList := hm.resolve_left hne
  obtain ⟨pre, post, hw, hpre⟩ := component_necessary g run more _ htok hl ho _ hm'
  have hlen := congrArg List.length hw
  simp only [List.length_append, Array.length_toList, ByteArray.size_data] at hlen
  refine ⟨pre.length, by omega, ?_, ?_⟩
  · rcases hpre with h0 | h0
    · left; simp [h0]
    · right
      have hne : pre ≠ [] := by intro he; simp [he] at h0
      have hpos : 0 < pre.length := List.length_pos_iff.mpr hne
      rw [getElem!_pos p _ (by omega)]
      have : p.data.toList[pre.length - 1]? = some 47 := by
        rw [hw, List.append_assoc, List.getElem?_append_left (by omega), ← List.getLast?_eq_getElem?]
        exact h0
      have hk' : pre.length - 1 < p.data.size := by simp; omega
      simp only [Array.getElem?_toList, Array.getElem?_eq_getElem hk', Option.some.injEq] at this
      simpa [ByteArray.getElem_eq_getElem_data] using this
  · rw [startsWith_iff, extract_toList, hw, List.append_assoc, List.drop_left']
    · exact List.prefix_append _ _
    · rfl

/-- info: 'Leangrep.Globset.basenamePrefix_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms basenamePrefix_spec

/-- info: 'Leangrep.Globset.basenameSuffix_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms basenameSuffix_spec

/-- info: 'Leangrep.Globset.componentLiteral_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms componentLiteral_spec

/-- The paths the strategies are right about: empty, or with a file name (`Pathutil.fileName`
gives none to a path whose last component is `..`, as Rust's `file_name`). -/
def HasName (p : ByteArray) : Prop := p.isEmpty = true ∨ (Pathutil.fileName p).isSome = true


/-! ### P13.45: the file name of a candidate -/

theorem rfindByteBefore_eq_some (bs : ByteArray) (b : UInt8) (n i : Nat) :
    Pathutil.rfindByteBefore bs b n = some i ↔ i < n ∧ bs[i]! = b ∧ ∀ j, i < j → j < n → bs[j]! ≠ b := by
  induction n with
  | zero => simp [Pathutil.rfindByteBefore]
  | succ n ih =>
    rw [Pathutil.rfindByteBefore]
    by_cases h : bs[n]! = b
    · have : (bs[n]! == b) = true := by simpa using h
      simp only [this, ite_true, Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨by omega, h, fun j hj hj' => by omega⟩
      · rintro ⟨h1, h2, h3⟩
        by_cases hin : i = n
        · exact hin.symm
        · exact absurd h (h3 n (by omega) (by omega))
    · have : (bs[n]! == b) = false := by simpa using h
      simp only [this, Bool.false_eq_true, ite_false]
      rw [ih]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨by omega, h2, fun j hj hj' => ?_⟩
        by_cases hjn : j = n
        · subst hjn; exact h
        · exact h3 j hj (by omega)
      · rintro ⟨h1, h2, h3⟩
        have : i ≠ n := by rintro rfl; exact h h2
        exact ⟨by omega, h2, fun j hj hj' => h3 j hj (by omega)⟩

theorem rfindByteBefore_eq_none (bs : ByteArray) (b : UInt8) (n : Nat) :
    Pathutil.rfindByteBefore bs b n = none ↔ ∀ j, j < n → bs[j]! ≠ b := by
  induction n with
  | zero => simp [Pathutil.rfindByteBefore]
  | succ n ih =>
    rw [Pathutil.rfindByteBefore]
    by_cases h : bs[n]! = b
    · have : (bs[n]! == b) = true := by simpa using h
      simp only [this, ite_true]
      simp only [reduceCtorEq, false_iff]
      intro hall
      exact hall n (by omega) h
    · have : (bs[n]! == b) = false := by simpa using h
      simp only [this, Bool.false_eq_true, ite_false]
      rw [ih]
      constructor
      · intro h1 j hj
        by_cases hjn : j = n
        · subst hjn; exact h
        · exact h1 j (by omega)
      · intro h1 j hj
        exact h1 j (by omega)

/-- `rfindByteBefore` for `/` is `afterLastSlash`, one more than the index it finds (0 for none). -/
theorem rfindByteBefore_slash (p : ByteArray) : ∀ n,
    ((Pathutil.rfindByteBefore p '/'.toUInt8 n).map (· + 1)).getD 0 = Pathutil.afterLastSlash p n
  | 0 => rfl
  | n + 1 => by
    rw [Pathutil.rfindByteBefore, Pathutil.afterLastSlash]
    by_cases h : (p[n]! == '/'.toUInt8) = true
    · simp [h]
    · have h' : (p[n]! == '/'.toUInt8) = false := by simpa using h
      simp only [h', Bool.false_eq_true, ite_false]
      exact rfindByteBefore_slash p n

/-- Core has no `LawfulBEq ByteArray`: `==` is equality of the bytes. -/
theorem byteArray_beq_iff (a b : ByteArray) : (a == b) = true ↔ a = b := by
  show (a.data == b.data) = true ↔ _
  rw [beq_iff_eq]
  exact ⟨ByteArray.ext, fun h => h ▸ rfl⟩

theorem fileName_eq (p : ByteArray) (hp : p.isEmpty = false) :
    Pathutil.fileName p =
      if Pathutil.lastComponent p = "..".toUTF8 then none else some (Pathutil.lastComponent p) := by
  unfold Pathutil.fileName Pathutil.rfindByte
  rw [hp]
  simp only [Bool.false_eq_true, ite_false]
  rw [rfindByteBefore_slash]
  have e : (Pathutil.lastComponent p) = p.extract (Pathutil.afterLastSlash p p.size) p.size := rfl
  rw [← e]
  split
  · rename_i h1
    split
    · rfl
    · rename_i h2; exact absurd ((byteArray_beq_iff _ _).mp h1) h2
  · rename_i h1
    split
    · rename_i h2; exact absurd ((byteArray_beq_iff _ _).mpr h2) h1
    · rfl

theorem basename_eq (p : ByteArray) : (Candidate.fromBytes p).basename = (Pathutil.fileName p).getD .empty := rfl

theorem ext_eq (p : ByteArray) :
    (Candidate.fromBytes p).ext = (Pathutil.fileNameExt (Candidate.fromBytes p).basename).getD .empty := rfl

/-- The guard `!rest.isEmpty` of `Glob.basenameTokens`: the tokens after `**` are not empty. -/
theorem basenameTokens_ne (g : Glob) (rest : Array Token) (h : g.basenameTokens = some rest) :
    rest.toList ≠ [] := by
  unfold Glob.basenameTokens at h
  simp [guard, Option.bind_eq_some_iff] at h
  obtain ⟨hci, h1, h2, ⟨x, hx⟩, rfl⟩ := h
  intro he
  have := congrArg List.length he
  simp at this
  omega

/-- A path with a file name (or none at all) has as basename its last component. -/
theorem basename_of_hasName (p : ByteArray) (hp : HasName p) :
    (Candidate.fromBytes p).basename = Pathutil.lastComponent p := by
  rw [basename_eq]
  rcases hp with he | hs
  · have hf : Pathutil.fileName p = none := by simp [Pathutil.fileName, he]
    rw [hf]
    have hsz : p.size = 0 := by simpa [ByteArray.isEmpty] using he
    have hnil : p.data.toList = [] := by
      have : p = ByteArray.empty := by simpa using hsz
      simp [this]
    refine (ByteArray.ext (Array.toList_inj.mp ?_)).symm
    unfold Pathutil.lastComponent
    rw [extract_toList]
    simp [hnil]
  · have hne : p.isEmpty = false := by
      cases hb : p.isEmpty
      · rfl
      · simp [Pathutil.fileName, hb] at hs
    rw [fileName_eq p hne] at hs ⊢
    split at hs
    · simp at hs
    · rename_i hd
      split
      · rename_i hd'
        exact absurd hd' hd
      · rfl

theorem basenameLiteral_spec (g : Glob) (lit : String) (h : g.basenameLiteral = some lit) (p : ByteArray)
    (hp : HasName p) : GlobMatches g p ↔ (Candidate.fromBytes p).basename = lit.toUTF8 := by
  obtain ⟨rest, hr, hl⟩ : ∃ rest, g.basenameTokens = some rest ∧ literalString rest = some lit := by
    simpa [Glob.basenameLiteral, Option.bind_eq_some_iff] using h
  have hlb := literalString_eq rest lit hl
  have hne := basenameTokens_ne g rest hr
  obtain ⟨-, -, ho⟩ := basenameTokens_tokens g rest hr
  rw [basename_of_hasName p hp, matches_basename g rest hr hne p]
  obtain ⟨pre, hp', hpre, hbase⟩ := lastComponent_split p
  rw [hp', basenameTokens_spec g rest hr pre _ hbase hpre,
    matches_literals_iff g.opts ho rest.toList _ _ hlb]
  exact ⟨fun h => ByteArray.ext (Array.toList_inj.mp h), fun h => by rw [h]⟩

/-- info: 'Leangrep.Globset.basenameLiteral_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms basenameLiteral_spec


/-! ### P13.47: `Glob.requiredExt` -/

/-- `Glob.requiredExt`'s loop in functional form: the result of the `for` over the reversed tokens,
for the accumulator `acc` (the first part is `some none` for the early `return none`, `none` for the
`break` or the end of the loop). -/
def reqLoop : List Token → Array Char → Option (Option String) × Array Char
  | [], acc => (none, acc)
  | t :: ts, acc => match t with
    | .literal '/' => (some none, acc)
    | .literal c => if c == '.' then (none, acc.push c) else reqLoop ts (acc.push c)
    | _ => (some none, acc)

theorem forIn_reqLoop (l : List Token) (acc : Array Char) :
    (forIn (m := Id) l ((none : Option (Option String)), acc) fun t s =>
        match t with
        | Token.literal '/' => pure (ForInStep.done (some none, s.snd))
        | Token.literal c =>
          if (c == '.') = true then pure (ForInStep.done (none, s.snd.push c))
          else pure (ForInStep.yield (none, s.snd.push c))
        | _ => pure (ForInStep.done (some none, s.snd))) = pure (reqLoop l acc) := by
  induction l generalizing acc with
  | nil => rfl
  | cons t ts ih =>
    cases t with
    | literal c =>
      by_cases h1 : c = '/'
      · subst h1; simp [reqLoop]
      · by_cases h2 : c = '.'
        · subst h2; simp [reqLoop]
        · simpa [reqLoop, h1, h2] using ih (acc.push c)
    | _ => simp [reqLoop]

theorem reqLoop_spec : ∀ (l : List Token) (acc : Array Char), '.' ∉ acc.toList →
    (reqLoop l acc).1 = none → (reqLoop l acc).2.back? = some '.' →
    ∃ (q : List Token) (rest : List Char), l = (rest.map Token.literal).reverse ++ .literal '.' :: q ∧
      '.' ∉ rest ∧ '/' ∉ rest ∧ (reqLoop l acc).2.toList = acc.toList ++ rest.reverse ++ ['.']
  | [], acc, hacc, h1, h2 => by
    exfalso
    simp only [reqLoop] at h2
    exact hacc (by simpa using Array.mem_of_back? h2)
  | t :: ts, acc, hacc, h1, h2 => by
    cases t with
    | literal c =>
      by_cases hs : c = '/'
      · subst hs; simp [reqLoop] at h1
      · by_cases hd : c = '.'
        · subst hd
          refine ⟨ts, [], by simp, by simp, by simp, ?_⟩
          simp [reqLoop]
        · have hb : (c == '.') = false := by simpa using hd
          simp only [reqLoop, hb, Bool.false_eq_true, ite_false] at h1 h2 ⊢
          obtain ⟨q, rest, hl, h3, h4, h5⟩ := reqLoop_spec ts (acc.push c)
            (by simp [hacc, Ne.symm hd]) h1 h2
          refine ⟨q, rest ++ [c], ?_, ?_, ?_, ?_⟩
          · rw [hl]; simp
          · simp [h3, Ne.symm hd]
          · simp [h4, Ne.symm hs]
          · rw [h5]; simp
    | _ => simp [reqLoop] at h1

theorem reqLoop_some : ∀ (l : List Token) (acc : Array Char) (r : Option String),
    (reqLoop l acc).1 = some r → r = none
  | [], acc, r, h => by simp [reqLoop] at h
  | t :: ts, acc, r, h => by
    cases t with
    | literal c =>
      by_cases hs : c = '/'
      · subst hs; simpa [reqLoop] using h.symm
      · by_cases hd : c = '.'
        · subst hd; simp [reqLoop] at h
        · have hb : (c == '.') = false := by simpa using hd
          simp only [reqLoop, hb, Bool.false_eq_true, ite_false] at h
          exact reqLoop_some ts _ r h
    | _ => simpa [reqLoop] using h.symm

theorem requiredExt_tokens (g : Glob) (ext : String) (h : g.requiredExt = some ext) :
    g.opts.caseInsensitive = false ∧ ∃ (pre : List Token) (rest : List Char),
      g.tokens.toList = pre ++ .literal '.' :: rest.map Token.literal ∧
      '.' ∉ rest ∧ '/' ∉ rest ∧ ext = String.ofList ('.' :: rest) := by
  unfold Glob.requiredExt at h
  split at h
  · simp at h
  · rename_i hci
    refine ⟨by simpa using hci, ?_⟩
    simp only [← Array.forIn_toList, Array.toList_reverse ] at h
    erw [forIn_reqLoop] at h
    have hr := reqLoop_spec g.tokens.toList.reverse #[] (by simp)
    have hs := reqLoop_some g.tokens.toList.reverse #[]
    generalize reqLoop g.tokens.toList.reverse #[] = r at h hr hs
    obtain ⟨o, acc⟩ := r
    simp only [Id.run, pure, bind] at h hr
    cases o with
    | some r' => simp at hs; simp [hs] at h
    | none =>
      by_cases hb : acc.back? = some '.'
      · obtain ⟨q, rest, hl, h3, h4, h5⟩ := hr rfl hb
        simp [hb] at h
        refine ⟨q.reverse, rest, ?_, h3, h4, ?_⟩
        · have := congrArg List.reverse hl
          simpa using this
        · rw [← h]
          have : acc.toList = rest.reverse ++ ['.'] := by simpa using h5
          simp [this]
      · simp [hb] at h

/-- A run of literals at the end of a token list consumes the last bytes of the match. -/
theorem matches_run_suffix (o : GlobOptions) (ho : o.caseInsensitive = false) (run : List Token)
    (lit : List UInt8) (hl : litBytes run = some lit) :
    ∀ (ts : List Token) (w : List UInt8), Matches o ts w → ∀ pre, ts = pre ++ run →
      ∃ w', w = w' ++ lit := by
  intro ts w hm
  induction hm with
  | nil =>
    intro pre hp
    have := (List.append_eq_nil_iff.mp hp.symm).2
    subst this
    simp only [litBytes, Option.some.injEq] at hl
    exact ⟨[], by simp [← hl]⟩
  | literal c w r ts h1 h2 ih =>
    intro pre hp
    cases pre with
    | nil =>
      simp only [List.nil_append] at hp
      have hm' : Matches o (run ++ []) (w ++ r) := by
        rw [List.append_nil, ← hp]; exact .literal c w r ts h1 h2
      obtain ⟨r', hr', hm0⟩ := matches_run_append o ho run [] lit hl _ hm'
      have := (matches_nil_iff o r').mp hm0
      subst this
      exact ⟨[], by simpa using hr'⟩
    | cons x pre' =>
      simp only [List.cons_append, List.cons.injEq] at hp
      obtain ⟨r', hr'⟩ := ih pre' hp.2
      exact ⟨w ++ r', by rw [hr', List.append_assoc]⟩
  | any b r ts h1 h2 ih =>
    intro pre hp
    cases pre with
    | nil => simp only [List.nil_append] at hp; subst hp; simp [litBytes] at hl
    | cons x pre' =>
      simp only [List.cons_append, List.cons.injEq] at hp
      obtain ⟨r', hr'⟩ := ih pre' hp.2
      exact ⟨b :: r', by rw [hr']; rfl⟩
  | zeroOrMore w r ts h1 h2 ih =>
    intro pre hp
    cases pre with
    | nil => simp only [List.nil_append] at hp; subst hp; simp [litBytes] at hl
    | cons x pre' =>
      simp only [List.cons_append, List.cons.injEq] at hp
      obtain ⟨r', hr'⟩ := ih pre' hp.2
      exact ⟨w ++ r', by rw [hr', List.append_assoc]⟩
  | recursivePrefix w r ts h1 h2 ih =>
    intro pre hp
    cases pre with
    | nil => simp only [List.nil_append] at hp; subst hp; simp [litBytes] at hl
    | cons x pre' =>
      simp only [List.cons_append, List.cons.injEq] at hp
      obtain ⟨r', hr'⟩ := ih pre' hp.2
      exact ⟨w ++ r', by rw [hr', List.append_assoc]⟩
  | recursiveSuffix w r ts h1 ih =>
    intro pre hp
    cases pre with
    | nil => simp only [List.nil_append] at hp; subst hp; simp [litBytes] at hl
    | cons x pre' =>
      simp only [List.cons_append, List.cons.injEq] at hp
      obtain ⟨r', hr'⟩ := ih pre' hp.2
      exact ⟨47 :: w ++ r', by rw [hr']; simp⟩
  | recursiveZeroOrMoreOne r ts h1 ih =>
    intro pre hp
    cases pre with
    | nil => simp only [List.nil_append] at hp; subst hp; simp [litBytes] at hl
    | cons x pre' =>
      simp only [List.cons_append, List.cons.injEq] at hp
      obtain ⟨r', hr'⟩ := ih pre' hp.2
      exact ⟨47 :: r', by rw [hr']; rfl⟩
  | recursiveZeroOrMore w r ts h1 ih =>
    intro pre hp
    cases pre with
    | nil => simp only [List.nil_append] at hp; subst hp; simp [litBytes] at hl
    | cons x pre' =>
      simp only [List.cons_append, List.cons.injEq] at hp
      obtain ⟨r', hr'⟩ := ih pre' hp.2
      exact ⟨47 :: w ++ 47 :: r', by rw [hr']; simp⟩
  | cls negated ranges b r ts h1 h2 ih =>
    intro pre hp
    cases pre with
    | nil => simp only [List.nil_append] at hp; subst hp; simp [litBytes] at hl
    | cons x pre' =>
      simp only [List.cons_append, List.cons.injEq] at hp
      obtain ⟨r', hr'⟩ := ih pre' hp.2
      exact ⟨b :: r', by rw [hr']; rfl⟩
  | alts alts b w ts h1 h2 h3 ih =>
    intro pre hp
    cases pre with
    | nil => simp only [List.nil_append] at hp; subst hp; simp [litBytes] at hl
    | cons x pre' =>
      simp only [List.cons_append, List.cons.injEq] at hp
      exact ih (b.toList ++ pre') (by rw [hp.2, List.append_assoc])
  | altsNone alts w ts h1 h2 ih =>
    intro pre hp
    cases pre with
    | nil => simp only [List.nil_append] at hp; subst hp; simp [litBytes] at hl
    | cons x pre' =>
      simp only [List.cons_append, List.cons.injEq] at hp
      exact ih pre' hp.2

theorem toUTF8_ofList (l : List Char) :
    (String.ofList l).toUTF8.data.toList = l.flatMap String.utf8EncodeChar := by
  simp [String.toUTF8, String.toByteArray_ofList, List.utf8Encode]

theorem litBytes_map_literal (l : List Char) :
    litBytes (l.map Token.literal) = some (l.flatMap String.utf8EncodeChar) := by
  induction l with
  | nil => rfl
  | cons c l ih => simp [litBytes, ih]

/-- No byte of the encoding of a character other than `.` is the byte `.`. -/
theorem not_dot_enc (c : Char) (hc : c ≠ '.') : (46 : UInt8) ∉ String.utf8EncodeChar c := by
  have ofNat_eq_47 (n : Nat) (h : (46 : UInt8) = UInt8.ofNat n) : n % 256 = 46 := by
    have := congrArg UInt8.toNat h
    rw [UInt8.toNat_ofNat] at this
    simpa using this.symm
  intro hmem
  apply hc
  have hlt := c.val.toNat_lt
  have hv : c.val.toNat = 46 := by
    unfold String.utf8EncodeChar at hmem
    dsimp only at hmem
    split at hmem
    · have := ofNat_eq_47 _ (List.mem_singleton.mp hmem)
      omega
    · split at hmem
      · rcases List.mem_cons.mp hmem with h | h
        · have := ofNat_eq_47 _ h; omega
        · have := ofNat_eq_47 _ (List.mem_singleton.mp h); omega
      · split at hmem
        · rcases List.mem_cons.mp hmem with h | h
          · have := ofNat_eq_47 _ h; omega
          · rcases List.mem_cons.mp h with h | h
            · have := ofNat_eq_47 _ h; omega
            · have := ofNat_eq_47 _ (List.mem_singleton.mp h); omega
        · rcases List.mem_cons.mp hmem with h | h
          · have := ofNat_eq_47 _ h; omega
          · rcases List.mem_cons.mp h with h | h
            · have := ofNat_eq_47 _ h; omega
            · rcases List.mem_cons.mp h with h | h
              · have := ofNat_eq_47 _ h; omega
              · have := ofNat_eq_47 _ (List.mem_singleton.mp h); omega
  exact Char.ext (UInt32.toNat_inj.mp (by simpa using hv))


/-- The byte `.` is 46. -/
theorem dot_toUInt8 : '.'.toUInt8 = 46 := by decide

/-- Necessary only: the strategy still runs the glob's regex. -/
theorem requiredExt_spec (g : Glob) (ext : String) (h : g.requiredExt = some ext) (p : ByteArray)
    (hp : HasName p) : GlobMatches g p → (Candidate.fromBytes p).ext = ext.toUTF8 := by
  intro hm
  obtain ⟨hci, pre, rest, htok, hd, hs, hext⟩ := requiredExt_tokens g ext h
  have hmem : Token.literal '.' ∈ g.tokens.toList := by rw [htok]; simp
  have hm' : Matches g.opts g.tokens.toList p.data.toList := by
    rcases hm with he | hm
    · rw [he] at hmem; simp at hmem
    · exact hm
  have hF47 : (47 : UInt8) ∉ rest.flatMap String.utf8EncodeChar := by
    simp only [List.mem_flatMap, not_exists, not_and]
    intro c hc
    exact not_sep_enc c (fun e => hs (e ▸ hc))
  have hF46 : (46 : UInt8) ∉ rest.flatMap String.utf8EncodeChar := by
    simp only [List.mem_flatMap, not_exists, not_and]
    intro c hc
    exact not_dot_enc c (fun e => hd (e ▸ hc))
  have hdot : String.utf8EncodeChar '.' = [46] := by decide
  have hE : ext.toUTF8.data.toList = 46 :: rest.flatMap String.utf8EncodeChar := by
    rw [hext, toUTF8_ofList]; simp [hdot]
  have hlit : litBytes (.literal '.' :: rest.map Token.literal) =
      some (46 :: rest.flatMap String.utf8EncodeChar) := by
    simp [litBytes, litBytes_map_literal, hdot]
  obtain ⟨w', hw'⟩ := matches_run_suffix g.opts hci _ _ hlit _ _ hm' pre htok
  generalize rest.flatMap String.utf8EncodeChar = F at *
  rw [ext_eq, basename_of_hasName p hp]
  obtain ⟨pre0, hp0, hpre0, h47⟩ := lastComponent_split p
  generalize hcdef : Pathutil.lastComponent p = c at *
  have hsuf : ∃ a', c.data.toList = a' ++ 46 :: F := by
    rcases List.append_eq_append_iff.mp (hp0.symm.trans hw') with ⟨a', -, hc⟩ | ⟨c', hp1, hE⟩
    · exact ⟨a', hc⟩
    · by_cases hc' : c' = []
      · subst hc'; exact ⟨[], by simpa using hE.symm⟩
      · exfalso
        have hne : pre0 ≠ [] := by rw [hp1]; simp [hc']
        have hl : pre0.getLast? = some 47 := hpre0.resolve_left hne
        rw [hp1] at hl
        have h1 := su_aux w' c' hc' 47 hl
        have h2 : (47 : UInt8) ∈ 46 :: F := by rw [hE]; exact List.mem_append_left _ h1
        rcases List.mem_cons.mp h2 with h3 | h3
        · exact absurd h3 (by decide)
        · exact hF47 h3
  obtain ⟨a', hc⟩ := hsuf
  have hsz : c.size = a'.length + (F.length + 1) := by
    have := congrArg List.length hc
    simp at this; omega
  have hbang : ∀ j (hj : j < c.size), c[j]! = c.data.toList[j]'(by simpa using hj) := by
    intro j hj
    rw [getElem!_pos c j hj]
    simp [ByteArray.getElem_eq_getElem_data]
  have hdrop : c.data.toList.drop (a'.length + 1) = F := by rw [hc]; simp
  have hfind : Pathutil.rfindByte c '.'.toUInt8 = some a'.length := by
    unfold Pathutil.rfindByte
    rw [dot_toUInt8, rfindByteBefore_eq_some]
    refine ⟨by omega, ?_, fun j hj hj' => ?_⟩
    · rw [hbang _ (by omega)]
      simp [hc]
    · rw [hbang j hj']
      intro hb
      apply hF46
      have hmem : c.data.toList[j]'(by simpa using hj') ∈ c.data.toList.drop (a'.length + 1) := by
        rw [List.mem_iff_getElem]
        refine ⟨j - (a'.length + 1), by simp; omega, ?_⟩
        rw [List.getElem_drop]
        congr 1; omega
      rw [hdrop] at hmem
      rw [← hb]; exact hmem
  have hce : c.isEmpty = false := by
    simp [ByteArray.isEmpty, hsz]
  unfold Pathutil.fileNameExt
  rw [hce, hfind]
  simp only [Bool.false_eq_true, ite_false, Option.map_some, Option.getD_some]
  refine ByteArray.ext (Array.toList_inj.mp ?_)
  rw [extract_toList, hE, ← hdrop, hc]
  simp

/-- info: 'Leangrep.Globset.requiredExt_tokens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms requiredExt_tokens

/-- info: 'Leangrep.Globset.requiredExt_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms requiredExt_spec

/-! ### P13.46: `Glob.ext` -/

theorem foldlM_ext_toList (l : List Token) (init s : String)
    (h : l.foldlM (fun lit t => match t with
        | Token.literal '.' | Token.literal '/' => none
        | Token.literal c => some (lit.push c)
        | _ => none) init = some s) :
    ∃ cs : List Char, l = cs.map Token.literal ∧ '.' ∉ cs ∧ '/' ∉ cs ∧
      s.toList = init.toList ++ cs := by
  induction l generalizing init with
  | nil =>
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨[], rfl, by simp, by simp, by simp⟩
  | cons t l ih =>
    cases t with
    | literal c =>
      by_cases h1 : c = '.'
      · subst h1; simp at h
      · by_cases h2 : c = '/'
        · subst h2; simp at h
        · simp only [List.foldlM_cons] at h
          simp only [Option.bind_eq_bind] at h
          obtain ⟨cs, hl, hd, hs, hr⟩ := ih (init.push c) h
          refine ⟨c :: cs, by simp [hl], ?_, ?_, ?_⟩
          · simp [hd, Ne.symm h1]
          · simp [hs, Ne.symm h2]
          · rw [hr]; simp
    | any => simp at h
    | zeroOrMore => simp at h
    | recursivePrefix => simp at h
    | recursiveSuffix => simp at h
    | recursiveZeroOrMore => simp at h
    | «class» _ _ => simp at h
    | alternates _ => simp at h

theorem ext_tokens (g : Glob) (ext : String) (h : g.ext = some ext) :
    g.opts.caseInsensitive = false ∧ ∃ (pre : List Token) (rest : List Char),
      (pre = [.recursivePrefix, .zeroOrMore] ∨ (pre = [.zeroOrMore] ∧ g.opts.literalSeparator = false)) ∧
      g.tokens.toList = pre ++ .literal '.' :: rest.map Token.literal ∧
      '.' ∉ rest ∧ '/' ∉ rest ∧ ext = String.ofList ('.' :: rest) := by
  unfold Glob.ext at h
  simp only [← Array.foldlM_toList] at h
  simp [guard, failure, Option.bind_eq_some_iff] at h
  generalize hT : g.tokens = T at h ⊢
  rcases T with ⟨l⟩
  obtain ⟨hci, ⟨x, hx⟩, ⟨hg1, hg2⟩, hg3, hfold⟩ := h
  refine ⟨hci, ?_⟩
  cases l with
  | nil => simp at hx
  | cons x0 l1 =>
    simp at hx; subst hx
    cases x0 with
    | recursivePrefix =>
      cases l1 with
      | nil => simp at hg1
      | cons y l2 =>
        cases y with
        | zeroOrMore =>
          cases l2 with
          | nil => simp at hg3
          | cons z l3 =>
            cases z with
            | literal c =>
              by_cases hc : c = '.'
              · subst hc
                simp at hg3 hfold
                obtain ⟨cs, hl, hd, hs, hr⟩ := foldlM_ext_toList _ _ _ hfold
                refine ⟨[.recursivePrefix, .zeroOrMore], cs, Or.inl rfl, by simp [hl], hd, hs, ?_⟩
                apply String.toList_injective
                simpa using hr
              · simp [hc] at hg3
            | _ => simp at hg3
        | _ => simp at hg1
    | zeroOrMore =>
      cases l1 with
      | nil => simp at hg3
      | cons z l3 =>
        cases z with
        | literal c =>
          by_cases hc : c = '.'
          · subst hc
            simp at hg2 hg3 hfold
            obtain ⟨cs, hl, hd, hs, hr⟩ := foldlM_ext_toList _ _ _ hfold
            refine ⟨[.zeroOrMore], cs, Or.inr ⟨rfl, hg2⟩, by simp [hl], hd, hs, ?_⟩
            apply String.toList_injective
            simpa using hr
          · simp [hc] at hg3
        | _ => simp at hg3
    | _ => simp at hg1

/-- A suffix of a path without `/` is a suffix of its last component. -/
theorem lastComponent_suffix (p : ByteArray) (E : List UInt8) (hE : (47 : UInt8) ∉ E)
    (hsuf : E <:+ p.data.toList) : ∃ a', (Pathutil.lastComponent p).data.toList = a' ++ E := by
  obtain ⟨w', hw'⟩ := hsuf
  obtain ⟨pre0, hp0, hpre0, -⟩ := lastComponent_split p
  rcases List.append_eq_append_iff.mp (hp0.symm.trans hw'.symm) with ⟨a', -, hc⟩ | ⟨c', hp1, hE'⟩
  · exact ⟨a', hc⟩
  · by_cases hc' : c' = []
    · subst hc'; exact ⟨[], by simpa using hE'.symm⟩
    · exfalso
      have hne : pre0 ≠ [] := by rw [hp1]; simp [hc']
      have hl : pre0.getLast? = some 47 := hpre0.resolve_left hne
      rw [hp1] at hl
      have h1 := su_aux w' c' hc' 47 hl
      exact hE (by rw [hE'] at *; exact List.mem_append_left _ h1)

/-- A path with a file name whose bytes end with `.` ++ `F` (no `.` and no `/` in `F`) has the
extension `.` ++ `F`: the last `.` of the file name is the one before `F`. -/
theorem ext_of_suffix (p : ByteArray) (hp : HasName p) (F : List UInt8) (hF47 : (47 : UInt8) ∉ F)
    (hF46 : (46 : UInt8) ∉ F) (hsuf : (46 :: F) <:+ p.data.toList) :
    (Candidate.fromBytes p).ext.data.toList = 46 :: F := by
  obtain ⟨a', hc⟩ := lastComponent_suffix p _ (by simp [hF47]) hsuf
  rw [ext_eq, basename_of_hasName p hp]
  generalize hcdef : Pathutil.lastComponent p = c at *
  have hsz : c.size = a'.length + (F.length + 1) := by
    have := congrArg List.length hc
    simp at this; omega
  have hbang : ∀ j (hj : j < c.size), c[j]! = c.data.toList[j]'(by simpa using hj) := by
    intro j hj
    rw [getElem!_pos c j hj]
    simp [ByteArray.getElem_eq_getElem_data]
  have hdrop : c.data.toList.drop (a'.length + 1) = F := by rw [hc]; simp
  have hfind : Pathutil.rfindByte c '.'.toUInt8 = some a'.length := by
    unfold Pathutil.rfindByte
    rw [dot_toUInt8, rfindByteBefore_eq_some]
    refine ⟨by omega, ?_, fun j hj hj' => ?_⟩
    · rw [hbang _ (by omega)]
      simp [hc]
    · rw [hbang j hj']
      intro hb
      apply hF46
      have hmem : c.data.toList[j]'(by simpa using hj') ∈ c.data.toList.drop (a'.length + 1) := by
        rw [List.mem_iff_getElem]
        refine ⟨j - (a'.length + 1), by simp; omega, ?_⟩
        rw [List.getElem_drop]
        congr 1; omega
      rw [hdrop] at hmem
      rw [← hb]; exact hmem
  have hce : c.isEmpty = false := by
    simp [ByteArray.isEmpty, hsz]
  unfold Pathutil.fileNameExt
  rw [hce, hfind]
  simp only [Bool.false_eq_true, ite_false, Option.map_some, Option.getD_some]
  rw [extract_toList, hc]
  simp

/-- The converse: a nonempty extension of a path is a suffix of its bytes. -/
theorem ext_suffix (p : ByteArray) (hp : HasName p) (X : List UInt8) (hX : X ≠ [])
    (h : (Candidate.fromBytes p).ext.data.toList = X) : X <:+ p.data.toList := by
  rw [ext_eq, basename_of_hasName p hp] at h
  obtain ⟨pre0, hp0, -, -⟩ := lastComponent_split p
  generalize Pathutil.lastComponent p = c at *
  unfold Pathutil.fileNameExt at h
  by_cases hce : c.isEmpty = true
  · simp [hce] at h
    exact absurd h hX
  · simp only [hce, Bool.false_eq_true, ite_false] at h
    cases hf : Pathutil.rfindByte c '.'.toUInt8 with
    | none => simp [hf] at h; exact absurd h hX
    | some i =>
      simp only [hf, Option.map_some, Option.getD_some] at h
      rw [extract_toList] at h
      exact ⟨pre0 ++ c.data.toList.take i, by rw [← h, hp0, List.append_assoc, List.take_append_drop]⟩

theorem ext_spec (g : Glob) (ext : String) (h : g.ext = some ext) (p : ByteArray) (hp : HasName p) :
    GlobMatches g p ↔ (Candidate.fromBytes p).ext = ext.toUTF8 := by
  obtain ⟨hci, pre, rest, hpre, htok, hd, hs, hext⟩ := ext_tokens g ext h
  have hF47 : (47 : UInt8) ∉ rest.flatMap String.utf8EncodeChar := by
    simp only [List.mem_flatMap, not_exists, not_and]
    intro c hc
    exact not_sep_enc c (fun e => hs (e ▸ hc))
  have hF46 : (46 : UInt8) ∉ rest.flatMap String.utf8EncodeChar := by
    simp only [List.mem_flatMap, not_exists, not_and]
    intro c hc
    exact not_dot_enc c (fun e => hd (e ▸ hc))
  have hdot : String.utf8EncodeChar '.' = [46] := by decide
  have hE : ext.toUTF8.data.toList = 46 :: rest.flatMap String.utf8EncodeChar := by
    rw [hext, toUTF8_ofList]; simp [hdot]
  have hlit : litBytes (.literal '.' :: rest.map Token.literal) =
      some (46 :: rest.flatMap String.utf8EncodeChar) := by
    simp [litBytes, litBytes_map_literal, hdot]
  have hn : g.tokens ≠ #[.recursivePrefix] := by
    intro e
    rw [e] at htok
    have := congrArg List.length htok
    rcases hpre with rfl | ⟨rfl, -⟩ <;> simp at this
  generalize rest.flatMap String.utf8EncodeChar = F at *
  have key : Matches g.opts g.tokens.toList p.data.toList ↔ (46 :: F) <:+ p.data.toList := by
    constructor
    · intro hm
      obtain ⟨w', hw'⟩ := matches_run_suffix g.opts hci _ _ hlit _ _ hm pre htok
      exact ⟨w', hw'.symm⟩
    · rintro ⟨w', hw'⟩
      have hrun : ∀ r, r = 46 :: F → Matches g.opts (.literal '.' :: rest.map Token.literal) r :=
        fun r hr => (matches_literals_iff g.opts hci _ _ _ hlit).mpr hr
      rw [htok]
      rcases hpre with rfl | ⟨rfl, hls⟩
      · rw [List.cons_append, List.cons_append, matches_recursivePrefix_cons_iff]
        obtain ⟨pre0, hp0, hpre0, h47⟩ := lastComponent_split p
        obtain ⟨a', hc⟩ := lastComponent_suffix p _ (by simp [hF47]) ⟨w', hw'⟩
        refine ⟨pre0, a' ++ 46 :: F, ?_, hpre0, ?_⟩
        · rw [hp0, hc]
        · rw [matches_zeroOrMore_cons_iff]
          refine ⟨a', 46 :: F, rfl, fun _ h47' => h47 ?_, hrun _ rfl⟩
          rw [hc]; exact List.mem_append_left _ h47'
          
      · rw [List.cons_append, matches_zeroOrMore_cons_iff]
        exact ⟨w', 46 :: F, hw'.symm, by simp [hls], hrun _ rfl⟩
  unfold GlobMatches
  rw [or_iff_right hn, key]
  constructor
  · intro hs'
    exact ByteArray.ext (Array.toList_inj.mp ((ext_of_suffix p hp F hF47 hF46 hs').trans hE.symm))
  · intro he
    exact ext_suffix p hp _ (by simp) (he ▸ hE)

/-- info: 'Leangrep.Globset.ext_tokens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ext_tokens

/-- info: 'Leangrep.Globset.ext_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ext_spec

/-! ### P13.48: `Glob.prefix`, keyed on the strategy -/

theorem foldlM_literal_toList (l : List Token) (init s : String)
    (h : l.foldlM (fun lit t => match t with
        | Token.literal c => some (lit.push c)
        | _ => none) init = some s) :
    ∃ cs : List Char, l = cs.map Token.literal ∧ s.toList = init.toList ++ cs := by
  induction l generalizing init with
  | nil =>
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨[], rfl, by simp⟩
  | cons t l ih =>
    cases t with
    | literal c =>
      simp only [List.foldlM_cons] at h
      obtain ⟨cs, hl, hs⟩ := ih (init.push c) h
      refine ⟨c :: cs, by simp [hl], ?_⟩
      rw [hs]; simp
    | any => simp at h
    | zeroOrMore => simp at h
    | recursivePrefix => simp at h
    | recursiveSuffix => simp at h
    | recursiveZeroOrMore => simp at h
    | «class» _ _ => simp at h
    | alternates _ => simp at h

/-- A run of literal tokens that `literalString` reads is its characters. -/
theorem literalString_toList (ts : Array Token) (s : String) (h : literalString ts = some s) :
    ts.toList = s.toList.map Token.literal := by
  unfold literalString at h
  rw [← Array.foldlM_toList] at h
  obtain ⟨cs, hl, hs⟩ := foldlM_literal_toList ts.toList "" s h
  rw [hl, hs]; simp

theorem foldlM_literal_of (f : String → Token → Option String)
    (hf : ∀ lit c, f lit (Token.literal c) = some (lit.push c)) (cs : List Char) (init : String) :
    (cs.map Token.literal).foldlM f init = some (String.ofList (init.toList ++ cs)) := by
  induction cs generalizing init with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.foldlM_cons, hf, Option.bind_eq_bind, Option.bind_some]
    rw [ih]
    simp

/-- A list of literal tokens is read by `literalString` as its characters. -/
theorem literalString_map_literal (cs : List Char) :
    literalString (cs.map Token.literal).toArray = some (String.ofList cs) := by
  unfold literalString
  rw [← Array.foldlM_toList]
  refine Eq.trans (foldlM_literal_of _ (fun _ _ => rfl) cs "") ?_
  simp

theorem prefix_tokens (g : Glob) (pre : String) (h : g.prefix = some pre) :
    g.opts.caseInsensitive = false ∧ pre ≠ "" ∧ ∃ lits : List Char,
      (g.tokens.toList = lits.map Token.literal ++ [.zeroOrMore] ∧ g.opts.literalSeparator = false ∧
        pre = String.ofList lits) ∨
      (g.tokens.toList = lits.map Token.literal ++ [.recursiveSuffix] ∧ pre = String.ofList (lits ++ ['/'])) ∨
      (g.tokens.toList = lits.map Token.literal ∧ pre = String.ofList lits) := by
  unfold Glob.prefix at h
  simp [guard, Option.bind_eq_some_iff] at h
  obtain ⟨hci, a, hb, hm⟩ := h
  refine ⟨hci, ?_⟩
  have hts := toList_of_back_eq _ _ hb
  have lit_eq : ∀ lit : String, (literalString g.tokens.pop = some lit) →
      g.tokens.pop.toList = lit.toList.map Token.literal := fun lit hl => literalString_toList _ _ hl
  have push_ne : ∀ lit : String, lit.push '/' ≠ "" := by
    intro lit he
    have := congrArg String.toList he
    simp at this
  have push_eq : ∀ lit : String, lit.push '/' = String.ofList (lit.toList ++ ['/']) := by
    intro lit
    apply String.toList_injective
    simp
  split at hm
  · by_cases hls : g.opts.literalSeparator = true
    · simp [hls] at hm
    · have hls' : g.opts.literalSeparator = false := by simpa using hls
      simp only [hls', Bool.false_eq_true, ↓reduceIte] at hm
      simp only [Option.bind_eq_some_iff] at hm
      obtain ⟨lit, hl, hne⟩ := hm
      by_cases he : lit = ""
      · simp [he] at hne
      · simp [he] at hne
        subst hne
        refine ⟨he, lit.toList, Or.inl ⟨?_, by simpa using hls, by simp⟩⟩
        rw [hts, lit_eq _ hl]
  · simp only [Option.bind_eq_some_iff, Option.some.injEq] at hm
    obtain ⟨lit, hl, hne⟩ := hm
    subst hne
    refine ⟨push_ne _, lit.toList, Or.inr (Or.inl ⟨?_, push_eq _⟩)⟩
    rw [hts, lit_eq _ hl]
  · simp only [Option.bind_eq_some_iff] at hm
    obtain ⟨lit, hl, hne⟩ := hm
    by_cases he : lit = ""
    · simp [he] at hne
    · simp [he] at hne
      subst hne
      have hlt := literalString_toList _ _ hl
      refine ⟨he, lit.toList, Or.inr (Or.inr ⟨hlt, by simp⟩)⟩

/-- `*` at the end, free to cross `/`: the glob matches exactly the paths that start with the literals. -/
theorem matches_zeroOrMore_prefix (o : GlobOptions) (ho : o.caseInsensitive = false)
    (hs : o.literalSeparator = false) (lits : List Char) (w : List UInt8) :
    Matches o (lits.map Token.literal ++ [.zeroOrMore]) w ↔
      (lits.flatMap String.utf8EncodeChar) <+: w := by
  constructor
  · intro hm
    obtain ⟨r, hw, hr⟩ := matches_run_append o ho _ _ _ (litBytes_map_literal lits) w hm
    exact ⟨r, hw.symm⟩
  · rintro ⟨r, rfl⟩
    refine matches_run_append_of o ho _ _ _ (litBytes_map_literal lits) r ?_
    rw [matches_zeroOrMore_cons_iff]
    exact ⟨r, [], by simp, by simp [hs], .nil⟩

/-- `/**` at the end: the glob matches exactly the paths that start with the literals and a `/`. -/
theorem matches_recursiveSuffix_prefix (o : GlobOptions) (ho : o.caseInsensitive = false)
    (lits : List Char) (w : List UInt8) :
    Matches o (lits.map Token.literal ++ [.recursiveSuffix]) w ↔
      (lits.flatMap String.utf8EncodeChar ++ [47]) <+: w := by
  constructor
  · intro hm
    obtain ⟨r, hw, hr⟩ := matches_run_append o ho _ _ _ (litBytes_map_literal lits) w hm
    rw [matches_recursiveSuffix_cons_iff] at hr
    obtain ⟨v, r', rfl, hr'⟩ := hr
    rw [matches_nil_iff] at hr'
    subst hr'
    exact ⟨v, by simp [hw]⟩
  · rintro ⟨r, rfl⟩
    have := matches_run_append_of o ho (lits.map Token.literal) [.recursiveSuffix] _
      (litBytes_map_literal lits) (47 :: r) (by
        rw [matches_recursiveSuffix_cons_iff]
        exact ⟨r, [], by simp, .nil⟩)
    simpa using this

/-- **Keyed on the strategy `GlobSet.new` dispatches on, not on `Glob.prefix`.** `Glob.prefix`
and `Glob.suffix` also answer for a glob that is all literals (`a` gives the prefix `a` and the
suffix `a`), where the claim is false (path `aa`; run: 3,936 and 3,590 failures keyed on the
extractor, 0 keyed on the strategy or with `g.literal = none`). It is the order of the cascade in
`MatchStrategy.new` (the literal strategies first) that makes the two strategies right. -/
theorem prefix_spec (g : Glob) (pre : String) (h : MatchStrategy.new g = .prefix pre) (p : ByteArray) :
    GlobMatches g p ↔ Strategy.startsWith pre.toUTF8 p = true := by
  have hp : g.prefix = some pre ∧ g.literal = none := by
    unfold MatchStrategy.new at h
    cases hbl : g.basenameLiteral with
    | some l => simp [hbl] at h
    | none =>
    cases hl : g.literal with
    | some l => simp [hbl, hl] at h
    | none =>
    cases he : g.ext with
    | some e => simp [hbl, hl, he] at h
    | none =>
    cases hp : g.prefix with
    | some q => simp [hbl, hl, he, hp] at h; exact ⟨by rw [h], rfl⟩
    | none =>
      simp only [hbl, hl, he, hp] at h
      repeat' split at h
      all_goals exact absurd h (by simp)
  obtain ⟨hpre, hlit⟩ := hp
  obtain ⟨hci, hne, lits, hsh⟩ := prefix_tokens g pre hpre
  rw [startsWith_iff]
  have s47 : String.utf8EncodeChar '/' = [47] := by decide
  unfold GlobMatches
  rcases hsh with ⟨ht, hls, rfl⟩ | ⟨ht, rfl⟩ | ⟨ht, rfl⟩
  · have hn : g.tokens ≠ #[.recursivePrefix] := by
      intro e; rw [e] at ht
      have := congrArg List.getLast? ht
      simp at this
    rw [or_iff_right hn, ht, matches_zeroOrMore_prefix _ hci hls, toUTF8_ofList]
  · have hn : g.tokens ≠ #[.recursivePrefix] := by
      intro e; rw [e] at ht
      have := congrArg List.getLast? ht
      simp at this
    rw [or_iff_right hn, ht, matches_recursiveSuffix_prefix _ hci, toUTF8_ofList,
      List.flatMap_append]
    simp [s47]
  · exfalso
    have hta : g.tokens = (lits.map Token.literal).toArray := Array.toList_inj.mp (by simpa using ht)
    have hls := literalString_map_literal lits
    rw [← hta] at hls
    have hne' : String.ofList lits ≠ "" := hne
    unfold Glob.literal at hlit
    simp [hci, hls, hne', guard] at hlit

/-- info: 'Leangrep.Globset.prefix_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prefix_spec

/-- `GlobSet.new` drops a strategy whose searcher is `none`; `RabinKarp.new` is `none` only for no
needles or an empty needle, and these never are empty. -/
theorem prefix_ne_empty (g : Glob) (pre : String) (h : g.prefix = some pre) : pre ≠ "" := by
  exact (prefix_tokens g pre h).2.1

/-- info: 'Leangrep.Globset.prefix_ne_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prefix_ne_empty


/-! ### P13.49: `Glob.suffix`, keyed on the strategy -/

theorem literalString_cons_nonliteral (t : Token) (l : List Token) (ht : ∀ c, t ≠ .literal c) :
    literalString (t :: l).toArray = none := by
  cases hh : literalString (t :: l).toArray with
  | none => rfl
  | some s =>
    have := literalString_toList _ _ hh
    cases hs : s.toList with
    | nil => simp [hs] at this
    | cons c cs => simp [hs] at this; exact absurd this.1 (ht c)

theorem suffix_tokens (g : Glob) (suf : String) (comp : Bool) (h : g.suffix = some (suf, comp)) :
    g.opts.caseInsensitive = false ∧ suf ≠ "" ∧ ∃ lits : List Char,
      (g.tokens.toList = lits.map Token.literal ∧ suf = String.ofList lits ∧ comp = false) ∨
      (g.tokens.toList = .zeroOrMore :: lits.map Token.literal ∧ g.opts.literalSeparator = false ∧
        suf = String.ofList lits ∧ comp = false) ∨
      (g.tokens.toList = .recursivePrefix :: lits.map Token.literal ∧ lits ≠ [] ∧
        suf = String.ofList ('/' :: lits) ∧ comp = true) ∨
      (g.tokens.toList = .recursivePrefix :: .zeroOrMore :: lits.map Token.literal ∧ g.opts.literalSeparator = false ∧
        suf = String.ofList lits ∧ comp = false) := by
  unfold Glob.suffix at h
  simp only [guard] at h
  generalize hT : g.tokens = T at h ⊢
  rcases T with ⟨l⟩
  cases l with
  | nil => simp at h
  | cons x0 l1 =>
    cases x0 with
    | recursivePrefix =>
      cases l1 with
      | nil => simp at h
      | cons y l2 =>
        cases y with
        | literal c =>
          simp [Option.bind_eq_some_iff] at h
          obtain ⟨hci, rest, hl, hne, hsuf, hcomp⟩ := h
          have ht := literalString_toList _ _ hl
          have hsuf' : suf = String.ofList ('/' :: rest.toList) := by
            rw [← hsuf]; apply String.toList_injective; simp
          have hne' : suf ≠ "" := by
            rw [hsuf']; intro he; have := congrArg String.toList he; simp at this
          refine ⟨hci, hne', rest.toList, Or.inr (Or.inr (Or.inl ⟨?_, ?_, hsuf', hcomp⟩))⟩
          · simpa using ht
          · intro he; apply hne; exact String.toList_eq_nil_iff.mp he
        | zeroOrMore =>
          simp [Option.bind_eq_some_iff] at h
          obtain ⟨hci, hls, rest, hl, hne, hsuf, hcomp⟩ := h
          have ht := literalString_toList _ _ hl
          have hrest : rest ≠ "" := hne.1
          have hs' : suf = String.ofList rest.toList := by rw [← hsuf]; simp
          refine ⟨hci, ?_, rest.toList, Or.inr (Or.inr (Or.inr ⟨?_, hls, hs', hcomp⟩))⟩
          · rw [← hsuf]; exact hrest
          · simpa using ht
        | any => simp [literalString_cons_nonliteral .any l2 (by simp)] at h
        | recursivePrefix => simp [literalString_cons_nonliteral .recursivePrefix l2 (by simp)] at h
        | recursiveSuffix => simp [literalString_cons_nonliteral .recursiveSuffix l2 (by simp)] at h
        | recursiveZeroOrMore => simp [literalString_cons_nonliteral .recursiveZeroOrMore l2 (by simp)] at h
        | «class» n r => simp [literalString_cons_nonliteral (.class n r) l2 (by simp)] at h
        | alternates a => simp [literalString_cons_nonliteral (.alternates a) l2 (by simp)] at h
    | zeroOrMore =>
      simp [Option.bind_eq_some_iff] at h
      obtain ⟨hci, hls, rest, hl, hne, hsuf, hcomp⟩ := h
      have ht := literalString_toList _ _ hl
      have hrest : rest ≠ "" := hne.1
      have hs' : suf = String.ofList rest.toList := by rw [← hsuf]; simp
      refine ⟨hci, ?_, rest.toList, Or.inr (Or.inl ⟨?_, hls, hs', hcomp⟩)⟩
      · rw [← hsuf]; exact hrest
      · simpa using ht
    | literal c =>
      simp [Option.bind_eq_some_iff] at h
      obtain ⟨hci, rest, hl, hne, hsuf, hcomp⟩ := h
      have ht := literalString_toList _ _ hl
      have hrest : rest ≠ "" := hne.1
      have hs' : suf = String.ofList rest.toList := by rw [← hsuf]; simp
      refine ⟨hci, ?_, rest.toList, Or.inl ⟨?_, hs', hcomp⟩⟩
      · rw [← hsuf]; exact hrest
      · simpa using ht
    | any => simp [literalString_cons_nonliteral .any l1 (by simp)] at h
    | recursiveSuffix => simp [literalString_cons_nonliteral .recursiveSuffix l1 (by simp)] at h
    | recursiveZeroOrMore => simp [literalString_cons_nonliteral .recursiveZeroOrMore l1 (by simp)] at h
    | «class» n r => simp [literalString_cons_nonliteral (.class n r) l1 (by simp)] at h
    | alternates a => simp [literalString_cons_nonliteral (.alternates a) l1 (by simp)] at h

/-- `*` (free to cross `/`) then literals: the glob matches exactly the paths that end with them. -/
theorem matches_star_suffix (o : GlobOptions) (ho : o.caseInsensitive = false)
    (hs : o.literalSeparator = false) (lits : List Char) (w : List UInt8) :
    Matches o (.zeroOrMore :: lits.map Token.literal) w ↔
      (lits.flatMap String.utf8EncodeChar) <:+ w := by
  constructor
  · intro hm
    obtain ⟨w', hw'⟩ := matches_run_suffix o ho _ _ (litBytes_map_literal lits) _ w hm [.zeroOrMore] rfl
    exact ⟨w', hw'.symm⟩
  · rintro ⟨w', rfl⟩
    rw [matches_zeroOrMore_cons_iff]
    exact ⟨w', _, rfl, by simp [hs], (matches_literals_iff o ho _ _ _ (litBytes_map_literal lits)).mpr rfl⟩

/-- `**/*` then literals, `*` free to cross `/`: the same. -/
theorem matches_recPrefix_star_suffix (o : GlobOptions) (ho : o.caseInsensitive = false)
    (hs : o.literalSeparator = false) (lits : List Char) (w : List UInt8) :
    Matches o (.recursivePrefix :: .zeroOrMore :: lits.map Token.literal) w ↔
      (lits.flatMap String.utf8EncodeChar) <:+ w := by
  constructor
  · intro hm
    obtain ⟨w', hw'⟩ := matches_run_suffix o ho _ _ (litBytes_map_literal lits) _ w hm
      [.recursivePrefix, .zeroOrMore] rfl
    exact ⟨w', hw'.symm⟩
  · intro h
    rw [matches_recursivePrefix_cons_iff]
    exact ⟨[], w, by simp, Or.inl rfl, (matches_star_suffix o ho hs lits w).mpr h⟩

/-- `**/` then literals: the path is the literals, or ends with `/` and then the literals. -/
theorem matches_recPrefix_lits (o : GlobOptions) (ho : o.caseInsensitive = false)
    (lits : List Char) (w : List UInt8) :
    Matches o (.recursivePrefix :: lits.map Token.literal) w ↔
      (47 :: lits.flatMap String.utf8EncodeChar) <:+ w ∨ w = lits.flatMap String.utf8EncodeChar := by
  rw [matches_recursivePrefix_cons_iff]
  constructor
  · rintro ⟨v, r, rfl, hv, hr⟩
    rw [matches_literals_iff o ho _ _ _ (litBytes_map_literal lits)] at hr
    subst hr
    rcases hv with rfl | hv
    · exact Or.inr (by simp)
    · obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hv
      exact Or.inl ⟨ys, by simp⟩
  · rintro (⟨w', rfl⟩ | rfl)
    · refine ⟨w' ++ [47], lits.flatMap String.utf8EncodeChar, by simp, Or.inr (by simp), ?_⟩
      exact (matches_literals_iff o ho _ _ _ (litBytes_map_literal lits)).mpr rfl
    · exact ⟨[], _, by simp, Or.inl rfl, (matches_literals_iff o ho _ _ _ (litBytes_map_literal lits)).mpr rfl⟩

theorem suffix_spec (g : Glob) (suf : String) (comp : Bool) (h : MatchStrategy.new g = .suffix suf comp) (p : ByteArray) :
    GlobMatches g p ↔ (Strategy.endsWith suf.toUTF8 p = true ∨ (comp = true ∧ p = (suf.drop 1).toString.toUTF8)) := by
  have hp : g.suffix = some (suf, comp) ∧ g.literal = none := by
    unfold MatchStrategy.new at h
    cases hbl : g.basenameLiteral with
    | some l => simp [hbl] at h
    | none =>
    cases hl : g.literal with
    | some l => simp [hbl, hl] at h
    | none =>
    cases he : g.ext with
    | some e => simp [hbl, hl, he] at h
    | none =>
    cases hq : g.prefix with
    | some q => simp [hbl, hl, he, hq] at h
    | none =>
    cases hs : g.suffix with
    | some sc =>
      simp [hbl, hl, he, hq, hs] at h
      obtain ⟨h1, h2⟩ := h
      subst h1; subst h2; exact ⟨rfl, rfl⟩
    | none =>
      simp only [hbl, hl, he, hq, hs] at h
      repeat' split at h
      all_goals exact absurd h (by simp)
  obtain ⟨hsuf, hlit⟩ := hp
  obtain ⟨hci, hne, lits, hsh⟩ := suffix_tokens g suf comp hsuf
  rw [endsWith_iff]
  have s47 : String.utf8EncodeChar '/' = [47] := by decide
  unfold GlobMatches
  rcases hsh with ⟨ht, rfl, rfl⟩ | ⟨ht, hls, rfl, rfl⟩ | ⟨ht, hl0, rfl, rfl⟩ | ⟨ht, hls, rfl, rfl⟩
  · exfalso
    have hta : g.tokens = (lits.map Token.literal).toArray := Array.toList_inj.mp (by simpa using ht)
    have hls := literalString_map_literal lits
    rw [← hta] at hls
    have hne' : String.ofList lits ≠ "" := hne
    unfold Glob.literal at hlit
    simp [hci, hls, hne', guard] at hlit
  · have hn : g.tokens ≠ #[.recursivePrefix] := by
      intro e; rw [e] at ht; simp at ht
    rw [or_iff_right hn, ht, matches_star_suffix _ hci hls, toUTF8_ofList]
    simp
  · have hn : g.tokens ≠ #[.recursivePrefix] := by
      intro e; rw [e] at ht
      have := congrArg List.length ht
      cases lits with
      | nil => exact hl0 rfl
      | cons c cs => simp at this
    have hd : ((String.ofList ('/' :: lits)).drop 1).toString = String.ofList lits := by
      apply String.toList_injective
      simp
    rw [or_iff_right hn, ht, matches_recPrefix_lits _ hci, hd, toUTF8_ofList,
      List.flatMap_cons, s47]
    simp only [List.singleton_append, true_and]
    refine or_congr_right ⟨fun e => ?_, fun e => ?_⟩
    · exact ByteArray.ext (Array.toList_inj.mp (e.trans (toUTF8_ofList lits).symm))
    · rw [e]; exact toUTF8_ofList lits
  · have hn : g.tokens ≠ #[.recursivePrefix] := by
      intro e; rw [e] at ht; simp at ht
    rw [or_iff_right hn, ht, matches_recPrefix_star_suffix _ hci hls, toUTF8_ofList]
    simp

/-- info: 'Leangrep.Globset.suffix_tokens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms suffix_tokens

/-- info: 'Leangrep.Globset.suffix_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms suffix_spec

theorem suffix_ne_empty (g : Glob) (suf : String) (comp : Bool) (h : g.suffix = some (suf, comp)) : suf ≠ "" := by
  exact (suffix_tokens g suf comp h).2.1

/-- info: 'Leangrep.Globset.suffix_ne_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms suffix_ne_empty

end Leangrep.Globset
