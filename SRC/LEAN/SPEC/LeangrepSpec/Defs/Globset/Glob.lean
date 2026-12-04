import CODE.Leangrep.Globset

/-!
Definitions the specs are stated with, moved here from `PROOF/LeangrepProofs/Globset/Glob.lean` (the proofs about them
stay there). Their names and namespaces are unchanged.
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

end Leangrep.Globset

namespace Leangrep.Globset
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

end Leangrep.Globset

namespace Leangrep.Globset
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

end Leangrep.Globset

namespace Leangrep.Globset
/-- The glob matches the path (the glob `**` alone matches everything). -/
def GlobMatches (g : Glob) (p : ByteArray) : Prop :=
  g.tokens = #[.recursivePrefix] ∨ Matches g.opts g.tokens.toList p.data.toList

end Leangrep.Globset

namespace Leangrep.Globset
/-- The paths the strategies are right about: empty, or with a file name (`Pathutil.fileName`
gives none to a path whose last component is `..`, as Rust's `file_name`). -/
def HasName (p : ByteArray) : Prop := p.isEmpty = true ∨ (Pathutil.fileName p).isSome = true

end Leangrep.Globset
