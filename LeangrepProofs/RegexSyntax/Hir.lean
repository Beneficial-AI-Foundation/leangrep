import Leangrep.RegexSyntax
import Leangrep.RegexAutomata.Util.Look
import LeangrepProofs.RegexSyntax.Hir.Interval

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

end Leangrep.RegexSyntax.Hir
