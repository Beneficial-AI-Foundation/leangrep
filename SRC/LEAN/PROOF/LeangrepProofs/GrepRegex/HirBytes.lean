import PROOF.LeangrepProofs.GrepRegex.NonMatching

/-!
# The bytes an HIR can consume (PLAN.md P20.20b)

`HirBytes P h`: every byte any leaf of `h` can consume (a literal's bytes, a byte class's members, the UTF-8 bytes of a
Unicode class's scalar values; looks and `empty` consume none) satisfies `P`. It is the one new idea of P20.20b to P20.20e,
for `RegexMatcher.Built.fast`'s byte clause of grep-regex `matcher.rs` (built from `config.rs` and `literal.rs`: see
`LeangrepProofs/GrepRegex/Build.lean`). It is syntactic on purpose: an extracted literal can be unreachable (`a\bb`), and the
byte clause still has to hold of it. `HirBytes.matches` says every byte of a match satisfies `P`: by recursion on
`Matches`, `MatchesSeq` and `MatchesRep` (`matches_aux`, `seq_aux`, `rep_aux`), a literal's bytes through `bytesAt_get`
(P20.5).
-/

namespace Leangrep.GrepRegex
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir Leangrep.RegexAutomata
open Leangrep.RegexAutomata.Util.Look (LookMatcher)

/-- Every byte a leaf of the HIR can consume satisfies `P` (the leaves' literal bytes, a byte class's members, the UTF-8
bytes of a Unicode class's scalar values). Looks and `empty` consume none. -/
inductive HirBytes (P : UInt8 → Prop) : Hir → Prop
  | empty (p : Properties) : HirBytes P ⟨.empty, p⟩
  | look (l : Look) (p : Properties) : HirBytes P ⟨.look l, p⟩
  | literal (lit : Hir.Literal) (p : Properties) (h : ∀ x ∈ lit.bytes.data.toList, P x) : HirBytes P ⟨.literal lit, p⟩
  | classBytes (cls : ClassBytes) (p : Properties) (h : ∀ b, cls.Has b → P b) : HirBytes P ⟨.class (.bytes cls), p⟩
  | classUnicode (cls : ClassUnicode) (p : Properties) (h : ∀ c, cls.Has c → ∀ x ∈ String.utf8EncodeChar c, P x) :
      HirBytes P ⟨.class (.unicode cls), p⟩
  | repetition (rep : Repetition) (p : Properties) (h : HirBytes P rep.sub) : HirBytes P ⟨.repetition rep, p⟩
  | capture (cap : Capture) (p : Properties) (h : HirBytes P cap.sub) : HirBytes P ⟨.capture cap, p⟩
  | concat (subs : Array Hir) (p : Properties) (h : ∀ x ∈ subs.toList, HirBytes P x) : HirBytes P ⟨.concat subs, p⟩
  | alternation (subs : Array Hir) (p : Properties) (h : ∀ x ∈ subs.toList, HirBytes P x) :
      HirBytes P ⟨.alternation subs, p⟩

mutual
theorem HirBytes.matches_aux (P : UInt8 → Prop) {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {h : Hir} {s e : Nat}
    (hm : Matches lm hay hs h s e) : HirBytes P h → ∀ j, s ≤ j → j < e → P hay[j]! :=
  match hm with
  | .empty _ _ => fun _ j h1 h2 => by omega
  | .literal lit _ _ hba => fun hb j h1 h2 => by
    cases hb with
    | literal _ _ hp =>
      have hk : j - s < lit.bytes.data.toList.length := by
        rw [Array.length_toList]; change j - s < lit.bytes.size; omega
      have := bytesAt_get hba (j - s) hk
      rw [show s + (j - s) = j by omega] at this
      rw [this]
      exact hp _ (List.getElem_mem hk)
  | .classBytes cls _ _ b hba hc => fun hb j h1 h2 => by
    cases hb with
    | classBytes _ _ hp =>
      have hj : j = s := by omega
      subst hj
      have := bytesAt_get hba 0 (by simp)
      simp only [Nat.add_zero] at this
      rw [this]
      exact hp b hc
  | .classUnicode cls _ _ c hba hc => fun hb j h1 h2 => by
    cases hb with
    | classUnicode _ _ hp =>
      have hk : j - s < (String.utf8EncodeChar c).length := by omega
      have := bytesAt_get hba (j - s) hk
      rw [show s + (j - s) = j by omega] at this
      rw [this]
      exact hp c hc _ (List.getElem_mem hk)
  | .look _ _ _ _ => fun _ j h1 h2 => by omega
  | .repetition _ _ _ _ _ _ _ hr => fun hb => by
    cases hb with
    | repetition _ _ hp => exact HirBytes.rep_aux P hr hp
  | .capture _ _ _ _ hc => fun hb => by
    cases hb with
    | capture _ _ hp => exact HirBytes.matches_aux P hc hp
  | .concat _ _ _ _ hq => fun hb => by
    cases hb with
    | concat _ _ hp => exact HirBytes.seq_aux P hq hp
  | .alternation _ _ _ _ x hx hx' => fun hb => by
    cases hb with
    | alternation _ _ hp => exact HirBytes.matches_aux P hx' (hp x hx)
theorem HirBytes.seq_aux (P : UInt8 → Prop) {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {l : List Hir} {s e : Nat}
    (hm : MatchesSeq lm hay hs l s e) : (∀ x ∈ l, HirBytes P x) → ∀ j, s ≤ j → j < e → P hay[j]! :=
  match hm with
  | .nil _ => fun _ j h1 h2 => by omega
  | .cons x xs s m e h1 h2 => fun hb j hj1 hj2 => by
    by_cases hjm : j < m
    · exact HirBytes.matches_aux P h1 (hb x (List.mem_cons_self ..)) j hj1 hjm
    · exact HirBytes.seq_aux P h2 (fun y hy => hb y (List.mem_cons_of_mem _ hy)) j (by omega) hj2
theorem HirBytes.rep_aux (P : UInt8 → Prop) {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {x : Hir} {n s e : Nat}
    (hm : MatchesRep lm hay hs x n s e) : HirBytes P x → ∀ j, s ≤ j → j < e → P hay[j]! :=
  match hm with
  | .zero _ _ => fun _ j h1 h2 => by omega
  | .succ _ n s m e h1 h2 => fun hb j hj1 hj2 => by
    by_cases hjm : j < m
    · exact HirBytes.matches_aux P h1 hb j hj1 hjm
    · exact HirBytes.rep_aux P h2 hb j (by omega) hj2
end

/-- What `HirBytes` says of a match (the bytes of every match of the HIR satisfy `P`): gives `Built.lineTerm` from d3. -/
theorem HirBytes.matches (P : UInt8 → Prop) (h : Hir) (hb : HirBytes P h) (lm : LookMatcher) (hay : ByteArray)
    (hs s e : Nat) (hm : Matches lm hay hs h s e) : ∀ j, s ≤ j → j < e → P hay[j]! := by
  exact HirBytes.matches_aux P hm hb

/-- info: 'Leangrep.GrepRegex.HirBytes.matches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HirBytes.matches

end Leangrep.GrepRegex
