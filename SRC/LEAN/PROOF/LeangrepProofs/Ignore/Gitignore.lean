import CODE.Leangrep.Ignore.Gitignore
import PROOF.LeangrepProofs.Basic

/-!
# Proofs about `Leangrep/Ignore/Gitignore.lean` (PLAN.md P13.15)

One gitignore file's precedence rule: of the globs that match a path, the last one allowed on this
kind of entry (a directory-only rule is skipped for a file) decides. Main theorems, in plain words:

* `matchedStripped_spec`: `Gitignore.matchedStripped` is a `find?` over the reversed list of
  indices that `GlobSet.matchesCandidate` returns (the `for` loop with an early `return` of the
  port, read by `forIn_return_find`).
* `matchedStripped_lastRule`: `matchedStripped` is `lastRule`, the rule selection written with no
  glob set in it, for any glob set that returns the matching indices in ascending order. What the
  set must return is `GlobSet.matchesCandidate_spec` (P13.56, after P13.45 to P13.55).

Not proved here: the glob set itself (that is the glob half of P13.15), and that each rule's glob
matches what gitignore says it should (the glob's regex is a tested hypothesis, P13.17).
-/
namespace Leangrep.Ignore
open Leangrep.Globset

/-- An early-return loop over a list, in the form `do` notation gives it in `Id`: it is a `find?`. -/
theorem forIn_return_find {α β : Type} (l : List α) (p : α → Bool) (f : α → β) :
    (forIn (m := Id) l ((none : Option β), ()) fun x _ =>
        if p x = true then pure (ForInStep.done (some (f x), ())) else pure (ForInStep.yield (none, ()))) =
      pure ((l.find? p).map f, ()) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : p a
    · simp [h]
    · simp [h, ih]

/-- One file's rules: of the globs that match, the last one allowed on this kind of entry decides. -/
theorem Gitignore.matchedStripped_spec (gi : Gitignore) (path : String) (isDir : Bool) (hne : !gi.isEmpty) :
    gi.matchedStripped path isDir =
      match ((gi.set.matchesCandidate (.new path)).toList.reverse.find? fun i =>
          !gi.globs[i]!.isOnlyDir || isDir) with
      | none => .none
      | some i => if gi.globs[i]!.isWhitelist then .whitelist gi.globs[i]! else .ignore gi.globs[i]! := by
  have hne' : gi.isEmpty = false := by simpa using hne
  unfold Gitignore.matchedStripped
  simp only [hne', Bool.false_eq_true, ite_false]
  rw [← Array.forIn_toList, Array.toList_reverse]
  have key := forIn_return_find (gi.set.matchesCandidate (Candidate.new path)).toList.reverse
    (fun i => !gi.globs[i]!.isOnlyDir || isDir)
    (fun i => if gi.globs[i]!.isWhitelist = true then Match.whitelist gi.globs[i]! else Match.ignore gi.globs[i]!)
  simp only [key]
  cases List.find? (fun i => !gi.globs[i]!.isOnlyDir || isDir)
      (gi.set.matchesCandidate (Candidate.new path)).toList.reverse <;> rfl

/-- info: 'Leangrep.Ignore.Gitignore.matchedStripped_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Gitignore.matchedStripped_spec

/-- gitignore's rule selection, with no glob set in it: of the rules that match (`M i`) and are
allowed on this kind of entry, the last one decides. -/
def lastRule (rules : Array Gitignore.Glob) (M : Nat → Bool) (isDir : Bool) : Match Gitignore.Glob :=
  match (List.range rules.size).reverse.find? fun i => M i && (!rules[i]!.isOnlyDir || isDir) with
  | none => .none
  | some i => if rules[i]!.isWhitelist then .whitelist rules[i]! else .ignore rules[i]!

/-- **Primary.** `matchedStripped` is `lastRule`, for any glob set that returns the matching
indices in ascending order: nothing else about the glob set is observed. -/
theorem Gitignore.matchedStripped_lastRule (gi : Gitignore) (path : String) (isDir : Bool) (M : Nat → Bool)
    (hne : gi.isEmpty = false)
    (hmem : ∀ i, i ∈ (gi.set.matchesCandidate (.new path)).toList ↔ i < gi.globs.size ∧ M i = true)
    (hsorted : (gi.set.matchesCandidate (.new path)).toList.Pairwise (· < ·)) :
    gi.matchedStripped path isDir = lastRule gi.globs M isDir := by
  have hne' : (!gi.isEmpty) = true := by simp [hne]
  rw [Gitignore.matchedStripped_spec gi path isDir hne']
  have hR : (List.range gi.globs.size).filter M = (gi.set.matchesCandidate (.new path)).toList := by
    refine List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun a b _ _ h1 h2 => Nat.le_antisymm h1 h2) ?_ ?_ ?_
    · exact (List.pairwise_lt_range.filter M).imp Nat.le_of_lt
    · exact hsorted.imp Nat.le_of_lt
    · refine (List.perm_ext_iff_of_nodup ?_ ?_).2 ?_
      · exact (List.pairwise_lt_range.filter M).imp Nat.ne_of_lt
      · exact hsorted.imp Nat.ne_of_lt
      · intro a
        simp [hmem a]
  have hfind : (gi.set.matchesCandidate (.new path)).toList.reverse.find? (fun i => !gi.globs[i]!.isOnlyDir || isDir) =
      (List.range gi.globs.size).reverse.find? fun i => M i && (!gi.globs[i]!.isOnlyDir || isDir) := by
    rw [← hR, ← List.filter_reverse, List.find?_filter]
    simp
  rw [hfind]
  unfold lastRule
  rfl

/-- info: 'Leangrep.Ignore.Gitignore.matchedStripped_lastRule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Gitignore.matchedStripped_lastRule
