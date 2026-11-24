import Leangrep.RegexAutomata.Hybrid.Search
import LeangrepProofs.Basic

/-!
# Proofs about `Leangrep/RegexAutomata/Hybrid/Search.lean` (PLAN.md P13.32)

`Search.scanFwd` follows the lazy DFA's table forward while the state is untagged and the transition is
known; `Search.scanFwdFast` is the same loop with the two lookups it makes (`DFA.nextStateUntagged`,
`ByteClasses.get`) written out, which is what `fwdLoop` calls. `scanFwdFast_eq` says they are equal.

Main theorem: `scanFwdFast_eq`. Helper: `scanFwdFast_eq_aux`.
-/
namespace Leangrep.RegexAutomata.Hybrid
open Leangrep.RegexAutomata.Hybrid.Search

theorem scanFwdFast_eq_aux (dfa : DFA) (cache : Cache) (hay : ByteArray) :
    ∀ (n stop pos : Nat) (sid : LazyStateID), stop - pos = n →
      scanFwdFast dfa.classes.classes cache.trans hay stop pos sid = scanFwd dfa cache hay stop pos sid := by
  intro n
  induction n with
  | zero =>
    intro stop pos sid hn
    rw [scanFwdFast, scanFwd]
    have : ¬ pos < stop := by omega
    simp [this]
  | succ n ih =>
    intro stop pos sid hn
    rw [scanFwdFast, scanFwd]
    have hp : pos < stop := by omega
    simp only [hp, ite_true]
    have key : dfa.nextStateUntagged cache sid hay[pos]! =
        cache.trans[sid.val.toNat + (dfa.classes.classes[hay[pos]!.toNat]!).toNat]! := rfl
    have key2 : (dfa.nextStateUntagged cache sid hay[pos]!).isTagged =
        decide ((dfa.nextStateUntagged cache sid hay[pos]!).val.toNat > LazyStateID.MAX) := rfl
    rw [key2, key]
    generalize cache.trans[sid.val.toNat + (dfa.classes.classes[hay[pos]!.toNat]!).toNat]! = nxt
    by_cases hg : nxt.val.toNat > LazyStateID.MAX
    · simp [hg]
    · simp only [hg, decide_false, Bool.false_eq_true, ite_false]
      exact ih stop (pos + 1) nxt (by omega)

/-- The loop `fwdLoop` calls, with the two lookups written out, is `scanFwd`. -/
theorem scanFwdFast_eq (dfa : DFA) (cache : Cache) (hay : ByteArray) (stop pos : Nat) (sid : LazyStateID) :
    scanFwdFast dfa.classes.classes cache.trans hay stop pos sid = scanFwd dfa cache hay stop pos sid :=
  scanFwdFast_eq_aux dfa cache hay _ stop pos sid rfl

/-- info: 'Leangrep.RegexAutomata.Hybrid.scanFwdFast_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms scanFwdFast_eq

end Leangrep.RegexAutomata.Hybrid
