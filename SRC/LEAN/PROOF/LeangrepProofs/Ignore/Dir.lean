import CODE.Leangrep.Ignore.Dir

/-!
# Proofs about `Leangrep/Ignore/Dir.lean` (PLAN.md P13.15)

How the three kinds of source combine in `Ignore.matched`: an override decides alone; otherwise any
"ignore" beats any "whitelist", ignore files before file types; of two whitelists the file type's
is kept. `matched_eq_combine` says `Ignore.matched` is `combine` of the three answers, with
`.none` for a source that has no rules; it does not look inside the three answers.
-/
namespace Leangrep.Ignore
open Leangrep.Globset

/-- How the three kinds of source combine: an override decides alone; otherwise any "ignore"
beats any "whitelist", ignore files before file types; of two whitelists the file type's is kept. -/
def combine (ov ig ty : Match IgnoreMatch) : Match IgnoreMatch :=
  if !ov.isNone then ov
  else if ig.isIgnore then ig
  else if ty.isIgnore then ty
  else if ty.isWhitelist then ty
  else if ig.isWhitelist then ig
  else .none

theorem Ignore.matched_eq_combine (self : Ignore) (path : String) (isDir : Bool) :
    self.matched path isDir =
      let p := (Pathutil.stripPrefix "./" path).getD path
      combine
        (if self.inner.overrides.isEmpty then .none else (self.inner.overrides.matched p isDir).map IgnoreMatch.override)
        (if self.hasAnyIgnoreRules then self.matchedIgnore p isDir else .none)
        (if self.inner.types.isEmpty then .none else (self.inner.types.matched p isDir).map IgnoreMatch.types) := by
  unfold Ignore.matched combine
  dsimp only
  generalize (Pathutil.stripPrefix "./" path).getD path = p
  generalize (self.inner.overrides.matched p isDir).map IgnoreMatch.override = ov
  generalize self.matchedIgnore p isDir = ig
  generalize (self.inner.types.matched p isDir).map IgnoreMatch.types = ty
  cases self.inner.overrides.isEmpty <;> cases self.hasAnyIgnoreRules <;> cases self.inner.types.isEmpty <;>
    cases ov <;> cases ig <;> cases ty <;> rfl

/-- info: 'Leangrep.Ignore.Ignore.matched_eq_combine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ignore.matched_eq_combine
