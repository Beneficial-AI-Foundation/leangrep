import CODE.Leangrep.Ignore.Gitignore

/-!
Definitions the specs are stated with, moved here from `PROOF/LeangrepProofs/Ignore/Gitignore.lean` (the proofs about them
stay there). Their names and namespaces are unchanged.
-/

namespace Leangrep.Ignore
open Leangrep.Globset
/-- gitignore's rule selection, with no glob set in it: of the rules that match (`M i`) and are
allowed on this kind of entry, the last one decides. -/
def lastRule (rules : Array Gitignore.Glob) (M : Nat → Bool) (isDir : Bool) : Match Gitignore.Glob :=
  match (List.range rules.size).reverse.find? fun i => M i && (!rules[i]!.isOnlyDir || isDir) with
  | none => .none
  | some i => if rules[i]!.isWhitelist then .whitelist rules[i]! else .ignore rules[i]!

end Leangrep.Ignore
