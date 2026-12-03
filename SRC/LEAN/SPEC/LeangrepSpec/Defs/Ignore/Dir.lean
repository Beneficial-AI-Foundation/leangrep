import CODE.Leangrep.Ignore.Dir

/-!
Definitions the specs are stated with, moved here from `PROOF/LeangrepProofs/Ignore/Dir.lean` (the proofs about them
stay there). Their names and namespaces are unchanged.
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

end Leangrep.Ignore
