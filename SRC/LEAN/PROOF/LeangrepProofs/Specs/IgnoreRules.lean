import PROOF.LeangrepProofs.Ignore.Dir
import PROOF.LeangrepProofs.Ignore.Gitignore
import SPEC.LeangrepSpec

/-! The proofs of the specs of `IgnoreRules`: each is the theorem of the proof library that the spec
states, under the spec's name. -/

namespace LeangrepProofs

theorem gitignore_last_rule_decides : LeangrepSpec.gitignore_last_rule_decides :=
  @Leangrep.Ignore.Gitignore.matchedStripped_lastRule

theorem gitignore_matching_rule_decides : LeangrepSpec.gitignore_matching_rule_decides :=
  @Leangrep.Ignore.GitignoreBuilder.build_matchedStripped

theorem ignore_sources_combine : LeangrepSpec.ignore_sources_combine :=
  fun self path isDir => ⟨Leangrep.Ignore.Ignore.matched_eq_combine self path isDir, rfl⟩

end LeangrepProofs
