import PROOF.LeangrepProofs.Globset
import PROOF.LeangrepProofs.Globset.Glob
import SPEC.LeangrepSpec

/-! The proofs of the specs of `Globs`: each is the theorem of the proof library that the spec
states, under the spec's name. -/

namespace LeangrepProofs

theorem runnable_glob_semantics_agrees : LeangrepSpec.runnable_glob_semantics_agrees :=
  @Leangrep.Globset.matchesB_iff

theorem glob_literal_strategy : LeangrepSpec.glob_literal_strategy :=
  @Leangrep.Globset.literal_spec

theorem glob_basename_literal_strategy : LeangrepSpec.glob_basename_literal_strategy :=
  @Leangrep.Globset.basenameLiteral_spec

theorem glob_extension_strategy : LeangrepSpec.glob_extension_strategy :=
  @Leangrep.Globset.ext_spec

theorem glob_prefix_strategy : LeangrepSpec.glob_prefix_strategy :=
  @Leangrep.Globset.prefix_spec

theorem glob_suffix_strategy : LeangrepSpec.glob_suffix_strategy :=
  @Leangrep.Globset.suffix_spec

theorem glob_set_matches_exactly : LeangrepSpec.glob_set_matches_exactly :=
  @Leangrep.Globset.GlobSet.matchesCandidate_spec

end LeangrepProofs
