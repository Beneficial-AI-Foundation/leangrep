import PROOF.LeangrepProofs.GrepRegex.Matcher
import PROOF.LeangrepProofs.Specs.Lines
import SPEC.LeangrepSpec

/-! The proofs of the specs of `LineMatching`: each is the theorem of the proof library that the spec
states, under the spec's name. -/

namespace LeangrepProofs

theorem candidate_line_search_correct : LeangrepSpec.candidate_line_search_correct :=
  ⟨@Leangrep.GrepRegex.RegexMatcher.findCandidateLineWindow_spec, scan_candidate_lines_same⟩

theorem line_match_check_correct : LeangrepSpec.line_match_check_correct :=
  @Leangrep.GrepRegex.RegexMatcher.shortestMatchAt_spec

theorem matcher_built_from_patterns : LeangrepSpec.matcher_built_from_patterns :=
  @Leangrep.GrepRegex.RegexMatcherBuilder.buildMany_built

end LeangrepProofs
