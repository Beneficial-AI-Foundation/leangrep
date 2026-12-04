import PROOF.LeangrepProofs.GrepRegex.Config
import PROOF.LeangrepProofs.GrepRegex.Literal
import PROOF.LeangrepProofs.GrepRegex.NonMatching
import PROOF.LeangrepProofs.GrepRegex.Strip
import PROOF.LeangrepProofs.RegexAutomata.Meta.Literal
import PROOF.LeangrepProofs.RegexAutomata.Util.Prefilter
import SPEC.LeangrepSpec

/-! The proofs of the specs of `LiteralShortcuts`: each is the theorem of the proof library that the spec
states, under the spec's name. -/

namespace LeangrepProofs

theorem non_matching_bytes_sound : LeangrepSpec.non_matching_bytes_sound :=
  @Leangrep.GrepRegex.nonMatchingBytes_spec

theorem strip_byte_correct : LeangrepSpec.strip_byte_correct :=
  @Leangrep.GrepRegex.stripFromMatchAscii_spec

theorem no_match_contains_line_terminator : LeangrepSpec.no_match_contains_line_terminator :=
  @Leangrep.GrepRegex.ConfiguredHIR.new_lineTerminator

theorem prefix_literals_sound : LeangrepSpec.prefix_literals_sound :=
  @Leangrep.RegexAutomata.Util.Prefilter.prefixes_sound

theorem exact_prefix_literals_match : LeangrepSpec.exact_prefix_literals_match :=
  @Leangrep.RegexAutomata.Util.Prefilter.prefixes_exact

theorem inner_literals_sound : LeangrepSpec.inner_literals_sound :=
  @Leangrep.GrepRegex.Extractor.extractUntagged_sound

theorem prefilter_find_exact : LeangrepSpec.prefilter_find_exact :=
  @Leangrep.RegexAutomata.Util.Choice.find_exact

theorem prefilter_never_skips_occurrence : LeangrepSpec.prefilter_never_skips_occurrence :=
  @Leangrep.RegexAutomata.Util.Choice.find_sound_skip

theorem literal_alternation_extracted : LeangrepSpec.literal_alternation_extracted :=
  @Leangrep.RegexAutomata.Meta.alternationLiterals_spec

theorem literal_alternation_prefilter_built : LeangrepSpec.literal_alternation_prefilter_built :=
  @Leangrep.RegexAutomata.Meta.Pre.fromAlternationLiterals_spec

theorem literal_alternation_search_correct : LeangrepSpec.literal_alternation_search_correct :=
  @Leangrep.RegexAutomata.Meta.Pre.fromAlternationLiterals_find

end LeangrepProofs
