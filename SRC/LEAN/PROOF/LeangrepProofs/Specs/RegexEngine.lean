import PROOF.LeangrepProofs.RegexAutomata.Hybrid.Search
import PROOF.LeangrepProofs.RegexAutomata.Hybrid.SearchRO
import PROOF.LeangrepProofs.RegexAutomata.Meta.Regex
import PROOF.LeangrepProofs.RegexAutomata.Meta.Strategy
import PROOF.LeangrepProofs.RegexAutomata.Nfa.Thompson.Compiler
import PROOF.LeangrepProofs.RegexAutomata.Nfa.Thompson.PikeVM
import SPEC.LeangrepSpec

/-! The proofs of the specs of `RegexEngine`: each is the theorem of the proof library that the spec
states, under the spec's name. -/

namespace LeangrepProofs

theorem regex_half_search_correct : LeangrepSpec.regex_half_search_correct :=
  @Leangrep.RegexAutomata.Meta.Regex.searchHalfWith_spec

theorem regex_is_match_correct : LeangrepSpec.regex_is_match_correct :=
  @Leangrep.RegexAutomata.Meta.Regex.isMatchWith_spec

theorem nfa_compiler_correct : LeangrepSpec.nfa_compiler_correct :=
  @Leangrep.RegexAutomata.Nfa.Thompson.Compiler.compile_spec

theorem pikevm_search_correct : LeangrepSpec.pikevm_search_correct :=
  @Leangrep.RegexAutomata.Nfa.Thompson.PikeVM.search_spec

theorem lazy_dfa_forward_search_correct : LeangrepSpec.lazy_dfa_forward_search_correct :=
  @Leangrep.RegexAutomata.Hybrid.DFA.trySearchFwd_spec

theorem impossible_search_check_sound : LeangrepSpec.impossible_search_check_sound :=
  @Leangrep.RegexAutomata.Meta.RegexInfo.isImpossible_spec

theorem core_search_falls_back : LeangrepSpec.core_search_falls_back :=
  @Leangrep.RegexAutomata.Meta.Core.search_eq_nofail

theorem core_half_search_falls_back : LeangrepSpec.core_half_search_falls_back :=
  @Leangrep.RegexAutomata.Meta.Core.searchHalf_eq_nofail

theorem core_is_match_falls_back : LeangrepSpec.core_is_match_falls_back :=
  @Leangrep.RegexAutomata.Meta.Core.isMatch_eq_nofail

theorem core_search_slots_falls_back : LeangrepSpec.core_search_slots_falls_back :=
  @Leangrep.RegexAutomata.Meta.Core.searchSlots_eq_nofail

theorem lazy_dfa_fast_scan_same : LeangrepSpec.lazy_dfa_fast_scan_same :=
  @Leangrep.RegexAutomata.Hybrid.scanFwdFast_eq

theorem lazy_dfa_fast_find_same : LeangrepSpec.lazy_dfa_fast_find_same :=
  @Leangrep.RegexAutomata.Hybrid.findFwdImpFast_eq

end LeangrepProofs
