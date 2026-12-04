import PROOF.LeangrepProofs.RegexSyntax.Hir
import PROOF.LeangrepProofs.RegexSyntax.Hir.Interval
import PROOF.LeangrepProofs.RegexSyntax.Utf8
import SPEC.LeangrepSpec

/-! The proofs of the specs of `RegexMeaning`: each is the theorem of the proof library that the spec
states, under the spec's name. -/

namespace LeangrepProofs

theorem runnable_regex_semantics_agrees : LeangrepSpec.runnable_regex_semantics_agrees :=
  @Leangrep.RegexSyntax.Hir.matchEndsB_iff

theorem regex_properties_sound : LeangrepSpec.regex_properties_sound :=
  @Leangrep.RegexSyntax.Hir.props_sound

theorem byte_class_negation_exact : LeangrepSpec.byte_class_negation_exact :=
  @Leangrep.RegexSyntax.Hir.memB_negate

theorem char_class_negation : LeangrepSpec.char_class_negation :=
  @Leangrep.RegexSyntax.Hir.memU_negate

theorem char_class_negation_exact : LeangrepSpec.char_class_negation_exact :=
  @Leangrep.RegexSyntax.Hir.memU_negate_of_no_gapPair

theorem utf8_ranges_shape : LeangrepSpec.utf8_ranges_shape :=
  @Leangrep.RegexSyntax.Utf8.toArray_shape

theorem utf8_ranges_first : LeangrepSpec.utf8_ranges_first :=
  @Leangrep.RegexSyntax.Utf8.toArray_first

theorem utf8_ranges_last : LeangrepSpec.utf8_ranges_last :=
  @Leangrep.RegexSyntax.Utf8.toArray_last

theorem utf8_ranges_ordered : LeangrepSpec.utf8_ranges_ordered :=
  @Leangrep.RegexSyntax.Utf8.toArray_ordered

theorem utf8_ranges_exact : LeangrepSpec.utf8_ranges_exact :=
  @Leangrep.RegexSyntax.Utf8.toArray_accepts_iff

end LeangrepProofs
