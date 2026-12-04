import PROOF.LeangrepProofs.AhoCorasick.Ahocorasick
import PROOF.LeangrepProofs.Memchr
import SPEC.LeangrepSpec

/-! The proofs of the specs of `ByteSearch`: each is the theorem of the proof library that the spec
states, under the spec's name. -/

namespace LeangrepProofs

theorem memchr_finds_first : LeangrepSpec.memchr_finds_first :=
  @Leangrep.Memchr.memchr_eq_some_iff

theorem memchr_none_when_absent : LeangrepSpec.memchr_none_when_absent :=
  @Leangrep.Memchr.memchr_eq_none_iff

theorem memchr2_finds_first : LeangrepSpec.memchr2_finds_first :=
  @Leangrep.Memchr.memchr2_eq_some_iff

theorem memchr3_finds_first : LeangrepSpec.memchr3_finds_first :=
  @Leangrep.Memchr.memchr3_eq_some_iff

theorem memrchr_finds_last : LeangrepSpec.memrchr_finds_last :=
  @Leangrep.Memchr.memrchr_eq_some_iff

theorem memrchr_none_when_absent : LeangrepSpec.memrchr_none_when_absent :=
  @Leangrep.Memchr.memrchr_eq_none_iff

theorem memrchr2_finds_last : LeangrepSpec.memrchr2_finds_last :=
  @Leangrep.Memchr.memrchr2_eq_some_iff

theorem memrchr3_finds_last : LeangrepSpec.memrchr3_finds_last :=
  @Leangrep.Memchr.memrchr3_eq_some_iff

theorem aho_corasick_finds_leftmost_first : LeangrepSpec.aho_corasick_finds_leftmost_first :=
  @Leangrep.AhoCorasick.AhoCorasick.find_spec

theorem aho_corasick_none_when_absent : LeangrepSpec.aho_corasick_none_when_absent :=
  @Leangrep.AhoCorasick.AhoCorasick.find_none_spec

theorem aho_corasick_same_as_rabin_karp : LeangrepSpec.aho_corasick_same_as_rabin_karp :=
  @Leangrep.AhoCorasick.AhoCorasick.find_eq_findAt

end LeangrepProofs
