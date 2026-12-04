import SPEC.LeangrepSpec.Defs
import CODE.Leangrep
import CODE.Leangrep.AhoCorasick.Ahocorasick
import CODE.Leangrep.AhoCorasick.Automaton
import CODE.Leangrep.AhoCorasick.Dfa
import CODE.Leangrep.AhoCorasick.Nfa.Noncontiguous
import CODE.Leangrep.AhoCorasick.Packed.RabinKarp
import CODE.Leangrep.Core.Search
import CODE.Leangrep.Globset
import CODE.Leangrep.GrepRegex.Config
import CODE.Leangrep.GrepRegex.Literal
import CODE.Leangrep.GrepRegex.Matcher
import CODE.Leangrep.GrepRegex.NonMatching
import CODE.Leangrep.GrepRegex.Strip
import CODE.Leangrep.Ignore.Dir
import CODE.Leangrep.Ignore.Gitignore
import CODE.Leangrep.Memchr
import CODE.Leangrep.Printer.Summary
import CODE.Leangrep.Printer.Util
import CODE.Leangrep.RegexAutomata.Hybrid.Dfa
import CODE.Leangrep.RegexAutomata.Hybrid.Search
import CODE.Leangrep.RegexAutomata.Meta.Regex
import CODE.Leangrep.RegexAutomata.Meta.Strategy
import CODE.Leangrep.RegexAutomata.Nfa.Thompson.Builder
import CODE.Leangrep.RegexAutomata.Nfa.Thompson.Compiler
import CODE.Leangrep.RegexAutomata.Nfa.Thompson.LiteralTrie
import CODE.Leangrep.RegexAutomata.Nfa.Thompson.Nfa
import CODE.Leangrep.RegexAutomata.Nfa.Thompson.PikeVM
import CODE.Leangrep.RegexAutomata.Util.Alphabet
import CODE.Leangrep.RegexAutomata.Util.Determinize
import CODE.Leangrep.RegexAutomata.Util.Determinize.State
import CODE.Leangrep.RegexAutomata.Util.Look
import CODE.Leangrep.RegexAutomata.Util.Prefilter
import CODE.Leangrep.RegexAutomata.Util.Search
import CODE.Leangrep.RegexSyntax
import CODE.Leangrep.RegexSyntax.Hir
import CODE.Leangrep.RegexSyntax.Hir.Literal
import CODE.Leangrep.RegexSyntax.Utf8
import CODE.Leangrep.Searcher.Core
import CODE.Leangrep.Searcher.Lines
import CODE.Leangrep.Searcher.Sink

/-!
# What a pattern means

The definition of what a pattern matches, its executable twin used by the tests, the facts
leangrep computes about a pattern in advance, the character and byte sets of `[...]` classes, and
the translation of character ranges into UTF-8 byte ranges.
-/

namespace Leangrep.RegexSyntax.Hir
open Leangrep.RegexAutomata.Util.Look (LookMatcher)

/--PRIMARY SPEC
leangrep's executable description of what a pattern matches (the one its test suites run) agrees
exactly with the mathematical definition that all the other proofs use: a position is listed as the
end of a match exactly when the definition says the pattern matches up to there.
-/
def _root_.LeangrepSpec.runnable_regex_semantics_agrees : Prop :=
  ∀ (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (h : Hir) (s e : Nat),
    e ∈ matchEndsB lm hay hs h s ↔ Matches lm hay hs h s e

end Leangrep.RegexSyntax.Hir

namespace Leangrep.RegexSyntax.Hir

/--PRIMARY SPEC
Negating a set of bytes written in leangrep's standard form (as in [^abc] for raw bytes) gives
exactly the bytes that are not in the set.
-/
def _root_.LeangrepSpec.byte_class_negation_exact : Prop :=
  ∀ (a : IntervalSet ClassBytesRange) (ha : CanonB a.ranges) (x : UInt8),
    MemB a.negate.ranges x ↔ ¬ MemB a.ranges x

end Leangrep.RegexSyntax.Hir

namespace Leangrep.RegexSyntax.Hir

/--PRIMARY SPEC
Negating a set of characters written in leangrep's standard form gives exactly the characters that
are not in the set, when the set's ranges do not meet at the gap U+D800 to U+DFFF that no character
occupies.
-/
def _root_.LeangrepSpec.char_class_negation_exact : Prop :=
  ∀ (a : IntervalSet ClassUnicodeRange) (ha : CanonU a.ranges) (hg : ¬ GapPair a.ranges) (x : Char),
    MemU a.negate.ranges x ↔ ¬ MemU a.ranges x

end Leangrep.RegexSyntax.Hir

namespace Leangrep.RegexSyntax.Utf8
open Leangrep.RegexSyntax.Hir

/--PRIMARY SPEC
When leangrep turns a non-empty range of characters into byte patterns for the UTF-8 encoding, the
first pattern accepts the encoding of the first character of the range.
-/
def _root_.LeangrepSpec.utf8_ranges_first : Prop :=
  ∀ (lo hi : Char) (h : lo ≤ hi),
    ∃ s, (Utf8Sequences.new lo hi).toArray[0]? = some s ∧ Accepts s (enc lo)

end Leangrep.RegexSyntax.Utf8

namespace Leangrep.RegexSyntax.Utf8
open Leangrep.RegexSyntax.Hir

/--PRIMARY SPEC
When leangrep turns a non-empty range of characters into byte patterns for the UTF-8 encoding, the
last pattern accepts the encoding of the last character of the range.
-/
def _root_.LeangrepSpec.utf8_ranges_last : Prop :=
  ∀ (lo hi : Char) (h : lo ≤ hi),
    ∃ s, (Utf8Sequences.new lo hi).toArray.back? = some s ∧ Accepts s (enc hi)

end Leangrep.RegexSyntax.Utf8

namespace Leangrep.RegexSyntax.Utf8
open Leangrep.RegexSyntax.Hir

/--PRIMARY SPEC
When leangrep turns a range of characters into byte patterns for the UTF-8 encoding, consecutive
patterns are in increasing order in the way its state-machine builder requires (they share some
leading byte ranges and then the later one lies wholly after the earlier one).
-/
def _root_.LeangrepSpec.utf8_ranges_ordered : Prop :=
  ∀ (lo hi : Char),
    Ordered (Utf8Sequences.new lo hi).toArray

end Leangrep.RegexSyntax.Utf8
