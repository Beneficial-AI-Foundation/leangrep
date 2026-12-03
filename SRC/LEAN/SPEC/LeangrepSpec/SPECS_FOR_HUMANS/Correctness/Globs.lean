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
# Glob patterns

What a glob such as `*.rs` or `**/target` matches, the shortcuts leangrep uses for common kinds of
globs, and the set of globs that `--glob`, `--type` and ignore files are checked against.
-/

namespace Leangrep.Globset

/--PRIMARY SPEC
leangrep's executable description of what a glob pattern (as in *.rs) matches agrees exactly with
the mathematical definition the other proofs use, for every glob without {a,b} alternatives.
-/
def _root_.LeangrepSpec.runnable_glob_semantics_agrees : Prop :=
  ∀ (o : GlobOptions) (ts : List Token) (h : ∀ t, t ∈ ts → ∀ alts, t ≠ .alternates alts)
      (w : List UInt8),
    matchesB o ts w = true ↔ Matches o ts w

end Leangrep.Globset

namespace Leangrep.Globset.GlobSet
open RegexAutomata AhoCorasick.Packed

/--PRIMARY SPEC
For a set of globs leangrep has built, and a path that has a file name (or is empty), the set
reports exactly the globs that match the path, in increasing order without repeats. For globs
checked through their regular expression, this assumes that regular expression decides what the glob
matches (checked by tests, not proved).
-/
def _root_.LeangrepSpec.glob_set_matches_exactly : Prop :=
  ∀ (globs : Array Glob) (set : GlobSet) (h : GlobSet.new globs = .ok set)
      (hre : ∀ i, i < globs.size → UsesRegex (MatchStrategy.new globs[i]!) → RegexAgrees globs[i]!)
      (p : ByteArray) (hp : HasName p),
    (∀ i, i ∈ (set.matchesCandidate (Candidate.fromBytes p)).toList ↔ i < globs.size ∧ GlobMatches globs[i]! p) ∧
    (set.matchesCandidate (Candidate.fromBytes p)).toList.Pairwise (· < ·)

end Leangrep.Globset.GlobSet
