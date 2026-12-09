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

/--SECONDARY SPEC
When leangrep treats a glob as a plain literal path, the glob matches a path exactly when the path
is that literal.
-/
def _root_.LeangrepSpec.glob_literal_strategy : Prop :=
  ∀ (g : Glob) (lit : String) (h : g.literal = some lit) (p : ByteArray),
    GlobMatches g p ↔ p = lit.toUTF8

end Leangrep.Globset

namespace Leangrep.Globset

/--SECONDARY SPEC
When leangrep treats a glob of the form **/name as a file-name literal, the glob matches a path that
has a file name (or the empty path) exactly when the path's file name is that name.
-/
def _root_.LeangrepSpec.glob_basename_literal_strategy : Prop :=
  ∀ (g : Glob) (lit : String) (h : g.basenameLiteral = some lit) (p : ByteArray) (hp : HasName p),
    GlobMatches g p ↔ (Candidate.fromBytes p).basename = lit.toUTF8

end Leangrep.Globset

namespace Leangrep.Globset

/--SECONDARY SPEC
When leangrep treats a glob of the form *.ext as an extension check, the glob matches a path that
has a file name (or the empty path) exactly when the path's extension is that extension.
-/
def _root_.LeangrepSpec.glob_extension_strategy : Prop :=
  ∀ (g : Glob) (ext : String) (h : g.ext = some ext) (p : ByteArray) (hp : HasName p),
    GlobMatches g p ↔ (Candidate.fromBytes p).ext = ext.toUTF8

end Leangrep.Globset

namespace Leangrep.Globset

/--SECONDARY SPEC
When leangrep files a glob under its prefix strategy, the glob matches a path exactly when the path
starts with that prefix.
-/
def _root_.LeangrepSpec.glob_prefix_strategy : Prop :=
  ∀ (g : Glob) (pre : String) (h : MatchStrategy.new g = .prefix pre) (p : ByteArray),
    GlobMatches g p ↔ Strategy.startsWith pre.toUTF8 p = true

end Leangrep.Globset

namespace Leangrep.Globset

/--SECONDARY SPEC
When leangrep files a glob under its suffix strategy, the glob matches a path exactly when the path
ends with that suffix, or, for a suffix that starts at a path component, the path is that suffix
without its leading slash.
-/
def _root_.LeangrepSpec.glob_suffix_strategy : Prop :=
  ∀ (g : Glob) (suf : String) (comp : Bool) (h : MatchStrategy.new g = .suffix suf comp)
      (p : ByteArray),
    GlobMatches g p ↔ (Strategy.endsWith suf.toUTF8 p = true ∨ (comp = true ∧ p = (suf.drop 1).toString.toUTF8))

end Leangrep.Globset

namespace Leangrep.Globset

/--SECONDARY SPEC
leangrep's executable description of what a glob pattern (as in *.rs) matches agrees exactly with
the mathematical definition the other proofs use, for every glob without {a,b} alternatives.
-/
def _root_.LeangrepSpec.runnable_glob_semantics_agrees : Prop :=
  ∀ (o : GlobOptions) (ts : List Token) (h : ∀ t, t ∈ ts → ∀ alts, t ≠ .alternates alts)
      (w : List UInt8),
    matchesB o ts w = true ↔ Matches o ts w

end Leangrep.Globset
