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
# Ignore rules

How the rules of a `.gitignore` file, and the three sources of ignore rules (overrides, ignore files,
file types), decide whether a path is searched.
-/

namespace Leangrep.Ignore.Gitignore
open Leangrep.Globset

/--PRIMARY SPEC
In one .gitignore file, the rule that decides whether a path is ignored is the last rule that
matches it and that applies to this kind of entry (a directory-only rule is skipped for a file),
given a set of globs that reports exactly the matching rules in increasing order.
-/
def _root_.LeangrepSpec.gitignore_last_rule_decides : Prop :=
  ∀ (gi : Gitignore) (path : String) (isDir : Bool) (M : Nat → Bool) (hne : gi.isEmpty = false)
      (hmem : ∀ i, i ∈ (gi.set.matchesCandidate (.new path)).toList ↔ i < gi.globs.size ∧ M i = true)
      (hsorted : (gi.set.matchesCandidate (.new path)).toList.Pairwise (· < ·)),
    gi.matchedStripped path isDir = lastRule gi.globs M isDir

end Leangrep.Ignore.Gitignore

namespace Leangrep.Ignore.Ignore
open Leangrep.Globset

/--PRIMARY SPEC
leangrep decides whether a path is ignored by combining its three sources of ignore rules this way:
an override (from --glob and the like) decides alone; otherwise an ignore from the ignore files
wins, then an ignore from the file types (--type), then a whitelist from the file types, then a
whitelist from the ignore files. A leading ./ is removed from the path first.
-/
def _root_.LeangrepSpec.ignore_sources_combine : Prop :=
  ∀ (self : Ignore) (path : String) (isDir : Bool),
    self.matched path isDir =
      let p := (Pathutil.stripPrefix "./" path).getD path
      combine
        (if self.inner.overrides.isEmpty then .none else (self.inner.overrides.matched p isDir).map IgnoreMatch.override)
        (if self.hasAnyIgnoreRules then self.matchedIgnore p isDir else .none)
        (if self.inner.types.isEmpty then .none else (self.inner.types.matched p isDir).map IgnoreMatch.types)

end Leangrep.Ignore.Ignore
