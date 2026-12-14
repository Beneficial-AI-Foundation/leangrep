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

Which rule of a `.gitignore` file decides, by what its glob matches, and how the three sources of
ignore rules (overrides, ignore files, file types) combine to decide whether a path is searched.
-/

namespace Leangrep.Ignore.GitignoreBuilder
open Leangrep.Globset

/--PRIMARY SPEC
For the rules of a .gitignore file that leangrep has built with one glob for each rule (adding the
file's lines one by one adds one of each; that is read from the code, not proved), the rule that
decides whether a path is ignored is the last rule whose glob matches the path and that applies to
this kind of entry (a directory-only rule is skipped for a file); a deciding "!" rule makes this
file's answer a whitelist, and no such rule means this file has no answer. The path is relative to the file's directory and has a file name (or is empty). For
globs checked through their regular expression, this assumes that regular expression decides what the
glob matches (checked by tests, not proved). Turning a .gitignore line into its glob (anchoring a
leading "/", adding "**/" to a pattern without "/", a trailing "/" for directories only) is tested,
not proved.
-/
def _root_.LeangrepSpec.gitignore_matching_rule_decides : Prop :=
  ∀ (b : GitignoreBuilder) (gi : Gitignore) (hb : b.build = .ok gi) (hlen : b.builder.size = b.globs.size)
      (hre : ∀ i, i < b.builder.size → UsesRegex (MatchStrategy.new b.builder[i]!) → RegexAgrees b.builder[i]!)
      (path : String) (hp : HasName (Os.encode path)) (isDir : Bool),
    gi.matchedStripped path isDir =
      lastRule gi.globs (fun i => @decide (GlobMatches b.builder[i]! (Os.encode path)) (Classical.propDecidable _))
        isDir

end Leangrep.Ignore.GitignoreBuilder

namespace Leangrep.Ignore.Ignore
open Leangrep.Globset

/--PRIMARY SPEC
leangrep decides whether a path is ignored by combining its three sources of ignore rules this way:
an answer from the overrides (--glob and the like), when they give one, decides alone; otherwise an
ignore from the ignore files wins, then an ignore from the file types (--type), then a whitelist
from the file types, then a whitelist from the ignore files. A leading ./ is removed from the path
first. When none of the three answers, a hidden file is ignored unless --hidden is given (the check
the directory walk makes on each entry). What each source answers on its own (for the ignore files:
which files apply, from the directory and its parents, and in which order) is tested, not proved.
-/
def _root_.LeangrepSpec.ignore_sources_combine : Prop :=
  ∀ (self : Ignore) (path : String) (isDir : Bool),
    self.matched path isDir =
      (let p := (Pathutil.stripPrefix "./" path).getD path
      combine
        (if self.inner.overrides.isEmpty then .none else (self.inner.overrides.matched p isDir).map IgnoreMatch.override)
        (if self.hasAnyIgnoreRules then self.matchedIgnore p isDir else .none)
        (if self.inner.types.isEmpty then .none else (self.inner.types.matched p isDir).map IgnoreMatch.types)) ∧
    self.matchedDirEntry path isDir =
      (let m := self.matched path isDir
      if m.isNone && self.inner.opts.hidden && Pathutil.isHidden path then .ignore .hidden else m)

end Leangrep.Ignore.Ignore
