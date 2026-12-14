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
# The regular-expression engine

The regex engine's yes/no check (`is_match`), proved against the mathematical definition of what a pattern matches,
through every engine behind it. The engines themselves (the compiler to a state machine, the
PikeVM, the lazy DFA, the strategy that combines them) are supporting specs
(`SECONDARY_SPECS/RegexEngine.lean`).
-/

namespace Leangrep.RegexAutomata.Meta.Regex
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir
open Leangrep.RegexAutomata.Util.Look (LookMatcher)

/--PRIMARY SPEC
The regex engine's yes/no check (regex-automata's is_match), built with any settings that have
utf8_empty off and leftmost-first matching, as ripgrep's do, from well-formed patterns in their
parsed form (HIR), answers yes exactly when some pattern, read by its mathematical meaning (with ^,
$ and \b decided as leangrep's look-around matcher decides them), matches inside a valid search
window of the text up to its end that does not require the match to start at its beginning. This
covers its fast lazy DFA as well as its always-available PikeVM, and holds on every working memory
the regex's own unanchored searches create and reuse. leangrep's line search does not run this check
(see line_match_check_correct); leangrep runs it on the regular expressions of globs. It assumes
that the fast substring search (Two-Way) finds the same occurrences as the simple substring search,
and that the C code the compiled program runs in place of the byte and multi-text searches (libc's
memchr, leangrep's Teddy) returns what their Lean definitions return (both checked by tests, not
proved).
-/
def _root_.LeangrepSpec.regex_is_match_correct : Prop :=
  ∀ (cfg : Config) (hirs : Array Hir) (hwf : ∀ h ∈ hirs.toList, h.WF) (re : Regex)
      (hok : (Regex.builder.configure cfg).buildManyFromHir hirs = .ok re)
      (hutf8 : cfg.utf8Empty = false) (hkind : cfg.matchKind = .leftmostFirst) (htw : TwoWayAgrees)
      (input : Input) (hin : input.Valid) (hno : input.anchored = .no) (c : Cache)
      (hc : re.CacheOf c),
    ((re.isMatchWith input).run c).1 = true ↔
      ∃ pid s e, InputMatch (({} : LookMatcher).setLineTerminator cfg.lineTerminator) hirs input pid s e

end Leangrep.RegexAutomata.Meta.Regex
