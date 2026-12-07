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

The engines behind the matcher: the compiler to a state machine (NFA), the always-available PikeVM,
the fast lazy DFA, the strategy that combines them, and the quick check that a search cannot succeed.
Each is proved against the same definition of what a pattern matches.
-/

namespace Leangrep.RegexAutomata.Meta.Regex
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir
open Leangrep.RegexAutomata.Util.Look (LookMatcher)

/--PRIMARY SPEC
leangrep's top-level yes/no regular-expression check, built from well-formed patterns with ripgrep's
settings, answers yes exactly when some pattern matches inside a valid search window of the text up to its
end that does not require the match to start at its beginning. This holds on every working memory the search's own
operations create and reuse, and assumes that the fast single-word search agrees with the simple
word search (checked by tests, not proved).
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

namespace Leangrep.RegexAutomata.Nfa.Thompson.PikeVM
open Util
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir

/--PRIMARY SPEC
leangrep's always-available search engine (the PikeVM), built for first-match-wins from a
well-formed state machine of at most the allowed number of states, with byte-level (not
character-level) empty matches: its working memory stays valid through every search on text whose
size fits the computer's address range; on a valid search window of the text up to its end that does not
require the match to start at its beginning, its search for a match end reports the end of a match that starts where the
leftmost matches start, or nothing exactly when no pattern matches (outside stop-at-the-first-hit
mode), and its yes/no check is exact. This holds provided its optional quick pre-scan never reports
a position before the window and never skips past a place where a match could start.
-/
def _root_.LeangrepSpec.pikevm_search_correct : Prop :=
  ∀ (cfg : PikeVM.Config) (nfa : NFA) (vm : PikeVM)
      (hok : (PikeVM.Builder.new.configure cfg).buildFromNfa nfa = .ok vm) (hwf : nfa.WF)
      (hsa : nfa.StartsAnchored) (hutf8 : nfa.utf8 = false)
      (hkind : cfg.getMatchKind = .leftmostFirst) (hsz : nfa.states.size ≤ StateID.LIMIT)
      (hmono : ∀ pre, cfg.getPrefilter = some pre → ∀ hay span sp, hay.size < USize.size → pre.find hay span = some sp → span.start ≤ sp.start),
    ∃ Inv : PikeVM.Cache → Prop, Inv vm.createCache ∧
      (∀ input slots c, Inv c → input.haystack.size < USize.size → Inv ((vm.searchSlots input slots).run c).2) ∧
      (∀ input c, Inv c → input.haystack.size < USize.size → Inv ((vm.searchHalf input).run c).2) ∧
      (∀ input c, Inv c → input.Valid → input.anchored = .no → input.earliest = false →
        (∀ pre, cfg.getPrefilter = some pre → PrefilterSkips pre input (nfa.Starts input)) →
        nfa.HalfSpec input ((vm.searchHalf input).run c).1) ∧
      (∀ input c, Inv c → input.Valid → input.anchored = .no →
        (∀ pre, cfg.getPrefilter = some pre → PrefilterSkips pre input (nfa.Starts input)) →
        (((vm.isMatch input).run c).1 = true ↔ ∃ pid s e, nfa.InputMatch input pid s e))

end Leangrep.RegexAutomata.Nfa.Thompson.PikeVM

namespace Leangrep.RegexAutomata.Meta.Core
open Leangrep.RegexAutomata Leangrep.RegexAutomata.Meta

/--PRIMARY SPEC
Assuming (an assumption leangrep's tests check, not a proof) that leangrep's fast search engine,
whenever it answers, reports the same match end as the always-available search engine would, its
working memory stays valid, and the always-available engine's answer does not depend on which valid
working memory it runs on: leangrep's combined search for the end of a match returns exactly what
the always-available engine alone returns, and leaves its working memory valid.
-/
def _root_.LeangrepSpec.core_half_search_falls_back : Prop :=
  ∀ (core : Core) (Valid : Cache → Prop) (hyp : HypHalf core Valid) (input : Input) (c : Cache)
      (hc : Valid c),
    ((core.searchHalf input).run c).1 = ((core.searchHalfNofail input).run c).1 ∧
      Valid ((core.searchHalf input).run c).2

end Leangrep.RegexAutomata.Meta.Core

namespace Leangrep.RegexAutomata.Meta.Core
open Leangrep.RegexAutomata Leangrep.RegexAutomata.Meta

/--PRIMARY SPEC
Assuming (an assumption leangrep's tests check, not a proof) that leangrep's fast search engine,
whenever it answers a yes/no question, answers as the always-available search engine would, its
working memory stays valid, and the always-available engine's answer does not depend on which valid
working memory it runs on: leangrep's combined yes/no check returns exactly what the
always-available engine alone returns, and leaves its working memory valid.
-/
def _root_.LeangrepSpec.core_is_match_falls_back : Prop :=
  ∀ (core : Core) (Valid : Cache → Prop) (hyp : HypIsMatch core Valid) (input : Input) (c : Cache)
      (hc : Valid c),
    ((core.isMatch input).run c).1 = ((core.isMatchNofail input).run c).1 ∧
      Valid ((core.isMatch input).run c).2

end Leangrep.RegexAutomata.Meta.Core

namespace Leangrep.RegexAutomata.Meta.Core
open Leangrep.RegexAutomata Leangrep.RegexAutomata.Meta

/--PRIMARY SPEC
Assuming (an assumption leangrep's tests check, not a proof) that leangrep's fast search engines,
whenever they answer, answer as the always-available search engine would, their working memory stays
valid, and the always-available engine's answer does not depend on which valid working memory it
runs on: leangrep's combined search for a match and the positions of its parts returns exactly what
the always-available engine alone returns, for a correctly sized table of positions, and leaves its
working memory valid.
-/
def _root_.LeangrepSpec.core_search_slots_falls_back : Prop :=
  ∀ (core : Core) (Valid : Cache → Prop) (hyp : HypSlots core Valid) (input : Input)
      (slots : Array (Option Nat)) (hs : core.GoodSlots slots) (c : Cache) (hc : Valid c),
    ((core.searchSlots input slots).run c).1 = ((core.searchSlotsNofail input slots).run c).1 ∧
      Valid ((core.searchSlots input slots).run c).2

end Leangrep.RegexAutomata.Meta.Core
