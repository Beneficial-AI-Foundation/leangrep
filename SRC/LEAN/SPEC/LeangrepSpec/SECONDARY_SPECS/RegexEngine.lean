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

/--SECONDARY SPEC
leangrep's top-level regular-expression search for the end of a match, built from well-formed
patterns with ripgrep's settings (the first alternative that matches wins, and an empty match may
fall between the bytes of a character): on a valid search window that does not require the match to
start at its beginning, and not in stop-at-the-first-hit mode, a reported end belongs to a match
that starts where the leftmost matches start, and "no match" means no pattern matches in the window.
This holds on every working memory the search's own operations create and reuse, and assumes that
the fast single-word search agrees with the simple word search (checked by tests, not proved).
-/
def _root_.LeangrepSpec.regex_half_search_correct : Prop :=
  ∀ (cfg : Config) (hirs : Array Hir) (hwf : ∀ h ∈ hirs.toList, h.WF) (re : Regex)
      (hok : (Regex.builder.configure cfg).buildManyFromHir hirs = .ok re)
      (hutf8 : cfg.utf8Empty = false) (hkind : cfg.matchKind = .leftmostFirst) (htw : TwoWayAgrees)
      (input : Input) (hin : input.Valid) (hno : input.anchored = .no)
      (hearly : input.earliest = false) (c : Cache) (hc : re.CacheOf c),
    HalfSpec (({} : LookMatcher).setLineTerminator cfg.lineTerminator) hirs input
      ((re.searchHalfWith input).run c).1

end Leangrep.RegexAutomata.Meta.Regex

namespace Leangrep.RegexAutomata.Nfa.Thompson.Compiler
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir

/--SECONDARY SPEC
When leangrep compiles well-formed patterns into the state machine its searches run (the forward
compile, which lets a match start anywhere), the result is a well-formed machine with one entry per
pattern and the configured settings, and it accepts exactly the text each pattern matches: from each
pattern's own start state; from the start state that requires the match to begin right there; and
from the start state that lets the match begin at that position or later (but not past the end of
the text). If the last two start states are the same, every match the machine accepts begins at the
start of the text.
-/
def _root_.LeangrepSpec.nfa_compiler_correct : Prop :=
  ∀ (comp : Compiler) (hirs : Array Hir) (hwf : ∀ h ∈ hirs.toList, h.WF) (nfa : NFA)
      (hok : comp.compile hirs = .ok nfa) (hrev : comp.config.getReverse = false)
      (hpre : comp.config.getUnanchoredPrefix = true),
    nfa.WF ∧ nfa.patternLen = hirs.size ∧ nfa.lookMatcher = comp.config.getLookMatcher ∧
      nfa.utf8 = comp.config.getUtf8 ∧
      (∀ (hay : ByteArray) (hs pid s e : Nat) (hp : pid < hirs.size),
        (∃ sid, nfa.startPattern (PatternID.newUnchecked pid) = some sid ∧
            NFA.AcceptsFrom nfa hay hs sid (PatternID.newUnchecked pid) s e) ↔
          Matches nfa.lookMatcher hay hs hirs[pid] s e) ∧
      (∀ (hay : ByteArray) (hs s e : Nat) (pid : PatternID),
        NFA.AcceptsFrom nfa hay hs nfa.startAnchored pid s e ↔
          ∃ hp : pid.asUsize < hirs.size, Matches nfa.lookMatcher hay hs hirs[pid.asUsize] s e) ∧
      (∀ (hay : ByteArray) (hs s0 e : Nat) (pid : PatternID), hs ≤ s0 →
        (NFA.AcceptsFrom nfa hay hs nfa.startUnanchored pid s0 e ↔
          ∃ hp : pid.asUsize < hirs.size, ∃ s, s0 ≤ s ∧ (s = s0 ∨ s ≤ hay.size) ∧ Matches nfa.lookMatcher hay hs hirs[pid.asUsize] s e)) ∧
      (nfa.startAnchored = nfa.startUnanchored → ∀ (hay : ByteArray) (hs s e : Nat) (pid : PatternID),
        NFA.AcceptsFrom nfa hay hs nfa.startAnchored pid s e → s = hs)

end Leangrep.RegexAutomata.Nfa.Thompson.Compiler

namespace Leangrep.RegexAutomata.Hybrid.DFA
open Leangrep.RegexAutomata (PatternID)
open Leangrep.RegexAutomata.Nfa.Thompson (NFA PrefilterSkips Compiler)
open Leangrep.RegexAutomata.Util.Determinize

/--SECONDARY SPEC
leangrep's fastest search engine (the lazy DFA, which builds its state machine while it searches),
built for first-match-wins from the forward state machine of well-formed patterns: its working
memory stays valid through every search that does not require the match to start at the beginning of
the window, and whenever it answers instead of giving up, the answer is right on a valid window: a
reported end belongs to a match that starts where the leftmost matches start (outside
stop-at-the-first-hit mode), and it reports a match exactly when one exists. This holds provided its
optional quick pre-scan never skips past a place where a match could start, and is not used when
every match must start at the beginning anyway.
-/
def _root_.LeangrepSpec.lazy_dfa_forward_search_correct : Prop :=
  ∀ (comp : Compiler) (hirs : Array RegexSyntax.Hir) (cfg : Config) (nfa : NFA) (dfa : DFA)
      (hcomp : comp.compile hirs = .ok nfa) (hwfh : ∀ h ∈ hirs.toList, h.WF)
      (hrevc : comp.config.getReverse = false)
      (hok : (Builder.new.configure cfg).buildFromNfa nfa = .ok dfa) (hwf : nfa.WF)
      (hsa : nfa.StartsAnchored)
      (hapre : nfa.startAnchored = nfa.startUnanchored → cfg.getPrefilter = none)
      (hutf8 : nfa.utf8 = false) (hrev : nfa.reverse = false)
      (hkind : cfg.getMatchKind = .leftmostFirst)
      (hun : ∀ (hay : ByteArray) (hs s0 e : Nat) (pid : PatternID), hs ≤ s0 → (NFA.AcceptsFrom nfa hay hs nfa.startUnanchored pid s0 e ↔ ∃ s, s0 ≤ s ∧ (s = s0 ∨ s ≤ hay.size) ∧ NFA.AcceptsFrom nfa hay hs nfa.startAnchored pid s e)),
    ∃ Inv : Cache → Prop, Inv (Cache.new dfa) ∧
      ∀ input c, Inv c → input.anchored = .no →
        Inv ((dfa.trySearchFwd input).run c).2 ∧
        (input.Valid →
          (∀ pre, cfg.getPrefilter = some pre → PrefilterSkips pre input (nfa.Starts input)) →
          ∀ m, ((dfa.trySearchFwd input).run c).1 = .ok m →
            (input.earliest = false → nfa.HalfSpec input m) ∧
            (m.isSome ↔ ∃ pid s e, nfa.InputMatch input pid s e))

end Leangrep.RegexAutomata.Hybrid.DFA

namespace Leangrep.RegexAutomata.Meta.RegexInfo
open Leangrep.RegexAutomata Leangrep.RegexAutomata.Meta
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir
open Leangrep.RegexAutomata.Util.Look (LookMatcher)

/--SECONDARY SPEC
When leangrep's quick pre-check decides that a search cannot succeed (for example because the text
is shorter than the shortest possible match, or the pattern must start or end where the search
window does not), then indeed no well-formed pattern matches anywhere in that valid search window.
-/
def _root_.LeangrepSpec.impossible_search_check_sound : Prop :=
  ∀ (config : Config) (hirs : Array Hir) (hwf : ∀ h ∈ hirs.toList, h.WF) (input : Input)
      (hin : input.Valid) (himp : (RegexInfo.new config hirs).isImpossible input = true)
      (lm : LookMatcher),
    ∀ pid s e, ¬ InputMatch lm hirs input pid s e

end Leangrep.RegexAutomata.Meta.RegexInfo

namespace Leangrep.RegexAutomata.Meta.Core
open Leangrep.RegexAutomata Leangrep.RegexAutomata.Meta

/--SECONDARY SPEC
Assuming (an assumption leangrep's tests check, not a proof) that leangrep's fast search engine,
whenever it answers, answers exactly as the always-available search engine would, its working memory
stays valid, and the always-available engine's answer does not depend on which valid working memory
it runs on: leangrep's combined search (the fast engine with the fallback for when it gives up)
returns exactly what the always-available engine alone returns, and leaves its working memory valid.
-/
def _root_.LeangrepSpec.core_search_falls_back : Prop :=
  ∀ (core : Core) (Valid : Cache → Prop) (hyp : Hyp core Valid) (input : Input) (c : Cache)
      (hc : Valid c),
    ((core.search input).run c).1 = ((core.searchNofail input).run c).1 ∧
      Valid ((core.search input).run c).2

end Leangrep.RegexAutomata.Meta.Core

namespace Leangrep.RegexAutomata.Hybrid
open Leangrep.RegexAutomata.Hybrid.Search

/--SECONDARY SPEC
The sped-up inner scanning loop of leangrep's fastest search engine computes exactly what the plain
scanning loop computes, for every input.
-/
def _root_.LeangrepSpec.lazy_dfa_fast_scan_same : Prop :=
  ∀ (dfa : DFA) (cache : Cache) (hay : ByteArray) (stop pos : Nat) (sid : LazyStateID),
    scanFwdFast dfa.classes.classes cache.trans hay stop pos sid = scanFwd dfa cache hay stop pos sid

end Leangrep.RegexAutomata.Hybrid

namespace Leangrep.RegexAutomata.Hybrid
open Search

/--SECONDARY SPEC
The sped-up forward search of leangrep's fastest search engine computes exactly what the plain
forward search computes, for every input.
-/
def _root_.LeangrepSpec.lazy_dfa_fast_find_same : Prop :=
  ∀ (dfa : DFA) (input : Input) (pre : Option Util.Prefilter) (earliest : Bool),
    findFwdImpFast dfa input pre earliest = findFwdImp dfa input pre earliest

end Leangrep.RegexAutomata.Hybrid
