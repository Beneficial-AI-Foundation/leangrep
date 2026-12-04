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
# Line matching: which lines match

leangrep decides which lines to print through its matcher. These specs say that the matcher built
from your patterns finds exactly the lines the patterns match (PLAN.md Phase 20, the closing theorems).
-/

namespace Leangrep.GrepRegex.RegexMatcher
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir Leangrep.RegexAutomata

/--PRIMARY SPEC
When leangrep looks for the next line that could match, starting at a given position in a block of
text, it never fails with an error. If it says there is no match, the pattern matches nowhere from
that position on. If it reports a confirmed match, the match it points at starts where the leftmost
match starts. If it reports only a candidate position, no match that starts earlier contains the
byte it was looking for before that position, so no matching line is skipped. This holds for a
matcher built from a well-formed pattern, for a block of text whose size fits the computer's address
range, and assuming that the fast single-word search agrees with the simple word search (this last
point is checked by tests, not proved).
-/
def _root_.LeangrepSpec.candidate_line_search_correct : Prop :=
  ∀ (m : RegexMatcher) (hir : Hir) (hb : m.Built hir) (htw : Meta.TwoWayAgrees) (b : UInt8)
      (hlb : (∃ lt, m.config.lineTerminator = some lt ∧ lt.asByte = b) ∨ m.nonMatchingBytes.contains b = true)
      (hay : ByteArray) (pos : Nat) (hpos : pos ≤ hay.size) (hsz : hay.size < USize.size)
      (c : RegexCache) (hc : m.CacheOf c),
    match (Matcher.findCandidateLineWindow m hay pos c).2 with
    | .ok none => ∀ s e, ¬ WindowMatch hir hay pos s e
    | .ok (some (.confirmed i)) => ∃ s, WindowMatch hir hay pos s i ∧ ∀ s' e', WindowMatch hir hay pos s' e' → s ≤ s'
    | .ok (some (.candidate i)) => pos ≤ i ∧ i ≤ hay.size ∧
        ∀ s e, WindowMatch hir hay pos s e → s < i → ∀ j, s ≤ j → j < i → hay[j]! ≠ b
    | .error _ => False

end Leangrep.GrepRegex.RegexMatcher

namespace Leangrep.GrepRegex.RegexMatcher
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir Leangrep.RegexAutomata
open Leangrep.RegexAutomata.Util.Look (LookMatcher)

/--PRIMARY SPEC
When leangrep checks whether a line matches (the check behind its yes/no answers and the
shortest-match search), it never fails with an error; it says "no match" exactly when the pattern
matches nowhere from the given position on, and otherwise reports the end of a match that starts
where the leftmost match starts. This holds for a matcher built from a well-formed pattern, for text
whose size fits the computer's address range, and assuming that the fast single-word search agrees
with the simple word search (checked by tests, not proved).
-/
def _root_.LeangrepSpec.line_match_check_correct : Prop :=
  ∀ (m : RegexMatcher) (hir : Hir) (hb : m.Built hir) (htw : Meta.TwoWayAgrees) (hay : ByteArray)
      (pos : Nat) (hpos : pos ≤ hay.size) (hsz : hay.size < USize.size) (c : RegexCache)
      (hc : m.CacheOf c),
    match (Matcher.shortestMatchAt m hay pos c).2 with
    | .ok none => ∀ s e, pos ≤ s → e ≤ hay.size → ¬ Matches ({} : LookMatcher) hay 0 hir s e
    | .ok (some i) => ∃ s, pos ≤ s ∧ Matches ({} : LookMatcher) hay 0 hir s i ∧
        ∀ s' e', pos ≤ s' → e' ≤ hay.size → Matches ({} : LookMatcher) hay 0 hir s' e' → s ≤ s'
    | .error _ => False

end Leangrep.GrepRegex.RegexMatcher

namespace Leangrep.GrepRegex.RegexMatcherBuilder
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir Leangrep.RegexAutomata

/--PRIMARY SPEC
When leangrep successfully turns your patterns into a matcher, the matcher is faithful to them, with
the whole-line (-x) or whole-word (-w) wrapping applied when asked: its search engine is built from
that pattern with ripgrep's settings and a newline line end, its shortcut search (when it has one)
looks for fixed texts that every match contains, none of those texts contains a byte that can never
be part of a match or the line terminator, no match crosses the line terminator, and no match
contains a byte listed as never part of a match. This assumes that the step that turns pattern text
into leangrep's internal pattern form always produces a well-formed pattern (checked by tests, not
proved).
-/
def _root_.LeangrepSpec.matcher_built_from_patterns : Prop :=
  ∀ (htr : TranslatesWF) (b : RegexMatcherBuilder) (patterns : Array String) (m : RegexMatcher)
      (hok : b.buildMany patterns = .ok m),
    ∃ chir : ConfiguredHIR, b.config.buildMany patterns = .ok chir ∧
      m.Built (if chir.config.wholeLine then chir.intoWholeLine.hir
               else if chir.config.word then chir.intoWord.hir else chir.hir)

end Leangrep.GrepRegex.RegexMatcherBuilder
