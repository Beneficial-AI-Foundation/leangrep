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
# Literal shortcuts

leangrep speeds up searches by first looking for fixed pieces of text that every match must contain
or start with, and by removing bytes no match can contain. These specs say the shortcuts never miss
a match.
-/

namespace Leangrep.GrepRegex.ConfiguredHIR
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir
open Leangrep.RegexAutomata.Util.Look (LookMatcher)

/--PRIMARY SPEC
When leangrep prepares a search pattern that has a line terminator, no match of the prepared pattern
ever contains the line terminator byte. This assumes that the step that turns pattern text into
leangrep's internal pattern form always produces a well-formed pattern (checked by tests, not
proved).
-/
def _root_.LeangrepSpec.no_match_contains_line_terminator : Prop :=
  ∀ (htr : TranslatesWF) (config : Config) (patterns : Array String) (chir : ConfiguredHIR)
      (hok : ConfiguredHIR.new config patterns = .ok chir) (lt : Matcher.LineTerminator)
      (hlt : chir.lineTerminator = some lt) (lm : LookMatcher) (hay : ByteArray) (hs s e : Nat)
      (hm : Matches lm hay hs chir.hir s e) (j : Nat) (hj1 : s ≤ j) (hj2 : j < e),
    hay[j]! ≠ lt.asByte

end Leangrep.GrepRegex.ConfiguredHIR

namespace Leangrep.RegexAutomata.Meta.Pre
open Leangrep.RegexSyntax Leangrep.RegexAutomata Leangrep.AhoCorasick.Packed

/--PRIMARY SPEC
When leangrep builds the dedicated search for a pattern that is a plain list of 3,000 or more fixed
texts, the pattern is a single alternation whose alternatives are exactly those texts, and the
search reports exactly the leftmost-first occurrence of one of the texts in the search window.
-/
def _root_.LeangrepSpec.literal_alternation_search_correct : Prop :=
  ∀ (info : RegexInfo) (hirs : Array Hir) (pre : Pre)
      (h : Pre.fromAlternationLiterals info hirs = some pre),
    ∃ (hir : Hir) (alts : Array Hir) (lits : Array ByteArray), hirs = #[hir] ∧ hir.kind = .alternation alts ∧
      lits.size = alts.size ∧ 3000 ≤ alts.size ∧
      (∀ (i : Nat) (hi : i < alts.size) (hl : i < lits.size), AltDenotes alts[i] lits[i].toList) ∧
      ∀ (hay : ByteArray) (span : Span) (sp : Span),
        pre.pre.find hay span = some sp ↔
          ∃ m, IsLeftmostFirst lits hay span.start (min span.end hay.size) m ∧ sp = ⟨m.start, m.stop⟩

end Leangrep.RegexAutomata.Meta.Pre
