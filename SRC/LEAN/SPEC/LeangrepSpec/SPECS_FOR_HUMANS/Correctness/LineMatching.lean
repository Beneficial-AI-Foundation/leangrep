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
from your patterns is built from their parsed form, and that its line searches find exactly the
lines that parsed form matches (PLAN.md Phase 20, the closing theorems). From the parsed form's
answers to the lines printed (the searcher and the printer) is tested, not proved.
-/

namespace Leangrep.GrepRegex.RegexMatcher
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir Leangrep.RegexAutomata

/--PRIMARY SPEC
When leangrep looks for the next line that could match, from a given position in a block of text, it
never fails with an error. If it reports no match, the pattern matches nowhere from that position
on. If it reports a confirmed match, the position it gives is the end of a match that starts where
the leftmost match starts. If it reports only a candidate position, every match that starts before
that position has no line terminator (and no byte the matcher lists as never part of a match)
between its start and the candidate: when a line terminator is set, such a match starts on the
candidate's line, so no matching line is skipped. The batched scan leangrep's searcher runs over a
block (with its lazy-DFA and literal fast paths) answers exactly what these searches, made one line
at a time, answer. This holds for a matcher built from a well-formed pattern in its parsed form (see
matcher_built_from_patterns), for a block of text whose size fits the computer's address range, on
every working memory the matcher's own searches create and reuse, assuming that the fast substring
search (Two-Way) finds the same occurrences as the simple substring search, and that the C code the
compiled program runs in place of the byte and multi-text searches (libc's memchr, leangrep's Teddy)
returns what their Lean definitions return (both checked by tests, not proved).
-/
def _root_.LeangrepSpec.candidate_line_search_correct : Prop :=
  (∀ (m : RegexMatcher) (hir : Hir) (hb : m.Built hir) (htw : Meta.TwoWayAgrees)
      (hay : ByteArray) (pos : Nat) (hpos : pos ≤ hay.size) (hsz : hay.size < USize.size)
      (c : RegexCache) (hc : m.CacheOf c),
    match (Matcher.findCandidateLineWindow m hay pos c).2 with
    | .ok none => ∀ s e, ¬ WindowMatch hir hay pos s e
    | .ok (some (.confirmed i)) => ∃ s, WindowMatch hir hay pos s i ∧ ∀ s' e', WindowMatch hir hay pos s' e' → s ≤ s'
    | .ok (some (.candidate i)) => pos ≤ i ∧ i ≤ hay.size ∧
        ∀ b : UInt8, ((∃ lt, m.config.lineTerminator = some lt ∧ lt.asByte = b) ∨ m.nonMatchingBytes.contains b = true) →
        ∀ s e, WindowMatch hir hay pos s e → s < i → ∀ j, s ≤ j → j < i → hay[j]! ≠ b
    | .error _ => False) ∧
  ∀ (m : RegexMatcher) (hay : ByteArray) (start : Nat) (cache : RegexCache) {σ : Type} (s : σ)
      (step : σ → Nat → σ × Option Nat),
    Matcher.scanCandidateLines m hay start cache s step =
      Matcher.scanLines (Matcher.findCandidateLineWindow m hay) hay.size step (hay.size + 1) start cache s

end Leangrep.GrepRegex.RegexMatcher

namespace Leangrep.GrepRegex.RegexMatcher
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir Leangrep.RegexAutomata
open Leangrep.RegexAutomata.Util.Look (LookMatcher)

/--PRIMARY SPEC
When leangrep checks whether a line matches (the check behind its yes/no answers and its
shortest-match search), it never fails with an error; it says "no match" exactly when the pattern
matches nowhere from the given position on, and otherwise reports the end of a match that starts
where the leftmost match starts (which of that match's possible ends is not specified). This holds
for a matcher built from a well-formed pattern in its parsed form (see matcher_built_from_patterns),
for text whose size fits the computer's address range, on every working memory the matcher's own
searches create and reuse, assuming that the fast substring search (Two-Way) finds the same
occurrences as the simple substring search, and that the C code the compiled program runs in place
of the byte and multi-text searches (libc's memchr, leangrep's Teddy) returns what their Lean
definitions return (both checked by tests, not proved).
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
When leangrep successfully turns your patterns into a matcher, the matcher is built from the parsed
form (HIR) that leangrep's own parser and translator produce for them, with the line terminator
removed from what it can match (as ripgrep does), wrapped for whole-line (-x) or whole-word (-w)
search when asked: its search engine is built from that parsed form with ripgrep's settings and a
newline line end; its shortcut search, when it has one, looks for fixed texts that every match
contains, none of which contains a byte that can never be part of a match or the line terminator; no
match contains the line terminator; and no match contains a byte listed as never part of a match.
The meaning the other specs give your patterns is the meaning of that parsed form. Several patterns
(-e, -f) are first joined into one pattern text, each wrapped in its own group, as ripgrep does.
That each pattern keeps its own meaning in the joined text is not proved, and it does not when a
pattern closes its group and sets a flag for the patterns after it (with -e 'a)(?x)(?:' -e 'c d',
the second pattern matches "cd", not "c d", in ripgrep too). That -x and -w ask for these wrappings,
and that leangrep searches with the matcher built here, is read from the code, not proved. That the
parser and translator produce the right parsed form for the pattern text, and that the -x and -w
wrappings mean whole line and whole word, is tested (the parser and translator against Rust's regex
crates, -x and -w against ripgrep), not proved; so is the assumption made here that the translator
produces a well-formed parsed form for your patterns (under any parser and translator settings). It
does not for a negated class whose ranges meet at the surrogate gap, such as [^\x{D7FF}\x{E000}],
which this guarantee therefore does not cover.
-/
def _root_.LeangrepSpec.matcher_built_from_patterns : Prop :=
  ∀ (b : RegexMatcherBuilder) (patterns : Array String) (htr : TranslatesWFOn b.config patterns)
      (m : RegexMatcher) (hok : b.buildMany patterns = .ok m),
    ∃ chir : ConfiguredHIR, b.config.buildMany patterns = .ok chir ∧
      m.Built (if chir.config.wholeLine then chir.intoWholeLine.hir
               else if chir.config.word then chir.intoWord.hir else chir.hir)

end Leangrep.GrepRegex.RegexMatcherBuilder
