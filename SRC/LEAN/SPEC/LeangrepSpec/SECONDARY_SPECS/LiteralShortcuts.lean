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

namespace Leangrep.GrepRegex
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir
open Leangrep.RegexAutomata.Util.Look (LookMatcher)

/--SECONDARY SPEC
No match of a well-formed pattern contains any of the bytes leangrep lists as never being part of a
match of it.
-/
def _root_.LeangrepSpec.non_matching_bytes_sound : Prop :=
  ∀ (h : Hir) (hwf : h.WF) (lm : LookMatcher) (hay : ByteArray) (hs s e : Nat)
      (hm : Matches lm hay hs h s e) (j : Nat) (hj1 : s ≤ j) (hj2 : j < e),
    (nonMatchingBytes h).contains hay[j]! = false

end Leangrep.GrepRegex

namespace Leangrep.GrepRegex
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir
open Leangrep.RegexAutomata.Util.Look (LookMatcher)

/--SECONDARY SPEC
When leangrep removes a byte (such as the line terminator) from a well-formed pattern, the result is
still well formed, and it matches exactly what the original matched, minus the matches that contain
that byte.
-/
def _root_.LeangrepSpec.strip_byte_correct : Prop :=
  ∀ (h h' : Hir) (hwf : h.WF) (byte : UInt8) (hok : stripFromMatchAscii h byte = .ok h'),
    h'.WF ∧ ∀ (lm : LookMatcher) (hay : ByteArray) (hs s e : Nat),
      Matches lm hay hs h' s e ↔ Matches lm hay hs h s e ∧ ∀ j, s ≤ j → j < e → hay[j]! ≠ byte

end Leangrep.GrepRegex

namespace Leangrep.RegexAutomata.Util.Prefilter
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir
open Leangrep.RegexAutomata.Util.Look (LookMatcher)

/--SECONDARY SPEC
When leangrep extracts fixed starting texts from well-formed patterns to speed up search, every
match of every pattern starts with one of those texts.
-/
def _root_.LeangrepSpec.prefix_literals_sound : Prop :=
  ∀ (hirs : Array Hir) (hwf : ∀ h ∈ hirs.toList, h.WF) (lits : Array Hir.Literal.Literal)
      (hl : (prefixes .leftmostFirst hirs).literals = some lits) (pid : Nat) (hp : pid < hirs.size)
      (lm : LookMatcher) (hay : ByteArray) (hs s e : Nat) (hm : Matches lm hay hs hirs[pid] s e),
    ∃ lit ∈ lits.toList, s + lit.bytes.size ≤ e ∧ BytesAt hay s lit.bytes.data.toList

end Leangrep.RegexAutomata.Util.Prefilter

namespace Leangrep.RegexAutomata.Util.Prefilter
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir
open Leangrep.RegexAutomata.Util.Look (LookMatcher)

/--SECONDARY SPEC
When leangrep marks the fixed starting texts it extracted from a single well-formed pattern as
exact, and the pattern has no position checks (such as start of line or word boundary), then every
occurrence of one of those texts in the input is a match of the pattern.
-/
def _root_.LeangrepSpec.exact_prefix_literals_match : Prop :=
  ∀ (h : Hir) (hwf : h.WF) (lits : Array Hir.Literal.Literal)
      (hl : (prefixes .leftmostFirst #[h]).literals = some lits)
      (hx : (prefixes .leftmostFirst #[h]).isExact = true) (hlook : h.props.lookSet.isEmpty = true)
      (lit : Hir.Literal.Literal) (hlit : lit ∈ lits.toList) (lm : LookMatcher) (hay : ByteArray)
      (hs s : Nat) (hb : BytesAt hay s lit.bytes.data.toList),
    Matches lm hay hs h s (s + lit.bytes.size)

end Leangrep.RegexAutomata.Util.Prefilter

namespace Leangrep.GrepRegex.Extractor
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir

/--SECONDARY SPEC
Every match of a well-formed pattern contains one of the fixed texts leangrep extracts from it to
find candidate lines quickly.
-/
def _root_.LeangrepSpec.inner_literals_sound : Prop :=
  ∀ (h : Hir) (hwf : h.WF) (lits : Array Hir.Literal.Literal)
      (hl : (Extractor.new.extractUntagged h).literals = some lits),
    InnerSound h (lits.map (·.bytes))

end Leangrep.GrepRegex.Extractor

namespace Leangrep.RegexAutomata.Util.Choice

/--SECONDARY SPEC
leangrep's quick pre-scan for a set of fixed texts, of whichever kind it chose, finds exactly the
leftmost occurrence of one of the texts in the search window (and, among texts occurring at that
position, the first in the list), on text whose size fits the computer's address range, assuming the
fast substring search (Two-Way) finds the same occurrences as the simple substring search when that
kind is used (checked by tests, not proved). This is proved of the Lean definition. The compiled
program runs C in its place (leangrep's Teddy for the multi-text search, libc's memchr for one
byte), and the test suites compare the two.
-/
def _root_.LeangrepSpec.prefilter_find_exact : Prop :=
  ∀ (kind : MatchKind) (needles : Array ByteArray) (c : Prefilter.Choice)
      (hc : Prefilter.Choice.new kind needles = some c) (hay : ByteArray) (span sp : Span)
      (hsz : hay.size < USize.size)
      (hTW : ∀ finder : Memchr.memmem.Finder, c = .memmem finder → ∀ (h : ByteArray) (start stop : Nat), h.size < USize.size → finder.find h start stop = Memchr.memmem.findNaive h finder.needle start stop),
    c.find hay span = some sp ↔
      ∃ id, id < needles.size ∧ OccursIn needles[id]! hay span sp.start ∧
        sp.end = sp.start + needles[id]!.size ∧
        (∀ p id', p < sp.start → id' < needles.size → ¬ OccursIn needles[id']! hay span p) ∧
        (∀ id', id' < id → ¬ OccursIn needles[id']! hay span sp.start)

end Leangrep.RegexAutomata.Util.Choice

namespace Leangrep.RegexAutomata.Util.Choice

/--SECONDARY SPEC
If one of the fixed texts occurs at some position in the search window, leangrep's quick pre-scan
finds an occurrence at or before that position, so it never skips past a place where a match could
start. Same conditions as the exact pre-scan guarantee. This is proved of the Lean definition. The
compiled program runs C in its place (leangrep's Teddy for the multi-text search, libc's memchr for
one byte), and the test suites compare the two.
-/
def _root_.LeangrepSpec.prefilter_never_skips_occurrence : Prop :=
  ∀ (kind : MatchKind) (needles : Array ByteArray) (c : Prefilter.Choice)
      (hc : Prefilter.Choice.new kind needles = some c) (hay : ByteArray) (span : Span) (p id : Nat)
      (hid : id < needles.size) (hocc : OccursIn needles[id]! hay span p)
      (hsz : hay.size < USize.size)
      (hTW : ∀ finder : Memchr.memmem.Finder, c = .memmem finder → ∀ (h : ByteArray) (start stop : Nat), h.size < USize.size → finder.find h start stop = Memchr.memmem.findNaive h finder.needle start stop),
    ∃ sp, c.find hay span = some sp ∧ sp.start ≤ p

end Leangrep.RegexAutomata.Util.Choice

namespace Leangrep.RegexAutomata.Meta
open Leangrep.RegexSyntax Leangrep.RegexAutomata Leangrep.AhoCorasick.Packed

/--SECONDARY SPEC
When leangrep decides to search a pattern as a plain list of fixed texts (a single alternation of
3,000 or more literal alternatives), the list it extracts has one text per alternative, in order,
and each text is exactly what its alternative matches.
-/
def _root_.LeangrepSpec.literal_alternation_extracted : Prop :=
  ∀ (info : RegexInfo) (hirs : Array Hir) (lits : Array ByteArray)
      (h : alternationLiterals info hirs = some lits),
    ∃ (hir : Hir) (alts : Array Hir), hirs = #[hir] ∧ hir.kind = .alternation alts ∧
      lits.size = alts.size ∧ 3000 ≤ alts.size ∧
      ∀ (i : Nat) (hi : i < alts.size) (hl : i < lits.size), AltDenotes alts[i] lits[i].toList

end Leangrep.RegexAutomata.Meta

namespace Leangrep.RegexAutomata.Meta.Pre
open Leangrep.RegexSyntax Leangrep.RegexAutomata Leangrep.AhoCorasick.Packed

/--SECONDARY SPEC
When leangrep builds the dedicated search for a pattern that is a plain list of fixed texts, it uses
a Rabin-Karp multi-text search over exactly that list, and the search's answers are exactly that
Rabin-Karp search's answers in the window. This is proved of the Lean definition. The compiled
program runs C in its place (leangrep's Teddy for the multi-text search), and the test suites
compare the two.
-/
def _root_.LeangrepSpec.literal_alternation_prefilter_built : Prop :=
  ∀ (info : RegexInfo) (hirs : Array Hir) (pre : Pre)
      (h : Pre.fromAlternationLiterals info hirs = some pre),
    ∃ (lits : Array ByteArray) (rk : RabinKarp),
      alternationLiterals info hirs = some lits ∧ RabinKarp.new lits = some rk ∧
      pre.pre = Leangrep.RegexAutomata.Util.Prefilter.Choice.fromRabinKarp rk ∧
      (∀ (hay : ByteArray) (span : Span), pre.pre.find hay span =
        (rk.findAt hay span.start (min span.end hay.size)).map fun m => (⟨m.start, m.stop⟩ : Span)) ∧
      (∀ (hay : ByteArray) (span : Span), pre.pre.«prefix» hay span =
        (rk.matchAt hay span.start (min span.end hay.size)).map fun m => (⟨m.start, m.stop⟩ : Span))

end Leangrep.RegexAutomata.Meta.Pre

namespace Leangrep.GrepRegex.ConfiguredHIR
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir
open Leangrep.RegexAutomata.Util.Look (LookMatcher)

/--SECONDARY SPEC
When leangrep prepares a search pattern that has a line terminator, no match of the prepared pattern
ever contains the line terminator byte. This assumes that the step that turns pattern text into
leangrep's internal pattern form produces a well-formed pattern for these patterns (checked by
tests, not proved; it does not for a negated class whose ranges meet at the surrogate gap, such as
[^\x{D7FF}\x{E000}]).
-/
def _root_.LeangrepSpec.no_match_contains_line_terminator : Prop :=
  ∀ (config : Config) (patterns : Array String) (htr : TranslatesWFOn config patterns) (chir : ConfiguredHIR)
      (hok : ConfiguredHIR.new config patterns = .ok chir) (lt : Matcher.LineTerminator)
      (hlt : chir.lineTerminator = some lt) (lm : LookMatcher) (hay : ByteArray) (hs s e : Nat)
      (hm : Matches lm hay hs chir.hir s e) (j : Nat) (hj1 : s ≤ j) (hj2 : j < e),
    hay[j]! ≠ lt.asByte

end Leangrep.GrepRegex.ConfiguredHIR

namespace Leangrep.RegexAutomata.Meta.Pre
open Leangrep.RegexSyntax Leangrep.RegexAutomata Leangrep.AhoCorasick.Packed

/--SECONDARY SPEC
When leangrep builds the dedicated search for a pattern that is a plain list of 3,000 or more fixed
texts, the pattern is a single alternation whose alternatives are exactly those texts, and the
search reports exactly the leftmost-first occurrence of one of the texts in the search window. This
is proved of the Lean definition. The compiled program runs C in its place (leangrep's Teddy for the
multi-text search), and the test suites compare the two.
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
