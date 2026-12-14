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
# Searching for bytes and fixed texts

The low-level searches: for one, two or three bytes (forwards and backwards), and for many fixed
texts at once (Aho-Corasick and Rabin-Karp).
-/

namespace Leangrep.Memchr

/--SECONDARY SPEC
leangrep's search for a byte finds exactly the first position in the search range that holds that
byte, on text whose size fits the computer's address range. This is proved of the Lean definition.
The compiled program runs C in its place (libc's memchr or memrchr), and the test suites compare the
two.
-/
def _root_.LeangrepSpec.memchr_finds_first : Prop :=
  ∀ (b : UInt8) (hay : ByteArray) (start stop i : Nat) (hsz : hay.size < USize.size),
    memchr b hay start stop = some i ↔ IsFirst (· == b) hay start (min stop hay.size) i

end Leangrep.Memchr

namespace Leangrep.Memchr

/--SECONDARY SPEC
leangrep's search for a byte reports nothing exactly when the byte does not occur in the search
range, on text whose size fits the computer's address range. This is proved of the Lean definition.
The compiled program runs C in its place (libc's memchr or memrchr), and the test suites compare the
two.
-/
def _root_.LeangrepSpec.memchr_none_when_absent : Prop :=
  ∀ (b : UInt8) (hay : ByteArray) (start stop : Nat) (hsz : hay.size < USize.size),
    memchr b hay start stop = none ↔ ∀ j, start ≤ j → j < min stop hay.size → hay[j]! ≠ b

end Leangrep.Memchr

namespace Leangrep.Memchr

/--SECONDARY SPEC
leangrep's search for either of two bytes finds exactly the first position in the search range that
holds one of them, on text whose size fits the computer's address range.
-/
def _root_.LeangrepSpec.memchr2_finds_first : Prop :=
  ∀ (b1 b2 : UInt8) (hay : ByteArray) (start stop i : Nat) (hsz : hay.size < USize.size),
    memchr2 b1 b2 hay start stop = some i ↔
      IsFirst (fun x => x == b1 || x == b2) hay start (min stop hay.size) i

end Leangrep.Memchr

namespace Leangrep.Memchr

/--SECONDARY SPEC
leangrep's search for any of three bytes finds exactly the first position in the search range that
holds one of them, on text whose size fits the computer's address range.
-/
def _root_.LeangrepSpec.memchr3_finds_first : Prop :=
  ∀ (b1 b2 b3 : UInt8) (hay : ByteArray) (start stop i : Nat) (hsz : hay.size < USize.size),
    memchr3 b1 b2 b3 hay start stop = some i ↔
      IsFirst (fun x => x == b1 || x == b2 || x == b3) hay start (min stop hay.size) i

end Leangrep.Memchr

namespace Leangrep.Memchr

/--SECONDARY SPEC
leangrep's backward search for a byte finds exactly the last position in the search range that holds
that byte, on text whose size fits the computer's address range. This is proved of the Lean
definition. The compiled program runs C in its place (libc's memchr or memrchr), and the test suites
compare the two.
-/
def _root_.LeangrepSpec.memrchr_finds_last : Prop :=
  ∀ (b : UInt8) (hay : ByteArray) (start stop i : Nat) (hsz : hay.size < USize.size),
    memrchr b hay start stop = some i ↔ IsLast (· == b) hay start (min stop hay.size) i

end Leangrep.Memchr

namespace Leangrep.Memchr

/--SECONDARY SPEC
leangrep's backward search for a byte reports nothing exactly when the byte does not occur in the
search range, on text whose size fits the computer's address range. This is proved of the Lean
definition. The compiled program runs C in its place (libc's memchr or memrchr), and the test suites
compare the two.
-/
def _root_.LeangrepSpec.memrchr_none_when_absent : Prop :=
  ∀ (b : UInt8) (hay : ByteArray) (start stop : Nat) (hsz : hay.size < USize.size),
    memrchr b hay start stop = none ↔ ∀ j, start ≤ j → j < min stop hay.size → hay[j]! ≠ b

end Leangrep.Memchr

namespace Leangrep.AhoCorasick.AhoCorasick
open Packed Nfa.Noncontiguous

/--SECONDARY SPEC
leangrep's search for many fixed texts at once (Aho-Corasick, either kind of automaton), given at
least one text and no empty text, reports a match exactly when it is the leftmost occurrence in the
search range, and among occurrences at that position the one of the earliest text in the list.
-/
def _root_.LeangrepSpec.aho_corasick_finds_leftmost_first : Prop :=
  ∀ (kind : AhoCorasickKind) (pats : Array ByteArray) (hpos : 0 < pats.size)
      (hne : ∀ i, i < pats.size → 0 < pats[i]!.size) (hay : ByteArray) (start stop : Nat)
      (m : Match),
    (AhoCorasick.new kind pats).find hay start stop = some m ↔
      IsLeftmostFirst pats hay start (min stop hay.size) m

end Leangrep.AhoCorasick.AhoCorasick

namespace Leangrep.AhoCorasick.AhoCorasick
open Packed Nfa.Noncontiguous

/--SECONDARY SPEC
leangrep's search for many fixed texts at once (Aho-Corasick), given at least one text and no empty
text, reports nothing exactly when none of the texts occurs in the search range.
-/
def _root_.LeangrepSpec.aho_corasick_none_when_absent : Prop :=
  ∀ (kind : AhoCorasickKind) (pats : Array ByteArray) (hpos : 0 < pats.size)
      (hne : ∀ i, i < pats.size → 0 < pats[i]!.size) (hay : ByteArray) (start stop : Nat),
    (AhoCorasick.new kind pats).find hay start stop = none ↔
      NoOccurrence pats hay start (min stop hay.size)

end Leangrep.AhoCorasick.AhoCorasick

namespace Leangrep.AhoCorasick.AhoCorasick
open Packed Nfa.Noncontiguous

/--SECONDARY SPEC
leangrep's search for many fixed texts at once (Aho-Corasick) gives exactly the same answers as its
Rabin-Karp search for the same texts, for every text and search range.
-/
def _root_.LeangrepSpec.aho_corasick_same_as_rabin_karp : Prop :=
  ∀ (kind : AhoCorasickKind) (pats : Array ByteArray) (rk : RabinKarp)
      (h : RabinKarp.new pats = some rk) (hay : ByteArray) (start stop : Nat),
    (AhoCorasick.new kind pats).find hay start stop = rk.findAt hay start stop

end Leangrep.AhoCorasick.AhoCorasick

namespace Leangrep.Memchr

/--SECONDARY SPEC
leangrep's backward search for either of two bytes finds exactly the last position in the search
range that holds one of them, on text whose size fits the computer's address range.
-/
def _root_.LeangrepSpec.memrchr2_finds_last : Prop :=
  ∀ (b1 b2 : UInt8) (hay : ByteArray) (start stop i : Nat) (hsz : hay.size < USize.size),
    memrchr2 b1 b2 hay start stop = some i ↔
      IsLast (fun x => x == b1 || x == b2) hay start (min stop hay.size) i

end Leangrep.Memchr

namespace Leangrep.Memchr

/--SECONDARY SPEC
leangrep's backward search for any of three bytes finds exactly the last position in the search
range that holds one of them, on text whose size fits the computer's address range.
-/
def _root_.LeangrepSpec.memrchr3_finds_last : Prop :=
  ∀ (b1 b2 b3 : UInt8) (hay : ByteArray) (start stop i : Nat) (hsz : hay.size < USize.size),
    memrchr3 b1 b2 b3 hay start stop = some i ↔
      IsLast (fun x => x == b1 || x == b2 || x == b3) hay start (min stop hay.size) i

end Leangrep.Memchr
