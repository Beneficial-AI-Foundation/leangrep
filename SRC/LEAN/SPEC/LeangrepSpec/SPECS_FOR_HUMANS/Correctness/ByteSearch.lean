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

/--PRIMARY SPEC
leangrep's backward search for either of two bytes finds exactly the last position in the search
range that holds one of them, on text whose size fits the computer's address range.
-/
def _root_.LeangrepSpec.memrchr2_finds_last : Prop :=
  ∀ (b1 b2 : UInt8) (hay : ByteArray) (start stop i : Nat) (hsz : hay.size < USize.size),
    memrchr2 b1 b2 hay start stop = some i ↔
      IsLast (fun x => x == b1 || x == b2) hay start (min stop hay.size) i

end Leangrep.Memchr

namespace Leangrep.Memchr

/--PRIMARY SPEC
leangrep's backward search for any of three bytes finds exactly the last position in the search
range that holds one of them, on text whose size fits the computer's address range.
-/
def _root_.LeangrepSpec.memrchr3_finds_last : Prop :=
  ∀ (b1 b2 b3 : UInt8) (hay : ByteArray) (start stop i : Nat) (hsz : hay.size < USize.size),
    memrchr3 b1 b2 b3 hay start stop = some i ↔
      IsLast (fun x => x == b1 || x == b2 || x == b3) hay start (min stop hay.size) i

end Leangrep.Memchr
