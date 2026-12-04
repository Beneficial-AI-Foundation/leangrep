import CODE.Leangrep.AhoCorasick.Automaton

/-!
Port of `aho-corasick-1.1.4/src/ahocorasick.rs`: `AhoCorasick`, the searcher a caller builds. It
holds one automaton, of the kind asked for.

Deliberate differences from Rust:
- `AhoCorasick` is an inductive with a constructor for each automaton, and `find` matches on it
  (Rust: an `Arc<dyn AcAutomaton>`).
- Two kinds: the noncontiguous NFA and the DFA. The contiguous NFA (`nfa/contiguous.rs`) is not
  ported, so a caller that asks Rust for one (regex-automata, for more than 500 needles:
  `util/prefilter/aho_corasick.rs`) asks the port for the noncontiguous NFA: the same matches, a
  slower search. `AhoCorasickKind` has no automatic choice (`build_auto`): regex-automata
  always names the kind.
- The builder is `new` with the kind as an argument. Everything else it could set is fixed at
  what regex-automata sets: leftmost-first, no prefilter, and of the start kinds
  `StartKind::Unanchored` only (regex-automata asks for `Both`; an anchored search of a needle
  set is the packed Rabin-Karp's `matchAt` in the port, `RegexAutomata/Util/Prefilter.lean`).
- `find` takes the haystack and a range, where Rust takes an `Input`. Not ported: the other
  searches and iterators, `replace_all`, the stream searches, the accessors.
-/
namespace Leangrep.AhoCorasick
open Packed (Match)

/-- `AhoCorasickKind`: which automaton an `AhoCorasick` holds. -/
inductive AhoCorasickKind where
  | noncontiguousNFA
  | dfa
  deriving BEq, Repr, Inhabited

/-- `AhoCorasick`: a searcher for a set of needles. -/
inductive AhoCorasick where
  | noncontiguous (nfa : Nfa.Noncontiguous.NFA)
  | dfa (dfa : DFA)
  deriving Inhabited

namespace AhoCorasick

/-- `AhoCorasickBuilder::build`: the automaton of the kind asked for, from the noncontiguous NFA
of the needles. -/
def new (kind : AhoCorasickKind) (patterns : Array ByteArray) : AhoCorasick :=
  let nfa := Nfa.Noncontiguous.NFA.new patterns
  match kind with
  | AhoCorasickKind.noncontiguousNFA => .noncontiguous nfa
  | AhoCorasickKind.dfa => .dfa (DFA.fromNoncontiguous nfa)

/-- `AhoCorasick::find`: the leftmost-first needle in `hay[start : stop]`. -/
def find (self : AhoCorasick) (hay : @& ByteArray) (start stop : Nat) : Option Match :=
  match self with
  | .noncontiguous n => tryFindFwd n hay false start stop
  | .dfa d => tryFindFwd d hay false start stop

end AhoCorasick

end Leangrep.AhoCorasick
