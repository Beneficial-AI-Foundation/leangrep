import CODE.Leangrep.AhoCorasick.Dfa
import CODE.Leangrep.AhoCorasick.Packed.RabinKarp

/-!
Port of `aho-corasick-1.1.4/src/automaton.rs`: the `Automaton` trait and the search every
automaton shares, `try_find_fwd` (leftmost, not overlapping).

Deliberate differences from Rust:
- `Automaton` is a class with the seven methods the search reads; `tryFindFwd` is specialised
  for each instance (Rust monomorphises it). Not ported: the overlapping and stream searches,
  the iterators, `earliest` (regex-automata never asks for it, and the match kind is never
  `Standard`), the prefilter branches (`prefilter(false)`), `memory_usage`.
- The search takes its range as `start` and `stop` (clamped to the haystack) and a flag for an
  anchored search, where Rust takes an `Input`; a match is the packed searcher's `Match`
  (Rust: the same `Match` type for both).
- A search that starts after its end returns `none` (`Input::is_done`).
-/
namespace Leangrep.AhoCorasick
open Packed (Match)

/-- `Automaton`: what `tryFindFwd` needs of an Aho-Corasick automaton. -/
class Automaton (A : Type) where
  startState : A → Bool → Nat
  nextState : A → Bool → Nat → UInt8 → Nat
  isSpecial : A → Nat → Bool
  isDead : A → Nat → Bool
  isMatch : A → Nat → Bool
  patternLen : A → Nat → Nat
  matchPattern : A → Nat → Nat → Nat

instance : Automaton Nfa.Noncontiguous.NFA where
  startState := Nfa.Noncontiguous.NFA.startState
  nextState := Nfa.Noncontiguous.NFA.nextState
  isSpecial := Nfa.Noncontiguous.NFA.isSpecial
  isDead := Nfa.Noncontiguous.NFA.isDead
  isMatch := Nfa.Noncontiguous.NFA.isMatch
  patternLen := Nfa.Noncontiguous.NFA.patternLen
  matchPattern := Nfa.Noncontiguous.NFA.matchPattern

instance : Automaton DFA where
  startState dfa _ := dfa.startState
  nextState dfa _ := dfa.nextState
  isSpecial := DFA.isSpecial
  isDead := DFA.isDead
  isMatch := DFA.isMatch
  patternLen := DFA.patternLen
  matchPattern := DFA.matchPattern

/-- `get_match`: match number `index` of match state `sid`, ending at `pos`. -/
@[inline] def getMatch {A : Type} [Automaton A] (aut : A) (sid index pos : Nat) : Match :=
  let pid := Automaton.matchPattern aut sid index
  ⟨pid, pos - Automaton.patternLen aut pid, pos⟩

/-- The loop of `try_find_fwd_imp`: from `pos` in state `sid`, with the last match seen. The
search goes on after a match (a longer needle of an earlier ID may start at the same place)
and ends in the dead state or at `stop`. -/
@[specialize] def findFwdGo {A : Type} [Automaton A] (aut : A) (hay : @& ByteArray)
    (anchored : Bool) (start stop pos sid : Nat) (mat : Option Match) : Option Match :=
  if pos < stop then
    let sid := Automaton.nextState aut anchored sid hay[pos]!
    if Automaton.isSpecial aut sid then
      if Automaton.isDead aut sid then mat
      else if Automaton.isMatch aut sid then
        let m := getMatch aut sid 0 (pos + 1)
        findFwdGo aut hay anchored start stop (pos + 1) sid
          (if anchored && m.start > start then mat else some m)
      else findFwdGo aut hay anchored start stop (pos + 1) sid mat
    else findFwdGo aut hay anchored start stop (pos + 1) sid mat
  else mat
termination_by stop - pos

/-- `try_find_fwd`: the leftmost-first needle in `hay[start : stop]` (anchored: at `start`). -/
@[specialize] def tryFindFwd {A : Type} [Automaton A] (aut : A) (hay : @& ByteArray)
    (anchored : Bool) (start stop : Nat) : Option Match :=
  let stop := min stop hay.size
  if start > stop then none else
  let sid := Automaton.startState aut anchored
  let mat := if Automaton.isMatch aut sid then some (getMatch aut sid 0 start) else none
  findFwdGo aut hay anchored start stop start sid mat

end Leangrep.AhoCorasick
