import CODE.Leangrep.AhoCorasick.Ahocorasick
import PROOF.LeangrepProofs.AhoCorasick.Dfa

/-!
# Aho-Corasick: the searcher

Proofs about `Leangrep/AhoCorasick/Ahocorasick.lean` (PLAN.md P18.6g). In plain words:

* `AhoCorasick.find_spec`, `AhoCorasick.find_none_spec`: for needles none of which is empty, `find`
  of the automaton of either kind returns `some m` exactly when `m` is the leftmost-first match
  (`IsLeftmostFirst`: the smallest start, then the smallest needle index), and `none` exactly when no
  needle occurs.
* `AhoCorasick.find_eq_findAt`: `find` returns what the packed Rabin-Karp's `findAt` returns, for
  every haystack and range. It is rule 1 of PLAN.md Phase 18 for the prefilter of more than 64
  needles, which ran `findAt` until P18.6h.
-/

namespace Leangrep.AhoCorasick
open Packed Nfa.Noncontiguous

/-- primary-spec (aho-corasick): the search of either Aho-Corasick automaton returns exactly the leftmost-first match of
the non-empty patterns.
The search of either automaton is the leftmost-first match. -/
theorem AhoCorasick.find_spec (kind : AhoCorasickKind) (pats : Array ByteArray) (hpos : 0 < pats.size)
    (hne : ∀ i, i < pats.size → 0 < pats[i]!.size) (hay : ByteArray) (start stop : Nat) (m : Match) :
    (AhoCorasick.new kind pats).find hay start stop = some m ↔
      IsLeftmostFirst pats hay start (min stop hay.size) m := by
  cases kind with
  | noncontiguousNFA => exact tryFindFwd_spec _ pats _ (new_sem pats hpos hne) hne hay start stop m
  | dfa => exact tryFindFwd_spec _ pats _ (DFA.fromNoncontiguous_sem pats hpos hne) hne hay start stop m

/-- info: 'Leangrep.AhoCorasick.AhoCorasick.find_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AhoCorasick.find_spec

/-- The search of either automaton is `none` exactly when no needle occurs. -/
theorem AhoCorasick.find_none_spec (kind : AhoCorasickKind) (pats : Array ByteArray) (hpos : 0 < pats.size)
    (hne : ∀ i, i < pats.size → 0 < pats[i]!.size) (hay : ByteArray) (start stop : Nat) :
    (AhoCorasick.new kind pats).find hay start stop = none ↔
      NoOccurrence pats hay start (min stop hay.size) := by
  cases kind with
  | noncontiguousNFA => exact tryFindFwd_none_spec _ pats _ (new_sem pats hpos hne) hne hay start stop
  | dfa => exact tryFindFwd_none_spec _ pats _ (DFA.fromNoncontiguous_sem pats hpos hne) hne hay start stop

/-- info: 'Leangrep.AhoCorasick.AhoCorasick.find_none_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AhoCorasick.find_none_spec

/-- New equals old: the automaton's search is the packed Rabin-Karp's rolling scan. -/
theorem AhoCorasick.find_eq_findAt (kind : AhoCorasickKind) (pats : Array ByteArray) (rk : RabinKarp)
    (h : RabinKarp.new pats = some rk) (hay : ByteArray) (start stop : Nat) :
    (AhoCorasick.new kind pats).find hay start stop = rk.findAt hay start stop := by
  have wf := new_wf pats rk h
  have hpos := wf.size_pos
  have hne : ∀ i, i < pats.size → 0 < pats[i]!.size := fun i hi => by
    have h1 := wf.hashLen_le i hi
    have h2 := wf.hashLen_pos
    omega
  cases hr : rk.findAt hay start stop with
  | none =>
    exact (AhoCorasick.find_none_spec kind pats hpos hne hay start stop).2
      ((findAt_none_spec pats rk h hay start stop).1 hr)
  | some m =>
    exact (AhoCorasick.find_spec kind pats hpos hne hay start stop m).2
      ((findAt_spec pats rk h hay start stop m).1 hr)

/-- info: 'Leangrep.AhoCorasick.AhoCorasick.find_eq_findAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AhoCorasick.find_eq_findAt

end Leangrep.AhoCorasick
