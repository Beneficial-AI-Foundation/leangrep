import CODE.Leangrep.RegexAutomata.Nfa.Thompson.Nfa
import CODE.Leangrep.RegexAutomata.Util.Prefilter
import CODE.Leangrep.RegexAutomata.Util.Search
import SPEC.LeangrepSpec.Defs.RegexSyntax.Hir
import SPEC.LeangrepSpec.Defs.RegexSyntax.Hir.Interval
import SPEC.LeangrepSpec.Defs.RegexSyntax.Utf8

/-!
Definitions the specs are stated with, moved here from `PROOF/LeangrepProofs/RegexAutomata/Nfa/Thompson/Nfa.lean` (the proofs about them
stay there). Their names and namespaces are unchanged.
-/

namespace Leangrep.RegexAutomata.Nfa.Thompson
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir
open Leangrep.RegexAutomata.Util.Look (LookMatcher)
/-- The states `st` moves to. -/
def State.succs : State → List StateID
  | .byteRange t => [t.next]
  | .sparse s => s.transitions.toList.map (·.next)
  | .look _ next => [next]
  | .union alts => alts.toList
  | .binaryUnion a b => [a, b]
  | .capture next .. => [next]
  | .fail | .match _ => []

end Leangrep.RegexAutomata.Nfa.Thompson

namespace Leangrep.RegexAutomata.Nfa.Thompson
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir
open Leangrep.RegexAutomata.Util.Look (LookMatcher)
/-- What the search engines need of a compiled NFA. -/
structure NFA.WF (nfa : NFA) : Prop where
  succs_lt : ∀ sid : StateID, sid.asUsize < nfa.states.size → ∀ n ∈ (nfa.state sid).succs,
    n.asUsize < nfa.states.size
  anchored_lt : nfa.startAnchored.asUsize < nfa.states.size
  unanchored_lt : nfa.startUnanchored.asUsize < nfa.states.size
  patterns_lt : ∀ sid ∈ nfa.startPatterns.toList, sid.asUsize < nfa.states.size
  sparse_sorted : ∀ sid st, nfa.state sid = .sparse st →
    st.transitions.toList.Pairwise (fun a b => a.end < b.start) ∧ ∀ t ∈ st.transitions.toList, t.start ≤ t.end

end Leangrep.RegexAutomata.Nfa.Thompson

namespace Leangrep.RegexAutomata.Nfa.Thompson
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir
open Leangrep.RegexAutomata.Util.Look (LookMatcher)
/-- One move of a thread from `(state, position)`. Byte moves read `hay`; look moves ask the NFA's
look matcher with `hs` as the haystack's logical start. -/
inductive NFA.Step (nfa : NFA) (hay : ByteArray) (hs : Nat) : StateID × Nat → StateID × Nat → Prop
  | byteRange (sid : StateID) (t : Transition) (i : Nat) (b : UInt8) (h : nfa.state sid = .byteRange t)
      (hb : BytesAt hay i [b]) (hr : t.start ≤ b ∧ b ≤ t.end) : NFA.Step nfa hay hs (sid, i) (t.next, i + 1)
  | sparse (sid : StateID) (st : SparseTransitions) (t : Transition) (i : Nat) (b : UInt8)
      (h : nfa.state sid = .sparse st) (ht : t ∈ st.transitions.toList) (hb : BytesAt hay i [b])
      (hr : t.start ≤ b ∧ b ≤ t.end) : NFA.Step nfa hay hs (sid, i) (t.next, i + 1)
  | look (sid : StateID) (l : Look) (next : StateID) (i : Nat) (h : nfa.state sid = .look l next)
      (hl : nfa.lookMatcher.matches l hay i hs = true) : NFA.Step nfa hay hs (sid, i) (next, i)
  | union (sid : StateID) (alts : Array StateID) (next : StateID) (i : Nat) (h : nfa.state sid = .union alts)
      (hn : next ∈ alts.toList) : NFA.Step nfa hay hs (sid, i) (next, i)
  | binaryUnion1 (sid a b : StateID) (i : Nat) (h : nfa.state sid = .binaryUnion a b) :
      NFA.Step nfa hay hs (sid, i) (a, i)
  | binaryUnion2 (sid a b : StateID) (i : Nat) (h : nfa.state sid = .binaryUnion a b) :
      NFA.Step nfa hay hs (sid, i) (b, i)
  | capture (sid next : StateID) (pid : PatternID) (g slot : SmallIndex) (i : Nat)
      (h : nfa.state sid = .capture next pid g slot) : NFA.Step nfa hay hs (sid, i) (next, i)

end Leangrep.RegexAutomata.Nfa.Thompson

namespace Leangrep.RegexAutomata.Nfa.Thompson
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir
open Leangrep.RegexAutomata.Util.Look (LookMatcher)
/-- Zero or more moves. -/
inductive NFA.Path (nfa : NFA) (hay : ByteArray) (hs : Nat) : StateID × Nat → StateID × Nat → Prop
  | refl (x : StateID × Nat) : NFA.Path nfa hay hs x x
  | step (x y z : StateID × Nat) (h1 : NFA.Step nfa hay hs x y) (h2 : NFA.Path nfa hay hs y z) :
      NFA.Path nfa hay hs x z

end Leangrep.RegexAutomata.Nfa.Thompson

namespace Leangrep.RegexAutomata.Nfa.Thompson
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir
open Leangrep.RegexAutomata.Util.Look (LookMatcher)
/-- From `sid` at `s`, a path reaches a match state of pattern `pid` at `e`. -/
def NFA.AcceptsFrom (nfa : NFA) (hay : ByteArray) (hs : Nat) (sid : StateID) (pid : PatternID)
    (s e : Nat) : Prop :=
  ∃ m, NFA.Path nfa hay hs (sid, s) (m, e) ∧ nfa.state m = .match pid

end Leangrep.RegexAutomata.Nfa.Thompson

namespace Leangrep.RegexAutomata.Nfa.Thompson
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir
open Leangrep.RegexAutomata.Util.Look (LookMatcher)
/-- Pattern `pid` of `nfa` matches `[s, e)` inside the search `input`, in its haystack up to its end
(`input.logical`, A-80): from the anchored start state, or from the pattern's own in a search anchored
to it. -/
def NFA.InputMatch (nfa : NFA) (input : Input) (pid : PatternID) (s e : Nat) : Prop :=
  input.start ≤ s ∧ e ≤ input.end ∧
    match input.anchored with
    | .no => NFA.AcceptsFrom nfa input.logical input.haystackStart nfa.startAnchored pid s e
    | .yes => s = input.start ∧ NFA.AcceptsFrom nfa input.logical input.haystackStart nfa.startAnchored pid s e
    | .pattern p => s = input.start ∧ pid = p ∧
        ∃ sid, nfa.startPattern p = some sid ∧ NFA.AcceptsFrom nfa input.logical input.haystackStart sid pid s e

end Leangrep.RegexAutomata.Nfa.Thompson

namespace Leangrep.RegexAutomata.Nfa.Thompson
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir
open Leangrep.RegexAutomata.Util.Look (LookMatcher)
/-- With one start state for both, every match starts at the haystack's logical start (the compiler
leaves out the unanchored prefix only when every pattern begins with `\A`). -/
def NFA.StartsAnchored (nfa : NFA) : Prop :=
  nfa.startAnchored = nfa.startUnanchored → ∀ (hay : ByteArray) (hs s e : Nat) (pid : PatternID),
    NFA.AcceptsFrom nfa hay hs nfa.startAnchored pid s e → s = hs

end Leangrep.RegexAutomata.Nfa.Thompson

namespace Leangrep.RegexAutomata.Nfa.Thompson
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir
open Leangrep.RegexAutomata.Util.Look (LookMatcher)
/-- The answer of a half search: none when no pattern matches inside the search; else the end of a
match that starts where the leftmost matches start. -/
def NFA.HalfSpec (nfa : NFA) (input : Input) : Option HalfMatch → Prop
  | none => ∀ pid s e, ¬ nfa.InputMatch input pid s e
  | some hm => ∃ s, nfa.InputMatch input hm.pattern s hm.offset ∧
      ∀ pid s' e', nfa.InputMatch input pid s' e' → s ≤ s'

end Leangrep.RegexAutomata.Nfa.Thompson

namespace Leangrep.RegexAutomata.Nfa.Thompson
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir
open Leangrep.RegexAutomata.Util.Look (LookMatcher)
/-- What a search needs of its input: the span ends at or before the haystack's end, which is at
or before the haystack's size (A-80). -/
structure _root_.Leangrep.RegexAutomata.Input.Valid (input : Input) : Prop where
  end_le : input.end ≤ input.haystackEnd
  hend_le : input.haystackEnd ≤ input.haystack.size
  hs_le : input.haystackStart ≤ input.start
  size_lt : input.haystack.size < USize.size

end Leangrep.RegexAutomata.Nfa.Thompson

namespace Leangrep.RegexAutomata.Nfa.Thompson
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir
open Leangrep.RegexAutomata.Util.Look (LookMatcher)
/-- What the searches' skip needs of a prefilter, on one input: from any position, none means no
match starts from there on, and a candidate is not after the first position where a match starts.
It reads the haystack up to its end (`input.logical`, A-80). -/
def PrefilterSkips (pre : Util.Prefilter) (input : Input) (Starts : Nat → Prop) : Prop :=
  ∀ pos, input.start ≤ pos → pos ≤ input.end →
    match pre.find input.logical ⟨pos, input.end⟩ with
    | none => ∀ p, pos ≤ p → ¬ Starts p
    | some sp => pos ≤ sp.start ∧ ∀ p, pos ≤ p → p < sp.start → ¬ Starts p

end Leangrep.RegexAutomata.Nfa.Thompson

namespace Leangrep.RegexAutomata.Nfa.Thompson
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir
open Leangrep.RegexAutomata.Util.Look (LookMatcher)
/-- The positions where a match of `nfa` starts inside `input`. -/
def NFA.Starts (nfa : NFA) (input : Input) (p : Nat) : Prop := ∃ pid e, nfa.InputMatch input pid p e

end Leangrep.RegexAutomata.Nfa.Thompson
