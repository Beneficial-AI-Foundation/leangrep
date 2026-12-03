import CODE.Leangrep.AhoCorasick.Nfa.Noncontiguous

/-!
Port of `aho-corasick-1.1.4/src/dfa.rs`: the DFA, a table with a transition for every state
and byte class, built from the noncontiguous NFA by following its failure transitions once
for each entry. A state's ID is its row's offset in the table (its index times the stride).

Deliberate differences from Rust:
- Leftmost-first only, no prefilter, IDs are `Nat` (as `Nfa/Noncontiguous.lean`).
- `start_kind` is `StartKind::Unanchored` only: `finish_build_one_start` with `Anchored::No`.
  `finish_build_both_starts` (a second copy of every state for anchored searches) and
  `StartKind::Anchored` are not ported; the port's anchored search of a needle set is the
  packed Rabin-Karp's `matchAt` (`RegexAutomata/Util/Prefilter.lean`).
- `byte_classes` is always on (the builder's default); `memory_usage` is not ported.
- `sparse_iter` is one recursion over the 256 bytes that carries its position in the state's
  transitions (Rust: two nested loops over the same order).
- An ID is multiplied by the stride where Rust shifts it by `stride2`: Lean's `Nat` shift goes
  through the big-number library even for small numbers.
-/
namespace Leangrep.AhoCorasick
open Leangrep.AhoCorasick.Util (Special)
open Leangrep.AhoCorasick.Nfa
open Leangrep.RegexAutomata.Util.Alphabet (ByteClasses)

/-- The DFA. `trans[sid + class]` is the next state; `«matches»[sid / stride - 2]` are the
pattern IDs of match state `sid`. -/
structure DFA where
  trans : Array Nat := #[]
  «matches» : Array (Array Nat) := #[]
  patternLens : Array Nat := #[]
  stateLen : Nat := 0
  alphabetLen : Nat := 0
  stride2 : Nat := 0
  byteClasses : ByteClasses := ByteClasses.singletons
  maxPatternLen : Nat := 0
  special : Special := {}
  deriving Inhabited

namespace DFA

def DEAD : Nat := 0

/-- `Automaton::start_state` (unanchored). -/
def startState (self : DFA) : Nat := self.special.startUnanchoredId

/-- `Automaton::next_state`. -/
@[inline] def nextState (self : @& DFA) (sid : Nat) (byte : UInt8) : Nat :=
  self.trans[sid + (self.byteClasses.get byte).toNat]!

@[inline] def isSpecial (self : @& DFA) (sid : Nat) : Bool := sid ≤ self.special.maxSpecialId
@[inline] def isDead (_self : @& DFA) (sid : Nat) : Bool := sid == DEAD
@[inline] def isMatch (self : @& DFA) (sid : Nat) : Bool := sid != DEAD && sid ≤ self.special.maxMatchId
def isStart (self : DFA) (sid : Nat) : Bool := sid == self.special.startUnanchoredId
def patternsLen (self : DFA) : Nat := self.patternLens.size
@[inline] def patternLen (self : @& DFA) (pid : Nat) : Nat := self.patternLens[pid]!
def matchLen (self : DFA) (sid : Nat) : Nat := self.«matches»[(sid >>> self.stride2) - 2]!.size
@[inline] def matchPattern (self : @& DFA) (sid index : Nat) : Nat :=
  self.«matches»[(sid >>> self.stride2) - 2]![index]!

end DFA

/-- `sparse_iter`: `f` once for each byte class, on the class's first byte, with the state's
transition on that byte (`FAIL` for none). `b` is the byte, `prevClass` the class of the byte
before (256 before the first), `i` the position in `sparse`, which is sorted by byte. -/
@[specialize] def sparseIter {σ : Type} (sparse : @& Array Noncontiguous.Transition)
    (classes : @& ByteClasses) (f : σ → UInt8 → UInt8 → Nat → σ) (acc : σ)
    (b : Nat := 0) (prevClass : Nat := 256) (i : Nat := 0) : σ :=
  if b < 256 then
    let byte := b.toUInt8
    let cls := classes.get byte
    let hit := if h : i < sparse.size then sparse[i].byte == byte else false
    let next := if hit then sparse[i]!.next else Noncontiguous.FAIL
    let acc := if cls.toNat != prevClass then f acc byte cls next else acc
    sparseIter sparse classes f acc (b + 1) cls.toNat (if hit then i + 1 else i)
  else acc
termination_by 256 - b

/-- `Builder::build_from_noncontiguous` with `finish_build_one_start` for an unanchored DFA.
A state's new ID is its old one times the stride (Rust: shifted by `stride2`). -/
def DFA.fromNoncontiguous (nnfa : Noncontiguous.NFA) : DFA :=
  let byteClasses := nnfa.byteClasses
  let stride2 := Noncontiguous.stride2 byteClasses
  let stride := 1 <<< stride2
  let stateLen := nnfa.states.size
  let numMatchStates := nnfa.special.maxMatchId - 1
  let (trans, ms) := (List.range stateLen).foldl
    (init := (Array.replicate (stateLen * stride) DFA.DEAD,
      Array.replicate numMatchStates (#[] : Array Nat)))
    fun (trans, ms) oldsid =>
      let state := nnfa.states[oldsid]!
      let newsid := oldsid * stride
      let ms := if state.isMatch then ms.set! (oldsid - 2) state.«matches» else ms
      let trans := sparseIter state.sparse byteClasses (acc := trans) fun trans byte cls oldnextsid =>
        let oldnextsid :=
          if oldnextsid == Noncontiguous.FAIL then
            if state.fail == Noncontiguous.DEAD then Noncontiguous.DEAD
            else nnfa.nextState false state.fail byte
          else oldnextsid
        trans.set! (newsid + cls.toNat) (oldnextsid * stride)
      (trans, ms)
  { trans, «matches» := ms, patternLens := nnfa.patternLens, stateLen
    alphabetLen := Noncontiguous.alphabetLen byteClasses, stride2, byteClasses
    maxPatternLen := nnfa.maxPatternLen
    special := {
      maxSpecialId := nnfa.special.maxSpecialId * stride
      maxMatchId := nnfa.special.maxMatchId * stride
      startUnanchoredId := nnfa.special.startUnanchoredId * stride
      startAnchoredId := DFA.DEAD } }

/-- `DFA::new`: the unanchored leftmost-first DFA of the needles. -/
def DFA.new (patterns : Array ByteArray) : DFA :=
  DFA.fromNoncontiguous (Noncontiguous.NFA.new patterns)

end Leangrep.AhoCorasick
