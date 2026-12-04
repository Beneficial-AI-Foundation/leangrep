import CODE.Leangrep.RegexAutomata.Util.Primitives

/-!
Port of `regex-automata-0.4.15/src/dfa/remapper.rs`: swapping DFA states around while
remembering where each went, then rewriting every transition once at the end.

Deliberate differences from Rust:
- `Remappable` is a class whose methods return the updated automaton (Rust: `&mut self`);
  `swap` and `remap` take the automaton and return it.
- Only the dense DFA implements it (Rust's `onepass` impl: the port has no one-pass DFA).
-/
namespace Leangrep.RegexAutomata.Dfa

/-- A DFA whose states can be swapped and whose IDs can be rewritten. -/
class Remappable (R : Type) where
  stateLen : R → Nat
  stride2 : R → Nat
  swapStates : R → StateID → StateID → R
  remap : R → (StateID → StateID) → R

/-- `IndexMapper`: between premultiplied state IDs and state indices. -/
structure IndexMapper where
  stride2 : Nat

namespace IndexMapper
def toIndex (self : IndexMapper) (id : StateID) : Nat := id.asUsize >>> self.stride2
def toStateId (self : IndexMapper) (index : Nat) : StateID :=
  StateID.newUnchecked (index <<< self.stride2)
end IndexMapper

/-- The swaps made so far: `map[i]` is the ID of the state now at index `i`'s old place. -/
structure Remapper where
  map : Array StateID
  idxmap : IndexMapper

namespace Remapper
open Remappable

def new [Remappable R] (r : R) : Remapper :=
  let idxmap : IndexMapper := ⟨stride2 r⟩
  { map := (Array.range (stateLen r)).map idxmap.toStateId, idxmap }

/-- `swap`: swap two states of `r` and record it. -/
def swap [Remappable R] (self : Remapper) (r : R) (id1 id2 : StateID) : Remapper × R :=
  if id1 == id2 then (self, r)
  else
    let map := self.map.swapIfInBounds (self.idxmap.toIndex id1) (self.idxmap.toIndex id2)
    ({ self with map }, swapStates r id1 id2)

/-- `remap`: rewrite every transition of `r` to follow the swaps. A state's new ID is found
by following the swap cycle it is on. -/
def remap [Remappable R] (self : Remapper) (r : R) : R := Id.run do
  let oldmap := self.map
  let mut map := self.map
  for i in [0:stateLen r] do
    let curId := self.idxmap.toStateId i
    let mut newId := oldmap[i]!
    if curId == newId then continue
    repeat
      let id := oldmap[self.idxmap.toIndex newId]!
      if curId == id then
        map := map.set! i newId
        break
      newId := id
  let idxmap := self.idxmap
  return Remappable.remap r fun next => map[idxmap.toIndex next]!

end Remapper

end Leangrep.RegexAutomata.Dfa
