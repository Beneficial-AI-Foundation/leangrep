import Leangrep.RegexAutomata.Nfa.Thompson.Nfa

/-!
Port of `regex-automata-0.4.15/src/nfa/thompson/map.rs`: `Utf8BoundedMap`, a cache from the
transitions of a sparse state to the state already compiled with them. The `Utf8Compiler`
(`Compiler.lean`) uses it to share equal states, which makes a forward UTF-8 automaton
(almost) minimal. It is a cache, not a map: each hash has one slot, and a new entry evicts the
old one. Eviction only makes the NFA bigger, but which states are shared shows in the NFA, so
the hash (FNV-1a, 64-bit) and the slot count are Rust's.

Deliberate differences from Rust:
- `new` allocates the slots (Rust: `new` then `clear`). Rust's `clear` bumps a version number
  so it can reuse the allocation; the `Utf8Compiler` here starts from a new map instead, which
  forgets every entry just the same, so there is no version field.
- A slot is `Option` (Rust: a default entry whose version marks it absent).
- `Utf8SuffixMap` is not ported: only the reverse compiler uses it (D-006; P11.16, A-9).
-/
namespace Leangrep.RegexAutomata.Nfa.Thompson

private def PRIME : UInt64 := 1099511628211
private def INIT : UInt64 := 14695981039346656037

/-- A bounded cache from a sorted sequence of non-overlapping transitions to the ID of the
state holding exactly those transitions. -/
structure Utf8BoundedMap where
  /-- The number of slots. -/
  capacity : Nat
  /-- The slots, indexed by hash. -/
  map : Array (Option (Array Transition × StateID))
  deriving Inhabited

namespace Utf8BoundedMap

/-- An empty map with `capacity` slots (at least 1). -/
def new (capacity : Nat) : Utf8BoundedMap :=
  { capacity := max capacity 1, map := Array.replicate (max capacity 1) none }

/-- The slot of `key`. -/
def hash (self : Utf8BoundedMap) (key : Array Transition) : Nat := Id.run do
  let mut h := INIT
  for t in key do
    h := (h ^^^ t.start.toUInt64) * PRIME
    h := (h ^^^ t.end.toUInt64) * PRIME
    h := (h ^^^ t.next.asUsize.toUInt64) * PRIME
  return (h % self.map.size.toUInt64).toNat

/-- The state cached for `key`, whose slot is `hash`. -/
def get (self : Utf8BoundedMap) (key : Array Transition) (hash : Nat) : Option StateID :=
  match self.map[hash]? with
  | some (some (k, v)) => if k == key then some v else none
  | _ => none

/-- Cache `stateId` for `key`, whose slot is `hash`, evicting what was there. -/
def set (self : Utf8BoundedMap) (key : Array Transition) (hash : Nat) (stateId : StateID) :
    Utf8BoundedMap :=
  { self with map := self.map.set! hash (some (key, stateId)) }

end Utf8BoundedMap

end Leangrep.RegexAutomata.Nfa.Thompson
