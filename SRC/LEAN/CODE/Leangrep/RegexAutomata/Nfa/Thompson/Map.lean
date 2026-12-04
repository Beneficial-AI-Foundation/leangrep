import CODE.Leangrep.RegexAutomata.Nfa.Thompson.Nfa

/-!
Port of `regex-automata-0.4.15/src/nfa/thompson/map.rs`: `Utf8BoundedMap`, a cache from the
transitions of a sparse state to the state already compiled with them, and `Utf8SuffixMap`, a
cache from one transition (from a state, on a byte range) to the range state compiled for it,
which the reverse compiler uses to share common suffixes. The `Utf8Compiler`
(`Compiler.lean`) uses it to share equal states, which makes a forward UTF-8 automaton
(almost) minimal. It is a cache, not a map: each hash has one slot, and a new entry evicts the
old one. Eviction only makes the NFA bigger, but which states are shared shows in the NFA, so
the hash (FNV-1a, 64-bit) and the slot count are Rust's.

Deliberate differences from Rust:
- `new` allocates the slots (Rust: `new` then `clear`). Rust's `clear` bumps a version number
  so it can reuse the allocation; the compiler here starts from a new map instead, which
  forgets every entry just the same, so there is no version field. Both maps.
- A slot is `Option` (Rust: a default entry whose version marks it absent).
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

/-- A transition from the state `from` on the bytes `start` to `end`. -/
structure Utf8SuffixKey where
  «from» : StateID
  start : UInt8
  «end» : UInt8
  deriving BEq, Inhabited

/-- A bounded cache from a transition to the state compiled for it. -/
structure Utf8SuffixMap where
  capacity : Nat
  map : Array (Option (Utf8SuffixKey × StateID))
  deriving Inhabited

namespace Utf8SuffixMap

/-- An empty map with `capacity` slots (at least 1). -/
def new (capacity : Nat) : Utf8SuffixMap :=
  { capacity := max capacity 1, map := Array.replicate (max capacity 1) none }

/-- The slot of `key`. -/
def hash (self : Utf8SuffixMap) (key : Utf8SuffixKey) : Nat := Id.run do
  let mut h := INIT
  h := (h ^^^ key.from.asUsize.toUInt64) * PRIME
  h := (h ^^^ key.start.toUInt64) * PRIME
  h := (h ^^^ key.end.toUInt64) * PRIME
  return (h % self.map.size.toUInt64).toNat

/-- The state cached for `key`, whose slot is `hash`. -/
def get (self : Utf8SuffixMap) (key : Utf8SuffixKey) (hash : Nat) : Option StateID :=
  match self.map[hash]? with
  | some (some (k, v)) => if k == key then some v else none
  | _ => none

/-- Cache `stateId` for `key`, whose slot is `hash`, evicting what was there. -/
def set (self : Utf8SuffixMap) (key : Utf8SuffixKey) (hash : Nat) (stateId : StateID) :
    Utf8SuffixMap :=
  { self with map := self.map.set! hash (some (key, stateId)) }

end Utf8SuffixMap

end Leangrep.RegexAutomata.Nfa.Thompson
