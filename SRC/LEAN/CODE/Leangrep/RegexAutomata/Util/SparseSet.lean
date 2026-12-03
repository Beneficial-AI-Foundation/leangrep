import CODE.Leangrep.RegexAutomata.Util.Primitives

/-!
Port of `regex-automata-0.4.15/src/util/sparse_set.rs`: a set of state IDs below a fixed
capacity that keeps insertion order, with constant-time insert, membership and clear.

Deliberate differences from Rust:
- Methods that change the set return the new set (and `insert` also Rust's `bool`). `add` is
  the second half of `insert`, after its `contains` test, for a caller that tests first and
  so allocates no pair (the PikeVM, P12.3).
- `memoryUsage` is Rust's: four bytes (`StateID::SIZE`) for each entry of `dense` and `sparse`
  (the lazy DFA's cache adds it up, P17.2). Not ported: the iterator type (`iter` is the array
  of members in insertion order).
-/
namespace Leangrep.RegexAutomata.Util

/-- A sparse set of state IDs: `dense[0:len]` are the members, in insertion order, and
`sparse[id]` is the index of `id` in `dense` if `id` is a member. -/
structure SparseSet where
  len : Nat
  dense : Array StateID
  sparse : Array StateID
  deriving Inhabited

namespace SparseSet

def clear (self : SparseSet) : SparseSet := { self with len := 0 }

/-- Empty the set and give it room for IDs below `newCapacity`. -/
def resize (_ : SparseSet) (newCapacity : Nat) : SparseSet :=
  if newCapacity ≤ StateID.LIMIT then
    -- Rust keeps the old entries; no entry is read before it is written, so new ones do.
    { len := 0, dense := Array.replicate newCapacity StateID.ZERO,
      sparse := Array.replicate newCapacity StateID.ZERO }
  else panic! s!"sparse set capacity cannot exceed {StateID.LIMIT}" -- unreachable: capacities are NFA state counts, below StateID.LIMIT

def new (capacity : Nat) : SparseSet := ({ len := 0, dense := #[], sparse := #[] } : SparseSet).resize capacity

def capacity (self : SparseSet) : Nat := self.dense.size
def isEmpty (self : SparseSet) : Bool := self.len == 0

/-- `memory_usage`: `StateID::SIZE` (4) bytes for each entry of `dense` and of `sparse`. -/
def memoryUsage (self : SparseSet) : Nat := (self.dense.size + self.sparse.size) * 4

@[inline] def contains (self : SparseSet) (id : StateID) : Bool :=
  let index := self.sparse[id.asUsize]!
  index.asUsize < self.len && self.dense[index.asUsize]! == id

/-- Add `id`, which is not a member: Rust's `insert` after its `contains` test. For a caller
that tests first, since a pair (`insert`) is a heap cell in Lean. -/
@[inline] def add (self : SparseSet) (id : StateID) : SparseSet :=
  let i := self.len
  if i < self.capacity then
    { len := i + 1, dense := self.dense.set! i id,
      sparse := self.sparse.set! id.asUsize (StateID.newUnchecked i) }
  else panic! s!"{i} exceeds capacity of {self.capacity} when inserting {repr id}" -- unreachable: the set is sized to the NFA's state count

/-- Insert `id`; the `Bool` says whether it was new. -/
def insert (self : SparseSet) (id : StateID) : SparseSet × Bool :=
  if self.contains id then (self, false) else (self.add id, true)

/-- The members in insertion order. -/
def iter (self : SparseSet) : Array StateID := self.dense.extract 0 self.len

end SparseSet

/-- A pair of sparse sets of one capacity, for DFA determinization. -/
structure SparseSets where
  set1 : SparseSet
  set2 : SparseSet
  deriving Inhabited

namespace SparseSets

def new (capacity : Nat) : SparseSets := ⟨SparseSet.new capacity, SparseSet.new capacity⟩

/-- Empty both sets and give them room for IDs below `newCapacity`. -/
def resize (self : SparseSets) (newCapacity : Nat) : SparseSets :=
  ⟨self.set1.resize newCapacity, self.set2.resize newCapacity⟩

def clear (self : SparseSets) : SparseSets := ⟨self.set1.clear, self.set2.clear⟩

def memoryUsage (self : SparseSets) : Nat := self.set1.memoryUsage + self.set2.memoryUsage

def swap (self : SparseSets) : SparseSets := ⟨self.set2, self.set1⟩

end SparseSets

end Leangrep.RegexAutomata.Util
