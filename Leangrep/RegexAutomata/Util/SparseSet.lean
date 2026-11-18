import Leangrep.RegexAutomata.Util.Primitives

/-!
Port of `regex-automata-0.4.15/src/util/sparse_set.rs`: a set of state IDs below a fixed
capacity that keeps insertion order, with constant-time insert, membership and clear.

Deliberate differences from Rust:
- Methods that change the set return the new set (and `insert` also Rust's `bool`).
- Not ported: `SparseSets` (a pair used by DFA determinization only), `memory_usage`, the
  iterator type (`iter` is the array of members in insertion order).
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

def contains (self : SparseSet) (id : StateID) : Bool :=
  let index := self.sparse[id.asUsize]!
  index.asUsize < self.len && self.dense[index.asUsize]! == id

/-- Insert `id`; the `Bool` says whether it was new. -/
def insert (self : SparseSet) (id : StateID) : SparseSet × Bool :=
  if self.contains id then (self, false)
  else
    let i := self.len
    if i < self.capacity then
      ({ len := i + 1, dense := self.dense.set! i id,
         sparse := self.sparse.set! id.asUsize (StateID.newUnchecked i) }, true)
    else panic! s!"{i} exceeds capacity of {self.capacity} when inserting {repr id}" -- unreachable: the set is sized to the NFA's state count

/-- The members in insertion order. -/
def iter (self : SparseSet) : Array StateID := self.dense.extract 0 self.len

end SparseSet

end Leangrep.RegexAutomata.Util
