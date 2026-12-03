import CODE.Leangrep.RegexAutomata.Nfa.Thompson.Builder

/-!
Port of `regex-automata-0.4.15/src/nfa/thompson/literal_trie.rs`: `LiteralTrie`, a prefix trie
of the branches of an alternation of literals (`bar|baz|foo` becomes `b(a(r|z))|foo`), compiled
to sparse and union states instead of one union over every branch. Leftmost-first semantics are
kept by giving each trie state "chunks" of transitions: a chunk ends where a literal ends, and
transitions never move across a chunk boundary (`sam|samwise` becomes `sam(?:|wise)`).

Deliberate differences from Rust:
- `ThompsonRef` is defined here (Rust: `compiler.rs`): the compiler imports this module.
- `State::chunks` is `allChunks`, since the field holding the frozen chunks is `chunks`. It
  returns index ranges into `transitions`, the active chunk last, instead of slices. A
  `Frame` holds its state and its position in that state's chunks instead of two iterators.
- `get_or_add_state` finds a byte in the active chunk by a linear scan instead of a binary
  search (same answer; a chunk has at most 256 transitions).
- Not ported: the `Debug` impls; `compile_to_hir` (test only) is in `Tests/AutomataNfa.lean`.
-/
namespace Leangrep.RegexAutomata.Nfa.Thompson

/-- A compiled sub-expression: the NFA sub-graph from `start` to `end` (Rust: `compiler.rs`). -/
structure ThompsonRef where
  start : StateID
  «end» : StateID
  deriving BEq, Repr, Inhabited

namespace LiteralTrie

/-- A transition in the trie, on `byte` to the state `next`. -/
structure Transition where
  byte : UInt8
  next : StateID
  deriving Inhabited

/-- A trie state. `chunks` are the frozen chunks, as index ranges into `transitions`; the
transitions after the last one form the active chunk. Marking the state as a match freezes
the active chunk. A leaf (no transitions) is always a match state. -/
structure State where
  transitions : Array Transition := #[]
  chunks : Array (Nat × Nat) := #[]
  deriving Inhabited

namespace State

/-- Where the active chunk starts in `transitions`. -/
def activeChunkStart (self : State) : Nat :=
  match self.chunks.back? with
  | some (_, stop) => stop
  | none => 0

/-- Mark this state as a match state: freeze the active chunk. A leaf already marked stays as
it is. -/
def addMatch (self : State) : State :=
  if self.transitions.isEmpty && !self.chunks.isEmpty then self
  else { self with chunks := self.chunks.push (self.activeChunkStart, self.transitions.size) }

def isLeaf (self : State) : Bool := self.transitions.isEmpty

/-- Every chunk, the active one last (so at least one, possibly empty). -/
def allChunks (self : State) : Array (Nat × Nat) :=
  self.chunks.push (self.activeChunkStart, self.transitions.size)

end State

/-- A frame of the depth-first traversal in `compile`: one trie state being compiled. -/
structure Frame where
  state : State
  /-- `state.allChunks`. -/
  chunks : Array (Nat × Nat)
  /-- The chunk being visited. -/
  chunk : Nat := 0
  /-- The next transition to visit, an index into `state.transitions`. -/
  pos : Nat
  /-- The NFA state of each chunk compiled so far, and `end` between chunks: the alternates
  of the union this frame becomes, earlier ones preferred. -/
  union : Array StateID := #[]
  /-- The NFA transitions of the chunk being visited. -/
  sparse : Array Thompson.Transition := #[]

def Frame.new (state : State) : Frame :=
  let chunks := state.allChunks
  { state, chunks, pos := chunks[0]!.1 }

end LiteralTrie

/-- A trie of literals that keeps leftmost-first semantics. -/
structure LiteralTrie where
  states : Array LiteralTrie.State := #[{}]
  /-- Add literals back to front (for a reverse NFA). -/
  rev : Bool := false
  deriving Inhabited

namespace LiteralTrie

def forward : LiteralTrie := {}
def reverse : LiteralTrie := { rev := true }

/-- The state `byte` leads to from `fromId` in its active chunk; added if there is none. -/
def getOrAddState (self : LiteralTrie) (fromId : StateID) (byte : UInt8) :
    Except BuildError (LiteralTrie × StateID) := do
  let st := self.states[fromId.asUsize]!
  let mut i := st.activeChunkStart
  while h : i < st.transitions.size do
    let t := st.transitions[i]
    if t.byte == byte then return (self, t.next)
    if t.byte > byte then break
    i := i + 1
  let next ← match StateID.new self.states.size with
    | .ok id => pure id
    | .error _ => throw (BuildError.tooManyStates self.states.size)
  let states := self.states.push {} |>.modify fromId.asUsize fun s =>
    { s with transitions := s.transitions.insertIdx! i { byte, next } }
  return ({ self with states }, next)

/-- Add a literal to the trie. -/
def add (self : LiteralTrie) (bytes : ByteArray) : Except BuildError LiteralTrie := do
  let mut trie := self
  let mut prev := StateID.ZERO
  for b in if self.rev then bytes.data.reverse else bytes.data do
    (trie, prev) ← trie.getOrAddState prev b
  return { trie with states := trie.states.modify prev.asUsize State.addMatch }

/-- Compile the trie with the builder: a depth-first traversal with an explicit stack, so the
call stack does not grow with the longest literal. Each trie state becomes a union over its
chunks (one sparse or range state each, with `end` between chunks); a transition to a leaf
goes to `end`. -/
def compile (self : LiteralTrie) : BuilderM ThompsonRef := do
  let endId ← Builder.addEmpty
  let mut stack : Array Frame := #[]
  let mut f := Frame.new self.states[0]!
  repeat
    if f.pos < f.chunks[f.chunk]!.2 then
      let t := f.state.transitions[f.pos]!
      f := { f with pos := f.pos + 1 }
      if self.states[t.next.asUsize]!.isLeaf then
        f := { f with sparse := f.sparse.push { start := t.byte, «end» := t.byte, next := endId } }
      else
        -- Patched to the child's union once the child's frame completes.
        f := { f with sparse := f.sparse.push { start := t.byte, «end» := t.byte, next := .ZERO } }
        stack := stack.push f
        f := Frame.new self.states[t.next.asUsize]!
      continue
    -- Every transition of the chunk is visited: it becomes a sparse state, unless empty.
    if !f.sparse.isEmpty then
      let chunkId ← if f.sparse.size == 1 then Builder.addRange f.sparse[0]!
        else Builder.addSparse f.sparse
      f := { f with sparse := #[], union := f.union.push chunkId }
    -- A second or later chunk means a match before it.
    if f.chunk + 1 < f.chunks.size then
      f := { f with union := f.union.push endId, chunk := f.chunk + 1,
                    pos := f.chunks[f.chunk + 1]!.1 }
      continue
    let start ← Builder.addUnion f.union
    match stack.back? with
    | none => return { start, «end» := endId }
    | some parent =>
      stack := stack.pop
      f := { parent with sparse := parent.sparse.modify (parent.sparse.size - 1)
                                      fun t => { t with next := start } }
  panic! "literal trie traversal" -- unreachable: the loop only ends by returning at the root

end LiteralTrie

end Leangrep.RegexAutomata.Nfa.Thompson
