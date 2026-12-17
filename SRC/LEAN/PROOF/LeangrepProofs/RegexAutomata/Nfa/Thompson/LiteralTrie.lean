import CODE.Leangrep.RegexAutomata.Nfa.Thompson.LiteralTrie
import PROOF.LeangrepProofs.RegexAutomata.Nfa.Thompson.Builder

/-!
# The literal trie (PLAN.md P20.13m)

`LiteralTrie.add` (`Leangrep/RegexAutomata/Nfa/Thompson/LiteralTrie.lean`) keeps a trie of byte
strings. `LiteralTrie.Accepts` is the set of strings the trie holds, `LiteralTrie.WF` is what `add`
keeps and `compile` needs, `LiteralTrie.add_spec` says `add` keeps `WF` and adds exactly the one
string, and `LiteralTrie.forward_wf` says the empty forward trie is well formed and holds nothing.

The proof goes through `getOrAddState` (a `while` loop over the active chunk, unfolded with
`Lean.Loop.forIn_eq_of_monadTail`): from a state `p` reached by the bytes read so far, the result is
the trie in which `p` has a child for the next byte, again with `WF` (a variant `WFx` that allows a
leaf with no chunks at the current state, the one `add` has just created), the same strings, and the
path extended (`Reach`). The last step, `markMatch` (`State.addMatch` on the end state), gives `WF`
back and adds the strings that reach the end state, which are the one string, by `parent_unique`.

Structure after lean-regex (`reference/lean-regex`, commit `b268c97`, Apache-2.0): the proofs of the
trie's loops follow `correctness/RegexCorrectness/NFA/Semantics/ProofData/Compile.lean`
(`Path.eq_or_path_next`) and `correctness/RegexCorrectness/NFA/Semantics/ProofData/Loop.lean`
(`Loop.introAux`), as the theorems say. Nothing is copied: that NFA is compiled over a `String`
semantics, and its library needs Mathlib (D-020).
-/
namespace Leangrep.RegexAutomata.Nfa.Thompson

/-- The byte strings a literal trie holds: follow transitions from state `v`; a state ends a string if
it is a match state (it has a frozen chunk, which `addMatch` pushes). -/
inductive LiteralTrie.Accepts (t : LiteralTrie) : Nat → List UInt8 → Prop
  | here (v : Nat) (st : LiteralTrie.State) (h : t.states[v]? = some st) (hm : st.chunks ≠ #[]) :
      LiteralTrie.Accepts t v []
  | step (v : Nat) (st : LiteralTrie.State) (tr : LiteralTrie.Transition) (rest : List UInt8)
      (h : t.states[v]? = some st) (ht : tr ∈ st.transitions.toList)
      (hr : LiteralTrie.Accepts t tr.next.asUsize rest) : LiteralTrie.Accepts t v (tr.byte :: rest)

/-- What `add` keeps and `compile` needs of a trie: transitions go forward (so the traversal ends),
the chunks tile a prefix of each state's transitions, the bytes inside a chunk rise strictly (a chunk
becomes a sparse state), and every state but the root that has no transitions is a match state. -/
structure LiteralTrie.WF (t : LiteralTrie) : Prop where
  nonempty : 0 < t.states.size
  next_lt : ∀ (v : Nat) (st : LiteralTrie.State), t.states[v]? = some st →
    ∀ tr ∈ st.transitions.toList, v < tr.next.asUsize ∧ tr.next.asUsize < t.states.size
  chunks_tile : ∀ (v : Nat) (st : LiteralTrie.State), t.states[v]? = some st →
    (∀ (j : Nat) (c : Nat × Nat), st.chunks[j]? = some c →
      c.1 ≤ c.2 ∧ c.2 ≤ st.transitions.size ∧ c.1 = (if j = 0 then 0 else (st.chunks[j - 1]!).2)) ∧
    st.activeChunkStart ≤ st.transitions.size
  chunk_sorted : ∀ (v : Nat) (st : LiteralTrie.State), t.states[v]? = some st →
    ∀ c ∈ st.allChunks.toList, ∀ i j, c.1 ≤ i → i < j → j < c.2 →
      st.transitions[i]!.byte < st.transitions[j]!.byte
  leaf_match : ∀ (v : Nat) (st : LiteralTrie.State), t.states[v]? = some st → 0 < v →
    st.transitions.isEmpty = true → st.chunks ≠ #[]
  parent_unique : ∀ (v1 v2 i j : Nat) (st1 st2 : LiteralTrie.State),
    t.states[v1]? = some st1 → t.states[v2]? = some st2 →
    ∀ (tr1 tr2 : LiteralTrie.Transition), st1.transitions[i]? = some tr1 → st2.transitions[j]? = some tr2 →
    tr1.next.asUsize = tr2.next.asUsize → v1 = v2 ∧ i = j

namespace LiteralTrie

def goaBody (st : State) (self : LiteralTrie) (byte : UInt8) (_ : Unit)
    (s : Option (LiteralTrie × StateID) × Nat) :
    Except BuildError (ForInStep (Option (LiteralTrie × StateID) × Nat)) :=
  let i := s.snd
  if h : i < st.transitions.size then
    let t := st.transitions[i]
    if (t.byte == byte) = true then pure (ForInStep.done (some (self, t.next), i))
    else
      if t.byte > byte then pure (ForInStep.done (none, i))
      else pure (ForInStep.yield (none, i + 1))
  else pure (ForInStep.done (none, i))

/-- The trie after `getOrAddState` pushed a leaf and inserted the transition `x` at `i` of `p`. -/
def insertChild (self : LiteralTrie) (p i : Nat) (x : Transition) : LiteralTrie :=
  { states := (self.states.push {}).modify p fun s =>
      { s with transitions := s.transitions.insertIdx! i x }
    rev := self.rev }

theorem goa_loop (self : LiteralTrie) (fromId : StateID) (byte : UInt8) :
  (forIn (m := Except BuildError) Lean.Loop.mk (none, (self.states[fromId.asUsize]!).activeChunkStart)
    (goaBody (self.states[fromId.asUsize]!) self byte)) =
  (forIn (m := Except BuildError) Lean.Loop.mk (none, (self.states[fromId.asUsize]!).activeChunkStart)
    (fun x __s =>
        have __r := __s.fst;
        let i := __s.snd;
        if h : i < (self.states[fromId.asUsize]!).transitions.size then
          have t := (self.states[fromId.asUsize]!).transitions[i];
          if (t.byte == byte) = true then pure (ForInStep.done (some (self, t.next), i))
          else
            if t.byte > byte then pure (ForInStep.done (none, i))
            else
              have i := i + 1;
              pure (ForInStep.yield (none, i))
        else pure (ForInStep.done (none, i)))) := rfl

theorem goa_eq (self : LiteralTrie) (fromId : StateID) (byte : UInt8) :
    self.getOrAddState fromId byte = (do
      let __s ← forIn (m := Except BuildError) Lean.Loop.mk (none, (self.states[fromId.asUsize]!).activeChunkStart)
        (goaBody (self.states[fromId.asUsize]!) self byte)
      match __s.fst with
      | some r => pure r
      | none =>
        match StateID.new self.states.size with
        | .ok id => pure (self.insertChild fromId.asUsize __s.snd (Transition.mk byte id), id)
        | .error _ => throw (BuildError.tooManyStates self.states.size)) := by
  rw [getOrAddState.eq_def]
  dsimp only
  rw [goa_loop]
  congr 1
  funext __s
  rcases __s with ⟨a, b⟩
  cases a <;> rfl

theorem goa_loop_spec (st : State) (self : LiteralTrie) (byte : UInt8) :
    ∀ (n i : Nat), st.transitions.size - i = n → i ≤ st.transitions.size →
      ∃ r j, forIn (m := Except BuildError) Lean.Loop.mk ((none : Option (LiteralTrie × StateID)), i)
          (goaBody st self byte) = .ok (r, j) ∧
        ((∃ tr : Transition, (∃ k : Nat, st.transitions[k]? = some tr) ∧ tr.byte = byte ∧ r = some (self, tr.next)) ∨
         (r = none ∧ i ≤ j ∧ j ≤ st.transitions.size ∧
           (∀ m, i ≤ m → m < j → st.transitions[m]!.byte < byte) ∧
           (j < st.transitions.size → byte < st.transitions[j]!.byte))) := by
  intro n
  induction n with
  | zero =>
    intro i hi hile
    refine ⟨none, i, ?_, Or.inr ⟨rfl, Nat.le_refl _, by omega, fun m h1 h2 => by omega, fun h => by omega⟩⟩
    simp only [ForIn.forIn]
    rw [Lean.Loop.forIn_eq_of_monadTail]
    have : ¬ i < st.transitions.size := by omega
    simp [goaBody, this]
    rfl
  | succ n ih =>
    intro i hi hile
    have hlt : i < st.transitions.size := by omega
    by_cases hb : (st.transitions[i].byte == byte) = true
    · refine ⟨some (self, st.transitions[i].next), i, ?_, Or.inl ⟨st.transitions[i], ⟨i, by simp [hlt]⟩, beq_iff_eq.1 hb, rfl⟩⟩
      simp only [ForIn.forIn]
      rw [Lean.Loop.forIn_eq_of_monadTail]
      simp [goaBody, hlt, hb]
      rfl
    by_cases hg : st.transitions[i].byte > byte
    · refine ⟨none, i, ?_, Or.inr ⟨rfl, Nat.le_refl _, by omega, fun m h1 h2 => by omega, fun _ => ?_⟩⟩
      · simp only [ForIn.forIn]
        rw [Lean.Loop.forIn_eq_of_monadTail]
        simp [goaBody, hlt, hb, hg]
        rfl
      · rw [getElem!_pos st.transitions i hlt]; exact hg
    · obtain ⟨r, j, hrun, hres⟩ := ih (i + 1) (by omega) (by omega)
      refine ⟨r, j, ?_, ?_⟩
      · simp only [ForIn.forIn] at hrun ⊢
        rw [Lean.Loop.forIn_eq_of_monadTail]
        simp [goaBody, hlt, hb, hg]
        exact hrun
      · rcases hres with hf | ⟨h1, h2, h3, h4, h5⟩
        · exact Or.inl hf
        · refine Or.inr ⟨h1, by omega, h3, fun m hm1 hm2 => ?_, h5⟩
          by_cases hmi : m = i
          · subst hmi
            rw [getElem!_pos st.transitions m hlt]
            have h1' : ¬ (st.transitions[m].byte == byte) = true := hb
            have h2' : ¬ st.transitions[m].byte > byte := hg
            rw [UInt8.lt_iff_toNat_lt]
            rw [gt_iff_lt, UInt8.lt_iff_toNat_lt] at h2'
            have : st.transitions[m].byte.toNat ≠ byte.toNat := fun h => h1' (by simp [UInt8.toNat_inj.1 h])
            omega
          · exact h4 m (by omega) hm2

section arr

theorem bang_of_get? {α : Type} [Inhabited α] {xs : Array α} {k : Nat} {y : α} (h : xs[k]? = some y) :
    xs[k]! = y := by simp [getElem!_def, h]

theorem insertIdx!_eq {α : Type} (xs : Array α) (i : Nat) (x : α) (hi : i ≤ xs.size) :
    xs.insertIdx! i x = xs.insertIdx i x hi := by
  unfold Array.insertIdx!; simp [hi]

theorem insertIdx!_size {α : Type} (xs : Array α) (i : Nat) (x : α) (hi : i ≤ xs.size) :
    (xs.insertIdx! i x).size = xs.size + 1 := by
  rw [insertIdx!_eq xs i x hi, Array.size_insertIdx]

theorem insertIdx!_get? {α : Type} (xs : Array α) (i : Nat) (x : α) (hi : i ≤ xs.size) (k : Nat) :
    (xs.insertIdx! i x)[k]? = if k < i then xs[k]? else if k = i then some x else xs[k - 1]? := by
  rw [insertIdx!_eq xs i x hi, Array.getElem?_insertIdx hi]
  by_cases h1 : k < i
  · simp [h1]
  · by_cases h2 : k = i
    · simp [h2, hi]
    · simp [h1, h2]

theorem insertIdx!_mem {α : Type} (xs : Array α) (i : Nat) (x : α) (hi : i ≤ xs.size) (a : α) :
    a ∈ (xs.insertIdx! i x).toList ↔ a = x ∨ a ∈ xs.toList := by
  rw [insertIdx!_eq xs i x hi, Array.mem_toList_iff, Array.mem_insertIdx, Array.mem_toList_iff]

theorem insertIdx!_getBang {α : Type} [Inhabited α] (xs : Array α) (idx : Nat) (x : α) (hidx : idx ≤ xs.size) :
    ∀ k, k < xs.size + 1 → (xs.insertIdx! idx x)[k]! =
      if k < idx then xs[k]! else if k = idx then x else xs[k - 1]! := by
  intro k hk
  have hkN : k < (xs.insertIdx! idx x).size := by rw [insertIdx!_size xs idx x hidx]; exact hk
  have hk' : (xs.insertIdx! idx x)[k]? = some (xs.insertIdx! idx x)[k] := Array.getElem?_eq_getElem hkN
  rw [bang_of_get? hk']
  have := insertIdx!_get? xs idx x hidx k
  rw [hk'] at this
  by_cases h1 : k < idx
  · simp only [h1, ↓reduceIte]; simp only [h1, ↓reduceIte] at this
    have h2 : xs[k]? = some xs[k] := by rw [Array.getElem?_eq_some_iff]; exact ⟨by omega, rfl⟩
    rw [h2] at this; rw [bang_of_get? h2]; exact Option.some.inj this
  · simp only [h1, ↓reduceIte]; simp only [h1, ↓reduceIte] at this
    by_cases h3 : k = idx
    · simp only [h3, ↓reduceIte]; simp only [h3, ↓reduceIte] at this; exact Option.some.inj this
    · simp only [h3, ↓reduceIte]; simp only [h3, ↓reduceIte] at this
      have h2 : xs[k - 1]? = some xs[k - 1] := by rw [Array.getElem?_eq_some_iff]; exact ⟨by omega, rfl⟩
      rw [h2] at this; rw [bang_of_get? h2]; exact Option.some.inj this

/-- The transitions' bytes stay strictly increasing on `[a, size + 1)` when a byte is inserted at its place. -/
theorem sorted_insert (xs : Array Transition) (a idx : Nat) (x : Transition) (hidx : idx ≤ xs.size)
    (ha : a ≤ idx)
    (hs : ∀ i j, a ≤ i → i < j → j < xs.size → xs[i]!.byte < xs[j]!.byte)
    (hl : ∀ m, a ≤ m → m < idx → xs[m]!.byte < x.byte)
    (hr : idx < xs.size → x.byte < xs[idx]!.byte) :
    ∀ i j, a ≤ i → i < j → j < xs.size + 1 →
      (xs.insertIdx! idx x)[i]!.byte < (xs.insertIdx! idx x)[j]!.byte := by
  have hget := insertIdx!_getBang xs idx x hidx
  intro i j hai hij hj
  rw [hget i (by omega), hget j hj]
  have lt_trans' : ∀ {u v w : UInt8}, u < v → v < w → u < w := fun h1 h2 => UInt8.lt_trans h1 h2
  by_cases hjl : j < idx
  · simp only [show i < idx by omega, hjl, ↓reduceIte]; exact hs i j hai hij (by omega)
  · simp only [hjl, ↓reduceIte]
    by_cases hji : j = idx
    · simp only [hji, show i < idx by omega, ↓reduceIte]; exact hl i hai (by omega)
    · simp only [hji, ↓reduceIte]
      have hxr := hr (by omega)
      -- xs[idx] ≤ xs[j-1]
      have hge : xs[idx]!.byte ≤ xs[j - 1]!.byte := by
        by_cases he : j - 1 = idx
        · rw [he]; exact UInt8.le_refl _
        · exact UInt8.le_of_lt (hs idx (j - 1) ha (by omega) (by omega))
      by_cases hil : i < idx
      · simp only [hil, ↓reduceIte]
        exact lt_trans' (hl i hai hil) (UInt8.lt_of_lt_of_le hxr hge)
      · simp only [hil, ↓reduceIte]
        by_cases hie : i = idx
        · simp only [hie, ↓reduceIte]; exact UInt8.lt_of_lt_of_le hxr hge
        · simp only [hie, ↓reduceIte]; exact hs (i - 1) (j - 1) (by omega) (by omega) (by omega)

end arr

theorem chunk_end_mono (cs : Array (Nat × Nat))
    (h : ∀ (j : Nat) (c : Nat × Nat), cs[j]? = some c →
      c.1 ≤ c.2 ∧ c.1 = (if j = 0 then 0 else (cs[j - 1]!).2)) :
    ∀ (m j : Nat) (c d : Nat × Nat), j ≤ m → cs[j]? = some c → cs[m]? = some d → c.2 ≤ d.2 := by
  intro m
  induction m with
  | zero =>
    intro j c d hj hc hd
    have : j = 0 := by omega
    subst this
    rw [hc] at hd; cases hd; exact Nat.le_refl _
  | succ m ih =>
    intro j c d hj hc hd
    by_cases hjm : j = m + 1
    · subst hjm; rw [hc] at hd; cases hd; exact Nat.le_refl _
    · have hlt : m + 1 < cs.size := by
        rw [Array.getElem?_eq_some_iff] at hd; obtain ⟨hh, _⟩ := hd; exact hh
      have he : cs[m]? = some cs[m] := Array.getElem?_eq_getElem (by omega)
      have h1 := ih j c cs[m] (by omega) hc he
      obtain ⟨hd1, hd2⟩ := h (m + 1) d hd
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hd2
      rw [bang_of_get? he] at hd2
      omega

/-- A state's frozen chunks end at or before where the active chunk starts. -/
theorem chunk_end_le_active (st : State)
    (htile : ∀ (j : Nat) (c : Nat × Nat), st.chunks[j]? = some c →
      c.1 ≤ c.2 ∧ c.2 ≤ st.transitions.size ∧ c.1 = (if j = 0 then 0 else (st.chunks[j - 1]!).2))
    (c : Nat × Nat) (hc : c ∈ st.chunks.toList) : c.2 ≤ st.activeChunkStart := by
  rw [Array.mem_toList_iff, Array.mem_iff_getElem?] at hc
  obtain ⟨j, hj⟩ := hc
  have hlt : j < st.chunks.size := by
    rw [Array.getElem?_eq_some_iff] at hj; exact hj.1
  have hne : st.chunks.back? = some st.chunks[st.chunks.size - 1] := by
    rw [Array.back?_eq_getElem?]; exact Array.getElem?_eq_getElem (by omega)
  have hlast : st.chunks[st.chunks.size - 1]? = some st.chunks[st.chunks.size - 1] :=
    Array.getElem?_eq_getElem (by omega)
  have := chunk_end_mono st.chunks (fun j c hc => ⟨(htile j c hc).1, (htile j c hc).2.2⟩)
    (st.chunks.size - 1) j c _ (by omega) hj hlast
  simp only [State.activeChunkStart, hne]
  exact this


section ic

theorem ic_size (t : LiteralTrie) (p i : Nat) (x : Transition) :
    (t.insertChild p i x).states.size = t.states.size + 1 := by
  simp [insertChild]

theorem ic_rev (t : LiteralTrie) (p i : Nat) (x : Transition) : (t.insertChild p i x).rev = t.rev := rfl

/-- The old state `p`, with `x` inserted at `i`. -/
def insState (st : State) (i : Nat) (x : Transition) : State :=
  { st with transitions := st.transitions.insertIdx! i x }

theorem ic_cases {t : LiteralTrie} {p i : Nat} {x : Transition} (hp : p < t.states.size) {v : Nat} {st : State}
    (hv : (t.insertChild p i x).states[v]? = some st) :
    (v = t.states.size ∧ st = {}) ∨
    (v ≠ t.states.size ∧ v = p ∧ ∃ st0, t.states[v]? = some st0 ∧ st = insState st0 i x) ∨
    (v ≠ t.states.size ∧ v ≠ p ∧ t.states[v]? = some st) := by
  simp only [insertChild, Array.getElem?_modify, Array.getElem?_push] at hv
  by_cases h1 : v = t.states.size
  · left
    refine ⟨h1, ?_⟩
    subst h1
    have : p ≠ t.states.size := by omega
    simp [this] at hv
    exact hv.symm
  · by_cases h2 : p = v
    · right; left
      subst h2
      simp [h1] at hv
      obtain ⟨a, ha, hb⟩ := hv
      exact ⟨h1, rfl, a, ha, hb.symm⟩
    · right; right
      simp [h1, h2] at hv
      exact ⟨h1, fun h => h2 h.symm, hv⟩

theorem ic_get_new {t : LiteralTrie} {p i : Nat} {x : Transition} (hp : p < t.states.size) :
    (t.insertChild p i x).states[t.states.size]? = some {} := by
  simp only [insertChild, Array.getElem?_modify, Array.getElem?_push]
  have : p ≠ t.states.size := by omega
  simp [this]

theorem ic_get_p {t : LiteralTrie} {p i : Nat} {x : Transition} {st : State} (hst : t.states[p]? = some st) :
    (t.insertChild p i x).states[p]? = some (insState st i x) := by
  have hp : p < t.states.size := by
    rw [Array.getElem?_eq_some_iff] at hst; exact hst.1
  simp only [insertChild, Array.getElem?_modify, Array.getElem?_push]
  have : p ≠ t.states.size := by omega
  simp [this, hst, insState]

end ic


/-- `WF`, except that a leaf with no chunks is allowed at `p` (the state `add` has just reached). -/
structure WFx (t : LiteralTrie) (p : Nat) : Prop where
  nonempty : 0 < t.states.size
  next_lt : ∀ (v : Nat) (st : LiteralTrie.State), t.states[v]? = some st →
    ∀ tr ∈ st.transitions.toList, v < tr.next.asUsize ∧ tr.next.asUsize < t.states.size
  chunks_tile : ∀ (v : Nat) (st : LiteralTrie.State), t.states[v]? = some st →
    (∀ (j : Nat) (c : Nat × Nat), st.chunks[j]? = some c →
      c.1 ≤ c.2 ∧ c.2 ≤ st.transitions.size ∧ c.1 = (if j = 0 then 0 else (st.chunks[j - 1]!).2)) ∧
    st.activeChunkStart ≤ st.transitions.size
  chunk_sorted : ∀ (v : Nat) (st : LiteralTrie.State), t.states[v]? = some st →
    ∀ c ∈ st.allChunks.toList, ∀ i j, c.1 ≤ i → i < j → j < c.2 →
      st.transitions[i]!.byte < st.transitions[j]!.byte
  leaf_match : ∀ (v : Nat) (st : LiteralTrie.State), t.states[v]? = some st → 0 < v → v ≠ p →
    st.transitions.isEmpty = true → st.chunks ≠ #[]
  parent_unique : ∀ (v1 v2 i j : Nat) (st1 st2 : LiteralTrie.State),
    t.states[v1]? = some st1 → t.states[v2]? = some st2 →
    ∀ (tr1 tr2 : LiteralTrie.Transition), st1.transitions[i]? = some tr1 → st2.transitions[j]? = some tr2 →
    tr1.next.asUsize = tr2.next.asUsize → v1 = v2 ∧ i = j

theorem WF.toX {t : LiteralTrie} (h : t.WF) (p : Nat) : WFx t p :=
  { nonempty := h.nonempty, next_lt := h.next_lt, chunks_tile := h.chunks_tile,
    chunk_sorted := h.chunk_sorted, leaf_match := fun v st hv hv0 _ => h.leaf_match v st hv hv0,
    parent_unique := h.parent_unique }

section icwf

variable {t : LiteralTrie} {p i : Nat} {x : Transition} {st : State}

theorem insState_chunks : (insState st i x).chunks = st.chunks := rfl
theorem insState_as : (insState st i x).activeChunkStart = st.activeChunkStart := rfl
theorem insState_size (hi : i ≤ st.transitions.size) :
    (insState st i x).transitions.size = st.transitions.size + 1 := insertIdx!_size _ _ _ hi

theorem ic_next_lt (hw : WFx t p) (hst : t.states[p]? = some st) (hi : i ≤ st.transitions.size)
    (hx : x.next.asUsize = t.states.size) :
    ∀ (v : Nat) (st' : LiteralTrie.State), (t.insertChild p i x).states[v]? = some st' →
      ∀ tr ∈ st'.transitions.toList, v < tr.next.asUsize ∧ tr.next.asUsize < (t.insertChild p i x).states.size := by
  have hp : p < t.states.size := by rw [Array.getElem?_eq_some_iff] at hst; exact hst.1
  intro v st' hv tr htr
  rw [ic_size]
  rcases ic_cases hp hv with ⟨h1, rfl⟩ | ⟨h1, h2, st0, h3, rfl⟩ | ⟨h1, h2, h3⟩
  · simp at htr
  · subst h2
    have h4 : st0 = st := Option.some.inj (h3.symm.trans hst)
    subst h4
    rcases (insertIdx!_mem st0.transitions i x hi tr).1 htr with rfl | hm
    · omega
    · have := hw.next_lt v st0 hst tr hm
      omega
  · have := hw.next_lt v st' h3 tr htr
    omega

theorem ic_chunks_tile (hw : WFx t p) (hst : t.states[p]? = some st) (hi : i ≤ st.transitions.size) :
    ∀ (v : Nat) (st' : LiteralTrie.State), (t.insertChild p i x).states[v]? = some st' →
    (∀ (j : Nat) (c : Nat × Nat), st'.chunks[j]? = some c →
      c.1 ≤ c.2 ∧ c.2 ≤ st'.transitions.size ∧ c.1 = (if j = 0 then 0 else (st'.chunks[j - 1]!).2)) ∧
    st'.activeChunkStart ≤ st'.transitions.size := by
  have hp : p < t.states.size := by rw [Array.getElem?_eq_some_iff] at hst; exact hst.1
  intro v st' hv
  rcases ic_cases hp hv with ⟨h1, rfl⟩ | ⟨h1, h2, st0, h3, rfl⟩ | ⟨h1, h2, h3⟩
  · refine ⟨fun j c hc => by simp at hc, ?_⟩
    simp [State.activeChunkStart]
  · subst h2
    have h4 : st0 = st := Option.some.inj (h3.symm.trans hst)
    subst h4
    obtain ⟨ht1, ht2⟩ := hw.chunks_tile _ st0 hst
    rw [insState_size hi]
    refine ⟨fun j c hc => ?_, by rw [insState_as]; omega⟩
    rw [insState_chunks] at hc
    have := ht1 j c hc
    rw [insState_chunks]
    omega
  · exact hw.chunks_tile v st' h3

theorem ic_chunk_sorted (hw : WFx t p) (hst : t.states[p]? = some st) (hi : i ≤ st.transitions.size)
    (hl : ∀ m, st.activeChunkStart ≤ m → m < i → st.transitions[m]!.byte < x.byte)
    (hr : i < st.transitions.size → x.byte < st.transitions[i]!.byte) (has : st.activeChunkStart ≤ i) :
    ∀ (v : Nat) (st' : LiteralTrie.State), (t.insertChild p i x).states[v]? = some st' →
    ∀ c ∈ st'.allChunks.toList, ∀ a b, c.1 ≤ a → a < b → b < c.2 →
      st'.transitions[a]!.byte < st'.transitions[b]!.byte := by
  have hp : p < t.states.size := by rw [Array.getElem?_eq_some_iff] at hst; exact hst.1
  intro v st' hv c hc a b hca hab hbc
  rcases ic_cases hp hv with ⟨h1, rfl⟩ | ⟨h1, h2, st0, h3, rfl⟩ | ⟨h1, h2, h3⟩
  · simp [State.allChunks, State.activeChunkStart] at hc
    subst hc; simp at hbc
  · subst h2
    have h4 : st0 = st := Option.some.inj (h3.symm.trans hst)
    subst h4
    have hall : (insState st0 i x).allChunks = st0.chunks.push (st0.activeChunkStart,
        (st0.transitions.insertIdx! i x).size) := rfl
    rw [hall, Array.toList_push, List.mem_append] at hc
    rcases hc with hc | hc
    · -- a frozen chunk: it ends before the insertion point
      have hle := chunk_end_le_active st0 (fun j c hc => (hw.chunks_tile _ st0 hst).1 j c hc) c hc
      have hmem : c ∈ st0.allChunks.toList := by
        simp only [State.allChunks, Array.toList_push, List.mem_append]; exact Or.inl hc
      have hs := hw.chunk_sorted _ st0 hst c hmem a b hca hab hbc
      have hg := insertIdx!_getBang st0.transitions i x hi
      show (st0.transitions.insertIdx! i x)[a]!.byte < (st0.transitions.insertIdx! i x)[b]!.byte
      rw [hg a (by omega), hg b (by omega)]
      simp only [show a < i by omega, show b < i by omega, ↓reduceIte]
      exact hs
    · simp only [List.mem_singleton] at hc
      subst hc
      have := sorted_insert st0.transitions st0.activeChunkStart i x hi has
        (fun a b h1 h2 h3 => hw.chunk_sorted _ st0 hst (st0.activeChunkStart, st0.transitions.size)
          (by simp [State.allChunks]) a b h1 h2 h3) hl hr
      exact this a b hca hab (by rw [insertIdx!_size _ _ _ hi] at hbc; exact hbc)
  · exact hw.chunk_sorted v st' h3 c hc a b hca hab hbc

theorem mem_of_get? {xs : Array Transition} {k : Nat} {tr : Transition} (h : xs[k]? = some tr) :
    tr ∈ xs.toList := by
  rw [Array.mem_toList_iff, Array.mem_iff_getElem?]; exact ⟨k, h⟩

theorem ic_leaf_match (hw : WFx t p) (hst : t.states[p]? = some st) (hi : i ≤ st.transitions.size) :
    ∀ (v : Nat) (st' : LiteralTrie.State), (t.insertChild p i x).states[v]? = some st' → 0 < v →
      v ≠ t.states.size → st'.transitions.isEmpty = true → st'.chunks ≠ #[] := by
  have hp : p < t.states.size := by rw [Array.getElem?_eq_some_iff] at hst; exact hst.1
  intro v st' hv hv0 hne hemp
  rcases ic_cases hp hv with ⟨h1, rfl⟩ | ⟨h1, h2, st0, h3, rfl⟩ | ⟨h1, h2, h3⟩
  · exact absurd h1 hne
  · exfalso
    have : (insState st0 i x).transitions.size = st0.transitions.size + 1 := by
      have h4 : st0 = st := Option.some.inj (h3.symm.trans (h2 ▸ hst))
      subst h4
      exact insState_size hi
    rw [Array.isEmpty_iff_size_eq_zero] at hemp
    omega
  · exact hw.leaf_match v st' h3 hv0 h2 hemp

theorem ic_trans (hp : p < t.states.size) {v a : Nat} {st' : State} {tr : Transition}
    (hv : (t.insertChild p i x).states[v]? = some st') (ha : st'.transitions[a]? = some tr)
    (hi : ∀ st0, t.states[p]? = some st0 → i ≤ st0.transitions.size) :
    (v = p ∧ a = i ∧ tr = x) ∨
    (∃ st0 k, t.states[v]? = some st0 ∧ st0.transitions[k]? = some tr ∧
      (v = p → a ≠ i ∧ k = if a < i then a else a - 1) ∧ (v ≠ p → k = a)) := by
  rcases ic_cases hp hv with ⟨h1, rfl⟩ | ⟨h1, h2, st0, h3, rfl⟩ | ⟨h1, h2, h3⟩
  · simp at ha
  · have hi' := hi st0 (h2 ▸ h3)
    have := insertIdx!_get? st0.transitions i x hi' a
    change (st0.transitions.insertIdx! i x)[a]? = some tr at ha
    rw [this] at ha
    by_cases h5 : a < i
    · simp only [h5, ↓reduceIte] at ha
      right; exact ⟨st0, a, h3, ha, fun _ => ⟨by omega, by simp [h5]⟩, fun h => absurd h2 h⟩
    · simp only [h5, ↓reduceIte] at ha
      by_cases h6 : a = i
      · simp only [h6, ↓reduceIte] at ha
        left; exact ⟨h2, h6, (Option.some.inj ha).symm⟩
      · simp only [h6, ↓reduceIte] at ha
        right; exact ⟨st0, a - 1, h3, ha, fun _ => ⟨h6, by simp [h5]⟩, fun h => absurd h2 h⟩
  · right; exact ⟨st', a, h3, ha, fun h => absurd h h2, fun _ => rfl⟩

theorem ic_parent_unique (hw : WFx t p) (hst : t.states[p]? = some st) (hi : i ≤ st.transitions.size)
    (hx : x.next.asUsize = t.states.size) :
    ∀ (v1 v2 a b : Nat) (st1 st2 : LiteralTrie.State),
      (t.insertChild p i x).states[v1]? = some st1 → (t.insertChild p i x).states[v2]? = some st2 →
      ∀ (tr1 tr2 : LiteralTrie.Transition), st1.transitions[a]? = some tr1 → st2.transitions[b]? = some tr2 →
      tr1.next.asUsize = tr2.next.asUsize → v1 = v2 ∧ a = b := by
  have hp : p < t.states.size := by rw [Array.getElem?_eq_some_iff] at hst; exact hst.1
  have hi' : ∀ st0, t.states[p]? = some st0 → i ≤ st0.transitions.size := by
    intro st0 h; have := Option.some.inj (h.symm.trans hst); subst this; exact hi
  intro v1 v2 a b st1 st2 h1 h2 tr1 tr2 ha hb hn
  rcases ic_trans hp h1 ha hi' with ⟨rfl, rfl, rfl⟩ | ⟨s1, k1, hs1, hk1, hp1, hq1⟩ <;>
  rcases ic_trans hp h2 hb hi' with ⟨rfl, rfl, rfl⟩ | ⟨s2, k2, hs2, hk2, hp2, hq2⟩
  · exact ⟨rfl, rfl⟩
  · exfalso
    have := (hw.next_lt v2 s2 hs2 tr2 (mem_of_get? hk2)).2
    omega
  · exfalso
    have := (hw.next_lt v1 s1 hs1 tr1 (mem_of_get? hk1)).2
    omega
  · obtain ⟨e1, e2⟩ := hw.parent_unique v1 v2 k1 k2 s1 s2 hs1 hs2 tr1 tr2 hk1 hk2 hn
    subst e1
    refine ⟨rfl, ?_⟩
    by_cases hv : v1 = p
    · obtain ⟨n1, m1⟩ := hp1 hv
      obtain ⟨n2, m2⟩ := hp2 hv
      split at m1 <;> split at m2 <;> omega
    · rw [hq1 hv] at e2; rw [hq2 hv] at e2; exact e2

theorem wfx_insertChild (hw : WFx t p) (hst : t.states[p]? = some st) (hi : i ≤ st.transitions.size)
    (has : st.activeChunkStart ≤ i)
    (hl : ∀ m, st.activeChunkStart ≤ m → m < i → st.transitions[m]!.byte < x.byte)
    (hr : i < st.transitions.size → x.byte < st.transitions[i]!.byte)
    (hx : x.next.asUsize = t.states.size) : WFx (t.insertChild p i x) x.next.asUsize :=
  { nonempty := by rw [ic_size]; have := hw.nonempty; omega
    next_lt := ic_next_lt hw hst hi hx
    chunks_tile := ic_chunks_tile hw hst hi
    chunk_sorted := ic_chunk_sorted hw hst hi hl hr has
    leaf_match := fun v st' hv hv0 hne => ic_leaf_match hw hst hi v st' hv hv0 (by rw [← hx]; exact hne)
    parent_unique := ic_parent_unique hw hst hi hx }

/-- A state of the old trie is a state of the new one with the same chunks and (at least) the same transitions. -/
theorem ic_old (hp : p < t.states.size) (hi : ∀ st0, t.states[p]? = some st0 → i ≤ st0.transitions.size)
    {v : Nat} {st0 : State} (hv : t.states[v]? = some st0) :
    ∃ st', (t.insertChild p i x).states[v]? = some st' ∧ st'.chunks = st0.chunks ∧
      ∀ tr ∈ st0.transitions.toList, tr ∈ st'.transitions.toList := by
  have hvl : v < t.states.size := by rw [Array.getElem?_eq_some_iff] at hv; exact hv.1
  by_cases h : v = p
  · subst h
    refine ⟨insState st0 i x, ic_get_p hv, rfl, fun tr htr => ?_⟩
    show tr ∈ (st0.transitions.insertIdx! i x).toList
    rw [insertIdx!_mem _ _ _ (hi st0 hv)]; exact Or.inr htr
  · refine ⟨st0, ?_, rfl, fun tr htr => htr⟩
    simp only [insertChild, Array.getElem?_modify, Array.getElem?_push]
    have : p ≠ v := fun e => h e.symm
    simp [this, show v ≠ t.states.size by omega, hv]

theorem ic_new_not_accepts (hp : p < t.states.size) (rest : List UInt8) :
    ¬ LiteralTrie.Accepts (t.insertChild p i x) t.states.size rest := by
  intro h
  cases h with
  | here _ st' h1 hm => rw [ic_get_new hp] at h1; cases h1; exact hm rfl
  | step _ st' tr _ h1 ht _ => rw [ic_get_new hp] at h1; cases h1; simp at ht

theorem ic_accepts (hst : t.states[p]? = some st) (hi : i ≤ st.transitions.size)
    (hx : x.next.asUsize = t.states.size) (v : Nat) (u : List UInt8) :
    LiteralTrie.Accepts (t.insertChild p i x) v u ↔ LiteralTrie.Accepts t v u := by
  have hp : p < t.states.size := by rw [Array.getElem?_eq_some_iff] at hst; exact hst.1
  have hi' : ∀ st0, t.states[p]? = some st0 → i ≤ st0.transitions.size := by
    intro st0 h; have := Option.some.inj (h.symm.trans hst); subst this; exact hi
  constructor
  · intro h
    induction h with
    | here v st' h hm =>
      rcases ic_cases hp h with ⟨h1, rfl⟩ | ⟨h1, h2, st0, h3, rfl⟩ | ⟨h1, h2, h3⟩
      · exact absurd rfl hm
      · exact LiteralTrie.Accepts.here v st0 h3 hm
      · exact LiteralTrie.Accepts.here v st' h3 hm
    | step v st' tr rest h ht hr ih =>
      rcases ic_cases hp h with ⟨h1, rfl⟩ | ⟨h1, h2, st0, h3, rfl⟩ | ⟨h1, h2, h3⟩
      · simp at ht
      · rcases (insertIdx!_mem st0.transitions i x (by rw [h2] at h3; exact hi' st0 h3) tr).1 ht with rfl | hm
        · exact absurd hr (by rw [hx]; exact ic_new_not_accepts hp rest)
        · exact LiteralTrie.Accepts.step v st0 tr rest h3 hm ih
      · exact LiteralTrie.Accepts.step v st' tr rest h3 ht ih
  · intro h
    induction h with
    | here v st0 h hm =>
      obtain ⟨st', h1, h2, _⟩ := ic_old (x := x) hp hi' h
      exact LiteralTrie.Accepts.here v st' h1 (by rw [h2]; exact hm)
    | step v st0 tr rest h ht hr ih =>
      obtain ⟨st', h1, h2, h3⟩ := ic_old (x := x) hp hi' h
      exact LiteralTrie.Accepts.step v st' tr rest h1 (h3 tr ht) ih

end icwf


/-- The bytes `w` lead from state `v` to state `q`, the last step last. -/
inductive Reach (t : LiteralTrie) (v : Nat) : List UInt8 → Nat → Prop
  | refl : Reach t v [] v
  | snoc (u q : Nat) (w : List UInt8) (st : State) (tr : Transition) (h : Reach t v w u)
      (hu : t.states[u]? = some st) (ht : tr ∈ st.transitions.toList) (hn : tr.next.asUsize = q) :
      Reach t v (w ++ [tr.byte]) q

section reach
variable {t : LiteralTrie}

theorem Reach.le (hw : ∀ (v : Nat) (st : LiteralTrie.State), t.states[v]? = some st →
    ∀ tr ∈ st.transitions.toList, v < tr.next.asUsize) {v q : Nat} {w : List UInt8}
    (h : Reach t v w q) : v ≤ q := by
  induction h with
  | refl => exact Nat.le_refl _
  | snoc u q w st tr h hu ht hn ih => have := hw u st hu tr ht; omega

theorem Reach.cons {v n q : Nat} {rest : List UInt8} {st : State} {tr : Transition}
    (h : Reach t n rest q) (hv : t.states[v]? = some st) (ht : tr ∈ st.transitions.toList)
    (hn : tr.next.asUsize = n) : Reach t v (tr.byte :: rest) q := by
  induction h with
  | refl => exact Reach.snoc v _ [] st tr Reach.refl hv ht hn
  | snoc u q w st' tr' h hu ht' hn' ih =>
    have := Reach.snoc u q (tr.byte :: w) st' tr' ih hu ht' hn'
    simpa using this

theorem Reach.accepts {v q : Nat} {w k : List UInt8} (h : Reach t v w q) (hk : LiteralTrie.Accepts t q k) :
    LiteralTrie.Accepts t v (w ++ k) := by
  induction h generalizing k with
  | refl => simpa using hk
  | snoc u q w st tr h hu ht hn ih =>
    have := ih (LiteralTrie.Accepts.step u st tr k hu ht (by rw [hn]; exact hk))
    simpa using this

theorem get?_of_mem {xs : Array Transition} {tr : Transition} (h : tr ∈ xs.toList) : ∃ k : Nat, xs[k]? = some tr := by
  rw [Array.mem_toList_iff, Array.mem_iff_getElem?] at h; exact h

theorem Reach.unique {p : Nat} (hw : WFx t p) {v q : Nat} {w : List UInt8} (h : Reach t v w q) :
    ∀ w', Reach t v w' q → w = w' := by
  have hlt := fun v st hv tr htr => (hw.next_lt v st hv tr htr).1
  induction h with
  | refl =>
    intro w' h'
    cases h' with
    | refl => rfl
    | snoc u _ w2 st tr h2 hu ht hn =>
      have := Reach.le hlt h2
      have := hlt u st hu tr ht
      omega
  | snoc u q w st tr h hu ht hn ih =>
    intro w' h'
    cases h' with
    | refl =>
      have := Reach.le hlt h
      have := hlt u st hu tr ht
      omega
    | snoc u2 _ w2 st2 tr2 h2 hu2 ht2 hn2 =>
      obtain ⟨a, ha⟩ := get?_of_mem ht
      obtain ⟨b, hb⟩ := get?_of_mem ht2
      obtain ⟨e1, e2⟩ := hw.parent_unique u u2 a b st st2 hu hu2 tr tr2 ha hb (by rw [hn, hn2])
      subst e1
      have e3 : st = st2 := Option.some.inj (hu.symm.trans hu2)
      subst e3
      subst e2
      have e4 : tr = tr2 := Option.some.inj (ha.symm.trans hb)
      subst e4
      rw [ih w2 h2]

end reach


theorem Reach.ic {t : LiteralTrie} {p i : Nat} {x : Transition} (hp : p < t.states.size)
    (hi : ∀ st0, t.states[p]? = some st0 → i ≤ st0.transitions.size) {v q : Nat} {w : List UInt8}
    (h : Reach t v w q) : Reach (t.insertChild p i x) v w q := by
  induction h with
  | refl => exact Reach.refl
  | snoc u q w st tr h hu ht hn ih =>
    obtain ⟨st', h1, _, h3⟩ := ic_old (x := x) hp hi hu
    exact Reach.snoc u q w st' tr ih h1 (h3 tr ht) hn

/-- A state with a transition makes the waiver of `leaf_match` vacuous. -/
theorem WFx.nonleaf {t : LiteralTrie} {p : Nat} (hw : WFx t p) {st : State} (hst : t.states[p]? = some st)
    (hne : st.transitions.size ≠ 0) (q : Nat) : WFx t q :=
  { hw with
    leaf_match := fun v st' hv hv0 _ hemp => by
      by_cases h : v = p
      · subst h
        have := Option.some.inj (hv.symm.trans hst); subst this
        rw [Array.isEmpty_iff_size_eq_zero] at hemp; exact absurd hemp hne
      · exact hw.leaf_match v st' hv hv0 h hemp }

theorem getOrAddState_spec {t t' : LiteralTrie} {p c : StateID} {b : UInt8} {w : List UInt8}
    (hw : WFx t p.asUsize) (hr : Reach t 0 w p.asUsize) (hp : p.asUsize < t.states.size)
    (h : t.getOrAddState p b = .ok (t', c)) :
    WFx t' c.asUsize ∧ Reach t' 0 (w ++ [b]) c.asUsize ∧ c.asUsize < t'.states.size ∧
      (∀ v u, LiteralTrie.Accepts t' v u ↔ LiteralTrie.Accepts t v u) ∧ t'.rev = t.rev := by
  have hst : t.states[p.asUsize]? = some t.states[p.asUsize] := Array.getElem?_eq_getElem hp
  have hbang : t.states[p.asUsize]! = t.states[p.asUsize] := bang_of_get? hst
  rw [goa_eq, hbang] at h
  have has := (hw.chunks_tile _ _ hst).2
  obtain ⟨r, j, hrun, hres⟩ := goa_loop_spec t.states[p.asUsize] t b
    (t.states[p.asUsize].transitions.size - t.states[p.asUsize].activeChunkStart)
    t.states[p.asUsize].activeChunkStart rfl has
  rw [hrun] at h
  simp only [bind, Except.bind] at h
  rcases hres with ⟨tr, ⟨k, hk⟩, hb, rfl⟩ | ⟨rfl, h1, h2, h3, h4⟩
  · -- found
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hmem := mem_of_get? hk
    have hne : t.states[p.asUsize].transitions.size ≠ 0 := by
      rw [Array.getElem?_eq_some_iff] at hk; obtain ⟨hh, _⟩ := hk; omega
    have hlt := hw.next_lt _ _ hst tr hmem
    refine ⟨hw.nonleaf hst hne _, ?_, hlt.2, fun _ _ => Iff.rfl, rfl⟩
    have := Reach.snoc (t := t) (v := 0) p.asUsize tr.next.asUsize w _ tr hr hst hmem rfl
    rw [hb] at this; exact this
  · -- a new state
    cases hn : StateID.new t.states.size with
    | error e => simp [hn] at h
    | ok id =>
      simp only [hn, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hx : id.asUsize = t.states.size := StateID.new_asUsize hn
      have hxx : (Transition.mk b id).next.asUsize = t.states.size := hx
      have hi : j ≤ t.states[p.asUsize].transitions.size := h2
      have hi' : ∀ st0, t.states[p.asUsize]? = some st0 → j ≤ st0.transitions.size := by
        intro st0 h; have := Option.some.inj (h.symm.trans hst); subst this; exact hi
      refine ⟨wfx_insertChild hw hst hi h1 (fun m hm1 hm2 => h3 m hm1 hm2) h4 hxx, ?_, ?_, ?_, rfl⟩
      · have h5 := Reach.snoc (t := t.insertChild p.asUsize j (Transition.mk b id)) (v := 0) p.asUsize id.asUsize w
          (insState t.states[p.asUsize] j (Transition.mk b id)) (Transition.mk b id) (hr.ic hp hi')
          (ic_get_p hst) (by
            show _ ∈ (t.states[p.asUsize].transitions.insertIdx! j (Transition.mk b id)).toList
            rw [insertIdx!_mem _ _ _ hi]; exact Or.inl rfl) rfl
        exact h5
      · rw [ic_size, ← hx]; omega
      · exact ic_accepts hst hi hxx


section mm

theorem addMatch_trans (st : State) : st.addMatch.transitions = st.transitions := by
  unfold State.addMatch; split <;> rfl

theorem addMatch_chunks_ne (st : State) : st.addMatch.chunks ≠ #[] := by
  unfold State.addMatch
  split
  · rename_i h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    intro he
    have := h.2
    rw [he] at this; simp at this
  · intro he
    have := congrArg Array.size he
    simp at this

theorem addMatch_cases (st : State) :
    (st.addMatch = st ∧ st.chunks ≠ #[]) ∨
    st.addMatch = { st with chunks := st.chunks.push (st.activeChunkStart, st.transitions.size) } := by
  unfold State.addMatch
  split
  · rename_i h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    left
    refine ⟨rfl, ?_⟩
    intro he
    have := h.2
    rw [he] at this; simp at this
  · right; rfl

theorem push_bang_lt {α : Type} [Inhabited α] (cs : Array α) (x : α) (k : Nat) (hk : k < cs.size) :
    (cs.push x)[k]! = cs[k]! := by
  have h1 : (cs.push x)[k]? = some cs[k] := by
    simp only [Array.getElem?_push, show k ≠ cs.size by omega, ↓reduceIte]; exact Array.getElem?_eq_getElem hk
  rw [bang_of_get? h1, bang_of_get? (Array.getElem?_eq_getElem hk)]

/-- The trie after marking the state `q` as a match state (the last step of `add`). -/
def markMatch (t : LiteralTrie) (q : Nat) : LiteralTrie :=
  { t with states := t.states.modify q State.addMatch }

theorem mm_cases {t : LiteralTrie} {q v : Nat} {st : State} (hv : (markMatch t q).states[v]? = some st) :
    (v = q ∧ ∃ st0, t.states[v]? = some st0 ∧ st = st0.addMatch) ∨ (v ≠ q ∧ t.states[v]? = some st) := by
  simp only [markMatch, Array.getElem?_modify] at hv
  by_cases h : q = v
  · subst h
    simp at hv
    obtain ⟨a, ha, hb⟩ := hv
    left; exact ⟨rfl, a, ha, hb.symm⟩
  · simp [h] at hv
    right; exact ⟨fun e => h e.symm, hv⟩

theorem mm_old {t : LiteralTrie} {q v : Nat} {st0 : State} (hv : t.states[v]? = some st0) :
    ∃ st, (markMatch t q).states[v]? = some st ∧ st.transitions = st0.transitions ∧
      (st0.chunks ≠ #[] → st.chunks ≠ #[]) ∧ (v = q → st.chunks ≠ #[]) := by
  simp only [markMatch, Array.getElem?_modify]
  by_cases h : q = v
  · subst h
    refine ⟨st0.addMatch, by simp [hv], addMatch_trans st0, fun _ => addMatch_chunks_ne st0, fun _ => addMatch_chunks_ne st0⟩
  · exact ⟨st0, by simp [h, hv], rfl, fun x => x, fun e => absurd e.symm h⟩

end mm


section mmwf
variable {t : LiteralTrie} {q : Nat}

theorem mm_size (t : LiteralTrie) (q : Nat) : (markMatch t q).states.size = t.states.size := by
  simp [markMatch]

theorem mm_trans {v : Nat} {st : State} (hv : (markMatch t q).states[v]? = some st) :
    ∃ st0, t.states[v]? = some st0 ∧ st.transitions = st0.transitions := by
  rcases mm_cases hv with ⟨_, st0, h1, rfl⟩ | ⟨_, h2⟩
  · exact ⟨st0, h1, addMatch_trans st0⟩
  · exact ⟨st, h2, rfl⟩

theorem mm_chunks_tile (hw : WFx t q) :
    ∀ (v : Nat) (st : LiteralTrie.State), (markMatch t q).states[v]? = some st →
    (∀ (j : Nat) (c : Nat × Nat), st.chunks[j]? = some c →
      c.1 ≤ c.2 ∧ c.2 ≤ st.transitions.size ∧ c.1 = (if j = 0 then 0 else (st.chunks[j - 1]!).2)) ∧
    st.activeChunkStart ≤ st.transitions.size := by
  intro v st hv
  rcases mm_cases hv with ⟨hvq, st0, h1, rfl⟩ | ⟨_, h2⟩
  · obtain ⟨ht1, ht2⟩ := hw.chunks_tile v st0 h1
    rcases addMatch_cases st0 with ⟨he, _⟩ | he
    · rw [he]; exact ⟨ht1, ht2⟩
    · rw [he]
      refine ⟨fun j c hc => ?_, ?_⟩
      · simp only [Array.getElem?_push] at hc
        by_cases hj : j = st0.chunks.size
        · simp only [hj, ↓reduceIte, Option.some.injEq] at hc
          subst hc
          refine ⟨ht2, Nat.le_refl _, ?_⟩
          by_cases hj0 : j = 0
          · simp only [hj0, ↓reduceIte]
            have : st0.chunks = #[] := by
              apply Array.eq_empty_of_size_eq_zero; omega
            simp [State.activeChunkStart, this]
          · simp only [hj0, ↓reduceIte]
            have hlt : j - 1 < st0.chunks.size := by omega
            rw [push_bang_lt _ _ _ hlt]
            have hne : st0.chunks.back? = some st0.chunks[st0.chunks.size - 1] := by
              rw [Array.back?_eq_getElem?]; exact Array.getElem?_eq_getElem (by omega)
            have hb : st0.chunks[j - 1]! = st0.chunks[st0.chunks.size - 1] := by
              rw [bang_of_get? (Array.getElem?_eq_getElem hlt)]; congr 1; omega
            rw [hb]
            simp only [State.activeChunkStart, hne]
        · simp only [hj, ↓reduceIte] at hc
          obtain ⟨a1, a2, a3⟩ := ht1 j c hc
          have hjl : j < st0.chunks.size := by
            rw [Array.getElem?_eq_some_iff] at hc; exact hc.1
          refine ⟨a1, a2, ?_⟩
          show c.1 = (if j = 0 then 0 else ((st0.chunks.push (st0.activeChunkStart, st0.transitions.size))[j - 1]!).2)
          by_cases hj0 : j = 0
          · simp only [hj0, ↓reduceIte] at a3 ⊢; exact a3
          · simp only [hj0, ↓reduceIte] at a3 ⊢
            rw [push_bang_lt _ _ _ (by omega)]; exact a3
      · simp [State.activeChunkStart, Array.back?_push]
  · exact hw.chunks_tile v st h2

theorem mm_chunk_sorted (hw : WFx t q) :
    ∀ (v : Nat) (st : LiteralTrie.State), (markMatch t q).states[v]? = some st →
    ∀ c ∈ st.allChunks.toList, ∀ i j, c.1 ≤ i → i < j → j < c.2 →
      st.transitions[i]!.byte < st.transitions[j]!.byte := by
  intro v st hv c hc i j hi hij hj
  rcases mm_cases hv with ⟨hvq, st0, h1, rfl⟩ | ⟨_, h2⟩
  · rcases addMatch_cases st0 with ⟨he, _⟩ | he
    · rw [he] at hc ⊢; exact hw.chunk_sorted v st0 h1 c hc i j hi hij hj
    · rw [he] at hc ⊢
      have hall : ({ st0 with chunks := st0.chunks.push (st0.activeChunkStart, st0.transitions.size) } : State).allChunks
          = (st0.chunks.push (st0.activeChunkStart, st0.transitions.size)).push
            (st0.transitions.size, st0.transitions.size) := by
        simp [State.allChunks, State.activeChunkStart, Array.back?_push]
      rw [hall, Array.toList_push, Array.toList_push, List.mem_append, List.mem_append] at hc
      rcases hc with (hc | hc) | hc
      · exact hw.chunk_sorted v st0 h1 c (by simp only [State.allChunks, Array.toList_push, List.mem_append]; exact Or.inl hc) i j hi hij hj
      · simp only [List.mem_singleton] at hc
        subst hc
        exact hw.chunk_sorted v st0 h1 _ (by simp [State.allChunks]) i j hi hij hj
      · simp only [List.mem_singleton] at hc
        subst hc
        simp only at hi hj
        omega
  · exact hw.chunk_sorted v st h2 c hc i j hi hij hj

theorem mm_wf (hw : WFx t q) : (markMatch t q).WF :=
  { nonempty := by rw [mm_size]; exact hw.nonempty
    next_lt := by
      intro v st hv tr htr
      rw [mm_size]
      obtain ⟨st0, h1, h2⟩ := mm_trans hv
      rw [h2] at htr
      exact hw.next_lt v st0 h1 tr htr
    chunks_tile := mm_chunks_tile hw
    chunk_sorted := mm_chunk_sorted hw
    leaf_match := by
      intro v st hv hv0 hemp
      rcases mm_cases hv with ⟨_, st0, h1, rfl⟩ | ⟨h2, h3⟩
      · exact addMatch_chunks_ne st0
      · exact hw.leaf_match v st h3 hv0 h2 hemp
    parent_unique := by
      intro v1 v2 i j st1 st2 h1 h2 tr1 tr2 hi hj hn
      obtain ⟨s1, hs1, e1⟩ := mm_trans h1
      obtain ⟨s2, hs2, e2⟩ := mm_trans h2
      rw [e1] at hi; rw [e2] at hj
      exact hw.parent_unique v1 v2 i j s1 s2 hs1 hs2 tr1 tr2 hi hj hn }

theorem Reach.mm {v w' : Nat} {w : List UInt8} (h : Reach t v w w') : Reach (markMatch t q) v w w' := by
  induction h with
  | refl => exact Reach.refl
  | snoc u q' w st tr h hu ht hn ih =>
    obtain ⟨st', h1, h2, _⟩ := mm_old (q := q) hu
    exact Reach.snoc u q' w st' tr ih h1 (by rw [h2]; exact ht) hn

theorem mm_accepts (hq : ∃ st0, t.states[q]? = some st0) (v : Nat) (u : List UInt8) :
    LiteralTrie.Accepts (markMatch t q) v u ↔ LiteralTrie.Accepts t v u ∨ Reach t v u q := by
  constructor
  · intro h
    induction h with
    | here v st' h hm =>
      rcases mm_cases h with ⟨hvq, st0, h1, rfl⟩ | ⟨h2, h3⟩
      · by_cases hc : st0.chunks ≠ #[]
        · exact Or.inl (LiteralTrie.Accepts.here v st0 h1 hc)
        · subst hvq; exact Or.inr Reach.refl
      · exact Or.inl (LiteralTrie.Accepts.here v st' h3 hm)
    | step v st' tr rest h ht hr ih =>
      obtain ⟨st0, h1, h2⟩ := mm_trans h
      rw [h2] at ht
      rcases ih with ih | ih
      · exact Or.inl (LiteralTrie.Accepts.step v st0 tr rest h1 ht ih)
      · exact Or.inr (Reach.cons ih h1 ht rfl)
  · rintro (h | h)
    · induction h with
      | here v st0 h hm =>
        obtain ⟨st, h1, _, h3, _⟩ := mm_old (q := q) h
        exact LiteralTrie.Accepts.here v st h1 (h3 hm)
      | step v st0 tr rest h ht hr ih =>
        obtain ⟨st, h1, h2, _⟩ := mm_old (q := q) h
        exact LiteralTrie.Accepts.step v st tr rest h1 (by rw [h2]; exact ht) ih
    · obtain ⟨st0, hq0⟩ := hq
      obtain ⟨st, h1, _, _, h4⟩ := mm_old (q := q) hq0
      have := Reach.accepts (Reach.mm h) (LiteralTrie.Accepts.here q st h1 (h4 rfl))
      simpa using this

end mmwf


section addloop

/-- The body of `add`'s loop. -/
def addBody (b : UInt8) (s : LiteralTrie × StateID) :
    Except BuildError (ForInStep (LiteralTrie × StateID)) := do
  let __x ← s.fst.getOrAddState s.snd b
  match __x with
  | (trie, prev) => pure (ForInStep.yield (trie, prev))

theorem add_eq (self : LiteralTrie) (bytes : ByteArray) : self.add bytes = (do
    let __s ← forIn (m := Except BuildError) (if self.rev = true then bytes.data.reverse else bytes.data)
      (self, StateID.ZERO) addBody
    pure (markMatch __s.fst __s.snd.asUsize)) := rfl

theorem add_loop : ∀ (l : List UInt8) (t : LiteralTrie) (p : StateID) (w : List UInt8) (t' : LiteralTrie)
    (c : StateID), WFx t p.asUsize → Reach t 0 w p.asUsize → p.asUsize < t.states.size →
    forIn (m := Except BuildError) l (t, p) addBody = .ok (t', c) →
    WFx t' c.asUsize ∧ Reach t' 0 (w ++ l) c.asUsize ∧ c.asUsize < t'.states.size ∧
      (∀ v u, LiteralTrie.Accepts t' v u ↔ LiteralTrie.Accepts t v u) ∧ t'.rev = t.rev := by
  intro l
  induction l with
  | nil =>
    intro t p w t' c hw hr hp h
    rw [List.forIn_nil] at h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hw, by simpa using hr, hp, fun _ _ => Iff.rfl, rfl⟩
  | cons a l ih =>
    intro t p w t' c hw hr hp h
    rw [List.forIn_cons] at h
    simp only [addBody, bind, Except.bind] at h
    cases hg : t.getOrAddState p a with
    | error e => simp [hg] at h
    | ok r =>
      obtain ⟨t1, c1⟩ := r
      simp only [hg, pure, Except.pure] at h
      obtain ⟨s1, s2, s3, s4, s5⟩ := getOrAddState_spec hw hr hp hg
      obtain ⟨u1, u2, u3, u4, u5⟩ := ih t1 c1 (w ++ [a]) t' c s1 s2 s3 h
      refine ⟨u1, ?_, u3, fun v u => (u4 v u).trans (s4 v u), by rw [u5, s5]⟩
      simpa using u2

end addloop

end LiteralTrie

/-- primary-spec (regex-automata): `LiteralTrie.add` keeps a forward trie well formed and makes it hold exactly the old
strings and the new one.
`LiteralTrie.add` (a forward trie): the trie stays well formed and holds the old strings and the new
one. -/
theorem LiteralTrie.add_spec {t t' : LiteralTrie} (bytes : ByteArray) (hwf : t.WF) (hrev : t.rev = false)
    (h : t.add bytes = .ok t') :
    t'.WF ∧ t'.rev = false ∧
      ∀ w, LiteralTrie.Accepts t' 0 w ↔ LiteralTrie.Accepts t 0 w ∨ w = bytes.data.toList := by
  rw [LiteralTrie.add_eq] at h
  simp only [hrev, Bool.false_eq_true, ↓reduceIte] at h
  simp only [bind, Except.bind] at h
  cases hl : forIn (m := Except BuildError) bytes.data (t, StateID.ZERO) LiteralTrie.addBody with
  | error e => simp [hl] at h
  | ok r =>
    obtain ⟨t1, p1⟩ := r
    simp only [hl, pure, Except.pure, Except.ok.injEq] at h
    subst h
    rw [← Array.forIn_toList] at hl
    have hp0 : (StateID.ZERO).asUsize = 0 := rfl
    obtain ⟨l1, l2, l3, l4, l5⟩ := LiteralTrie.add_loop bytes.data.toList t StateID.ZERO [] t1 p1
      (hwf.toX _) (by rw [hp0]; exact LiteralTrie.Reach.refl) (by rw [hp0]; exact hwf.nonempty) hl
    refine ⟨LiteralTrie.mm_wf l1, by show t1.rev = false; rw [l5, hrev], fun w => ?_⟩
    have hq : ∃ st0, t1.states[p1.asUsize]? = some st0 := ⟨_, Array.getElem?_eq_getElem l3⟩
    rw [LiteralTrie.mm_accepts hq]
    rw [l4 0 w]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · right
        have := LiteralTrie.Reach.unique l1 h _ l2
        simpa using this
    · rintro (h | rfl)
      · exact Or.inl h
      · right; simpa using l2

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.LiteralTrie.add_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LiteralTrie.add_spec

/-- The empty forward trie. -/
theorem LiteralTrie.forward_wf : LiteralTrie.forward.WF ∧ LiteralTrie.forward.rev = false ∧
    ∀ w, ¬ LiteralTrie.Accepts LiteralTrie.forward 0 w := by
  have key : ∀ (v : Nat) (st : LiteralTrie.State), LiteralTrie.forward.states[v]? = some st →
      v = 0 ∧ st = {} := by
    intro v st h
    have hv : v < 1 := by
      rw [Array.getElem?_eq_some_iff] at h; obtain ⟨hh, _⟩ := h; exact hh
    have : v = 0 := by omega
    subst this
    refine ⟨rfl, ?_⟩
    have := Option.some.inj h.symm
    exact this
  have hnone : ∀ (v : Nat) (st : LiteralTrie.State), LiteralTrie.forward.states[v]? = some st →
      st.transitions = #[] ∧ st.chunks = #[] := by
    intro v st h
    obtain ⟨_, rfl⟩ := key v st h
    exact ⟨rfl, rfl⟩
  refine ⟨?_, rfl, fun w hw => ?_⟩
  · exact
    { nonempty := by decide
      next_lt := fun v st h tr htr => by rw [(hnone v st h).1] at htr; simp at htr
      chunks_tile := fun v st h => by
        obtain ⟨h1, h2⟩ := hnone v st h
        refine ⟨fun j c hc => by rw [h2] at hc; simp at hc, ?_⟩
        simp [State.activeChunkStart, h2]
      chunk_sorted := fun v st h c hc i j hi hij hj => by
        obtain ⟨h1, h2⟩ := hnone v st h
        simp [State.allChunks, State.activeChunkStart, h1, h2] at hc
        subst hc; simp at hj
      leaf_match := fun v st h hv0 _ => by
        obtain ⟨rfl, _⟩ := key v st h; omega
      parent_unique := fun v1 v2 i j st1 st2 h1 h2 tr1 tr2 hi hj _ => by
        rw [(hnone v1 st1 h1).1] at hi; simp at hi }
  · cases hw with
    | here _ st h hm => exact hm (hnone _ st h).2
    | step _ st tr rest h ht _ => rw [(hnone _ st h).1] at ht; simp at ht

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.LiteralTrie.forward_wf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LiteralTrie.forward_wf

/-!
# `LiteralTrie.compile` as a fragment (PLAN.md P20.13n)

`LiteralTrie.compile` is a depth-first traversal with an explicit stack of frames (`loopBody`, the
body of its `repeat`). The proof is by the trie: `compile_sub` handles the loop run from a frame at
trie state `v`, with the stack below it as a parameter, by induction on `size - v` (a child has a
larger index, `WF.next_lt`) and, inside it, on what is left of the frame. The run builds NFA states
only by pushing, so a state that is complete reads its word set (`SemW`: for every target `tt`
outside the range and every array agreeing with the patched array on the range, the paths that
first reach `tt` read a word of the set) for good (`SemW.mono`).
-/
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir
open Leangrep.RegexAutomata.Util.Look (LookMatcher)

namespace LiteralTrie

/-- `S'` extends `S`: the states of `S` are unchanged. -/
def Ext (S S' : Array Builder.State) : Prop := S.size ≤ S'.size ∧ ∀ u, u < S.size → S'[u]? = S[u]?

theorem Ext.refl (S : Array Builder.State) : Ext S S := ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem Ext.trans {S S' S'' : Array Builder.State} (h1 : Ext S S') (h2 : Ext S' S'') : Ext S S'' :=
  ⟨Nat.le_trans h1.1 h2.1, fun u hu => by rw [h2.2 u (Nat.lt_of_lt_of_le hu h1.1), h1.2 u hu]⟩

theorem ext_push (S : Array Builder.State) (x : Builder.State) : Ext S (S.push x) :=
  ⟨by simp, fun u hu => by simp [Array.getElem?_push, Nat.ne_of_lt hu]⟩

section sem
variable (lm : LookMatcher) (hay : ByteArray) (hs : Nat)

/-- The state `u` of `S` reads the word set `W`: for every target `tt` outside `E ≤ i < S.size` and
every array that agrees with `S` patched at `E` to `tt` on that range, the paths from `u` that first
reach `tt` are the reads of a word of `W`. -/
def SemW (E : StateID) (S : Array Builder.State) (u : StateID) (W : List UInt8 → Prop) : Prop :=
  Builder.InRange E.asUsize S.size u ∧
  ∀ (tt : StateID) (X : Array Builder.State), ¬ Builder.InRange E.asUsize S.size tt →
    (∀ k, E.asUsize ≤ k → k < S.size → X[k]? = (Builder.patchAt S E tt)[k]?) →
    ∀ s e, Builder.PathTo lm hay hs X tt (u, s) e ↔ ∃ w, W w ∧ BytesAt hay s w ∧ e = s + w.length

/-- The union of the states of `l` reads the word set `W`. -/
def SemLW (E : StateID) (S : Array Builder.State) (l : List StateID) (W : List UInt8 → Prop) : Prop :=
  (∀ a ∈ l, Builder.InRange E.asUsize S.size a) ∧
  ∀ (tt : StateID) (X : Array Builder.State), ¬ Builder.InRange E.asUsize S.size tt →
    (∀ k, E.asUsize ≤ k → k < S.size → X[k]? = (Builder.patchAt S E tt)[k]?) →
    ∀ s e, (∃ a ∈ l, Builder.PathTo lm hay hs X tt (a, s) e) ↔
      ∃ w, W w ∧ BytesAt hay s w ∧ e = s + w.length

end sem

theorem out_mono {E tt : StateID} {S S' : Array Builder.State} (hx : Ext S S')
    (h : ¬ Builder.InRange E.asUsize S'.size tt) : ¬ Builder.InRange E.asUsize S.size tt := by
  unfold Builder.InRange at *
  have := hx.1
  omega

theorem agree_mono {E : StateID} {S S' X : Array Builder.State} {tt : StateID} (hx : Ext S S')
    (hag : ∀ k, E.asUsize ≤ k → k < S'.size → X[k]? = (Builder.patchAt S' E tt)[k]?) :
    ∀ k, E.asUsize ≤ k → k < S.size → X[k]? = (Builder.patchAt S E tt)[k]? := by
  intro k h1 h2
  rw [hag k h1 (Nat.lt_of_lt_of_le h2 hx.1), Builder.patchAt_getElem?, Builder.patchAt_getElem?,
    hx.2 k h2]

theorem inRange_mono {E : StateID} {S S' : Array Builder.State} {u : StateID} (hx : Ext S S')
    (h : Builder.InRange E.asUsize S.size u) : Builder.InRange E.asUsize S'.size u :=
  ⟨h.1, Nat.lt_of_lt_of_le h.2 hx.1⟩

variable {lm : LookMatcher} {hay : ByteArray} {hs : Nat}

theorem SemW.mono {E u : StateID} {S S' : Array Builder.State} {W : List UInt8 → Prop}
    (h : SemW lm hay hs E S u W) (hx : Ext S S') : SemW lm hay hs E S' u W :=
  ⟨inRange_mono hx h.1, fun tt X hout hag s e =>
    h.2 tt X (out_mono hx hout) (agree_mono hx hag) s e⟩

theorem SemLW.mono {E : StateID} {S S' : Array Builder.State} {l : List StateID}
    {W : List UInt8 → Prop} (h : SemLW lm hay hs E S l W) (hx : Ext S S') :
    SemLW lm hay hs E S' l W :=
  ⟨fun a ha => inRange_mono hx (h.1 a ha), fun tt X hout hag s e =>
    h.2 tt X (out_mono hx hout) (agree_mono hx hag) s e⟩

theorem SemW.congr {E u : StateID} {S : Array Builder.State} {W W' : List UInt8 → Prop}
    (h : SemW lm hay hs E S u W) (hW : ∀ w, W w ↔ W' w) : SemW lm hay hs E S u W' :=
  ⟨h.1, fun tt X hout hag s e => (h.2 tt X hout hag s e).trans
    (exists_congr fun w => and_congr_left' (hW w))⟩

theorem SemLW.congr {E : StateID} {S : Array Builder.State} {l : List StateID}
    {W W' : List UInt8 → Prop} (h : SemLW lm hay hs E S l W) (hW : ∀ w, W w ↔ W' w) :
    SemLW lm hay hs E S l W' :=
  ⟨h.1, fun tt X hout hag s e => (h.2 tt X hout hag s e).trans
    (exists_congr fun w => and_congr_left' (hW w))⟩

theorem semLW_nil (E : StateID) (S : Array Builder.State) :
    SemLW lm hay hs E S [] (fun _ => False) :=
  ⟨fun a ha => by simp at ha, fun tt X _ _ s e => by simp⟩

theorem semLW_snoc {E c : StateID} {S : Array Builder.State} {l : List StateID}
    {W V : List UInt8 → Prop} (hl : SemLW lm hay hs E S l W) (hc : SemW lm hay hs E S c V) :
    SemLW lm hay hs E S (l ++ [c]) (fun w => W w ∨ V w) := by
  refine ⟨fun a ha => ?_, fun tt X hout hag s e => ?_⟩
  · simp only [List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · exact hl.1 a ha
    · exact hc.1
  · have h1 := hl.2 tt X hout hag s e
    have h2 := hc.2 tt X hout hag s e
    have e1 : (∃ a ∈ l ++ [c], Builder.PathTo lm hay hs X tt (a, s) e) ↔
        (∃ a ∈ l, Builder.PathTo lm hay hs X tt (a, s) e) ∨ Builder.PathTo lm hay hs X tt (c, s) e := by
      constructor
      · rintro ⟨a, ha, hp⟩
        simp only [List.mem_append, List.mem_singleton] at ha
        rcases ha with ha | rfl
        · exact Or.inl ⟨a, ha, hp⟩
        · exact Or.inr hp
      · rintro (⟨a, ha, hp⟩ | hp)
        · exact ⟨a, by simp [ha], hp⟩
        · exact ⟨c, by simp, hp⟩
    rw [e1, h1, h2]
    constructor
    · rintro (⟨w, hw, hb, he⟩ | ⟨w, hw, hb, he⟩)
      · exact ⟨w, Or.inl hw, hb, he⟩
      · exact ⟨w, Or.inr hw, hb, he⟩
    · rintro ⟨w, hw | hw, hb, he⟩
      · exact Or.inl ⟨w, hw, hb, he⟩
      · exact Or.inr ⟨w, hw, hb, he⟩

theorem semW_end {E : StateID} {S : Array Builder.State} (hE : S[E.asUsize]? = some (.empty .ZERO)) :
    SemW lm hay hs E S E (fun w => w = []) := by
  have hlt : E.asUsize < S.size := by
    rw [Array.getElem?_eq_some_iff] at hE; exact hE.1
  refine ⟨⟨Nat.le_refl _, hlt⟩, ?_⟩
  intro tt X hout hag s e
  have hX : X[E.asUsize]? = some (.empty tt) := by
    rw [hag _ (Nat.le_refl _) hlt, Builder.patchAt_getElem?]; simp [hE, Builder.patchState]
  have hne : E ≠ tt := fun h => hout (h ▸ ⟨Nat.le_refl _, hlt⟩)
  rw [Builder.PathTo.single hne ?_, Builder.step_empty_iff hX]
  · simp [BytesAt, eq_comm]
  · intro y hy
    obtain ⟨st, hst, hy'⟩ := Builder.Step.succ hy
    rw [hX] at hst
    cases hst
    simpa [Builder.State.succs] using hy'

/-- A union state pushed on top reads what the union of its alternates reads. -/
theorem semW_union {E u : StateID} {S : Array Builder.State} {alts : Array StateID}
    {W : List UInt8 → Prop} (hE : E.asUsize < S.size) (hu : u.asUsize = S.size)
    (hl : SemLW lm hay hs E S alts.toList W) :
    SemW lm hay hs E (S.push (.union alts)) u W := by
  have hsz : (S.push (Builder.State.union alts)).size = S.size + 1 := by simp
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  intro tt X hout hag s e
  have hx := ext_push S (Builder.State.union alts)
  have hX : X[u.asUsize]? = some (.union alts) := by
    rw [hag _ (by omega) (by omega), Builder.patchAt_getElem?]
    have : E.asUsize ≠ S.size := by omega
    simp [this, hu]
  have hut : u ≠ tt := fun h => hout (h ▸ ⟨by omega, by omega⟩)
  have hat : ∀ a ∈ alts.toList, a ≠ tt := fun a ha hat =>
    hout (hat ▸ inRange_mono hx (hl.1 a ha))
  rw [Builder.pathTo_union_iff hX hut hat]
  exact hl.2 tt X (out_mono hx hout) (agree_mono hx hag) s e

theorem bytesAt_cons' (hay : ByteArray) (a : Nat) (b : UInt8) (w : List UInt8) :
    BytesAt hay a (b :: w) ↔ BytesAt hay a [b] ∧ BytesAt hay (a + 1) w := by
  have := bytesAt_append hay a [b] w
  simpa using this

/-- A state `st` whose moves are the byte moves of the transitions `ts` (a `sparse` state, or a
`byteRange` state with one). -/
def StReads (st : Builder.State) (ts : Array Thompson.Transition) : Prop :=
  ∀ (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (X : Array Builder.State) (c : StateID) (s : Nat)
    (v : StateID) (j : Nat), X[c.asUsize]? = some st →
    (Builder.Step lm hay hs X (c, s) (v, j) ↔
      ∃ b tr, tr ∈ ts.toList ∧ tr.next = v ∧ BytesAt hay s [b] ∧ tr.start ≤ b ∧ b ≤ tr.end ∧
        j = s + 1)

theorem stReads_sparse (ts : Array Thompson.Transition) : StReads (.sparse ts) ts := by
  intro lm hay hs X c s v j h
  constructor
  · intro hst
    cases hst with
    | sparse _ ts' tr _ b h' ht hb hr =>
      rw [h] at h'
      cases h'
      exact ⟨b, tr, ht, rfl, hb, hr.1, hr.2, rfl⟩
    | _ => simp_all
  · rintro ⟨b, tr, htr, rfl, hb, h1, h2, rfl⟩
    exact .sparse _ _ _ _ b h htr hb ⟨h1, h2⟩

theorem stReads_byteRange (tr : Thompson.Transition) : StReads (.byteRange tr) #[tr] := by
  intro lm hay hs X c s v j h
  constructor
  · intro hst
    cases hst with
    | byteRange _ tr' _ b h' hb hr =>
      rw [h] at h'
      cases h'
      exact ⟨b, tr, by simp, rfl, hb, hr.1, hr.2, rfl⟩
    | _ => simp_all
  · rintro ⟨b, tr', htr, rfl, hb, h1, h2, rfl⟩
    simp only [List.mem_singleton] at htr
    subst htr
    exact .byteRange _ _ _ b h hb ⟨h1, h2⟩

/-- A path that first reaches `tt` from a state that reads transitions none of which goes to `tt` is a
byte move to the transition's target, then a path from there (the first step of a path out of a state
of the compiled part).
After lean-regex's Path.eq_or_path_next (correctness/RegexCorrectness/NFA/Semantics/ProofData/Compile.lean) -/
theorem pathTo_chunk {st : Builder.State} {ts : Array Thompson.Transition} (hr : StReads st ts)
    {X : Array Builder.State} {c tt : StateID} {s e : Nat} (hX : X[c.asUsize]? = some st)
    (hct : c ≠ tt) (hnx : ∀ tr ∈ ts.toList, tr.next ≠ tt) :
    Builder.PathTo lm hay hs X tt (c, s) e ↔
      ∃ b tr, tr ∈ ts.toList ∧ BytesAt hay s [b] ∧ tr.start ≤ b ∧ b ≤ tr.end ∧
        Builder.PathTo lm hay hs X tt (tr.next, s + 1) e := by
  constructor
  · intro hp
    cases hp with
    | last _ _ _ hst =>
      obtain ⟨b, tr, htr, hn, -⟩ := (hr lm hay hs X c s tt e hX).1 hst
      exact absurd hn (hnx tr htr)
    | step _ y _ _ hst h2 =>
      obtain ⟨v, j⟩ := y
      obtain ⟨b, tr, htr, hn, hb, h1, h2', hj⟩ := (hr lm hay hs X c s v j hX).1 hst
      subst hn; subst hj
      exact ⟨b, tr, htr, hb, h1, h2', h2⟩
  · rintro ⟨b, tr, htr, hb, h1, h2, hp⟩
    exact .step (c, s) (tr.next, s + 1) e hct
      ((hr lm hay hs X c s tr.next (s + 1) hX).2 ⟨b, tr, htr, rfl, hb, h1, h2, rfl⟩) hp

/-- A `sparse` or `byteRange` state pushed on top reads the words that start with the byte of one of
its transitions and go on as that transition's target reads (`hL`). -/
theorem semW_chunk {E c : StateID} {S : Array Builder.State} {st : Builder.State}
    {ts : Array Thompson.Transition} {Wk : Nat → List UInt8 → Prop}
    (hE : E.asUsize < S.size) (hc : c.asUsize = S.size) (hr : StReads st ts)
    (hL : ∀ k (hk : k < ts.size), ts[k].start = ts[k].end ∧ SemW lm hay hs E S ts[k].next (Wk k)) :
    SemW lm hay hs E (S.push st) c
      (fun w => ∃ k, ∃ hk : k < ts.size, ∃ rest, w = ts[k].start :: rest ∧ Wk k rest) := by
  have hsz : (S.push st).size = S.size + 1 := by simp
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  intro tt X hout hag s e
  have hx := ext_push S st
  have hX : X[c.asUsize]? = some st := by
    rw [hag _ (by omega) (by omega), Builder.patchAt_getElem?]
    have : E.asUsize ≠ S.size := by omega
    simp [this, hc]
  have hct : c ≠ tt := fun h => hout (h ▸ ⟨by omega, by omega⟩)
  have hnx : ∀ tr ∈ ts.toList, tr.next ≠ tt := by
    intro tr htr hn
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 htr
    exact hout (hn ▸ inRange_mono hx (hL k (by simpa using hk)).2.1)
  rw [pathTo_chunk hr hX hct hnx]
  constructor
  · rintro ⟨b, tr, htr, hb, h1, h2, hp⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 htr
    have hk' : k < ts.size := by simpa using hk
    obtain ⟨hse, hsem⟩ := hL k hk'
    have hb' : b = ts[k].start := by
      have h1' := (UInt8.le_iff_toNat_le).1 h1
      have h2' := (UInt8.le_iff_toNat_le).1 h2
      have h3 := congrArg UInt8.toNat hse
      apply UInt8.toNat_inj.1
      simp only [Array.getElem_toList] at *
      omega
    subst hb'
    have hp' := (hsem.2 tt X (out_mono hx hout) (agree_mono hx hag) (s + 1) e).1 hp
    obtain ⟨w', hw', hbw, hew⟩ := hp'
    refine ⟨ts[k].start :: w', ⟨k, hk', w', rfl, hw'⟩, (bytesAt_cons' hay s _ w').2 ⟨hb, hbw⟩, ?_⟩
    simp [hew]; omega
  · rintro ⟨w, ⟨k, hk, rest, rfl, hw⟩, hb, he⟩
    obtain ⟨hse, hsem⟩ := hL k hk
    obtain ⟨hb1, hb2⟩ := (bytesAt_cons' hay s _ rest).1 hb
    refine ⟨ts[k].start, ts[k], by simp, hb1, UInt8.le_refl _, ?_, ?_⟩
    · rw [hse]; exact UInt8.le_refl _
    · refine (hsem.2 tt X (out_mono hx hout) (agree_mono hx hag) (s + 1) e).2 ⟨rest, hw, hb2, ?_⟩
      simp at he; omega


abbrev LoopSt := Option ThompsonRef × Array Frame × Frame

/-- The frame after its chunk is closed, when another chunk follows: `end` joins the alternates. -/
def Frame.nextChunk (E : StateID) (f : Frame) : Frame :=
  { f with chunk := f.chunk + 1, pos := f.chunks[f.chunk + 1]!.1, union := f.union.push E }

/-- The parent frame once its child's union `start` is known: its last transition goes there. -/
def Frame.patchLast (p : Frame) (start : StateID) : Frame :=
  { p with sparse := p.sparse.modify (p.sparse.size - 1) (fun t => { t with next := start }) }

def jpClose (E : StateID) (stack : Array Frame) (f : Frame) : BuilderM (ForInStep LoopSt) :=
  if f.chunk + 1 < f.chunks.size then
    pure (ForInStep.yield (none, stack, f.nextChunk E))
  else do
    let start ← Builder.addUnion f.union
    match stack.back? with
    | none => pure (ForInStep.done (some { start, «end» := E }, stack, f))
    | some parent =>
      pure (ForInStep.yield (none, stack.pop, parent.patchLast start))

def closeChunk (E : StateID) (stack : Array Frame) (f : Frame) : BuilderM (ForInStep LoopSt) :=
  if !f.sparse.isEmpty then do
    let chunkId ← if f.sparse.size == 1 then Builder.addRange f.sparse[0]!
        else Builder.addSparse f.sparse
    jpClose E stack { f with sparse := #[], union := f.union.push chunkId }
  else jpClose E stack f

def loopBody (self : LiteralTrie) (E : StateID) (_ : Unit) (st : LoopSt) : BuilderM (ForInStep LoopSt) :=
  let stack := st.snd.fst
  let f := st.snd.snd
  if f.pos < f.chunks[f.chunk]!.2 then
    let t := f.state.transitions[f.pos]!
    let f := { f with pos := f.pos + 1 }
    if self.states[t.next.asUsize]!.isLeaf then
      pure (ForInStep.yield (none, stack, { f with sparse := f.sparse.push { start := t.byte, «end» := t.byte, next := E } }))
    else
      let f := { f with sparse := f.sparse.push { start := t.byte, «end» := t.byte, next := .ZERO } }
      pure (ForInStep.yield (none, stack.push f, Frame.new self.states[t.next.asUsize]!))
  else closeChunk E stack f

theorem bindOk {α β : Type} {x : BuilderM α} {f : α → BuilderM β} {s : Builder} {b : β}
    {s'' : Builder} :
    (x >>= f) s = .ok (b, s'') ↔ ∃ a s1, x s = .ok (a, s1) ∧ f a s1 = .ok (b, s'') := by
  simp only [Bind.bind, StateT.bind, Except.bind]
  cases hx : x s with
  | error e => simp
  | ok p =>
    rcases p with ⟨a, s1⟩
    simp only [Except.ok.injEq, Prod.mk.injEq]
    constructor
    · intro h; exact ⟨a, s1, ⟨rfl, rfl⟩, h⟩
    · rintro ⟨a', s1', ⟨h1, h2⟩, h⟩; subst h1; subst h2; exact h

theorem pureOk {α : Type} {a b : α} {s s' : Builder} :
    (pure a : BuilderM α) s = .ok (b, s') ↔ b = a ∧ s' = s := by
  simp only [Pure.pure, StateT.pure, Except.pure]
  constructor
  · intro h; injection h with h; injection h with h1 h2; exact ⟨h1.symm, h2.symm⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem compile_unfold (self : LiteralTrie) (s s' : Builder) (r : ThompsonRef)
    (h : self.compile s = .ok (r, s')) : ∃ E s1 res s2,
      Builder.addEmpty s = .ok (E, s1) ∧
      (forIn (m := BuilderM) Lean.Loop.mk ((none, #[], Frame.new self.states[0]!) : LoopSt)
        (loopBody self E)) s1 = .ok (res, s2) ∧ ∀ r0, res.1 = some r0 → r = r0 ∧ s' = s2 := by
  unfold LiteralTrie.compile at h
  rw [bindOk] at h
  obtain ⟨E, s1, h1, h2⟩ := h
  rw [bindOk] at h2
  obtain ⟨res, s2, h3, h4⟩ := h2
  refine ⟨E, s1, res, s2, h1, h3, fun r0 hr0 => ?_⟩
  rw [hr0] at h4
  have := (pureOk).1 h4
  exact ⟨this.1, this.2⟩

/-- The words that start a transition `k` with `i ≤ k < j` of `st` and go on in the trie. -/
def LRng (t : LiteralTrie) (st : State) (i j : Nat) (w : List UInt8) : Prop :=
  ∃ k, i ≤ k ∧ k < j ∧ ∃ tr, st.transitions[k]? = some tr ∧ ∃ rest, w = tr.byte :: rest ∧
    Accepts t tr.next.asUsize rest

/-- The words of the transitions before `k`, and the empty word if `m`. -/
def LUp (t : LiteralTrie) (st : State) (k : Nat) (m : Prop) (w : List UInt8) : Prop :=
  (w = [] ∧ m) ∨ LRng t st 0 k w

theorem LRng_empty (t : LiteralTrie) (st : State) (i : Nat) (w : List UInt8) : ¬ LRng t st i i w := by
  rintro ⟨k, h1, h2, -⟩; omega

theorem LRng_split {t : LiteralTrie} {st : State} {i j k : Nat} (h1 : i ≤ j) (h2 : j ≤ k)
    (w : List UInt8) : LRng t st i k w ↔ LRng t st i j w ∨ LRng t st j k w := by
  constructor
  · rintro ⟨m, hm1, hm2, r⟩
    by_cases hmj : m < j
    · exact Or.inl ⟨m, hm1, hmj, r⟩
    · exact Or.inr ⟨m, by omega, hm2, r⟩
  · rintro (⟨m, hm1, hm2, r⟩ | ⟨m, hm1, hm2, r⟩)
    · exact ⟨m, hm1, by omega, r⟩
    · exact ⟨m, by omega, hm2, r⟩

/-- The words of a state, by its transitions. -/
theorem accepts_iff {t : LiteralTrie} {v : Nat} {st : State} (hv : t.states[v]? = some st)
    (w : List UInt8) : Accepts t v w ↔ LUp t st st.transitions.size (st.chunks ≠ #[]) w := by
  constructor
  · intro h
    cases h with
    | here _ st' h' hm =>
      rw [hv] at h'; cases h'
      exact Or.inl ⟨rfl, hm⟩
    | step _ st' tr rest h' ht hr =>
      rw [hv] at h'; cases h'
      obtain ⟨k, hk⟩ := get?_of_mem ht
      have hk' : k < st.transitions.size := by
        rw [Array.getElem?_eq_some_iff] at hk; exact hk.1
      exact Or.inr ⟨k, Nat.zero_le _, hk', tr, hk, rest, rfl, hr⟩
  · rintro (⟨rfl, hm⟩ | ⟨k, -, hk, tr, htr, rest, rfl, hr⟩)
    · exact .here v st hv hm
    · exact .step v st tr rest hv (mem_of_get? htr) hr

section tiles

theorem acs_none {st : State} (h : st.chunks.size = 0) : st.activeChunkStart = 0 := by
  have : st.chunks = #[] := Array.eq_empty_of_size_eq_zero h
  simp [State.activeChunkStart, this]

theorem acs_last {st : State} {j : Nat} {c : Nat × Nat} (hj : st.chunks[j]? = some c)
    (hl : j + 1 = st.chunks.size) : st.activeChunkStart = c.2 := by
  have : st.chunks.back? = some c := by
    rw [Array.back?_eq_getElem?, show st.chunks.size - 1 = j by omega]; exact hj
  simp [State.activeChunkStart, this]

theorem allChunks_size (st : State) : st.allChunks.size = st.chunks.size + 1 := by
  simp [State.allChunks]

theorem allChunks_get? (st : State) (j : Nat) :
    st.allChunks[j]? = if j = st.chunks.size then some (st.activeChunkStart, st.transitions.size)
      else st.chunks[j]? := by
  simp [State.allChunks, Array.getElem?_push]

/-- The chunks of a state, the active one included, tile its transitions from `0` to the end. -/
theorem allChunks_tiles {t : LiteralTrie} (hwf : t.WF) {v : Nat} {st : State}
    (hv : t.states[v]? = some st) :
    (∀ (j : Nat) (c : Nat × Nat), st.allChunks[j]? = some c → c.1 ≤ c.2 ∧ c.2 ≤ st.transitions.size) ∧
    (∀ c : Nat × Nat, st.allChunks[0]? = some c → c.1 = 0) ∧
    (∀ (j : Nat) (c c' : Nat × Nat), st.allChunks[j]? = some c → st.allChunks[j + 1]? = some c' →
      c'.1 = c.2) ∧
    (∀ (j : Nat) (c : Nat × Nat), st.allChunks[j]? = some c → j + 1 = st.allChunks.size →
      c.2 = st.transitions.size) := by
  obtain ⟨htile, hact⟩ := hwf.chunks_tile v st hv
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j c hc
    rw [allChunks_get?] at hc
    split at hc
    · cases hc; exact ⟨hact, Nat.le_refl _⟩
    · exact ⟨(htile j c hc).1, (htile j c hc).2.1⟩
  · intro c hc
    rw [allChunks_get?] at hc
    split at hc
    · rename_i h0
      cases hc
      exact acs_none (by omega)
    · have := (htile 0 c hc).2.2
      simpa using this
  · intro j c c' hc hc'
    rw [allChunks_get?] at hc hc'
    split at hc
    · rename_i h1
      split at hc'
      · rename_i h2; omega
      · rename_i h2
        have : st.chunks[j + 1]? = none := Array.getElem?_eq_none (by omega)
        rw [this] at hc'; cases hc'
    · rename_i h1
      split at hc'
      · rename_i h2
        cases hc'
        exact acs_last (j := j) hc (by omega)
      · rename_i h2
        have := (htile (j + 1) c' hc').2.2
        simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at this
        rw [this, bang_of_get? hc]
  · intro j c hc hl
    rw [allChunks_get?] at hc
    rw [allChunks_size] at hl
    split at hc
    · cases hc; rfl
    · rename_i h1; omega

end tiles

/-- The start of the chunk a frame is visiting. -/
def Frame.cs (f : Frame) : Nat := (f.chunks[f.chunk]!).1

/-- The end of the chunk a frame is visiting. -/
def Frame.ce (f : Frame) : Nat := (f.chunks[f.chunk]!).2

/-- Sparse arrays that follow the transitions of a chunk are sorted. -/
theorem sortedTrans_of {sp : Array Thompson.Transition} {trs : Array Transition} {cs : Nat}
    (hent : ∀ k (hk : k < sp.size), ∃ tr, trs[cs + k]? = some tr ∧ sp[k].start = tr.byte ∧
      sp[k].end = tr.byte)
    (hsort : ∀ i j, cs ≤ i → i < j → j < cs + sp.size → trs[i]!.byte < trs[j]!.byte) :
    Builder.SortedTrans sp := by
  refine ⟨List.pairwise_iff_getElem.2 fun i j hi hj hij => ?_, fun tr htr => ?_⟩
  · have hi' : i < sp.size := by simpa using hi
    have hj' : j < sp.size := by simpa using hj
    obtain ⟨tr1, h1, e1, e2⟩ := hent i hi'
    obtain ⟨tr2, h2, e3, e4⟩ := hent j hj'
    have := hsort (cs + i) (cs + j) (by omega) (by omega) (by omega)
    rw [bang_of_get? h1, bang_of_get? h2] at this
    simp only [Array.getElem_toList]
    rw [e2, e3]; exact this
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 htr
    have hk' : k < sp.size := by simpa using hk
    obtain ⟨tr1, h1, e1, e2⟩ := hent k hk'
    simp only [Array.getElem_toList]
    rw [e1, e2]; exact UInt8.le_refl _

/-- What the loop keeps of the builder (`s0` is the builder before `compile`, `E` its `end` state). -/
structure BInv (s0 : Builder) (E : StateID) (S : Builder) : Prop where
  e_idx : E.asUsize = s0.states.size
  e_state : S.states[E.asUsize]? = some (.empty .ZERO)
  ext : ∀ u, u < s0.states.size → S.states[u]? = s0.states[u]?
  closed : ∀ u st, E.asUsize < u → S.states[u]? = some st → ∀ n ∈ st.succs,
    Builder.InRange E.asUsize S.states.size n
  sorted : Builder.SparseSorted s0.states → Builder.SparseSorted S.states
  reverse : S.reverse = s0.reverse
  lookMatcher : S.lookMatcher = s0.lookMatcher

theorem BInv.push {s0 : Builder} {E : StateID} {S S1 : Builder} (hb : BInv s0 E S)
    {st : Builder.State} (hS1 : S1.states = S.states.push st) (hrev : S1.reverse = S.reverse)
    (hlm : S1.lookMatcher = S.lookMatcher)
    (hsucc : ∀ n ∈ st.succs, Builder.InRange E.asUsize S.states.size n)
    (hsort : ∀ ts, st = .sparse ts → Builder.SortedTrans ts) : BInv s0 E S1 := by
  have hlt : E.asUsize < S.states.size := by
    have := hb.e_state
    rw [Array.getElem?_eq_some_iff] at this; exact this.1
  have hx : Ext S.states S1.states := by rw [hS1]; exact ext_push _ _
  refine ⟨hb.e_idx, ?_, fun u hu => ?_, fun u st' hu hst n hn => ?_, fun hsp u ts hts => ?_,
    by rw [hrev, hb.reverse], by rw [hlm, hb.lookMatcher]⟩
  · rw [hx.2 _ hlt]; exact hb.e_state
  · rw [hx.2 u (by have := hb.e_idx; omega)]; exact hb.ext u hu
  · by_cases hu' : u < S.states.size
    · rw [hx.2 u hu'] at hst
      exact inRange_mono hx (hb.closed u st' hu hst n hn)
    · have : u = S.states.size := by
        have := (Array.getElem?_eq_some_iff.1 (hS1 ▸ hst : (S.states.push st)[u]? = some st')).1
        simp at this; omega
      subst this
      rw [hS1] at hst
      simp at hst
      subst hst
      exact inRange_mono hx (hsucc n hn)
  · by_cases hu' : u < S.states.size
    · rw [hx.2 u hu'] at hts
      exact hb.sorted hsp u ts hts
    · have : u = S.states.size := by
        have := (Array.getElem?_eq_some_iff.1 (hS1 ▸ hts : (S.states.push st)[u]? = some (.sparse ts))).1
        simp at this; omega
      subst this
      rw [hS1] at hts
      simp at hts
      exact hsort ts hts

theorem Frame.cs_eq {f : Frame} {c : Nat × Nat} (h : f.chunks[f.chunk]? = some c) : f.cs = c.1 := by
  unfold Frame.cs; rw [bang_of_get? h]

theorem Frame.ce_eq {f : Frame} {c : Nat × Nat} (h : f.chunks[f.chunk]? = some c) : f.ce = c.2 := by
  unfold Frame.ce; rw [bang_of_get? h]

/-- What a frame at trie state `v` keeps while it is the top frame: its chunk and position, the
transitions visited in the chunk (`sparse`, each a byte with a target that reads what the trie below
it reads) and the alternates pushed for earlier chunks (`union`, reading the words of the transitions
before the chunk, and the empty word from the second chunk on). -/
structure FrameInv (t : LiteralTrie) (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (E : StateID)
    (S : Array Builder.State) (v : Nat) (f : Frame) : Prop where
  state : t.states[v]? = some f.state
  chunks : f.chunks = f.state.allChunks
  chunk_lt : f.chunk < f.chunks.size
  pos_ge : f.cs ≤ f.pos
  pos_le : f.pos ≤ f.ce
  sparse_size : f.sparse.size = f.pos - f.cs
  sparse_ok : ∀ k (hk : k < f.sparse.size), ∃ tr, f.state.transitions[f.cs + k]? = some tr ∧
    f.sparse[k].start = tr.byte ∧ f.sparse[k].end = tr.byte ∧
    SemW lm hay hs E S f.sparse[k].next (Accepts t tr.next.asUsize)
  union_sem : SemLW lm hay hs E S f.union.toList (LUp t f.state f.cs (1 ≤ f.chunk))

/-- A frame whose chunk is closed: the alternates read the words of the transitions up to the end of
the chunk (the empty word included from the second chunk on). -/
structure FrameDone (t : LiteralTrie) (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (E : StateID)
    (S : Array Builder.State) (v : Nat) (f : Frame) : Prop where
  state : t.states[v]? = some f.state
  chunks : f.chunks = f.state.allChunks
  chunk_lt : f.chunk < f.chunks.size
  sparse_empty : f.sparse = #[]
  union_sem : SemLW lm hay hs E S f.union.toList (LUp t f.state f.ce (1 ≤ f.chunk))

variable {t : LiteralTrie} {E : StateID} {S S' : Array Builder.State} {v : Nat}

theorem FrameInv.mono {f : Frame} (h : FrameInv t lm hay hs E S v f) (hx : Ext S S') :
    FrameInv t lm hay hs E S' v f :=
  { h with
    sparse_ok := fun k hk => by
      obtain ⟨tr, h1, h2, h3, h4⟩ := h.sparse_ok k hk
      exact ⟨tr, h1, h2, h3, h4.mono hx⟩
    union_sem := h.union_sem.mono hx }

theorem FrameInv.chunk_get {f : Frame} (h : FrameInv t lm hay hs E S v f) :
    ∃ c, f.chunks[f.chunk]? = some c := ⟨_, Array.getElem?_eq_getElem h.chunk_lt⟩

/-- The frame of a trie state: the first chunk, nothing visited. -/
theorem FrameInv.new (hwf : t.WF) {st : State} (hv : t.states[v]? = some st) :
    FrameInv t lm hay hs E S v (Frame.new st) := by
  obtain ⟨hb, h0, -, -⟩ := allChunks_tiles hwf hv
  have hsz : 0 < st.allChunks.size := by rw [allChunks_size]; omega
  obtain ⟨c, hc⟩ : ∃ c, st.allChunks[0]? = some c := ⟨_, Array.getElem?_eq_getElem hsz⟩
  have hcs : (Frame.new st).cs = 0 := by
    show (st.allChunks[0]!).1 = 0
    rw [bang_of_get? hc]; exact h0 c hc
  have hce : (Frame.new st).ce = c.2 := by
    show (st.allChunks[0]!).2 = c.2
    rw [bang_of_get? hc]
  have hpos : (Frame.new st).pos = 0 := by
    show (st.allChunks[0]!).1 = 0
    rw [bang_of_get? hc]; exact h0 c hc
  refine ⟨hv, rfl, hsz, by omega, ?_, by show (#[] : Array Thompson.Transition).size = _ - _; simp [hpos, hcs],
    fun k hk => absurd hk (by show ¬ k < (#[] : Array Thompson.Transition).size; simp), ?_⟩
  · rw [hpos, hce]; omega
  · refine (semLW_nil E S).congr fun w => ?_
    show False ↔ LUp t st (Frame.new st).cs (1 ≤ 0) w
    rw [hcs]
    constructor
    · intro h; exact h.elim
    · rintro (⟨-, h⟩ | h)
      · omega
      · exact (LRng_empty t st 0 w h).elim

/-- Visit a transition of the chunk, whose target reads `Accepts` below: a new entry of `sparse`. -/
theorem FrameInv.pushEntry {f : Frame} (hf : FrameInv t lm hay hs E S v f) (hlt : f.pos < f.ce)
    {tr : Transition} (htr : f.state.transitions[f.pos]? = some tr) {x : StateID}
    (hx : SemW lm hay hs E S x (Accepts t tr.next.asUsize)) :
    FrameInv t lm hay hs E S v
      { f with pos := f.pos + 1, sparse := f.sparse.push ⟨tr.byte, tr.byte, x⟩ } := by
  have hge := hf.pos_ge
  have hsz := hf.sparse_size
  refine ⟨hf.state, hf.chunks, hf.chunk_lt, Nat.le_trans hf.pos_ge (Nat.le_succ _), hlt, ?_, ?_, hf.union_sem⟩
  · show (f.sparse.push _).size = f.pos + 1 - f.cs
    simp [hsz]; omega
  · intro k hk
    show ∃ tr', f.state.transitions[f.cs + k]? = some tr' ∧ (f.sparse.push _)[k].start = tr'.byte ∧
      (f.sparse.push _)[k].end = tr'.byte ∧ SemW lm hay hs E S (f.sparse.push _)[k].next
        (Accepts t tr'.next.asUsize)
    have hk' : k < f.sparse.size + 1 := by simpa using hk
    by_cases hkl : k < f.sparse.size
    · obtain ⟨tr', h1, h2, h3, h4⟩ := hf.sparse_ok k hkl
      refine ⟨tr', h1, ?_, ?_, ?_⟩
      · simp only [Array.getElem_push_lt hkl]; exact h2
      · simp only [Array.getElem_push_lt hkl]; exact h3
      · simp only [Array.getElem_push_lt hkl]; exact h4
    · have hke : k = f.sparse.size := by omega
      subst hke
      refine ⟨tr, by rw [show f.cs + f.sparse.size = f.pos by omega]; exact htr, ?_, ?_, ?_⟩
      · simp
      · simp
      · simpa using hx

theorem FrameInv.closeEmpty {f : Frame} (hf : FrameInv t lm hay hs E S v f) (hpos : ¬ f.pos < f.ce)
    (hemp : f.sparse.isEmpty = true) : FrameDone t lm hay hs E S v f := by
  have h1 := hf.pos_le
  have h2 := hf.pos_ge
  have h3 := hf.sparse_size
  have h4 : f.sparse = #[] := Array.isEmpty_iff.1 hemp
  rw [h4] at h3
  have hce : f.ce = f.cs := by simp at h3; omega
  exact ⟨hf.state, hf.chunks, hf.chunk_lt, h4, by rw [hce]; exact hf.union_sem⟩

/-- A frame's entries read what the chunk's transitions read: the words that start with the byte of
the transition `cs + k` are those of the chunk. -/
theorem FrameInv.chunkWords {f : Frame} (hf : FrameInv t lm hay hs E S v f) (hpos : ¬ f.pos < f.ce)
    (w : List UInt8) :
    (∃ k, ∃ hk : k < f.sparse.size, ∃ rest, w = f.sparse[k].start :: rest ∧
      ∃ tr, f.state.transitions[f.cs + k]? = some tr ∧ Accepts t tr.next.asUsize rest) ↔
      LRng t f.state f.cs f.ce w := by
  have h1 := hf.pos_le
  have h3 := hf.sparse_size
  have h2 := hf.pos_ge
  constructor
  · rintro ⟨k, hk, rest, rfl, tr, htr, hr⟩
    obtain ⟨tr', h4, h5, h6, h7⟩ := hf.sparse_ok k hk
    rw [htr] at h4; cases h4
    exact ⟨f.cs + k, by omega, by omega, tr, htr, rest, by rw [h5], hr⟩
  · rintro ⟨k', hk1, hk2, tr, htr, rest, rfl, hr⟩
    have hk : k' - f.cs < f.sparse.size := by omega
    obtain ⟨tr', h4, h5, h6, h7⟩ := hf.sparse_ok (k' - f.cs) hk
    rw [show f.cs + (k' - f.cs) = k' by omega, htr] at h4; cases h4
    exact ⟨k' - f.cs, hk, rest, by rw [h5], tr, by rw [show f.cs + (k' - f.cs) = k' by omega]; exact htr, hr⟩

theorem FrameInv.succs {f : Frame} (hf : FrameInv t lm hay hs E S v f) :
    ∀ n ∈ f.sparse.toList.map (·.next), Builder.InRange E.asUsize S.size n := by
  intro n hn
  obtain ⟨tr, htr, rfl⟩ := List.mem_map.1 hn
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 htr
  obtain ⟨_, _, _, _, h⟩ := hf.sparse_ok k (by simpa using hk)
  exact h.1

theorem FrameInv.sorted (hwf : t.WF) {f : Frame} (hf : FrameInv t lm hay hs E S v f) :
    Builder.SortedTrans f.sparse := by
  obtain ⟨c, hc⟩ := hf.chunk_get
  have hcm : c ∈ f.state.allChunks.toList := by
    rw [← hf.chunks]; exact Array.mem_toList_iff.2 (Array.mem_iff_getElem?.2 ⟨f.chunk, hc⟩)
  have hcs := Frame.cs_eq hc
  have hsz := hf.sparse_size
  refine sortedTrans_of (cs := f.cs) (trs := f.state.transitions) (fun k hk => ?_) (fun i j hi hij hj => ?_)
  · obtain ⟨tr, h1, h2, h3, -⟩ := hf.sparse_ok k hk
    exact ⟨tr, h1, h2, h3⟩
  · have := hwf.chunk_sorted v f.state hf.state c hcm i j (by omega) hij
      (by have := hf.pos_le; rw [Frame.ce_eq hc] at this; omega)
    exact this

/-- Closing a chunk with transitions: the state pushed for it reads their words. -/
theorem FrameInv.closeNonempty {f : Frame} (hf : FrameInv t lm hay hs E S v f)
    (hpos : ¬ f.pos < f.ce) {st : Builder.State} (hr : StReads st f.sparse) (hE : E.asUsize < S.size)
    {c : StateID} (hc : c.asUsize = S.size) :
    FrameDone t lm hay hs E (S.push st) v { f with sparse := #[], union := f.union.push c } := by
  have h1 := hf.pos_le
  have h2 := hf.pos_ge
  have hx := ext_push S st
  have hL : ∀ k (hk : k < f.sparse.size), f.sparse[k].start = f.sparse[k].end ∧
      SemW lm hay hs E S f.sparse[k].next
        (fun w => ∃ tr, f.state.transitions[f.cs + k]? = some tr ∧ Accepts t tr.next.asUsize w) := by
    intro k hk
    obtain ⟨tr, h3, h4, h5, h6⟩ := hf.sparse_ok k hk
    refine ⟨by rw [h4, h5], h6.congr fun w => ?_⟩
    constructor
    · intro h; exact ⟨tr, h3, h⟩
    · rintro ⟨tr', h7, h8⟩; rw [h3] at h7; cases h7; exact h8
  have h9 := semW_chunk (lm := lm) (hay := hay) (hs := hs) hE hc hr hL
  have h10 := semLW_snoc (hf.union_sem.mono hx) h9
  refine ⟨hf.state, hf.chunks, hf.chunk_lt, rfl, ?_⟩
  show SemLW lm hay hs E (S.push st) (f.union.push c).toList (LUp t f.state f.ce (1 ≤ f.chunk))
  rw [Array.toList_push]
  refine h10.congr fun w => ?_
  have hch := hf.chunkWords hpos w
  have hsp := LRng_split (t := t) (st := f.state) (i := 0) (j := f.cs) (k := f.ce) (Nat.zero_le _)
    (by omega) w
  unfold LUp
  constructor
  · rintro (h | h)
    · rcases h with ⟨h, hm⟩ | h
      · exact Or.inl ⟨h, hm⟩
      · exact Or.inr (hsp.2 (Or.inl h))
    · exact Or.inr (hsp.2 (Or.inr (hch.1 h)))
  · rintro (h | h)
    · exact Or.inl (Or.inl h)
    · rcases hsp.1 h with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (hch.2 h)

/-- The next chunk of a closed frame: a new frame position, with `end` among the alternates. -/
theorem FrameDone.nextChunk (hwf : t.WF) {f : Frame} (hd : FrameDone t lm hay hs E S v f)
    (hE : S[E.asUsize]? = some (.empty .ZERO)) (hlt : f.chunk + 1 < f.chunks.size) :
    FrameInv t lm hay hs E S v (f.nextChunk E) := by
  obtain ⟨hb, -, hadj, -⟩ := allChunks_tiles hwf hd.state
  obtain ⟨c, hc⟩ : ∃ c, f.chunks[f.chunk]? = some c := ⟨_, Array.getElem?_eq_getElem hd.chunk_lt⟩
  obtain ⟨c', hc'⟩ : ∃ c', f.chunks[f.chunk + 1]? = some c' := ⟨_, Array.getElem?_eq_getElem hlt⟩
  have hc2 : f.state.allChunks[f.chunk]? = some c := by rw [← hd.chunks]; exact hc
  have hc2' : f.state.allChunks[f.chunk + 1]? = some c' := by rw [← hd.chunks]; exact hc'
  have h1 := hadj _ _ _ hc2 hc2'
  have h2 := (hb _ _ hc2').1
  have hcs' : (f.nextChunk E).cs = c'.1 := by
    show (f.chunks[f.chunk + 1]!).1 = c'.1
    rw [bang_of_get? hc']
  have hce' : (f.nextChunk E).ce = c'.2 := by
    show (f.chunks[f.chunk + 1]!).2 = c'.2
    rw [bang_of_get? hc']
  have hpos : (f.nextChunk E).pos = c'.1 := by
    show (f.chunks[f.chunk + 1]!).1 = c'.1
    rw [bang_of_get? hc']
  have hce := Frame.ce_eq hc
  refine ⟨hd.state, hd.chunks, hlt, by omega, by omega, ?_, fun k hk => ?_, ?_⟩
  · show f.sparse.size = _ - _
    rw [hd.sparse_empty, hpos, hcs']; simp
  · exfalso
    have : f.sparse.size = 0 := by rw [hd.sparse_empty]; rfl
    exact absurd hk (by show ¬ k < f.sparse.size; omega)
  · show SemLW lm hay hs E S (f.union.push E).toList
      (LUp t f.state (f.nextChunk E).cs (1 ≤ f.chunk + 1))
    rw [Array.toList_push, hcs']
    refine (semLW_snoc hd.union_sem (semW_end (lm := lm) (hay := hay) (hs := hs) hE)).congr fun w => ?_
    rw [h1, ← hce]
    unfold LUp
    constructor
    · rintro (h | h)
      · rcases h with ⟨h, hm⟩ | h
        · exact Or.inl ⟨h, by omega⟩
        · exact Or.inr h
      · exact Or.inl ⟨h, by omega⟩
    · rintro (⟨h, hm⟩ | h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)

/-- The last chunk of a closed frame is done: the union state pushed for the frame reads the words
of the trie state. -/
theorem FrameDone.final (hwf : t.WF) {f : Frame} (hd : FrameDone t lm hay hs E S v f)
    (hlt : ¬ f.chunk + 1 < f.chunks.size) (hE : E.asUsize < S.size) {u : StateID}
    (hu : u.asUsize = S.size) :
    SemW lm hay hs E (S.push (.union f.union)) u (Accepts t v) := by
  obtain ⟨hb, -, -, hlast⟩ := allChunks_tiles hwf hd.state
  obtain ⟨c, hc⟩ : ∃ c, f.chunks[f.chunk]? = some c := ⟨_, Array.getElem?_eq_getElem hd.chunk_lt⟩
  have hc2 : f.state.allChunks[f.chunk]? = some c := by rw [← hd.chunks]; exact hc
  have hsz : f.chunks.size = f.state.chunks.size + 1 := by rw [hd.chunks, allChunks_size]
  have hce : f.ce = f.state.transitions.size := by
    have := hd.chunk_lt
    rw [Frame.ce_eq hc]; exact hlast _ c hc2 (by rw [allChunks_size]; omega)
  refine (semW_union hE hu hd.union_sem).congr fun w => ?_
  rw [accepts_iff hd.state w, hce]
  unfold LUp
  have : (1 ≤ f.chunk) ↔ f.state.chunks ≠ #[] := by
    have h1 : f.chunk = f.state.chunks.size := by have := hd.chunk_lt; omega
    rw [h1]
    constructor
    · intro h h0; rw [h0] at h; simp at h
    · intro h; apply Nat.pos_of_ne_zero; intro h0; exact h (Array.eq_empty_of_size_eq_zero h0)
  rw [this]

/-- A leaf child (no transitions) reads only the empty word: the `end` state reads it. -/
theorem semW_leaf (hwf : t.WF) (hE : S[E.asUsize]? = some (.empty .ZERO)) {st : State} {tr : Transition}
    (hv : t.states[v]? = some st) (htr : tr ∈ st.transitions.toList)
    (hleaf : t.states[tr.next.asUsize]!.isLeaf = true) :
    SemW lm hay hs E S E (Accepts t tr.next.asUsize) := by
  obtain ⟨hlt1, hlt2⟩ := hwf.next_lt v st hv tr htr
  obtain ⟨stc, hstc⟩ : ∃ stc, t.states[tr.next.asUsize]? = some stc :=
    ⟨_, Array.getElem?_eq_getElem hlt2⟩
  rw [bang_of_get? hstc] at hleaf
  have hm := hwf.leaf_match _ stc hstc (by omega) hleaf
  refine (semW_end (lm := lm) (hay := hay) (hs := hs) hE).congr fun w => ?_
  constructor
  · rintro rfl; exact .here _ stc hstc hm
  · intro h
    cases h with
    | here => rfl
    | step _ st' tr' rest h' ht' _ =>
      rw [hstc] at h'; cases h'
      have : stc.transitions = #[] := Array.isEmpty_iff.1 hleaf
      rw [this] at ht'; simp at ht'

theorem addUnion_eq' (alts : Array StateID) : Builder.addUnion alts = Builder.addSpec (.union alts) := rfl
theorem addSparse_eq' (ts : Array Thompson.Transition) :
    Builder.addSparse ts = Builder.addSpec (.sparse ts) := rfl

theorem FrameDone.nextChunk_pos (hwf : t.WF) {S : Array Builder.State} {f : Frame}
    (hd : FrameDone t lm hay hs E S v f) (hlt : f.chunk + 1 < f.chunks.size) :
    (f.nextChunk E).pos = f.ce := by
  obtain ⟨hb, -, hadj, -⟩ := allChunks_tiles hwf hd.state
  obtain ⟨c, hc⟩ : ∃ c, f.chunks[f.chunk]? = some c := ⟨_, Array.getElem?_eq_getElem hd.chunk_lt⟩
  obtain ⟨c', hc'⟩ : ∃ c', f.chunks[f.chunk + 1]? = some c' := ⟨_, Array.getElem?_eq_getElem hlt⟩
  have hc2 : f.state.allChunks[f.chunk]? = some c := by rw [← hd.chunks]; exact hc
  have hc2' : f.state.allChunks[f.chunk + 1]? = some c' := by rw [← hd.chunks]; exact hc'
  have h1 := hadj _ _ _ hc2 hc2'
  show (f.chunks[f.chunk + 1]!).1 = f.ce
  rw [bang_of_get? hc', Frame.ce_eq hc]; exact h1

theorem jpClose_spec (hwf : t.WF) {s0 : Builder} {S : Builder} {stack : Array Frame} {f : Frame}
    {r : ForInStep LoopSt} {S2 : Builder}
    (hb : BInv s0 E S) (hd : FrameDone t lm hay hs E S.states v f)
    (h : jpClose E stack f S = .ok (r, S2)) :
    (f.chunk + 1 < f.chunks.size ∧ r = ForInStep.yield (none, stack, f.nextChunk E) ∧ S2 = S) ∨
    (¬ f.chunk + 1 < f.chunks.size ∧ ∃ (S4 : Builder) (start : StateID), BInv s0 E S4 ∧
      Ext S.states S4.states ∧ SemW lm hay hs E S4.states start (Accepts t v) ∧
      (match stack.back? with
       | none => r = ForInStep.done (some ⟨start, E⟩, stack, f) ∧ S2 = S4
       | some p => r = ForInStep.yield (none, stack.pop, p.patchLast start) ∧ S2 = S4)) := by
  unfold jpClose at h
  by_cases hlt : f.chunk + 1 < f.chunks.size
  · simp only [hlt, ↓reduceIte] at h
    rw [pureOk] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Or.inl ⟨hlt, rfl, rfl⟩
  · simp only [hlt, ↓reduceIte] at h
    rw [bindOk] at h
    obtain ⟨start, S4, hu, hm⟩ := h
    rw [addUnion_eq'] at hu
    obtain ⟨hs4, hid, hrev, hlm⟩ := Builder.addSpec_ok hu
    have hE : E.asUsize < S.states.size := by
      have := hb.e_state
      rw [Array.getElem?_eq_some_iff] at this; exact this.1
    have hb4 : BInv s0 E S4 := hb.push hs4 hrev hlm (fun n hn => hd.union_sem.1 n (by simpa [Builder.State.succs] using hn))
      (fun ts h => by cases h)
    have hx : Ext S.states S4.states := by rw [hs4]; exact ext_push _ _
    have hsem : SemW lm hay hs E S4.states start (Accepts t v) := by
      rw [hs4]; exact hd.final hwf hlt hE hid
    refine Or.inr ⟨hlt, S4, start, hb4, hx, hsem, ?_⟩
    rcases hbk : stack.back? with _ | p
    · simp only [hbk] at hm
      rw [pureOk] at hm
      exact ⟨hm.1, hm.2⟩
    · simp only [hbk] at hm
      rw [pureOk] at hm
      exact ⟨hm.1, hm.2⟩

theorem arr_size_one {α : Type} (a : Array α) (h : a.size = 1) : ∃ x, a = #[x] := by
  refine ⟨a[0]'(by omega), Array.ext (by simp [h]) fun i h1 h2 => ?_⟩
  have : i = 0 := by simp at h2; omega
  subst this; simp

theorem closePush (hwf : t.WF) {s0 : Builder} {S S3 : Builder} {f : Frame} {st : Builder.State}
    {chunkId : StateID} (hb : BInv s0 E S) (hf : FrameInv t lm hay hs E S.states v f)
    (hpos : ¬ f.pos < f.ce) (hr : StReads st f.sparse)
    (hsuccs : st.succs = f.sparse.toList.map (·.next)) (hsort : ∀ ts, st = .sparse ts → ts = f.sparse)
    (hadd : Builder.addSpec st S = .ok (chunkId, S3)) :
    BInv s0 E S3 ∧ Ext S.states S3.states ∧
      FrameDone t lm hay hs E S3.states v { f with sparse := #[], union := f.union.push chunkId } := by
  obtain ⟨hs3, hid, hrev, hlm⟩ := Builder.addSpec_ok hadd
  have hE : E.asUsize < S.states.size := by
    have := hb.e_state
    rw [Array.getElem?_eq_some_iff] at this; exact this.1
  have hb3 : BInv s0 E S3 := hb.push hs3 hrev hlm (fun n hn => hf.succs n (hsuccs ▸ hn))
    (fun ts h => by rw [hsort ts h]; exact hf.sorted hwf)
  have hx : Ext S.states S3.states := by rw [hs3]; exact ext_push _ _
  refine ⟨hb3, hx, ?_⟩
  rw [hs3]
  exact hf.closeNonempty hpos hr hE hid

theorem closeChunk_spec (hwf : t.WF) {s0 : Builder} {S : Builder} {stack : Array Frame} {f : Frame}
    {r : ForInStep LoopSt} {S2 : Builder}
    (hb : BInv s0 E S) (hf : FrameInv t lm hay hs E S.states v f) (hpos : ¬ f.pos < f.ce)
    (h : closeChunk E stack f S = .ok (r, S2)) :
    ∃ (S3 : Builder) (f4 : Frame), BInv s0 E S3 ∧ Ext S.states S3.states ∧
      FrameDone t lm hay hs E S3.states v f4 ∧ f4.chunk = f.chunk ∧ f4.chunks = f.chunks ∧
      f4.state = f.state ∧ f4.ce = f.ce ∧ jpClose E stack f4 S3 = .ok (r, S2) := by
  unfold closeChunk at h
  by_cases hemp : f.sparse.isEmpty = true
  · simp only [hemp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    exact ⟨S, f, hb, Ext.refl _, hf.closeEmpty hpos hemp, rfl, rfl, rfl, rfl, h⟩
  · have hne : (!f.sparse.isEmpty) = true := by simpa using hemp
    simp only [hne, ↓reduceIte] at h
    by_cases h1 : (f.sparse.size == 1) = true
    · simp only [h1, ↓reduceIte] at h
      rw [bindOk] at h
      obtain ⟨chunkId, S3, hadd, hjp⟩ := h
      rw [Builder.addRange_eq] at hadd
      obtain ⟨x, hx⟩ := arr_size_one f.sparse (by simpa using h1)
      have hr : StReads (.byteRange f.sparse[0]!) f.sparse := by rw [hx]; exact stReads_byteRange x
      obtain ⟨hb3, hx3, hd⟩ := closePush hwf hb hf hpos hr
        (by rw [hx]; rfl) (fun ts h => by cases h) hadd
      exact ⟨S3, _, hb3, hx3, hd, rfl, rfl, rfl, rfl, hjp⟩
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      rw [bindOk] at h
      obtain ⟨chunkId, S3, hadd, hjp⟩ := h
      rw [addSparse_eq'] at hadd
      obtain ⟨hb3, hx3, hd⟩ := closePush hwf hb hf hpos (stReads_sparse _) rfl
        (fun ts h => by cases h; rfl) hadd
      exact ⟨S3, _, hb3, hx3, hd, rfl, rfl, rfl, rfl, hjp⟩

theorem modify_push_last {α : Type} (a : Array α) (x : α) (g : α → α) :
    (a.push x).modify ((a.push x).size - 1) g = a.push (g x) := by
  apply Array.ext (by simp)
  intro i h1 h2
  simp only [Array.size_modify, Array.size_push] at h1 h2
  rw [Array.getElem_modify]
  simp only [Array.size_push, Nat.add_sub_cancel]
  by_cases hi : i = a.size
  · subst hi; simp
  · simp [Ne.symm hi, Array.getElem_push, show i < a.size by omega]


theorem BInv.init {s s1 : Builder} {E : StateID} (hs1 : s1.states = s.states.push (.empty .ZERO))
    (hid : E.asUsize = s.states.size) (hrev : s1.reverse = s.reverse)
    (hlm : s1.lookMatcher = s.lookMatcher) : BInv s E s1 := by
  have hsz : s1.states.size = s.states.size + 1 := by rw [hs1]; simp
  refine ⟨hid, by rw [hs1, hid]; simp, fun u hu => ?_, fun u st hu hst => ?_, fun hsp u ts hts => ?_,
    hrev, hlm⟩
  · rw [hs1]; simp [Array.getElem?_push, Nat.ne_of_lt hu]
  · exfalso
    have : s1.states[u]? = none := Array.getElem?_eq_none (by omega)
    rw [this] at hst; cases hst
  · rw [hs1, Array.getElem?_push] at hts
    split at hts
    · cases hts
    · exact hsp u ts hts


section LTpres
open Builder (Pres PresBy RT_F PreF Pre)

theorem jpClose_pre (E : StateID) (stack : Array Frame) (f : Frame) : Pres (jpClose E stack f) := by
  unfold jpClose
  split
  · exact PresBy.pure RT_F _
  · refine PresBy.bind RT_F (Builder.addUnion_pre _) (fun start => ?_)
    split
    · exact PresBy.pure RT_F _
    · exact PresBy.pure RT_F _

theorem closeChunk_pre (E : StateID) (stack : Array Frame) (f : Frame) : Pres (closeChunk E stack f) := by
  unfold closeChunk
  split
  · dsimp only
    split
    · exact PresBy.bind RT_F (Builder.addRange_pre _) (fun _ => jpClose_pre _ _ _)
    · exact PresBy.bind RT_F (Builder.addSparse_pre _) (fun _ => jpClose_pre _ _ _)
  · exact jpClose_pre _ _ _

theorem loopBody_pre (self : LiteralTrie) (E : StateID) (u : Unit) (st : LoopSt) :
    Pres (loopBody self E u st) := by
  unfold loopBody
  dsimp only
  split
  · split
    · exact PresBy.pure RT_F _
    · exact PresBy.pure RT_F _
  · exact closeChunk_pre _ _ _

end LTpres

/-- The loop of `compile` run from a frame at trie state `v`, with the stack below it left as it is: by
induction on `size - v` and on what is left of the frame, the run (if it succeeds) ends by closing the
frame's union state `start`, which reads the words of `v` (`SemW`), and then either returns it (the
stack was empty) or goes on with the parent frame, whose last transition goes to `start`.
After lean-regex's Loop.introAux (correctness/RegexCorrectness/NFA/Semantics/ProofData/Loop.lean) -/
theorem compile_sub (hwf : t.WF) (s0 : Builder) :
    ∀ (a v : Nat), t.states.size - v = a → ∀ (n : Nat) (stack : Array Frame) (S : Builder) (f : Frame),
      (f.chunks.size - f.chunk) + (f.state.transitions.size - f.pos) = n →
      FrameInv t lm hay hs E S.states v f → BInv s0 E S →
      ∀ (res : LoopSt) (s' : Builder),
        (forIn (m := BuilderM) Lean.Loop.mk ((none, stack, f) : LoopSt) (loopBody t E)) S = .ok (res, s') →
        ∃ (S1 : Builder) (start : StateID), BInv s0 E S1 ∧ Ext S.states S1.states ∧
          SemW lm hay hs E S1.states start (Accepts t v) ∧
          (match stack.back? with
           | none => res.1 = some ⟨start, E⟩ ∧ s' = S1
           | some p => (forIn (m := BuilderM) Lean.Loop.mk
               ((none, stack.pop, p.patchLast start) : LoopSt) (loopBody t E)) S1 = .ok (res, s')) := by
  intro a
  induction a using Nat.strongRecOn with
  | _ a iha =>
  intro v hva n
  induction n using Nat.strongRecOn with
  | _ n ihn =>
  intro stack S f hn hf hb res s' h
  simp only [ForIn.forIn] at h
  rw [Lean.Loop.forIn_eq_of_monadTail, bindOk] at h
  obtain ⟨r1, S2, hbody, hrest⟩ := h
  obtain ⟨hb1, h0, hadj, hlast⟩ := allChunks_tiles hwf hf.state
  obtain ⟨c, hc⟩ := hf.chunk_get
  have hc2 : f.state.allChunks[f.chunk]? = some c := by rw [← hf.chunks]; exact hc
  have hce := Frame.ce_eq hc
  have hcs := Frame.cs_eq hc
  have hcT := (hb1 _ _ hc2).2
  have hv : v < t.states.size := by
    have := hf.state
    rw [Array.getElem?_eq_some_iff] at this; exact this.1
  unfold loopBody at hbody
  dsimp only at hbody
  by_cases hlt : f.pos < f.ce
  · have hlt' : f.pos < f.chunks[f.chunk]!.2 := hlt
    simp only [hlt', ↓reduceIte] at hbody
    obtain ⟨tr, htr⟩ : ∃ tr, f.state.transitions[f.pos]? = some tr :=
      ⟨_, Array.getElem?_eq_getElem (by omega)⟩
    have hmem : tr ∈ f.state.transitions.toList := mem_of_get? htr
    obtain ⟨hnl1, hnl2⟩ := hwf.next_lt v f.state hf.state tr hmem
    rw [bang_of_get? htr] at hbody
    by_cases hleaf : t.states[tr.next.asUsize]!.isLeaf = true
    · simp only [hleaf, ↓reduceIte] at hbody
      rw [pureOk] at hbody
      obtain ⟨rfl, h2⟩ := hbody
      subst S2
      simp only at hrest
      have hfi := hf.pushEntry hlt htr (semW_leaf hwf hb.e_state hf.state hmem hleaf)
      have hlt_n : (f.chunks.size - f.chunk) + (f.state.transitions.size - (f.pos + 1)) < n := by omega
      exact ihn _ hlt_n stack S _ rfl hfi hb res s' hrest
    · simp only [hleaf, Bool.false_eq_true, ↓reduceIte] at hbody
      rw [pureOk] at hbody
      obtain ⟨rfl, h2⟩ := hbody
      subst S2
      simp only at hrest
      obtain ⟨stc, hstc⟩ : ∃ stc, t.states[tr.next.asUsize]? = some stc :=
        ⟨_, Array.getElem?_eq_getElem hnl2⟩
      rw [bang_of_get? hstc] at hrest
      have hnew := FrameInv.new (lm := lm) (hay := hay) (hs := hs) (E := E) (S := S.states) hwf hstc
      obtain ⟨S1, start, hb1, hx1, hsem, hpost⟩ := iha (t.states.size - tr.next.asUsize) (by omega)
        tr.next.asUsize rfl _ _ S (Frame.new stc) rfl hnew hb res s' hrest
      simp only [Array.back?_push, Array.pop_push] at hpost
      unfold Frame.patchLast at hpost
      simp only [modify_push_last] at hpost
      have hfi := (hf.mono hx1).pushEntry hlt htr hsem
      have hlt_n : (f.chunks.size - f.chunk) + (f.state.transitions.size - (f.pos + 1)) < n := by omega
      obtain ⟨S5, start5, hb5, hx5, hsem5, hpost5⟩ := ihn _ hlt_n stack S1 _ rfl hfi hb1 res s' hpost
      exact ⟨S5, start5, hb5, hx1.trans hx5, hsem5, hpost5⟩
  · have hlt' : ¬ f.pos < f.chunks[f.chunk]!.2 := hlt
    simp only [hlt', ↓reduceIte] at hbody
    have hpos : f.pos = f.ce := by have := hf.pos_le; omega
    obtain ⟨S3, f4, hb3, hx3, hd, hch, hchs, hst, hce4, hjp⟩ := closeChunk_spec hwf hb hf hlt hbody
    rcases jpClose_spec hwf hb3 hd hjp with ⟨hlt2, rfl, h2⟩ | ⟨hnlt, S4, start, hb4, hx4, hsem, hcase⟩
    · subst S2
      simp only at hrest
      have hfi := hd.nextChunk hwf hb3.e_state hlt2
      have hp := hd.nextChunk_pos hwf hlt2
      obtain ⟨S1, start, hb1, hx1, hsem, hpost⟩ := ihn _ (by
        show ((f4.nextChunk E).chunks.size - (f4.nextChunk E).chunk) +
          ((f4.nextChunk E).state.transitions.size - (f4.nextChunk E).pos) < n
        show (f4.chunks.size - (f4.chunk + 1)) + (f4.state.transitions.size - (f4.nextChunk E).pos) < n
        rw [hp, hch, hchs, hst, hce4] at *
        omega) stack S3 _ rfl hfi hb3 res s' hrest
      exact ⟨S1, start, hb1, hx3.trans hx1, hsem, hpost⟩
    · rcases hbk : stack.back? with _ | p
      · simp only [hbk] at hcase ⊢
        obtain ⟨rfl, h2⟩ := hcase
        subst S2
        simp only at hrest
        rw [pureOk] at hrest
        exact ⟨S4, start, hb4, hx3.trans hx4, hsem, by rw [hrest.1], hrest.2⟩
      · simp only [hbk] at hcase ⊢
        obtain ⟨rfl, h2⟩ := hcase
        subst S2
        simp only at hrest
        exact ⟨S4, start, hb4, hx3.trans hx4, hsem, hrest⟩


/-- `compile_sub` with one more conjunct, `Builder.PreF S S1` (P20.13r2): the run keeps the pattern frame and
adds no `match` state. The loop of `compile` run from a frame at trie state `v`, with the stack below it left as it is: by
induction on `size - v` and on what is left of the frame, the run (if it succeeds) ends by closing the
frame's union state `start`, which reads the words of `v` (`SemW`), and then either returns it (the
stack was empty) or goes on with the parent frame, whose last transition goes to `start`.
After lean-regex's Loop.introAux (correctness/RegexCorrectness/NFA/Semantics/ProofData/Loop.lean) -/
theorem compile_sub_pre (hwf : t.WF) (s0 : Builder) :
    ∀ (a v : Nat), t.states.size - v = a → ∀ (n : Nat) (stack : Array Frame) (S : Builder) (f : Frame),
      (f.chunks.size - f.chunk) + (f.state.transitions.size - f.pos) = n →
      FrameInv t lm hay hs E S.states v f → BInv s0 E S →
      ∀ (res : LoopSt) (s' : Builder),
        (forIn (m := BuilderM) Lean.Loop.mk ((none, stack, f) : LoopSt) (loopBody t E)) S = .ok (res, s') →
        ∃ (S1 : Builder) (start : StateID), Builder.PreF S S1 ∧ BInv s0 E S1 ∧ Ext S.states S1.states ∧
          SemW lm hay hs E S1.states start (Accepts t v) ∧
          (match stack.back? with
           | none => res.1 = some ⟨start, E⟩ ∧ s' = S1
           | some p => (forIn (m := BuilderM) Lean.Loop.mk
               ((none, stack.pop, p.patchLast start) : LoopSt) (loopBody t E)) S1 = .ok (res, s')) := by
  intro a
  induction a using Nat.strongRecOn with
  | _ a iha =>
  intro v hva n
  induction n using Nat.strongRecOn with
  | _ n ihn =>
  intro stack S f hn hf hb res s' h
  simp only [ForIn.forIn] at h
  rw [Lean.Loop.forIn_eq_of_monadTail, bindOk] at h
  obtain ⟨r1, S2, hbody, hrest⟩ := h
  have hP : Builder.PreF S S2 := loopBody_pre t E () _ S r1 S2 hbody
  obtain ⟨hb1, h0, hadj, hlast⟩ := allChunks_tiles hwf hf.state
  obtain ⟨c, hc⟩ := hf.chunk_get
  have hc2 : f.state.allChunks[f.chunk]? = some c := by rw [← hf.chunks]; exact hc
  have hce := Frame.ce_eq hc
  have hcs := Frame.cs_eq hc
  have hcT := (hb1 _ _ hc2).2
  have hv : v < t.states.size := by
    have := hf.state
    rw [Array.getElem?_eq_some_iff] at this; exact this.1
  unfold loopBody at hbody
  dsimp only at hbody
  by_cases hlt : f.pos < f.ce
  · have hlt' : f.pos < f.chunks[f.chunk]!.2 := hlt
    simp only [hlt', ↓reduceIte] at hbody
    obtain ⟨tr, htr⟩ : ∃ tr, f.state.transitions[f.pos]? = some tr :=
      ⟨_, Array.getElem?_eq_getElem (by omega)⟩
    have hmem : tr ∈ f.state.transitions.toList := mem_of_get? htr
    obtain ⟨hnl1, hnl2⟩ := hwf.next_lt v f.state hf.state tr hmem
    rw [bang_of_get? htr] at hbody
    by_cases hleaf : t.states[tr.next.asUsize]!.isLeaf = true
    · simp only [hleaf, ↓reduceIte] at hbody
      rw [pureOk] at hbody
      obtain ⟨rfl, h2⟩ := hbody
      subst S2
      simp only at hrest
      have hfi := hf.pushEntry hlt htr (semW_leaf hwf hb.e_state hf.state hmem hleaf)
      have hlt_n : (f.chunks.size - f.chunk) + (f.state.transitions.size - (f.pos + 1)) < n := by omega
      exact ihn _ hlt_n stack S _ rfl hfi hb res s' hrest
    · simp only [hleaf, Bool.false_eq_true, ↓reduceIte] at hbody
      rw [pureOk] at hbody
      obtain ⟨rfl, h2⟩ := hbody
      subst S2
      simp only at hrest
      obtain ⟨stc, hstc⟩ : ∃ stc, t.states[tr.next.asUsize]? = some stc :=
        ⟨_, Array.getElem?_eq_getElem hnl2⟩
      rw [bang_of_get? hstc] at hrest
      have hnew := FrameInv.new (lm := lm) (hay := hay) (hs := hs) (E := E) (S := S.states) hwf hstc
      obtain ⟨S1, start, hpre1, hb1, hx1, hsem, hpost⟩ := iha (t.states.size - tr.next.asUsize) (by omega)
        tr.next.asUsize rfl _ _ S (Frame.new stc) rfl hnew hb res s' hrest
      simp only [Array.back?_push, Array.pop_push] at hpost
      unfold Frame.patchLast at hpost
      simp only [modify_push_last] at hpost
      have hfi := (hf.mono hx1).pushEntry hlt htr hsem
      have hlt_n : (f.chunks.size - f.chunk) + (f.state.transitions.size - (f.pos + 1)) < n := by omega
      obtain ⟨S5, start5, hpre5, hb5, hx5, hsem5, hpost5⟩ := ihn _ hlt_n stack S1 _ rfl hfi hb1 res s' hpost
      exact ⟨S5, start5, hpre1.trans hpre5, hb5, hx1.trans hx5, hsem5, hpost5⟩
  · have hlt' : ¬ f.pos < f.chunks[f.chunk]!.2 := hlt
    simp only [hlt', ↓reduceIte] at hbody
    have hpos : f.pos = f.ce := by have := hf.pos_le; omega
    obtain ⟨S3, f4, hb3, hx3, hd, hch, hchs, hst, hce4, hjp⟩ := closeChunk_spec hwf hb hf hlt hbody
    rcases jpClose_spec hwf hb3 hd hjp with ⟨hlt2, rfl, h2⟩ | ⟨hnlt, S4, start, hb4, hx4, hsem, hcase⟩
    · subst S2
      simp only at hrest
      have hfi := hd.nextChunk hwf hb3.e_state hlt2
      have hp := hd.nextChunk_pos hwf hlt2
      obtain ⟨S1, start, hpre1, hb1, hx1, hsem, hpost⟩ := ihn _ (by
        show ((f4.nextChunk E).chunks.size - (f4.nextChunk E).chunk) +
          ((f4.nextChunk E).state.transitions.size - (f4.nextChunk E).pos) < n
        show (f4.chunks.size - (f4.chunk + 1)) + (f4.state.transitions.size - (f4.nextChunk E).pos) < n
        rw [hp, hch, hchs, hst, hce4] at *
        omega) stack S3 _ rfl hfi hb3 res s' hrest
      exact ⟨S1, start, hP.trans hpre1, hb1, hx3.trans hx1, hsem, hpost⟩
    · rcases hbk : stack.back? with _ | p
      · simp only [hbk] at hcase ⊢
        obtain ⟨rfl, h2⟩ := hcase
        subst S2
        simp only at hrest
        rw [pureOk] at hrest
        exact ⟨S4, start, hP, hb4, hx3.trans hx4, hsem, by rw [hrest.1], hrest.2⟩
      · simp only [hbk] at hcase ⊢
        obtain ⟨rfl, h2⟩ := hcase
        subst S2
        simp only at hrest
        exact ⟨S4, start, hP, hb4, hx3.trans hx4, hsem, hrest⟩

end LiteralTrie

/-- primary-spec (regex-automata): `LiteralTrie.compile` of a well-formed forward trie builds a fragment that reads
exactly the trie's strings.
`LiteralTrie.compile`, as a fragment: the depth-first traversal with its explicit stack builds a
union over the chunks of each state, so the strings read are the trie's. -/
theorem LiteralTrie.compile_hir (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (t : LiteralTrie)
    (hwf : t.WF) (hrev : t.rev = false) {s s' : Builder} {r : ThompsonRef}
    (h : t.compile s = .ok (r, s')) :
    Builder.CompiledS lm hay hs
      (fun a b => ∃ w, LiteralTrie.Accepts t 0 w ∧ BytesAt hay a w ∧ b = a + w.length) s s' r := by
  have _ := hrev
  obtain ⟨E, s1, res, s2, h1, h2, h3⟩ := LiteralTrie.compile_unfold t s s' r h
  rw [Builder.addEmpty_eq] at h1
  obtain ⟨hs1, hid, hrev1, hlm1⟩ := Builder.addSpec_ok h1
  have hb : LiteralTrie.BInv s E s1 := LiteralTrie.BInv.init hs1 hid hrev1 hlm1
  obtain ⟨st0, hst0⟩ : ∃ st0, t.states[0]? = some st0 := ⟨_, Array.getElem?_eq_getElem hwf.nonempty⟩
  rw [LiteralTrie.bang_of_get? hst0] at h2
  obtain ⟨S1, start, hb1, hx1, hsem, hpost⟩ := LiteralTrie.compile_sub (lm := lm) (hay := hay)
    (hs := hs) hwf s (t.states.size - 0) 0 rfl _ #[] s1 (Frame.new st0) rfl
    (LiteralTrie.FrameInv.new hwf hst0) hb res s2 h2
  simp only [Array.back?_empty] at hpost
  obtain ⟨hr, hs2⟩ := hpost
  obtain ⟨hr1, hs3⟩ := h3 _ hr
  subst hr1
  subst hs3
  subst hs2
  have hlt : E.asUsize < s'.states.size := by
    have := hb1.e_state
    rw [Array.getElem?_eq_some_iff] at this; exact this.1
  refine ⟨⟨?_, hb1.ext, hb1.reverse, hb1.lookMatcher, ?_⟩, hb1.sorted⟩
  · have := hb1.e_idx; omega
  · have hlo : s.states.size = E.asUsize := hb1.e_idx.symm
    rw [hlo]
    refine ⟨Nat.le_refl _, hsem.1, ⟨Nat.le_refl _, hlt⟩, ?_, ?_, ?_⟩
    · intro ts hc
      have hc' : s'.states[E.asUsize]? = some (Builder.State.sparse ts) := hc
      rw [hb1.e_state] at hc'; cases hc'
    · intro tt u hu1 hu2 st hst n hn
      rw [Builder.patchAt_getElem?] at hst
      by_cases hue : E.asUsize = u
      · subst hue
        simp [hb1.e_state, Builder.patchState] at hst
        subst hst
        simp [Builder.State.succs] at hn
        exact Or.inr hn
      · simp only [hue, ↓reduceIte] at hst
        exact Or.inl (hb1.closed u st (by omega) hst n hn)
    · intro tt X hout hag s e
      exact hsem.2 tt X hout hag s e

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.LiteralTrie.compile_hir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LiteralTrie.compile_hir

/-- `LiteralTrie.compile` of a well formed trie keeps the pattern frame and adds no `match` state
(P20.13r2): `compile_sub_pre`, as `compile_hir` uses `compile_sub`. -/
theorem LiteralTrie.compile_pre (t : LiteralTrie) (hwf : t.WF) : Builder.Pres t.compile := by
  intro s r s' h
  obtain ⟨E, s1, res, s2, h1, h2, h3⟩ := LiteralTrie.compile_unfold t s s' r h
  have hp1 : Builder.PreF s s1 := Builder.addEmpty_pre s E s1 h1
  rw [Builder.addEmpty_eq] at h1
  obtain ⟨hs1, hid, hrev1, hlm1⟩ := Builder.addSpec_ok h1
  have hb : LiteralTrie.BInv s E s1 := LiteralTrie.BInv.init hs1 hid hrev1 hlm1
  obtain ⟨st0, hst0⟩ : ∃ st0, t.states[0]? = some st0 := ⟨_, Array.getElem?_eq_getElem hwf.nonempty⟩
  rw [LiteralTrie.bang_of_get? hst0] at h2
  obtain ⟨S1, start, hpre, hb1, hx1, hsem, hpost⟩ := LiteralTrie.compile_sub_pre (lm := {})
    (hay := ByteArray.empty) (hs := 0) hwf s (t.states.size - 0) 0 rfl _ #[] s1 (Frame.new st0) rfl
    (LiteralTrie.FrameInv.new hwf hst0) hb res s2 h2
  simp only [Array.back?_empty] at hpost
  obtain ⟨hr, hs2⟩ := hpost
  obtain ⟨hr1, hs3⟩ := h3 _ hr
  subst hs3
  subst hs2
  exact hp1.trans hpre

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.LiteralTrie.compile_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LiteralTrie.compile_pre

namespace LiteralTrie
section gback
variable {t : LiteralTrie} {E : StateID} {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {v : Nat}

/-- Every state of the array beyond `E` leads only to earlier states (`LiteralTrie.compile` pushes a state after
the states it reads): the `goto` chains go down to `E`. -/
def GBack (E : StateID) (S : Array Builder.State) : Prop :=
  ∀ u st, E.asUsize < u → S[u]? = some st → ∀ n ∈ st.succs, n.asUsize < u

theorem GBack.push {S S1 : Array Builder.State} {st : Builder.State} (hb : GBack E S)
    (hS1 : S1 = S.push st) (hsucc : ∀ n ∈ st.succs, n.asUsize < S.size) : GBack E S1 := by
  intro u st' hu hst n hn
  subst hS1
  by_cases hu' : u < S.size
  · rw [Array.getElem?_push, ite_eq_right (by omega)] at hst
    exact hb u st' hu hst n hn
  · have hue : u = S.size := by
      have := (Array.getElem?_eq_some_iff.1 hst).1
      simp at this; omega
    subst hue
    rw [Array.getElem?_push, ite_eq_left rfl] at hst
    cases hst
    exact hsucc n hn

theorem jpClose_back {S S2 : Builder} {stack : Array Frame} {f : Frame} {r : ForInStep LoopSt}
    (hd : FrameDone t lm hay hs E S.states v f) (hg : GBack E S.states)
    (h : jpClose E stack f S = .ok (r, S2)) : GBack E S2.states := by
  unfold jpClose at h
  by_cases hlt : f.chunk + 1 < f.chunks.size
  · simp only [hlt, ↓reduceIte] at h
    rw [pureOk] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hg
  · simp only [hlt, ↓reduceIte] at h
    rw [bindOk] at h
    obtain ⟨start, S4, hu, hm⟩ := h
    rw [addUnion_eq'] at hu
    obtain ⟨hs4, -, -, -⟩ := Builder.addSpec_ok hu
    have hg4 : GBack E S4.states := hg.push hs4 (fun n hn => (hd.union_sem.1 n (by simpa [Builder.State.succs] using hn)).2)
    rcases hbk : stack.back? with _ | p
    · simp only [hbk] at hm
      rw [pureOk] at hm
      rw [hm.2]; exact hg4
    · simp only [hbk] at hm
      rw [pureOk] at hm
      rw [hm.2]; exact hg4

theorem closeChunk_back (hwf : t.WF) {s0 S S2 : Builder} {stack : Array Frame} {f : Frame} {r : ForInStep LoopSt}
    (hb : BInv s0 E S) (hf : FrameInv t lm hay hs E S.states v f) (hpos : ¬ f.pos < f.ce)
    (hg : GBack E S.states) (h : closeChunk E stack f S = .ok (r, S2)) : GBack E S2.states := by
  unfold closeChunk at h
  by_cases hemp : f.sparse.isEmpty = true
  · simp only [hemp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    exact jpClose_back (hf.closeEmpty hpos hemp) hg h
  · have hne : (!f.sparse.isEmpty) = true := by simpa using hemp
    simp only [hne, ↓reduceIte] at h
    by_cases h1 : (f.sparse.size == 1) = true
    · simp only [h1, ↓reduceIte] at h
      rw [bindOk] at h
      obtain ⟨chunkId, S3, hadd, hjp⟩ := h
      rw [Builder.addRange_eq] at hadd
      obtain ⟨x, hx⟩ := arr_size_one f.sparse (by simpa using h1)
      have hr : StReads (.byteRange f.sparse[0]!) f.sparse := by rw [hx]; exact stReads_byteRange x
      obtain ⟨hb3, hx3, hd⟩ := closePush hwf hb hf hpos hr
        (by rw [hx]; rfl) (fun ts h => by cases h) hadd
      obtain ⟨hs3, -, -, -⟩ := Builder.addSpec_ok hadd
      have hg3 : GBack E S3.states := hg.push hs3 (fun n hn =>
        (hf.succs n (by rw [hx] at hn ⊢; exact hn)).2)
      exact jpClose_back hd hg3 hjp
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      rw [bindOk] at h
      obtain ⟨chunkId, S3, hadd, hjp⟩ := h
      rw [addSparse_eq'] at hadd
      obtain ⟨hb3, hx3, hd⟩ := closePush hwf hb hf hpos (stReads_sparse _) rfl
        (fun ts h => by cases h; rfl) hadd
      obtain ⟨hs3, -, -, -⟩ := Builder.addSpec_ok hadd
      have hg3 : GBack E S3.states := hg.push hs3 (fun n hn => (hf.succs n hn).2)
      exact jpClose_back hd hg3 hjp

end gback
end LiteralTrie

namespace LiteralTrie
section gback2
variable {t : LiteralTrie} {E : StateID} {lm : LookMatcher} {hay : ByteArray} {hs : Nat}

/-- `compile_sub` with the conjunct `GBack`: the run keeps "every state beyond `E` leads only to earlier
states". The loop of `compile` run from a frame at trie state `v`, as `compile_sub_pre`.
After lean-regex's Loop.introAux (correctness/RegexCorrectness/NFA/Semantics/ProofData/Loop.lean) -/
theorem compile_sub_back (hwf : t.WF) (s0 : Builder) :
    ∀ (a v : Nat), t.states.size - v = a → ∀ (n : Nat) (stack : Array Frame) (S : Builder) (f : Frame),
      (f.chunks.size - f.chunk) + (f.state.transitions.size - f.pos) = n →
      FrameInv t lm hay hs E S.states v f → BInv s0 E S →
      ∀ (res : LoopSt) (s' : Builder),
        (forIn (m := BuilderM) Lean.Loop.mk ((none, stack, f) : LoopSt) (loopBody t E)) S = .ok (res, s') →
        ∃ (S1 : Builder) (start : StateID), (GBack E S.states → GBack E S1.states) ∧ BInv s0 E S1 ∧ Ext S.states S1.states ∧
          SemW lm hay hs E S1.states start (Accepts t v) ∧
          (match stack.back? with
           | none => res.1 = some ⟨start, E⟩ ∧ s' = S1
           | some p => (forIn (m := BuilderM) Lean.Loop.mk
               ((none, stack.pop, p.patchLast start) : LoopSt) (loopBody t E)) S1 = .ok (res, s')) := by
  intro a
  induction a using Nat.strongRecOn with
  | _ a iha =>
  intro v hva n
  induction n using Nat.strongRecOn with
  | _ n ihn =>
  intro stack S f hn hf hb res s' h
  simp only [ForIn.forIn] at h
  rw [Lean.Loop.forIn_eq_of_monadTail, bindOk] at h
  obtain ⟨r1, S2, hbody, hrest⟩ := h
  obtain ⟨hb1, h0, hadj, hlast⟩ := allChunks_tiles hwf hf.state
  obtain ⟨c, hc⟩ := hf.chunk_get
  have hc2 : f.state.allChunks[f.chunk]? = some c := by rw [← hf.chunks]; exact hc
  have hce := Frame.ce_eq hc
  have hcs := Frame.cs_eq hc
  have hcT := (hb1 _ _ hc2).2
  have hv : v < t.states.size := by
    have := hf.state
    rw [Array.getElem?_eq_some_iff] at this; exact this.1
  unfold loopBody at hbody
  dsimp only at hbody
  by_cases hlt : f.pos < f.ce
  · have hlt' : f.pos < f.chunks[f.chunk]!.2 := hlt
    simp only [hlt', ↓reduceIte] at hbody
    obtain ⟨tr, htr⟩ : ∃ tr, f.state.transitions[f.pos]? = some tr :=
      ⟨_, Array.getElem?_eq_getElem (by omega)⟩
    have hmem : tr ∈ f.state.transitions.toList := mem_of_get? htr
    obtain ⟨hnl1, hnl2⟩ := hwf.next_lt v f.state hf.state tr hmem
    rw [bang_of_get? htr] at hbody
    by_cases hleaf : t.states[tr.next.asUsize]!.isLeaf = true
    · simp only [hleaf, ↓reduceIte] at hbody
      rw [pureOk] at hbody
      obtain ⟨rfl, h2⟩ := hbody
      subst S2
      simp only at hrest
      have hfi := hf.pushEntry hlt htr (semW_leaf hwf hb.e_state hf.state hmem hleaf)
      have hlt_n : (f.chunks.size - f.chunk) + (f.state.transitions.size - (f.pos + 1)) < n := by omega
      exact ihn _ hlt_n stack S _ rfl hfi hb res s' hrest
    · simp only [hleaf, Bool.false_eq_true, ↓reduceIte] at hbody
      rw [pureOk] at hbody
      obtain ⟨rfl, h2⟩ := hbody
      subst S2
      simp only at hrest
      obtain ⟨stc, hstc⟩ : ∃ stc, t.states[tr.next.asUsize]? = some stc :=
        ⟨_, Array.getElem?_eq_getElem hnl2⟩
      rw [bang_of_get? hstc] at hrest
      have hnew := FrameInv.new (lm := lm) (hay := hay) (hs := hs) (E := E) (S := S.states) hwf hstc
      obtain ⟨S1, start, hgb1, hb1, hx1, hsem, hpost⟩ := iha (t.states.size - tr.next.asUsize) (by omega)
        tr.next.asUsize rfl _ _ S (Frame.new stc) rfl hnew hb res s' hrest
      simp only [Array.back?_push, Array.pop_push] at hpost
      unfold Frame.patchLast at hpost
      simp only [modify_push_last] at hpost
      have hfi := (hf.mono hx1).pushEntry hlt htr hsem
      have hlt_n : (f.chunks.size - f.chunk) + (f.state.transitions.size - (f.pos + 1)) < n := by omega
      obtain ⟨S5, start5, hgb5, hb5, hx5, hsem5, hpost5⟩ := ihn _ hlt_n stack S1 _ rfl hfi hb1 res s' hpost
      exact ⟨S5, start5, fun g => hgb5 (hgb1 g), hb5, hx1.trans hx5, hsem5, hpost5⟩
  · have hlt' : ¬ f.pos < f.chunks[f.chunk]!.2 := hlt
    simp only [hlt', ↓reduceIte] at hbody
    have hpos : f.pos = f.ce := by have := hf.pos_le; omega
    have hG0 : GBack E S.states → GBack E S2.states := fun g => closeChunk_back hwf hb hf hlt g hbody
    obtain ⟨S3, f4, hb3, hx3, hd, hch, hchs, hst, hce4, hjp⟩ := closeChunk_spec hwf hb hf hlt hbody
    rcases jpClose_spec hwf hb3 hd hjp with ⟨hlt2, rfl, h2⟩ | ⟨hnlt, S4, start, hb4, hx4, hsem, hcase⟩
    · subst S2
      simp only at hrest
      have hfi := hd.nextChunk hwf hb3.e_state hlt2
      have hp := hd.nextChunk_pos hwf hlt2
      obtain ⟨S1, start, hgb1, hb1, hx1, hsem, hpost⟩ := ihn _ (by
        show ((f4.nextChunk E).chunks.size - (f4.nextChunk E).chunk) +
          ((f4.nextChunk E).state.transitions.size - (f4.nextChunk E).pos) < n
        show (f4.chunks.size - (f4.chunk + 1)) + (f4.state.transitions.size - (f4.nextChunk E).pos) < n
        rw [hp, hch, hchs, hst, hce4] at *
        omega) stack S3 _ rfl hfi hb3 res s' hrest
      exact ⟨S1, start, fun g => hgb1 (hG0 g), hb1, hx3.trans hx1, hsem, hpost⟩
    · rcases hbk : stack.back? with _ | p
      · simp only [hbk] at hcase ⊢
        obtain ⟨rfl, h2⟩ := hcase
        subst S2
        simp only at hrest
        rw [pureOk] at hrest
        exact ⟨S4, start, hG0, hb4, hx3.trans hx4, hsem, by rw [hrest.1], hrest.2⟩
      · simp only [hbk] at hcase ⊢
        obtain ⟨rfl, h2⟩ := hcase
        subst S2
        simp only at hrest
        exact ⟨S4, start, hG0, hb4, hx3.trans hx4, hsem, hrest⟩

end gback2
end LiteralTrie

/-- `LiteralTrie.compile` of a well formed trie, as a fragment: every state it pushes leads only to earlier
states, and its `end` is the first, so the `goto` chains of the range end or leave it (`Builder.GotoFrag.of_back`). -/
theorem LiteralTrie.compile_goto (t : LiteralTrie) (hwf : t.WF) {s s' : Builder} {r : ThompsonRef}
    (h : t.compile s = .ok (r, s')) :
    Builder.GotoFrag s'.states r s.states.size s'.states.size := by
  obtain ⟨E, s1, res, s2, h1, h2, h3⟩ := LiteralTrie.compile_unfold t s s' r h
  rw [Builder.addEmpty_eq] at h1
  obtain ⟨hs1, hid, hrev1, hlm1⟩ := Builder.addSpec_ok h1
  have hb : LiteralTrie.BInv s E s1 := LiteralTrie.BInv.init hs1 hid hrev1 hlm1
  obtain ⟨st0, hst0⟩ : ∃ st0, t.states[0]? = some st0 := ⟨_, Array.getElem?_eq_getElem hwf.nonempty⟩
  rw [LiteralTrie.bang_of_get? hst0] at h2
  have hg0 : LiteralTrie.GBack E s1.states := by
    intro u st hu hst
    have := (Array.getElem?_eq_some_iff.1 hst).1
    rw [hs1] at this
    simp at this
    omega
  obtain ⟨S1, start, hgb, hb1, hx1, hsem, hpost⟩ := LiteralTrie.compile_sub_back (lm := {})
    (hay := ByteArray.empty) (hs := 0) hwf s (t.states.size - 0) 0 rfl _ #[] s1 (Frame.new st0) rfl
    (LiteralTrie.FrameInv.new hwf hst0) hb res s2 h2
  simp only [Array.back?_empty] at hpost
  obtain ⟨hr, hs2⟩ := hpost
  obtain ⟨hr1, hs3⟩ := h3 _ hr
  subst hr1
  subst hs3
  subst hs2
  have hg1 := hgb hg0
  have hlo : s.states.size = E.asUsize := hb1.e_idx.symm
  have hlt : E.asUsize < s'.states.size := by
    have := hb1.e_state
    rw [Array.getElem?_eq_some_iff] at this; exact this.1
  refine Builder.GotoFrag.of_back hlo.symm ?_
  intro u st hu1 hu2 hst n hn
  rw [hlo] at hu1 ⊢
  exact ⟨hb1.closed u st hu1 hst n hn, hg1 u st hu1 hst n hn⟩

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.LiteralTrie.compile_goto' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms LiteralTrie.compile_goto

-- ===== P20.13t3b: `LiteralTrie.compile` for any `P` with `Leaves P` =====

namespace LiteralTrie
section LTpresG
variable {t : LiteralTrie} {E : StateID} {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {v : Nat}
open Builder (PresBy)

theorem jpClose_G {P : Builder → Builder → Prop} (L : Builder.Leaves P) (E : StateID) (stack : Array Frame)
    (f : Frame) : PresBy P (jpClose E stack f) := by
  unfold jpClose
  split
  · exact Builder.PresBy.pure L.rt _
  · refine Builder.PresBy.bind L.rt (L.addUnion _) (fun start => ?_)
    split
    · exact Builder.PresBy.pure L.rt _
    · exact Builder.PresBy.pure L.rt _

theorem closeChunk_G {P : Builder → Builder → Prop} (L : Builder.Leaves P) (E : StateID)
    (stack : Array Frame) (f : Frame) : PresBy P (closeChunk E stack f) := by
  unfold closeChunk
  split
  · dsimp only
    split
    · exact Builder.PresBy.bind L.rt (L.addRange _) (fun _ => jpClose_G L _ _ _)
    · exact Builder.PresBy.bind L.rt (L.addSparse _) (fun _ => jpClose_G L _ _ _)
  · exact jpClose_G L _ _ _

theorem loopBody_G {P : Builder → Builder → Prop} (L : Builder.Leaves P) (self : LiteralTrie)
    (E : StateID) (u : Unit) (st : LoopSt) : PresBy P (loopBody self E u st) := by
  unfold loopBody
  dsimp only
  split
  · split
    · exact Builder.PresBy.pure L.rt _
    · exact Builder.PresBy.pure L.rt _
  · exact closeChunk_G L _ _ _

/-- `compile_sub_pre` for any relation `P` with `Builder.Leaves P` (P20.13t3b): the conjunct is `P S S1`. The loop of `compile` run from a frame at trie state `v`, with the stack below it left as it is: by
induction on `size - v` and on what is left of the frame, the run (if it succeeds) ends by closing the
frame's union state `start`, which reads the words of `v` (`SemW`), and then either returns it (the
stack was empty) or goes on with the parent frame, whose last transition goes to `start`.
After lean-regex's Loop.introAux (correctness/RegexCorrectness/NFA/Semantics/ProofData/Loop.lean) -/
theorem compile_sub_G {P : Builder → Builder → Prop} (L : Builder.Leaves P) (hwf : t.WF) (s0 : Builder) :
    ∀ (a v : Nat), t.states.size - v = a → ∀ (n : Nat) (stack : Array Frame) (S : Builder) (f : Frame),
      (f.chunks.size - f.chunk) + (f.state.transitions.size - f.pos) = n →
      FrameInv t lm hay hs E S.states v f → BInv s0 E S →
      ∀ (res : LoopSt) (s' : Builder),
        (forIn (m := BuilderM) Lean.Loop.mk ((none, stack, f) : LoopSt) (loopBody t E)) S = .ok (res, s') →
        ∃ (S1 : Builder) (start : StateID), P S S1 ∧ BInv s0 E S1 ∧ Ext S.states S1.states ∧
          SemW lm hay hs E S1.states start (Accepts t v) ∧
          (match stack.back? with
           | none => res.1 = some ⟨start, E⟩ ∧ s' = S1
           | some p => (forIn (m := BuilderM) Lean.Loop.mk
               ((none, stack.pop, p.patchLast start) : LoopSt) (loopBody t E)) S1 = .ok (res, s')) := by
  intro a
  induction a using Nat.strongRecOn with
  | _ a iha =>
  intro v hva n
  induction n using Nat.strongRecOn with
  | _ n ihn =>
  intro stack S f hn hf hb res s' h
  simp only [ForIn.forIn] at h
  rw [Lean.Loop.forIn_eq_of_monadTail, bindOk] at h
  obtain ⟨r1, S2, hbody, hrest⟩ := h
  have hP : P S S2 := loopBody_G L t E () _ S r1 S2 hbody
  obtain ⟨hb1, h0, hadj, hlast⟩ := allChunks_tiles hwf hf.state
  obtain ⟨c, hc⟩ := hf.chunk_get
  have hc2 : f.state.allChunks[f.chunk]? = some c := by rw [← hf.chunks]; exact hc
  have hce := Frame.ce_eq hc
  have hcs := Frame.cs_eq hc
  have hcT := (hb1 _ _ hc2).2
  have hv : v < t.states.size := by
    have := hf.state
    rw [Array.getElem?_eq_some_iff] at this; exact this.1
  unfold loopBody at hbody
  dsimp only at hbody
  by_cases hlt : f.pos < f.ce
  · have hlt' : f.pos < f.chunks[f.chunk]!.2 := hlt
    simp only [hlt', ↓reduceIte] at hbody
    obtain ⟨tr, htr⟩ : ∃ tr, f.state.transitions[f.pos]? = some tr :=
      ⟨_, Array.getElem?_eq_getElem (by omega)⟩
    have hmem : tr ∈ f.state.transitions.toList := mem_of_get? htr
    obtain ⟨hnl1, hnl2⟩ := hwf.next_lt v f.state hf.state tr hmem
    rw [bang_of_get? htr] at hbody
    by_cases hleaf : t.states[tr.next.asUsize]!.isLeaf = true
    · simp only [hleaf, ↓reduceIte] at hbody
      rw [pureOk] at hbody
      obtain ⟨rfl, h2⟩ := hbody
      subst S2
      simp only at hrest
      have hfi := hf.pushEntry hlt htr (semW_leaf hwf hb.e_state hf.state hmem hleaf)
      have hlt_n : (f.chunks.size - f.chunk) + (f.state.transitions.size - (f.pos + 1)) < n := by omega
      exact ihn _ hlt_n stack S _ rfl hfi hb res s' hrest
    · simp only [hleaf, Bool.false_eq_true, ↓reduceIte] at hbody
      rw [pureOk] at hbody
      obtain ⟨rfl, h2⟩ := hbody
      subst S2
      simp only at hrest
      obtain ⟨stc, hstc⟩ : ∃ stc, t.states[tr.next.asUsize]? = some stc :=
        ⟨_, Array.getElem?_eq_getElem hnl2⟩
      rw [bang_of_get? hstc] at hrest
      have hnew := FrameInv.new (lm := lm) (hay := hay) (hs := hs) (E := E) (S := S.states) hwf hstc
      obtain ⟨S1, start, hpre1, hb1, hx1, hsem, hpost⟩ := iha (t.states.size - tr.next.asUsize) (by omega)
        tr.next.asUsize rfl _ _ S (Frame.new stc) rfl hnew hb res s' hrest
      simp only [Array.back?_push, Array.pop_push] at hpost
      unfold Frame.patchLast at hpost
      simp only [modify_push_last] at hpost
      have hfi := (hf.mono hx1).pushEntry hlt htr hsem
      have hlt_n : (f.chunks.size - f.chunk) + (f.state.transitions.size - (f.pos + 1)) < n := by omega
      obtain ⟨S5, start5, hpre5, hb5, hx5, hsem5, hpost5⟩ := ihn _ hlt_n stack S1 _ rfl hfi hb1 res s' hpost
      exact ⟨S5, start5, L.rt.trans hpre1 hpre5, hb5, hx1.trans hx5, hsem5, hpost5⟩
  · have hlt' : ¬ f.pos < f.chunks[f.chunk]!.2 := hlt
    simp only [hlt', ↓reduceIte] at hbody
    have hpos : f.pos = f.ce := by have := hf.pos_le; omega
    obtain ⟨S3, f4, hb3, hx3, hd, hch, hchs, hst, hce4, hjp⟩ := closeChunk_spec hwf hb hf hlt hbody
    rcases jpClose_spec hwf hb3 hd hjp with ⟨hlt2, rfl, h2⟩ | ⟨hnlt, S4, start, hb4, hx4, hsem, hcase⟩
    · subst S2
      simp only at hrest
      have hfi := hd.nextChunk hwf hb3.e_state hlt2
      have hp := hd.nextChunk_pos hwf hlt2
      obtain ⟨S1, start, hpre1, hb1, hx1, hsem, hpost⟩ := ihn _ (by
        show ((f4.nextChunk E).chunks.size - (f4.nextChunk E).chunk) +
          ((f4.nextChunk E).state.transitions.size - (f4.nextChunk E).pos) < n
        show (f4.chunks.size - (f4.chunk + 1)) + (f4.state.transitions.size - (f4.nextChunk E).pos) < n
        rw [hp, hch, hchs, hst, hce4] at *
        omega) stack S3 _ rfl hfi hb3 res s' hrest
      exact ⟨S1, start, L.rt.trans hP hpre1, hb1, hx3.trans hx1, hsem, hpost⟩
    · rcases hbk : stack.back? with _ | p
      · simp only [hbk] at hcase ⊢
        obtain ⟨rfl, h2⟩ := hcase
        subst S2
        simp only at hrest
        rw [pureOk] at hrest
        exact ⟨S4, start, hP, hb4, hx3.trans hx4, hsem, by rw [hrest.1], hrest.2⟩
      · simp only [hbk] at hcase ⊢
        obtain ⟨rfl, h2⟩ := hcase
        subst S2
        simp only at hrest
        exact ⟨S4, start, hP, hb4, hx3.trans hx4, hsem, hrest⟩

/-- `LiteralTrie.compile` of a well formed trie, for any `P` with `Builder.Leaves P` (P20.13t3b): `compile_pre`
with `compile_sub_G`. -/
theorem compile_G {P : Builder → Builder → Prop} (L : Builder.Leaves P) (t : LiteralTrie) (hwf : t.WF) :
    PresBy P t.compile := by
  intro s r s' h
  obtain ⟨E, s1, res, s2, h1, h2, h3⟩ := LiteralTrie.compile_unfold t s s' r h
  have hp1 : P s s1 := L.addEmpty s E s1 h1
  rw [Builder.addEmpty_eq] at h1
  obtain ⟨hs1, hid, hrev1, hlm1⟩ := Builder.addSpec_ok h1
  have hb : LiteralTrie.BInv s E s1 := LiteralTrie.BInv.init hs1 hid hrev1 hlm1
  obtain ⟨st0, hst0⟩ : ∃ st0, t.states[0]? = some st0 := ⟨_, Array.getElem?_eq_getElem hwf.nonempty⟩
  rw [LiteralTrie.bang_of_get? hst0] at h2
  obtain ⟨S1, start, hpre, hb1, hx1, hsem, hpost⟩ := LiteralTrie.compile_sub_G L (lm := {})
    (hay := ByteArray.empty) (hs := 0) hwf s (t.states.size - 0) 0 rfl _ #[] s1 (Frame.new st0) rfl
    (LiteralTrie.FrameInv.new hwf hst0) hb res s2 h2
  simp only [Array.back?_empty] at hpost
  obtain ⟨hr, hs2⟩ := hpost
  obtain ⟨hr1, hs3⟩ := h3 _ hr
  subst hs3
  subst hs2
  exact L.rt.trans hp1 hpre

end LTpresG
end LiteralTrie

end Leangrep.RegexAutomata.Nfa.Thompson
