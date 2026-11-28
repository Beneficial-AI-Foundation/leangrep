import Leangrep.RegexAutomata.Nfa.Thompson.LiteralTrie
import LeangrepProofs.RegexAutomata.Nfa.Thompson.Builder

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

/-- `LiteralTrie.add` (a forward trie): the trie stays well formed and holds the old strings and the new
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

end Leangrep.RegexAutomata.Nfa.Thompson
