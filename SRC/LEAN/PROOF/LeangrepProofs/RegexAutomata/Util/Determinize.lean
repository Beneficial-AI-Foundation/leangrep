import CODE.Leangrep.RegexAutomata.Util.Determinize
import CODE.Leangrep.RegexAutomata.Util.Determinize.State
import PROOF.LeangrepProofs.RegexAutomata.Nfa.Thompson.PikeVM

/-!
# A DFA state as a thread list: the encoding (PLAN.md P20.17)

The lazy DFA's states (`Leangrep/RegexAutomata/Util/Determinize/State.lean`) are bytes: a flag byte,
`lookHave`, `lookNeed`, the match pattern IDs and the NFA state IDs as zig-zag varint deltas. A proof about
the lazy DFA reads them as the list of NFA states they stand for. This module holds that reading:

* `Decoded` and `State.decode`: a state as its NFA states in order, its look-around facts, its flags and its
  patterns (the abstraction of P20.17 item 1);
* the varint lemmas: `writeVaru32` is the list `encV` appended (`writeVaru32_eq`), `readVaru32` reads it back
  (`readVaru32_write`), and the zig-zag form gives the `Int32` back (`readVari32_write`, with `zz`);
* `iterNfaStateIds_addNfaStateIds`: the NFA state IDs a builder adds with `addNfaStateId`, one by one, are
  the ones `iterNfaStateIds` reads, in order (every ID below `StateID.LIMIT`, a builder whose header is closed
  and whose previous ID is `ZERO`: what `StateBuilderMatches.intoNfa` gives).

The tasks P20.17a to P20.17z of PLAN.md add the rest of the lazy DFA's proofs here (the flags, `epsilonClosure`
and `next` of `Util/Determinize.lean`). No file of the port changes.

Structure after lean-regex (`reference/lean-regex`, commit `b268c97`, Apache-2.0):
`correctness/RegexCorrectness/VM/EpsilonClosure/Lemmas.lean` (`UpperInv`, `LowerInvStep`: the invariant of the
closure's stack loop, through P20.15's `ClosureInv`, for `ClosureInvL`). Nothing is copied.
-/
namespace Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexAutomata (StateID PatternID)
open Leangrep.RegexSyntax.Hir (LookSet)

/-! ## The abstraction -/

/-- A DFA state as a proof reads it (PLAN.md P20.17): its NFA states in order (`iterNfaStateIds`), the
look-arounds known (`lookHave`) and needed (`lookNeed`), the two look-behind flags, and, for a match
state, the patterns that match. -/
structure Decoded where
  ids : List StateID
  lookHave : LookSet
  lookNeed : LookSet
  isFromWord : Bool
  isHalfCrlf : Bool
  matchPids : Option (List PatternID)

/-- The decoded form of a state. -/
def State.decode (s : State) : Decoded where
  ids := s.iterNfaStateIds.toList
  lookHave := s.lookHave
  lookNeed := s.lookNeed
  isFromWord := s.isFromWord
  isHalfCrlf := s.isHalfCrlf
  matchPids := s.matchPatternIds.map Array.toList

/-! ## Varints -/
def encV (n : UInt32) : List UInt8 :=
  if h : n ≥ 0x80 then (n.toUInt8 ||| 0x80) :: encV (n >>> 7) else [n.toUInt8]
termination_by n.toNat
decreasing_by
  have : (n >>> 7).toNat = n.toNat / 128 := by
    rw [UInt32.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
  have h2 : 0x80 ≤ n.toNat := by simpa [UInt32.le_iff_toNat_le] using h
  omega

def rdB : List UInt8 → UInt32 → UInt32 → Nat → Option (UInt32 × Nat)
  | [], _, _, _ => none
  | b :: l, n, sh, c =>
    if b < 0x80 then some (n ||| (b.toUInt32 <<< sh), c + 1)
    else rdB l (n ||| ((b.toUInt32 &&& 0x7F) <<< sh)) (sh + 7) (c + 1)


theorem encV_len_pos (n : UInt32) : (encV n).length ≥ 1 := by
  rw [encV]; split <;> simp

theorem or_shl_toNat (acc x sh : UInt32) (hacc : acc.toNat < 2 ^ sh.toNat) (hsh : sh.toNat < 32)
    (hx : x.toNat * 2 ^ sh.toNat < 2 ^ 32) : (acc ||| (x <<< sh)).toNat = acc.toNat + 2 ^ sh.toNat * x.toNat := by
  rw [UInt32.toNat_or, UInt32.toNat_shiftLeft, Nat.mod_eq_of_lt hsh, Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; exact hx),
    Nat.shiftLeft_eq, Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hacc, Nat.shiftLeft_eq]
  rw [Nat.mul_comm, Nat.add_comm]

theorem or128 : ∀ x : Fin 256, (x.val ||| 128) = x.val % 128 + 128 := by decide +kernel

theorem rdB_encV : ∀ (k : Nat) (m acc sh N : UInt32) (tail : List UInt8) (c : Nat), m.toNat = k →
    N.toNat = acc.toNat + 2 ^ sh.toNat * m.toNat → acc.toNat < 2 ^ sh.toNat → sh.toNat < 32 →
    rdB (encV m ++ tail) acc sh c = some (N, c + (encV m).length) := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
  intro m acc sh N tail c hk hN hacc hsh
  have hN32 : N.toNat < 2 ^ 32 := N.toNat_lt
  rw [encV]
  by_cases hm : m ≥ 0x80
  · have hm' : 128 ≤ m.toNat := by simpa [UInt32.le_iff_toNat_le] using hm
    simp only [hm, dite_true, List.cons_append, List.length_cons]
    have hb : (m.toUInt8 ||| 0x80).toNat = m.toNat % 128 + 128 := by
      rw [UInt8.toNat_or, UInt32.toNat_toUInt8]
      have := or128 ⟨m.toNat % 256, by omega⟩
      simp only [] at this
      have h2 : m.toNat % 2 ^ 8 = m.toNat % 256 := rfl
      rw [h2]; show (m.toNat % 256 ||| 128) = _
      rw [this]; omega
    have hnot : ¬ (m.toUInt8 ||| 0x80) < 0x80 := by
      rw [UInt8.lt_iff_toNat_lt, hb]; show ¬ (_ < 128); omega
    have hsh7 : sh.toNat + 7 < 32 := by
      have : 2 ^ (sh.toNat + 7) < 2 ^ 32 := by
        calc 2 ^ (sh.toNat + 7) = 2 ^ sh.toNat * 128 := by rw [Nat.pow_add]
          _ ≤ 2 ^ sh.toNat * m.toNat := Nat.mul_le_mul_left _ hm'
          _ ≤ N.toNat := by omega
          _ < 2 ^ 32 := by omega
      have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp this
      omega
    have hsh7' : (sh + 7).toNat = sh.toNat + 7 := by
      rw [UInt32.toNat_add]; simp; omega
    have hlow : ((m.toUInt8 ||| 0x80).toUInt32 &&& 0x7F).toNat = m.toNat % 128 := by
      rw [UInt32.toNat_and, UInt8.toNat_toUInt32, hb]
      show (m.toNat % 128 + 128) &&& (2 ^ 7 - 1) = _
      rw [Nat.and_two_pow_sub_one_eq_mod]; omega
    have hm7 : (m >>> 7).toNat = m.toNat / 128 := by
      rw [UInt32.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
    have hlt : (m >>> 7).toNat < k := by omega
    have hx : (m.toNat % 128) * 2 ^ sh.toNat < 2 ^ 32 := by
      calc (m.toNat % 128) * 2 ^ sh.toNat ≤ 127 * 2 ^ sh.toNat := Nat.mul_le_mul_right _ (by omega)
        _ < 2 ^ (sh.toNat + 7) := by rw [Nat.pow_add]; omega
        _ ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by omega)
    have hacc' : (acc ||| ((m.toUInt8 ||| 0x80).toUInt32 &&& 0x7F) <<< sh).toNat = acc.toNat + 2 ^ sh.toNat * (m.toNat % 128) := by
      have := or_shl_toNat acc ((m.toUInt8 ||| 0x80).toUInt32 &&& 0x7F) sh hacc hsh (by rw [hlow]; exact hx)
      rw [this, hlow]
    simp only [rdB, hnot, ite_false]
    rw [ih _ hlt (m >>> 7) _ (sh + 7) N tail (c + 1) rfl]
    · simp only [Option.some.injEq, Prod.mk.injEq, true_and]; omega
    · rw [hacc', hsh7', hm7, Nat.pow_add]
      have h1 := Nat.div_add_mod m.toNat 128
      have h3 : 2 ^ sh.toNat * m.toNat = 2 ^ sh.toNat * (m.toNat % 128) + 2 ^ sh.toNat * 2 ^ 7 * (m.toNat / 128) := by
        have h4 : 2 ^ sh.toNat * 2 ^ 7 * (m.toNat / 128) = 2 ^ sh.toNat * (128 * (m.toNat / 128)) := by
          rw [Nat.mul_assoc]
        rw [h4, ← Nat.mul_add, Nat.add_comm]
        rw [h1]
      omega
    · rw [hacc', hsh7', Nat.pow_add]
      have : 2 ^ sh.toNat * (m.toNat % 128) ≤ 2 ^ sh.toNat * 127 := Nat.mul_le_mul_left _ (by omega)
      omega
    · rw [hsh7']; omega
  · have hm' : m.toNat < 128 := by
      have : ¬ (128 ≤ m.toNat) := by simpa [UInt32.le_iff_toNat_le] using hm
      omega
    simp only [hm, dite_false, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
    have hb : m.toUInt8.toNat = m.toNat := by
      rw [UInt32.toNat_toUInt8]; omega
    have hlt : m.toUInt8 < 0x80 := by rw [UInt8.lt_iff_toNat_lt, hb]; show _ < 128; omega
    simp only [rdB, hlt, ite_true]
    have hx : m.toNat * 2 ^ sh.toNat < 2 ^ 32 := by
      have : 2 ^ sh.toNat * m.toNat ≤ N.toNat := by omega
      rw [Nat.mul_comm] at this; omega
    have h1 : m.toUInt8.toUInt32 = m := by
      apply UInt32.toNat_inj.mp; rw [UInt8.toNat_toUInt32, hb]
    rw [h1]
    have := or_shl_toNat acc m sh hacc hsh hx
    have hNe : (acc ||| m <<< sh) = N := by
      apply UInt32.toNat_inj.mp; rw [this, hN]
    rw [hNe]

theorem writeVaru32_step (data : ByteArray) (n : UInt32) :
    writeVaru32 data n = if n ≥ 0x80 then writeVaru32 (data.push (n.toUInt8 ||| 0x80)) (n >>> 7)
      else data.push n.toUInt8 := by
  conv => lhs; unfold writeVaru32
  simp only [ForIn.forIn]
  rw [Lean.Loop.forIn_eq_of_monadTail]
  by_cases h : n ≥ 0x80
  · simp [h]
    rfl
  · simp [h]

theorem writeVaru32_eq : ∀ (k : Nat) (data : ByteArray) (n : UInt32), n.toNat = k →
    (writeVaru32 data n).data = data.data ++ (encV n).toArray := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
  intro data n hk
  rw [writeVaru32_step, encV]
  by_cases hm : n ≥ 0x80
  · have hm' : 128 ≤ n.toNat := by simpa [UInt32.le_iff_toNat_le] using hm
    have hn7 : (n >>> 7).toNat = n.toNat / 128 := by
      rw [UInt32.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
    simp only [hm, ite_true, dite_true]
    rw [ih _ (by omega) _ _ rfl]
    simp
  · simp [hm]

def rdL (data : ByteArray) (off : Nat) : List Nat → UInt32 → UInt32 → Option (UInt32 × Nat)
  | [], _, _ => none
  | i :: l, n, shift =>
    if data[i]! < 0x80 then some (n ||| (data[i]!.toUInt32 <<< shift), i + 1 - off)
    else rdL data off l (n ||| ((data[i]!.toUInt32 &&& 0x7F) <<< shift)) (shift + 7)

theorem readVaru32_eq (data : ByteArray) (off : Nat) :
    readVaru32 data off = (rdL data off (List.range' off (data.size - off)) 0 0).getD (0, 0) := by
  unfold readVaru32
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  have key : ∀ (l : List Nat) (n shift : UInt32),
      (forIn (m := Id) l ((none : Option (UInt32 × Nat)), n, shift) fun (i : Nat) __s =>
        if data[i]! < 128 then
          pure (ForInStep.done (some (__s.snd.fst ||| data[i]!.toUInt32 <<< __s.snd.snd, i + 1 - off), __s.snd.fst, __s.snd.snd))
        else
          pure (ForInStep.yield (none, __s.snd.fst ||| (data[i]!.toUInt32 &&& 127) <<< __s.snd.snd, __s.snd.snd + 7))).fst
        = rdL data off l n shift := by
    intro l
    induction l with
    | nil => intro n shift; rfl
    | cons i l ih =>
      intro n shift
      by_cases h : data[i]! < 128
      · simp [rdL, h]; rfl
      · simp [rdL, h, ih]
  have h2 : (data.size - off + 1 - 1) / 1 = data.size - off := by omega
  rw [h2]
  have := key (List.range' off (data.size - off)) 0 0
  generalize (forIn (m := Id) (List.range' off (data.size - off)) _ _) = r at this ⊢
  rw [← this]
  obtain ⟨a, b, c⟩ := r
  cases a <;> rfl

theorem rdL_eq_rdB (data : ByteArray) (off : Nat) : ∀ (k i : Nat) (n sh : UInt32), off ≤ i →
    rdL data off (List.range' i k) n sh = rdB ((List.range' i k).map fun j => data[j]!) n sh (i - off) := by
  intro k
  induction k with
  | zero => intro i n sh _; rfl
  | succ k ih =>
    intro i n sh hi
    rw [List.range'_succ, List.map_cons, rdL, rdB]
    by_cases h : data[i]! < 0x80
    · simp [h]; omega
    · simp only [h, ite_false]
      rw [ih _ _ _ (by omega)]
      congr 1; omega

theorem range'_map_get (pre rest : ByteArray) :
    (List.range' pre.size rest.size).map (fun j => (pre ++ rest)[j]!) = rest.data.toList := by
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp at h1
    simp only [List.getElem_map, List.getElem_range']
    have h3 : pre.size + 1 * j < (pre ++ rest).size := by simp [ByteArray.size_append]; omega
    rw [getElem!_pos (pre ++ rest) _ h3]
    simp [ByteArray.getElem_append_right]
    rfl


theorem neg_case (x : BitVec 32) (hx : x.msb = true) : ~~~(~~~(x <<< 1) >>> 1) = x := by
  ext i hi
  simp [BitVec.getElem_not, BitVec.getElem_ushiftRight]
  by_cases h : i = 31
  · subst h; simpa [BitVec.msb_eq_getLsbD_last] using hx
  · have : 1 + i < 32 := by omega
    simp [this, BitVec.getLsbD_eq_getElem hi]

theorem pos_case (x : BitVec 32) (hx : x.msb = false) : (x <<< 1) >>> 1 = x := by
  ext i hi
  simp [BitVec.getElem_ushiftRight]
  by_cases h : i = 31
  · subst h; simpa [BitVec.msb_eq_getLsbD_last] using hx
  · have : 1 + i < 32 := by omega
    simp [this, BitVec.getLsbD_eq_getElem hi]

theorem lt_zero_iff (n : Int32) : n < 0 ↔ n.toBitVec.msb = true := by
  rw [BitVec.msb_eq_toInt, Int32.toInt_toBitVec, Int32.lt_iff_toInt_lt, Int32.toInt_zero]; simp

theorem odd_not (u : UInt32) : (~~~(u <<< 1)) &&& 1 = 1 := by
  apply UInt32.toBitVec_inj.mp
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_not, UInt32.toBitVec_shiftLeft, UInt32.toBitVec_ofNat]
  ext i hi
  simp [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_shiftLeft]
  intro h; exact Or.inl h

theorem even_shl (u : UInt32) : (u <<< 1) &&& 1 = 0 := by
  apply UInt32.toBitVec_inj.mp
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_shiftLeft, UInt32.toBitVec_ofNat]
  ext i hi
  simp [BitVec.getElem_and, BitVec.getElem_shiftLeft]
  intro h _; exact h

theorem zz (n : Int32) :
    (if ((if n < 0 then ~~~(n.toUInt32 <<< 1) else n.toUInt32 <<< 1) &&& 1) != 0 then
        ~~~(((if n < 0 then ~~~(n.toUInt32 <<< 1) else n.toUInt32 <<< 1) >>> 1).toInt32)
      else ((if n < 0 then ~~~(n.toUInt32 <<< 1) else n.toUInt32 <<< 1) >>> 1).toInt32) = n := by
  apply Int32.toBitVec_inj.mp
  by_cases h : n < 0
  · have hb := (lt_zero_iff n).mp h
    simp only [h, ite_true, odd_not]
    simp [UInt32.toBitVec_toInt32]
    exact neg_case _ hb
  · have hb : n.toBitVec.msb = false := by
      cases hm : n.toBitVec.msb
      · rfl
      · exact absurd ((lt_zero_iff n).mpr hm) h
    simp only [h, ite_false, even_shl]
    simp [UInt32.toBitVec_toInt32]
    exact pos_case _ hb

theorem readVaru32_write (pre tail : ByteArray) (n : UInt32) :
    readVaru32 (writeVaru32 pre n ++ tail) pre.size = (n, (encV n).length) := by
  have hw : writeVaru32 pre n = pre ++ ⟨(encV n).toArray⟩ := by
    apply ByteArray.ext
    rw [writeVaru32_eq _ pre n rfl]; simp
  rw [hw, readVaru32_eq]
  have hd : pre ++ (⟨(encV n).toArray⟩ : ByteArray) ++ tail = pre ++ ((⟨(encV n).toArray⟩ : ByteArray) ++ tail) := by
    apply ByteArray.ext; simp [Array.append_assoc]
  rw [hd]
  have hsz : (pre ++ ((⟨(encV n).toArray⟩ : ByteArray) ++ tail)).size - pre.size = ((⟨(encV n).toArray⟩ : ByteArray) ++ tail).size := by
    simp [ByteArray.size_append]
  rw [hsz, rdL_eq_rdB _ _ _ _ _ _ (Nat.le_refl _), range'_map_get, Nat.sub_self]
  have : ((⟨(encV n).toArray⟩ : ByteArray) ++ tail).data.toList = encV n ++ tail.data.toList := by
    simp
  rw [this, rdB_encV n.toNat n 0 0 n _ 0 rfl (by simp) (by simp) (by simp)]
  simp

theorem size_writeVaru32 (pre : ByteArray) (n : UInt32) : (writeVaru32 pre n).size = pre.size + (encV n).length := by
  show (writeVaru32 pre n).data.size = _
  rw [writeVaru32_eq _ pre n rfl]; simp

theorem readVari32_write (pre tail : ByteArray) (n : Int32) :
    readVari32 (writeVari32 pre n ++ tail) pre.size = (n, (writeVari32 pre n).size - pre.size) := by
  unfold writeVari32 readVari32
  rw [readVaru32_write, size_writeVaru32]
  simp only [Nat.add_sub_cancel_left]
  have := zz n
  rw [this]


/-- `iterNfaStateIds`'s loop, from any state. -/
def iterFrom (r : ByteArray) (off : Nat) (prev : Int32) (sids : Array StateID) : Array StateID := Id.run do
  let mut sids := sids
  let mut off := off
  let mut prev : Int32 := prev
  while off < r.size do
    let (delta, nr) := readVari32 r off
    if nr == 0 then break
    off := off + nr
    let sid := prev + delta
    prev := sid
    sids := sids.push (StateID.newUnchecked sid.toNatClampNeg)
  return sids


theorem iterFrom_step (r : ByteArray) (off : Nat) (prev : Int32) (sids : Array StateID) :
    iterFrom r off prev sids = if off < r.size then
      (if (readVari32 r off).2 == 0 then sids else
        iterFrom r (off + (readVari32 r off).2) (prev + (readVari32 r off).1)
          (sids.push (StateID.newUnchecked (prev + (readVari32 r off).1).toNatClampNeg)))
      else sids := by
  conv => lhs; unfold iterFrom
  simp only [ForIn.forIn]
  rw [Lean.Loop.forIn_eq_of_monadTail]
  by_cases h : off < r.size
  · simp only [h, ite_true]
    by_cases h2 : (readVari32 r off).2 == 0
    · simp [h2]
    · simp [h2]
      conv => rhs; unfold iterFrom
      simp only [ForIn.forIn, beq_iff_eq]
      rfl
  · simp [h]

theorem asInt_add_sub (p x : StateID) :
    p.asU32.toInt32 + (x.asU32.toInt32 - p.asU32.toInt32) = x.asU32.toInt32 := by
  apply Int32.toBitVec_inj.mp
  simp [Int32.toBitVec_add, Int32.toBitVec_sub]
  rw [BitVec.add_comm, BitVec.sub_add_cancel]

theorem toNatClampNeg_asInt (x : StateID) (h : x.asUsize < StateID.LIMIT) :
    x.asU32.toInt32.toNatClampNeg = x.asUsize := by
  have h1 : x.asUsize < 2 ^ 31 := by
    have : StateID.LIMIT = 2 ^ 31 - 1 := by decide
    omega
  have h2 : x.asU32.toInt32.toInt = (x.asUsize : Int) := by
    rw [← Int32.toInt_toBitVec, UInt32.toBitVec_toInt32, BitVec.toInt_eq_toNat_cond]
    have : x.asU32.toBitVec.toNat = x.asUsize := rfl
    rw [this]
    have : ¬ (2 * x.asUsize ≥ 2 ^ 32) := by omega
    simp [this]
  show x.asU32.toInt32.toInt.toNat = _
  rw [h2]; simp

def encs : StateID → List StateID → ByteArray
  | _, [] => ByteArray.empty
  | prev, x :: xs => writeVari32 ByteArray.empty (x.asU32.toInt32 - prev.asU32.toInt32) ++ encs x xs

theorem writeVari32_eq_append (r : ByteArray) (d : Int32) :
    writeVari32 r d = r ++ writeVari32 ByteArray.empty d := by
  unfold writeVari32
  apply ByteArray.ext
  rw [writeVaru32_eq _ r _ rfl]
  simp only [ByteArray.data_append]
  rw [writeVaru32_eq _ ByteArray.empty _ rfl]
  simp

theorem addNfaStateIds_repr : ∀ (ids : List StateID) (b : StateBuilderNFA),
    (ids.foldl StateBuilderNFA.addNfaStateId b).repr = b.repr ++ encs b.prevNfaStateId ids := by
  intro ids
  induction ids with
  | nil => intro b; simp [encs]
  | cons x xs ih =>
    intro b
    rw [List.foldl_cons, ih]
    simp only [StateBuilderNFA.addNfaStateId, ReprVec.addNfaStateId, encs]
    rw [writeVari32_eq_append, ByteArray.append_assoc]

theorem iterFrom_encs : ∀ (ids : List StateID) (r : ByteArray) (prev : StateID) (sids : Array StateID),
    (∀ x ∈ ids, x.asUsize < StateID.LIMIT) →
    iterFrom (r ++ encs prev ids) r.size prev.asU32.toInt32 sids = sids ++ ids.toArray := by
  intro ids
  induction ids with
  | nil =>
    intro r prev sids _
    rw [iterFrom_step]
    simp [encs]
  | cons x xs ih =>
    intro r prev sids hids
    have hx := hids x (by simp)
    obtain ⟨W, hW⟩ : ∃ W, W = writeVari32 ByteArray.empty (x.asU32.toInt32 - prev.asU32.toInt32) := ⟨_, rfl⟩
    have hdata : r ++ encs prev (x :: xs) = writeVari32 r (x.asU32.toInt32 - prev.asU32.toInt32) ++ encs x xs := by
      rw [writeVari32_eq_append, encs, ← hW]; simp [ByteArray.append_assoc]
    have hrd := readVari32_write r (encs x xs) (x.asU32.toInt32 - prev.asU32.toInt32)
    have hWsize : (writeVari32 r (x.asU32.toInt32 - prev.asU32.toInt32)).size = r.size + W.size := by
      rw [writeVari32_eq_append, ← hW]; simp [ByteArray.size_append]
    have hWpos : 0 < W.size := by
      have h1 : W.size = (encV (if x.asU32.toInt32 - prev.asU32.toInt32 < 0 then
          ~~~((x.asU32.toInt32 - prev.asU32.toInt32).toUInt32 <<< 1)
          else (x.asU32.toInt32 - prev.asU32.toInt32).toUInt32 <<< 1)).length := by
        rw [hW]; unfold writeVari32
        rw [size_writeVaru32]; simp
      have := encV_len_pos (if x.asU32.toInt32 - prev.asU32.toInt32 < 0 then
        ~~~((x.asU32.toInt32 - prev.asU32.toInt32).toUInt32 <<< 1)
        else (x.asU32.toInt32 - prev.asU32.toInt32).toUInt32 <<< 1)
      omega
    rw [hdata, iterFrom_step]
    have hlt : r.size < (writeVari32 r (x.asU32.toInt32 - prev.asU32.toInt32) ++ encs x xs).size := by
      rw [ByteArray.size_append, hWsize]; omega
    simp only [hlt, ite_true]
    rw [hrd]
    simp only [hWsize, Nat.add_sub_cancel_left]
    have hne : ¬ (W.size == 0) = true := by
      intro h; have := beq_iff_eq.mp h; omega
    simp only [hne, ite_false]
    rw [asInt_add_sub, toNatClampNeg_asInt x hx, StateID.newUnchecked_asUsize]
    have := ih (r ++ W) x (sids.push x) (fun y hy => hids y (by simp [hy]))
    have hr : r ++ W ++ encs x xs = writeVari32 r (x.asU32.toInt32 - prev.asU32.toInt32) ++ encs x xs := by
      rw [writeVari32_eq_append, ← hW]
    have hsz : (r ++ W).size = r.size + W.size := by simp [ByteArray.size_append]
    rw [hr, hsz] at this
    rw [this]
    simp


theorem getElem!_append_left' (r t : ByteArray) (i : Nat) (h : i < r.size) : (r ++ t)[i]! = r[i]! := by
  have h2 : i < (r ++ t).size := by simp [ByteArray.size_append]; omega
  rw [getElem!_pos (r ++ t) i h2, getElem!_pos r i h]
  simp [ByteArray.getElem_append_left h]

/-- The header of a builder the NFA state IDs sit behind: the pattern IDs end where the bytes end. -/
def StateBuilderNFA.Closed (b : StateBuilderNFA) : Prop :=
  ReprSlice.patternOffsetEnd b.repr = b.repr.size ∧ 9 ≤ b.repr.size ∧
    (ReprSlice.hasPatternIds b.repr = true → 13 ≤ b.repr.size)

theorem patternOffsetEnd_append (r t : ByteArray) (h9 : 9 ≤ r.size)
    (h13 : ReprSlice.hasPatternIds r = true → 13 ≤ r.size) :
    ReprSlice.patternOffsetEnd (r ++ t) = ReprSlice.patternOffsetEnd r := by
  have h0 : (r ++ t)[0]! = r[0]! := getElem!_append_left' r t 0 (by omega)
  have hp : ReprSlice.hasPatternIds (r ++ t) = ReprSlice.hasPatternIds r := by
    simp only [ReprSlice.hasPatternIds, h0]
  unfold ReprSlice.patternOffsetEnd ReprSlice.encodedPatternLen
  rw [hp]
  by_cases hh : ReprSlice.hasPatternIds r = true
  · have h13' := h13 hh
    have hr : Wire.readU32 (r ++ t) 9 = Wire.readU32 r 9 := by
      simp only [Wire.readU32, getElem!_append_left' r t 9 (by omega), getElem!_append_left' r t 10 (by omega),
        getElem!_append_left' r t 11 (by omega), getElem!_append_left' r t 12 (by omega)]
    rw [hr]
  · simp [hh]

theorem iterNfaStateIds_addNfaStateIds (b : StateBuilderNFA) (ids : List StateID)
    (hb : b.Closed) (hprev : b.prevNfaStateId = StateID.ZERO)
    (hids : ∀ x ∈ ids, x.asUsize < StateID.LIMIT) :
    ReprSlice.iterNfaStateIds (ids.foldl StateBuilderNFA.addNfaStateId b).repr = ids.toArray := by
  obtain ⟨hpo, h9, h13⟩ := hb
  rw [addNfaStateIds_repr, hprev]
  have : ReprSlice.iterNfaStateIds (b.repr ++ encs StateID.ZERO ids) =
      iterFrom (b.repr ++ encs StateID.ZERO ids) (ReprSlice.patternOffsetEnd (b.repr ++ encs StateID.ZERO ids)) 0 #[] := rfl
  rw [this, patternOffsetEnd_append _ _ h9 h13, hpo]
  have h0 : StateID.ZERO.asU32.toInt32 = 0 := rfl
  have := iterFrom_encs ids b.repr StateID.ZERO #[] hids
  rw [h0] at this
  rw [this]; simp

/-- A state built by adding `ids` with `addNfaStateId` decodes to `ids`: the NFA states of a state are the ones put
in, in order. -/
theorem State.decode_ids_addNfaStateIds (b : StateBuilderNFA) (ids : List StateID)
    (hb : b.Closed) (hprev : b.prevNfaStateId = StateID.ZERO)
    (hids : ∀ x ∈ ids, x.asUsize < StateID.LIMIT) :
    (ids.foldl StateBuilderNFA.addNfaStateId b).toState.decode.ids = ids := by
  have h := iterNfaStateIds_addNfaStateIds b ids hb hprev hids
  show (ReprSlice.iterNfaStateIds (ids.foldl StateBuilderNFA.addNfaStateId b).repr).toList = ids
  rw [h]

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.readVari32_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms readVari32_write

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.iterNfaStateIds_addNfaStateIds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms iterNfaStateIds_addNfaStateIds

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.State.decode_ids_addNfaStateIds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms State.decode_ids_addNfaStateIds

/-! ## The interface between the tasks (PLAN.md P20.17, session 309) -/

open Leangrep.RegexAutomata.Nfa.Thompson (NFA)


/-- The unit the lazy DFA reads at position `k`: the byte there, or the end of input past the haystack. -/
def unitAt (hay : ByteArray) (k : Nat) : Alphabet.Unit :=
  if h : k < hay.size then .u8 hay[k] else .eoi 0

/-- `next`'s look-ahead growth (the first half of `Determinize.next`, copied: `rev` is the NFA's):
the look-arounds the state's `lookHave` holds once the unit is known. -/
def lookAfter (nfa : NFA) (state : State) (unit : Alphabet.Unit) : LookSet := Id.run do
  let rev := nfa.isReverse
  let lookm := nfa.lookMatcher
  let mut lookHave := state.lookHave
  if unit.isByte '\r'.toUInt8 then
    if !rev || !state.isHalfCrlf then lookHave := lookHave.insert .endCRLF
  else if unit.isByte '\n'.toUInt8 then
    if rev || !state.isHalfCrlf then lookHave := lookHave.insert .endCRLF
  else if unit.isEoi then
    lookHave := lookHave.insert .end |>.insert .endLF |>.insert .endCRLF
  if unit.isByte lookm.getLineTerminator then
    lookHave := lookHave.insert .endLF
  if state.isHalfCrlf
      && ((rev && !unit.isByte '\r'.toUInt8) || (!rev && !unit.isByte '\n'.toUInt8)) then
    lookHave := lookHave.insert .startCRLF
  if state.isFromWord == unit.isWordByte then
    lookHave := lookHave.insert .wordAsciiNegate |>.insert .wordUnicodeNegate
  else
    lookHave := lookHave.insert .wordAscii |>.insert .wordUnicode
  if !unit.isWordByte then
    lookHave := lookHave.insert .wordEndHalfAscii |>.insert .wordEndHalfUnicode
  if state.isFromWord && !unit.isWordByte then
    lookHave := lookHave.insert .wordEndAscii |>.insert .wordEndUnicode
  else if !state.isFromWord && unit.isWordByte then
    lookHave := lookHave.insert .wordStartAscii |>.insert .wordStartUnicode
  return lookHave

/-- The NFA states `next` holds in `set1` before it steps them (the first half of `Determinize.next`): the
state's own, or, when a look-around it needs became true with the unit, the closure of each of them again, in
order, with the grown `lookHave`. -/
def recomp (nfa : NFA) (state : State) (unit : Alphabet.Unit) : List StateID :=
  let cap := nfa.states.size
  let set1 := state.iterNfaStateIds.foldl (fun s x => (s.insert x).1) (Util.SparseSet.new cap)
  if state.lookNeed.isEmpty then Util.SparseSet.members set1 else
  let lookHave := lookAfter nfa state unit
  if (lookHave.subtract state.lookHave |>.intersect state.lookNeed).isEmpty then Util.SparseSet.members set1
  else Util.SparseSet.members
    (set1.iter.foldl (fun (p : Stack × Util.SparseSet) id => epsilonClosure nfa id lookHave p.1 p.2)
      ({}, Util.SparseSet.new cap)).2


/-- A capture state (the lazy DFA never stores one: `addNfaStates` leaves it out). -/
def _root_.Leangrep.RegexAutomata.Nfa.Thompson.NFA.isCaptureState (nfa : NFA) (q : StateID) : Bool :=
  match nfa.state q with
  | .capture .. => true
  | _ => false

/-- The unanchored prefix's loop state `(?s-u:.)*?`: the second alternative of the unanchored start. -/
def _root_.Leangrep.RegexAutomata.Nfa.Thompson.NFA.prefixState (nfa : NFA) : StateID :=
  match nfa.state nfa.startUnanchored with
  | .binaryUnion _ p => p
  | _ => nfa.startUnanchored

/-- The two states of the unanchored prefix (none when the NFA has one start state for both modes). -/
def _root_.Leangrep.RegexAutomata.Nfa.Thompson.NFA.isPrefixState (nfa : NFA) (q : StateID) : Bool :=
  nfa.startAnchored != nfa.startUnanchored && (q == nfa.startUnanchored || q == nfa.prefixState)

/-- The shape the compiler gives the unanchored start (PLAN.md P20.17c proves it of a compiled NFA): a union
of the anchored start and a state that reads any byte and goes back to the union, which no other state
leads to. -/
def _root_.Leangrep.RegexAutomata.Nfa.Thompson.NFA.PrefixShape (nfa : NFA) : Prop :=
  nfa.startAnchored ≠ nfa.startUnanchored →
    nfa.state nfa.startUnanchored = .binaryUnion nfa.startAnchored nfa.prefixState ∧
    nfa.state nfa.prefixState = .byteRange ⟨0, 255, nfa.startUnanchored⟩ ∧
    nfa.startAnchored ≠ nfa.prefixState ∧ nfa.prefixState ≠ nfa.startUnanchored ∧
    ∀ q, q.asUsize < nfa.states.size → q ≠ nfa.startUnanchored → q ≠ nfa.prefixState →
      ∀ n ∈ (nfa.state q).succs, n ≠ nfa.startUnanchored ∧ n ≠ nfa.prefixState


end Leangrep.RegexAutomata.Util.Determinize
namespace Leangrep.RegexAutomata.Nfa.Thompson
open Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexSyntax.Hir (LookSet)

/-- An epsilon move that skips capture states (the lazy DFA keeps none): to a state that is not a capture,
directly or through a chain of capture states. -/
inductive NFA.NcStep (nfa : NFA) (hay : ByteArray) (hs pos : Nat) : StateID → StateID → Prop
  | direct (x y : StateID) (h : nfa.EpsStep hay hs pos x y) (hy : nfa.isCaptureState y = false) :
      NFA.NcStep nfa hay hs pos x y
  | viaCap (x c y : StateID) (h : nfa.EpsStep hay hs pos x c) (hc : nfa.isCaptureState c = true)
      (t : NFA.NcStep nfa hay hs pos c y) : NFA.NcStep nfa hay hs pos x y

/-- An epsilon step as the lazy DFA's closure takes it: a look state is passed when the DFA's look-arounds
(`lookHave`) hold its assertion, not when the NFA's look matcher says so (`NFA.EpsStep`). -/
def NFA.EpsStepL (nfa : NFA) (lookHave : LookSet) (a b : StateID) : Prop :=
  match nfa.state a with
  | .look l next => lookHave.contains l = true ∧ b = next
  | .union alts => b ∈ alts.toList
  | .binaryUnion x y => b = x ∨ b = y
  | .capture next .. => b = next
  | _ => False

/-- A chain of `EpsStepL` steps from `a` to `c`, none of whose states satisfies `S` (as `NFA.EpsReach`). -/
inductive NFA.EpsReachL (nfa : NFA) (lookHave : LookSet) (S : StateID → Prop) : StateID → StateID → Prop
  | refl (a : StateID) (ha : ¬ S a) : NFA.EpsReachL nfa lookHave S a a
  | step (a b c : StateID) (ha : ¬ S a) (h : nfa.EpsStepL lookHave a b)
      (t : NFA.EpsReachL nfa lookHave S b c) : NFA.EpsReachL nfa lookHave S a c

end Leangrep.RegexAutomata.Nfa.Thompson
namespace Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexAutomata (StateID PatternID)
open Leangrep.RegexSyntax.Hir (LookSet)
open Leangrep.RegexAutomata.Nfa.Thompson (NFA)

/-- `NFA.EpsClosed` up to capture states: a set closed under `NcStep`. -/
def _root_.Leangrep.RegexAutomata.Nfa.Thompson.NFA.EpsClosedNC (nfa : NFA) (hay : ByteArray) (hs pos : Nat)
    (S : List StateID) : Prop :=
  ∀ x ∈ S, ∀ y, nfa.NcStep hay hs pos x y → y ∈ S

/-- `NFA.Covers` for the states a lazy DFA keeps: the ones that are not capture states. -/
def _root_.Leangrep.RegexAutomata.Nfa.Thompson.NFA.CoversNC (nfa : NFA) (input : Input) (anch : Bool)
    (pos bound : Nat) (th : List (StateID × Nat)) (rs : Option Nat) : Prop :=
  ∀ s q, input.start ≤ s → s < bound → (anch = true → s = input.start) → nfa.isCaptureState q = false →
    NFA.Path nfa input.haystack input.haystackStart (nfa.startAnchored, s) (q, pos) →
    nfa.Useful input q pos → (∃ s', (q, s') ∈ th ∧ s' ≤ s) ∨ ∃ r, rs = some r ∧ r ≤ s

/-- A DFA state a builder made: a closed header, then the NFA state IDs `ids` added one by one (below the
NFA's state count, none twice, no capture state), and `lookNeed` the look-arounds of the look states in `ids`. -/
def State.Ok (nfa : NFA) (S : State) : Prop :=
  ∃ (b : StateBuilderNFA) (ids : List StateID), b.Closed ∧ b.prevNfaStateId = StateID.ZERO ∧
    (∀ x ∈ ids, x.asUsize < nfa.states.size) ∧ ids.Nodup ∧ (∀ x ∈ ids, nfa.isCaptureState x = false) ∧
    S = (ids.foldl StateBuilderNFA.addNfaStateId b).toState ∧
    ∀ l, S.lookNeed.contains l = true ↔ ∃ x ∈ ids, ∃ n, nfa.state x = .look l n

/-- What the compiler's NFA says about its look-around states (PLAN.md P20.17c proves it of a compiled NFA): the
summary field `lookSetAny` holds the look of every look state, which the lazy DFA's flag bits are gated by. -/
def _root_.Leangrep.RegexAutomata.Nfa.Thompson.NFA.LookSummary (nfa : NFA) : Prop :=
  ∀ q l n, nfa.state q = .look l n → nfa.lookSetAny.contains l = true

/-- A finished state's look-around facts are right for position `k`: when the state needs some look-around
(`lookNeed` is not empty, else `addNfaStates` has dropped `lookHave`), then for every look-around of the NFA
the state's own facts and what the unit it is about to read adds (`lookAfter`) say what the NFA's look matcher
says at `k`. It holds only where the lazy DFA decides the Unicode word looks right: with ASCII bytes around `k`
(the DFA's quit set holds 0x80 to 0xFF when the NFA has one, so it reads no other), which the statements that
build a state take as a hypothesis (`hq`). -/
def LookOk (nfa : NFA) (input : Input) (k : Nat) (S : State) : Prop :=
  S.lookNeed.isEmpty = false →
  ∀ l, nfa.lookSetAny.contains l = true →
    ((lookAfter nfa S (unitAt input.haystack k)).contains l = true ↔
      nfa.lookMatcher.matches l input.haystack k input.haystackStart = true)

/-- The look-around facts `next` gives a state reached on the byte `b` (the first half of the builder's setup in
`Determinize.next`, copied; the NFA is forward). -/
def behindLook (nfa : NFA) (b : UInt8) : LookSet :=
  let lookSetAny := nfa.lookSetAny
  let rev := nfa.isReverse
  let h := LookSet.empty
  let h := if lookSetAny.containsAnchorLine && b == nfa.lookMatcher.getLineTerminator
    then h.insert .startLF else h
  let h := if lookSetAny.containsAnchorCrlf && ((rev && b == '\r'.toUInt8) || (!rev && b == '\n'.toUInt8))
    then h.insert .startCRLF else h
  if lookSetAny.containsWord && !RegexSyntax.isWordByte b
    then h.insert .wordStartHalfAscii |>.insert .wordStartHalfUnicode else h

/-- A builder of the header of a state: room for the flags and `lookHave`, `lookNeed`, and, when it has pattern
IDs, a count slot and the IDs (every one four bytes). -/
def StateBuilderMatches.Wf (b : StateBuilderMatches) : Prop :=
  9 ≤ b.bytes.size ∧ (ReprSlice.hasPatternIds b.bytes = false → b.bytes.size = 9) ∧
    (ReprSlice.hasPatternIds b.bytes = true → 17 ≤ b.bytes.size ∧ (b.bytes.size - 13) % 4 = 0)

/-- What the lazy DFA keeps about its state `S` at position `k` (about to read `unitAt hay k`), the thread-list
invariant of the PikeVM (`PikeVM.LoopInv`, after the start closure at `k`) on other data: the PikeVM's `curr` is
`recomp nfa S (unitAt hay k)` (without the prefix's states and the capture states), `mat` is the match the search has recorded, ending
before `k`, `rs` its start. -/
structure Rep (nfa : NFA) (input : Input) (anch : Bool) (k : Nat) (S : State) (mat : Option HalfMatch)
    (th : List (StateID × Nat)) (rs : Option Nat) : Prop where
  pos_range : input.start ≤ k ∧ k ≤ input.end
  ok : S.Ok nfa
  ids : (recomp nfa S (unitAt input.haystack k)).filter (fun q => !nfa.isPrefixState q && !nfa.isCaptureState q) =
    th.map (·.1)
  alive : anch = false → mat = none → nfa.prefixState ∈ S.decode.ids
  threads : nfa.Threads input k th
  closed : nfa.EpsClosedNC input.haystack input.haystackStart k (th.map (·.1))
  record : (mat = none ∧ rs = none) ∨
    ∃ r p e, mat = some (HalfMatch.new p e) ∧ rs = some r ∧ nfa.InputMatchH input p r e ∧ e < k ∧ ∀ t ∈ th, t.2 ≤ r
  covers : nfa.CoversNC input anch k (k + 1) th rs
  look : LookOk nfa input k S
  accounted : nfa.Accounted input k rs
  /-- With an unanchored prefix, the prefix's loop state, if `recomp` holds it, is last in the list: it fixes the
  place `ids` removes, so that the thread list `next` makes is sorted by start (PLAN.md P20.17c, A-47, PR-38). -/
  prefix_last : nfa.startAnchored ≠ nfa.startUnanchored → nfa.prefixState ∈ recomp nfa S (unitAt input.haystack k) →
    (recomp nfa S (unitAt input.haystack k)).getLast? = some nfa.prefixState
  /-- After a recorded match, with an unanchored prefix, `recomp` does not hold the prefix's loop state (PLAN.md
  P20.17c, A-48, PR-43): the real DFA never has it there, since a match state breaks `next`'s loop before it. -/
  noprefix : nfa.startAnchored ≠ nfa.startUnanchored → mat.isSome = true →
    nfa.prefixState ∉ recomp nfa S (unitAt input.haystack k)

/-! ## Definitions for the tasks P20.17e to P20.17g: start states, byte classes, the cache (session 310) -/

open Leangrep.RegexAutomata (MatchKind)
open Leangrep.RegexAutomata.Util.Start (Start StartByteMap)
open Leangrep.RegexAutomata.Util (SparseSet SparseSets)

/-- The state `next` reaches from `S` on `u`, with fresh scratch space: what the cache's transitions hold (the
result does not depend on the scratch space, PLAN.md P20.17f `next_scratch`). -/
def succState (nfa : NFA) (kind : MatchKind) (S : State) (u : Alphabet.Unit) : State :=
  (next nfa kind (SparseSets.new nfa.states.size) {} S u StateBuilderEmpty.new).1.toState

/-- Two states that stand for the same thread list under the NFA's look-arounds: the same NFA states, match
flag, patterns and `lookNeed` and, when `lookNeed` is not empty (else `next` never reads them), the same two
flags and the same `lookHave` on the look-arounds the NFA has. Two bytes of one byte class can give two states
that differ only outside this (a custom line terminator and an NFA with CRLF looks only: PLAN.md P20.17f). -/
def State.Equiv (nfa : NFA) (S T : State) : Prop :=
  S.decode.ids = T.decode.ids ∧ S.isMatch = T.isMatch ∧ S.matchPatternIds = T.matchPatternIds ∧
    S.lookNeed = T.lookNeed ∧
    (S.lookNeed.isEmpty = false → S.isFromWord = T.isFromWord ∧ S.isHalfCrlf = T.isHalfCrlf ∧
      ∀ l, nfa.lookSetAny.contains l = true → S.lookHave.contains l = T.lookHave.contains l)

/-- The `Start` configuration of a forward search that begins right after the byte `lb` (`none` at the
haystack's start): what `DFA.startState` picks (`Util.Start.Config.fromInputForward`, `DFA.startMap`). -/
def startOfLB (nfa : NFA) (lb : Option UInt8) : Start :=
  match lb with
  | none => Start.text
  | some b => (StartByteMap.new nfa.lookMatcher).get b

/-- The pure part of `Lazy.cacheStartOne` (copied): the builder of the start state of `nfaStartId` in the
configuration `start`, with the scratch space it leaves. -/
def startBuilder (nfa : NFA) (nfaStartId : StateID) (start : Start) (stack : Stack) (set : SparseSet) :
    StateBuilderNFA × Stack × SparseSet :=
  let builderMatches := setLookbehindFromStart nfa start StateBuilderEmpty.new.intoMatches
  let (stack, set1) := epsilonClosure nfa nfaStartId builderMatches.lookHave stack set.clear
  (addNfaStates nfa set1 builderMatches.intoNfa, stack, set1)

/-- The start state of `nfaStartId` in the configuration `start`, with fresh scratch space: what the cache's
start table holds. -/
def startState0 (nfa : NFA) (nfaStartId : StateID) (start : Start) : State :=
  (startBuilder nfa nfaStartId start {} (SparseSet.new nfa.states.size)).1.toState

/-- Every look-around of a look state the NFA can reach from the unanchored start without consuming a byte
(passing every look) is in the summary field `lookSetPrefixAny` (which `universalStart` reads: when it is
empty, one start state serves every position). The compiler computes the field from the pattern starts
(`NFA.intoNfa`). -/
def _root_.Leangrep.RegexAutomata.Nfa.Thompson.NFA.PrefixLooks (nfa : NFA) : Prop :=
  ∀ q l n, nfa.EpsReachL LookSet.full (fun _ => False) nfa.startUnanchored q → nfa.state q = .look l n →
    nfa.lookSetPrefixAny.contains l = true

/-- What `next` reads of a byte, up to the look-arounds the NFA has: the two bytes move every byte range and
sparse state alike, and agree on the line terminator (when the NFA has an LF look), on `\r` and `\n` (CRLF
look) and on being a word byte (word look). -/
def _root_.Leangrep.RegexAutomata.Nfa.Thompson.NFA.ByteEquiv (nfa : NFA) (a b : UInt8) : Prop :=
  (∀ q : StateID, q.asUsize < nfa.states.size → match nfa.state q with
    | .byteRange t => t.matchesByte a = t.matchesByte b
    | .sparse s => s.matchesByte a = s.matchesByte b
    | _ => True) ∧
  (nfa.lookSetAny.containsAnchorLf = true →
    (a == nfa.lookMatcher.getLineTerminator) = (b == nfa.lookMatcher.getLineTerminator)) ∧
  (nfa.lookSetAny.containsAnchorCrlf = true →
    (a == '\r'.toUInt8) = (b == '\r'.toUInt8) ∧ (a == '\n'.toUInt8) = (b == '\n'.toUInt8)) ∧
  (nfa.lookSetAny.containsWord = true → RegexSyntax.isWordByte a = RegexSyntax.isWordByte b)

/-- What the compiler's byte classes guarantee (PLAN.md P20.17d proves it of a compiled NFA): two bytes of one
class of `nfa.byteClassSet` are `ByteEquiv`. -/
def _root_.Leangrep.RegexAutomata.Nfa.Thompson.NFA.ByteSummary (nfa : NFA) : Prop :=
  ∀ a b, nfa.byteClassSet.byteClasses.get a = nfa.byteClassSet.byteClasses.get b → nfa.ByteEquiv a b

end Leangrep.RegexAutomata.Util.Determinize

/-! ## P20.17a: the encoding (PLAN.md P20.17a, session 311)

The builders keep a closed header (`StateBuilderMatches.Wf`, `StateBuilderNFA.Closed`) and `addNfaStates` makes a
`State.Ok` state. The route: `addNfaStates`'s loop is a fold of `anStep` over the set's members; the fold keeps a
header builder `H'` (closed, `prevNfaStateId = ZERO`, the same bytes as `b` outside `lookHave` and `lookNeed`) and
adds the IDs one by one (`foldl_anStep`); the look-need bits commute with adding IDs (`setLookNeed_foldl_add`). -/
namespace Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexAutomata (StateID PatternID MatchKind)
open Leangrep.RegexSyntax.Hir (LookSet)
open Leangrep.RegexAutomata.Nfa.Thompson (NFA)
open Leangrep.RegexAutomata.Util (SparseSet SparseSets)

theorem writeRepr_eq (s : LookSet) (r : ByteArray) (off : Nat) :
    s.writeRepr r off = (((r.set! off (s.bits >>> 0).toUInt8).set! (off+1) (s.bits >>> 8).toUInt8).set! (off+2) (s.bits >>> 16).toUInt8).set! (off+3) (s.bits >>> 24).toUInt8 := by
  unfold LookSet.writeRepr
  simp [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range']

theorem u32_bytes (x : UInt32) :
    (x >>> 0).toUInt8.toUInt32 ||| ((x >>> 8).toUInt8.toUInt32 <<< 8) |||
      ((x >>> 16).toUInt8.toUInt32 <<< 16) ||| ((x >>> 24).toUInt8.toUInt32 <<< 24) = x := by
  apply UInt32.toBitVec_inj.mp
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt32.toBitVec_shiftRight, UInt8.toBitVec_toUInt32, UInt32.toBitVec_toUInt8]
  generalize x.toBitVec = v
  ext i hi
  simp [BitVec.getElem_or, BitVec.getElem_shiftLeft]
  rw [← BitVec.getLsbD_eq_getElem]
  by_cases h1 : i < 8
  · simp [h1, show i < 16 by omega, show i < 24 by omega]
  by_cases h2 : i < 16
  · have : 8 + (i - 8) = i := by omega
    simp [h1, h2, show i < 24 by omega, show i - 8 < 8 by omega, this]
  by_cases h3 : i < 24
  · have : 16 + (i - 16) = i := by omega
    simp [h1, h2, h3, show ¬ (i - 8 < 8) by omega, show i - 16 < 8 by omega, this]
  · have : 24 + (i - 24) = i := by omega
    simp [h1, h2, h3, show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega, show i - 24 < 8 by omega, this]

theorem u8_or_and (x a c : UInt8) (h : ∀ y : BitVec 8, ((y ||| a.toBitVec) &&& c.toBitVec != 0#8) = (y &&& c.toBitVec != 0#8)) :
    ((x ||| a) &&& c != 0) = (x &&& c != 0) := by
  have e : ∀ u : UInt8, (u != 0) = (u.toBitVec != 0#8) := by intro u; cases u; rfl
  rw [e, e]
  exact h x.toBitVec

example (x : UInt8) : ((x ||| 4) &&& 2 != 0) = (x &&& 2 != 0) :=
  u8_or_and x 4 2 (by decide +kernel)

/-! ## Bytes -/

theorem size_writeRepr (s : LookSet) (r : ByteArray) (off : Nat) : (s.writeRepr r off).size = r.size := by
  rw [writeRepr_eq]; simp [ByteArray.size_set!]

theorem getElem!_writeRepr_out (s : LookSet) (r : ByteArray) (off : Nat) (h : off + 4 ≤ r.size) (i : Nat)
    (hi : i < off ∨ off + 4 ≤ i) : (s.writeRepr r off)[i]! = r[i]! := by
  rw [writeRepr_eq]
  have h0 : off < r.size := by omega
  have h1 : off + 1 < r.size := by omega
  have h2 : off + 2 < r.size := by omega
  have h3 : off + 3 < r.size := by omega
  have n3 : off + 3 ≠ i := by omega
  have n2 : off + 2 ≠ i := by omega
  have n1 : off + 1 ≠ i := by omega
  have n0 : off ≠ i := by omega
  simp [ByteArray.getElem!_set!, ByteArray.size_set!, h0, h1, h2, h3, n0, n1, n2, n3]

theorem readRepr_writeRepr (s : LookSet) (r : ByteArray) (off : Nat) (h : off + 4 ≤ r.size) :
    LookSet.readRepr (s.writeRepr r off) off = s := by
  unfold LookSet.readRepr Wire.readU32
  have h0 : off < r.size := by omega
  have h1 : off + 1 < r.size := by omega
  have h2 : off + 2 < r.size := by omega
  have h3 : off + 3 < r.size := by omega
  have e0 : (s.writeRepr r off)[off]! = (s.bits >>> 0).toUInt8 := by
    rw [writeRepr_eq]; simp [ByteArray.getElem!_set!, ByteArray.size_set!, h0, h1, h2, h3]
  have e1 : (s.writeRepr r off)[off + 1]! = (s.bits >>> 8).toUInt8 := by
    rw [writeRepr_eq]; simp [ByteArray.getElem!_set!, ByteArray.size_set!, h0, h1, h2, h3]
  have e2 : (s.writeRepr r off)[off + 2]! = (s.bits >>> 16).toUInt8 := by
    rw [writeRepr_eq]; simp [ByteArray.getElem!_set!, ByteArray.size_set!, h0, h1, h2, h3]
  have e3 : (s.writeRepr r off)[off + 3]! = (s.bits >>> 24).toUInt8 := by
    rw [writeRepr_eq]; simp [ByteArray.getElem!_set!, ByteArray.size_set!, h0, h1, h2, h3]
  rw [e0, e1, e2, e3]
  cases s
  exact congrArg LookSet.mk (u32_bytes _)

theorem set!_append (r t : ByteArray) (i : Nat) (v : UInt8) (h : i < r.size) :
    (r ++ t).set! i v = r.set! i v ++ t := by
  apply ByteArray.ext
  simp [ByteArray.set!, ByteArray.data_append, Array.set!_eq_setIfInBounds, Array.setIfInBounds_append]
  intro hh; exact absurd h (by omega)

theorem writeRepr_append (s : LookSet) (r t : ByteArray) (off : Nat) (h : off + 4 ≤ r.size) :
    s.writeRepr (r ++ t) off = s.writeRepr r off ++ t := by
  have h0 : off < r.size := by omega
  have h1 : off + 1 < r.size := by omega
  have h2 : off + 2 < r.size := by omega
  have h3 : off + 3 < r.size := by omega
  rw [writeRepr_eq, writeRepr_eq]
  simp [set!_append, ByteArray.size_set!, h0, h1, h2, h3]

theorem readRepr_append (r t : ByteArray) (off : Nat) (h : off + 4 ≤ r.size) :
    LookSet.readRepr (r ++ t) off = LookSet.readRepr r off := by
  unfold LookSet.readRepr Wire.readU32
  rw [getElem!_append_left' r t off (by omega), getElem!_append_left' r t (off + 1) (by omega),
    getElem!_append_left' r t (off + 2) (by omega), getElem!_append_left' r t (off + 3) (by omega)]

theorem getElem!_push_lt (r : ByteArray) (x : UInt8) (i : Nat) (h : i < r.size) : (r.push x)[i]! = r[i]! := by
  rw [ByteArray.getElem!_push]; simp [show i ≠ r.size by omega]

theorem size_writeU32 (r : ByteArray) (n : UInt32) : (writeU32 r n).size = r.size + 4 := by
  simp [writeU32, ByteArray.size_push]

theorem getElem!_writeU32 (r : ByteArray) (n : UInt32) (i : Nat) (h : i < r.size) :
    (writeU32 r n)[i]! = r[i]! := by
  simp only [writeU32]
  rw [getElem!_push_lt _ _ _ (by simp [ByteArray.size_push]; omega), getElem!_push_lt _ _ _ (by simp [ByteArray.size_push]; omega),
    getElem!_push_lt _ _ _ (by simp [ByteArray.size_push]; omega), getElem!_push_lt _ _ _ h]

/-- Two byte strings of one size that agree on the flag byte and on everything from byte 9 on (what builders
keep when they rewrite `lookHave` and `lookNeed`, bytes 1 to 8). -/
def Agree (r1 r2 : ByteArray) : Prop := r1.size = r2.size ∧ ∀ i, (i = 0 ∨ 9 ≤ i) → r1[i]! = r2[i]!

theorem Agree.refl (r : ByteArray) : Agree r r := ⟨rfl, fun _ _ => rfl⟩
theorem Agree.symm {r1 r2 : ByteArray} (h : Agree r1 r2) : Agree r2 r1 := ⟨h.1.symm, fun i hi => (h.2 i hi).symm⟩
theorem Agree.trans {r1 r2 r3 : ByteArray} (h : Agree r1 r2) (h' : Agree r2 r3) : Agree r1 r3 :=
  ⟨h.1.trans h'.1, fun i hi => (h.2 i hi).trans (h'.2 i hi)⟩

theorem Agree.isMatch {r1 r2 : ByteArray} (h : Agree r1 r2) : ReprSlice.isMatch r1 = ReprSlice.isMatch r2 := by
  simp only [ReprSlice.isMatch, h.2 0 (Or.inl rfl)]
theorem Agree.hasPatternIds {r1 r2 : ByteArray} (h : Agree r1 r2) :
    ReprSlice.hasPatternIds r1 = ReprSlice.hasPatternIds r2 := by
  simp only [ReprSlice.hasPatternIds, h.2 0 (Or.inl rfl)]
theorem Agree.isFromWord {r1 r2 : ByteArray} (h : Agree r1 r2) : ReprSlice.isFromWord r1 = ReprSlice.isFromWord r2 := by
  simp only [ReprSlice.isFromWord, h.2 0 (Or.inl rfl)]
theorem Agree.isHalfCrlf {r1 r2 : ByteArray} (h : Agree r1 r2) : ReprSlice.isHalfCrlf r1 = ReprSlice.isHalfCrlf r2 := by
  simp only [ReprSlice.isHalfCrlf, h.2 0 (Or.inl rfl)]
theorem Agree.encodedPatternLen {r1 r2 : ByteArray} (h : Agree r1 r2) :
    ReprSlice.encodedPatternLen r1 = ReprSlice.encodedPatternLen r2 := by
  simp only [ReprSlice.encodedPatternLen, h.hasPatternIds, Wire.readU32, h.2 9 (Or.inr (by omega)),
    h.2 10 (Or.inr (by omega)), h.2 11 (Or.inr (by omega)), h.2 12 (Or.inr (by omega))]
theorem Agree.patternOffsetEnd {r1 r2 : ByteArray} (h : Agree r1 r2) :
    ReprSlice.patternOffsetEnd r1 = ReprSlice.patternOffsetEnd r2 := by
  simp only [ReprSlice.patternOffsetEnd, h.encodedPatternLen]

theorem Closed_congr {b1 b2 : StateBuilderNFA} (h : Agree b1.repr b2.repr) : b1.Closed ↔ b2.Closed := by
  unfold StateBuilderNFA.Closed
  rw [h.patternOffsetEnd, h.hasPatternIds, h.1]

theorem agree_writeRepr (s : LookSet) (r : ByteArray) (off : Nat) (h1 : 1 ≤ off) (h2 : off + 4 ≤ 9)
    (h : 9 ≤ r.size) : Agree (s.writeRepr r off) r :=
  ⟨size_writeRepr s r off, fun i hi => getElem!_writeRepr_out s r off (by omega) i (by omega)⟩

theorem setLookNeed_agree (b : StateBuilderNFA) (f : LookSet → LookSet) (h : 9 ≤ b.repr.size) :
    Agree (b.setLookNeed f).repr b.repr :=
  agree_writeRepr _ _ 5 (by omega) (by omega) h

theorem setLookHave_agree (b : StateBuilderNFA) (f : LookSet → LookSet) (h : 9 ≤ b.repr.size) :
    Agree (b.setLookHave f).repr b.repr :=
  agree_writeRepr _ _ 1 (by omega) (by omega) h

/-! ## The builders keep their headers (the `Wf` theorems) -/

theorem hasPid_writeU32 (r : ByteArray) (n : UInt32) (h : 0 < r.size) :
    ReprSlice.hasPatternIds (writeU32 r n) = ReprSlice.hasPatternIds r := by
  simp only [ReprSlice.hasPatternIds, getElem!_writeU32 r n 0 h]

theorem isMatch_writeU32 (r : ByteArray) (n : UInt32) (h : 0 < r.size) :
    ReprSlice.isMatch (writeU32 r n) = ReprSlice.isMatch r := by
  simp only [ReprSlice.isMatch, getElem!_writeU32 r n 0 h]

theorem getElem!_set!_zero (r : ByteArray) (v : UInt8) (h : 0 < r.size) : (r.set! 0 v)[0]! = v := by
  simp [ByteArray.getElem!_set!, h]

theorem hasPid_set0 (r : ByteArray) (a : UInt8) (h : 0 < r.size)
    (ha : ∀ y : BitVec 8, ((y ||| a.toBitVec) &&& 2#8 != 0#8) = (y &&& 2#8 != 0#8)) :
    ReprSlice.hasPatternIds (r.set! 0 (r[0]! ||| a)) = ReprSlice.hasPatternIds r := by
  simp only [ReprSlice.hasPatternIds, getElem!_set!_zero r _ h]
  exact u8_or_and (r[0]!) a 2 ha

theorem hasPid_setIsMatch (r : ByteArray) (h : 0 < r.size) :
    ReprSlice.hasPatternIds (ReprVec.setIsMatch r) = ReprSlice.hasPatternIds r :=
  hasPid_set0 r 1 h (by decide +kernel)

theorem hasPid_setHasPatternIds (r : ByteArray) (h : 0 < r.size) :
    ReprSlice.hasPatternIds (ReprVec.setHasPatternIds r) = true := by
  simp only [ReprVec.setHasPatternIds, ReprSlice.hasPatternIds, getElem!_set!_zero r _ h]
  have : ∀ y : BitVec 8, ((y ||| 2#8) &&& 2#8 != 0#8) = true := by decide +kernel
  have e : ∀ u : UInt8, (u != 0) = (u.toBitVec != 0#8) := by intro u; cases u; rfl
  rw [e]; exact this _

theorem Wf_congr {b1 b2 : StateBuilderMatches} (hs : b1.bytes.size = b2.bytes.size)
    (hp : ReprSlice.hasPatternIds b1.bytes = ReprSlice.hasPatternIds b2.bytes) (h : b2.Wf) : b1.Wf := by
  unfold StateBuilderMatches.Wf at *; rw [hs, hp]; exact h

theorem StateBuilderEmpty.new_intoMatches_wf : StateBuilderEmpty.new.intoMatches.Wf := by
  unfold StateBuilderMatches.Wf
  decide +kernel

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.StateBuilderEmpty.new_intoMatches_wf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms StateBuilderEmpty.new_intoMatches_wf

theorem StateBuilderMatches.setIsFromWord_wf (b : StateBuilderMatches) (h : b.Wf) : b.setIsFromWord.Wf := by
  have h0 : 0 < b.bytes.size := by have := h.1; omega
  refine Wf_congr ?_ ?_ h
  · simp [StateBuilderMatches.setIsFromWord, ReprVec.setIsFromWord, ByteArray.size_set!]
  · exact hasPid_set0 b.bytes 4 h0 (by decide +kernel)

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.StateBuilderMatches.setIsFromWord_wf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms StateBuilderMatches.setIsFromWord_wf

theorem StateBuilderMatches.setIsHalfCrlf_wf (b : StateBuilderMatches) (h : b.Wf) : b.setIsHalfCrlf.Wf := by
  have h0 : 0 < b.bytes.size := by have := h.1; omega
  refine Wf_congr ?_ ?_ h
  · simp [StateBuilderMatches.setIsHalfCrlf, ReprVec.setIsHalfCrlf, ByteArray.size_set!]
  · exact hasPid_set0 b.bytes 8 h0 (by decide +kernel)

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.StateBuilderMatches.setIsHalfCrlf_wf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms StateBuilderMatches.setIsHalfCrlf_wf

theorem StateBuilderMatches.setLookHave_wf (b : StateBuilderMatches) (f : LookSet → LookSet) (h : b.Wf) :
    (b.setLookHave f).Wf := by
  have ag : Agree (b.setLookHave f).bytes b.bytes := agree_writeRepr _ _ 1 (by omega) (by omega) h.1
  exact Wf_congr ag.1 ag.hasPatternIds h

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.StateBuilderMatches.setLookHave_wf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms StateBuilderMatches.setLookHave_wf

theorem size_setIsMatch (r : ByteArray) : (ReprVec.setIsMatch r).size = r.size := by
  simp [ReprVec.setIsMatch, ByteArray.size_set!]

theorem size_setHasPatternIds (r : ByteArray) : (ReprVec.setHasPatternIds r).size = r.size := by
  simp [ReprVec.setHasPatternIds, ByteArray.size_set!]

theorem StateBuilderMatches.addMatchPatternId_wf (b : StateBuilderMatches) (pid : PatternID) (h : b.Wf) :
    (b.addMatchPatternId pid).Wf := by
  obtain ⟨h9, hf, ht⟩ := h
  have h0 : 0 < b.bytes.size := by omega
  unfold StateBuilderMatches.addMatchPatternId ReprVec.addMatchPatternId
  simp only [Id.run, bind, pure]
  by_cases hp : ReprSlice.hasPatternIds b.bytes = true
  · simp only [hp, Bool.not_true, Bool.false_eq_true, ite_false]
    obtain ⟨h17, hm⟩ := ht hp
    unfold StateBuilderMatches.Wf
    simp only [hasPid_writeU32 _ _ h0, size_writeU32, hp]
    refine ⟨by omega, by simp, fun _ => ⟨by omega, by omega⟩⟩
  · have hp' : ReprSlice.hasPatternIds b.bytes = false := by simpa using hp
    have hs := hf hp'
    simp only [hp', Bool.not_false, ite_true]
    have e1 : (writeU32 b.bytes 0).size = 13 := by rw [size_writeU32]; omega
    have e2 : (ReprVec.setHasPatternIds (writeU32 b.bytes 0)).size = 13 := by rw [size_setHasPatternIds, e1]
    have e3 := hasPid_setHasPatternIds (writeU32 b.bytes 0) (by omega)
    by_cases hz : (pid == PatternID.ZERO) = true
    · simp only [hz, ite_true]
      refine Wf_congr (b2 := b) ?_ ?_ ⟨h9, hf, ht⟩
      · simp [size_setIsMatch]
      · exact hasPid_setIsMatch _ h0
    · simp only [hz, Bool.false_eq_true, ite_false]
      generalize ReprVec.setHasPatternIds (writeU32 b.bytes 0) = B at e2 e3 ⊢
      by_cases hm : ReprSlice.isMatch B = true
      · simp only [hm, ite_true]
        have e4 : ReprSlice.hasPatternIds (writeU32 (writeU32 B 0) pid.asU32) = true := by
          rw [hasPid_writeU32 _ _ (by simp [size_writeU32, e2]), hasPid_writeU32 _ _ (by omega), e3]
        have e5 : (writeU32 (writeU32 B 0) pid.asU32).size = 21 := by simp [size_writeU32, e2]
        unfold StateBuilderMatches.Wf
        simp only [e4, e5]
        refine ⟨by omega, by simp, fun _ => ⟨by omega, by omega⟩⟩
      · simp only [hm, Bool.false_eq_true, ite_false]
        have e4 : ReprSlice.hasPatternIds (writeU32 (ReprVec.setIsMatch B) pid.asU32) = true := by
          rw [hasPid_writeU32 _ _ (by rw [size_setIsMatch]; omega), hasPid_setIsMatch _ (by omega), e3]
        have e5 : (writeU32 (ReprVec.setIsMatch B) pid.asU32).size = 17 := by
          simp [size_writeU32, size_setIsMatch, e2]
        unfold StateBuilderMatches.Wf
        simp only [e4, e5]
        refine ⟨by omega, by simp, fun _ => ⟨by omega, by omega⟩⟩

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.StateBuilderMatches.addMatchPatternId_wf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms StateBuilderMatches.addMatchPatternId_wf

theorem closeMatchPatternIds_eq (r : ByteArray) (hp : ReprSlice.hasPatternIds r = true) :
    ReprVec.closeMatchPatternIds r = (LookSet.mk (((r.size - 13) / 4).toUInt32)).writeRepr r 9 := by
  unfold ReprVec.closeMatchPatternIds
  rw [writeRepr_eq]
  simp [Id.run, hp, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range']
  rfl

theorem StateBuilderMatches.intoNfa_closed (b : StateBuilderMatches) (h : b.Wf)
    (hsize : b.bytes.size < 4294967296) :
    b.intoNfa.Closed ∧ b.intoNfa.prevNfaStateId = StateID.ZERO := by
  refine ⟨?_, rfl⟩
  obtain ⟨h9, hf, ht⟩ := h
  by_cases hp : ReprSlice.hasPatternIds b.bytes = true
  · obtain ⟨h17, hm⟩ := ht hp
    have e : b.intoNfa.repr = (LookSet.mk (((b.bytes.size - 13) / 4).toUInt32)).writeRepr b.bytes 9 :=
      closeMatchPatternIds_eq _ hp
    have hsz : b.intoNfa.repr.size = b.bytes.size := by rw [e, size_writeRepr]
    have hh : ReprSlice.hasPatternIds b.intoNfa.repr = true := by
      rw [e]
      simp only [ReprSlice.hasPatternIds, getElem!_writeRepr_out (LookSet.mk (((b.bytes.size - 13) / 4).toUInt32)) b.bytes 9 (by omega) 0 (Or.inl (by omega))]
      exact hp
    have hr : Wire.readU32 b.intoNfa.repr 9 = ((b.bytes.size - 13) / 4).toUInt32 := by
      have := readRepr_writeRepr (LookSet.mk (((b.bytes.size - 13) / 4).toUInt32)) b.bytes 9 (by omega)
      rw [← e] at this
      exact congrArg LookSet.bits this
    have hn : (Wire.readU32 b.intoNfa.repr 9).toNat = (b.bytes.size - 13) / 4 := by
      rw [hr, UInt32.toNat_ofNat']
      · omega
    refine ⟨?_, by omega, fun _ => by omega⟩
    unfold ReprSlice.patternOffsetEnd ReprSlice.encodedPatternLen
    simp only [hh, Bool.not_true, Bool.false_eq_true, ite_false, hn, hsz]
    have : ((b.bytes.size - 13) / 4 == 0) = false := by simp; omega
    simp only [this, Bool.false_eq_true, ite_false]
    omega
  · have hp' : ReprSlice.hasPatternIds b.bytes = false := by simpa using hp
    have hs := hf hp'
    have e : b.intoNfa.repr = b.bytes := by
      simp [StateBuilderMatches.intoNfa, ReprVec.closeMatchPatternIds, Id.run, hp']
      rfl
    unfold StateBuilderNFA.Closed
    rw [e]
    refine ⟨?_, h9, fun h => by simp [hp'] at h⟩
    simp [ReprSlice.patternOffsetEnd, ReprSlice.encodedPatternLen, hp', hs]

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.StateBuilderMatches.intoNfa_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms StateBuilderMatches.intoNfa_closed

theorem StateBuilderNFA.setLookNeed_closed (b : StateBuilderNFA) (f : LookSet → LookSet) (h : b.Closed) :
    (b.setLookNeed f).Closed ∧ (b.setLookNeed f).prevNfaStateId = b.prevNfaStateId := by
  exact ⟨(Closed_congr (setLookNeed_agree b f h.2.1)).mpr h, rfl⟩

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.StateBuilderNFA.setLookNeed_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms StateBuilderNFA.setLookNeed_closed

theorem StateBuilderNFA.setLookHave_closed (b : StateBuilderNFA) (f : LookSet → LookSet) (h : b.Closed) :
    (b.setLookHave f).Closed ∧ (b.setLookHave f).prevNfaStateId = b.prevNfaStateId := by
  exact ⟨(Closed_congr (setLookHave_agree b f h.2.1)).mpr h, rfl⟩

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.StateBuilderNFA.setLookHave_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms StateBuilderNFA.setLookHave_closed

/-! ## `addNfaStates`: the loop as a fold -/

/-- One turn of `addNfaStates`'s loop. -/
def anStep (nfa : NFA) (b : StateBuilderNFA) (x : StateID) : StateBuilderNFA :=
  match nfa.state x with
  | .byteRange .. | .sparse .. => b.addNfaStateId x
  | .look look _ => (b.addNfaStateId x).setLookNeed (·.insert look)
  | .union .. | .binaryUnion .. => b.addNfaStateId x
  | .capture .. => b
  | .fail => b.addNfaStateId x
  | .match _ => b.addNfaStateId x

theorem forIn_anStep (nfa : NFA) (arr : Array StateID) (b : StateBuilderNFA)
    (F : StateID → StateBuilderNFA → Id (ForInStep StateBuilderNFA))
    (hF : ∀ a s, F a s = ForInStep.yield (anStep nfa s a)) :
    forIn (m := Id) arr b F = arr.toList.foldl (anStep nfa) b := by
  have := Array.forIn_pure_yield_eq_foldl (m := Id) (xs := arr) (fun nfaId s => anStep nfa s nfaId) b
  rw [Array.foldl_toList]
  refine Eq.trans (congrArg (fun f => forIn (m := Id) arr b f) ?_) (this.trans rfl)
  funext a s
  exact hF a s

theorem addNfaStates_eq (nfa : NFA) (set : SparseSet) (b : StateBuilderNFA) :
    addNfaStates nfa set b =
      (let c := set.iter.toList.foldl (anStep nfa) b
       if c.lookNeed.isEmpty then c.setLookHave fun _ => LookSet.empty else c) := by
  unfold addNfaStates
  simp only [Id.run, bind, pure]
  rw [forIn_anStep nfa set.iter b _ (fun a s => by cases h : nfa.state a <;> simp [anStep, h])]

/-! ## The look sets -/

theorem u32_or_and (x a c : UInt32) : (x ||| a) &&& c = (x &&& c) ||| (a &&& c) := by
  apply UInt32.toBitVec_inj.mp
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_or]
  ext i hi
  simp [BitVec.getElem_and, BitVec.getElem_or]
  cases (x.toBitVec[i]) <;> cases a.toBitVec[i] <;> cases c.toBitVec[i] <;> simp

theorem u32_and_or_absorb (u v : UInt32) : u &&& (u ||| v) = u := by
  apply UInt32.toBitVec_inj.mp
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_or]
  ext i hi
  simp [BitVec.getElem_and, BitVec.getElem_or]
  cases (u.toBitVec[i]) <;> cases v.toBitVec[i] <;> simp

theorem u32_or_ne_zero_left (u v : UInt32) (h : u ≠ 0) : (u ||| v) ≠ 0 := by
  intro h0
  apply h
  have := u32_and_or_absorb u v
  rw [h0] at this
  rw [← this]; simp

theorem lookSet_contains_insert (s : LookSet) (k l : RegexSyntax.Hir.Look) :
    (s.insert k).contains l = true ↔ s.contains l = true ∨ k = l := by
  have key : ∀ k l : RegexSyntax.Hir.Look, k ≠ l → k.asRepr &&& l.asRepr = 0 := by
    intro k l h
    cases k <;> cases l <;> first | exact absurd rfl h | decide
  have self_ne : ∀ k : RegexSyntax.Hir.Look, k.asRepr ≠ 0 := by intro k; cases k <;> decide
  unfold LookSet.insert LookSet.contains
  simp only [bne_iff_ne, ne_eq, decide_eq_true_eq, u32_or_and]
  by_cases h : k = l
  · subst h
    simp only [u32_or_and, or_true, iff_true]
    rw [UInt32.and_self, UInt32.or_comm]
    exact u32_or_ne_zero_left _ _ (self_ne k)
  · rw [key k l h]
    simp [h]

/-! ## Rewriting the header commutes with adding IDs -/

theorem readRepr_congr (r1 r2 : ByteArray) (off : Nat) (h : ∀ i, off ≤ i → i < off + 4 → r1[i]! = r2[i]!) :
    LookSet.readRepr r1 off = LookSet.readRepr r2 off := by
  unfold LookSet.readRepr Wire.readU32
  rw [h off (by omega) (by omega), h (off + 1) (by omega) (by omega), h (off + 2) (by omega) (by omega),
    h (off + 3) (by omega) (by omega)]

theorem setLookNeed_addNfaStateId (b : StateBuilderNFA) (f : LookSet → LookSet) (x : StateID) (h : 9 ≤ b.repr.size) :
    (b.addNfaStateId x).setLookNeed f = (b.setLookNeed f).addNfaStateId x := by
  simp only [StateBuilderNFA.setLookNeed, StateBuilderNFA.addNfaStateId, ReprVec.setLookNeed,
    ReprVec.addNfaStateId, ReprSlice.lookNeed]
  rw [writeVari32_eq_append b.repr (x.asU32.toInt32 - b.prevNfaStateId.asU32.toInt32), readRepr_append _ _ 5 (by omega),
    writeRepr_append _ _ _ 5 (by omega),
    writeVari32_eq_append ((f (LookSet.readRepr b.repr 5)).writeRepr b.repr 5) (x.asU32.toInt32 - b.prevNfaStateId.asU32.toInt32)]

theorem setLookHave_addNfaStateId (b : StateBuilderNFA) (f : LookSet → LookSet) (x : StateID) (h : 9 ≤ b.repr.size) :
    (b.addNfaStateId x).setLookHave f = (b.setLookHave f).addNfaStateId x := by
  simp only [StateBuilderNFA.setLookHave, StateBuilderNFA.addNfaStateId, ReprVec.setLookHave,
    ReprVec.addNfaStateId, ReprSlice.lookHave]
  rw [writeVari32_eq_append b.repr (x.asU32.toInt32 - b.prevNfaStateId.asU32.toInt32), readRepr_append _ _ 1 (by omega),
    writeRepr_append _ _ _ 1 (by omega),
    writeVari32_eq_append ((f (LookSet.readRepr b.repr 1)).writeRepr b.repr 1) (x.asU32.toInt32 - b.prevNfaStateId.asU32.toInt32)]

theorem size_addNfaStateId (b : StateBuilderNFA) (x : StateID) : b.repr.size ≤ (b.addNfaStateId x).repr.size := by
  simp only [StateBuilderNFA.addNfaStateId, ReprVec.addNfaStateId]
  rw [writeVari32_eq_append, ByteArray.size_append]
  omega

theorem size_foldl_add (ids : List StateID) : ∀ (b : StateBuilderNFA),
    b.repr.size ≤ (ids.foldl StateBuilderNFA.addNfaStateId b).repr.size := by
  induction ids with
  | nil => intro b; exact Nat.le_refl _
  | cons x xs ih => intro b; exact Nat.le_trans (size_addNfaStateId b x) (ih _)

theorem setLookNeed_foldl_add (f : LookSet → LookSet) (ids : List StateID) : ∀ (b : StateBuilderNFA), 9 ≤ b.repr.size →
    (ids.foldl StateBuilderNFA.addNfaStateId b).setLookNeed f =
      ids.foldl StateBuilderNFA.addNfaStateId (b.setLookNeed f) := by
  induction ids with
  | nil => intro b _; rfl
  | cons x xs ih =>
    intro b h
    rw [List.foldl_cons, List.foldl_cons, ih _ (Nat.le_trans h (size_addNfaStateId b x)),
      setLookNeed_addNfaStateId b f x h]

theorem setLookHave_foldl_add (f : LookSet → LookSet) (ids : List StateID) : ∀ (b : StateBuilderNFA), 9 ≤ b.repr.size →
    (ids.foldl StateBuilderNFA.addNfaStateId b).setLookHave f =
      ids.foldl StateBuilderNFA.addNfaStateId (b.setLookHave f) := by
  induction ids with
  | nil => intro b _; rfl
  | cons x xs ih =>
    intro b h
    rw [List.foldl_cons, List.foldl_cons, ih _ (Nat.le_trans h (size_addNfaStateId b x)),
      setLookHave_addNfaStateId b f x h]

/-! ## Reading the header back -/

theorem lookNeed_setLookNeed (b : StateBuilderNFA) (f : LookSet → LookSet) (h : 9 ≤ b.repr.size) :
    ReprSlice.lookNeed (b.setLookNeed f).repr = f (ReprSlice.lookNeed b.repr) :=
  readRepr_writeRepr _ _ 5 (by omega)

theorem lookHave_setLookHave (b : StateBuilderNFA) (f : LookSet → LookSet) (h : 9 ≤ b.repr.size) :
    ReprSlice.lookHave (b.setLookHave f).repr = f (ReprSlice.lookHave b.repr) :=
  readRepr_writeRepr _ _ 1 (by omega)

theorem lookHave_setLookNeed (b : StateBuilderNFA) (f : LookSet → LookSet) (h : 9 ≤ b.repr.size) :
    ReprSlice.lookHave (b.setLookNeed f).repr = ReprSlice.lookHave b.repr :=
  readRepr_congr _ _ 1 fun i h1 h2 => getElem!_writeRepr_out _ _ 5 (by omega) i (by omega)

theorem lookNeed_setLookHave (b : StateBuilderNFA) (f : LookSet → LookSet) (h : 9 ≤ b.repr.size) :
    ReprSlice.lookNeed (b.setLookHave f).repr = ReprSlice.lookNeed b.repr :=
  readRepr_congr _ _ 5 fun i h1 h2 => getElem!_writeRepr_out _ _ 1 (by omega) i (by omega)

/-! ## The loop's invariant -/

theorem foldl_anStep (nfa : NFA) : ∀ (l : List StateID) (H : StateBuilderNFA) (ids0 : List StateID),
    H.Closed → H.prevNfaStateId = StateID.ZERO →
    ∃ H' : StateBuilderNFA, H'.Closed ∧ H'.prevNfaStateId = StateID.ZERO ∧ Agree H'.repr H.repr ∧
      ReprSlice.lookHave H'.repr = ReprSlice.lookHave H.repr ∧
      (∀ k, (ReprSlice.lookNeed H'.repr).contains k = true ↔
        (ReprSlice.lookNeed H.repr).contains k = true ∨ ∃ x ∈ l, ∃ n, nfa.state x = .look k n) ∧
      l.foldl (anStep nfa) (ids0.foldl StateBuilderNFA.addNfaStateId H) =
        (ids0 ++ l.filter (fun x => nfa.isCaptureState x = false)).foldl StateBuilderNFA.addNfaStateId H' := by
  intro l
  induction l with
  | nil =>
    intro H ids0 hc hp
    exact ⟨H, hc, hp, Agree.refl _, rfl, fun k => by simp, by simp⟩
  | cons x xs ih =>
    intro H ids0 hc hp
    have h9 := hc.2.1
    have gen : nfa.isCaptureState x = false → (∀ k n, nfa.state x ≠ .look k n) →
        anStep nfa (ids0.foldl StateBuilderNFA.addNfaStateId H) x =
          (ids0 ++ [x]).foldl StateBuilderNFA.addNfaStateId H →
        ∃ H' : StateBuilderNFA, H'.Closed ∧ H'.prevNfaStateId = StateID.ZERO ∧ Agree H'.repr H.repr ∧
          ReprSlice.lookHave H'.repr = ReprSlice.lookHave H.repr ∧
          (∀ k, (ReprSlice.lookNeed H'.repr).contains k = true ↔
            (ReprSlice.lookNeed H.repr).contains k = true ∨ ∃ y ∈ x :: xs, ∃ n, nfa.state y = .look k n) ∧
          (x :: xs).foldl (anStep nfa) (ids0.foldl StateBuilderNFA.addNfaStateId H) =
            (ids0 ++ (x :: xs).filter (fun x => nfa.isCaptureState x = false)).foldl
              StateBuilderNFA.addNfaStateId H' := by
      intro hcap hnl hstep
      obtain ⟨H', h1, h2, h3, h4, h5, h6⟩ := ih H (ids0 ++ [x]) hc hp
      refine ⟨H', h1, h2, h3, h4, ?_, ?_⟩
      · intro k; rw [h5]
        simp only [List.mem_cons, exists_eq_or_imp]
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · rintro (h | ⟨n, hn⟩ | h)
          · exact Or.inl h
          · exact absurd hn (hnl k n)
          · exact Or.inr h
      · rw [List.foldl_cons, hstep, h6]
        simp [List.filter_cons, hcap]
    cases hx : nfa.state x with
    | capture nx pid gi sl =>
      have hcap : nfa.isCaptureState x = true := by simp [NFA.isCaptureState, hx]
      obtain ⟨H', h1, h2, h3, h4, h5, h6⟩ := ih H ids0 hc hp
      refine ⟨H', h1, h2, h3, h4, ?_, ?_⟩
      · intro k; rw [h5]; simp [hx]
      · have hstep : anStep nfa (ids0.foldl StateBuilderNFA.addNfaStateId H) x =
            ids0.foldl StateBuilderNFA.addNfaStateId H := by simp [anStep, hx]
        rw [List.foldl_cons, hstep, h6]; simp [List.filter_cons, hcap]
    | look k0 nx =>
      have hcap : nfa.isCaptureState x = false := by simp [NFA.isCaptureState, hx]
      obtain ⟨c1, p1⟩ := StateBuilderNFA.setLookNeed_closed H (·.insert k0) hc
      have ag1 := setLookNeed_agree H (·.insert k0) h9
      obtain ⟨H', h1, h2, h3, h4, h5, h6⟩ := ih (H.setLookNeed (·.insert k0)) (ids0 ++ [x]) c1 (p1.trans hp)
      refine ⟨H', h1, h2, h3.trans ag1, h4.trans (lookHave_setLookNeed H _ h9), ?_, ?_⟩
      · intro k
        rw [h5, lookNeed_setLookNeed H _ h9, lookSet_contains_insert]
        simp only [List.mem_cons, exists_eq_or_imp, hx]
        constructor
        · rintro ((h | h) | h)
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨nx, by rw [h]⟩)
          · exact Or.inr (Or.inr h)
        · rintro (h | ⟨n, hn⟩ | h)
          · exact Or.inl (Or.inl h)
          · cases hn; exact Or.inl (Or.inr rfl)
          · exact Or.inr h
      · have hstep : anStep nfa (ids0.foldl StateBuilderNFA.addNfaStateId H) x =
            (ids0 ++ [x]).foldl StateBuilderNFA.addNfaStateId (H.setLookNeed (·.insert k0)) := by
          simp only [anStep, hx]
          rw [← setLookNeed_foldl_add _ _ _ h9, List.foldl_append]; rfl
        rw [List.foldl_cons, hstep, h6]
        simp [List.filter_cons, hcap]
    | byteRange t => exact gen (by simp [NFA.isCaptureState, hx]) (by simp [hx]) (by simp [anStep, hx, List.foldl_append])
    | sparse t => exact gen (by simp [NFA.isCaptureState, hx]) (by simp [hx]) (by simp [anStep, hx, List.foldl_append])
    | union alts => exact gen (by simp [NFA.isCaptureState, hx]) (by simp [hx]) (by simp [anStep, hx, List.foldl_append])
    | binaryUnion a b => exact gen (by simp [NFA.isCaptureState, hx]) (by simp [hx]) (by simp [anStep, hx, List.foldl_append])
    | fail => exact gen (by simp [NFA.isCaptureState, hx]) (by simp [hx]) (by simp [anStep, hx, List.foldl_append])
    | «match» pid => exact gen (by simp [NFA.isCaptureState, hx]) (by simp [hx]) (by simp [anStep, hx, List.foldl_append])

theorem SparseSet.iter_toList (set : SparseSet) (cap : Nat) (h : set.Wf cap) :
    set.iter.toList = SparseSet.members set := by
  obtain ⟨hd, hs, hl, _⟩ := h
  apply List.ext_getElem
  · simp [Util.SparseSet.iter, SparseSet.members]; omega
  · intro i h1 h2
    simp only [Util.SparseSet.iter, Array.getElem_toList, Array.getElem_extract, SparseSet.members,
      List.getElem_map, List.getElem_range]
    simp only [Util.SparseSet.iter, Array.toList_extract, List.length_take, List.length_drop,
      List.length_map, List.length_range] at h1 h2
    have hi : i < set.dense.size := by simp at h1; omega
    rw [getElem!_pos set.dense i hi]; simp

/-! ## The pattern IDs of a state do not depend on `lookHave` and `lookNeed` -/

/-- `iterMatchPatternIds`'s loop, from any offset. -/
def pidFrom (r : ByteArray) (off : Nat) (pids : Array PatternID) : Array PatternID := Id.run do
  let mut pids := pids
  let mut off := off
  while off < ReprSlice.patternOffsetEnd r do
    pids := pids.push (PatternID.newUnchecked (Wire.readU32 r off).toNat)
    off := off + 4
  return pids

theorem pidFrom_step (r : ByteArray) (off : Nat) (pids : Array PatternID) :
    pidFrom r off pids = if off < ReprSlice.patternOffsetEnd r then
      pidFrom r (off + 4) (pids.push (PatternID.newUnchecked (Wire.readU32 r off).toNat)) else pids := by
  conv => lhs; unfold pidFrom
  simp only [ForIn.forIn]
  rw [Lean.Loop.forIn_eq_of_monadTail]
  by_cases h : off < ReprSlice.patternOffsetEnd r
  · simp only [h, ite_true]
    conv => rhs; unfold pidFrom
    simp only [ForIn.forIn]
    rfl
  · simp [h]

theorem iterMatchPatternIds_eq (r : ByteArray) :
    ReprSlice.iterMatchPatternIds r =
      if !ReprSlice.isMatch r then #[] else if !ReprSlice.hasPatternIds r then #[PatternID.ZERO] else pidFrom r 13 #[] := by
  unfold ReprSlice.iterMatchPatternIds
  by_cases h1 : ReprSlice.isMatch r = true
  · by_cases h2 : ReprSlice.hasPatternIds r = true
    · simp [h1, h2, Id.run, pidFrom]
    · have h2' : ReprSlice.hasPatternIds r = false := by simpa using h2
      simp [h1, h2', Id.run]
      rfl
  · have h1' : ReprSlice.isMatch r = false := by simpa using h1
    simp [h1', Id.run]
    rfl

theorem pidFrom_congr (r1 r2 : ByteArray) (hpoe : ReprSlice.patternOffsetEnd r1 = ReprSlice.patternOffsetEnd r2)
    (hrd : ∀ o, 13 ≤ o → o < ReprSlice.patternOffsetEnd r1 → (o - 13) % 4 = 0 →
      Wire.readU32 r1 o = Wire.readU32 r2 o) :
    ∀ (n off : Nat) (pids : Array PatternID), 13 ≤ off → (off - 13) % 4 = 0 →
      ReprSlice.patternOffsetEnd r1 - off ≤ n → pidFrom r1 off pids = pidFrom r2 off pids := by
  intro n
  induction n with
  | zero =>
    intro off pids _ _ hn
    rw [pidFrom_step, pidFrom_step r2, ← hpoe]
    have : ¬ off < ReprSlice.patternOffsetEnd r1 := by omega
    simp [this]
  | succ n ih =>
    intro off pids h13 hm hn
    rw [pidFrom_step, pidFrom_step r2, ← hpoe]
    by_cases h : off < ReprSlice.patternOffsetEnd r1
    · simp only [h, ite_true]
      rw [← hrd off h13 h hm]
      exact ih _ _ (by omega) (by omega) (by omega)
    · simp [h]

theorem iterMatchPatternIds_congr (r1 r2 : ByteArray) (h0 : r1[0]! = r2[0]!)
    (hpoe : ReprSlice.patternOffsetEnd r1 = ReprSlice.patternOffsetEnd r2)
    (hrd : ∀ o, 13 ≤ o → o < ReprSlice.patternOffsetEnd r1 → (o - 13) % 4 = 0 →
      Wire.readU32 r1 o = Wire.readU32 r2 o) :
    ReprSlice.iterMatchPatternIds r1 = ReprSlice.iterMatchPatternIds r2 := by
  have e1 : ReprSlice.isMatch r1 = ReprSlice.isMatch r2 := by simp only [ReprSlice.isMatch, h0]
  have e2 : ReprSlice.hasPatternIds r1 = ReprSlice.hasPatternIds r2 := by simp only [ReprSlice.hasPatternIds, h0]
  rw [iterMatchPatternIds_eq, iterMatchPatternIds_eq, e1, e2,
    pidFrom_congr r1 r2 hpoe hrd _ 13 #[] (by omega) (by omega) (Nat.le_refl _)]

/-! ## `addNfaStates` -/

theorem lookNeed_foldl_add (ids : List StateID) (H : StateBuilderNFA) (h : 9 ≤ H.repr.size) :
    ReprSlice.lookNeed (ids.foldl StateBuilderNFA.addNfaStateId H).repr = ReprSlice.lookNeed H.repr := by
  rw [addNfaStateIds_repr]
  exact readRepr_append _ _ 5 (by omega)

theorem lookHave_foldl_add (ids : List StateID) (H : StateBuilderNFA) (h : 9 ≤ H.repr.size) :
    ReprSlice.lookHave (ids.foldl StateBuilderNFA.addNfaStateId H).repr = ReprSlice.lookHave H.repr := by
  rw [addNfaStateIds_repr]
  exact readRepr_append _ _ 1 (by omega)

theorem byte0_foldl_add (ids : List StateID) (H : StateBuilderNFA) (h : 9 ≤ H.repr.size) :
    (ids.foldl StateBuilderNFA.addNfaStateId H).repr[0]! = H.repr[0]! := by
  rw [addNfaStateIds_repr]
  exact getElem!_append_left' _ _ 0 (by omega)

theorem iterMatchPatternIds_foldl_add (ids : List StateID) (H : StateBuilderNFA) (b : ByteArray)
    (hc : H.Closed) (hag : Agree H.repr b) :
    ReprSlice.iterMatchPatternIds (ids.foldl StateBuilderNFA.addNfaStateId H).repr =
      ReprSlice.iterMatchPatternIds b := by
  obtain ⟨hpo, h9, h13⟩ := hc
  have hrep := addNfaStateIds_repr ids H
  apply iterMatchPatternIds_congr
  · rw [hrep, getElem!_append_left' _ _ 0 (by omega)]; exact hag.2 0 (Or.inl rfl)
  · rw [hrep, patternOffsetEnd_append _ _ h9 h13]; exact hag.patternOffsetEnd
  · intro o ho13 hlt hm
    rw [hrep, patternOffsetEnd_append _ _ h9 h13, hpo] at hlt
    have hpe : ReprSlice.patternOffsetEnd H.repr = ReprSlice.encodedPatternLen H.repr * 4 + 13 := by
      unfold ReprSlice.patternOffsetEnd at hpo ⊢
      by_cases he : ReprSlice.encodedPatternLen H.repr == 0
      · simp only [he, ite_true] at hpo; omega
      · simp only [he, Bool.false_eq_true, ite_false]
    unfold Wire.readU32
    rw [hrep]
    have e0 := getElem!_append_left' H.repr (encs H.prevNfaStateId ids) o (by omega)
    have e1 := getElem!_append_left' H.repr (encs H.prevNfaStateId ids) (o + 1) (by omega)
    have e2 := getElem!_append_left' H.repr (encs H.prevNfaStateId ids) (o + 2) (by omega)
    have e3 := getElem!_append_left' H.repr (encs H.prevNfaStateId ids) (o + 3) (by omega)
    rw [e0, e1, e2, e3, hag.2 o (Or.inr (by omega)), hag.2 (o + 1) (Or.inr (by omega)),
      hag.2 (o + 2) (Or.inr (by omega)), hag.2 (o + 3) (Or.inr (by omega))]

/-- primary-spec (regex-automata): `addNfaStates` gives a well-formed state whose NFA states are the set's non-capture
states and whose flags and match IDs are the builder's. -/
theorem addNfaStates_spec (nfa : NFA) (set : SparseSet) (b : StateBuilderNFA)
    (hsz : nfa.states.size ≤ StateID.LIMIT) (hset : set.Wf nfa.states.size)
    (hb : b.Closed) (hprev : b.prevNfaStateId = StateID.ZERO) (hneed : b.lookNeed = LookSet.empty) :
    (addNfaStates nfa set b).toState.Ok nfa ∧
    (addNfaStates nfa set b).toState.decode.ids =
      (SparseSet.members set).filter (fun q => nfa.isCaptureState q = false) ∧
    (addNfaStates nfa set b).toState.isMatch = ReprSlice.isMatch b.repr ∧
    (addNfaStates nfa set b).toState.isFromWord = ReprSlice.isFromWord b.repr ∧
    (addNfaStates nfa set b).toState.isHalfCrlf = ReprSlice.isHalfCrlf b.repr ∧
    (addNfaStates nfa set b).toState.matchPatternIds = b.toState.matchPatternIds ∧
    (addNfaStates nfa set b).toState.lookHave =
      (if (addNfaStates nfa set b).toState.lookNeed.isEmpty then LookSet.empty else b.toState.lookHave) := by
  have hlist : set.iter.toList = SparseSet.members set := SparseSet.iter_toList set _ hset
  obtain ⟨H', h1, h2, h3, h4, h5, h6⟩ := foldl_anStep nfa (SparseSet.members set) b [] hb hprev
  generalize hids : (SparseSet.members set).filter (fun q => nfa.isCaptureState q = false) = ids at h6 ⊢
  have hC : set.iter.toList.foldl (anStep nfa) b = ids.foldl StateBuilderNFA.addNfaStateId H' := by
    rw [hlist]; simpa using h6
  have h9' : 9 ≤ H'.repr.size := h1.2.1
  obtain ⟨H'', hfin, hc'', hp'', hag'', hlH, hlN⟩ : ∃ H'' : StateBuilderNFA,
      addNfaStates nfa set b = ids.foldl StateBuilderNFA.addNfaStateId H'' ∧ H''.Closed ∧
      H''.prevNfaStateId = StateID.ZERO ∧ Agree H''.repr b.repr ∧
      ReprSlice.lookHave H''.repr =
        (if (ReprSlice.lookNeed H'.repr).isEmpty then LookSet.empty else ReprSlice.lookHave b.repr) ∧
      ReprSlice.lookNeed H''.repr = ReprSlice.lookNeed H'.repr := by
    rw [addNfaStates_eq]
    simp only [hC]
    have hne : (ids.foldl StateBuilderNFA.addNfaStateId H').lookNeed = ReprSlice.lookNeed H'.repr :=
      lookNeed_foldl_add ids H' h9'
    rw [hne]
    by_cases he : (ReprSlice.lookNeed H'.repr).isEmpty = true
    · refine ⟨H'.setLookHave fun _ => LookSet.empty, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [he, ite_true]; exact setLookHave_foldl_add _ ids H' h9'
      · exact (StateBuilderNFA.setLookHave_closed H' _ h1).1
      · exact (StateBuilderNFA.setLookHave_closed H' _ h1).2.trans h2
      · exact (setLookHave_agree H' _ h9').trans h3
      · simp only [he, ite_true]; exact lookHave_setLookHave H' _ h9'
      · exact lookNeed_setLookHave H' _ h9'
    · refine ⟨H', ?_, h1, h2, h3, ?_, rfl⟩
      · simp only [he, Bool.false_eq_true, ite_false]
      · simp only [he, Bool.false_eq_true, ite_false]; exact h4
  have hlt : ∀ x ∈ ids, x.asUsize < StateID.LIMIT := by
    intro x hx
    rw [← hids] at hx
    exact Nat.lt_of_lt_of_le (hset.lt (List.mem_filter.mp hx).1) hsz
  have h9'' : 9 ≤ H''.repr.size := hc''.2.1
  have hN : (ids.foldl StateBuilderNFA.addNfaStateId H'').toState.lookNeed = ReprSlice.lookNeed H'.repr := by
    show ReprSlice.lookNeed (ids.foldl StateBuilderNFA.addNfaStateId H'').repr = _
    rw [lookNeed_foldl_add ids H'' h9'', hlN]
  rw [hfin]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨H'', ids, hc'', hp'', ?_, ?_, ?_, rfl, ?_⟩
    · intro x hx; rw [← hids] at hx; exact hset.lt (List.mem_filter.mp hx).1
    · rw [← hids]; exact hset.nodup.filter _
    · intro x hx; rw [← hids] at hx; simpa using (List.mem_filter.mp hx).2
    · intro l
      rw [hN, h5]
      have hb0 : (ReprSlice.lookNeed b.repr).contains l = false := by
        have : ReprSlice.lookNeed b.repr = LookSet.empty := hneed
        rw [this]; simp [LookSet.empty, LookSet.contains]
      simp only [hb0, Bool.false_eq_true, false_or]
      constructor
      · rintro ⟨x, hx, n, hn⟩
        refine ⟨x, ?_, n, hn⟩
        rw [← hids]
        exact List.mem_filter.mpr ⟨hx, by simp [NFA.isCaptureState, hn]⟩
      · rintro ⟨x, hx, n, hn⟩
        rw [← hids] at hx
        exact ⟨x, (List.mem_filter.mp hx).1, n, hn⟩
  · exact State.decode_ids_addNfaStateIds H'' ids hc'' hp'' hlt
  · show ReprSlice.isMatch (ids.foldl StateBuilderNFA.addNfaStateId H'').repr = _
    simp only [ReprSlice.isMatch, byte0_foldl_add ids H'' h9'', hag''.2 0 (Or.inl rfl)]
  · show ReprSlice.isFromWord (ids.foldl StateBuilderNFA.addNfaStateId H'').repr = _
    simp only [ReprSlice.isFromWord, byte0_foldl_add ids H'' h9'', hag''.2 0 (Or.inl rfl)]
  · show ReprSlice.isHalfCrlf (ids.foldl StateBuilderNFA.addNfaStateId H'').repr = _
    simp only [ReprSlice.isHalfCrlf, byte0_foldl_add ids H'' h9'', hag''.2 0 (Or.inl rfl)]
  · show ReprSlice.matchPatternIds (ids.foldl StateBuilderNFA.addNfaStateId H'').repr = ReprSlice.matchPatternIds b.repr
    have e0 : (ids.foldl StateBuilderNFA.addNfaStateId H'').repr[0]! = b.repr[0]! := by
      rw [byte0_foldl_add ids H'' h9'']; exact hag''.2 0 (Or.inl rfl)
    simp only [ReprSlice.matchPatternIds, ReprSlice.isMatch, e0,
      iterMatchPatternIds_foldl_add ids H'' b.repr hc'' hag'']
    rfl
  · rw [hN]
    show ReprSlice.lookHave (ids.foldl StateBuilderNFA.addNfaStateId H'').repr = _
    rw [lookHave_foldl_add ids H'' h9'', hlH]
    rfl

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.addNfaStates_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms addNfaStates_spec

end Leangrep.RegexAutomata.Util.Determinize

/-! ## P20.17b1: the look-around flags (PLAN.md P20.17b, session 312)

`look_step`: the state `next` builds on the byte `hay[k]` has the look-around facts the look matcher says at
`k + 1` (`LookOk`), given the flag bits `next` sets (`next_flags`, P20.17b2). A finite fact about the two bytes
around `k + 1`; the Unicode word looks take `hq` (ASCII bytes there). `foldl_anStep_flags`: the `addNfaStates` fold
keeps byte 0 and `lookHave`, and `lookNeed` gains the looks of its look states, with only `9 ≤ size` (no `Closed`:
`next_flags` has no hypothesis on the size of the builder). -/
namespace Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexAutomata (StateID PatternID MatchKind)
open Leangrep.RegexSyntax.Hir (LookSet)
open Leangrep.RegexAutomata.Nfa.Thompson (NFA)
open Leangrep.RegexAutomata.Util (SparseSet SparseSets)
open Leangrep.RegexAutomata.Util.Look (LookMatcher)

theorem contains_insert_dec (s : LookSet) (k l : RegexSyntax.Hir.Look) :
    (s.insert k).contains l = (s.contains l || decide (k = l)) := by
  have := lookSet_contains_insert s k l
  cases h1 : (s.insert k).contains l <;> cases h2 : s.contains l <;> simp_all

theorem contains_ite_id (c : Prop) [Decidable c] (a b : Id LookSet) (l : RegexSyntax.Hir.Look) :
    LookSet.contains (@ite (Id LookSet) c _ a b) l = if c then LookSet.contains a l else LookSet.contains b l := by
  split <;> rfl

theorem contains_ite_ls (c : Prop) [Decidable c] (a b : LookSet) (l : RegexSyntax.Hir.Look) :
    LookSet.contains (@ite LookSet c _ a b) l = if c then LookSet.contains a l else LookSet.contains b l := by
  split <;> rfl

theorem contains_empty (l : RegexSyntax.Hir.Look) : LookSet.empty.contains l = false := by
  cases l <;> decide

theorem before_k1 (hay : ByteArray) (start k : Nat) (h2 : start ≤ k) (h3 : k < hay.size)
    (h4 : hay[k] < 0x80) :
    Util.Look.IsWordChar.before hay (k + 1) start = if RegexSyntax.isWordByte hay[k] then 1 else 0 := by
  unfold Util.Look.IsWordChar.before
  have : (k + 1 == start) = false := by simp; omega
  have e : hay[k]! = hay[k] := by simp [getElem!_pos, h3]
  simp [this, h3, e, h4, Nat.lt_succ_of_le h2]
  omega

theorem after_k1 (hay : ByteArray) (k : Nat) (h : k + 1 < hay.size) (h4 : hay[k + 1] < 0x80) :
    Util.Look.IsWordChar.after hay (k + 1) = if RegexSyntax.isWordByte hay[k + 1] then 1 else 0 := by
  unfold Util.Look.IsWordChar.after
  simp [h, h4]

theorem after_end (hay : ByteArray) (pos : Nat) (h : ¬ pos < hay.size) :
    Util.Look.IsWordChar.after hay pos = 0 := by
  unfold Util.Look.IsWordChar.after
  simp [h]

theorem byte0_setLookNeed (b : StateBuilderNFA) (f : LookSet → LookSet) (h : 9 ≤ b.repr.size) :
    (b.setLookNeed f).repr[0]! = b.repr[0]! :=
  getElem!_writeRepr_out _ _ 5 (by omega) 0 (Or.inl (by omega))

theorem size_setLookNeed (b : StateBuilderNFA) (f : LookSet → LookSet) :
    (b.setLookNeed f).repr.size = b.repr.size := by
  simp only [StateBuilderNFA.setLookNeed, ReprVec.setLookNeed]; exact size_writeRepr _ _ _

theorem foldl_anStep_flags (nfa : NFA) : ∀ (l : List StateID) (H : StateBuilderNFA), 9 ≤ H.repr.size →
    9 ≤ (l.foldl (anStep nfa) H).repr.size ∧ (l.foldl (anStep nfa) H).repr[0]! = H.repr[0]! ∧
    ReprSlice.lookHave (l.foldl (anStep nfa) H).repr = ReprSlice.lookHave H.repr ∧
    ∀ k, (ReprSlice.lookNeed (l.foldl (anStep nfa) H).repr).contains k = true ↔
      (ReprSlice.lookNeed H.repr).contains k = true ∨ ∃ x ∈ l, ∃ n, nfa.state x = .look k n := by
  intro l
  induction l with
  | nil => intro H h; exact ⟨h, rfl, rfl, fun k => by simp⟩
  | cons x xs ih =>
    intro H h
    have hadd : ∀ H1 : StateBuilderNFA, 9 ≤ H.repr.size → H1 = H.addNfaStateId x →
        9 ≤ H1.repr.size ∧ H1.repr[0]! = H.repr[0]! ∧ ReprSlice.lookHave H1.repr = ReprSlice.lookHave H.repr ∧
        ReprSlice.lookNeed H1.repr = ReprSlice.lookNeed H.repr := by
      intro H1 h hH1
      subst hH1
      have := byte0_foldl_add [x] H h
      have h2 := lookHave_foldl_add [x] H h
      have h3 := lookNeed_foldl_add [x] H h
      simp only [List.foldl_cons, List.foldl_nil] at this h2 h3
      exact ⟨Nat.le_trans h (size_addNfaStateId H x), this, h2, h3⟩
    simp only [List.foldl_cons]
    cases hx : nfa.state x with
    | capture nx pid gi sl =>
      have e : anStep nfa H x = H := by simp [anStep, hx]
      rw [e]
      obtain ⟨a, b, c, d⟩ := ih H h
      exact ⟨a, b, c, fun k => by rw [d k]; simp [hx]⟩
    | look k0 nx =>
      have e : anStep nfa H x = (H.addNfaStateId x).setLookNeed (·.insert k0) := by simp [anStep, hx]
      rw [e]
      obtain ⟨h1, h2, h3, h4⟩ := hadd _ h rfl
      obtain ⟨a, b, c, d⟩ := ih ((H.addNfaStateId x).setLookNeed (·.insert k0)) (by rw [size_setLookNeed]; exact h1)
      refine ⟨a, b.trans ((byte0_setLookNeed _ _ h1).trans h2), c.trans ((lookHave_setLookNeed _ _ h1).trans h3), fun k => ?_⟩
      rw [d k, lookNeed_setLookNeed _ _ h1, lookSet_contains_insert, h4]
      simp only [List.mem_cons, exists_eq_or_imp, hx]
      constructor
      · rintro ((h | h) | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨nx, by rw [h]⟩)
        · exact Or.inr (Or.inr h)
      · rintro (h | ⟨n, hn⟩ | h)
        · exact Or.inl (Or.inl h)
        · cases hn; exact Or.inl (Or.inr rfl)
        · exact Or.inr h
    | byteRange t | sparse t | union alts | binaryUnion a b | fail | «match» pid =>
      all_goals
        have e : anStep nfa H x = H.addNfaStateId x := by simp [anStep, hx]
        rw [e]
        obtain ⟨h1, h2, h3, h4⟩ := hadd _ h rfl
        obtain ⟨a, b, c, d⟩ := ih (H.addNfaStateId x) h1
        refine ⟨a, b.trans h2, c.trans h3, fun k => ?_⟩
        rw [d k, h4]
        simp only [List.mem_cons, exists_eq_or_imp, hx]
        simp

theorem look_step (nfa : NFA) (input : Input) (k : Nat) (B : State) (hsum : nfa.LookSummary)
    (hrev : nfa.reverse = false) (hhs : input.haystackStart ≤ k) (hk : k < input.haystack.size)
    (hq : nfa.lookSetAny.containsWordUnicode = true →
      input.haystack[k]! < 0x80 ∧ (k + 1 < input.haystack.size → input.haystack[k + 1]! < 0x80))
    (hflags : B.lookNeed.isEmpty = false →
      B.isFromWord = (nfa.lookSetAny.containsWord && RegexSyntax.isWordByte input.haystack[k]!) ∧
        B.isHalfCrlf = (nfa.lookSetAny.containsAnchorCrlf && input.haystack[k]! == '\r'.toUInt8) ∧
        B.lookHave = behindLook nfa input.haystack[k]!) :
    LookOk nfa input (k + 1) B := by
  intro hne l hl
  obtain ⟨hFW, hHC, hLH⟩ := hflags hne
  unfold lookAfter
  simp only [Id.run, pure, NFA.isReverse, hrev, hLH, hFW, hHC, behindLook, contains_ite_id, contains_ite_ls, contains_insert_dec, contains_empty]
  have hst : input.haystackStart < k + 1 := by omega
  unfold LookMatcher.«matches»
  have hb0 : input.haystack[k]! = input.haystack[k] := by simp [getElem!_pos, hk]
  rw [hb0] at hq hFW hHC hLH ⊢
  have hcl : (l = .startLF ∨ l = .endLF ∨ l = .startCRLF ∨ l = .endCRLF) →
      nfa.lookSetAny.containsAnchorLine = true := by
    intro h; rcases h with rfl | rfl | rfl | rfl <;> simp [LookSet.containsAnchorLine, hl]
  have hcc : (l = .startCRLF ∨ l = .endCRLF) → nfa.lookSetAny.containsAnchorCrlf = true := by
    intro h; rcases h with rfl | rfl <;> simp [LookSet.containsAnchorCrlf, hl]
  have hcu : (l = .wordUnicode ∨ l = .wordUnicodeNegate ∨ l = .wordStartUnicode ∨ l = .wordEndUnicode ∨
      l = .wordStartHalfUnicode ∨ l = .wordEndHalfUnicode) → nfa.lookSetAny.containsWordUnicode = true := by
    intro h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [LookSet.containsWordUnicode, hl]
  have hcw : (l = .wordAscii ∨ l = .wordAsciiNegate ∨ l = .wordStartAscii ∨ l = .wordEndAscii ∨
      l = .wordStartHalfAscii ∨ l = .wordEndHalfAscii ∨ l = .wordUnicode ∨ l = .wordUnicodeNegate ∨ l = .wordStartUnicode ∨ l = .wordEndUnicode ∨
      l = .wordStartHalfUnicode ∨ l = .wordEndHalfUnicode) → nfa.lookSetAny.containsWord = true := by
    intro h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [LookSet.containsWord, LookSet.containsWordAscii, LookSet.containsWordUnicode, hl]
  clear hl hLH hFW hHC hsum hb0 hne
  generalize nfa.lookSetAny.containsAnchorLine = cl at *
  generalize nfa.lookSetAny.containsAnchorCrlf = cc at *
  generalize nfa.lookSetAny.containsWordUnicode = cwu at *
  generalize nfa.lookSetAny.containsWord = cw at *
  generalize hlt : nfa.lookMatcher.getLineTerminator = lt
  by_cases hk1 : k + 1 < input.haystack.size
  · have hu : unitAt input.haystack (k + 1) = .u8 input.haystack[k+1] := by simp [unitAt, hk1]
    have hb1 : input.haystack[k+1]! = input.haystack[k+1] := by simp [getElem!_pos, hk1]
    rw [hu]
    rw [hb1] at hq
    have hlt' : nfa.lookMatcher.lineterm = lt := hlt
    have hk1' : ¬ input.haystack.size ≤ k + 1 := by omega
    have hB : cwu = true → Util.Look.IsWordChar.before input.haystack (k + 1) input.haystackStart =
        if RegexSyntax.isWordByte input.haystack[k] then 1 else 0 := fun h =>
      before_k1 _ _ _ hhs hk (hq h).1
    have hA : cwu = true → Util.Look.IsWordChar.after input.haystack (k + 1) =
        if RegexSyntax.isWordByte input.haystack[k + 1] then 1 else 0 := fun h =>
      after_k1 _ _ hk1 ((hq h).2 hk1)
    cases l <;> simp [Alphabet.Unit.isByte, Alphabet.Unit.isWordByte, Alphabet.Unit.isEoi, Alphabet.Unit.asU8, Alphabet.Unit.asEoi,
       LookMatcher.isStart, LookMatcher.isEnd, LookMatcher.isStartLf, LookMatcher.isEndLf, LookMatcher.isStartCrlf, LookMatcher.isEndCrlf, LookMatcher.getLineTerminator, LookMatcher.isWordAscii, LookMatcher.isWordAsciiNegate, LookMatcher.isWordStartAscii, LookMatcher.isWordEndAscii, LookMatcher.isWordStartHalfAscii, LookMatcher.isWordEndHalfAscii,
       LookMatcher.isWordUnicode, LookMatcher.isWordUnicodeNegate, LookMatcher.isWordStartUnicode, LookMatcher.isWordEndUnicode, LookMatcher.isWordStartHalfUnicode, LookMatcher.isWordEndHalfUnicode,
       Util.Look.IsWordChar.rev, Util.Look.IsWordChar.fwd, hB, hA, hk1', 
       hlt', hhs, hst, hk, hk1, Nat.ne_of_gt, Nat.ne_of_lt, hcl, hcc, hcu, hcw] at hq ⊢
    all_goals first
      | done
      | (generalize RegexSyntax.isWordByte input.haystack[k] = w0
         generalize RegexSyntax.isWordByte input.haystack[k + 1] = w1
         cases w0 <;> cases w1 <;> simp)
      | (by_cases h1 : input.haystack[k] = '\r'.toUInt8 <;> by_cases h2 : input.haystack[k + 1] = '\n'.toUInt8 <;> simp [h1, h2])
  · have hke : input.haystack.size = k + 1 := by omega
    have hu : unitAt input.haystack (k + 1) = .eoi 0 := by simp [unitAt, hk1]
    rw [hu]
    have hlt' : nfa.lookMatcher.lineterm = lt := hlt
    have hA : cwu = true → Util.Look.IsWordChar.after input.haystack (k + 1) = 0 := fun h =>
      after_end _ _ hk1
    have hB : cwu = true → Util.Look.IsWordChar.before input.haystack (k + 1) input.haystackStart =
        if RegexSyntax.isWordByte input.haystack[k] then 1 else 0 := fun h =>
      before_k1 _ _ _ hhs hk (hq h).1
    cases l <;> simp [hke, Alphabet.Unit.isByte, Alphabet.Unit.isWordByte, Alphabet.Unit.isEoi, Alphabet.Unit.asU8, Alphabet.Unit.asEoi,
       LookMatcher.isStart, LookMatcher.isEnd, LookMatcher.isStartLf, LookMatcher.isEndLf, LookMatcher.isStartCrlf, LookMatcher.isEndCrlf, LookMatcher.isWordAscii, LookMatcher.isWordAsciiNegate, LookMatcher.isWordStartAscii, LookMatcher.isWordEndAscii, LookMatcher.isWordStartHalfAscii, LookMatcher.isWordEndHalfAscii,
       LookMatcher.isWordUnicode, LookMatcher.isWordUnicodeNegate, LookMatcher.isWordStartUnicode, LookMatcher.isWordEndUnicode, LookMatcher.isWordStartHalfUnicode, LookMatcher.isWordEndHalfUnicode,
       Util.Look.IsWordChar.rev, Util.Look.IsWordChar.fwd, hB, hA, 
       hlt', hhs, hst, hk, Nat.ne_of_gt, Nat.ne_of_lt, hcl, hcc, hcu, hcw] at hq ⊢
    all_goals first
      | done
      | exact or_comm
      | (generalize RegexSyntax.isWordByte input.haystack[k] = w0
         cases w0 <;> simp)

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.look_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms look_step

/-! ## `next_flags` (PLAN.md P20.17b2): the flags of the builder `next` finishes

`next` sets the look-behind flags from the unit alone: the builder is `emptyBuilder.intoMatches` plus `setLookHave`
(`startLF`, `startCRLF`, the word-start halves), then, when `set2` is not empty, `setIsFromWord` and `setIsHalfCrlf`,
then `addNfaStates`. The proof reads only the header, so it holds for any `sparses` and `stack`.

* `nextTail` is `next`'s tail copied (from the look-behind `if`s on): `next`'s do-block has nested join points, so
  `rfl` against a restructured copy does not terminate; `next_flags` unfolds `next` and `nextTail` with `simp`, walks the
  `if`s of `next`'s head (`ite_inv`) and closes each copy of the tail with `nextTail_flags`.
* `MInv` is the loop's invariant (`forIn_inv`): the header, the flag bits 4 and 8 clear, `lookHave` fixed, `lookNeed` empty.
* `addNfaStates_core` reads the flags back from `addNfaStates` (`foldl_anStep_flags`, P20.17b1).
-/

/-- A property kept by every turn of a `forIn` over an array in `Id` holds of its result (`break` included). -/
theorem forIn_inv {α β : Type} (Pr : β → Prop) (arr : Array α) (b : β) (F : α → β → Id (ForInStep β))
    (h0 : Pr b) (hF : ∀ a s, Pr s → Pr (F a s).run.value) : Pr (forIn (m := Id) arr b F) := by
  have : ∀ (l : List α) (b : β), Pr b → Pr (forIn (m := Id) l b F) := by
    intro l
    induction l with
    | nil => intro b h; exact h
    | cons a l ih =>
      intro b h
      have := hF a b h
      rw [List.forIn_cons]
      change Pr (match F a b with | .done x => x | .yield x => forIn (m := Id) l x F)
      revert this
      generalize F a b = r
      cases r with
      | done x => exact id
      | yield x => exact fun h => ih x h
  rw [← Array.forIn_toList]
  exact this _ _ h0

/-- Two headers: `r'` keeps bytes 1 to 8 of `r`, the flag bits 4 and 8 (`&&& 12`) of byte 0, and is not shorter. -/
def Hdr (r r' : ByteArray) : Prop :=
  9 ≤ r.size ∧ r.size ≤ r'.size ∧ (∀ i, 1 ≤ i → i < 9 → r'[i]! = r[i]!) ∧ r'[0]! &&& (12 : UInt8) = r[0]! &&& 12

theorem Hdr.refl (r : ByteArray) (h : 9 ≤ r.size) : Hdr r r := ⟨h, Nat.le_refl _, fun _ _ _ => rfl, rfl⟩

theorem Hdr.trans {r1 r2 r3 : ByteArray} (a : Hdr r1 r2) (b : Hdr r2 r3) : Hdr r1 r3 :=
  ⟨a.1, Nat.le_trans a.2.1 b.2.1, fun i h1 h2 => (b.2.2.1 i h1 h2).trans (a.2.2.1 i h1 h2),
    b.2.2.2.trans a.2.2.2⟩

theorem Hdr.sz {r r' : ByteArray} (h : Hdr r r') : 9 ≤ r'.size := Nat.le_trans h.1 h.2.1

theorem Hdr.lookHave {r r' : ByteArray} (h : Hdr r r') : ReprSlice.lookHave r' = ReprSlice.lookHave r :=
  readRepr_congr _ _ 1 fun i h1 h2 => h.2.2.1 i h1 (by omega)

theorem Hdr.lookNeed {r r' : ByteArray} (h : Hdr r r') : ReprSlice.lookNeed r' = ReprSlice.lookNeed r :=
  readRepr_congr _ _ 5 fun i h1 h2 => h.2.2.1 i (by omega) (by omega)

theorem Hdr_writeU32 (r : ByteArray) (n : UInt32) (h : 9 ≤ r.size) : Hdr r (writeU32 r n) :=
  ⟨h, by rw [size_writeU32]; omega, fun i _ h2 => getElem!_writeU32 r n i (by omega),
    by rw [getElem!_writeU32 r n 0 (by omega)]⟩

theorem Hdr_setBit (r : ByteArray) (a : UInt8) (h : 9 ≤ r.size) (ha : a = 1 ∨ a = 2) :
    Hdr r (r.set! 0 (r[0]! ||| a)) := by
  refine ⟨h, by simp [ByteArray.size_set!], fun i h1 h2 => ?_, ?_⟩
  · rw [ByteArray.getElem!_set!]; simp [show 0 ≠ i by omega]; omega
  · rw [getElem!_set!_zero r _ (by omega)]
    have e1 : ∀ x : BitVec 8, (x ||| 1#8) &&& 12#8 = x &&& 12#8 := by decide +kernel
    have e2 : ∀ x : BitVec 8, (x ||| 2#8) &&& 12#8 = x &&& 12#8 := by decide +kernel
    have : ∀ x : UInt8, (x ||| 1) &&& 12 = x &&& 12 := fun x => by
      apply UInt8.eq_of_toBitVec_eq; simpa using e1 x.toBitVec
    have h2 : ∀ x : UInt8, (x ||| 2) &&& 12 = x &&& 12 := fun x => by
      apply UInt8.eq_of_toBitVec_eq; simpa using e2 x.toBitVec
    rcases ha with rfl | rfl
    · exact this _
    · exact h2 _

theorem Hdr_addMatchPatternId (r : ByteArray) (pid : PatternID) (h : 9 ≤ r.size) :
    Hdr r (ReprVec.addMatchPatternId r pid) := by
  unfold ReprVec.addMatchPatternId
  simp only [Id.run, pure]
  by_cases hp : ReprSlice.hasPatternIds r = true
  · simp only [hp, Bool.not_true, Bool.false_eq_true, ite_false]
    exact Hdr_writeU32 _ _ h
  · simp only [hp, Bool.not_false, ite_true]
    have s2 : ∀ r : ByteArray, 9 ≤ r.size → Hdr r (ReprVec.setHasPatternIds r) :=
      fun r h => Hdr_setBit r 2 h (Or.inr rfl)
    have s1 : ∀ r : ByteArray, 9 ≤ r.size → Hdr r (ReprVec.setIsMatch r) :=
      fun r h => Hdr_setBit r 1 h (Or.inl rfl)
    have a1 := Hdr_writeU32 r 0 h
    have a2 := a1.trans (s2 _ a1.sz)
    split
    · exact s1 r h
    · split
      · have a3 := a2.trans (Hdr_writeU32 _ 0 a2.sz)
        exact a1.trans (s2 _ a1.sz) |>.trans (Hdr_writeU32 _ 0 a2.sz) |>.trans (Hdr_writeU32 _ _ a3.sz)
      · have b3 := a2.trans (s1 _ a2.sz)
        exact b3.trans (Hdr_writeU32 _ _ b3.sz)

/-- With the flag bits 4 and 8 clear, setting either or both reads back as the bit set and the other clear. -/
theorem bits_clear (x : UInt8) (h : x &&& 12 = 0) :
    (x &&& 4 != 0) = false ∧ (x &&& 8 != 0) = false ∧
    (((x ||| 4) &&& 4 != 0) = true ∧ ((x ||| 4) &&& 8 != 0) = false) ∧
    (((x ||| 8) &&& 4 != 0) = false ∧ ((x ||| 8) &&& 8 != 0) = true) ∧
    ((((x ||| 4) ||| 8) &&& 4 != 0) = true ∧ (((x ||| 4) ||| 8) &&& 8 != 0) = true) := by
  have key : ∀ y : BitVec 8, y &&& 12#8 = 0#8 →
      (y &&& 4#8 != 0#8) = false ∧ (y &&& 8#8 != 0#8) = false ∧
      (((y ||| 4#8) &&& 4#8 != 0#8) = true ∧ ((y ||| 4#8) &&& 8#8 != 0#8) = false) ∧
      (((y ||| 8#8) &&& 4#8 != 0#8) = false ∧ ((y ||| 8#8) &&& 8#8 != 0#8) = true) ∧
      ((((y ||| 4#8) ||| 8#8) &&& 4#8 != 0#8) = true ∧ (((y ||| 4#8) ||| 8#8) &&& 8#8 != 0#8) = true) := by
    decide +kernel
  have e : ∀ u : UInt8, (u != 0) = (u.toBitVec != 0#8) := by intro u; cases u; rfl
  have h' : x.toBitVec &&& 12#8 = 0#8 := by
    have := congrArg UInt8.toBitVec h
    simpa using this
  have := key x.toBitVec h'
  simpa [e] using this

/-- What the loop keeps of the builder: its header, the flag bits 4 and 8 clear, `lookHave` as given, `lookNeed` empty. -/
def MInv (b : StateBuilderMatches) (lh : LookSet) : Prop :=
  b.Wf ∧ b.bytes[0]! &&& 12 = 0 ∧ ReprSlice.lookHave b.bytes = lh ∧ (ReprSlice.lookNeed b.bytes).isEmpty = true

/-- `next`'s builder at the start: `emptyBuilder.intoMatches`. -/
theorem MInv_init : MInv StateBuilderEmpty.new.intoMatches LookSet.empty := by
  refine ⟨StateBuilderEmpty.new_intoMatches_wf, ?_, ?_, ?_⟩ <;> decide +kernel

/-- `setLookHave` rewrites `lookHave` and nothing the invariant reads. -/
theorem MInv_setLookHave (b : StateBuilderMatches) (f : LookSet → LookSet) (lh : LookSet) (h : MInv b lh) :
    MInv (b.setLookHave f) (f lh) := by
  obtain ⟨hw, h0, h1, h2⟩ := h
  have h9 := hw.1
  refine ⟨StateBuilderMatches.setLookHave_wf b f hw, ?_, ?_, ?_⟩
  · have := getElem!_writeRepr_out (f (ReprSlice.lookHave b.bytes)) b.bytes 1 (by omega) 0 (Or.inl (by omega))
    simp only [StateBuilderMatches.setLookHave, ReprVec.setLookHave]
    rw [this]; exact h0
  · simp only [StateBuilderMatches.setLookHave, ReprVec.setLookHave, ReprSlice.lookHave]
    rw [readRepr_writeRepr _ _ 1 (by omega)]
    rw [← h1]; rfl
  · simp only [StateBuilderMatches.setLookHave, ReprVec.setLookHave, ReprSlice.lookNeed]
    rw [readRepr_congr _ b.bytes 5 fun i h1 h2 => getElem!_writeRepr_out _ _ 1 (by omega) i (by omega)]
    exact h2

/-- `addMatchPatternId` keeps the invariant (flag bits 1 and 2 of byte 0 only, and bytes after 8). -/
theorem MInv_addMatchPatternId (b : StateBuilderMatches) (lh : LookSet) (pid : PatternID) (h : MInv b lh) :
    MInv (b.addMatchPatternId pid) lh := by
  obtain ⟨hw, h0, h1, h2⟩ := h
  have hh := Hdr_addMatchPatternId b.bytes pid hw.1
  refine ⟨StateBuilderMatches.addMatchPatternId_wf b pid hw, ?_, ?_, ?_⟩
  · show (ReprVec.addMatchPatternId b.bytes pid)[0]! &&& 12 = 0
    rw [hh.2.2.2]; exact h0
  · show ReprSlice.lookHave (ReprVec.addMatchPatternId b.bytes pid) = lh
    rw [hh.lookHave]; exact h1
  · show (ReprSlice.lookNeed (ReprVec.addMatchPatternId b.bytes pid)).isEmpty = true
    rw [hh.lookNeed]; exact h2

/-- `intoNfa` keeps the header: size, byte 0, `lookHave`, `lookNeed` (it rewrites bytes 9 to 12 only). -/
theorem intoNfa_hdr (b : StateBuilderMatches) (h : b.Wf) :
    9 ≤ b.intoNfa.repr.size ∧ b.intoNfa.repr[0]! = b.bytes[0]! ∧
    ReprSlice.lookHave b.intoNfa.repr = ReprSlice.lookHave b.bytes ∧
    ReprSlice.lookNeed b.intoNfa.repr = ReprSlice.lookNeed b.bytes := by
  obtain ⟨h9, hf, ht⟩ := h
  by_cases hp : ReprSlice.hasPatternIds b.bytes = true
  · obtain ⟨h17, hm⟩ := ht hp
    have e : b.intoNfa.repr = (LookSet.mk (((b.bytes.size - 13) / 4).toUInt32)).writeRepr b.bytes 9 :=
      closeMatchPatternIds_eq _ hp
    have hsz : b.intoNfa.repr.size = b.bytes.size := by rw [e, size_writeRepr]
    refine ⟨by omega, ?_, ?_, ?_⟩
    · rw [e]; exact getElem!_writeRepr_out _ _ 9 (by omega) 0 (Or.inl (by omega))
    · rw [e]; exact readRepr_congr _ _ 1 fun i h1 h2 => getElem!_writeRepr_out _ _ 9 (by omega) i (Or.inl (by omega))
    · rw [e]; exact readRepr_congr _ _ 5 fun i h1 h2 => getElem!_writeRepr_out _ _ 9 (by omega) i (Or.inl (by omega))
  · have hp' : ReprSlice.hasPatternIds b.bytes = false := by simpa using hp
    have e : b.intoNfa.repr = b.bytes := by
      simp [StateBuilderMatches.intoNfa, ReprVec.closeMatchPatternIds, Id.run, hp']
      rfl
    rw [e]
    exact ⟨h9, rfl, rfl, rfl⟩

theorem size_setBit0 (r : ByteArray) (v : UInt8) : (r.set! 0 v).size = r.size := by simp [ByteArray.size_set!]

/-- `core`: the flags of what `addNfaStates` makes of a closed builder `B`, when its `lookNeed` is not empty. -/
theorem addNfaStates_core (nfa : NFA) (set2 : SparseSet) (B : StateBuilderMatches) (hw : B.Wf)
    (hn : (ReprSlice.lookNeed B.bytes).isEmpty = true)
    (hr : (ReprSlice.lookNeed (addNfaStates nfa set2 B.intoNfa).repr).isEmpty = false) :
    set2.isEmpty = false ∧
    ReprSlice.isFromWord (addNfaStates nfa set2 B.intoNfa).repr = ReprSlice.isFromWord B.bytes ∧
    ReprSlice.isHalfCrlf (addNfaStates nfa set2 B.intoNfa).repr = ReprSlice.isHalfCrlf B.bytes ∧
    ReprSlice.lookHave (addNfaStates nfa set2 B.intoNfa).repr = ReprSlice.lookHave B.bytes := by
  obtain ⟨i9, i0, ih, iN⟩ := intoNfa_hdr B hw
  obtain ⟨f9, f0, fh, fN⟩ := foldl_anStep_flags nfa set2.iter.toList B.intoNfa i9
  rw [addNfaStates_eq] at hr ⊢
  simp only []
  by_cases hc : (set2.iter.toList.foldl (anStep nfa) B.intoNfa).lookNeed.isEmpty = true
  · exfalso
    simp only [hc, ite_true] at hr
    rw [lookNeed_setLookHave _ _ f9] at hr
    simp only [StateBuilderNFA.lookNeed] at hc
    rw [hc] at hr; exact Bool.noConfusion hr
  · have hc' : (set2.iter.toList.foldl (anStep nfa) B.intoNfa).lookNeed.isEmpty = false := by simpa using hc
    simp only [hc, Bool.false_eq_true, ite_false]
    refine ⟨?_, ?_, ?_, ?_⟩
    · cases hne' : set2.isEmpty
      · rfl
      exfalso
      have hl : set2.iter.toList = [] := by
        simp only [Util.SparseSet.iter, Util.SparseSet.isEmpty, beq_iff_eq] at hne' ⊢
        rw [hne']; simp
      rw [hl] at hc'
      simp only [List.foldl_nil, StateBuilderNFA.lookNeed] at hc'
      rw [iN, hn] at hc'; exact Bool.noConfusion hc'
    · simp only [ReprSlice.isFromWord, f0, i0]
    · simp only [ReprSlice.isHalfCrlf, f0, i0]
    · rw [fh, ih]

/-- A finished builder: header ok, `lookNeed` empty, `lookHave` and the two flags as given. -/
def MFl (b : StateBuilderMatches) (lh : LookSet) (fw hc : Bool) : Prop :=
  b.Wf ∧ (ReprSlice.lookNeed b.bytes).isEmpty = true ∧ ReprSlice.lookHave b.bytes = lh ∧
    ReprSlice.isFromWord b.bytes = fw ∧ ReprSlice.isHalfCrlf b.bytes = hc

theorem MInv.mfl {b : StateBuilderMatches} {lh : LookSet} (h : MInv b lh) : MFl b lh false false := by
  obtain ⟨hw, h0, h1, h2⟩ := h
  have := bits_clear _ h0
  exact ⟨hw, h2, h1, this.1, this.2.1⟩

theorem readRepr_set0 (r : ByteArray) (v : UInt8) (off : Nat) (hs : 0 < r.size) (h1 : 1 ≤ off) :
    LookSet.readRepr (r.set! 0 v) off = LookSet.readRepr r off :=
  readRepr_congr _ _ off fun i h2 h3 => by
    rw [ByteArray.getElem!_set!]; simp [show 0 ≠ i by omega]; omega

theorem MInv.setFW {b : StateBuilderMatches} {lh : LookSet} (h : MInv b lh) :
    MFl b.setIsFromWord lh true false := by
  obtain ⟨hw, h0, h1, h2⟩ := h
  have h9 := hw.1
  have := bits_clear _ h0
  refine ⟨StateBuilderMatches.setIsFromWord_wf b hw, ?_, ?_, ?_, ?_⟩
  · simp only [StateBuilderMatches.setIsFromWord, ReprVec.setIsFromWord, ReprSlice.lookNeed]
    rw [readRepr_set0 _ _ _ (by omega) (by omega)]; exact h2
  · simp only [StateBuilderMatches.setIsFromWord, ReprVec.setIsFromWord, ReprSlice.lookHave]
    rw [readRepr_set0 _ _ _ (by omega) (by omega)]; exact h1
  · simp only [StateBuilderMatches.setIsFromWord, ReprVec.setIsFromWord, ReprSlice.isFromWord,
      getElem!_set!_zero b.bytes _ (by omega)]
    exact this.2.2.1.1
  · simp only [StateBuilderMatches.setIsFromWord, ReprVec.setIsFromWord, ReprSlice.isHalfCrlf,
      getElem!_set!_zero b.bytes _ (by omega)]
    exact this.2.2.1.2

theorem MInv.setHC {b : StateBuilderMatches} {lh : LookSet} (h : MInv b lh) :
    MFl b.setIsHalfCrlf lh false true := by
  obtain ⟨hw, h0, h1, h2⟩ := h
  have h9 := hw.1
  have := bits_clear _ h0
  refine ⟨StateBuilderMatches.setIsHalfCrlf_wf b hw, ?_, ?_, ?_, ?_⟩
  · simp only [StateBuilderMatches.setIsHalfCrlf, ReprVec.setIsHalfCrlf, ReprSlice.lookNeed]
    rw [readRepr_set0 _ _ _ (by omega) (by omega)]; exact h2
  · simp only [StateBuilderMatches.setIsHalfCrlf, ReprVec.setIsHalfCrlf, ReprSlice.lookHave]
    rw [readRepr_set0 _ _ _ (by omega) (by omega)]; exact h1
  · simp only [StateBuilderMatches.setIsHalfCrlf, ReprVec.setIsHalfCrlf, ReprSlice.isFromWord,
      getElem!_set!_zero b.bytes _ (by omega)]
    exact this.2.2.2.1.1
  · simp only [StateBuilderMatches.setIsHalfCrlf, ReprVec.setIsHalfCrlf, ReprSlice.isHalfCrlf,
      getElem!_set!_zero b.bytes _ (by omega)]
    exact this.2.2.2.1.2

theorem MInv.setBoth {b : StateBuilderMatches} {lh : LookSet} (h : MInv b lh) :
    MFl b.setIsFromWord.setIsHalfCrlf lh true true := by
  obtain ⟨hw, h0, h1, h2⟩ := h
  have h9 := hw.1
  have := bits_clear _ h0
  have hw1 := StateBuilderMatches.setIsFromWord_wf b hw
  have hs1 : (ReprVec.setIsFromWord b.bytes).size = b.bytes.size := size_setBit0 _ _
  refine ⟨StateBuilderMatches.setIsHalfCrlf_wf _ hw1, ?_, ?_, ?_, ?_⟩
  · simp only [StateBuilderMatches.setIsFromWord, StateBuilderMatches.setIsHalfCrlf, ReprVec.setIsFromWord,
      ReprVec.setIsHalfCrlf, ReprSlice.lookNeed]
    rw [readRepr_set0 _ _ _ (by simp [ByteArray.size_set!]; omega) (by omega), readRepr_set0 _ _ _ (by omega) (by omega)]; exact h2
  · simp only [StateBuilderMatches.setIsFromWord, StateBuilderMatches.setIsHalfCrlf, ReprVec.setIsFromWord,
      ReprVec.setIsHalfCrlf, ReprSlice.lookHave]
    rw [readRepr_set0 _ _ _ (by simp [ByteArray.size_set!]; omega) (by omega), readRepr_set0 _ _ _ (by omega) (by omega)]; exact h1
  · simp only [StateBuilderMatches.setIsFromWord, StateBuilderMatches.setIsHalfCrlf, ReprVec.setIsFromWord,
      ReprVec.setIsHalfCrlf, ReprSlice.isFromWord]
    rw [getElem!_set!_zero _ _ (by simp [ByteArray.size_set!]; omega), getElem!_set!_zero _ _ (by omega)]
    exact this.2.2.2.2.1
  · simp only [StateBuilderMatches.setIsFromWord, StateBuilderMatches.setIsHalfCrlf, ReprVec.setIsFromWord,
      ReprVec.setIsHalfCrlf, ReprSlice.isHalfCrlf]
    rw [getElem!_set!_zero _ _ (by simp [ByteArray.size_set!]; omega), getElem!_set!_zero _ _ (by omega)]
    exact this.2.2.2.2.2

theorem MFl.finish {b : StateBuilderMatches} {lh : LookSet} {fw hc : Bool} (h : MFl b lh fw hc) (nfa : NFA)
    (set2 : SparseSet)
    (hr : (ReprSlice.lookNeed (addNfaStates nfa set2 b.intoNfa).repr).isEmpty = false) :
    set2.isEmpty = false ∧ ReprSlice.isFromWord (addNfaStates nfa set2 b.intoNfa).repr = fw ∧
      ReprSlice.isHalfCrlf (addNfaStates nfa set2 b.intoNfa).repr = hc ∧
      ReprSlice.lookHave (addNfaStates nfa set2 b.intoNfa).repr = lh := by
  obtain ⟨hw, hn, h1, h2, h3⟩ := h
  obtain ⟨a, b', c, d⟩ := addNfaStates_core nfa set2 b hw hn hr
  exact ⟨a, b'.trans h2, c.trans h3, d.trans h1⟩

/-- `next`'s tail, copied: from the look-behind facts of the unit to `addNfaStates` (P20.17b2). -/
def nextTail (nfa : NFA) (matchKind : MatchKind) (unit : Alphabet.Unit) (emptyBuilder : StateBuilderEmpty)
    (set1 set2 : SparseSet) (stack : Stack) : StateBuilderNFA × SparseSets × Stack := Id.run do
  let mut set2 := set2
  let mut stack := stack
  let rev := nfa.isReverse
  let lookm := nfa.lookMatcher
  let lookSetAny := nfa.lookSetAny
  let mut builder := emptyBuilder.intoMatches
  if lookSetAny.containsAnchorLine && unit.isByte lookm.getLineTerminator then
    builder := builder.setLookHave (·.insert .startLF)
  if lookSetAny.containsAnchorCrlf
      && ((rev && unit.isByte '\r'.toUInt8) || (!rev && unit.isByte '\n'.toUInt8)) then
    builder := builder.setLookHave (·.insert .startCRLF)
  if lookSetAny.containsWord && !unit.isWordByte then
    builder := builder.setLookHave (·.insert .wordStartHalfAscii |>.insert .wordStartHalfUnicode)
  for nfaId in set1.iter do
    match nfa.state nfaId with
    | .union .. | .binaryUnion .. | .fail | .look .. | .capture .. => pure ()
    | .match pid =>
      -- The new state matches because the old one holds an NFA match state: the delay.
      builder := builder.addMatchPatternId pid
      if !matchKind.continuePastFirstMatch then break
    | .byteRange trans =>
      if trans.matchesUnit unit then
        let (st, s2) := epsilonClosure nfa trans.next builder.lookHave stack set2
        stack := st
        set2 := s2
    | .sparse sparse =>
      if let some nxt := sparse.matchesUnit unit then
        let (st, s2) := epsilonClosure nfa nxt builder.lookHave stack set2
        stack := st
        set2 := s2
  -- Look-behind facts only for a state with NFA states, so that a dead state stays dead.
  if !set2.isEmpty then
    if lookSetAny.containsWord && unit.isWordByte then
      builder := builder.setIsFromWord
    if lookSetAny.containsAnchorCrlf
        && ((rev && unit.isByte '\n'.toUInt8) || (!rev && unit.isByte '\r'.toUInt8)) then
      builder := builder.setIsHalfCrlf
  let builderNfa := addNfaStates nfa set2 builder.intoNfa
  return (builderNfa, ⟨set1, set2⟩, stack)

def FlagsQ (nfa : NFA) (b : UInt8) (r : StateBuilderNFA × SparseSets × Stack) : Prop :=
  r.1.toState.lookNeed.isEmpty = false →
    r.1.toState.isFromWord = (nfa.lookSetAny.containsWord && RegexSyntax.isWordByte b) ∧
    r.1.toState.isHalfCrlf = (nfa.lookSetAny.containsAnchorCrlf && b == '\r'.toUInt8) ∧
    r.1.toState.lookHave = behindLook nfa b

/-- A property of `f a`, for every `a` with `Pa a`, is a property of `x >>= f` in `Id` when `x` has `Pa`. -/
theorem id_bind_inv {α β : Type} (x : Id α) (f : α → Id β) (Pa : α → Prop) (Q : β → Prop) (hx : Pa x)
    (hf : ∀ a, Pa a → Q (f a)) : Q (bind x f) := hf x hx

theorem MInv_cast {b : StateBuilderMatches} {lh lh' : LookSet} (e : lh = lh') (h : MInv b lh) : MInv b lh' := e ▸ h

theorem fin_leaf (nfa : NFA) (b : UInt8) (set2 : SparseSet) (B : StateBuilderMatches) (lh : LookSet) (fw hc : Bool)
    (hB : MFl B lh fw hc) (hlh : lh = behindLook nfa b)
    (hfw : fw = (nfa.lookSetAny.containsWord && RegexSyntax.isWordByte b))
    (hhc : hc = (nfa.lookSetAny.containsAnchorCrlf && b == '\r'.toUInt8))
    (X : SparseSets) (st : Stack) : FlagsQ nfa b (addNfaStates nfa set2 B.intoNfa, X, st) := by
  intro hr
  obtain ⟨_, a, c, d⟩ := hB.finish nfa set2 hr
  exact ⟨a.trans hfw, c.trans hhc, d.trans hlh⟩

theorem fin_empty (nfa : NFA) (b : UInt8) (set2 : SparseSet) (B : StateBuilderMatches) (lh : LookSet)
    (hB : MInv B lh) (hne : ¬ (!set2.isEmpty) = true) (X : SparseSets) (st : Stack) :
    FlagsQ nfa b (addNfaStates nfa set2 B.intoNfa, X, st) := by
  intro hr
  obtain ⟨a, _⟩ := hB.mfl.finish nfa set2 hr
  exfalso; apply hne; simp [a]

theorem cw_eq (nfa : NFA) (b : UInt8) (c : (nfa.lookSetAny.containsWord && (Alphabet.Unit.u8 b).isWordByte) = true) :
    true = (nfa.lookSetAny.containsWord && RegexSyntax.isWordByte b) := by
  simp only [Alphabet.Unit.isWordByte, Alphabet.Unit.asU8, Option.any_some] at c; exact c.symm

theorem cw_eq' (nfa : NFA) (b : UInt8) (c : ¬ (nfa.lookSetAny.containsWord && (Alphabet.Unit.u8 b).isWordByte) = true) :
    false = (nfa.lookSetAny.containsWord && RegexSyntax.isWordByte b) := by
  simp only [Alphabet.Unit.isWordByte, Alphabet.Unit.asU8, Option.any_some, Bool.not_eq_true] at c; exact c.symm

theorem hc_eq (nfa : NFA) (b : UInt8) (hrev : nfa.isReverse = false)
    (c : (nfa.lookSetAny.containsAnchorCrlf && (nfa.isReverse && (Alphabet.Unit.u8 b).isByte '\n'.toUInt8 ||
      !nfa.isReverse && (Alphabet.Unit.u8 b).isByte '\x0d'.toUInt8)) = true) :
    true = (nfa.lookSetAny.containsAnchorCrlf && b == '\r'.toUInt8) := by
  simp only [Alphabet.Unit.isByte, Alphabet.Unit.asU8, hrev, Option.some_beq_some, Bool.false_and, Bool.not_false,
    Bool.true_and, Bool.false_or] at c
  exact c.symm

theorem hc_eq' (nfa : NFA) (b : UInt8) (hrev : nfa.isReverse = false)
    (c : ¬ (nfa.lookSetAny.containsAnchorCrlf && (nfa.isReverse && (Alphabet.Unit.u8 b).isByte '\n'.toUInt8 ||
      !nfa.isReverse && (Alphabet.Unit.u8 b).isByte '\x0d'.toUInt8)) = true) :
    false = (nfa.lookSetAny.containsAnchorCrlf && b == '\r'.toUInt8) := by
  simp only [Alphabet.Unit.isByte, Alphabet.Unit.asU8, hrev, Option.some_beq_some, Bool.false_and, Bool.not_false,
    Bool.true_and, Bool.false_or, Bool.not_eq_true] at c
  exact c.symm

/-- The flags of `nextTail`'s result, for any `set1`, `set2` and `stack`: the builder's header is `emptyBuilder.intoMatches` plus
the look-behind facts of the byte, then `addNfaStates`, which clears `lookHave` only when `lookNeed` stays empty. -/
theorem nextTail_flags (nfa : NFA) (kind : MatchKind) (b : UInt8) (hrev : nfa.isReverse = false)
    (set1 set2 : SparseSet) (stack : Stack) :
    FlagsQ nfa b (nextTail nfa kind (.u8 b) StateBuilderEmpty.new set1 set2 stack) := by
  simp only [nextTail]
  split <;> split <;> split
  all_goals
    refine id_bind_inv (Q := FlagsQ nfa b) _ _
      (fun s : SparseSet × Stack × StateBuilderMatches => MInv s.2.2 (behindLook nfa b))
      (forIn_inv (fun s : SparseSet × Stack × StateBuilderMatches => MInv s.2.2 (behindLook nfa b)) _ _ _ ?_ ?_) ?_
    · apply MInv_cast
      case h =>
        dsimp only
        first
          | with_reducible exact MInv_setLookHave _ _ _ (MInv_setLookHave _ _ _ (MInv_setLookHave _ _ _ MInv_init))
          | with_reducible exact MInv_setLookHave _ _ _ (MInv_setLookHave _ _ _ MInv_init)
          | with_reducible exact MInv_setLookHave _ _ _ MInv_init
          | with_reducible exact MInv_init
      case e =>
        rename_i h1 h2 h3
        simp only [behindLook, Alphabet.Unit.isByte, Alphabet.Unit.asU8, Alphabet.Unit.isWordByte, hrev, Option.some_beq_some, Option.any_some, Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_or] at h1 h2 h3 ⊢
        simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
    · intro a s hs
      split <;> (try split) <;> first | exact hs | exact MInv_addMatchPatternId _ _ _ hs
    · intro s hs
      split
      · split
        · split
          · exact fin_leaf nfa b _ _ _ _ _ hs.setBoth rfl (cw_eq nfa b ‹_›) (hc_eq nfa b hrev ‹_›) _ _
          · exact fin_leaf nfa b _ _ _ _ _ hs.setFW rfl (cw_eq nfa b ‹_›) (hc_eq' nfa b hrev ‹_›) _ _
        · split
          · exact fin_leaf nfa b _ _ _ _ _ hs.setHC rfl (cw_eq' nfa b ‹_›) (hc_eq nfa b hrev ‹_›) _ _
          · exact fin_leaf nfa b _ _ _ _ _ hs.mfl rfl (cw_eq' nfa b ‹_›) (hc_eq' nfa b hrev ‹_›) _ _
      · exact fin_empty nfa b _ _ _ hs ‹_› _ _

/-- A property of both branches of an `if` is a property of the `if` (no `Decidable` instance search). -/
theorem ite_inv {α : Type} (Q : α → Prop) (c : Prop) {inst : Decidable c} (t e : α) (ht : c → Q t)
    (he : ¬c → Q e) : Q (@ite α c inst t e) := by
  cases inst with
  | isFalse h => exact he h
  | isTrue h => exact ht h

/-- The copy's `match` auxiliaries are the originals' (a `match` elaborated again gets its own matcher, or reuses one of
an earlier declaration of the module: `startBuilder.match_1`; these names follow the order of the module). -/
theorem nextTail_match_state : @nextTail.match_4 = @next.match_6 := rfl

theorem nextTail_match_option : @nextTail.match_1 = @next.match_3 := rfl

theorem next_flags (nfa : NFA) (kind : MatchKind) (hay : ByteArray) (k : Nat) (S : State)
    (sparses : SparseSets) (stack : Stack) (hrev : nfa.reverse = false)
    (hk : k < hay.size) :
    (next nfa kind sparses stack S (unitAt hay k) StateBuilderEmpty.new).1.toState.lookNeed.isEmpty = false →
      (next nfa kind sparses stack S (unitAt hay k) StateBuilderEmpty.new).1.toState.isFromWord =
          (nfa.lookSetAny.containsWord && RegexSyntax.isWordByte hay[k]!) ∧
        (next nfa kind sparses stack S (unitAt hay k) StateBuilderEmpty.new).1.toState.isHalfCrlf =
          (nfa.lookSetAny.containsAnchorCrlf && hay[k]! == '\r'.toUInt8) ∧
        (next nfa kind sparses stack S (unitAt hay k) StateBuilderEmpty.new).1.toState.lookHave = behindLook nfa hay[k]! := by
  have hu : unitAt hay k = .u8 hay[k]! := by simp [unitAt, hk, getElem!_pos]
  rw [hu]
  generalize hay[k]! = b
  have hrev' : nfa.isReverse = false := hrev
  suffices H : ∀ u, u = .u8 b → FlagsQ nfa b (next nfa kind sparses stack S u StateBuilderEmpty.new) from H _ rfl
  intro u hu
  have T : ∀ s1 s2 st, FlagsQ nfa b (nextTail nfa kind u StateBuilderEmpty.new s1 s2 st) := by
    subst hu; exact nextTail_flags nfa kind b hrev'
  simp only [nextTail, Id.run, pure, bind, nextTail_match_state, nextTail_match_option] at T
  simp (config := {maxSteps := 5000000}) only [next, Id.run, pure, bind]
  repeat' first
    | with_reducible exact T _ _ _
    | with_reducible refine ite_inv (FlagsQ nfa b) _ _ _ (fun _ => ?_) (fun _ => ?_)

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.nextTail_flags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nextTail_flags

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.next_flags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms next_flags

end Leangrep.RegexAutomata.Util.Determinize
namespace Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexAutomata (StateID PatternID MatchKind)
open Leangrep.RegexSyntax.Hir (LookSet)
open Leangrep.RegexAutomata.Nfa.Thompson (NFA)
open Leangrep.RegexAutomata.Util (SparseSet SparseSets)
open Leangrep.RegexAutomata.Util.SparseSet (members)

/-! ## `epsilonClosure` of `Util/Determinize.lean` (PLAN.md P20.17c)

The lazy DFA's closure is a `while` with an inner `repeat`, not a `partial_fixpoint`, so its lemma is proved
over copies of the two loop bodies (`ecIn`, `ecOut`: `epsilonClosure_eq` is `rfl` after `simp only [Id.run]`) and
`loop_inv`, a loop invariant for `forIn` over `Lean.Loop` in `Id` with a well-founded relation: the states not in
the set (inner loop), then those and the stack's size (outer loop). The invariant is `ClosureInvL`, P20.15's
`ClosureInv` with the DFA's look-arounds (`NFA.EpsStepL`).

Structure after lean-regex (`reference/lean-regex`, commit `b268c97`, Apache-2.0):
`correctness/RegexCorrectness/VM/EpsilonClosure/Lemmas.lean` (`UpperInv`, `LowerInvStep`: the invariant of the
closure's stack loop). -/

theorem _root_.Leangrep.RegexAutomata.Nfa.Thompson.NFA.EpsReachL.not_src {nfa : NFA} {lookHave : LookSet} {S : StateID → Prop}
    {a c : StateID} (h : NFA.EpsReachL nfa lookHave S a c) : ¬ S a := by
  cases h with
  | refl _ ha => exact ha
  | step _ _ _ ha _ _ => exact ha

theorem _root_.Leangrep.RegexAutomata.Nfa.Thompson.NFA.EpsReachL.not_tgt {nfa : NFA} {lookHave : LookSet} {S : StateID → Prop}
    {a c : StateID} (h : NFA.EpsReachL nfa lookHave S a c) : ¬ S c := by
  induction h with
  | refl _ ha => exact ha
  | step _ _ _ _ _ _ ih => exact ih

theorem _root_.Leangrep.RegexAutomata.Nfa.Thompson.NFA.EpsReachL.snoc {nfa : NFA} {lookHave : LookSet} {S : StateID → Prop}
    {a b c : StateID} (h : NFA.EpsReachL nfa lookHave S a b) (hbc : nfa.EpsStepL lookHave b c)
    (hc : ¬ S c) : NFA.EpsReachL nfa lookHave S a c := by
  induction h with
  | refl a ha => exact .step a c c ha hbc (.refl c hc)
  | step a x b ha hax t ih => exact .step a x c ha hax (ih hbc)

/-- What the DFA's epsilon closure keeps while it runs (a depth-first search from `sid`): `ns` is the old
members `V0` followed by states reached from `sid` by `EpsStepL` steps that avoid `V0`; the states waiting on the
stack are `P`; every step from a new member lands in `ns` or on the stack; and everything `sid` reaches (avoiding
`V0`) is in `ns` or reached from the stack. After lean-regex's `UpperInv` and `LowerInvStep`
(`correctness/RegexCorrectness/VM/EpsilonClosure/Lemmas.lean`), as `ClosureInv` of P20.15 is, with `EpsStepL`. -/
structure ClosureInvL (nfa : NFA) (lookHave : LookSet) (cap : Nat) (V0 : List StateID)
    (sid : StateID) (ns : SparseSet) (P : List StateID) : Prop where
  wf : ns.Wf cap
  pre : ∃ new, members ns = V0 ++ new
  sound : ∀ x ∈ members ns, x ∉ V0 → nfa.EpsReachL lookHave (· ∈ V0) sid x
  pend_lt : ∀ p ∈ P, p.asUsize < cap
  pend : ∀ p ∈ P, p ∈ members ns ∨ nfa.EpsReachL lookHave (· ∈ V0) sid p
  closed : ∀ x ∈ members ns, x ∉ V0 → ∀ y, nfa.EpsStepL lookHave x y → y ∈ members ns ∨ y ∈ P
  complete : ∀ r, nfa.EpsReachL lookHave (· ∈ V0) sid r →
    r ∈ members ns ∨ ∃ p ∈ P, nfa.EpsReachL lookHave (· ∈ V0) p r

theorem ClosureInvL.congr {nfa : NFA} {lookHave : LookSet} {cap : Nat} {V0 : List StateID}
    {sid : StateID} {ns : SparseSet} {P P' : List StateID}
    (h : ClosureInvL nfa lookHave cap V0 sid ns P) (hPP : ∀ p, p ∈ P ↔ p ∈ P') :
    ClosureInvL nfa lookHave cap V0 sid ns P' where
  wf := h.wf
  pre := h.pre
  sound := h.sound
  pend_lt := fun p hp => h.pend_lt p ((hPP p).mpr hp)
  pend := fun p hp => h.pend p ((hPP p).mpr hp)
  closed := fun x hx hx0 y hy => (h.closed x hx hx0 y hy).imp_right fun hy => (hPP y).mp hy
  complete := fun r hr => (h.complete r hr).imp_right fun ⟨p, hp, hpr⟩ => ⟨p, (hPP p).mp hp, hpr⟩

/-- A chain from a member `x` of the closed part leaves it only through the stack. -/
theorem ClosureInvL.leave {nfa : NFA} {lookHave : LookSet} {V0 : List StateID}
    {ns : SparseSet} {P : List StateID}
    (hcl : ∀ x ∈ members ns, x ∉ V0 → ∀ y, nfa.EpsStepL lookHave x y → y ∈ members ns ∨ y ∈ P)
    {x r : StateID} (hx : x ∈ members ns) (h : nfa.EpsReachL lookHave (· ∈ V0) x r) :
    r ∈ members ns ∨ ∃ p ∈ P, nfa.EpsReachL lookHave (· ∈ V0) p r := by
  induction h with
  | refl a ha => exact .inl hx
  | step a b c ha hab t ih =>
    rcases hcl a hx ha b hab with hb | hb
    · exact ih hb
    · exact .inr ⟨b, hb, t⟩

/-- The state in hand is already in `nextSet`: drop it. -/
theorem ClosureInvL.skip {nfa : NFA} {lookHave : LookSet} {cap : Nat} {V0 : List StateID}
    {sid : StateID} {ns : SparseSet} {s : StateID} {P : List StateID}
    (h : ClosureInvL nfa lookHave cap V0 sid ns (s :: P)) (hs' : s ∈ members ns) :
    ClosureInvL nfa lookHave cap V0 sid ns P where
  wf := h.wf
  pre := h.pre
  sound := h.sound
  pend_lt := fun p hp => h.pend_lt p (List.mem_cons_of_mem _ hp)
  pend := fun p hp => h.pend p (List.mem_cons_of_mem _ hp)
  closed := fun x hx hx0 y hy => by
    rcases h.closed x hx hx0 y hy with hy | hy
    · exact .inl hy
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact .inl hs'
      · exact .inr hy
  complete := fun r hr => by
    have hcl : ∀ x ∈ members ns, x ∉ V0 → ∀ y, nfa.EpsStepL lookHave x y → y ∈ members ns ∨ y ∈ P := by
      intro x hx hx0 y hy
      rcases h.closed x hx hx0 y hy with hy | hy
      · exact .inl hy
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact .inl hs'
        · exact .inr hy
    rcases h.complete r hr with hr | ⟨p, hp, hpr⟩
    · exact .inl hr
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact ClosureInvL.leave hcl hs' hpr
      · exact .inr ⟨p, hp, hpr⟩

/-- The state in hand is new: add it, and its epsilon successors `Q` wait. -/
theorem ClosureInvL.add {nfa : NFA} {lookHave : LookSet} {cap : Nat} {V0 : List StateID}
    {sid : StateID} {ns : SparseSet} {s : StateID} {P Q : List StateID}
    (h : ClosureInvL nfa lookHave cap V0 sid ns (s :: P)) (hcap : cap ≤ StateID.LIMIT)
    (hnm : s ∉ members ns) (hQ : ∀ y, nfa.EpsStepL lookHave s y ↔ y ∈ Q)
    (hQlt : ∀ y ∈ Q, y.asUsize < cap) :
    ClosureInvL nfa lookHave cap V0 sid (ns.add s) (Q ++ P) := by
  have hs_lt : s.asUsize < cap := h.pend_lt s (List.mem_cons_self ..)
  obtain ⟨hwf', hmem⟩ := SparseSet.add_wf h.wf hcap hs_lt hnm
  have hsR : nfa.EpsReachL lookHave (· ∈ V0) sid s := by
    rcases h.pend s (List.mem_cons_self ..) with h1 | h1
    · exact absurd h1 hnm
    · exact h1
  have hsV0 : s ∉ V0 := hsR.not_tgt
  have sub : ∀ x, x ∈ members ns → x ∈ members (ns.add s) := by
    intro x hx; rw [hmem]; exact List.mem_append_left _ hx
  have hs_in : s ∈ members (ns.add s) := by rw [hmem]; simp
  refine ⟨hwf', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨new, hnew⟩ := h.pre
    exact ⟨new ++ [s], by rw [hmem, hnew, List.append_assoc]⟩
  · intro x hx hx0
    rw [hmem] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h.sound x hx hx0
    · rcases List.mem_singleton.mp hx with rfl; exact hsR
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact hQlt p hp
    · exact h.pend_lt p (List.mem_cons_of_mem _ hp)
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · by_cases hp0 : p ∈ V0
      · left; apply sub
        obtain ⟨new, hnew⟩ := h.pre
        rw [hnew]; exact List.mem_append_left _ hp0
      · right; exact hsR.snoc ((hQ p).mpr hp) hp0
    · rcases h.pend p (List.mem_cons_of_mem _ hp) with h1 | h1
      · exact .inl (sub p h1)
      · exact .inr h1
  · intro x hx hx0 y hy
    rw [hmem] at hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases h.closed x hx hx0 y hy with h1 | h1
      · exact .inl (sub y h1)
      · rcases List.mem_cons.mp h1 with rfl | h1
        · exact .inl hs_in
        · exact .inr (List.mem_append_right _ h1)
    · rcases List.mem_singleton.mp hx with rfl
      exact .inr (List.mem_append_left _ ((hQ y).mp hy))
  · intro r hr
    rcases h.complete r hr with h1 | ⟨p, hp, hpr⟩
    · exact .inl (sub r h1)
    · rcases List.mem_cons.mp hp with rfl | hp
      · cases hpr with
        | refl _ _ => exact .inl hs_in
        | step _ b _ _ hab t => exact .inr ⟨b, List.mem_append_left _ ((hQ b).mp hab), t⟩
      · exact .inr ⟨p, List.mem_append_right _ hp, hpr⟩


/-- A `forIn` over `Loop` in `Id` ends in a state meeting `Q` if every turn from a state meeting `Pr` either
stops in `Q` or continues in `Pr` and `r`, a well-founded relation. -/
theorem loop_inv {σ : Type} (r : σ → σ → Prop) (hr : WellFounded r) (Pr Q : σ → Prop)
    (F : Unit → σ → Id (ForInStep σ))
    (hF : ∀ s, Pr s → match F () s with | .done s' => Q s' | .yield s' => Pr s' ∧ r s' s) :
    ∀ b, Pr b → Q (forIn (m := Id) Lean.Loop.mk b F) := by
  intro b
  induction b using hr.induction with
  | _ b ih =>
  intro hb
  simp only [ForIn.forIn]
  rw [Lean.Loop.forIn_eq_of_monadTail]
  have h := hF b hb
  revert h
  generalize F () b = x
  cases x with
  | done s' => exact id
  | yield s' => exact fun h => ih s' h.2 h.1

theorem Stack.push_items (s : Stack) (x : StateID) : (s.push x).items = s.items.push x := by
  unfold Stack.push Stack.reserve; split <;> rfl

theorem Stack.extend_items (s : Stack) (xs : Array StateID) : (s.extend xs).items = s.items ++ xs := by
  unfold Stack.extend Stack.reserve; split <;> rfl

theorem Stack.pop_items (s : Stack) : s.pop.items = s.items.pop := rfl

theorem insert_new (s : SparseSet) (x : StateID) (h : s.contains x = false) :
    s.insert x = (s.add x, true) := by
  unfold SparseSet.insert; simp [h]

theorem insert_old (s : SparseSet) (x : StateID) (h : s.contains x = true) :
    s.insert x = (s, false) := by
  unfold SparseSet.insert; simp [h]

theorem arr_rev_cons {α : Type} [Inhabited α] (a : Array α) (h : a.size ≠ 0) :
    a.toList.reverse = a[a.size - 1]! :: a.pop.toList.reverse := by
  have hl : a.toList ≠ [] := by simpa using h
  have h1 : a.toList = a.toList.dropLast ++ [a.toList.getLast hl] := (List.dropLast_concat_getLast hl).symm
  rw [Array.toList_pop]
  have h2 : a[a.size - 1]! = a.toList.getLast hl := by
    rw [getElem!_pos a (a.size - 1) (by omega), List.getLast_eq_getElem]
    simp
  rw [h2]
  simpa using congrArg List.reverse h1


/-- The body of `epsilonClosure`'s inner `repeat` (copied): the state is the stack, the set, and the state in hand. -/
def ecIn (nfa : NFA) (lookHave : LookSet) (s : Stack × SparseSet × StateID) :
    ForInStep (Stack × SparseSet × StateID) :=
  if (!(s.2.1.insert s.2.2).2) = true then ForInStep.done (s.1, (s.2.1.insert s.2.2).1, s.2.2)
  else
    match nfa.state s.2.2 with
    | .byteRange _ => ForInStep.done (s.1, (s.2.1.insert s.2.2).1, s.2.2)
    | .sparse _ => ForInStep.done (s.1, (s.2.1.insert s.2.2).1, s.2.2)
    | .fail => ForInStep.done (s.1, (s.2.1.insert s.2.2).1, s.2.2)
    | .match _ => ForInStep.done (s.1, (s.2.1.insert s.2.2).1, s.2.2)
    | .look look nxt =>
      if (!lookHave.contains look) = true then ForInStep.done (s.1, (s.2.1.insert s.2.2).1, s.2.2)
      else ForInStep.yield (s.1, (s.2.1.insert s.2.2).1, nxt)
    | .union alternates =>
      match alternates[0]? with
      | none => ForInStep.done (s.1, (s.2.1.insert s.2.2).1, s.2.2)
      | some first =>
        ForInStep.yield (s.1.extend (alternates.extract 1).reverse, (s.2.1.insert s.2.2).1, first)
    | .binaryUnion alt1 alt2 => ForInStep.yield (s.1.push alt2, (s.2.1.insert s.2.2).1, alt1)
    | .capture nxt _ _ _ => ForInStep.yield (s.1, (s.2.1.insert s.2.2).1, nxt)

/-- `epsilonClosure`'s inner `repeat`, run from a state. -/
def ecInner (nfa : NFA) (lookHave : LookSet) (s : Stack × SparseSet × StateID) : Stack × SparseSet × StateID :=
  forIn (m := Id) Lean.Loop.mk s fun _ s => ecIn nfa lookHave s

/-- The body of `epsilonClosure`'s `while` (copied). -/
def ecOut (nfa : NFA) (lookHave : LookSet) (s : Stack × SparseSet) : ForInStep (Stack × SparseSet) :=
  if h : s.1.items.size > 0 then
    ForInStep.yield ((ecInner nfa lookHave (s.1.pop, s.2, s.1.items[s.1.items.size - 1])).1,
      (ecInner nfa lookHave (s.1.pop, s.2, s.1.items[s.1.items.size - 1])).2.1)
  else ForInStep.done (s.1, s.2)

theorem epsilonClosure_eq (nfa : NFA) (sid : StateID) (lookHave : LookSet) (stack : Stack) (set : SparseSet) :
    epsilonClosure nfa sid lookHave stack set =
      if (!(nfa.state sid).isEpsilon) = true then (stack, (set.insert sid).1)
      else forIn (m := Id) Lean.Loop.mk (stack.push sid, set) fun _ s => ecOut nfa lookHave s := by
  unfold epsilonClosure
  simp only [Id.run, bind, pure]
  split
  · rfl
  · rfl


theorem ecIn_spec (nfa : NFA) (lookHave : LookSet) (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT)
    (V0 : List StateID) (sid : StateID) (stk : Stack) (set : SparseSet) (id : StateID) (P : List StateID)
    (hci : ClosureInvL nfa lookHave nfa.states.size V0 sid set (id :: P))
    (hs : stk.items.toList.reverse = P) :
    match ecIn nfa lookHave (stk, set, id) with
    | .done s' => ∃ P', ClosureInvL nfa lookHave nfa.states.size V0 sid s'.2.1 P' ∧
        s'.1.items.toList.reverse = P' ∧
        ((s'.2.1.len = set.len ∧ s'.1.items = stk.items) ∨ set.len < s'.2.1.len)
    | .yield s' => ∃ P', ClosureInvL nfa lookHave nfa.states.size V0 sid s'.2.1 (s'.2.2 :: P') ∧
        s'.1.items.toList.reverse = P' ∧ set.len < s'.2.1.len := by
  have hid : id.asUsize < nfa.states.size := hci.pend_lt id (List.mem_cons_self ..)
  by_cases hc : set.contains id = true
  · simp only [ecIn, insert_old _ _ hc]
    exact ⟨P, hci.skip ((SparseSet.contains_iff hci.wf id).mp hc), hs, Or.inl ⟨rfl, rfl⟩⟩
  · have hc' : set.contains id = false := by simpa using hc
    have hnm : id ∉ members set := fun h => hc ((SparseSet.contains_iff hci.wf id).mpr h)
    have hlen : (set.add id).len = set.len + 1 :=
      Nfa.Thompson.SparseSet.add_len set id (by
        have := hci.wf.len_lt hid hnm
        have := hci.wf.1
        unfold SparseSet.capacity; omega)
    have hlt : set.len < (set.add id).len := by omega
    have hQlt : ∀ y ∈ (nfa.state id).succs, y.asUsize < nfa.states.size := hwf.succs_lt id hid
    have term : (∀ y, ¬ nfa.EpsStepL lookHave id y) →
        ∃ P', ClosureInvL nfa lookHave nfa.states.size V0 sid (set.add id) P' ∧
          stk.items.toList.reverse = P' ∧ ((set.add id).len = set.len ∧ stk.items = stk.items ∨
            set.len < (set.add id).len) :=
      fun hno => ⟨P, by
        simpa using hci.add (Q := []) hsz hnm (fun y => ⟨fun h => absurd h (hno y), nofun⟩) (by simp),
        hs, Or.inr (by omega)⟩
    have recur : ∀ (nx : StateID) (Q P1 : List StateID),
        (∀ y, nfa.EpsStepL lookHave id y ↔ y ∈ Q) → (∀ y ∈ Q, y.asUsize < nfa.states.size) →
        nx :: P1 = Q ++ P →
        ClosureInvL nfa lookHave nfa.states.size V0 sid (set.add id) (nx :: P1) :=
      fun nx Q P1 hq hqlt he => by rw [he]; exact hci.add hsz hnm hq hqlt
    cases hst : nfa.state id with
    | byteRange t =>
      simp only [ecIn, insert_new _ _ hc', hst]
      exact term (fun y hy => by simp [NFA.EpsStepL, hst] at hy)
    | sparse t =>
      simp only [ecIn, insert_new _ _ hc', hst]
      exact term (fun y hy => by simp [NFA.EpsStepL, hst] at hy)
    | fail =>
      simp only [ecIn, insert_new _ _ hc', hst]
      exact term (fun y hy => by simp [NFA.EpsStepL, hst] at hy)
    | «match» p =>
      simp only [ecIn, insert_new _ _ hc', hst]
      exact term (fun y hy => by simp [NFA.EpsStepL, hst] at hy)
    | look l nxt =>
      by_cases hl : lookHave.contains l = true
      · simp only [ecIn, insert_new _ _ hc', hst, hl]
        refine ⟨P, recur nxt [nxt] P (fun y => by simp [NFA.EpsStepL, hst, hl, eq_comm]) ?_ (by simp), hs, hlt⟩
        intro y hy; simp at hy; subst hy; exact hQlt y (by simp [hst, Nfa.Thompson.State.succs])
      · have hl' : lookHave.contains l = false := by simpa using hl
        simp only [ecIn, insert_new _ _ hc', hst, hl']
        exact term (fun y hy => by simp [NFA.EpsStepL, hst, hl'] at hy)
    | union alts =>
      cases h0 : alts[0]? with
      | none =>
        simp only [ecIn, insert_new _ _ hc', hst, h0]
        refine term (fun y hy => ?_)
        have : alts = #[] := by
          rcases alts with ⟨_ | ⟨a, l⟩⟩
          · rfl
          · simp at h0
        simp [NFA.EpsStepL, hst, this] at hy
      | some first =>
        have hext : alts.toList = first :: (alts.extract 1).toList := by
          rcases alts with ⟨_ | ⟨a, l⟩⟩
          · simp at h0
          · simp at h0; subst h0; simp
        simp only [ecIn, insert_new _ _ hc', hst, h0]
        refine ⟨(alts.extract 1).toList ++ P, recur first alts.toList _ (fun y => by simp [NFA.EpsStepL, hst]) ?_
          (by rw [hext]; rfl), ?_, hlt⟩
        · intro y hy; apply hQlt y; simpa [hst, Nfa.Thompson.State.succs] using hy
        · simp [Stack.extend_items, hs]
    | binaryUnion a b =>
      simp only [ecIn, insert_new _ _ hc', hst]
      refine ⟨b :: P, recur a [a, b] (b :: P) (fun y => by simp [NFA.EpsStepL, hst]) ?_ (by simp),
        by simp [Stack.push_items, hs], hlt⟩
      intro y hy; apply hQlt y; simp [hst, Nfa.Thompson.State.succs] at hy ⊢; exact hy
    | capture nxt p g sl =>
      simp only [ecIn, insert_new _ _ hc', hst]
      refine ⟨P, recur nxt [nxt] P (fun y => by simp [NFA.EpsStepL, hst, eq_comm]) ?_ (by simp), hs, hlt⟩
      intro y hy; simp at hy; subst hy; exact hQlt y (by simp [hst, Nfa.Thompson.State.succs])


theorem ecInner_spec (nfa : NFA) (lookHave : LookSet) (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT)
    (V0 : List StateID) (sid : StateID) (st0 : Stack × SparseSet × StateID) (P : List StateID)
    (h0 : ClosureInvL nfa lookHave nfa.states.size V0 sid st0.2.1 (st0.2.2 :: P))
    (hs0 : st0.1.items.toList.reverse = P) :
    ∃ P', ClosureInvL nfa lookHave nfa.states.size V0 sid (ecInner nfa lookHave st0).2.1 P' ∧
      (ecInner nfa lookHave st0).1.items.toList.reverse = P' ∧
      (((ecInner nfa lookHave st0).2.1.len = st0.2.1.len ∧ (ecInner nfa lookHave st0).1.items = st0.1.items) ∨
        st0.2.1.len < (ecInner nfa lookHave st0).2.1.len) := by
  let rel : Stack × SparseSet × StateID → Prop := fun s =>
    (s.2.1.len = st0.2.1.len ∧ s.1.items = st0.1.items) ∨ st0.2.1.len < s.2.1.len
  refine loop_inv (fun s' s => nfa.states.size - s'.2.1.len < nfa.states.size - s.2.1.len)
    (InvImage.wf (fun s : Stack × SparseSet × StateID => nfa.states.size - s.2.1.len) Nat.lt_wfRel.wf)
    (fun s => ∃ P, ClosureInvL nfa lookHave nfa.states.size V0 sid s.2.1 (s.2.2 :: P) ∧
      s.1.items.toList.reverse = P ∧ rel s)
    (fun s => ∃ P', ClosureInvL nfa lookHave nfa.states.size V0 sid s.2.1 P' ∧ s.1.items.toList.reverse = P' ∧ rel s)
    _ ?_ st0 ⟨P, h0, hs0, Or.inl ⟨rfl, rfl⟩⟩
  rintro ⟨stk, set, id⟩ ⟨P1, hci, hs, hrel⟩
  have key := ecIn_spec nfa lookHave hwf hsz V0 sid stk set id P1 hci hs
  have hlenle := hci.wf.2.2.1
  dsimp only
  generalize ecIn nfa lookHave (stk, set, id) = x at key ⊢
  cases x with
  | done s' =>
    obtain ⟨P', h1, h2, h3⟩ := key
    refine ⟨P', h1, h2, ?_⟩
    simp only [rel] at hrel ⊢
    rcases hrel with ⟨ha, hb⟩ | hrel <;> rcases h3 with ⟨hc, hd⟩ | h3 <;> first | omega | (left; exact ⟨by omega, by rw [hd, hb]⟩)
  | yield s' =>
    obtain ⟨P', h1, h2, h3⟩ := key
    have := h1.wf.2.2.1
    refine ⟨⟨P', h1, h2, ?_⟩, by omega⟩
    simp only [rel] at hrel ⊢
    right; omega


theorem ecOuter_spec (nfa : NFA) (lookHave : LookSet) (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT)
    (V0 : List StateID) (sid : StateID) (st0 : Stack × SparseSet) (P : List StateID)
    (h0 : ClosureInvL nfa lookHave nfa.states.size V0 sid st0.2 P) (hs0 : st0.1.items.toList.reverse = P) :
    ClosureInvL nfa lookHave nfa.states.size V0 sid
        (forIn (m := Id) Lean.Loop.mk st0 fun _ s => ecOut nfa lookHave s).2 [] ∧
      (forIn (m := Id) Lean.Loop.mk st0 fun _ s => ecOut nfa lookHave s).1.items = #[] := by
  refine loop_inv (fun s' s => Prod.Lex (· < ·) (· < ·) (nfa.states.size - s'.2.len, s'.1.items.size)
      (nfa.states.size - s.2.len, s.1.items.size))
    (InvImage.wf (fun s : Stack × SparseSet => (nfa.states.size - s.2.len, s.1.items.size))
      (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf)
    (fun s => ∃ P, ClosureInvL nfa lookHave nfa.states.size V0 sid s.2 P ∧ s.1.items.toList.reverse = P)
    (fun s => ClosureInvL nfa lookHave nfa.states.size V0 sid s.2 [] ∧ s.1.items = #[])
    _ ?_ st0 ⟨P, h0, hs0⟩
  rintro ⟨stk, set⟩ ⟨P1, hci, hs⟩
  dsimp only
  by_cases hh : stk.items.size > 0
  · have hne : stk.items.size ≠ 0 := by omega
    simp only [ecOut, hh, dite_true]
    have hP : P1 = stk.items[stk.items.size - 1] :: stk.pop.items.toList.reverse := by
      rw [← hs, arr_rev_cons stk.items hne, getElem!_pos stk.items (stk.items.size - 1) (by omega)]
      rfl
    subst hP
    obtain ⟨P', h1, h2, h3⟩ := ecInner_spec nfa lookHave hwf hsz V0 sid
      (stk.pop, set, stk.items[stk.items.size - 1]) _ hci rfl
    refine ⟨⟨P', h1, h2⟩, ?_⟩
    have hle := hci.wf.2.2.1
    have hle' := h1.wf.2.2.1
    rw [Prod.lex_def]
    simp only [Stack.pop_items] at h3 ⊢
    rcases h3 with ⟨ha, hb⟩ | hlt
    · right; refine ⟨by omega, ?_⟩; rw [hb]; simp; omega
    · left; omega
  · have h0 : stk.items.size = 0 := by omega
    have : stk.items = #[] := Array.eq_empty_of_size_eq_zero h0
    simp only [ecOut, hh, dite_false]
    refine ⟨?_, this⟩
    have hP : P1 = [] := by rw [← hs, this]; rfl
    subst hP; exact hci


theorem closure_init (nfa : NFA) (lookHave : LookSet) (set : SparseSet) (sid : StateID)
    (hset : set.Wf nfa.states.size) (hsid : sid.asUsize < nfa.states.size) :
    ClosureInvL nfa lookHave nfa.states.size (members set) sid set [sid] where
  wf := hset
  pre := ⟨[], by simp⟩
  sound := fun x hx hx0 => absurd hx hx0
  pend_lt := fun p hp => by simp at hp; subst hp; exact hsid
  pend := fun p hp => by
    simp at hp; subst hp
    by_cases h : p ∈ members set
    · exact .inl h
    · exact .inr (.refl p h)
  closed := fun x hx hx0 => absurd hx hx0
  complete := fun r hr => .inr ⟨sid, List.mem_cons_self .., hr⟩

theorem closure_concl (nfa : NFA) (lookHave : LookSet) (set ns : SparseSet) (sid : StateID)
    (h : ClosureInvL nfa lookHave nfa.states.size (members set) sid ns []) :
    ns.Wf nfa.states.size ∧ ∃ new, members ns = members set ++ new ∧
      (∀ r, r ∈ new ↔ nfa.EpsReachL lookHave (· ∈ members set) sid r) ∧
      (∀ x ∈ new, ∀ y, nfa.EpsStepL lookHave x y → y ∈ members ns) := by
  refine ⟨h.wf, ?_⟩
  obtain ⟨new, hnew⟩ := h.pre
  have hnd := h.wf.nodup
  rw [hnew] at hnd
  have hdis : ∀ x ∈ new, x ∉ members set := fun x hx hx0 =>
    (List.nodup_append.mp hnd).2.2 x hx0 x hx rfl
  refine ⟨new, hnew, fun r => ⟨fun hr => ?_, fun hr => ?_⟩, fun x hx y hxy => ?_⟩
  · exact h.sound r (by rw [hnew]; exact List.mem_append_right _ hr) (hdis r hr)
  · rcases h.complete r hr with h1 | ⟨p, hp, _⟩
    · rw [hnew] at h1
      rcases List.mem_append.mp h1 with h2 | h2
      · exact absurd h2 hr.not_tgt
      · exact h2
    · exact absurd hp (by simp)
  · have hx' : x ∈ members ns := by rw [hnew]; exact List.mem_append_right _ hx
    rcases h.closed x hx' (hdis x hx) y hxy with h1 | h1
    · exact h1
    · exact absurd h1 (by simp)

/-- primary-spec (regex-automata): the lazy DFA's epsilon closure adds exactly the states reachable from `sid` that were
not in the set, closed under epsilon steps.
The DFA's epsilon closure adds exactly the states `EpsReachL` reaches from `sid` that were not in the set, and
the new members are closed under `EpsStepL`. After lean-regex's `UpperInv` and `LowerInvStep`
(`correctness/RegexCorrectness/VM/EpsilonClosure/Lemmas.lean`), as `PikeVM.epsilonClosure_spec` is. -/
theorem epsilonClosure_spec (nfa : NFA) (lookHave : LookSet) (stack : Stack) (set : SparseSet) (sid : StateID)
    (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT) (hset : set.Wf nfa.states.size)
    (hstack : stack.items = #[]) (hsid : sid.asUsize < nfa.states.size) :
    (epsilonClosure nfa sid lookHave stack set).2.Wf nfa.states.size ∧
      (epsilonClosure nfa sid lookHave stack set).1.items = #[] ∧
      ∃ new, SparseSet.members (epsilonClosure nfa sid lookHave stack set).2 = SparseSet.members set ++ new ∧
        (∀ r, r ∈ new ↔ nfa.EpsReachL lookHave (· ∈ SparseSet.members set) sid r) ∧
        (∀ x ∈ new, ∀ y, nfa.EpsStepL lookHave x y →
          y ∈ SparseSet.members (epsilonClosure nfa sid lookHave stack set).2) := by
  rw [epsilonClosure_eq]
  have hinit := closure_init nfa lookHave set sid hset hsid
  by_cases he : (!(nfa.state sid).isEpsilon) = true
  · simp only [he, ite_true]
    have hno : ∀ y, ¬ nfa.EpsStepL lookHave sid y := by
      intro y hy
      have : (nfa.state sid).isEpsilon = false := by simpa using he
      revert hy this
      unfold NFA.EpsStepL
      cases nfa.state sid <;> simp [Nfa.Thompson.State.isEpsilon]
    by_cases hc : set.contains sid = true
    · rw [insert_old _ _ hc]
      have := closure_concl nfa lookHave set set sid (hinit.skip ((SparseSet.contains_iff hset sid).mp hc))
      exact ⟨this.1, hstack, this.2⟩
    · have hc' : set.contains sid = false := by simpa using hc
      rw [insert_new _ _ hc']
      have hnm : sid ∉ members set := fun h => hc ((SparseSet.contains_iff hset sid).mpr h)
      have := closure_concl nfa lookHave set _ sid (by
        simpa using hinit.add (Q := []) hsz hnm (fun y => ⟨fun h => absurd h (hno y), nofun⟩) (by simp))
      exact ⟨this.1, hstack, this.2⟩
  · simp only [he]
    have hP : (stack.push sid).items.toList.reverse = [sid] := by simp [Stack.push_items, hstack]
    have := ecOuter_spec nfa lookHave hwf hsz (members set) sid (stack.push sid, set) [sid] hinit hP
    have h2 := closure_concl nfa lookHave set _ sid this.1
    exact ⟨h2.1, this.2, h2.2⟩


/-- info: 'Leangrep.RegexAutomata.Util.Determinize.epsilonClosure_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms epsilonClosure_spec


theorem epsStepL_iff (nfa : NFA) (hay : ByteArray) (hs pos : Nat) (lookHave : LookSet) (a b : StateID)
    (hlook : ∀ q l n, nfa.state q = .look l n →
      (lookHave.contains l = true ↔ nfa.lookMatcher.matches l hay pos hs = true)) :
    nfa.EpsStepL lookHave a b ↔ nfa.EpsStep hay hs pos a b := by
  rw [NFA.epsStep_iff]
  unfold NFA.EpsStepL
  cases hst : nfa.state a with
  | look l next => simp only [hlook a l next hst]
  | _ => rfl

theorem epsReachL_iff (nfa : NFA) (hay : ByteArray) (hs pos : Nat) (lookHave : LookSet) (S : StateID → Prop)
    (a b : StateID)
    (hlook : ∀ q l n, nfa.state q = .look l n →
      (lookHave.contains l = true ↔ nfa.lookMatcher.matches l hay pos hs = true)) :
    nfa.EpsReachL lookHave S a b ↔ nfa.EpsReach hay hs pos S a b := by
  constructor
  · intro h
    induction h with
    | refl a ha => exact .refl a ha
    | step a b c ha hab _ ih => exact .step a b c ha ((epsStepL_iff nfa hay hs pos lookHave a b hlook).mp hab) ih
  · intro h
    induction h with
    | refl a ha => exact .refl a ha
    | step a b c ha hab _ ih => exact .step a b c ha ((epsStepL_iff nfa hay hs pos lookHave a b hlook).mpr hab) ih


/-- info: 'Leangrep.RegexAutomata.Util.Determinize.epsReachL_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms epsReachL_iff

end Leangrep.RegexAutomata.Util.Determinize
namespace Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexAutomata (StateID PatternID MatchKind)
open Leangrep.RegexSyntax.Hir (LookSet)
open Leangrep.RegexAutomata.Nfa.Thompson (NFA)
open Leangrep.RegexAutomata.Util (SparseSet SparseSets)

/-! ## Definitions for the tasks P20.17c3 to P20.17c8 (`next_rep`'s pieces, session 315) -/

/-- `next`'s head (the code before the look-behind facts, up to the swap), copied as a function of the two cleared
sets and the stack: the sets and the stack `next` hands to its tail (`nextTail`). `set1` is the state's IDs inserted
in order into the first cleared set; when a look-around the state needs became true with the unit, the closure of
each of them is taken again with the grown `lookHave` into the second, which then becomes `set1`. -/
def headOf (nfa : NFA) (S : State) (u : Alphabet.Unit) (A1 A2 : SparseSet) (stack : Stack) :
    SparseSet × SparseSet × Stack :=
  let set1 := S.iterNfaStateIds.foldl (fun s x => (s.insert x).1) A1
  if S.lookNeed.isEmpty then (set1, A2, stack) else
  let lookHave := lookAfter nfa S u
  if (lookHave.subtract S.lookHave |>.intersect S.lookNeed).isEmpty then (set1, A2, stack)
  else
    let r := set1.iter.foldl (fun (p : Stack × SparseSet) id => epsilonClosure nfa id lookHave p.1 p.2) (stack, A2)
    (r.2, set1.clear, r.1)

/-- The look-behind facts `nextTail` gives its builder before the loop (its first three `if`s), copied. -/
def tailBuilder (nfa : NFA) (unit : Alphabet.Unit) (emptyBuilder : StateBuilderEmpty) : StateBuilderMatches := Id.run do
  let rev := nfa.isReverse
  let lookm := nfa.lookMatcher
  let lookSetAny := nfa.lookSetAny
  let mut builder := emptyBuilder.intoMatches
  if lookSetAny.containsAnchorLine && unit.isByte lookm.getLineTerminator then
    builder := builder.setLookHave (·.insert .startLF)
  if lookSetAny.containsAnchorCrlf
      && ((rev && unit.isByte '\r'.toUInt8) || (!rev && unit.isByte '\n'.toUInt8)) then
    builder := builder.setLookHave (·.insert .startCRLF)
  if lookSetAny.containsWord && !unit.isWordByte then
    builder := builder.setLookHave (·.insert .wordStartHalfAscii |>.insert .wordStartHalfUnicode)
  return builder

/-- `nextTail`'s step loop, copied: from the builder `builder` (the look-behind facts), the states of `set1` in order,
up to the first match state (leftmost-first stops there): a match state adds its pattern ID, a byte range or sparse
state that matches the unit takes the closure of its target (with the builder's `lookHave`) into `set2`. -/
def nextLoop (nfa : NFA) (matchKind : MatchKind) (unit : Alphabet.Unit) (set1 : SparseSet)
    (builder : StateBuilderMatches) (stack : Stack) (set2 : SparseSet) : StateBuilderMatches × Stack × SparseSet :=
  Id.run do
  let mut set2 := set2
  let mut stack := stack
  let mut builder := builder
  for nfaId in set1.iter do
    match nfa.state nfaId with
    | .union .. | .binaryUnion .. | .fail | .look .. | .capture .. => pure ()
    | .match pid =>
      builder := builder.addMatchPatternId pid
      if !matchKind.continuePastFirstMatch then break
    | .byteRange trans =>
      if trans.matchesUnit unit then
        let (st, s2) := epsilonClosure nfa trans.next builder.lookHave stack set2
        stack := st
        set2 := s2
    | .sparse sparse =>
      if let some nxt := sparse.matchesUnit unit then
        let (st, s2) := epsilonClosure nfa nxt builder.lookHave stack set2
        stack := st
        set2 := s2
  return (builder, stack, set2)

/-- `nextTail`'s end, copied: the look-behind flags for a state with NFA states, then `addNfaStates`. -/
def tailFinish (nfa : NFA) (unit : Alphabet.Unit) (set1 : SparseSet) (builder : StateBuilderMatches)
    (stack : Stack) (set2 : SparseSet) : StateBuilderNFA × SparseSets × Stack := Id.run do
  let rev := nfa.isReverse
  let lookSetAny := nfa.lookSetAny
  let mut builder := builder
  if !set2.isEmpty then
    if lookSetAny.containsWord && unit.isWordByte then
      builder := builder.setIsFromWord
    if lookSetAny.containsAnchorCrlf
        && ((rev && unit.isByte '\n'.toUInt8) || (!rev && unit.isByte '\r'.toUInt8)) then
      builder := builder.setIsHalfCrlf
  let builderNfa := addNfaStates nfa set2 builder.intoNfa
  return (builderNfa, ⟨set1, set2⟩, stack)

/-- The NFA states `q` steps to on `unit` when `nextLoop` passes them to `epsilonClosure`: the target of a byte range
or sparse state that matches the unit, and none for any other state. -/
def stepTargets (nfa : NFA) (unit : Alphabet.Unit) (q : StateID) : List StateID :=
  match nfa.state q with
  | .byteRange trans => if trans.matchesUnit unit then [trans.next] else []
  | .sparse sparse => (sparse.matchesUnit unit).toList
  | _ => []

/-- `Blocks nfa lh roots V0 V`: the list `V` is `V0` followed, root by root, by the closure of each root (`epsilonClosure`
with the look-arounds `lh`): the new members are exactly the states `NFA.EpsReachL` reaches from the root without
passing a member so far, and every new member's `EpsStepL` successors are members. The order inside a block is not
fixed (`epsilonClosure_spec` does not fix it); the order of the blocks is. -/
inductive Blocks (nfa : NFA) (lh : LookSet) : List StateID → List StateID → List StateID → Prop
  | nil (V : List StateID) : Blocks nfa lh [] V V
  | cons (r : StateID) (rs : List StateID) (V new W : List StateID)
      (hnew : ∀ x, x ∈ new ↔ nfa.EpsReachL lh (· ∈ V) r x)
      (hcl : ∀ x ∈ new, ∀ y, nfa.EpsStepL lh x y → y ∈ V ++ new)
      (t : Blocks nfa lh rs (V ++ new) W) : Blocks nfa lh (r :: rs) V W

/-- `nextTail` is its three parts in turn. -/
theorem nextTail_eq (nfa : NFA) (kind : MatchKind) (unit : Alphabet.Unit) (E : StateBuilderEmpty)
    (set1 set2 : SparseSet) (stack : Stack) :
    nextTail nfa kind unit E set1 set2 stack =
      tailFinish nfa unit set1 (nextLoop nfa kind unit set1 (tailBuilder nfa unit E) stack set2).1
        (nextLoop nfa kind unit set1 (tailBuilder nfa unit E) stack set2).2.1
        (nextLoop nfa kind unit set1 (tailBuilder nfa unit E) stack set2).2.2 := by
  simp only [nextTail, nextLoop, tailBuilder, tailFinish, Id.run_bind, Id.run_pure]
  split <;> split <;> split <;> rfl

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.nextTail_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nextTail_eq

end Leangrep.RegexAutomata.Util.Determinize
namespace Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexAutomata (StateID PatternID MatchKind)
open Leangrep.RegexSyntax.Hir (LookSet)
open Leangrep.RegexAutomata.Nfa.Thompson (NFA)
open Leangrep.RegexAutomata.Util (SparseSet SparseSets)

/-! ## P20.17c3: `epsilonClosure_congr` (session 316) -/

/-- The body of `ecIn` after the state in hand was added to the set (`ns`): its `match` on the NFA state. -/
def ecNew (nfa : NFA) (lookHave : LookSet) (stk : Stack) (ns : SparseSet) (id : StateID) :
    ForInStep (Stack × SparseSet × StateID) :=
  match nfa.state id with
  | .byteRange _ => ForInStep.done (stk, ns, id)
  | .sparse _ => ForInStep.done (stk, ns, id)
  | .fail => ForInStep.done (stk, ns, id)
  | .match _ => ForInStep.done (stk, ns, id)
  | .look look nxt =>
    if (!lookHave.contains look) = true then ForInStep.done (stk, ns, id)
    else ForInStep.yield (stk, ns, nxt)
  | .union alternates =>
    match alternates[0]? with
    | none => ForInStep.done (stk, ns, id)
    | some first => ForInStep.yield (stk.extend (alternates.extract 1).reverse, ns, first)
  | .binaryUnion alt1 alt2 => ForInStep.yield (stk.push alt2, ns, alt1)
  | .capture nxt _ _ _ => ForInStep.yield (stk, ns, nxt)

set_option linter.unusedSimpArgs false in
theorem ecIn_new (nfa : NFA) (lookHave : LookSet) (stk : Stack) (set : SparseSet) (id : StateID)
    (h : set.contains id = false) :
    ecIn nfa lookHave (stk, set, id) = ecNew nfa lookHave stk (set.add id) id := by
  simp only [ecIn, ecNew, insert_new _ _ h]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  all_goals (cases hst : nfa.state id <;> simp only [hst] <;> (try split) <;> first | rfl | simp_all)

/-- One step of `ecNew` on two stacks with the same items: both stop or both go on, the stacks keep the same
items (all below `cap`), and the next state is the same. -/
theorem ecNew_congr (nfa : NFA) (lookHave : LookSet) (hwf : nfa.WF) (stk stk' : Stack) (ns ns' : SparseSet)
    (id : StateID) (hid : id.asUsize < nfa.states.size) (hit : stk.items = stk'.items)
    (hlt : ∀ x ∈ stk.items, x.asUsize < nfa.states.size) :
    (ecNew nfa lookHave stk ns id = .done (stk, ns, id) ∧ ecNew nfa lookHave stk' ns' id = .done (stk', ns', id)) ∨
    (∃ stk2 stk2' nx, ecNew nfa lookHave stk ns id = .yield (stk2, ns, nx) ∧
      ecNew nfa lookHave stk' ns' id = .yield (stk2', ns', nx) ∧ stk2.items = stk2'.items ∧
      (∀ x ∈ stk2.items, x.asUsize < nfa.states.size) ∧ nx.asUsize < nfa.states.size) := by
  have hQlt : ∀ y ∈ (nfa.state id).succs, y.asUsize < nfa.states.size := hwf.succs_lt id hid
  cases hst : nfa.state id with
  | byteRange t => left; simp [ecNew, hst]
  | sparse t => left; simp [ecNew, hst]
  | fail => left; simp [ecNew, hst]
  | «match» p => left; simp [ecNew, hst]
  | look l nxt =>
    by_cases hl : lookHave.contains l = true
    · right
      simp only [ecNew, hst, hl]
      exact ⟨stk, stk', nxt, by simp, by simp, hit, hlt, hQlt nxt (by simp [hst, Nfa.Thompson.State.succs])⟩
    · left
      have hl' : lookHave.contains l = false := by simpa using hl
      simp [ecNew, hst, hl']
  | union alts =>
    cases h0 : alts[0]? with
    | none => left; simp [ecNew, hst, h0]
    | some first =>
      right
      simp only [ecNew, hst, h0]
      refine ⟨_, _, first, rfl, rfl, by simp [Stack.extend_items, hit], ?_, ?_⟩
      · intro x hx
        rw [Stack.extend_items] at hx
        rcases Array.mem_append.mp hx with hx | hx
        · exact hlt x hx
        · apply hQlt x
          have : x ∈ alts.extract 1 := by simpa using hx
          have h2 : x ∈ alts := by
            rcases Array.mem_iff_getElem.mp this with ⟨i, hi, rfl⟩
            simp only [Array.getElem_extract]
            exact Array.getElem_mem _
          simpa [hst, Nfa.Thompson.State.succs] using h2
      · apply hQlt
        have : first ∈ alts := by
          have := Array.mem_of_getElem? h0
          exact this
        simpa [hst, Nfa.Thompson.State.succs] using this
  | binaryUnion a b =>
    right
    simp only [ecNew, hst]
    refine ⟨_, _, a, rfl, rfl, by simp [Stack.push_items, hit], ?_, ?_⟩
    · intro x hx
      rw [Stack.push_items] at hx
      rcases Array.mem_push.mp hx with hx | rfl
      · exact hlt x hx
      · exact hQlt x (by simp [hst, Nfa.Thompson.State.succs])
    · exact hQlt a (by simp [hst, Nfa.Thompson.State.succs])
  | capture nxt p g sl =>
    right
    simp only [ecNew, hst]
    exact ⟨stk, stk', nxt, rfl, rfl, hit, hlt, hQlt nxt (by simp [hst, Nfa.Thompson.State.succs])⟩

/-- Two runs of the closure's loops are related: the same stack items (all below `cap`), two valid sets with the
same members, and the same state in hand (below `cap`). -/
structure CongRel (cap : Nat) (s s' : Stack × SparseSet × StateID) : Prop where
  items : s.1.items = s'.1.items
  lt_items : ∀ x ∈ s.1.items, x.asUsize < cap
  wf : s.2.1.Wf cap
  wf' : s'.2.1.Wf cap
  mem : SparseSet.members s.2.1 = SparseSet.members s'.2.1
  id_eq : s.2.2 = s'.2.2
  id_lt : s.2.2.asUsize < cap

/-- The same for the outer loop, which has no state in hand. -/
structure CongRelO (cap : Nat) (s s' : Stack × SparseSet) : Prop where
  items : s.1.items = s'.1.items
  lt_items : ∀ x ∈ s.1.items, x.asUsize < cap
  wf : s.2.Wf cap
  wf' : s'.2.Wf cap
  mem : SparseSet.members s.2 = SparseSet.members s'.2

/-- One turn of `ecIn` on two related states: both stop or both go on, with related states; the first run's set
only grows, and the stack keeps its items when it does not. -/
theorem ecIn_congr (nfa : NFA) (lookHave : LookSet) (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT)
    (s s' : Stack × SparseSet × StateID) (h : CongRel nfa.states.size s s') :
    (∃ a b, ecIn nfa lookHave s = .done a ∧ ecIn nfa lookHave s' = .done b ∧ CongRel nfa.states.size a b ∧
      ((a.2.1.len = s.2.1.len ∧ a.1.items = s.1.items) ∨ s.2.1.len < a.2.1.len)) ∨
    (∃ a b, ecIn nfa lookHave s = .yield a ∧ ecIn nfa lookHave s' = .yield b ∧ CongRel nfa.states.size a b ∧
      s.2.1.len < a.2.1.len) := by
  obtain ⟨stk, set, id⟩ := s
  obtain ⟨stk', set', id'⟩ := s'
  obtain ⟨hit, hlt, hw, hw', hm, hide, hidlt⟩ := h
  dsimp only at hit hlt hw hw' hm hide hidlt
  subst hide
  have hcc : set.contains id = set'.contains id := by
    apply Bool.eq_iff_iff.mpr
    rw [SparseSet.contains_iff hw, SparseSet.contains_iff hw', hm]
  by_cases hc : set.contains id = true
  · have hc2 : set'.contains id = true := by rw [← hcc]; exact hc
    left
    simp only [ecIn, insert_old _ _ hc, insert_old _ _ hc2]
    exact ⟨_, _, rfl, rfl, ⟨hit, hlt, hw, hw', hm, rfl, hidlt⟩, Or.inl ⟨rfl, rfl⟩⟩
  · have hc' : set.contains id = false := by simpa using hc
    have hc2 : set'.contains id = false := by rw [← hcc]; exact hc'
    have hnm : id ∉ SparseSet.members set := fun h => hc ((SparseSet.contains_iff hw id).mpr h)
    have hnm' : id ∉ SparseSet.members set' := hm ▸ hnm
    obtain ⟨hwa, hma⟩ := SparseSet.add_wf hw hsz hidlt hnm
    obtain ⟨hwa', hma'⟩ := SparseSet.add_wf hw' hsz hidlt hnm'
    have hlen : (set.add id).len = set.len + 1 := by
      have := congrArg List.length hma
      simpa [SparseSet.length_members] using this
    rw [ecIn_new _ _ _ _ _ hc', ecIn_new _ _ _ _ _ hc2]
    have hmm : SparseSet.members (set.add id) = SparseSet.members (set'.add id) := by rw [hma, hma', hm]
    rcases ecNew_congr nfa lookHave hwf stk stk' (set.add id) (set'.add id) id hidlt hit hlt with
      ⟨h1, h2⟩ | ⟨stk2, stk2', nx, h1, h2, hit2, hlt2, hnx⟩
    · left
      rw [h1, h2]
      exact ⟨_, _, rfl, rfl, ⟨hit, hlt, hwa, hwa', hmm, rfl, hidlt⟩, Or.inr (by simp only [hlen]; omega)⟩
    · right
      rw [h1, h2]
      exact ⟨_, _, rfl, rfl, ⟨hit2, hlt2, hwa, hwa', hmm, rfl, hnx⟩, by simp only [hlen]; omega⟩

/-- Two `forIn` loops over `Loop` in `Id`, with the same body, from related states, end in related states, if every
turn from related states either stops in related states or continues in related states and `r`, a well-founded
relation, on the first run. The two-run version of `loop_inv`. -/
theorem loop_rel {σ : Type} (r : σ → σ → Prop) (hr : WellFounded r) (R Q : σ → σ → Prop)
    (F : Unit → σ → Id (ForInStep σ))
    (hF : ∀ s s', R s s' →
      (∃ a b, F () s = .done a ∧ F () s' = .done b ∧ Q a b) ∨
      (∃ a b, F () s = .yield a ∧ F () s' = .yield b ∧ R a b ∧ r a s)) :
    ∀ b b', R b b' → Q (forIn (m := Id) Lean.Loop.mk b F) (forIn (m := Id) Lean.Loop.mk b' F) := by
  intro b
  induction b using hr.induction with
  | _ b ih =>
  intro b' hb
  simp only [ForIn.forIn]
  rw [Lean.Loop.forIn_eq_of_monadTail, Lean.Loop.forIn_eq_of_monadTail]
  rcases hF b b' hb with ⟨a, c, h1, h2, hq⟩ | ⟨a, c, h1, h2, hR, hrr⟩
  · rw [h1, h2]; exact hq
  · rw [h1, h2]; exact ih a hrr c hR

/-- The inner loop on two related states: related results, and the first run's set only grows, the stack keeping
its items when it does not. -/
theorem ecInner_congr (nfa : NFA) (lookHave : LookSet) (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT)
    (st0 st0' : Stack × SparseSet × StateID) (h0 : CongRel nfa.states.size st0 st0') :
    CongRel nfa.states.size (ecInner nfa lookHave st0) (ecInner nfa lookHave st0') ∧
      (((ecInner nfa lookHave st0).2.1.len = st0.2.1.len ∧ (ecInner nfa lookHave st0).1.items = st0.1.items) ∨
        st0.2.1.len < (ecInner nfa lookHave st0).2.1.len) := by
  let rel : Stack × SparseSet × StateID → Prop := fun s =>
    (s.2.1.len = st0.2.1.len ∧ s.1.items = st0.1.items) ∨ st0.2.1.len < s.2.1.len
  have := loop_rel (fun s' s : Stack × SparseSet × StateID => nfa.states.size - s'.2.1.len < nfa.states.size - s.2.1.len)
    (InvImage.wf (fun s : Stack × SparseSet × StateID => nfa.states.size - s.2.1.len) Nat.lt_wfRel.wf)
    (fun s s' => CongRel nfa.states.size s s' ∧ rel s)
    (fun s s' => CongRel nfa.states.size s s' ∧ rel s)
    (fun _ s => ecIn nfa lookHave s) ?_ st0 st0' ⟨h0, Or.inl ⟨rfl, rfl⟩⟩
  · exact this
  rintro s s' ⟨hc, hrel⟩
  have hlenle := hc.wf.2.2.1
  rcases ecIn_congr nfa lookHave hwf hsz s s' hc with ⟨a, b, h1, h2, hab, hp⟩ | ⟨a, b, h1, h2, hab, hp⟩
  · left
    refine ⟨a, b, h1, h2, hab, ?_⟩
    simp only [rel] at hrel ⊢
    rcases hrel with ⟨ha, hb⟩ | hrel <;> rcases hp with ⟨hc, hd⟩ | h3 <;>
      first | omega | (left; exact ⟨by omega, by rw [hd, hb]⟩)
  · right
    have := hab.wf.2.2.1
    refine ⟨a, b, h1, h2, ⟨hab, ?_⟩, by omega⟩
    simp only [rel] at hrel ⊢
    right; omega

theorem mem_of_mem_pop' {α : Type} (a : Array α) (x : α) (h : x ∈ a.pop) : x ∈ a := by
  rw [Array.mem_def, Array.toList_pop] at *
  exact (List.dropLast_sublist _).subset h

/-- One turn of `ecOut` on two related states: both stop, or both go on with related states and the first run's
measure (the states not in the set, then the stack's size) smaller. -/
theorem ecOut_congr (nfa : NFA) (lookHave : LookSet) (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT)
    (s s' : Stack × SparseSet) (h : CongRelO nfa.states.size s s') :
    (∃ a b, ecOut nfa lookHave s = .done a ∧ ecOut nfa lookHave s' = .done b ∧ CongRelO nfa.states.size a b) ∨
    (∃ a b, ecOut nfa lookHave s = .yield a ∧ ecOut nfa lookHave s' = .yield b ∧ CongRelO nfa.states.size a b ∧
      Prod.Lex (· < ·) (· < ·) (nfa.states.size - a.2.len, a.1.items.size)
        (nfa.states.size - s.2.len, s.1.items.size)) := by
  obtain ⟨stk, set⟩ := s
  obtain ⟨stk', set'⟩ := s'
  obtain ⟨hit, hlt, hw, hw', hm⟩ := h
  dsimp only at hit hlt hw hw' hm
  by_cases hh : stk.items.size > 0
  · have hh' : stk'.items.size > 0 := by rw [← hit]; exact hh
    have htop : stk.items[stk.items.size - 1] = stk'.items[stk'.items.size - 1] := by
      simp only [hit]
    have hne : stk.items.size ≠ 0 := by omega
    simp only [ecOut, hh, hh', dite_true]
    rw [← htop]
    have hc : CongRel nfa.states.size (stk.pop, set, stk.items[stk.items.size - 1])
        (stk'.pop, set', stk.items[stk.items.size - 1]) :=
      ⟨by simp only [Stack.pop_items, hit], fun x hx => hlt x (mem_of_mem_pop' _ x hx), hw, hw', hm, rfl,
        hlt _ (Array.getElem_mem _)⟩
    obtain ⟨hr, hp⟩ := ecInner_congr nfa lookHave hwf hsz _ _ hc
    right
    refine ⟨_, _, rfl, rfl, ⟨hr.items, hr.lt_items, hr.wf, hr.wf', hr.mem⟩, ?_⟩
    have hle := hw.2.2.1
    have hle' := hr.wf.2.2.1
    rw [Prod.lex_def]
    simp only [Stack.pop_items] at hp ⊢
    rcases hp with ⟨ha, hb⟩ | hlt
    · right; refine ⟨by omega, ?_⟩; rw [hb]; simp; omega
    · left; omega
  · have hh' : ¬ stk'.items.size > 0 := by rw [← hit]; exact hh
    left
    simp only [ecOut, hh, hh', dite_false]
    exact ⟨_, _, rfl, rfl, ⟨hit, hlt, hw, hw', hm⟩⟩

theorem epsilonClosure_congr (nfa : NFA) (lookHave : LookSet) (stack stack' : Stack) (set set' : SparseSet)
    (sid : StateID) (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT)
    (hset : set.Wf nfa.states.size) (hset' : set'.Wf nfa.states.size)
    (hmem : SparseSet.members set = SparseSet.members set')
    (hstack : stack.items = #[]) (hstack' : stack'.items = #[]) (hsid : sid.asUsize < nfa.states.size) :
    SparseSet.members (epsilonClosure nfa sid lookHave stack set).2 =
      SparseSet.members (epsilonClosure nfa sid lookHave stack' set').2 := by
  rw [epsilonClosure_eq, epsilonClosure_eq]
  by_cases he : (!(nfa.state sid).isEpsilon) = true
  · simp only [he, ite_true]
    have hcc : set.contains sid = set'.contains sid := by
      apply Bool.eq_iff_iff.mpr
      rw [SparseSet.contains_iff hset, SparseSet.contains_iff hset', hmem]
    by_cases hc : set.contains sid = true
    · have hc2 : set'.contains sid = true := by rw [← hcc]; exact hc
      rw [insert_old _ _ hc, insert_old _ _ hc2]
      exact hmem
    · have hc' : set.contains sid = false := by simpa using hc
      have hc2 : set'.contains sid = false := by rw [← hcc]; exact hc'
      have hnm : sid ∉ SparseSet.members set := fun h => hc ((SparseSet.contains_iff hset sid).mpr h)
      have hnm' : sid ∉ SparseSet.members set' := hmem ▸ hnm
      rw [insert_new _ _ hc', insert_new _ _ hc2]
      simp only
      rw [(SparseSet.add_wf hset hsz hsid hnm).2, (SparseSet.add_wf hset' hsz hsid hnm').2, hmem]
  · simp only [he]
    have := loop_rel (fun s' s : Stack × SparseSet => Prod.Lex (· < ·) (· < ·) (nfa.states.size - s'.2.len, s'.1.items.size)
        (nfa.states.size - s.2.len, s.1.items.size))
      (InvImage.wf (fun s : Stack × SparseSet => (nfa.states.size - s.2.len, s.1.items.size))
        (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf)
      (CongRelO nfa.states.size) (CongRelO nfa.states.size) (fun _ s => ecOut nfa lookHave s)
      (fun s s' hs => by
        rcases ecOut_congr nfa lookHave hwf hsz s s' hs with ⟨a, b, h1, h2, h3⟩ | ⟨a, b, h1, h2, h3, h4⟩
        · exact Or.inl ⟨a, b, h1, h2, h3⟩
        · exact Or.inr ⟨a, b, h1, h2, h3, h4⟩)
      (stack.push sid, set) (stack'.push sid, set')
      ⟨by simp [Stack.push_items, hstack, hstack'],
        fun x hx => by
          simp only [Stack.push_items, hstack] at hx
          have : x = sid := by simpa using hx
          subst this; exact hsid,
        hset, hset', hmem⟩
    exact this.mem

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.epsilonClosure_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms epsilonClosure_congr

end Leangrep.RegexAutomata.Util.Determinize
namespace Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexAutomata (StateID PatternID MatchKind)
open Leangrep.RegexSyntax.Hir (LookSet)
open Leangrep.RegexAutomata.Nfa.Thompson (NFA)
open Leangrep.RegexAutomata.Util (SparseSet SparseSets)

/-! ## The head of `next` (P20.17c4): `insertFold_congr`, `closureFold_congr`, `headOf_spec` -/

theorem insertStep_congr (cap : Nat) (s s' : SparseSet) (x : StateID) (hcap : cap ≤ StateID.LIMIT)
    (hs : s.Wf cap) (hs' : s'.Wf cap) (hmem : SparseSet.members s = SparseSet.members s')
    (hx : x.asUsize < cap) :
    (s.insert x).1.Wf cap ∧ (s'.insert x).1.Wf cap ∧
      SparseSet.members (s.insert x).1 = SparseSet.members (s'.insert x).1 := by
  have hcc : s.contains x = s'.contains x := by
    apply Bool.eq_iff_iff.mpr
    rw [SparseSet.contains_iff hs, SparseSet.contains_iff hs', hmem]
  by_cases hc : s.contains x = true
  · have hc2 : s'.contains x = true := by rw [← hcc]; exact hc
    rw [insert_old _ _ hc, insert_old _ _ hc2]
    exact ⟨hs, hs', hmem⟩
  · have hc' : s.contains x = false := by simpa using hc
    have hc2 : s'.contains x = false := by rw [← hcc]; exact hc'
    have hnm : x ∉ SparseSet.members s := fun h => hc ((SparseSet.contains_iff hs x).mpr h)
    have hnm' : x ∉ SparseSet.members s' := hmem ▸ hnm
    rw [insert_new _ _ hc', insert_new _ _ hc2]
    obtain ⟨a1, a2⟩ := SparseSet.add_wf hs hcap hx hnm
    obtain ⟨b1, b2⟩ := SparseSet.add_wf hs' hcap hx hnm'
    exact ⟨a1, b1, by rw [a2, b2, hmem]⟩

theorem insertFold_list (cap : Nat) (hcap : cap ≤ StateID.LIMIT) : ∀ (l : List StateID) (s s' : SparseSet),
    s.Wf cap → s'.Wf cap → SparseSet.members s = SparseSet.members s' → (∀ x ∈ l, x.asUsize < cap) →
    (l.foldl (fun s x => (s.insert x).1) s).Wf cap ∧ (l.foldl (fun s x => (s.insert x).1) s').Wf cap ∧
      SparseSet.members (l.foldl (fun s x => (s.insert x).1) s) =
        SparseSet.members (l.foldl (fun s x => (s.insert x).1) s') := by
  intro l
  induction l with
  | nil => intro s s' h1 h2 h3 _; exact ⟨h1, h2, h3⟩
  | cons x l ih =>
    intro s s' h1 h2 h3 h4
    obtain ⟨a, b, c⟩ := insertStep_congr cap s s' x hcap h1 h2 h3 (h4 x (by simp))
    exact ih _ _ a b c (fun y hy => h4 y (by simp [hy]))

theorem closureFold_list (nfa : NFA) (lookHave : LookSet) (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT) :
    ∀ (l : List StateID) (stack stack' : Stack) (set set' : SparseSet),
    set.Wf nfa.states.size → set'.Wf nfa.states.size → SparseSet.members set = SparseSet.members set' →
    stack.items = #[] → stack'.items = #[] → (∀ x ∈ l, x.asUsize < nfa.states.size) →
    (l.foldl (fun (p : Stack × SparseSet) id => epsilonClosure nfa id lookHave p.1 p.2) (stack, set)).2.Wf
        nfa.states.size ∧
      (l.foldl (fun (p : Stack × SparseSet) id => epsilonClosure nfa id lookHave p.1 p.2) (stack, set)).1.items =
        #[] ∧
      (l.foldl (fun (p : Stack × SparseSet) id => epsilonClosure nfa id lookHave p.1 p.2) (stack', set')).2.Wf
        nfa.states.size ∧
      (l.foldl (fun (p : Stack × SparseSet) id => epsilonClosure nfa id lookHave p.1 p.2) (stack', set')).1.items =
        #[] ∧
      SparseSet.members
          (l.foldl (fun (p : Stack × SparseSet) id => epsilonClosure nfa id lookHave p.1 p.2) (stack, set)).2 =
        SparseSet.members
          (l.foldl (fun (p : Stack × SparseSet) id => epsilonClosure nfa id lookHave p.1 p.2) (stack', set')).2 := by
  intro l
  induction l with
  | nil => intro stack stack' set set' h1 h2 h3 h4 h5 _; exact ⟨h1, h4, h2, h5, h3⟩
  | cons x l ih =>
    intro stack stack' set set' h1 h2 h3 h4 h5 h6
    have hx := h6 x (by simp)
    obtain ⟨a1, a2, _⟩ := epsilonClosure_spec nfa lookHave stack set x hwf hsz h1 h4 hx
    obtain ⟨b1, b2, _⟩ := epsilonClosure_spec nfa lookHave stack' set' x hwf hsz h2 h5 hx
    have c := epsilonClosure_congr nfa lookHave stack stack' set set' x hwf hsz h1 h2 h3 h4 h5 hx
    exact ih _ _ _ _ a1 b1 c a2 b2 (fun y hy => h6 y (by simp [hy]))

theorem insertFold_congr (cap : Nat) (ids : Array StateID) (s s' : SparseSet) (hcap : cap ≤ StateID.LIMIT)
    (hs : s.Wf cap) (hs' : s'.Wf cap) (hmem : SparseSet.members s = SparseSet.members s')
    (hids : ∀ x ∈ ids.toList, x.asUsize < cap) :
    (ids.foldl (fun s x => (s.insert x).1) s).Wf cap ∧ (ids.foldl (fun s x => (s.insert x).1) s').Wf cap ∧
      SparseSet.members (ids.foldl (fun s x => (s.insert x).1) s) =
        SparseSet.members (ids.foldl (fun s x => (s.insert x).1) s') := by
  have := insertFold_list cap hcap ids.toList s s' hs hs' hmem hids
  simpa [← Array.foldl_toList] using this

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.insertFold_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms insertFold_congr

theorem closureFold_congr (nfa : NFA) (lookHave : LookSet) (ids : Array StateID) (stack stack' : Stack)
    (set set' : SparseSet) (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT)
    (hset : set.Wf nfa.states.size) (hset' : set'.Wf nfa.states.size)
    (hmem : SparseSet.members set = SparseSet.members set')
    (hstack : stack.items = #[]) (hstack' : stack'.items = #[]) (hids : ∀ x ∈ ids.toList, x.asUsize < nfa.states.size) :
    (ids.foldl (fun (p : Stack × SparseSet) id => epsilonClosure nfa id lookHave p.1 p.2) (stack, set)).2.Wf
        nfa.states.size ∧
      (ids.foldl (fun (p : Stack × SparseSet) id => epsilonClosure nfa id lookHave p.1 p.2) (stack, set)).1.items =
        #[] ∧
      (ids.foldl (fun (p : Stack × SparseSet) id => epsilonClosure nfa id lookHave p.1 p.2) (stack', set')).2.Wf
        nfa.states.size ∧
      SparseSet.members
          (ids.foldl (fun (p : Stack × SparseSet) id => epsilonClosure nfa id lookHave p.1 p.2) (stack, set)).2 =
        SparseSet.members
          (ids.foldl (fun (p : Stack × SparseSet) id => epsilonClosure nfa id lookHave p.1 p.2) (stack', set')).2 := by
  have := closureFold_list nfa lookHave hwf hsz ids.toList stack stack' set set' hset hset' hmem hstack hstack' hids
  obtain ⟨a, b, c, _, e⟩ := this
  simp only [← Array.foldl_toList]
  exact ⟨a, b, c, e⟩

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.closureFold_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms closureFold_congr

theorem headOf_spec (nfa : NFA) (S : State) (u : Alphabet.Unit) (A1 A2 : SparseSet) (stack : Stack)
    (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT) (hS : S.Ok nfa)
    (hA1 : A1.Wf nfa.states.size) (hA2 : A2.Wf nfa.states.size) (hl1 : A1.len = 0) (hl2 : A2.len = 0)
    (hstack : stack.items = #[]) :
    (headOf nfa S u A1 A2 stack).1.Wf nfa.states.size ∧ (headOf nfa S u A1 A2 stack).2.1.Wf nfa.states.size ∧
      (headOf nfa S u A1 A2 stack).2.1.len = 0 ∧ (headOf nfa S u A1 A2 stack).2.2.items = #[] ∧
      SparseSet.members (headOf nfa S u A1 A2 stack).1 = recomp nfa S u := by
  have hcap : nfa.states.size ≤ StateID.LIMIT := hsz
  have hnew := (SparseSet.resize_wf ({ len := 0, dense := #[], sparse := #[] } : SparseSet) nfa.states.size hsz)
  have hN : (SparseSet.new nfa.states.size).Wf nfa.states.size := hnew.1
  have hNm : SparseSet.members (SparseSet.new nfa.states.size) = [] := hnew.2
  have hA1m : SparseSet.members A1 = [] := by simp [SparseSet.members, hl1]
  obtain ⟨b, ids, hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ := hS
  have hdec : S.iterNfaStateIds.toList = ids := by
    have := State.decode_ids_addNfaStateIds b ids hb1 hb2 (fun x hx => Nat.lt_of_lt_of_le (hb3 x hx) hsz)
    rw [← hb6] at this
    exact this
  have hids : ∀ x ∈ S.iterNfaStateIds.toList, x.asUsize < nfa.states.size := by rw [hdec]; exact hb3
  obtain ⟨f1, f2, f3⟩ := insertFold_congr nfa.states.size S.iterNfaStateIds A1 (SparseSet.new nfa.states.size) hcap hA1
    hN (by rw [hA1m, hNm]) hids
  unfold headOf recomp
  simp only []
  by_cases h1 : S.lookNeed.isEmpty = true
  · simp only [h1, ite_true]
    exact ⟨f1, hA2, hl2, hstack, f3⟩
  · have h1' : S.lookNeed.isEmpty = false := by simpa using h1
    simp only [h1', Bool.false_eq_true, ite_false]
    by_cases h2 : ((lookAfter nfa S u).subtract S.lookHave |>.intersect S.lookNeed).isEmpty = true
    · simp only [h2, ite_true]
      exact ⟨f1, hA2, hl2, hstack, f3⟩
    · have h2' : ((lookAfter nfa S u).subtract S.lookHave |>.intersect S.lookNeed).isEmpty = false := by simpa using h2
      simp only [h2', Bool.false_eq_true, ite_false]
      have hit : (SparseSet.iter (S.iterNfaStateIds.foldl (fun s x => (s.insert x).1) A1)) =
          SparseSet.iter (S.iterNfaStateIds.foldl (fun s x => (s.insert x).1) (SparseSet.new nfa.states.size)) := by
        apply Array.toList_inj.mp
        rw [SparseSet.iter_toList _ _ f1, SparseSet.iter_toList _ _ f2, f3]
      have hlt : ∀ x ∈ (SparseSet.iter (S.iterNfaStateIds.foldl (fun s x => (s.insert x).1) A1)).toList,
          x.asUsize < nfa.states.size := by
        intro x hx
        rw [SparseSet.iter_toList _ _ f1] at hx
        exact f1.lt hx
      obtain ⟨c1, c2, _, c4⟩ := closureFold_congr nfa (lookAfter nfa S u) (SparseSet.iter
        (S.iterNfaStateIds.foldl (fun s x => (s.insert x).1) A1)) stack {} A2 (SparseSet.new nfa.states.size) hwf hsz
        hA2 hN (by rw [hNm]; simp [SparseSet.members, hl2]) hstack rfl (fun x hx => hlt x (by simpa using hx))
      rw [← hit]
      exact ⟨c1, (SparseSet.clear_wf f1).1, rfl, c2, c4⟩

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.headOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms headOf_spec

end Leangrep.RegexAutomata.Util.Determinize
namespace Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexAutomata (StateID PatternID MatchKind)
open Leangrep.RegexSyntax.Hir (LookSet)
open Leangrep.RegexAutomata.Nfa.Thompson (NFA)
open Leangrep.RegexAutomata.Util (SparseSet SparseSets)

/-! ## `next` is `nextTail` on the sets `headOf` gives (P20.17c5): `next_head` -/

/-- A `for` loop in `Id` that only yields is a `foldl`. -/
theorem forIn_id_yield {α β : Type} (xs : Array α) (init : β) (f : α → β → β) :
    forIn (m := Id) xs init (fun a b => ForInStep.yield (f a b)) = xs.foldl (fun b a => f a b) init :=
  Array.forIn_pure_yield_eq_foldl f init

/-- The closure loop of `next` keeps `(set, stack)`; `headOf` keeps `(stack, set)`: the same run, the pair swapped. -/
theorem closure_swap (nfa : NFA) (L : LookSet) (xs : Array StateID) (A2 : SparseSet) (stack : Stack) :
    xs.foldl (fun (b : SparseSet × Stack) id => ((epsilonClosure nfa id L b.2 b.1).2, (epsilonClosure nfa id L b.2 b.1).1))
      (A2, stack) =
    ((xs.foldl (fun (p : Stack × SparseSet) id => epsilonClosure nfa id L p.1 p.2) (stack, A2)).2,
      (xs.foldl (fun (p : Stack × SparseSet) id => epsilonClosure nfa id L p.1 p.2) (stack, A2)).1) := by
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  generalize xs.toList = l
  generalize hA : (A2, stack) = a
  generalize hB : (stack, A2) = b
  have : b = (a.2, a.1) := by subst hA hB; rfl
  subst this
  clear hA hB
  induction l generalizing a with
  | nil => rfl
  | cons x l ih => exact ih _

set_option maxHeartbeats 2000000 in
theorem next_head (nfa : NFA) (kind : MatchKind) (sparses : SparseSets) (stack : Stack) (S : State)
    (u : Alphabet.Unit) (E : StateBuilderEmpty) (Q : StateBuilderNFA × SparseSets × Stack → Prop)
    (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT) (hS : S.Ok nfa)
    (hs1 : sparses.set1.Wf nfa.states.size) (hs2 : sparses.set2.Wf nfa.states.size) (hstack : stack.items = #[])
    (h : ∀ s1 s2 stk, s1.Wf nfa.states.size → s2.Wf nfa.states.size → s2.len = 0 → stk.items = #[] →
      SparseSet.members s1 = recomp nfa S u → Q (nextTail nfa kind u E s1 s2 stk)) :
    Q (next nfa kind sparses stack S u E) := by
  have hH := headOf_spec nfa S u sparses.set1.clear sparses.set2.clear stack hwf hsz hS (SparseSet.clear_wf hs1).1
    (SparseSet.clear_wf hs2).1 rfl rfl hstack
  have T : ∀ s1 s2 stk, (s1, s2, stk) = headOf nfa S u sparses.set1.clear sparses.set2.clear stack →
      Q (nextTail nfa kind u E s1 s2 stk) := by
    intro s1 s2 stk he
    rw [← he] at hH
    exact h s1 s2 stk hH.1 hH.2.1 hH.2.2.1 hH.2.2.2.1 hH.2.2.2.2
  simp only [nextTail, Id.run, pure, bind, nextTail_match_state, nextTail_match_option] at T
  simp (config := {maxSteps := 5000000}) only [next, Id.run, pure, bind]
  repeat' first
    | with_reducible refine T _ _ _ ?_
    | with_reducible refine ite_inv Q _ _ _ (fun _ => ?_) (fun _ => ?_)
  all_goals
    clear T h hH
    simp_all [headOf, lookAfter, SparseSets.clear, closure_swap, forIn_id_yield, Id.run, pure]
    try (repeat' (split <;> simp_all))

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.next_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms next_head

end Leangrep.RegexAutomata.Util.Determinize
namespace Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexAutomata (StateID PatternID MatchKind)
open Leangrep.RegexSyntax.Hir (LookSet)
open Leangrep.RegexAutomata.Nfa.Thompson (NFA)
open Leangrep.RegexAutomata.Util (SparseSet SparseSets)

/-! ## The step loop of `next` (P20.17c6): `nextLoop_spec` -/

/-- A `forIn` over a list in `Id` that may `break`: `Inv` after each prefix, `Final` for the whole list at the end or at the
`break`. -/
theorem forIn_list_gen {α β : Type} (F : α → β → Id (ForInStep β)) (Ok : α → Prop)
    (Inv : List α → β → Prop) (Final : List α → β → Prop)
    (hnil : ∀ P b, Inv P b → Final P b)
    (hstep : ∀ P a rest b, Ok a → Inv P b →
      match (F a b).run with
      | .yield b' => Inv (P ++ [a]) b'
      | .done b' => Final (P ++ a :: rest) b') :
    ∀ (l P : List α) (b : β), (∀ x ∈ l, Ok x) → Inv P b → Final (P ++ l) (forIn (m := Id) l b F) := by
  intro l
  induction l with
  | nil => intro P b _ h; rw [List.forIn_nil, List.append_nil]; exact hnil P b h
  | cons a l ih =>
    intro P b hok h
    have := hstep P a l b (hok a (List.mem_cons_self ..)) h
    rw [List.forIn_cons]
    change Final (P ++ a :: l) (match F a b with | .done x => x | .yield x => forIn (m := Id) l x F)
    revert this
    change (match (F a b) with | .yield b' => Inv (P ++ [a]) b' | .done b' => Final (P ++ a :: l) b') → _
    generalize F a b = r
    cases r with
    | done x => exact id
    | yield x =>
      intro h'
      have := ih (P ++ [a]) x (fun y hy => hok y (List.mem_cons_of_mem _ hy)) h'
      simpa using this

/-- Add one more block at the end of `Blocks`. -/
theorem Blocks.snoc {nfa : NFA} {lh : LookSet} {rs V0 V : List StateID} (h : Blocks nfa lh rs V0 V) (r : StateID)
    (new : List StateID) (hnew : ∀ x, x ∈ new ↔ nfa.EpsReachL lh (· ∈ V) r x)
    (hcl : ∀ x ∈ new, ∀ y, nfa.EpsStepL lh x y → y ∈ V ++ new) : Blocks nfa lh (rs ++ [r]) V0 (V ++ new) := by
  induction h with
  | nil V => exact Blocks.cons r [] V new (V ++ new) hnew hcl (Blocks.nil _)
  | cons r' rs V new' W hn hc t ih =>
    exact Blocks.cons r' (rs ++ [r]) V new' _ hn hc (by simpa [List.append_assoc] using ih hnew hcl)

theorem takeWhile_self' {α : Type} (p : α → Bool) : ∀ (P : List α), (∀ x ∈ P, p x = true) → P.takeWhile p = P := by
  intro P
  induction P with
  | nil => intro _; rfl
  | cons a P ih =>
    intro h
    simp only [List.takeWhile_cons, h a (List.mem_cons_self ..), ite_true, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem takeWhile_stop {α : Type} (p : α → Bool) (a : α) (rest : List α) (ha : p a = false) :
    ∀ (P : List α), (∀ x ∈ P, p x = true) → (P ++ a :: rest).takeWhile p = P := by
  intro P
  induction P with
  | nil => intro _; simp [ha]
  | cons b P ih =>
    intro h
    simp only [List.cons_append, List.takeWhile_cons, h b (List.mem_cons_self ..), ite_true,
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-- What `nextLoop` keeps after the states `P` of `members s1` (none a match state). -/
def NLInv (nfa : NFA) (unit : Alphabet.Unit) (b0 : StateBuilderMatches) (s2 : SparseSet) (P : List StateID)
    (r : SparseSet × Stack × StateBuilderMatches) : Prop :=
  r.1.Wf nfa.states.size ∧ r.2.1.items = #[] ∧ r.2.2 = b0 ∧ (∀ q ∈ P, nfa.isMatchState q = false) ∧
    Blocks nfa b0.lookHave (P.flatMap (stepTargets nfa unit)) (SparseSet.members s2) (SparseSet.members r.1)

/-- What `nextLoop` gives, for the whole list `L = members s1`, in the loop's own tuple. -/
def NLFinal (nfa : NFA) (unit : Alphabet.Unit) (b0 : StateBuilderMatches) (s2 : SparseSet) (L : List StateID)
    (r : SparseSet × Stack × StateBuilderMatches) : Prop :=
  r.1.Wf nfa.states.size ∧ r.2.1.items = #[] ∧
    r.2.2 = (match L.find? nfa.isMatchState with
            | some m => match nfa.state m with
              | .match pid => b0.addMatchPatternId pid
              | _ => b0
            | none => b0) ∧
    Blocks nfa b0.lookHave ((L.takeWhile (fun q => !nfa.isMatchState q)).flatMap (stepTargets nfa unit))
      (SparseSet.members s2) (SparseSet.members r.1)

theorem NLInv.final (nfa : NFA) (unit : Alphabet.Unit) (b0 : StateBuilderMatches) (s2 : SparseSet) (P : List StateID)
    (r : SparseSet × Stack × StateBuilderMatches) (h : NLInv nfa unit b0 s2 P r) : NLFinal nfa unit b0 s2 P r := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have e1 : P.find? nfa.isMatchState = none := List.find?_eq_none.mpr (fun x hx => by simp [h4 x hx])
  have e2 : P.takeWhile (fun q => !nfa.isMatchState q) = P :=
    takeWhile_self' _ _ (fun x hx => by simp [h4 x hx])
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [e1]; exact h3
  · rw [e2]; exact h5

open Leangrep.RegexAutomata.Nfa.Thompson in
theorem matchesByte_mem (s : SparseTransitions) (b : UInt8) (n : StateID) (h : s.matchesByte b = some n) :
    ∃ t ∈ s.transitions.toList, t.next = n := by
  unfold SparseTransitions.matchesByte at h
  simp only [Id.run_bind] at h
  rw [← Array.forIn_toList] at h
  simp only [Id.run] at h
  have key : ∀ m, (forIn (m := Id) s.transitions.toList (none, ()) (fun (t : Transition) (_ : Option (Option StateID) × Unit) =>
      (if t.start > b then pure (ForInStep.done (some none, ()))
        else if t.matchesByte b = true then pure (ForInStep.done (some (some t.next), ()))
        else pure (ForInStep.yield (none, ())) : Id (ForInStep (Option (Option StateID) × Unit))))).1 = some (some m) →
      ∃ t ∈ s.transitions.toList, t.next = m := by
    refine forIn_list_gen _ (fun t => t ∈ s.transitions.toList)
      (fun _ r => ∀ m, r.1 = some (some m) → ∃ t ∈ s.transitions.toList, t.next = m)
      (fun _ r => ∀ m, r.1 = some (some m) → ∃ t ∈ s.transitions.toList, t.next = m)
      (fun _ _ h => h) ?_ s.transitions.toList [] (none, ()) (fun x hx => hx) (by simp)
    intro P t rest r ht hr
    by_cases h1 : t.start > b
    · simp [h1]
    · by_cases h2 : t.matchesByte b = true
      · simp [h1, h2]
        exact ⟨t, by simpa using ht, rfl⟩
      · simp [h1, h2]
  generalize forIn (m := Id) s.transitions.toList (none, ()) _ = r at h key
  obtain ⟨r1, r2⟩ := r
  cases r1 with
  | none => exact absurd h (by simp)
  | some m => cases m with
    | none => exact absurd h (by simp)
    | some m =>
      have h' : some m = some n := h
      cases h'
      exact key _ rfl

theorem NLInv.skip {nfa : NFA} {unit : Alphabet.Unit} {b0 : StateBuilderMatches} {s2 : SparseSet} {P : List StateID}
    {r : SparseSet × Stack × StateBuilderMatches} (h : NLInv nfa unit b0 s2 P r) (a : StateID)
    (hnm : nfa.isMatchState a = false) (ht : stepTargets nfa unit a = []) : NLInv nfa unit b0 s2 (P ++ [a]) r := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact h4 q hq
    · rw [List.mem_singleton.mp hq]; exact hnm
  · rw [List.flatMap_append]; simpa [ht] using h5

theorem NLInv.closure {nfa : NFA} {unit : Alphabet.Unit} {b0 : StateBuilderMatches} {s2 : SparseSet} {P : List StateID}
    (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT) {c2 : SparseSet} {stk : Stack}
    (h : NLInv nfa unit b0 s2 P (c2, stk, b0)) (a : StateID)
    (hnm : nfa.isMatchState a = false) (t : StateID) (ht : stepTargets nfa unit a = [t])
    (hlt : t.asUsize < nfa.states.size) :
    NLInv nfa unit b0 s2 (P ++ [a])
      ((epsilonClosure nfa t b0.lookHave stk c2).2, (epsilonClosure nfa t b0.lookHave stk c2).1, b0) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨w1, w2, new, hmem, hnew, hcl⟩ := epsilonClosure_spec nfa b0.lookHave stk c2 t hwf hsz h1 h2 hlt
  refine ⟨w1, w2, rfl, ?_, ?_⟩
  · intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact h4 q hq
    · rw [List.mem_singleton.mp hq]; exact hnm
  · rw [List.flatMap_append, hmem]
    simp only [ht, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine Blocks.snoc h5 t new hnew ?_
    intro x hx y hxy
    have := hcl x hx y hxy
    rwa [hmem] at this

theorem nextLoop_spec (nfa : NFA) (kind : MatchKind) (unit : Alphabet.Unit) (s1 s2 : SparseSet)
    (b0 : StateBuilderMatches) (stack : Stack) (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT)
    (hkind : kind = .leftmostFirst) (hb0 : b0.Wf) (hs1 : s1.Wf nfa.states.size) (hs2 : s2.Wf nfa.states.size)
    (hstack : stack.items = #[]) :
    (nextLoop nfa kind unit s1 b0 stack s2).2.2.Wf nfa.states.size ∧
      (nextLoop nfa kind unit s1 b0 stack s2).2.1.items = #[] ∧
      (nextLoop nfa kind unit s1 b0 stack s2).1 =
        (match (SparseSet.members s1).find? nfa.isMatchState with
          | some m => match nfa.state m with
            | .match pid => b0.addMatchPatternId pid
            | _ => b0
          | none => b0) ∧
      Blocks nfa b0.lookHave
        (((SparseSet.members s1).takeWhile (fun q => !nfa.isMatchState q)).flatMap (stepTargets nfa unit))
        (SparseSet.members s2) (SparseSet.members (nextLoop nfa kind unit s1 b0 stack s2).2.2) := by
  simp only [nextLoop, Id.run_bind, Id.run_pure]
  rw [← Array.forIn_toList, SparseSet.iter_toList s1 _ hs1]
  refine forIn_list_gen _ (fun x => x.asUsize < nfa.states.size) (NLInv nfa unit b0 s2)
    (NLFinal nfa unit b0 s2) (fun P b h => NLInv.final nfa unit b0 s2 P b h) ?_ (SparseSet.members s1) []
    (s2, stack, b0) (fun x hx => hs1.lt hx) ⟨hs2, hstack, rfl, nofun, ?_⟩
  · intro P a rest b hok hI
    obtain ⟨c2, stk, B⟩ := b
    have hI' := hI
    obtain ⟨h1, h2, h3, h4, h5⟩ := hI
    dsimp only at h1 h2 h3
    subst h3
    have hlt : ∀ t, t ∈ (nfa.state a).succs → t.asUsize < nfa.states.size := fun t ht => hwf.succs_lt a hok t ht
    cases hst : nfa.state a with
    | union alts => 
      simp only [Id.run_pure]
      exact hI'.skip a (by simp [NFA.isMatchState, hst]) (by simp [stepTargets, hst])
    | binaryUnion x y =>
      simp only [Id.run_pure]
      exact hI'.skip a (by simp [NFA.isMatchState, hst]) (by simp [stepTargets, hst])
    | fail =>
      simp only [Id.run_pure]
      exact hI'.skip a (by simp [NFA.isMatchState, hst]) (by simp [stepTargets, hst])
    | look l n =>
      simp only [Id.run_pure]
      exact hI'.skip a (by simp [NFA.isMatchState, hst]) (by simp [stepTargets, hst])
    | capture n p g sl =>
      simp only [Id.run_pure]
      exact hI'.skip a (by simp [NFA.isMatchState, hst]) (by simp [stepTargets, hst])
    | «match» pid =>
      have hcp : MatchKind.leftmostFirst.continuePastFirstMatch = false := rfl
      simp only [hkind, hcp, Id.run_pure, Bool.not_false, ite_true]
      have hma : nfa.isMatchState a = true := by simp [NFA.isMatchState, hst]
      refine ⟨h1, h2, ?_, ?_⟩
      · have e1 : P.find? nfa.isMatchState = none := List.find?_eq_none.mpr (fun x hx => by simp [h4 x hx])
        have e2 : (a :: rest).find? nfa.isMatchState = some a := by simp [hma]
        show _ = (match (P ++ a :: rest).find? nfa.isMatchState with
            | some m => match nfa.state m with
              | .match pid => B.addMatchPatternId pid
              | _ => B
            | none => B)
        rw [List.find?_append, e1, e2]
        simp [hst]
      · rw [takeWhile_stop _ a rest (by simp [hma]) P (fun x hx => by simp [h4 x hx])]
        exact h5
    | byteRange trans =>
      simp only
      have hnm : nfa.isMatchState a = false := by simp [NFA.isMatchState, hst]
      by_cases hm : trans.matchesUnit unit = true
      · simp only [hm, ite_true, Id.run_pure]
        exact NLInv.closure hwf hsz hI' a hnm trans.next (by simp [stepTargets, hst, hm])
          (hlt _ (by simp [hst, Nfa.Thompson.State.succs]))
      · simp only [hm]
        exact hI'.skip a hnm (by simp [stepTargets, hst, hm])
    | sparse sp =>
      have hnm : nfa.isMatchState a = false := by simp [NFA.isMatchState, hst]
      simp only
      cases hmu : sp.matchesUnit unit with
      | none =>
        simp only [Id.run_pure]
        exact hI'.skip a hnm (by simp [stepTargets, hst, hmu])
      | some nxt =>
        simp only [Id.run_pure]
        have hn : nxt.asUsize < nfa.states.size := by
          apply hlt
          unfold Nfa.Thompson.SparseTransitions.matchesUnit at hmu
          obtain ⟨b, _, hb⟩ := Option.bind_eq_some_iff.mp hmu
          obtain ⟨t, ht, e⟩ := matchesByte_mem sp b nxt hb
          simp only [hst, Nfa.Thompson.State.succs]
          exact List.mem_map.mpr ⟨t, ht, e⟩
        exact NLInv.closure hwf hsz hI' a hnm nxt (by simp [stepTargets, hst, hmu]) hn
  · simpa using Blocks.nil _

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.nextLoop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nextLoop_spec

end Leangrep.RegexAutomata.Util.Determinize
namespace Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexAutomata (StateID PatternID MatchKind)
open Leangrep.RegexSyntax.Hir (LookSet)
open Leangrep.RegexAutomata.Nfa.Thompson (NFA)
open Leangrep.RegexAutomata.Util (SparseSet SparseSets)

/-! ## The state `nextTail` makes (P20.17c7): `nextTail_state`

The builder `nextTail` starts from (`tailBuilder`) is nine zero bytes with `lookHave` set (`ZInv`); the loop adds at most
one pattern ID (`Shp`: none, pattern zero as the match bit alone, or an explicit list of one); the two flag setters change
only the flag bits 4 and 8 of byte 0 (`FlagLike`); `intoNfa` closes the pattern list. `b3_facts` reads `isMatch` and the
pattern list of the closed builder, `addNfaStates_spec` (P20.17a) carries them to the state, and `matchPattern_zero_of_ids`
turns a list of one pattern into `matchPattern 0`. -/

theorem pid_eq_of_beq (p q : PatternID) (h : (p == q) = true) : p = q := by
  cases p with | mk i => cases q with | mk j => cases i with | mk a => cases j with | mk b =>
  have h' : (a == b) = true := h
  have : a = b := beq_iff_eq.mp h'
  subst this; rfl

/-- The loop's starting builder: `MInv`, nine bytes, the flag byte clear. -/
def ZInv (b : StateBuilderMatches) (lh : LookSet) : Prop :=
  MInv b lh ∧ b.bytes.size = 9 ∧ b.bytes[0]! = 0

theorem ZInv_init : ZInv StateBuilderEmpty.new.intoMatches LookSet.empty :=
  ⟨MInv_init, by decide +kernel, by decide +kernel⟩

theorem ZInv_setLookHave (b : StateBuilderMatches) (f : LookSet → LookSet) (lh : LookSet) (h : ZInv b lh) :
    ZInv (b.setLookHave f) (f lh) := by
  obtain ⟨hm, hs, h0⟩ := h
  have h9 := hm.1.1
  refine ⟨MInv_setLookHave b f lh hm, ?_, ?_⟩
  · simp only [StateBuilderMatches.setLookHave, ReprVec.setLookHave, size_writeRepr]; exact hs
  · simp only [StateBuilderMatches.setLookHave, ReprVec.setLookHave]
    rw [getElem!_writeRepr_out _ _ 1 (by omega) 0 (Or.inl (by omega))]; exact h0

theorem ZInv_cast {b : StateBuilderMatches} {lh lh' : LookSet} (e : lh = lh') (h : ZInv b lh) : ZInv b lh' := e ▸ h

theorem tailBuilder_zinv (nfa : NFA) (unit : Alphabet.Unit) :
    ∃ lh, ZInv (tailBuilder nfa unit StateBuilderEmpty.new) lh := by
  simp only [tailBuilder]
  split <;> split <;> split
  all_goals first
    | exact ⟨_, ZInv_setLookHave _ _ _ (ZInv_setLookHave _ _ _ (ZInv_setLookHave _ _ _ ZInv_init))⟩
    | exact ⟨_, ZInv_setLookHave _ _ _ (ZInv_setLookHave _ _ _ ZInv_init)⟩
    | exact ⟨_, ZInv_setLookHave _ _ _ ZInv_init⟩
    | exact ⟨_, ZInv_init⟩

theorem getElem!_push_eq (r : ByteArray) (x : UInt8) : (r.push x)[r.size]! = x := by
  rw [ByteArray.getElem!_push]; simp

theorem getElem!_push_eq' (r : ByteArray) (x : UInt8) (i : Nat) (h : i = r.size) : (r.push x)[i]! = x := by
  subst h; exact getElem!_push_eq r x

theorem readU32_writeU32 (r : ByteArray) (n : UInt32) : Wire.readU32 (writeU32 r n) r.size = n := by
  unfold Wire.readU32 writeU32
  have e0 : ((((r.push n.toUInt8).push (n >>> 8).toUInt8).push (n >>> 16).toUInt8).push (n >>> 24).toUInt8)[r.size]! = n.toUInt8 := by
    rw [getElem!_push_lt _ _ _ (by simp only [ByteArray.size_push]; omega), getElem!_push_lt _ _ _ (by simp only [ByteArray.size_push]; omega),
      getElem!_push_lt _ _ _ (by simp [ByteArray.size_push])]
    exact getElem!_push_eq r _
  have e1 : ((((r.push n.toUInt8).push (n >>> 8).toUInt8).push (n >>> 16).toUInt8).push (n >>> 24).toUInt8)[r.size + 1]! = (n >>> 8).toUInt8 := by
    rw [getElem!_push_lt _ _ _ (by simp only [ByteArray.size_push]; omega), getElem!_push_lt _ _ _ (by simp only [ByteArray.size_push]; omega)]
    exact getElem!_push_eq' _ _ _ (by simp only [ByteArray.size_push])
  have e2 : ((((r.push n.toUInt8).push (n >>> 8).toUInt8).push (n >>> 16).toUInt8).push (n >>> 24).toUInt8)[r.size + 2]! = (n >>> 16).toUInt8 := by
    rw [getElem!_push_lt _ _ _ (by simp only [ByteArray.size_push]; omega)]
    exact getElem!_push_eq' _ _ _ (by simp only [ByteArray.size_push])
  have e3 : ((((r.push n.toUInt8).push (n >>> 8).toUInt8).push (n >>> 16).toUInt8).push (n >>> 24).toUInt8)[r.size + 3]! = (n >>> 24).toUInt8 :=
    getElem!_push_eq' _ _ _ (by simp only [ByteArray.size_push])
  rw [e0, e1, e2, e3]
  have := u32_bytes n
  simpa using this

/-- The shape of the builder `nextLoop` leaves, from the nine zero-flag bytes: no pattern, pattern zero (the match bit
only), or another pattern (an explicit list of one: 17 bytes, the pattern in the last four). -/
def Shp (b : StateBuilderMatches) : Option PatternID → Prop
  | none => b.bytes.size = 9 ∧ b.bytes[0]! = 0
  | some pid => ((pid == PatternID.ZERO) = true ∧ b.bytes.size = 9 ∧ b.bytes[0]! = 1) ∨
      ((pid == PatternID.ZERO) = false ∧ b.bytes.size = 17 ∧ b.bytes[0]! = 3 ∧ Wire.readU32 b.bytes 13 = pid.asU32)

theorem shp_add (b : StateBuilderMatches) (pid : PatternID) (hs : b.bytes.size = 9) (h0 : b.bytes[0]! = 0) :
    Shp (b.addMatchPatternId pid) (some pid) := by
  have hp : ReprSlice.hasPatternIds b.bytes = false := by simp [ReprSlice.hasPatternIds, h0]
  unfold StateBuilderMatches.addMatchPatternId ReprVec.addMatchPatternId
  simp only [Id.run, pure, hp, Bool.not_false, ite_true]
  by_cases hz : (pid == PatternID.ZERO) = true
  · simp only [hz, ite_true]
    refine Or.inl ⟨hz, ?_, ?_⟩
    · simp [ReprVec.setIsMatch, ByteArray.size_set!, hs]
    · simp only [ReprVec.setIsMatch]
      rw [getElem!_set!_zero _ _ (by omega), h0]; rfl
  · have hz' : (pid == PatternID.ZERO) = false := by simpa using hz
    simp only [hz', Bool.false_eq_true, ite_false]
    have x0 : (writeU32 b.bytes 0)[0]! = 0 := by rw [getElem!_writeU32 _ _ _ (by omega)]; exact h0
    have xs : (writeU32 b.bytes 0).size = 13 := by rw [size_writeU32]; omega
    have y0 : (ReprVec.setHasPatternIds (writeU32 b.bytes 0))[0]! = 2 := by
      simp only [ReprVec.setHasPatternIds]
      rw [getElem!_set!_zero _ _ (by omega), x0]; rfl
    have ys : (ReprVec.setHasPatternIds (writeU32 b.bytes 0)).size = 13 := by rw [size_setHasPatternIds, xs]
    have hm : ReprSlice.isMatch (ReprVec.setHasPatternIds (writeU32 b.bytes 0)) = false := by
      simp only [ReprSlice.isMatch, y0]; decide
    have z0 : (ReprVec.setIsMatch (ReprVec.setHasPatternIds (writeU32 b.bytes 0)))[0]! = 3 := by
      simp only [ReprVec.setIsMatch]
      rw [getElem!_set!_zero _ _ (by omega), y0]; rfl
    have zs : (ReprVec.setIsMatch (ReprVec.setHasPatternIds (writeU32 b.bytes 0))).size = 13 := by
      rw [size_setIsMatch, ys]
    simp only [hm, Bool.false_eq_true, ite_false]
    generalize ReprVec.setIsMatch (ReprVec.setHasPatternIds (writeU32 b.bytes 0)) = Z at zs z0 ⊢
    refine Or.inr ⟨hz', ?_, ?_, ?_⟩
    · show (writeU32 Z _).size = 17
      rw [size_writeU32, zs]
    · show (writeU32 Z _)[0]! = 3
      rw [getElem!_writeU32 _ _ _ (by omega), z0]
    · show Wire.readU32 (writeU32 Z _) 13 = _
      have := readU32_writeU32 Z pid.asU32
      rwa [zs] at this

theorem tailFinish_cases (nfa : NFA) (unit : Alphabet.Unit) (s1 : SparseSet) (B : StateBuilderMatches) (stk : Stack)
    (s2 : SparseSet) :
    ∃ B' : StateBuilderMatches, tailFinish nfa unit s1 B stk s2 = (addNfaStates nfa s2 B'.intoNfa, ⟨s1, s2⟩, stk) ∧
      (B' = B ∨ B' = B.setIsFromWord ∨ B' = B.setIsHalfCrlf ∨ B' = B.setIsFromWord.setIsHalfCrlf) := by
  simp only [tailFinish]
  split
  · split <;> split
    · exact ⟨_, rfl, Or.inr (Or.inr (Or.inr rfl))⟩
    · exact ⟨_, rfl, Or.inr (Or.inl rfl)⟩
    · exact ⟨_, rfl, Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨_, rfl, Or.inl rfl⟩
  · exact ⟨_, rfl, Or.inl rfl⟩

theorem u8_and3 (u : UInt8) : u &&& 1 = (u &&& 3) &&& 1 ∧ u &&& 2 = (u &&& 3) &&& 2 := by
  have e : ∀ x : BitVec 8, x &&& 1#8 = (x &&& 3#8) &&& 1#8 ∧ x &&& 2#8 = (x &&& 3#8) &&& 2#8 := by decide +kernel
  have := e u.toBitVec
  exact ⟨UInt8.eq_of_toBitVec_eq (by simpa using this.1), UInt8.eq_of_toBitVec_eq (by simpa using this.2)⟩

theorem u8_or_and3 (u a : UInt8) (ha : a = 4 ∨ a = 8) : (u ||| a) &&& 3 = u &&& 3 := by
  have e : ∀ x : BitVec 8, (x ||| 4#8) &&& 3#8 = x &&& 3#8 ∧ (x ||| 8#8) &&& 3#8 = x &&& 3#8 := by decide +kernel
  have := e u.toBitVec
  rcases ha with rfl | rfl
  · exact UInt8.eq_of_toBitVec_eq (by simpa using this.1)
  · exact UInt8.eq_of_toBitVec_eq (by simpa using this.2)

/-- Two header byte arrays that differ at most in the flag bits 4 and 8 of byte 0. -/
def FlagLike (r r' : ByteArray) : Prop :=
  r'.size = r.size ∧ r'[0]! &&& (3 : UInt8) = r[0]! &&& 3 ∧ ∀ i, 1 ≤ i → r'[i]! = r[i]!

theorem FlagLike.refl (r : ByteArray) : FlagLike r r := ⟨rfl, rfl, fun _ _ => rfl⟩

theorem FlagLike.trans {r1 r2 r3 : ByteArray} (a : FlagLike r1 r2) (b : FlagLike r2 r3) : FlagLike r1 r3 :=
  ⟨b.1.trans a.1, b.2.1.trans a.2.1, fun i h => (b.2.2 i h).trans (a.2.2 i h)⟩

theorem FlagLike_setBit (r : ByteArray) (a : UInt8) (h : 0 < r.size) (ha : a = 4 ∨ a = 8) :
    FlagLike r (r.set! 0 (r[0]! ||| a)) := by
  refine ⟨by simp [ByteArray.size_set!], ?_, fun i h1 => ?_⟩
  · rw [getElem!_set!_zero r _ h]; exact u8_or_and3 _ _ ha
  · rw [ByteArray.getElem!_set!]; simp [show 0 ≠ i by omega]; omega

theorem FlagLike_cases (B B' : StateBuilderMatches) (h : 0 < B.bytes.size)
    (hc : B' = B ∨ B' = B.setIsFromWord ∨ B' = B.setIsHalfCrlf ∨ B' = B.setIsFromWord.setIsHalfCrlf) :
    FlagLike B.bytes B'.bytes := by
  have f1 : FlagLike B.bytes B.setIsFromWord.bytes := FlagLike_setBit _ _ h (Or.inl rfl)
  have f2 : FlagLike B.bytes B.setIsHalfCrlf.bytes := FlagLike_setBit _ _ h (Or.inr rfl)
  rcases hc with rfl | rfl | rfl | rfl
  · exact FlagLike.refl _
  · exact f1
  · exact f2
  · exact f1.trans (FlagLike_setBit B.setIsFromWord.bytes 8 (by rw [f1.1]; exact h) (Or.inr rfl))

theorem pidFrom_prefix (r : ByteArray) : ∀ (n off : Nat) (pids : Array PatternID),
    ReprSlice.patternOffsetEnd r - off ≤ n → ∃ t, pidFrom r off pids = pids ++ t := by
  intro n
  induction n with
  | zero =>
    intro off pids hn
    refine ⟨#[], ?_⟩
    rw [pidFrom_step]
    have : ¬ off < ReprSlice.patternOffsetEnd r := by omega
    simp [this]
  | succ n ih =>
    intro off pids hn
    rw [pidFrom_step]
    by_cases h : off < ReprSlice.patternOffsetEnd r
    · simp only [h, ite_true]
      obtain ⟨t, ht⟩ := ih (off + 4) (pids.push (PatternID.newUnchecked (Wire.readU32 r off).toNat)) (by omega)
      exact ⟨#[PatternID.newUnchecked (Wire.readU32 r off).toNat] ++ t, by rw [ht]; simp⟩
    · exact ⟨#[], by simp [h]⟩

/-- One match pattern ID in the list the bytes give: `matchPattern 0` is it. -/
theorem matchPattern_zero_of_ids (r : ByteArray) (pid : PatternID)
    (h : ReprSlice.matchPatternIds r = some #[pid]) : ReprSlice.matchPattern r 0 = pid := by
  unfold ReprSlice.matchPatternIds at h
  by_cases hm : ReprSlice.isMatch r = true
  · simp only [hm, Bool.not_true, Bool.false_eq_true, ite_false, Option.some.injEq] at h
    rw [iterMatchPatternIds_eq] at h
    by_cases hp : ReprSlice.hasPatternIds r = true
    · simp only [hm, hp, Bool.not_true, Bool.false_eq_true, ite_false] at h
      rw [pidFrom_step] at h
      by_cases h13 : 13 < ReprSlice.patternOffsetEnd r
      · simp only [h13, ite_true] at h
        obtain ⟨t, ht⟩ := pidFrom_prefix r _ 17 #[PatternID.newUnchecked (Wire.readU32 r 13).toNat] (Nat.le_refl _)
        have ht' : pidFrom r (13 + 4) (#[].push (PatternID.newUnchecked (Wire.readU32 r 13).toNat)) = _ := ht
        rw [ht'] at h
        have h1 := congrArg (fun a => a[0]?) h
        have h2 : (#[PatternID.newUnchecked (Wire.readU32 r 13).toNat] ++ t)[0]? =
            some (PatternID.newUnchecked (Wire.readU32 r 13).toNat) := by
          rw [Array.getElem?_append_left (by simp)]; simp
        simp only [h2] at h1
        have h3 : PatternID.newUnchecked (Wire.readU32 r 13).toNat = pid := by simpa using h1
        unfold ReprSlice.matchPattern
        simp only [hp, Bool.not_true, Bool.false_eq_true, ite_false, Wire.readPatternIdUnchecked, Nat.zero_mul, Nat.add_zero]
        exact h3
      · simp [h13] at h
    · have hp' : ReprSlice.hasPatternIds r = false := by simpa using hp
      simp only [hm, hp', Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true] at h
      unfold ReprSlice.matchPattern
      simp only [hp', Bool.not_false, ite_true]
      exact (Array.singleton_inj.mp h)
  · have : ReprSlice.isMatch r = false := by simpa using hm
    simp [this] at h

theorem newUnchecked_asU32 (pid : PatternID) : PatternID.newUnchecked pid.asU32.toNat = pid := by
  cases pid with | mk i => cases i with | mk v =>
  simp [PatternID.newUnchecked, SmallIndex.newUnchecked, PatternID.asU32, SmallIndex.asU32]

theorem intoNfa_repr_nopid (b : StateBuilderMatches) (hp : ReprSlice.hasPatternIds b.bytes = false) :
    b.intoNfa.repr = b.bytes := by
  simp [StateBuilderMatches.intoNfa, ReprVec.closeMatchPatternIds, Id.run, hp]
  rfl

theorem hasPid_of3 (r : ByteArray) (c : UInt8) (h : r[0]! &&& (3 : UInt8) = c) :
    ReprSlice.hasPatternIds r = (c &&& 2 != 0) := by
  simp only [ReprSlice.hasPatternIds, (u8_and3 r[0]!).2, h]

theorem isMatch_of3 (r : ByteArray) (c : UInt8) (h : r[0]! &&& (3 : UInt8) = c) :
    ReprSlice.isMatch r = (c &&& 1 != 0) := by
  simp only [ReprSlice.isMatch, (u8_and3 r[0]!).1, h]

theorem b3_facts (B B' : StateBuilderMatches) (o : Option PatternID) (hS : Shp B o)
    (hF : FlagLike B.bytes B'.bytes) (hw : B'.Wf) :
    B'.bytes.size < 4294967296 ∧ ReprSlice.isMatch B'.intoNfa.repr = o.isSome ∧
      ∀ pid, o = some pid → ReprSlice.matchPatternIds B'.intoNfa.repr = some #[pid] := by
  obtain ⟨hs, h3, hrest⟩ := hF
  cases o with
  | none =>
    obtain ⟨s9, b0⟩ := hS
    have c3 : B'.bytes[0]! &&& (3 : UInt8) = 0 := by rw [h3, b0]; rfl
    have hp : ReprSlice.hasPatternIds B'.bytes = false := by rw [hasPid_of3 _ _ c3]; rfl
    refine ⟨by omega, ?_, nofun⟩
    rw [intoNfa_repr_nopid _ hp, isMatch_of3 _ _ c3]; rfl
  | some pid =>
    rcases hS with ⟨hz, s9, b1⟩ | ⟨hz, s17, b3, rd⟩
    · have c3 : B'.bytes[0]! &&& (3 : UInt8) = 1 := by rw [h3, b1]; rfl
      have hp : ReprSlice.hasPatternIds B'.bytes = false := by rw [hasPid_of3 _ _ c3]; rfl
      have hm : ReprSlice.isMatch B'.bytes = true := by rw [isMatch_of3 _ _ c3]; rfl
      refine ⟨by omega, ?_, ?_⟩
      · rw [intoNfa_repr_nopid _ hp, hm]; rfl
      · intro p hp'
        cases hp'
        rw [intoNfa_repr_nopid _ hp]
        unfold ReprSlice.matchPatternIds
        simp only [hm, Bool.not_true, Bool.false_eq_true, ite_false]
        rw [iterMatchPatternIds_eq]
        simp only [hm, hp, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true]
        rw [pid_eq_of_beq _ _ hz]
    · have c3 : B'.bytes[0]! &&& (3 : UInt8) = 3 := by rw [h3, b3]; rfl
      have hp : ReprSlice.hasPatternIds B'.bytes = true := by rw [hasPid_of3 _ _ c3]; rfl
      have hm : ReprSlice.isMatch B'.bytes = true := by rw [isMatch_of3 _ _ c3]; rfl
      have s17' : B'.bytes.size = 17 := by omega
      have hcl := StateBuilderMatches.intoNfa_closed B' hw (by omega)
      have e : B'.intoNfa.repr = (LookSet.mk (((B'.bytes.size - 13) / 4).toUInt32)).writeRepr B'.bytes 9 :=
        closeMatchPatternIds_eq _ hp
      have hsz : B'.intoNfa.repr.size = 17 := by rw [e, size_writeRepr]; exact s17'
      have hb : ∀ i, 13 ≤ i → B'.intoNfa.repr[i]! = B.bytes[i]! := by
        intro i hi
        rw [e, getElem!_writeRepr_out _ _ 9 (by omega) i (Or.inr (by omega)), hrest i (by omega)]
      have hr0 : B'.intoNfa.repr[0]! = B'.bytes[0]! := by
        rw [e, getElem!_writeRepr_out _ _ 9 (by omega) 0 (Or.inl (by omega))]
      have hp2 : ReprSlice.hasPatternIds B'.intoNfa.repr = true := by simp only [ReprSlice.hasPatternIds, hr0]; exact hp
      have hm2 : ReprSlice.isMatch B'.intoNfa.repr = true := by simp only [ReprSlice.isMatch, hr0]; exact hm
      have hpoe : ReprSlice.patternOffsetEnd B'.intoNfa.repr = 17 := by rw [hcl.1.1]; exact hsz
      have hrd : Wire.readU32 B'.intoNfa.repr 13 = pid.asU32 := by
        rw [← rd]; unfold Wire.readU32
        rw [hb 13 (by omega), hb 14 (by omega), hb 15 (by omega), hb 16 (by omega)]
      refine ⟨by omega, hm2, ?_⟩
      intro p hp'
      cases hp'
      unfold ReprSlice.matchPatternIds
      simp only [hm2, Bool.not_true, Bool.false_eq_true, ite_false]
      rw [iterMatchPatternIds_eq]
      simp only [hm2, hp2, Bool.not_true, Bool.false_eq_true, ite_false]
      rw [pidFrom_step, hpoe]
      simp only [show 13 < 17 by omega, ite_true]
      rw [pidFrom_step, hpoe]
      simp [hrd, newUnchecked_asU32]

theorem lookSet_empty_of_isEmpty (s : LookSet) (h : s.isEmpty = true) : s = LookSet.empty := by
  cases s with | mk bits =>
  simp only [LookSet.isEmpty, beq_iff_eq] at h
  subst h; rfl

theorem shp_loop (nfa : NFA) (L : List StateID) (b0 B : StateBuilderMatches) (lh : LookSet) (hz : ZInv b0 lh)
    (hB : B = (match L.find? nfa.isMatchState with
          | some m => match nfa.state m with
            | .match pid => b0.addMatchPatternId pid
            | _ => b0
          | none => b0)) :
    ∃ o : Option PatternID, MInv B lh ∧ Shp B o ∧ o.isSome = (L.find? nfa.isMatchState).isSome ∧
      ∀ m pid, L.find? nfa.isMatchState = some m → nfa.state m = .match pid → o = some pid := by
  cases hf : L.find? nfa.isMatchState with
  | none =>
    rw [hf] at hB
    dsimp only at hB
    subst hB
    exact ⟨none, hz.1, ⟨hz.2.1, hz.2.2⟩, rfl, nofun⟩
  | some m =>
    rw [hf] at hB
    dsimp only at hB
    cases hst : nfa.state m with
    | «match» pid =>
      rw [hst] at hB
      subst hB
      refine ⟨some pid, MInv_addMatchPatternId _ _ _ hz.1, shp_add _ _ hz.2.1 hz.2.2, rfl, ?_⟩
      intro m' pid' hm' hs'
      cases hm'
      rw [hst] at hs'
      cases hs'
      rfl
    | union alts => exact absurd (List.find?_some hf) (by simp [NFA.isMatchState, hst])
    | binaryUnion x y => exact absurd (List.find?_some hf) (by simp [NFA.isMatchState, hst])
    | fail => exact absurd (List.find?_some hf) (by simp [NFA.isMatchState, hst])
    | look l n => exact absurd (List.find?_some hf) (by simp [NFA.isMatchState, hst])
    | capture n p g sl => exact absurd (List.find?_some hf) (by simp [NFA.isMatchState, hst])
    | byteRange trans => exact absurd (List.find?_some hf) (by simp [NFA.isMatchState, hst])
    | sparse sp => exact absurd (List.find?_some hf) (by simp [NFA.isMatchState, hst])

theorem nextTail_state (nfa : NFA) (kind : MatchKind) (unit : Alphabet.Unit) (s1 s2 : SparseSet) (stack : Stack)
    (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT) (hkind : kind = .leftmostFirst)
    (hs1 : s1.Wf nfa.states.size) (hs2 : s2.Wf nfa.states.size) (hstack : stack.items = #[]) :
    (nextTail nfa kind unit StateBuilderEmpty.new s1 s2 stack).1.toState.Ok nfa ∧
      (nextTail nfa kind unit StateBuilderEmpty.new s1 s2 stack).2.1.set1 = s1 ∧
      (nextTail nfa kind unit StateBuilderEmpty.new s1 s2 stack).2.1.set2.Wf nfa.states.size ∧
      (nextTail nfa kind unit StateBuilderEmpty.new s1 s2 stack).2.2.items = #[] ∧
      (nextTail nfa kind unit StateBuilderEmpty.new s1 s2 stack).1.toState.decode.ids =
        (SparseSet.members (nextTail nfa kind unit StateBuilderEmpty.new s1 s2 stack).2.1.set2).filter
          (fun q => nfa.isCaptureState q = false) ∧
      (nextTail nfa kind unit StateBuilderEmpty.new s1 s2 stack).1.toState.isMatch =
        ((SparseSet.members s1).find? nfa.isMatchState).isSome ∧
      (∀ m pid, (SparseSet.members s1).find? nfa.isMatchState = some m → nfa.state m = .match pid →
        (nextTail nfa kind unit StateBuilderEmpty.new s1 s2 stack).1.toState.matchPattern 0 = pid) := by
  obtain ⟨lh, hz⟩ := tailBuilder_zinv nfa unit
  obtain ⟨hw2, hst, hB, _⟩ := nextLoop_spec nfa kind unit s1 s2 (tailBuilder nfa unit StateBuilderEmpty.new) stack hwf hsz
    hkind hz.1.1 hs1 hs2 hstack
  obtain ⟨o, hMI, hSh, hsome, hpid⟩ := shp_loop nfa _ _ _ lh hz hB
  rw [nextTail_eq]
  generalize nextLoop nfa kind unit s1 (tailBuilder nfa unit StateBuilderEmpty.new) stack s2 = L at hw2 hst hMI hSh hsome hpid ⊢
  obtain ⟨B, stk, S2⟩ := L
  dsimp only at hw2 hst hMI hSh hsome hpid ⊢
  obtain ⟨B', he, hc⟩ := tailFinish_cases nfa unit s1 B stk S2
  rw [he]
  have hF := FlagLike_cases B B' (by have := hMI.1.1; omega) hc
  have hM : B'.Wf ∧ (ReprSlice.lookNeed B'.bytes).isEmpty = true := by
    rcases hc with rfl | rfl | rfl | rfl
    · exact ⟨hMI.mfl.1, hMI.mfl.2.1⟩
    · exact ⟨hMI.setFW.1, hMI.setFW.2.1⟩
    · exact ⟨hMI.setHC.1, hMI.setHC.2.1⟩
    · exact ⟨hMI.setBoth.1, hMI.setBoth.2.1⟩
  obtain ⟨hsize, hmatch, hmp⟩ := b3_facts B B' o hSh hF hM.1
  have hcl := StateBuilderMatches.intoNfa_closed B' hM.1 hsize
  have hneed : B'.intoNfa.lookNeed = LookSet.empty := by
    apply lookSet_empty_of_isEmpty
    have := (intoNfa_hdr B' hM.1).2.2.2
    simp only [StateBuilderNFA.lookNeed]
    rw [this]; exact hM.2
  obtain ⟨hOk, hids, hmt, _, _, hmpi, _⟩ := addNfaStates_spec nfa S2 B'.intoNfa hsz hw2 hcl.1 hcl.2 hneed
  refine ⟨hOk, rfl, hw2, hst, hids, ?_, ?_⟩
  · rw [hmt, hmatch, hsome]
  · intro m pid hf hs
    have ho := hpid m pid hf hs
    have h1 := hmp pid ho
    apply matchPattern_zero_of_ids
    show ReprSlice.matchPatternIds (addNfaStates nfa S2 B'.intoNfa).toState.bytes = _
    exact hmpi.trans h1

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.nextTail_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nextTail_state

/-! ## P20.17c8: the blocks of the state `next` makes and its look-around facts (session 321): `nextTail_blocks`, `next_look` -/


/-- The look-behind facts `nextTail`'s builder starts with are `behindLook` (the NFA is forward). -/
theorem tailBuilder_lookHave (nfa : NFA) (b : UInt8) (hrev : nfa.isReverse = false) :
    (tailBuilder nfa (.u8 b) StateBuilderEmpty.new).lookHave = behindLook nfa b := by
  have : MInv (tailBuilder nfa (.u8 b) StateBuilderEmpty.new) (behindLook nfa b) := by
    simp only [tailBuilder]
    split <;> split <;> split
    all_goals
      apply MInv_cast
      case h =>
        try dsimp only
        first
          | exact MInv_setLookHave _ _ _ (MInv_setLookHave _ _ _ (MInv_setLookHave _ _ _ MInv_init))
          | exact MInv_setLookHave _ _ _ (MInv_setLookHave _ _ _ MInv_init)
          | exact MInv_setLookHave _ _ _ MInv_init
          | exact MInv_init
      case e =>
        rename_i h1 h2 h3
        simp only [behindLook, Alphabet.Unit.isByte, Alphabet.Unit.asU8, Alphabet.Unit.isWordByte, hrev, Option.some_beq_some, Option.any_some, Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_or] at h1 h2 h3 ⊢
        simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
  exact this.2.2.1

theorem nextTail_blocks (nfa : NFA) (kind : MatchKind) (b : UInt8) (s1 s2 : SparseSet) (stack : Stack)
    (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT) (hkind : kind = .leftmostFirst)
    (hrev : nfa.reverse = false) (hs1 : s1.Wf nfa.states.size) (hs2 : s2.Wf nfa.states.size)
    (hstack : stack.items = #[]) :
    Blocks nfa (behindLook nfa b)
      (((SparseSet.members s1).takeWhile (fun q => !nfa.isMatchState q)).flatMap (stepTargets nfa (.u8 b)))
      (SparseSet.members s2)
      (SparseSet.members (nextTail nfa kind (.u8 b) StateBuilderEmpty.new s1 s2 stack).2.1.set2) := by
  obtain ⟨lh, hz⟩ := tailBuilder_zinv nfa (.u8 b)
  obtain ⟨_, _, _, hbl⟩ := nextLoop_spec nfa kind (.u8 b) s1 s2 (tailBuilder nfa (.u8 b) StateBuilderEmpty.new) stack hwf hsz
    hkind hz.1.1 hs1 hs2 hstack
  rw [tailBuilder_lookHave nfa b hrev] at hbl
  rw [nextTail_eq]
  generalize nextLoop nfa kind (.u8 b) s1 (tailBuilder nfa (.u8 b) StateBuilderEmpty.new) stack s2 = L at hbl ⊢
  obtain ⟨B, stk, S2⟩ := L
  dsimp only at hbl ⊢
  obtain ⟨B', he, _⟩ := tailFinish_cases nfa (.u8 b) s1 B stk S2
  rw [he]
  exact hbl

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.nextTail_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nextTail_blocks

theorem next_look (nfa : NFA) (kind : MatchKind) (input : Input) (k : Nat) (S : State) (sparses : SparseSets)
    (stack : Stack) (hsum : nfa.LookSummary) (hrev : nfa.reverse = false) (hhs : input.haystackStart ≤ k)
    (hk : k < input.haystack.size)
    (hq : nfa.lookSetAny.containsWordUnicode = true →
      input.haystack[k]! < 0x80 ∧ (k + 1 < input.haystack.size → input.haystack[k + 1]! < 0x80)) :
    LookOk nfa input (k + 1)
      (next nfa kind sparses stack S (unitAt input.haystack k) StateBuilderEmpty.new).1.toState := by
  exact look_step nfa input k _ hsum hrev hhs hk hq (next_flags nfa kind input.haystack k S sparses stack hrev hk)

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.next_look' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms next_look

end Leangrep.RegexAutomata.Util.Determinize
namespace Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexAutomata (StateID PatternID MatchKind)
open Leangrep.RegexSyntax.Hir (LookSet)
open Leangrep.RegexAutomata.Nfa.Thompson (NFA)
open Leangrep.RegexAutomata.Util (SparseSet SparseSets)

/-! ## P20.17c9 (A6): `closureFold_blocks` and `recomp_blocks` -/

theorem closureFold_blocks_list (nfa : NFA) (lookHave : LookSet) (hwf : nfa.WF)
    (hsz : nfa.states.size ≤ StateID.LIMIT) :
    ∀ (l : List StateID) (stack : Stack) (set : SparseSet), set.Wf nfa.states.size → stack.items = #[] →
    (∀ x ∈ l, x.asUsize < nfa.states.size) →
    Blocks nfa lookHave l (SparseSet.members set)
      (SparseSet.members
        (l.foldl (fun (p : Stack × SparseSet) id => epsilonClosure nfa id lookHave p.1 p.2) (stack, set)).2) := by
  intro l
  induction l with
  | nil => intro stack set _ _ _; exact Blocks.nil _
  | cons x l ih =>
    intro stack set h1 h2 h3
    obtain ⟨a1, a2, new, hm, hr, hc⟩ :=
      epsilonClosure_spec nfa lookHave stack set x hwf hsz h1 h2 (h3 x (by simp))
    have := ih (epsilonClosure nfa x lookHave stack set).1 (epsilonClosure nfa x lookHave stack set).2 a1 a2
      (fun y hy => h3 y (by simp [hy]))
    rw [hm] at this
    exact Blocks.cons x l _ new _ hr (fun y hy z hz => by rw [← hm]; exact hc y hy z hz) this

theorem closureFold_blocks (nfa : NFA) (lookHave : LookSet) (ids : Array StateID) (stack : Stack) (set : SparseSet)
    (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT) (hset : set.Wf nfa.states.size)
    (hstack : stack.items = #[]) (hids : ∀ x ∈ ids.toList, x.asUsize < nfa.states.size) :
    Blocks nfa lookHave ids.toList (SparseSet.members set)
      (SparseSet.members
        (ids.foldl (fun (p : Stack × SparseSet) id => epsilonClosure nfa id lookHave p.1 p.2) (stack, set)).2) := by
  have := closureFold_blocks_list nfa lookHave hwf hsz ids.toList stack set hset hstack hids
  simpa [← Array.foldl_toList] using this

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.closureFold_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms closureFold_blocks

theorem Blocks.sub {nfa : NFA} {lh : LookSet} {rs V0 W : List StateID} (h : Blocks nfa lh rs V0 W) :
    ∀ x ∈ V0, x ∈ W := by
  induction h with
  | nil V => intro x hx; exact hx
  | cons r rs V new W hnew hcl t ih => intro x hx; exact ih x (List.mem_append_left _ hx)

theorem Blocks.root_mem {nfa : NFA} {lh : LookSet} {rs V0 W : List StateID} (h : Blocks nfa lh rs V0 W) :
    ∀ r ∈ rs, r ∈ W := by
  induction h with
  | nil V => intro r hr; cases hr
  | cons r rs V new W hnew hcl t ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · by_cases hv : x ∈ V
      · exact t.sub x (List.mem_append_left _ hv)
      · exact t.sub x (List.mem_append_right _ ((hnew x).mpr (.refl x hv)))
    · exact ih x hx

theorem insertFold_members (cap : Nat) (hcap : cap ≤ StateID.LIMIT) : ∀ (l : List StateID) (s : SparseSet),
    s.Wf cap → l.Nodup → (∀ x ∈ l, x.asUsize < cap) → (∀ x ∈ l, x ∉ SparseSet.members s) →
    (l.foldl (fun s x => (s.insert x).1) s).Wf cap ∧
      SparseSet.members (l.foldl (fun s x => (s.insert x).1) s) = SparseSet.members s ++ l := by
  intro l
  induction l with
  | nil => intro s h _ _ _; exact ⟨h, by simp⟩
  | cons x l ih =>
    intro s h hnd hlt hdis
    have hxm : x ∉ SparseSet.members s := hdis x (by simp)
    have hc : s.contains x = false := by
      cases hc : s.contains x
      · rfl
      · exact absurd ((SparseSet.contains_iff h x).mp hc) hxm
    obtain ⟨a1, a2⟩ := SparseSet.add_wf h hcap (hlt x (by simp)) hxm
    have hnd' := List.nodup_cons.mp hnd
    have := ih (s.insert x).1 (by rw [insert_new _ _ hc]; exact a1) hnd'.2 (fun y hy => hlt y (by simp [hy]))
      (by
        intro y hy
        rw [insert_new _ _ hc, a2]
        simp only [List.mem_append, List.mem_singleton, not_or]
        exact ⟨hdis y (by simp [hy]), fun e => hnd'.1 (e ▸ hy)⟩)
    simp only [List.foldl_cons]
    rw [insert_new _ _ hc] at this ⊢
    rw [this.2, a2]
    exact ⟨this.1, by simp⟩

theorem recomp_blocks (nfa : NFA) (S : State) (u : Alphabet.Unit) (hwf : nfa.WF)
    (hsz : nfa.states.size ≤ StateID.LIMIT) (hS : S.Ok nfa) :
    (recomp nfa S u).Nodup ∧ (∀ x ∈ recomp nfa S u, x.asUsize < nfa.states.size) ∧
      (∀ x ∈ S.decode.ids, x ∈ recomp nfa S u) ∧
      ((recomp nfa S u = S.decode.ids ∧
          (S.lookNeed.isEmpty = true ∨ ((lookAfter nfa S u).subtract S.lookHave |>.intersect S.lookNeed).isEmpty = true)) ∨
        (S.lookNeed.isEmpty = false ∧
          ((lookAfter nfa S u).subtract S.lookHave |>.intersect S.lookNeed).isEmpty = false ∧
          Blocks nfa (lookAfter nfa S u) S.decode.ids [] (recomp nfa S u))) := by
  have hnew := (SparseSet.resize_wf ({ len := 0, dense := #[], sparse := #[] } : SparseSet) nfa.states.size hsz)
  have hN : (SparseSet.new nfa.states.size).Wf nfa.states.size := hnew.1
  have hNm : SparseSet.members (SparseSet.new nfa.states.size) = [] := hnew.2
  obtain ⟨b, ids, hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ := hS
  have hdec : S.iterNfaStateIds.toList = ids := by
    have := State.decode_ids_addNfaStateIds b ids hb1 hb2 (fun x hx => Nat.lt_of_lt_of_le (hb3 x hx) hsz)
    rw [← hb6] at this
    exact this
  have hdec' : S.decode.ids = ids := hdec
  have hI := insertFold_members nfa.states.size hsz ids (SparseSet.new nfa.states.size) hN hb4 hb3
    (by rw [hNm]; simp)
  rw [hNm, List.nil_append] at hI
  have hI' : (S.iterNfaStateIds.foldl (fun s x => (s.insert x).1) (SparseSet.new nfa.states.size)) =
      ids.foldl (fun s x => (s.insert x).1) (SparseSet.new nfa.states.size) := by
    rw [← hdec, Array.foldl_toList]
  rw [← hI'] at hI
  obtain ⟨hIw, hIm⟩ := hI
  have hrec1 : S.lookNeed.isEmpty = true → recomp nfa S u = ids := by
    intro h1
    unfold recomp
    simp only [h1, ite_true]
    exact hIm
  have hrec2 : S.lookNeed.isEmpty = false →
      ((lookAfter nfa S u).subtract S.lookHave |>.intersect S.lookNeed).isEmpty = true → recomp nfa S u = ids := by
    intro h1 h2
    unfold recomp
    simp only [h1, Bool.false_eq_true, ite_false, h2, ite_true]
    exact hIm
  by_cases h1 : S.lookNeed.isEmpty = true
  · have e := hrec1 h1
    rw [e, hdec']
    exact ⟨hb4, hb3, fun x hx => hx, Or.inl ⟨rfl, Or.inl h1⟩⟩
  · have h1' : S.lookNeed.isEmpty = false := by simpa using h1
    by_cases h2 : ((lookAfter nfa S u).subtract S.lookHave |>.intersect S.lookNeed).isEmpty = true
    · have e := hrec2 h1' h2
      rw [e, hdec']
      exact ⟨hb4, hb3, fun x hx => hx, Or.inl ⟨rfl, Or.inr h2⟩⟩
    · have h2' : ((lookAfter nfa S u).subtract S.lookHave |>.intersect S.lookNeed).isEmpty = false := by
        simpa using h2
      have hlt : ∀ x ∈ (SparseSet.iter (S.iterNfaStateIds.foldl (fun s x => (s.insert x).1)
          (SparseSet.new nfa.states.size))).toList, x.asUsize < nfa.states.size := by
        intro x hx
        rw [SparseSet.iter_toList _ _ hIw, hIm] at hx
        exact hb3 x hx
      have hbl := closureFold_blocks nfa (lookAfter nfa S u) (SparseSet.iter (S.iterNfaStateIds.foldl
        (fun s x => (s.insert x).1) (SparseSet.new nfa.states.size))) {} (SparseSet.new nfa.states.size) hwf hsz hN
        rfl hlt
      obtain ⟨c1, c2, c3, c4⟩ := closureFold_congr nfa (lookAfter nfa S u) (SparseSet.iter (S.iterNfaStateIds.foldl
        (fun s x => (s.insert x).1) (SparseSet.new nfa.states.size))) {} {} (SparseSet.new nfa.states.size)
        (SparseSet.new nfa.states.size) hwf hsz hN hN rfl rfl rfl hlt
      have e : recomp nfa S u = SparseSet.members
          ((SparseSet.iter (S.iterNfaStateIds.foldl (fun s x => (s.insert x).1) (SparseSet.new nfa.states.size))).foldl
            (fun (p : Stack × SparseSet) id => epsilonClosure nfa id (lookAfter nfa S u) p.1 p.2)
            ({}, SparseSet.new nfa.states.size)).2 := by
        unfold recomp
        simp only [h1', Bool.false_eq_true, ite_false, h2', ite_false]
      rw [SparseSet.iter_toList _ _ hIw, hIm, hNm] at hbl
      rw [← e] at hbl
      have hnd : (recomp nfa S u).Nodup := by rw [e]; exact c1.nodup
      have hlt2 : ∀ x ∈ recomp nfa S u, x.asUsize < nfa.states.size := by
        rw [e]; exact fun x hx => c1.lt hx
      rw [hdec']
      exact ⟨hnd, hlt2, hbl.root_mem, Or.inr ⟨h1', h2', hbl⟩⟩

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.recomp_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms recomp_blocks

end Leangrep.RegexAutomata.Util.Determinize
namespace Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexAutomata (StateID PatternID MatchKind)
open Leangrep.RegexSyntax.Hir (LookSet)
open Leangrep.RegexAutomata.Nfa.Thompson (NFA)
open Leangrep.RegexAutomata.Util (SparseSet SparseSets)

/-! ## P20.17c10 (A6): `blocks_tag` -/

theorem epsReachL_to_false {nfa : NFA} {lh : LookSet} {S : StateID → Prop} {a c : StateID}
    (h : NFA.EpsReachL nfa lh S a c) : NFA.EpsReachL nfa lh (fun _ => False) a c := by
  induction h with
  | refl a ha => exact .refl a (fun h => h)
  | step a b c ha hs t ih => exact .step a b c (fun h => h) hs ih

theorem tag_chain {nfa : NFA} {lh : LookSet} (Vt : List (StateID × Nat))
    (hcl : ∀ a ∈ Vt, ∀ y, nfa.EpsStepL lh a.1 y → ∃ τ, (y, τ) ∈ Vt ∧ τ ≤ a.2)
    {a c : StateID} (h : nfa.EpsReachL lh (fun _ => False) a c) :
    ∀ τa, (a, τa) ∈ Vt → ∃ τ, (c, τ) ∈ Vt ∧ τ ≤ τa := by
  induction h with
  | refl a ha => intro τa h; exact ⟨τa, h, Nat.le_refl _⟩
  | step a b c ha hs t ih =>
    intro τa h
    obtain ⟨τb, hb, hle⟩ := hcl (a, τa) h b hs
    obtain ⟨τ, hc, hle2⟩ := ih τb hb
    exact ⟨τ, hc, Nat.le_trans hle2 hle⟩

theorem blocks_tag_gen (nfa : NFA) (lh : LookSet) :
    ∀ (roots V0 V : List StateID), Blocks nfa lh roots V0 V →
    ∀ (E F V0t : List (StateID × Nat)), roots = F.map (·.1) →
      (E ++ F).Pairwise (fun a b => a.2 ≤ b.2) →
      V0t.map (·.1) = V0 →
      V0t.Pairwise (fun a b => a.2 ≤ b.2) →
      (∀ a ∈ V0t, ∀ ρ ∈ F, a.2 ≤ ρ.2) →
      (∀ a ∈ V0t, ∃ r, (r, a.2) ∈ E ∧ nfa.EpsReachL lh (fun _ => False) r a.1) →
      (∀ a ∈ V0t, ∀ y, nfa.EpsStepL lh a.1 y → ∃ τ, (y, τ) ∈ V0t ∧ τ ≤ a.2) →
      (∀ ρ ∈ E, ∃ τ, (ρ.1, τ) ∈ V0t ∧ τ ≤ ρ.2) →
      ∃ Vt : List (StateID × Nat), Vt.map (·.1) = V ∧ Vt.Pairwise (fun a b => a.2 ≤ b.2) ∧
        (∀ t ∈ Vt, ∃ r, (r, t.2) ∈ E ++ F ∧ nfa.EpsReachL lh (fun _ => False) r t.1) ∧
        (∀ x ∈ V, ∀ y, nfa.EpsStepL lh x y → y ∈ V) ∧
        (∀ ρ ∈ E ++ F, ∀ x, nfa.EpsReachL lh (fun _ => False) ρ.1 x → ∃ τ, (x, τ) ∈ Vt ∧ τ ≤ ρ.2) := by
  intro roots V0 V h
  induction h with
  | nil V =>
    intro E F V0t hF hs hm hp _ h4 h5 h6
    have hF' : F = [] := List.map_eq_nil_iff.mp hF.symm
    subst hF'
    refine ⟨V0t, hm, hp, by simpa using h4, ?_, ?_⟩
    · intro x hx y hy
      rw [← hm] at hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      obtain ⟨τ, hτ, _⟩ := h5 a ha y hy
      rw [← hm]
      exact List.mem_map.mpr ⟨_, hτ, rfl⟩
    · intro ρ hρ x hx
      have hρ' : ρ ∈ E := by simpa using hρ
      obtain ⟨τ, hτ, hle⟩ := h6 ρ hρ'
      obtain ⟨τ', hτ', hle'⟩ := tag_chain V0t h5 hx τ hτ
      exact ⟨τ', hτ', Nat.le_trans hle' hle⟩
  | cons r rs V new W hnew hcl t ih =>
    intro E F V0t hF hs hm hp h3 h4 h5 h6
    cases F with
    | nil => simp at hF
    | cons ρ F' =>
      have hr : r = ρ.1 := (by simpa using hF : r = ρ.1 ∧ rs = F'.map (·.1)).1
      have hrs : rs = F'.map (·.1) := (by simpa using hF : r = ρ.1 ∧ rs = F'.map (·.1)).2
      subst hr hrs
      have hs' : ρ.2 ≤ ρ.2 := Nat.le_refl _
      have hsorted := List.pairwise_append.mp hs
      have hFp := List.pairwise_cons.mp hsorted.2.1
      have hρF : ∀ b ∈ F', ρ.2 ≤ b.2 := hFp.1
      have hV0 : ∀ a ∈ V0t, a.2 ≤ ρ.2 := fun a ha => h3 a ha ρ (by simp)
      have hbm : ((V0t ++ new.map (fun x => (x, ρ.2))).map (·.1)) = V ++ new := by
        simp [hm, Function.comp_def]
      have hconst : ∀ l : List StateID, (l.map (fun x => (x, ρ.2))).Pairwise (fun a b => a.2 ≤ b.2) := by
        intro l
        induction l with
        | nil => exact .nil
        | cons a l ih =>
          refine List.Pairwise.cons ?_ ih
          intro b hb
          obtain ⟨x, _, rfl⟩ := List.mem_map.mp hb
          exact hs'
      have hbp : (V0t ++ new.map (fun x => (x, ρ.2))).Pairwise (fun a b => a.2 ≤ b.2) := by
        refine List.pairwise_append.mpr ⟨hp, hconst new, ?_⟩
        intro a ha b hb
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hb
        exact hV0 a ha
      have hb3 : ∀ a ∈ V0t ++ new.map (fun x => (x, ρ.2)), ∀ ρ' ∈ F', a.2 ≤ ρ'.2 := by
        intro a ha ρ' hρ'
        rcases List.mem_append.mp ha with ha | ha
        · exact h3 a ha ρ' (by simp [hρ'])
        · obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
          exact hρF ρ' hρ'
      have hb4 : ∀ a ∈ V0t ++ new.map (fun x => (x, ρ.2)),
          ∃ r, (r, a.2) ∈ E ++ [ρ] ∧ nfa.EpsReachL lh (fun _ => False) r a.1 := by
        intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · obtain ⟨r, hr, hre⟩ := h4 a ha
          exact ⟨r, List.mem_append_left _ hr, hre⟩
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
          exact ⟨ρ.1, by simp, epsReachL_to_false ((hnew x).mp hx)⟩
      have hb5 : ∀ a ∈ V0t ++ new.map (fun x => (x, ρ.2)), ∀ y, nfa.EpsStepL lh a.1 y →
          ∃ τ, (y, τ) ∈ V0t ++ new.map (fun x => (x, ρ.2)) ∧ τ ≤ a.2 := by
        intro a ha y hy
        rcases List.mem_append.mp ha with ha | ha
        · obtain ⟨τ, hτ, hle⟩ := h5 a ha y hy
          exact ⟨τ, List.mem_append_left _ hτ, hle⟩
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
          rcases List.mem_append.mp (hcl x hx y hy) with hyV | hyn
          · rw [← hm] at hyV
            obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hyV
            exact ⟨b.2, List.mem_append_left _ hb, hV0 b hb⟩
          · exact ⟨ρ.2, List.mem_append_right _ (List.mem_map.mpr ⟨y, hyn, rfl⟩), Nat.le_refl _⟩
      have hb6 : ∀ ρ' ∈ E ++ [ρ], ∃ τ, (ρ'.1, τ) ∈ V0t ++ new.map (fun x => (x, ρ.2)) ∧ τ ≤ ρ'.2 := by
        intro ρ' hρ'
        rcases List.mem_append.mp hρ' with hρ' | hρ'
        · obtain ⟨τ, hτ, hle⟩ := h6 ρ' hρ'
          exact ⟨τ, List.mem_append_left _ hτ, hle⟩
        · have : ρ' = ρ := by simpa using hρ'
          subst this
          by_cases hv : ρ'.1 ∈ V
          · rw [← hm] at hv
            obtain ⟨b, hb, he⟩ := List.mem_map.mp hv
            refine ⟨b.2, List.mem_append_left _ ?_, hV0 b hb⟩
            rw [← he]
            exact hb
          · exact ⟨ρ'.2, List.mem_append_right _ (List.mem_map.mpr
              ⟨ρ'.1, (hnew ρ'.1).mpr (.refl _ hv), rfl⟩), Nat.le_refl _⟩
      have hs2 : ((E ++ [ρ]) ++ F').Pairwise (fun a b => a.2 ≤ b.2) := by
        simpa using hs
      obtain ⟨Vt, h1, h2, h3', h4', h5'⟩ := ih (E ++ [ρ]) F' (V0t ++ new.map (fun x => (x, ρ.2))) rfl hs2
        (by simpa [hm] using hbm) hbp hb3 hb4 hb5 hb6
      refine ⟨Vt, h1, h2, ?_, h4', ?_⟩
      · intro a ha
        obtain ⟨r, hr, hre⟩ := h3' a ha
        exact ⟨r, by simpa using hr, hre⟩
      · intro ρ' hρ' x hx
        exact h5' ρ' (by simpa using hρ') x hx

theorem blocks_tag (nfa : NFA) (lh : LookSet) (rt : List (StateID × Nat)) (V : List StateID)
    (hrt : rt.Pairwise (fun a b => a.2 ≤ b.2)) (hb : Blocks nfa lh (rt.map (·.1)) [] V) :
    ∃ Vt : List (StateID × Nat), Vt.map (·.1) = V ∧ Vt.Pairwise (fun a b => a.2 ≤ b.2) ∧
      (∀ t ∈ Vt, ∃ r, (r, t.2) ∈ rt ∧ nfa.EpsReachL lh (fun _ => False) r t.1) ∧
      (∀ x ∈ V, ∀ y, nfa.EpsStepL lh x y → y ∈ V) ∧
      (∀ ρ ∈ rt, ∀ x, nfa.EpsReachL lh (fun _ => False) ρ.1 x → ∃ τ, (x, τ) ∈ Vt ∧ τ ≤ ρ.2) := by
  simpa using blocks_tag_gen nfa lh _ _ _ hb [] rt [] rfl (by simpa using hrt) rfl .nil
    (by simp) (by simp) (by simp) (by simp)

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.blocks_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms blocks_tag

/-- A state with no epsilon moves has no `EpsStepL` step. -/
theorem epsStepL_of_not_isEpsilon (nfa : NFA) (lh : LookSet) (p b : StateID)
    (hp : (nfa.state p).isEpsilon = false) : ¬ nfa.EpsStepL lh p b := by
  intro h
  unfold NFA.EpsStepL at h
  split at h <;> simp_all [Leangrep.RegexAutomata.Nfa.Thompson.State.isEpsilon]

/-- An `EpsStepL` step goes to one of the state's successors. -/
theorem epsStepL_mem_succs (nfa : NFA) (lh : LookSet) (a b : StateID)
    (h : nfa.EpsStepL lh a b) : b ∈ (nfa.state a).succs := by
  unfold NFA.EpsStepL at h
  split at h <;> simp_all [Leangrep.RegexAutomata.Nfa.Thompson.State.succs]

/-- A `NFA.Step` goes to one of the state's successors. -/
theorem step_mem_succs (nfa : NFA) (hay : ByteArray) (hs : Nat) (a b : StateID) (i j : Nat)
    (h : NFA.Step nfa hay hs (a, i) (b, j)) : b ∈ (nfa.state a).succs := by
  cases h <;> simp_all [Leangrep.RegexAutomata.Nfa.Thompson.State.succs]
  all_goals first | exact ⟨_, ‹_›, rfl⟩ | skip

/-- `StateID`'s derived `BEq` is equality. -/
theorem stateID_beq_iff (p q : StateID) : (p == q) = true ↔ p = q := by
  constructor
  · intro h
    cases p with | mk i => cases q with | mk j => cases i with | mk a => cases j with | mk b =>
    have h' : (a == b) = true := h
    have := beq_iff_eq.mp h'
    subst this
    rfl
  · rintro rfl
    cases p with | mk i => cases i with | mk a =>
    show (a == a) = true
    simp

theorem stateID_beq_false_iff (p q : StateID) : (p == q) = false ↔ p ≠ q := by
  rw [Bool.eq_false_iff]
  exact not_congr (stateID_beq_iff p q)

/-- With two start states, a prefix state is one of the two. -/
theorem isPrefixState_false_iff (nfa : NFA) (q : StateID) (hne : nfa.startAnchored ≠ nfa.startUnanchored) :
    nfa.isPrefixState q = false ↔ q ≠ nfa.startUnanchored ∧ q ≠ nfa.prefixState := by
  have hb : (nfa.startAnchored != nfa.startUnanchored) = true := by
    simp only [bne, Bool.not_eq_true', stateID_beq_false_iff]
    exact hne
  unfold NFA.isPrefixState
  rw [hb]
  simp only [Bool.true_and, Bool.or_eq_false_iff, stateID_beq_false_iff]

/-- What `PrefixShape` gives: a successor of a state that is no prefix state is no prefix state. -/
theorem succ_not_prefix (nfa : NFA) (a n : StateID) (hpre : nfa.PrefixShape)
    (hne : nfa.startAnchored ≠ nfa.startUnanchored) (ha : a.asUsize < nfa.states.size)
    (hnp : nfa.isPrefixState a = false) (hn : n ∈ (nfa.state a).succs) :
    nfa.isPrefixState n = false := by
  have h1 := (isPrefixState_false_iff nfa a hne).mp hnp
  exact (isPrefixState_false_iff nfa n hne).mpr ((hpre hne).2.2.2.2 a ha h1.1 h1.2 n hn)

/-- `prefix_avoid` along the chain. -/
theorem prefix_avoid_aux (nfa : NFA) (lh : LookSet) (S : StateID → Prop) (a x : StateID) (hwf : nfa.WF)
    (hpre : nfa.PrefixShape) (hne : nfa.startAnchored ≠ nfa.startUnanchored)
    (h : nfa.EpsReachL lh S a x) :
    a.asUsize < nfa.states.size → nfa.isPrefixState a = false → nfa.isPrefixState x = false := by
  induction h with
  | refl a ha => exact fun _ hp => hp
  | step a b c ha hst t ih =>
    intro hlt hnp
    have hb := epsStepL_mem_succs nfa _ a b hst
    exact ih (hwf.succs_lt a hlt b hb) (succ_not_prefix nfa a b hpre hne hlt hnp hb)

/-- `path_not_prefix` along the path. -/
theorem path_not_prefix_aux (nfa : NFA) (hay : ByteArray) (hs : Nat) (x y : StateID × Nat) (hwf : nfa.WF)
    (hpre : nfa.PrefixShape) (hne : nfa.startAnchored ≠ nfa.startUnanchored)
    (h : NFA.Path nfa hay hs x y) :
    x.1.asUsize < nfa.states.size → nfa.isPrefixState x.1 = false → nfa.isPrefixState y.1 = false := by
  induction h with
  | refl x => exact fun _ hp => hp
  | step x y z h1 h2 ih =>
    intro hlt hnp
    obtain ⟨a, i⟩ := x
    obtain ⟨b, j⟩ := y
    have hb := step_mem_succs nfa hay hs a b i j h1
    exact ih (hwf.succs_lt a hlt b hb) (succ_not_prefix nfa a b hpre hne hlt hnp hb)


theorem prefix_closure (nfa : NFA) (lh : LookSet) (S : StateID → Prop) (sid a p x : StateID)
    (hsid : nfa.state sid = .binaryUnion a p) (hp : (nfa.state p).isEpsilon = false)
    (h : nfa.EpsReachL lh S sid x) : x = sid ∨ x = p ∨ nfa.EpsReachL lh S a x := by
  cases h with
  | refl _ _ => exact Or.inl rfl
  | step _ b _ _ hst t =>
    have hb : b = a ∨ b = p := by
      unfold NFA.EpsStepL at hst
      rw [hsid] at hst
      exact hst
    rcases hb with hb | hb
    · subst hb
      exact Or.inr (Or.inr t)
    · subst hb
      cases t with
      | refl _ _ => exact Or.inr (Or.inl rfl)
      | step _ b' _ _ h2 _ => exact absurd h2 (epsStepL_of_not_isEpsilon nfa lh _ b' hp)

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.prefix_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prefix_closure

theorem prefix_avoid (nfa : NFA) (lh : LookSet) (S : StateID → Prop) (a x : StateID) (hwf : nfa.WF)
    (hpre : nfa.PrefixShape) (hne : nfa.startAnchored ≠ nfa.startUnanchored)
    (ha : a.asUsize < nfa.states.size) (hnp : nfa.isPrefixState a = false)
    (h : nfa.EpsReachL lh S a x) : nfa.isPrefixState x = false := by
  exact prefix_avoid_aux nfa lh S a x hwf hpre hne h ha hnp

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.prefix_avoid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prefix_avoid

theorem path_not_prefix (nfa : NFA) (hay : ByteArray) (hs s pos : Nat) (q : StateID) (hwf : nfa.WF)
    (hpre : nfa.PrefixShape) (hne : nfa.startAnchored ≠ nfa.startUnanchored)
    (h : NFA.Path nfa hay hs (nfa.startAnchored, s) (q, pos)) : nfa.isPrefixState q = false := by
  have h0 : nfa.isPrefixState nfa.startAnchored = false :=
    (isPrefixState_false_iff nfa _ hne).mpr ⟨hne, (hpre hne).2.2.1⟩
  exact path_not_prefix_aux nfa hay hs _ _ hwf hpre hne h hwf.anchored_lt h0

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.path_not_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms path_not_prefix

end Leangrep.RegexAutomata.Util.Determinize
namespace Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexAutomata (StateID PatternID MatchKind)
open Leangrep.RegexSyntax.Hir (LookSet)
open Leangrep.RegexAutomata.Nfa.Thompson (NFA)
open Leangrep.RegexAutomata.Util (SparseSet SparseSets)

/-- One turn of a `forIn` over `Loop` in `Id`. -/
theorem loop_step {σ : Type} (F : Unit → σ → Id (ForInStep σ)) (b : σ) :
    forIn (m := Id) Lean.Loop.mk b F = match F () b with | .done s' => s' | .yield s' => forIn (m := Id) Lean.Loop.mk s' F := by
  simp only [ForIn.forIn]
  rw [Lean.Loop.forIn_eq_of_monadTail]
  generalize F () b = x
  cases x <;> rfl

theorem ecInner_done (nfa : NFA) (lh : LookSet) (st s' : Stack × SparseSet × StateID)
    (h : ecIn nfa lh st = .done s') : ecInner nfa lh st = s' := by
  unfold ecInner
  rw [loop_step, h]

theorem ecInner_yield (nfa : NFA) (lh : LookSet) (st s' : Stack × SparseSet × StateID)
    (h : ecIn nfa lh st = .yield s') : ecInner nfa lh st = ecInner nfa lh s' := by
  unfold ecInner
  rw [loop_step, h]

/-- The states that count for `epsilonClosure_last`: the old members `S0`, `sid`, and what `a` reaches avoiding them. -/
def LastR (nfa : NFA) (lh : LookSet) (S0 : List StateID) (sid a y : StateID) : Prop :=
  y ∈ S0 ∨ y = sid ∨ nfa.EpsReachL lh (fun z => z ∈ S0 ∨ z = sid) a y

/-- The invariant of the closure's two loops once `sid` is in the set and `p` waits at the bottom of the stack. -/
structure LastInvS (nfa : NFA) (lh : LookSet) (S0 : List StateID) (sid a p : StateID)
    (stk : Stack) (set : SparseSet) : Prop where
  wf : set.Wf nfa.states.size
  stk : ∃ Yr : List StateID, stk.items.toList.reverse = Yr ++ [p] ∧
    ∀ y ∈ Yr, LastR nfa lh S0 sid a y ∧ y.asUsize < nfa.states.size
  mem : ∃ X0 : List StateID, SparseSet.members set = S0 ++ sid :: X0 ∧ ∀ x ∈ X0, LastR nfa lh S0 sid a x

theorem LastR.succ {nfa : NFA} {lh : LookSet} {S0 : List StateID} {sid a id y : StateID}
    (hid : LastR nfa lh S0 sid a id) (hn : id ∉ S0) (hs : id ≠ sid) (h : nfa.EpsStepL lh id y) :
    LastR nfa lh S0 sid a y := by
  by_cases hy : y ∈ S0 ∨ y = sid
  · rcases hy with hy | hy
    · exact .inl hy
    · exact .inr (.inl hy)
  · rcases hid with h1 | h1 | h1
    · exact absurd h1 hn
    · exact absurd h1 hs
    · exact .inr (.inr (h1.snoc h hy))

theorem ecIn_last (nfa : NFA) (lh : LookSet) (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT)
    (S0 : List StateID) (sid a p : StateID)
    (stk : Stack) (set : SparseSet) (id : StateID)
    (hi : LastInvS nfa lh S0 sid a p stk set) (hid : LastR nfa lh S0 sid a id)
    (hidl : id.asUsize < nfa.states.size) :
    match ecIn nfa lh (stk, set, id) with
    | .done s' => LastInvS nfa lh S0 sid a p s'.1 s'.2.1 ∧
        ((s'.2.1.len = set.len ∧ s'.1.items = stk.items) ∨ set.len < s'.2.1.len)
    | .yield s' => LastInvS nfa lh S0 sid a p s'.1 s'.2.1 ∧ LastR nfa lh S0 sid a s'.2.2 ∧
        s'.2.2.asUsize < nfa.states.size ∧ set.len < s'.2.1.len := by
  by_cases hc : set.contains id = true
  · simp only [ecIn, insert_old _ _ hc]
    exact ⟨hi, Or.inl ⟨rfl, rfl⟩⟩
  · have hc' : set.contains id = false := by simpa using hc
    have hnm : id ∉ SparseSet.members set := fun h => hc ((SparseSet.contains_iff hi.wf id).mpr h)
    obtain ⟨hwf', hmem⟩ := SparseSet.add_wf hi.wf hsz hidl hnm
    have hlen : (set.add id).len = set.len + 1 :=
      Nfa.Thompson.SparseSet.add_len set id (by
        have := hi.wf.len_lt hidl hnm
        have := hi.wf.1
        unfold SparseSet.capacity; omega)
    have hlt : set.len < (set.add id).len := by omega
    obtain ⟨X0, hX0, hXR⟩ := hi.mem
    obtain ⟨Yr, hY, hYR⟩ := hi.stk
    have hnS : id ∉ S0 ∧ id ≠ sid := by
      rw [hX0] at hnm
      exact ⟨fun h => hnm (List.mem_append_left _ h),
        fun h => hnm (List.mem_append_right _ (h ▸ List.mem_cons_self ..))⟩
    have hsucc : ∀ y, nfa.EpsStepL lh id y → LastR nfa lh S0 sid a y ∧ y.asUsize < nfa.states.size :=
      fun y hy => ⟨hid.succ hnS.1 hnS.2 hy, hwf.succs_lt id hidl y (epsStepL_mem_succs nfa lh id y hy)⟩
    have hmem' : ∃ X0 : List StateID, SparseSet.members (set.add id) = S0 ++ sid :: X0 ∧
        ∀ x ∈ X0, LastR nfa lh S0 sid a x :=
      ⟨X0 ++ [id], by rw [hmem, hX0]; simp, fun x hx => by
        rcases List.mem_append.mp hx with h | h
        · exact hXR x h
        · rcases List.mem_singleton.mp h with rfl; exact hid⟩
    have term : (∀ y, ¬ nfa.EpsStepL lh id y) →
        LastInvS nfa lh S0 sid a p stk (set.add id) ∧
          ((set.add id).len = set.len ∧ stk.items = stk.items ∨ set.len < (set.add id).len) :=
      fun _ => ⟨⟨hwf', ⟨Yr, hY, hYR⟩, hmem'⟩, Or.inr hlt⟩
    cases hst : nfa.state id with
    | byteRange t =>
      simp only [ecIn, insert_new _ _ hc', hst]
      exact term (fun y hy => by simp [NFA.EpsStepL, hst] at hy)
    | sparse t =>
      simp only [ecIn, insert_new _ _ hc', hst]
      exact term (fun y hy => by simp [NFA.EpsStepL, hst] at hy)
    | fail =>
      simp only [ecIn, insert_new _ _ hc', hst]
      exact term (fun y hy => by simp [NFA.EpsStepL, hst] at hy)
    | «match» q =>
      simp only [ecIn, insert_new _ _ hc', hst]
      exact term (fun y hy => by simp [NFA.EpsStepL, hst] at hy)
    | look l nxt =>
      by_cases hl : lh.contains l = true
      · simp only [ecIn, insert_new _ _ hc', hst, hl]
        have := hsucc nxt (by simp [NFA.EpsStepL, hst, hl])
        exact ⟨⟨hwf', ⟨Yr, hY, hYR⟩, hmem'⟩, this.1, this.2, hlt⟩
      · have hl' : lh.contains l = false := by simpa using hl
        simp only [ecIn, insert_new _ _ hc', hst, hl']
        exact term (fun y hy => by simp [NFA.EpsStepL, hst, hl'] at hy)
    | union alts =>
      cases h0 : alts[0]? with
      | none =>
        simp only [ecIn, insert_new _ _ hc', hst, h0]
        refine term (fun y hy => ?_)
        have : alts = #[] := by
          rcases alts with ⟨_ | ⟨a, l⟩⟩
          · rfl
          · simp at h0
        simp [NFA.EpsStepL, hst, this] at hy
      | some first =>
        have hext : alts.toList = first :: (alts.extract 1).toList := by
          rcases alts with ⟨_ | ⟨a, l⟩⟩
          · simp at h0
          · simp at h0; subst h0; simp
        simp only [ecIn, insert_new _ _ hc', hst, h0]
        have hfm : first ∈ alts.toList := by rw [hext]; exact List.mem_cons_self ..
        have h1 := hsucc first (by simpa [NFA.EpsStepL, hst] using hfm)
        refine ⟨⟨hwf', ⟨(alts.extract 1).toList ++ Yr, ?_, ?_⟩, hmem'⟩, h1.1, h1.2, hlt⟩
        · simp [Stack.extend_items, hY]
        · intro y hy
          rcases List.mem_append.mp hy with hy | hy
          · apply hsucc y
            have : y ∈ alts.toList := by rw [hext]; exact List.mem_cons_of_mem _ hy
            simpa [NFA.EpsStepL, hst] using this
          · exact hYR y hy
    | binaryUnion x b =>
      simp only [ecIn, insert_new _ _ hc', hst]
      have h1 := hsucc x (by simp [NFA.EpsStepL, hst])
      have h2 := hsucc b (by simp [NFA.EpsStepL, hst])
      refine ⟨⟨hwf', ⟨b :: Yr, by simp [Stack.push_items, hY], ?_⟩, hmem'⟩, h1.1, h1.2, hlt⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h2
      · exact hYR y hy
    | capture nxt q g sl =>
      simp only [ecIn, insert_new _ _ hc', hst]
      have := hsucc nxt (by simp [NFA.EpsStepL, hst])
      exact ⟨⟨hwf', ⟨Yr, hY, hYR⟩, hmem'⟩, this.1, this.2, hlt⟩

theorem ecInner_last (nfa : NFA) (lh : LookSet) (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT)
    (S0 : List StateID) (sid a p : StateID) (st0 : Stack × SparseSet × StateID)
    (hi : LastInvS nfa lh S0 sid a p st0.1 st0.2.1) (hid : LastR nfa lh S0 sid a st0.2.2)
    (hidl : st0.2.2.asUsize < nfa.states.size) :
    LastInvS nfa lh S0 sid a p (ecInner nfa lh st0).1 (ecInner nfa lh st0).2.1 ∧
      (((ecInner nfa lh st0).2.1.len = st0.2.1.len ∧ (ecInner nfa lh st0).1.items = st0.1.items) ∨
        st0.2.1.len < (ecInner nfa lh st0).2.1.len) := by
  let rel : Stack × SparseSet × StateID → Prop := fun s =>
    (s.2.1.len = st0.2.1.len ∧ s.1.items = st0.1.items) ∨ st0.2.1.len < s.2.1.len
  refine loop_inv (fun s' s => nfa.states.size - s'.2.1.len < nfa.states.size - s.2.1.len)
    (InvImage.wf (fun s : Stack × SparseSet × StateID => nfa.states.size - s.2.1.len) Nat.lt_wfRel.wf)
    (fun s => LastInvS nfa lh S0 sid a p s.1 s.2.1 ∧ LastR nfa lh S0 sid a s.2.2 ∧
      s.2.2.asUsize < nfa.states.size ∧ rel s)
    (fun s => LastInvS nfa lh S0 sid a p s.1 s.2.1 ∧ rel s)
    _ ?_ st0 ⟨hi, hid, hidl, Or.inl ⟨rfl, rfl⟩⟩
  rintro ⟨stk, set, id⟩ ⟨hi1, hid1, hidl1, hrel⟩
  have key := ecIn_last nfa lh hwf hsz S0 sid a p stk set id hi1 hid1 hidl1
  have hlenle := hi1.wf.2.2.1
  dsimp only
  generalize ecIn nfa lh (stk, set, id) = x at key ⊢
  cases x with
  | done s' =>
    obtain ⟨h1, h3⟩ := key
    refine ⟨h1, ?_⟩
    simp only [rel] at hrel ⊢
    rcases hrel with ⟨ha, hb⟩ | hrel <;> rcases h3 with ⟨hc, hd⟩ | h3 <;>
      first | omega | (left; exact ⟨by omega, by rw [hd, hb]⟩)
  | yield s' =>
    obtain ⟨h1, h2, h2', h3⟩ := key
    have := h1.wf.2.2.1
    refine ⟨⟨h1, h2, h2', ?_⟩, by omega⟩
    simp only [rel] at hrel ⊢
    right; omega

theorem ecOuter_last (nfa : NFA) (lh : LookSet) (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT)
    (S0 : List StateID) (sid a p : StateID) (hp : (nfa.state p).isEpsilon = false)
    (hpl : p.asUsize < nfa.states.size)
    (hnp : ∀ y, LastR nfa lh S0 sid a y → y ≠ p) (hps : p ≠ sid) (hpS : p ∉ S0)
    (st0 : Stack × SparseSet)
    (h0 : LastInvS nfa lh S0 sid a p st0.1 st0.2 ∨
      (st0.1.items = #[] ∧ ∃ X, SparseSet.members st0.2 = (S0 ++ sid :: X) ++ [p])) :
    ∃ X, SparseSet.members (forIn (m := Id) Lean.Loop.mk st0 fun _ s => ecOut nfa lh s).2 =
      (S0 ++ sid :: X) ++ [p] := by
  refine loop_inv (fun s' s => Prod.Lex (· < ·) (· < ·) (nfa.states.size - s'.2.len, s'.1.items.size)
      (nfa.states.size - s.2.len, s.1.items.size))
    (InvImage.wf (fun s : Stack × SparseSet => (nfa.states.size - s.2.len, s.1.items.size))
      (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf)
    (fun s => LastInvS nfa lh S0 sid a p s.1 s.2 ∨
      (s.1.items = #[] ∧ ∃ X, SparseSet.members s.2 = (S0 ++ sid :: X) ++ [p]))
    (fun s => ∃ X, SparseSet.members s.2 = (S0 ++ sid :: X) ++ [p])
    _ ?_ st0 h0
  rintro ⟨stk, set⟩ hP
  dsimp only
  rcases hP with hi | ⟨hst, hX⟩
  · dsimp only at hi
    obtain ⟨Yr, hY, hYR⟩ := hi.stk
    have hne : stk.items.size ≠ 0 := by
      intro h0
      have : stk.items = #[] := Array.eq_empty_of_size_eq_zero h0
      rw [this] at hY
      simp at hY
    have hh : stk.items.size > 0 := by omega
    simp only [ecOut, hh, dite_true]
    have hrev := arr_rev_cons stk.items hne
    rw [getElem!_pos stk.items (stk.items.size - 1) (by omega)] at hrev
    have hY0 := hY
    rw [hrev] at hY
    cases Yr with
    | nil =>
      -- the top of the stack is `p`
      simp only [List.nil_append, List.cons.injEq] at hY
      obtain ⟨hpt, hpop⟩ := hY
      have hpe : stk.items = #[p] := by
        have h1 : stk.items.toList = [p] := by
          have := congrArg List.reverse hY0
          simpa using this
        exact Array.toList_inj.mp (by simpa using h1)
      obtain ⟨X0, hX0, hXR⟩ := hi.mem
      have hpn : p ∉ SparseSet.members set := by
        rw [hX0]
        intro h
        rcases List.mem_append.mp h with h | h
        · exact hpS h
        · rcases List.mem_cons.mp h with h | h
          · exact hps h
          · exact hnp p (hXR p h) rfl
      have hc' : set.contains p = false := by
        cases hc : set.contains p
        · rfl
        · exact absurd ((SparseSet.contains_iff hi.wf p).mp hc) hpn
      have hitems : stk.items[stk.items.size - 1] = p := by
        simp [hpe]
      have hpopi : stk.pop.items = #[] := by simp [Stack.pop_items, hpe]
      have hdone : ecIn nfa lh (stk.pop, set, stk.items[stk.items.size - 1]) =
          .done (stk.pop, set.add p, p) := by
        rw [hitems]
        cases hst : nfa.state p <;> simp_all [ecIn, insert_new, Nfa.Thompson.State.isEpsilon]
      rw [ecInner_done _ _ _ _ hdone]
      obtain ⟨hwf', hmem⟩ := SparseSet.add_wf hi.wf hsz hpl hpn
      have hlen : (set.add p).len = set.len + 1 :=
        Nfa.Thompson.SparseSet.add_len set p (by
          have := hi.wf.len_lt hpl hpn
          have := hi.wf.1
          unfold SparseSet.capacity; omega)
      have hle := hi.wf.2.2.1
      refine ⟨Or.inr ⟨hpopi, X0, by rw [hmem, hX0]⟩, ?_⟩
      rw [Prod.lex_def]
      left
      simp only
      have := hi.wf.len_lt hpl hpn
      omega
    | cons y Yr' =>
      simp only [List.cons_append, List.cons.injEq] at hY
      obtain ⟨hyt, hpop⟩ := hY
      have hy := hYR y (List.mem_cons_self ..)
      obtain ⟨hwf', ⟨Yr, hY2, hYR2⟩, hmem⟩ := hi
      have hi' : LastInvS nfa lh S0 sid a p stk.pop set := by
        refine ⟨hwf', ⟨Yr', ?_, fun z hz => hYR z (List.mem_cons_of_mem _ hz)⟩, hmem⟩
        simpa [Stack.pop_items] using hpop
      have hid : stk.items[stk.items.size - 1] = y := by
        rw [← hyt]
      rw [hid]
      obtain ⟨h1, h3⟩ := ecInner_last nfa lh hwf hsz S0 sid a p (stk.pop, set, y) hi' hy.1 hy.2
      refine ⟨Or.inl h1, ?_⟩
      have hle := hwf'.2.2.1
      have hle' := h1.wf.2.2.1
      rw [Prod.lex_def]
      simp only [Stack.pop_items] at h3 ⊢
      rcases h3 with ⟨ha, hb⟩ | hlt
      · right; refine ⟨by omega, ?_⟩; rw [hb]; simp; omega
      · left; omega
  · dsimp only at hst hX
    have h0 : stk.items.size = 0 := by rw [hst]; rfl
    have hh : ¬ stk.items.size > 0 := by omega
    simp only [ecOut, hh, dite_false]
    exact hX

theorem epsilonClosure_last (nfa : NFA) (lookHave : LookSet) (stack : Stack) (set : SparseSet) (sid a p : StateID)
    (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT) (hset : set.Wf nfa.states.size)
    (hstack : stack.items = #[]) (hsl : sid.asUsize < nfa.states.size) (hsid : nfa.state sid = .binaryUnion a p)
    (hp : (nfa.state p).isEpsilon = false) (hnew : sid ∉ SparseSet.members set) (hpnew : p ∉ SparseSet.members set)
    (hnr : ∀ y, nfa.EpsReachL lookHave (fun z => z ∈ SparseSet.members set ∨ z = sid) a y → y ≠ p) :
    ∃ X, SparseSet.members (epsilonClosure nfa sid lookHave stack set).2 = (SparseSet.members set ++ sid :: X) ++ [p] ∧
      ∀ x ∈ X, nfa.EpsReachL lookHave (fun z => z ∈ SparseSet.members set) sid x := by
  have hpl : p.asUsize < nfa.states.size :=
    hwf.succs_lt sid hsl p (by simp [hsid, Nfa.Thompson.State.succs])
  have hal : a.asUsize < nfa.states.size :=
    hwf.succs_lt sid hsl a (by simp [hsid, Nfa.Thompson.State.succs])
  have hps : p ≠ sid := by
    rintro rfl
    rw [hsid] at hp
    simp [Nfa.Thompson.State.isEpsilon] at hp
  have hnp : ∀ y, LastR nfa lookHave (SparseSet.members set) sid a y → y ≠ p := by
    rintro y (h | h | h) rfl
    · exact hpnew h
    · exact hps h
    · exact hnr _ h rfl
  have hmain : ∃ X, SparseSet.members (epsilonClosure nfa sid lookHave stack set).2 =
      (SparseSet.members set ++ sid :: X) ++ [p] := by
    rw [epsilonClosure_eq]
    have he : (!(nfa.state sid).isEpsilon) = false := by rw [hsid]; rfl
    simp only [he, Bool.false_eq_true, ↓reduceIte]
    have hstk1 : (stack.push sid).items = #[sid] := by simp [Stack.push_items, hstack]
    have hsz1 : (stack.push sid).items.size > 0 := by simp [hstk1]
    have hc' : set.contains sid = false := by
      cases hc : set.contains sid
      · rfl
      · exact absurd ((SparseSet.contains_iff hset sid).mp hc) hnew
    obtain ⟨hwf', hmem⟩ := SparseSet.add_wf hset hsz hsl hnew
    have hfirst : ecIn nfa lookHave ((stack.push sid).pop, set, (stack.push sid).items[(stack.push sid).items.size - 1]) =
        .yield ((stack.push sid).pop.push p, set.add sid, a) := by
      have : (stack.push sid).items[(stack.push sid).items.size - 1] = sid := by simp [hstk1]
      rw [this]
      simp only [ecIn, insert_new _ _ hc', hsid, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [loop_step]
    simp only [ecOut, hsz1, dite_true]
    rw [ecInner_yield _ _ _ _ hfirst]
    refine ecOuter_last nfa lookHave hwf hsz _ sid a p hp hpl hnp hps hpnew _ (Or.inl ?_)
    have hRa : LastR nfa lookHave (SparseSet.members set) sid a a := by
      by_cases hS : a ∈ SparseSet.members set ∨ a = sid
      · rcases hS with h | h
        · exact .inl h
        · exact .inr (.inl h)
      · exact .inr (.inr (.refl a hS))
    refine (ecInner_last nfa lookHave hwf hsz _ sid a p (((stack.push sid).pop.push p), set.add sid, a)
      ⟨hwf', ⟨[], ?_, nofun⟩, ⟨[], ?_, nofun⟩⟩ hRa hal).1
    · simp [Stack.push_items, Stack.pop_items, hstack]
    · rw [hmem]
  obtain ⟨X, hX⟩ := hmain
  refine ⟨X, hX, fun x hx => ?_⟩
  obtain ⟨_, _, new, hnew', hiff, _⟩ :=
    epsilonClosure_spec nfa lookHave stack set sid hwf hsz hset hstack hsl
  rw [hX, List.append_assoc] at hnew'
  have hn : new = sid :: X ++ [p] := (List.append_cancel_left hnew').symm
  exact (hiff x).mp (by rw [hn]; simp [hx])

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.epsilonClosure_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms epsilonClosure_last

end Leangrep.RegexAutomata.Util.Determinize
namespace Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexAutomata (StateID PatternID MatchKind)
open Leangrep.RegexSyntax.Hir (LookSet)
open Leangrep.RegexAutomata.Nfa.Thompson (NFA)
open Leangrep.RegexAutomata.Util (SparseSet SparseSets)

/-! ## `nextTail_last` (P20.17c13): the prefix's loop state is last -/

/-- What `stepTargets` gives is a successor. -/
theorem stepTargets_succs (nfa : NFA) (u : Alphabet.Unit) (q r : StateID) (h : r ∈ stepTargets nfa u q) :
    r ∈ (nfa.state q).succs := by
  cases hst : nfa.state q with
  | byteRange trans =>
    simp only [stepTargets, hst] at h
    split at h
    · rw [List.mem_singleton.mp h]; simp [Nfa.Thompson.State.succs]
    · simp at h
  | sparse sp =>
    simp only [stepTargets, hst] at h
    have hmu : sp.matchesUnit u = some r := by simpa using h
    unfold Nfa.Thompson.SparseTransitions.matchesUnit at hmu
    obtain ⟨b, _, hb⟩ := Option.bind_eq_some_iff.mp hmu
    obtain ⟨t, ht, e⟩ := matchesByte_mem sp b r hb
    simp only [Nfa.Thompson.State.succs]
    exact List.mem_map.mpr ⟨t, ht, e⟩
  | union alts => simp [stepTargets, hst] at h
  | binaryUnion x y => simp [stepTargets, hst] at h
  | fail => simp [stepTargets, hst] at h
  | look l n => simp [stepTargets, hst] at h
  | capture n p g sl => simp [stepTargets, hst] at h
  | «match» pid => simp [stepTargets, hst] at h

/-- The roots the step loop uses, from states that are no prefix loop state, are no prefix state. -/
theorem roots_noprefix (nfa : NFA) (u : Alphabet.Unit) (hwf : nfa.WF) (hpre : nfa.PrefixShape)
    (hne : nfa.startAnchored ≠ nfa.startUnanchored) (T : List StateID)
    (hT : ∀ q ∈ T, q.asUsize < nfa.states.size) (hp : nfa.prefixState ∉ T) :
    ∀ r ∈ T.flatMap (stepTargets nfa u), r.asUsize < nfa.states.size ∧ nfa.isPrefixState r = false := by
  intro r hr
  obtain ⟨q, hq, hrq⟩ := List.mem_flatMap.mp hr
  have hs := stepTargets_succs nfa u q r hrq
  have hql := hT q hq
  refine ⟨hwf.succs_lt q hql r hs, ?_⟩
  have hqsu : q ≠ nfa.startUnanchored := by
    rintro rfl
    have := (hpre hne).1
    simp [stepTargets, this] at hrq
  have hqp : q ≠ nfa.prefixState := by rintro rfl; exact hp hq
  exact succ_not_prefix nfa q r hpre hne hql ((isPrefixState_false_iff nfa q hne).mpr ⟨hqsu, hqp⟩) hs

/-- Blocks of roots that are no prefix states, from a set with none, hold no prefix state. -/
theorem Blocks.noprefix {nfa : NFA} {lh : LookSet} {rs V0 V : List StateID} (h : Blocks nfa lh rs V0 V)
    (hwf : nfa.WF) (hpre : nfa.PrefixShape) (hne : nfa.startAnchored ≠ nfa.startUnanchored) :
    (∀ x ∈ V0, nfa.isPrefixState x = false) →
    (∀ r ∈ rs, r.asUsize < nfa.states.size ∧ nfa.isPrefixState r = false) →
    ∀ x ∈ V, nfa.isPrefixState x = false := by
  induction h with
  | nil V => intro h0 _; exact h0
  | cons r rs V new W hnew hcl t ih =>
    intro h0 hr
    refine ih ?_ (fun r' hr' => hr r' (List.mem_cons_of_mem _ hr'))
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h0 x hx
    · exact prefix_avoid nfa lh _ r x hwf hpre hne (hr r (List.mem_cons_self ..)).1
        (hr r (List.mem_cons_self ..)).2 ((hnew x).mp hx)

/-- A list with a state that is a match state, then `p` (not before): `p` is not in the part before the first one. -/
theorem takeWhile_snoc_not_mem {α : Type} (f : α → Bool) (p : α) :
    ∀ L0 : List α, (∃ x ∈ L0, f x = false) → p ∉ L0 → p ∉ (L0 ++ [p]).takeWhile f := by
  intro L0
  induction L0 with
  | nil => rintro ⟨x, hx, _⟩; cases hx
  | cons y L0 ih =>
    rintro ⟨x, hx, hfx⟩ hp
    have hpy : p ≠ y := fun h => hp (h ▸ List.mem_cons_self ..)
    have hpL : p ∉ L0 := fun h => hp (List.mem_cons_of_mem _ h)
    by_cases hy : f y = true
    · simp only [List.cons_append, List.takeWhile_cons, hy, ite_true, List.mem_cons, not_or]
      refine ⟨hpy, ih ?_ hpL⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [hy] at hfx; cases hfx
      · exact ⟨x, hx, hfx⟩
    · simp only [Bool.not_eq_true] at hy
      simp [hy]

/-- A `forIn` over a list in `Id` that may `break`, as `forIn_list_gen`, with the whole list `L` known at each step. -/
theorem forIn_list_gen2 {α β : Type} (F : α → β → Id (ForInStep β)) (Ok : α → Prop) (L : List α)
    (Inv : List α → β → Prop) (Final : β → Prop)
    (hnil : ∀ b, Inv L b → Final b)
    (hstep : ∀ P a rest b, P ++ a :: rest = L → Ok a → Inv P b →
      match (F a b).run with
      | .yield b' => Inv (P ++ [a]) b'
      | .done b' => Final b') :
    ∀ (l P : List α) (b : β), P ++ l = L → (∀ x ∈ l, Ok x) → Inv P b → Final (forIn (m := Id) l b F) := by
  intro l
  induction l with
  | nil => intro P b hL _ h; rw [List.forIn_nil]; rw [List.append_nil] at hL; subst hL; exact hnil b h
  | cons a l ih =>
    intro P b hL hok h
    have := hstep P a l b hL (hok a (List.mem_cons_self ..)) h
    rw [List.forIn_cons]
    change Final (match F a b with | .done x => x | .yield x => forIn (m := Id) l x F)
    revert this
    change (match (F a b) with | .yield b' => Inv (P ++ [a]) b' | .done b' => Final b') → _
    generalize F a b = r
    cases r with
    | done x => exact id
    | yield x =>
      intro h'
      exact ih (P ++ [a]) x (by simpa using hL) (fun y hy => hok y (List.mem_cons_of_mem _ hy)) h'

/-- The conclusion of `nextTail_last` for a set of members: the unanchored start, then a tail ending with the loop state,
each reached from the start. -/
def LastQ (nfa : NFA) (lh : LookSet) (S : SparseSet) : Prop :=
  ∃ A X, SparseSet.members S = A ++ nfa.startUnanchored :: X ∧ X.getLast? = some nfa.prefixState ∧
    ∀ x ∈ X, nfa.EpsReachL lh (fun _ => False) nfa.startUnanchored x

/-- A chain avoiding a set avoids nothing. -/
theorem epsReachL_mono_false {nfa : NFA} {lh : LookSet} {S : StateID → Prop} {a c : StateID}
    (h : nfa.EpsReachL lh S a c) : nfa.EpsReachL lh (fun _ => False) a c := by
  induction h with
  | refl a _ => exact .refl a id
  | step a b c _ hst _ ih => exact .step a b c id hst ih

/-- The last step of the loop: the closure of the unanchored start, from a set with no prefix state. -/
theorem lastQ_step (nfa : NFA) (lh : LookSet) (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT)
    (hpre : nfa.PrefixShape) (hne : nfa.startAnchored ≠ nfa.startUnanchored) (c2 : SparseSet) (stk : Stack)
    (hc : c2.Wf nfa.states.size) (hstk : stk.items = #[])
    (hnp : ∀ x ∈ SparseSet.members c2, nfa.isPrefixState x = false) :
    LastQ nfa lh (epsilonClosure nfa nfa.startUnanchored lh stk c2).2 := by
  obtain ⟨hsu, hpst, hap, hpsu, hrest⟩ := hpre hne
  have hpe : (nfa.state nfa.prefixState).isEpsilon = false := by
    rw [hpst]; rfl
  have hpp : nfa.isPrefixState nfa.prefixState = true := by
    cases h : nfa.isPrefixState nfa.prefixState
    · exact absurd rfl ((isPrefixState_false_iff nfa _ hne).mp h).2
    · rfl
  have hsp : nfa.isPrefixState nfa.startUnanchored = true := by
    cases h : nfa.isPrefixState nfa.startUnanchored
    · exact absurd rfl ((isPrefixState_false_iff nfa _ hne).mp h).1
    · rfl
  have ha0 : nfa.isPrefixState nfa.startAnchored = false :=
    (isPrefixState_false_iff nfa _ hne).mpr ⟨hne, hap⟩
  obtain ⟨X, hX, hXr⟩ := epsilonClosure_last nfa lh stk c2 nfa.startUnanchored nfa.startAnchored nfa.prefixState hwf hsz hc
    hstk hwf.unanchored_lt hsu hpe (fun h => by have := hnp _ h; rw [hsp] at this; cases this)
    (fun h => by have := hnp _ h; rw [hpp] at this; cases this)
    (fun y hy hyp => by
      have := prefix_avoid nfa lh _ _ y hwf hpre hne hwf.anchored_lt ha0 hy
      rw [hyp, hpp] at this; cases this)
  refine ⟨SparseSet.members c2, X ++ [nfa.prefixState], ?_, by simp, ?_⟩
  · rw [hX]; simp
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact epsReachL_mono_false (hXr x hx)
    · rw [List.mem_singleton.mp hx]
      exact .step _ _ _ id (by unfold NFA.EpsStepL; rw [hsu]; exact Or.inr rfl) (.refl _ id)

/-- `nextLoop` on a list `L0 ++ [p]` with no match state before `p`: the loop state's step is the last, so the new set
ends with the closure of the unanchored start, which ends with `p`. After `nextLoop_spec`. -/
theorem nextLoop_last (nfa : NFA) (kind : MatchKind) (unit : Alphabet.Unit) (s1 s2 : SparseSet)
    (b0 : StateBuilderMatches) (stack : Stack) (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT)
    (hb0 : b0.Wf) (hs1 : s1.Wf nfa.states.size) (hs2 : s2.Wf nfa.states.size)
    (hstack : stack.items = #[]) (hs2e : SparseSet.members s2 = [])
    (hpre : nfa.PrefixShape) (hne : nfa.startAnchored ≠ nfa.startUnanchored)
    (L0 : List StateID) (hL : SparseSet.members s1 = L0 ++ [nfa.prefixState])
    (hL0 : ∀ x ∈ L0, nfa.isMatchState x = false)
    (hpm : stepTargets nfa unit nfa.prefixState = [nfa.startUnanchored]) :
    LastQ nfa b0.lookHave (nextLoop nfa kind unit s1 b0 stack s2).2.2 := by
  obtain ⟨hsu, hpst, hap, hpsu, hrest⟩ := hpre hne
  have hpre' : nfa.PrefixShape := fun _ => ⟨hsu, hpst, hap, hpsu, hrest⟩
  have hpL0 : nfa.prefixState ∉ L0 := by
    have := hs1.nodup
    rw [hL] at this
    intro h
    exact (List.nodup_append.mp this).2.2 _ h _ (List.mem_singleton_self _) rfl
  have hpnm : nfa.isMatchState nfa.prefixState = false := by simp [NFA.isMatchState, hpst]
  have hok : ∀ x ∈ SparseSet.members s1, x.asUsize < nfa.states.size ∧ nfa.isMatchState x = false := by
    intro x hx
    refine ⟨hs1.lt hx, ?_⟩
    rw [hL] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hL0 x hx
    · rw [List.mem_singleton.mp hx]; exact hpnm
  have hsul : nfa.startUnanchored.asUsize < nfa.states.size := hwf.unanchored_lt
  simp only [nextLoop, Id.run_bind, Id.run_pure]
  rw [← Array.forIn_toList, SparseSet.iter_toList s1 _ hs1]
  refine forIn_list_gen2 _ (fun x => x.asUsize < nfa.states.size ∧ nfa.isMatchState x = false) (SparseSet.members s1)
    (fun P r => NLInv nfa unit b0 s2 P r ∧ (P = SparseSet.members s1 → LastQ nfa b0.lookHave r.1))
    (fun r => LastQ nfa b0.lookHave r.1) (fun r h => h.2 rfl) ?_ (SparseSet.members s1) []
    (s2, stack, b0) (by simp) hok ⟨⟨hs2, hstack, rfl, nofun, by simpa using Blocks.nil _⟩, fun h => ?_⟩
  · intro P a rest b hPL hok' hI
    obtain ⟨c2, stk, B⟩ := b
    obtain ⟨hN, hQ⟩ := hI
    have hI' := hN
    obtain ⟨h1, h2, h3, h4, h5⟩ := hN
    dsimp only at h1 h2 h3
    subst h3
    by_cases hlast : P ++ [a] = SparseSet.members s1
    · rw [hL] at hlast
      obtain ⟨hPe, hae⟩ := List.append_inj' hlast rfl
      have hae' : a = nfa.prefixState := List.singleton_inj.mp hae
      subst hae'
      subst hPe
      have hm : (⟨0, 255, nfa.startUnanchored⟩ : Nfa.Thompson.Transition).matchesUnit unit = true := by
        by_cases hm : (⟨0, 255, nfa.startUnanchored⟩ : Nfa.Thompson.Transition).matchesUnit unit = true
        · exact hm
        · simp [stepTargets, hpst, hm] at hpm
      simp only [hpst, hm, ite_true, Id.run_pure]
      have hnoP : ∀ x ∈ SparseSet.members c2, nfa.isPrefixState x = false :=
        Blocks.noprefix h5 hwf hpre' hne (by rw [hs2e]; nofun)
          (roots_noprefix nfa unit hwf hpre' hne P (fun q hq => (hok q (by rw [hL]; exact List.mem_append_left _ hq)).1)
            hpL0)
      exact ⟨NLInv.closure hwf hsz hI' _ hpnm nfa.startUnanchored hpm hsul,
        fun _ => lastQ_step nfa _ hwf hsz hpre' hne c2 stk h1 h2 hnoP⟩
    · have hlt : ∀ t, t ∈ (nfa.state a).succs → t.asUsize < nfa.states.size := fun t ht => hwf.succs_lt a hok'.1 t ht
      have hnm := hok'.2
      have hQ' : ∀ (r : SparseSet × Stack × StateBuilderMatches),
          NLInv nfa unit B (s2) (P ++ [a]) r → NLInv nfa unit B s2 (P ++ [a]) r ∧
            (P ++ [a] = SparseSet.members s1 → LastQ nfa B.lookHave r.1) :=
        fun r h => ⟨h, fun h' => absurd h' hlast⟩
      cases hst : nfa.state a with
      | union alts =>
        simp only [Id.run_pure]
        exact hQ' _ (hI'.skip a hnm (by simp [stepTargets, hst]))
      | binaryUnion x y =>
        simp only [Id.run_pure]
        exact hQ' _ (hI'.skip a hnm (by simp [stepTargets, hst]))
      | fail =>
        simp only [Id.run_pure]
        exact hQ' _ (hI'.skip a hnm (by simp [stepTargets, hst]))
      | look l n =>
        simp only [Id.run_pure]
        exact hQ' _ (hI'.skip a hnm (by simp [stepTargets, hst]))
      | capture n p g sl =>
        simp only [Id.run_pure]
        exact hQ' _ (hI'.skip a hnm (by simp [stepTargets, hst]))
      | «match» pid =>
        exfalso
        have hma : nfa.isMatchState a = true := by simp [NFA.isMatchState, hst]
        rw [hnm] at hma
        cases hma
      | byteRange trans =>
        simp only
        by_cases hm : trans.matchesUnit unit = true
        · simp only [hm, ite_true, Id.run_pure]
          exact hQ' _ (NLInv.closure hwf hsz hI' a hnm trans.next (by simp [stepTargets, hst, hm])
            (hlt _ (by simp [hst, Nfa.Thompson.State.succs])))
        · simp only [hm]
          exact hQ' _ (hI'.skip a hnm (by simp [stepTargets, hst, hm]))
      | sparse sp =>
        simp only
        cases hmu : sp.matchesUnit unit with
        | none =>
          simp only [Id.run_pure]
          exact hQ' _ (hI'.skip a hnm (by simp [stepTargets, hst, hmu]))
        | some nxt =>
          simp only [Id.run_pure]
          have hn : nxt.asUsize < nfa.states.size := by
            apply hlt
            unfold Nfa.Thompson.SparseTransitions.matchesUnit at hmu
            obtain ⟨b, _, hb⟩ := Option.bind_eq_some_iff.mp hmu
            obtain ⟨t, ht, e⟩ := matchesByte_mem sp b nxt hb
            simp only [hst, Nfa.Thompson.State.succs]
            exact List.mem_map.mpr ⟨t, ht, e⟩
          exact hQ' _ (NLInv.closure hwf hsz hI' a hnm nxt (by simp [stepTargets, hst, hmu]) hn)
  · rw [hL] at h; simp at h

theorem nextTail_last (nfa : NFA) (kind : MatchKind) (b : UInt8) (s1 s2 : SparseSet) (stack : Stack)
    (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT) (hkind : kind = .leftmostFirst)
    (hrev : nfa.reverse = false) (hs1 : s1.Wf nfa.states.size) (hs2 : s2.Wf nfa.states.size)
    (hs2e : s2.len = 0) (hstack : stack.items = #[]) (hpre : nfa.PrefixShape)
    (hne : nfa.startAnchored ≠ nfa.startUnanchored)
    (hl : nfa.prefixState ∈ SparseSet.members s1 → (SparseSet.members s1).getLast? = some nfa.prefixState) :
    nfa.prefixState ∈ SparseSet.members (nextTail nfa kind (.u8 b) StateBuilderEmpty.new s1 s2 stack).2.1.set2 →
      ∃ A X, SparseSet.members (nextTail nfa kind (.u8 b) StateBuilderEmpty.new s1 s2 stack).2.1.set2 =
          A ++ nfa.startUnanchored :: X ∧
        X.getLast? = some nfa.prefixState ∧
        ∀ x ∈ X, nfa.EpsReachL (behindLook nfa b) (fun _ => False) nfa.startUnanchored x := by
  obtain ⟨hsu, hpst, hap, hpsu, hrest⟩ := hpre hne
  have hpre' : nfa.PrefixShape := fun _ => ⟨hsu, hpst, hap, hpsu, hrest⟩
  obtain ⟨lh, hz⟩ := tailBuilder_zinv nfa (.u8 b)
  have hb0 := hz.1.1
  have hlh := tailBuilder_lookHave nfa b hrev
  have hm2 : SparseSet.members s2 = [] := by simp [SparseSet.members, hs2e]
  have hset2 : SparseSet.members (nextTail nfa kind (.u8 b) StateBuilderEmpty.new s1 s2 stack).2.1.set2 =
      SparseSet.members (nextLoop nfa kind (.u8 b) s1 (tailBuilder nfa (.u8 b) StateBuilderEmpty.new) stack s2).2.2 := by
    rw [nextTail_eq]
    generalize nextLoop nfa kind (.u8 b) s1 (tailBuilder nfa (.u8 b) StateBuilderEmpty.new) stack s2 = L
    obtain ⟨B, stk, S2⟩ := L
    dsimp only
    obtain ⟨B', he, _⟩ := tailFinish_cases nfa (.u8 b) s1 B stk S2
    rw [he]
  rw [hset2, ← hlh]
  obtain ⟨_, _, _, hbl⟩ := nextLoop_spec nfa kind (.u8 b) s1 s2 (tailBuilder nfa (.u8 b) StateBuilderEmpty.new) stack hwf hsz
    hkind hb0 hs1 hs2 hstack
  have hpp : nfa.isPrefixState nfa.prefixState = true := by
    cases h : nfa.isPrefixState nfa.prefixState
    · exact absurd rfl ((isPrefixState_false_iff nfa _ hne).mp h).2
    · rfl
  by_cases hpT : nfa.prefixState ∈ (SparseSet.members s1).takeWhile (fun q => !nfa.isMatchState q)
  · -- the loop reaches the loop state
    have hpL : nfa.prefixState ∈ SparseSet.members s1 := (List.takeWhile_sublist _).subset hpT
    obtain ⟨L0, hL⟩ := List.getLast?_eq_some_iff.mp (hl hpL)
    have hpL0 : nfa.prefixState ∉ L0 := by
      have := hs1.nodup
      rw [hL] at this
      intro h
      exact (List.nodup_append.mp this).2.2 _ h _ (List.mem_singleton_self _) rfl
    have hall : ∀ x ∈ L0, nfa.isMatchState x = false := by
      intro x hx
      cases hmx : nfa.isMatchState x
      · rfl
      · exfalso
        rw [hL] at hpT
        exact takeWhile_snoc_not_mem (fun q => !nfa.isMatchState q) _ L0 ⟨x, hx, by simp [hmx]⟩ hpL0 hpT
    have hpm : stepTargets nfa (.u8 b) nfa.prefixState = [nfa.startUnanchored] := by
      have : (⟨0, 255, nfa.startUnanchored⟩ : Nfa.Thompson.Transition).matchesUnit (.u8 b) = true := by
        simp [Nfa.Thompson.Transition.matchesUnit, Nfa.Thompson.Transition.matchesByte, Alphabet.Unit.asU8,
          UInt8.le_iff_toNat_le]
        have := UInt8.toNat_lt b
        omega
      simp [stepTargets, hpst, this]
    intro _
    exact nextLoop_last nfa kind (.u8 b) s1 s2 _ stack hwf hsz hz.1.1 hs1 hs2 hstack hm2 hpre' hne L0 hL hall hpm
  · -- the loop state is not stepped: no prefix state in the new list
    intro hmem
    exfalso
    have hnp := Blocks.noprefix hbl hwf hpre' hne (by rw [hm2]; nofun)
      (roots_noprefix nfa (.u8 b) hwf hpre' hne _ (fun q hq => hs1.lt ((List.takeWhile_sublist _).subset hq)) hpT)
      _ hmem
    rw [hpp] at hnp
    cases hnp


/-- info: 'Leangrep.RegexAutomata.Util.Determinize.nextTail_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nextTail_last

end Leangrep.RegexAutomata.Util.Determinize
namespace Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexAutomata (StateID PatternID MatchKind)
open Leangrep.RegexSyntax.Hir (LookSet)
open Leangrep.RegexAutomata.Nfa.Thompson (NFA)
open Leangrep.RegexAutomata.Util (SparseSet SparseSets)

/-! ## `recomp_last` (P20.17c14): the loop state stays last when `recomp` re-closes the state -/

/-- `lookAfter` only inserts into the state's `lookHave`. -/
theorem lookAfter_mono (nfa : NFA) (S : State) (u : Alphabet.Unit) (l : RegexSyntax.Hir.Look)
    (h : S.lookHave.contains l = true) : (lookAfter nfa S u).contains l = true := by
  unfold lookAfter
  simp only [Id.run, pure, contains_ite_id, contains_insert_dec, h, Bool.true_or, ite_self]

/-- A bigger look set takes every step a smaller one takes. -/
theorem epsStepL_mono {nfa : NFA} {lh lh' : LookSet} (hm : ∀ l, lh.contains l = true → lh'.contains l = true)
    {a b : StateID} (h : nfa.EpsStepL lh a b) : nfa.EpsStepL lh' a b := by
  cases hs : nfa.state a <;> simp only [NFA.EpsStepL, hs] at h ⊢ <;>
    first | exact h | exact ⟨hm _ h.1, h.2⟩

theorem Blocks.closed {nfa : NFA} {lh : LookSet} {rs V0 W : List StateID} (h : Blocks nfa lh rs V0 W) :
    (∀ x ∈ V0, ∀ y, nfa.EpsStepL lh x y → y ∈ V0) → ∀ x ∈ W, ∀ y, nfa.EpsStepL lh x y → y ∈ W := by
  induction h with
  | nil V => intro hc; exact hc
  | cons r rs V new W hnew hcl t ih =>
    intro hc
    refine ih ?_
    intro x hx y hy
    rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append_left _ (hc x hx y hy)
    · exact hcl x hx y hy

/-- A chain from a member of a closed set stays in it. -/
theorem epsReachL_mem {nfa : NFA} {lh : LookSet} {S : StateID → Prop} {W : List StateID} {a x : StateID}
    (h : nfa.EpsReachL lh S a x) (hc : ∀ y ∈ W, ∀ z, nfa.EpsStepL lh y z → z ∈ W) (ha : a ∈ W) : x ∈ W := by
  induction h with
  | refl a _ => exact ha
  | step a b c _ hst _ ih => exact ih (hc a ha b hst)

theorem closureFold_inv (nfa : NFA) (lookHave : LookSet) (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT) :
    ∀ (l : List StateID) (stack : Stack) (set : SparseSet), set.Wf nfa.states.size → stack.items = #[] →
    (∀ x ∈ l, x.asUsize < nfa.states.size) →
    (l.foldl (fun (p : Stack × SparseSet) id => epsilonClosure nfa id lookHave p.1 p.2) (stack, set)).2.Wf
        nfa.states.size ∧
      (l.foldl (fun (p : Stack × SparseSet) id => epsilonClosure nfa id lookHave p.1 p.2) (stack, set)).1.items
        = #[] := by
  intro l
  induction l with
  | nil => intro stack set h1 h2 _; exact ⟨h1, h2⟩
  | cons x l ih =>
    intro stack set h1 h2 h3
    obtain ⟨a1, a2, _⟩ := epsilonClosure_spec nfa lookHave stack set x hwf hsz h1 h2 (h3 x (by simp))
    exact ih _ _ a1 a2 (fun y hy => h3 y (by simp [hy]))

/-- The closure of a member inserts nothing. -/
theorem closure_member_noop (nfa : NFA) (lookHave : LookSet) (stack : Stack) (set : SparseSet) (sid : StateID)
    (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT) (hset : set.Wf nfa.states.size)
    (hstack : stack.items = #[]) (hsid : sid.asUsize < nfa.states.size) (hmem : sid ∈ SparseSet.members set) :
    SparseSet.members (epsilonClosure nfa sid lookHave stack set).2 = SparseSet.members set ∧
      (epsilonClosure nfa sid lookHave stack set).2.Wf nfa.states.size ∧
      (epsilonClosure nfa sid lookHave stack set).1.items = #[] := by
  obtain ⟨a1, a2, new, hm, hr, _⟩ := epsilonClosure_spec nfa lookHave stack set sid hwf hsz hset hstack hsid
  have hn : new = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r hr'
    have := (hr r).mp hr'
    cases this with
    | refl _ ha => exact ha hmem
    | step _ _ _ ha _ _ => exact ha hmem
  rw [hm, hn, List.append_nil]
  exact ⟨rfl, a1, a2⟩

theorem closureFold_noop (nfa : NFA) (lookHave : LookSet) (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT) :
    ∀ (X : List StateID) (stack : Stack) (set : SparseSet), set.Wf nfa.states.size → stack.items = #[] →
    (∀ x ∈ X, x ∈ SparseSet.members set ∧ x.asUsize < nfa.states.size) →
    SparseSet.members
      (X.foldl (fun (p : Stack × SparseSet) id => epsilonClosure nfa id lookHave p.1 p.2) (stack, set)).2 =
      SparseSet.members set := by
  intro X
  induction X with
  | nil => intro _ _ _ _ _; rfl
  | cons x X ih =>
    intro stack set h1 h2 h3
    obtain ⟨hm, a1, a2⟩ := closure_member_noop nfa lookHave stack set x hwf hsz h1 h2 (h3 x (by simp)).2
      (h3 x (by simp)).1
    simp only [List.foldl_cons]
    rw [ih _ _ a1 a2 (fun y hy => by rw [hm]; exact h3 y (by simp [hy])), hm]


/-- The ids of a good state, and `recomp` as the fold of closures when it re-closes. -/
theorem recomp_eq_fold (nfa : NFA) (S : State) (u : Alphabet.Unit) (hsz : nfa.states.size ≤ StateID.LIMIT)
    (hS : S.Ok nfa) :
    S.decode.ids.Nodup ∧ (∀ x ∈ S.decode.ids, x.asUsize < nfa.states.size) ∧
      (S.lookNeed.isEmpty = false →
        ((lookAfter nfa S u).subtract S.lookHave |>.intersect S.lookNeed).isEmpty = false →
        recomp nfa S u = SparseSet.members
          ((S.decode.ids.foldl (fun (p : Stack × SparseSet) id => epsilonClosure nfa id (lookAfter nfa S u) p.1 p.2)
            ({}, SparseSet.new nfa.states.size)).2)) := by
  have hnew := (SparseSet.resize_wf ({ len := 0, dense := #[], sparse := #[] } : SparseSet) nfa.states.size hsz)
  have hN : (SparseSet.new nfa.states.size).Wf nfa.states.size := hnew.1
  have hNm : SparseSet.members (SparseSet.new nfa.states.size) = [] := hnew.2
  obtain ⟨b, ids, hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ := hS
  have hdec : S.iterNfaStateIds.toList = ids := by
    have := State.decode_ids_addNfaStateIds b ids hb1 hb2 (fun x hx => Nat.lt_of_lt_of_le (hb3 x hx) hsz)
    rw [← hb6] at this
    exact this
  have hdec' : S.decode.ids = ids := hdec
  rw [hdec']
  refine ⟨hb4, hb3, fun h1 h2 => ?_⟩
  have hI := insertFold_members nfa.states.size hsz ids (SparseSet.new nfa.states.size) hN hb4 hb3
    (by rw [hNm]; simp)
  rw [hNm, List.nil_append] at hI
  have hI' : (S.iterNfaStateIds.foldl (fun s x => (s.insert x).1) (SparseSet.new nfa.states.size)) =
      ids.foldl (fun s x => (s.insert x).1) (SparseSet.new nfa.states.size) := by
    rw [← hdec, Array.foldl_toList]
  rw [← hI'] at hI
  obtain ⟨hIw, hIm⟩ := hI
  unfold recomp
  simp only [h1, Bool.false_eq_true, ite_false, h2]
  rw [← Array.foldl_toList, SparseSet.iter_toList _ _ hIw, hIm]

/-- The ids split at the unanchored start. -/
theorem getLast?_mid {α : Type} (A X : List α) (s p : α) (hX : X.getLast? = some p) :
    (A ++ s :: X).getLast? = some p := by
  obtain ⟨L0, hL⟩ := List.getLast?_eq_some_iff.mp hX
  exact List.getLast?_eq_some_iff.mpr ⟨A ++ s :: L0, by rw [hL]; simp⟩

theorem recomp_last (nfa : NFA) (S : State) (u : Alphabet.Unit) (A X : List StateID) (hwf : nfa.WF)
    (hsz : nfa.states.size ≤ StateID.LIMIT) (hS : S.Ok nfa) (hpre : nfa.PrefixShape)
    (hne : nfa.startAnchored ≠ nfa.startUnanchored)
    (hids : S.decode.ids = A ++ nfa.startUnanchored :: X) (hX : X.getLast? = some nfa.prefixState)
    (hreach : ∀ x ∈ X, nfa.EpsReachL S.lookHave (fun _ => False) nfa.startUnanchored x) :
    (recomp nfa S u).getLast? = some nfa.prefixState := by
  obtain ⟨hnd, hlt, hfold⟩ := recomp_eq_fold nfa S u hsz hS
  obtain ⟨_, _, _, hcase⟩ := recomp_blocks nfa S u hwf hsz hS
  rcases hcase with ⟨he, _⟩ | ⟨h1, h2, _⟩
  · rw [he, hids]; exact getLast?_mid A X _ _ hX
  rw [hfold h1 h2, hids]
  rw [hids] at hnd hlt
  obtain ⟨hsu, hpst, hap, hpsu, hrest⟩ := hpre hne
  have hpe : (nfa.state nfa.prefixState).isEpsilon = false := by
    rw [hpst]; rfl
  have hpp : nfa.isPrefixState nfa.prefixState = true := by
    cases h : nfa.isPrefixState nfa.prefixState
    · exact absurd rfl ((isPrefixState_false_iff nfa _ hne).mp h).2
    · rfl
  have hsp : nfa.isPrefixState nfa.startUnanchored = true := by
    cases h : nfa.isPrefixState nfa.startUnanchored
    · exact absurd rfl ((isPrefixState_false_iff nfa _ hne).mp h).1
    · rfl
  have ha0 : nfa.isPrefixState nfa.startAnchored = false :=
    (isPrefixState_false_iff nfa _ hne).mpr ⟨hne, hap⟩
  have hnd' := List.nodup_append.mp hnd
  obtain ⟨L0, hL⟩ := List.getLast?_eq_some_iff.mp hX
  have hpX : nfa.prefixState ∈ X := by rw [hL]; simp
  have hAlt : ∀ x ∈ A, x.asUsize < nfa.states.size := fun x hx => hlt x (List.mem_append_left _ hx)
  have hApre : ∀ x ∈ A, nfa.isPrefixState x = false := by
    intro x hx
    rw [isPrefixState_false_iff nfa x hne]
    exact ⟨fun h => hnd'.2.2 x hx _ (by simp) h, fun h => hnd'.2.2 x hx _ (List.mem_cons_of_mem _ hpX) h⟩
  have hnew := (SparseSet.resize_wf ({ len := 0, dense := #[], sparse := #[] } : SparseSet) nfa.states.size hsz)
  have hN : (SparseSet.new nfa.states.size).Wf nfa.states.size := hnew.1
  have hNm : SparseSet.members (SparseSet.new nfa.states.size) = [] := hnew.2
  generalize hlh : lookAfter nfa S u = lh at *
  obtain ⟨r1, hr1⟩ : ∃ r1, r1 = A.foldl (fun (p : Stack × SparseSet) id => epsilonClosure nfa id lh p.1 p.2)
    ({}, SparseSet.new nfa.states.size) := ⟨_, rfl⟩
  obtain ⟨w1, k1⟩ := closureFold_inv nfa lh hwf hsz A {} (SparseSet.new nfa.states.size) hN rfl hAlt
  have hb1 := closureFold_blocks_list nfa lh hwf hsz A {} (SparseSet.new nfa.states.size) hN rfl hAlt
  rw [hNm, ← hr1] at hb1
  rw [← hr1] at w1 k1
  have hnp1 : ∀ x ∈ SparseSet.members r1.2, nfa.isPrefixState x = false :=
    hb1.noprefix hwf hpre hne (by nofun) (fun r hr => ⟨hAlt r hr, hApre r hr⟩)
  have hsl : nfa.startUnanchored.asUsize < nfa.states.size := hwf.unanchored_lt
  have hsl' : (A ++ [nfa.startUnanchored]).foldl (fun (p : Stack × SparseSet) id => epsilonClosure nfa id lh p.1 p.2)
      ({}, SparseSet.new nfa.states.size) = epsilonClosure nfa nfa.startUnanchored lh r1.1 r1.2 := by
    rw [List.foldl_append, ← hr1]; rfl
  have hb2 := closureFold_blocks_list nfa lh hwf hsz (A ++ [nfa.startUnanchored]) {} (SparseSet.new nfa.states.size)
    hN rfl (fun x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · exact hAlt x hx
      · rw [List.mem_singleton.mp hx]; exact hsl)
  rw [hNm, hsl'] at hb2
  obtain ⟨X', hX', hXr⟩ := epsilonClosure_last nfa lh r1.1 r1.2 nfa.startUnanchored nfa.startAnchored nfa.prefixState
    hwf hsz w1 k1 hsl hsu hpe (fun h => by have := hnp1 _ h; rw [hsp] at this; cases this)
    (fun h => by have := hnp1 _ h; rw [hpp] at this; cases this)
    (fun y hy hyp => by
      have := prefix_avoid nfa lh _ _ y hwf hpre hne hwf.anchored_lt ha0 hy
      rw [hyp, hpp] at this; cases this)
  obtain ⟨w2, k2, _⟩ := epsilonClosure_spec nfa lh r1.1 r1.2 nfa.startUnanchored hwf hsz w1 k1 hsl
  have hcl2 := hb2.closed (by nofun)
  have hsu2 : nfa.startUnanchored ∈ SparseSet.members (epsilonClosure nfa nfa.startUnanchored lh r1.1 r1.2).2 :=
    hb2.root_mem _ (by simp)
  have hfold' : (A ++ nfa.startUnanchored :: X).foldl (fun (p : Stack × SparseSet) id => epsilonClosure nfa id lh p.1 p.2)
      ({}, SparseSet.new nfa.states.size) =
      X.foldl (fun (p : Stack × SparseSet) id => epsilonClosure nfa id lh p.1 p.2)
        (epsilonClosure nfa nfa.startUnanchored lh r1.1 r1.2) := by
    rw [← hsl', ← List.foldl_append]; simp
  rw [hfold', closureFold_noop nfa lh hwf hsz X _ _ w2 k2]
  · rw [hX']; exact List.getLast?_eq_some_iff.mpr ⟨_, rfl⟩
  · intro x hx
    refine ⟨epsReachL_mem (hreach x hx) (fun y hy z hz => hcl2 y hy z (epsStepL_mono (fun l hl => by rw [← hlh]; exact lookAfter_mono nfa S u l hl) hz)) hsu2,
      hlt x (by simp [hx])⟩

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.recomp_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms recomp_last

end Leangrep.RegexAutomata.Util.Determinize

namespace Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexAutomata (StateID PatternID MatchKind)
open Leangrep.RegexSyntax.Hir (LookSet)
open Leangrep.RegexAutomata.Nfa.Thompson (NFA)
open Leangrep.RegexAutomata.Util (SparseSet SparseSets)

/-! ## `epsReachL_sound` (P20.17c15a): a chain under look facts that hold is a chain of the NFA's own epsilon steps -/

theorem epsReachL_sound (nfa : NFA) (hay : ByteArray) (hs pos : Nat) (lh : LookSet) (S : StateID → Prop)
    (a b : StateID)
    (hlook : ∀ q l n, nfa.state q = .look l n → lh.contains l = true →
      nfa.lookMatcher.matches l hay pos hs = true)
    (h : nfa.EpsReachL lh S a b) : nfa.EpsReach hay hs pos S a b := by
  induction h with
  | refl a ha => exact .refl a ha
  | step a b c ha hab _ ih =>
    refine .step a b c ha ?_ ih
    rw [NFA.epsStep_iff]
    unfold NFA.EpsStepL at hab
    cases hst : nfa.state a with
    | look l next =>
      rw [hst] at hab
      exact ⟨hlook a l next hst hab.1, hab.2⟩
    | _ => rw [hst] at hab; exact hab

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.epsReachL_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms epsReachL_sound

end Leangrep.RegexAutomata.Util.Determinize

namespace Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexAutomata (StateID PatternID MatchKind)
open Leangrep.RegexSyntax.Hir (LookSet)
open Leangrep.RegexAutomata.Nfa.Thompson (NFA)
open Leangrep.RegexAutomata.Util (SparseSet SparseSets)
open Leangrep.RegexAutomata.Util.Start (Start StartByteMap)

/-! ## P20.17e1 (session 344): the start states: `setLookbehindFromStart_wf`, `startBuilder_spec`, `startBuilder_universal`

`startBuilder` is `Lazy.cacheStartOne`'s pure part. `sls_ex` / `sls_basic`: the builder `setLookbehindFromStart` leaves
(from the empty builder) has a closed header, no match and no pattern IDs, and `lookNeed` empty (`SxI`: the flags and
`lookHave` as given). `startBuilder_universal` needs the closure of the unanchored start not to depend on `lookHave`
when no look state is reachable: `epsilonClosure_lookfree` (a two-run copy of `epsilonClosure_congr`'s loops, with the
states met kept in a set `Pr` that holds no look state; `loop_eq2`, `ecIn_nolook`, `ecIn_pr`, `ecInner_lookfree`,
`ecOut_lookfree`), and the look-need bits stay empty when no look state is added (`lookNeed_anStep_nolook`,
`addNfaStates_lookNeed_nolook`). -/

theorem wf_ite (c : Prop) [Decidable c] (a b : StateBuilderMatches) (ha : a.Wf) (hb : b.Wf) : (if c then a else b).Wf := by
  split <;> assumption

theorem setLookbehindFromStart_wf (nfa : NFA) (start : Start) (b : StateBuilderMatches) (h : b.Wf) :
    (setLookbehindFromStart nfa start b).Wf := by
  have hw := fun (b : StateBuilderMatches) (h : b.Wf) => StateBuilderMatches.setIsFromWord_wf b h
  have hc := fun (b : StateBuilderMatches) (h : b.Wf) => StateBuilderMatches.setIsHalfCrlf_wf b h
  have hl := fun (b : StateBuilderMatches) f (h : b.Wf) => StateBuilderMatches.setLookHave_wf b f h
  unfold setLookbehindFromStart
  cases start <;> simp only [Id.run, pure]
  all_goals repeat' first | refine wf_ite _ _ _ ?_ ?_ | refine hl _ _ ?_ | refine hw _ ?_ | refine hc _ ?_ | exact h

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.setLookbehindFromStart_wf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms setLookbehindFromStart_wf

/-- A start builder: header ok, no match and no pattern IDs (`byte 0 &&& 3 = 0`), `lookNeed` empty, the flags and `lookHave` as given. -/
def SxI (b : StateBuilderMatches) (fw hc : Bool) (lh : LookSet) : Prop :=
  MFl b lh fw hc ∧ b.bytes[0]! &&& 3 = 0

theorem SxI_new : SxI StateBuilderEmpty.new.intoMatches false false LookSet.empty := by
  have := MInv_init.mfl
  exact ⟨this, by decide +kernel⟩

theorem SxI_setLH {b : StateBuilderMatches} {fw hc : Bool} {lh : LookSet} (f : LookSet → LookSet)
    (h : SxI b fw hc lh) : SxI (b.setLookHave f) fw hc (f lh) := by
  obtain ⟨⟨hw, h2, h1, h3, h4⟩, h0⟩ := h
  have h9 := hw.1
  have e0 : (b.setLookHave f).bytes[0]! = b.bytes[0]! := by
    simp only [StateBuilderMatches.setLookHave, ReprVec.setLookHave]
    exact getElem!_writeRepr_out (f (ReprSlice.lookHave b.bytes)) b.bytes 1 (by omega) 0 (Or.inl (by omega))
  refine ⟨⟨StateBuilderMatches.setLookHave_wf b f hw, ?_, ?_, ?_, ?_⟩, by rw [e0]; exact h0⟩
  · simp only [StateBuilderMatches.setLookHave, ReprVec.setLookHave, ReprSlice.lookNeed]
    rw [readRepr_congr _ b.bytes 5 fun i h1 h2 => getElem!_writeRepr_out _ _ 1 (by omega) i (by omega)]
    exact h2
  · simp only [StateBuilderMatches.setLookHave, ReprVec.setLookHave, ReprSlice.lookHave]
    rw [readRepr_writeRepr _ _ 1 (by omega)]
    rw [← h1]; rfl
  · simp only [ReprSlice.isFromWord, e0]; exact h3
  · simp only [ReprSlice.isHalfCrlf, e0]; exact h4

theorem bits4 (x : UInt8) : ((x ||| 4) &&& 4 != 0) = true ∧ ((x ||| 4) &&& 8 != 0) = (x &&& 8 != 0) := by
  have key : ∀ y : BitVec 8, ((y ||| 4#8) &&& 4#8 != 0#8) = true ∧ ((y ||| 4#8) &&& 8#8 != 0#8) = (y &&& 8#8 != 0#8) := by
    decide +kernel
  have e : ∀ u : UInt8, (u != 0) = (u.toBitVec != 0#8) := by intro u; cases u; rfl
  have := key x.toBitVec
  simpa [e] using this

theorem bits8 (x : UInt8) : ((x ||| 8) &&& 8 != 0) = true ∧ ((x ||| 8) &&& 4 != 0) = (x &&& 4 != 0) := by
  have key : ∀ y : BitVec 8, ((y ||| 8#8) &&& 8#8 != 0#8) = true ∧ ((y ||| 8#8) &&& 4#8 != 0#8) = (y &&& 4#8 != 0#8) := by
    decide +kernel
  have e : ∀ u : UInt8, (u != 0) = (u.toBitVec != 0#8) := by intro u; cases u; rfl
  have := key x.toBitVec
  simpa [e] using this

theorem SxI_setFW {b : StateBuilderMatches} {fw hc : Bool} {lh : LookSet} (h : SxI b fw hc lh) :
    SxI b.setIsFromWord true hc lh := by
  obtain ⟨⟨hw, h2, h1, h3, h4⟩, h0⟩ := h
  have h9 := hw.1
  refine ⟨⟨StateBuilderMatches.setIsFromWord_wf b hw, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [StateBuilderMatches.setIsFromWord, ReprVec.setIsFromWord, ReprSlice.lookNeed]
    rw [readRepr_set0 _ _ _ (by omega) (by omega)]; exact h2
  · simp only [StateBuilderMatches.setIsFromWord, ReprVec.setIsFromWord, ReprSlice.lookHave]
    rw [readRepr_set0 _ _ _ (by omega) (by omega)]; exact h1
  · simp only [StateBuilderMatches.setIsFromWord, ReprVec.setIsFromWord, ReprSlice.isFromWord,
      getElem!_set!_zero b.bytes _ (by omega)]
    exact (bits4 _).1
  · simp only [StateBuilderMatches.setIsFromWord, ReprVec.setIsFromWord, ReprSlice.isHalfCrlf,
      getElem!_set!_zero b.bytes _ (by omega)]
    rw [(bits4 _).2]; exact h4
  · simp only [StateBuilderMatches.setIsFromWord, ReprVec.setIsFromWord, getElem!_set!_zero b.bytes _ (by omega)]
    rw [u8_or_and3 _ _ (Or.inl rfl)]; exact h0

theorem SxI_setHC {b : StateBuilderMatches} {fw hc : Bool} {lh : LookSet} (h : SxI b fw hc lh) :
    SxI b.setIsHalfCrlf fw true lh := by
  obtain ⟨⟨hw, h2, h1, h3, h4⟩, h0⟩ := h
  have h9 := hw.1
  refine ⟨⟨StateBuilderMatches.setIsHalfCrlf_wf b hw, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [StateBuilderMatches.setIsHalfCrlf, ReprVec.setIsHalfCrlf, ReprSlice.lookNeed]
    rw [readRepr_set0 _ _ _ (by omega) (by omega)]; exact h2
  · simp only [StateBuilderMatches.setIsHalfCrlf, ReprVec.setIsHalfCrlf, ReprSlice.lookHave]
    rw [readRepr_set0 _ _ _ (by omega) (by omega)]; exact h1
  · simp only [StateBuilderMatches.setIsHalfCrlf, ReprVec.setIsHalfCrlf, ReprSlice.isFromWord,
      getElem!_set!_zero b.bytes _ (by omega)]
    rw [(bits8 _).2]; exact h3
  · simp only [StateBuilderMatches.setIsHalfCrlf, ReprVec.setIsHalfCrlf, ReprSlice.isHalfCrlf,
      getElem!_set!_zero b.bytes _ (by omega)]
    exact (bits8 _).1
  · simp only [StateBuilderMatches.setIsHalfCrlf, ReprVec.setIsHalfCrlf, getElem!_set!_zero b.bytes _ (by omega)]
    rw [u8_or_and3 _ _ (Or.inr rfl)]; exact h0

/-- A builder that has some `SxI` description. -/
def SxE (b : StateBuilderMatches) : Prop := ∃ fw hc lh, SxI b fw hc lh

theorem SxE_ite (c : Prop) [Decidable c] (a b : StateBuilderMatches) (ha : SxE a) (hb : SxE b) :
    SxE (if c then a else b) := by
  split <;> assumption

theorem SxE_LH (f : LookSet → LookSet) {b : StateBuilderMatches} (h : SxE b) : SxE (b.setLookHave f) := by
  obtain ⟨fw, hc, lh, h⟩ := h; exact ⟨_, _, _, SxI_setLH f h⟩

theorem SxE_FW {b : StateBuilderMatches} (h : SxE b) : SxE b.setIsFromWord := by
  obtain ⟨fw, hc, lh, h⟩ := h; exact ⟨_, _, _, SxI_setFW h⟩

theorem SxE_HC {b : StateBuilderMatches} (h : SxE b) : SxE b.setIsHalfCrlf := by
  obtain ⟨fw, hc, lh, h⟩ := h; exact ⟨_, _, _, SxI_setHC h⟩

theorem sls_ex (nfa : NFA) (start : Start) :
    SxE (setLookbehindFromStart nfa start StateBuilderEmpty.new.intoMatches) := by
  have hn : SxE StateBuilderEmpty.new.intoMatches := ⟨_, _, _, SxI_new⟩
  unfold setLookbehindFromStart
  generalize StateBuilderEmpty.new.intoMatches = b0 at hn ⊢
  cases start <;> simp only [Id.run, pure]
  all_goals repeat' first
    | refine SxE_ite _ _ _ ?_ ?_
    | refine SxE_LH _ ?_
    | refine SxE_FW ?_
    | refine SxE_HC ?_
    | exact hn


theorem startBuilder_eq (nfa : NFA) (sid : StateID) (start : Start) (stack : Stack) (set : SparseSet) :
    startBuilder nfa sid start stack set =
      (addNfaStates nfa (epsilonClosure nfa sid (setLookbehindFromStart nfa start StateBuilderEmpty.new.intoMatches).lookHave
          stack set.clear).2 (setLookbehindFromStart nfa start StateBuilderEmpty.new.intoMatches).intoNfa,
        (epsilonClosure nfa sid (setLookbehindFromStart nfa start StateBuilderEmpty.new.intoMatches).lookHave
          stack set.clear).1,
        (epsilonClosure nfa sid (setLookbehindFromStart nfa start StateBuilderEmpty.new.intoMatches).lookHave
          stack set.clear).2) := rfl

theorem sparseSet_new_wf (n : Nat) (h : n ≤ StateID.LIMIT) :
    (SparseSet.new n).Wf n ∧ SparseSet.members (SparseSet.new n) = [] :=
  Leangrep.RegexAutomata.Util.SparseSet.resize_wf _ n h

/-- What `setLookbehindFromStart` leaves of the empty builder: closed header, no match, no pattern IDs, `lookNeed` empty. -/
theorem sls_basic (nfa : NFA) (start : Start) :
    let B := setLookbehindFromStart nfa start StateBuilderEmpty.new.intoMatches
    B.Wf ∧ B.bytes.size = 9 ∧ B.intoNfa.Closed ∧ B.intoNfa.prevNfaStateId = StateID.ZERO ∧
      B.intoNfa.repr = B.bytes ∧ B.intoNfa.lookNeed = LookSet.empty ∧ ReprSlice.isMatch B.bytes = false := by
  intro B
  obtain ⟨fw, hc, lh, ⟨⟨hw, hn, h1, h2, h3⟩, h0⟩⟩ := sls_ex nfa start
  have hp : ReprSlice.hasPatternIds B.bytes = false := by rw [hasPid_of3 _ 0 h0]; rfl
  have hsize : B.bytes.size = 9 := hw.2.1 hp
  obtain ⟨hcl, hprev⟩ := StateBuilderMatches.intoNfa_closed B hw (by omega)
  have hrepr := intoNfa_repr_nopid B hp
  refine ⟨hw, hsize, hcl, hprev, hrepr, ?_, ?_⟩
  · show ReprSlice.lookNeed B.intoNfa.repr = _
    rw [hrepr]; exact lookSet_empty_of_isEmpty _ hn
  · rw [isMatch_of3 _ 0 h0]; rfl

theorem startBuilder_spec (nfa : NFA) (nfaStartId : StateID) (start : Start) (stack : Stack) (set : SparseSet)
    (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT) (hset : set.Wf nfa.states.size)
    (hstack : stack.items = #[]) (hid : nfaStartId.asUsize < nfa.states.size) :
    (startBuilder nfa nfaStartId start stack set).2.2.Wf nfa.states.size ∧
      (startBuilder nfa nfaStartId start stack set).2.1.items = #[] ∧
      (startBuilder nfa nfaStartId start stack set).1.toState.Ok nfa ∧
      (startBuilder nfa nfaStartId start stack set).1.toState.isMatch = false ∧
      (startBuilder nfa nfaStartId start stack set).1.toState = startState0 nfa nfaStartId start := by
  rw [startBuilder_eq]
  obtain ⟨hw, hsize, hcl, hprev, hrepr, hneed, hm⟩ := sls_basic nfa start
  generalize hB : setLookbehindFromStart nfa start StateBuilderEmpty.new.intoMatches = B at hw hsize hcl hprev hrepr hneed hm
  obtain ⟨hcw, hstk, new, hnew⟩ := epsilonClosure_spec nfa B.lookHave stack set.clear nfaStartId hwf hsz
    (Leangrep.RegexAutomata.Util.SparseSet.clear_wf hset).1 hstack hid
  obtain ⟨hnw, hnm⟩ := sparseSet_new_wf nfa.states.size hsz
  obtain ⟨hnw', hnm'⟩ := Leangrep.RegexAutomata.Util.SparseSet.clear_wf hnw
  obtain ⟨hcw0, hstk0, new0, hnew0⟩ := epsilonClosure_spec nfa B.lookHave {} (SparseSet.new nfa.states.size).clear nfaStartId
    hwf hsz hnw' rfl hid
  have hmem : SparseSet.members (epsilonClosure nfa nfaStartId B.lookHave stack set.clear).2 =
      SparseSet.members (epsilonClosure nfa nfaStartId B.lookHave {} (SparseSet.new nfa.states.size).clear).2 :=
    epsilonClosure_congr nfa B.lookHave stack {} set.clear (SparseSet.new nfa.states.size).clear nfaStartId hwf hsz
      (Leangrep.RegexAutomata.Util.SparseSet.clear_wf hset).1 hnw'
      (by rw [(Leangrep.RegexAutomata.Util.SparseSet.clear_wf hset).2, hnm']) hstack rfl hid
  have hA := addNfaStates_spec nfa (epsilonClosure nfa nfaStartId B.lookHave stack set.clear).2 B.intoNfa hsz hcw hcl hprev hneed
  refine ⟨hcw, hstk, hA.1, ?_, ?_⟩
  · exact hA.2.2.1.trans (by rw [hrepr]; exact hm)
  · unfold startState0
    rw [startBuilder_eq, hB]
    simp only []
    rw [addNfaStates_eq, addNfaStates_eq, SparseSet.iter_toList _ _ hcw, SparseSet.iter_toList _ _ hcw0, hmem]

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.startBuilder_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms startBuilder_spec

theorem loop_eq2 {σ : Type} (r : σ → σ → Prop) (hr : WellFounded r) (Inv : σ → Prop)
    (F F' : Unit → σ → Id (ForInStep σ))
    (hF : ∀ s, Inv s → F () s = F' () s ∧
      match F () s with | .done s' => Inv s' | .yield s' => Inv s' ∧ r s' s) :
    ∀ b, Inv b → forIn (m := Id) Lean.Loop.mk b F = forIn (m := Id) Lean.Loop.mk b F' ∧
      Inv (forIn (m := Id) Lean.Loop.mk b F) := by
  intro b
  induction b using hr.induction with
  | _ b ih =>
  intro hb
  simp only [ForIn.forIn]
  rw [Lean.Loop.forIn_eq_of_monadTail, Lean.Loop.forIn_eq_of_monadTail]
  obtain ⟨he, hm⟩ := hF b hb
  rw [← he]
  revert hm
  generalize F () b = x
  cases x with
  | done s' => exact fun h => ⟨rfl, h⟩
  | yield s' => exact fun h => ih s' h.2 h.1


/-- `ecIn` reads `lookHave` only at a look state. -/
theorem ecIn_nolook (nfa : NFA) (L L' : LookSet) (s : Stack × SparseSet × StateID)
    (h : ∀ l n, nfa.state s.2.2 ≠ .look l n) : ecIn nfa L s = ecIn nfa L' s := by
  cases hst : nfa.state s.2.2 with
  | look l n => exact absurd hst (h l n)
  | _ => simp [ecIn, hst]

/-- The stack and the state in hand of the closure's loops are all in a set `Pr`. -/
def InvP (Pr : StateID → Prop) (s : Stack × SparseSet × StateID) : Prop :=
  Pr s.2.2 ∧ ∀ x ∈ s.1.items, Pr x

theorem ecIn_pr (nfa : NFA) (L : LookSet) (Pr : StateID → Prop)
    (hnl : ∀ x, Pr x → ∀ l n, nfa.state x ≠ .look l n)
    (hcl : ∀ x y, Pr x → nfa.EpsStepL LookSet.full x y → Pr y) (s : Stack × SparseSet × StateID)
    (h : InvP Pr s) :
    match ecIn nfa L s with | .done a => InvP Pr a | .yield a => InvP Pr a := by
  obtain ⟨hid, hit⟩ := h
  have step : ∀ y, nfa.EpsStepL LookSet.full s.2.2 y → Pr y := fun y hy => hcl _ _ hid hy
  by_cases hc : (!(s.2.1.insert s.2.2).2) = true
  · simp only [ecIn, hc, ite_true]; exact ⟨hid, hit⟩
  · have hc' : (!(s.2.1.insert s.2.2).2) = false := by simpa using hc
    cases hst : nfa.state s.2.2 with
    | look l n => exact absurd hst (hnl _ hid l n)
    | byteRange t | sparse t | fail | «match» p => simp only [ecIn, hc', Bool.false_eq_true, ite_false, hst]; exact ⟨hid, hit⟩
    | capture nx p g sl =>
      simp only [ecIn, hc', Bool.false_eq_true, ite_false, hst]
      refine ⟨step nx ?_, hit⟩
      unfold NFA.EpsStepL; rw [hst]
    | binaryUnion a b =>
      simp only [ecIn, hc', Bool.false_eq_true, ite_false, hst]
      refine ⟨step a ?_, ?_⟩
      · unfold NFA.EpsStepL; rw [hst]; exact Or.inl rfl
      · intro x hx
        rw [Stack.push_items] at hx
        rcases Array.mem_push.mp hx with hx | rfl
        · exact hit x hx
        · exact step _ (by unfold NFA.EpsStepL; rw [hst]; exact Or.inr rfl)
    | union alts =>
      cases h0 : alts[0]? with
      | none => simp only [ecIn, hc', Bool.false_eq_true, ite_false, hst, h0]; exact ⟨hid, hit⟩
      | some first =>
        simp only [ecIn, hc', Bool.false_eq_true, ite_false, hst, h0]
        have hmem : ∀ y ∈ alts, Pr y := fun y hy => step y (by
          unfold NFA.EpsStepL; rw [hst]; exact Array.mem_toList_iff.mpr hy)
        refine ⟨hmem first (Array.mem_of_getElem? h0), ?_⟩
        intro x hx
        rw [Stack.extend_items] at hx
        rcases Array.mem_append.mp hx with hx | hx
        · exact hit x hx
        · have : x ∈ alts.extract 1 := by simpa using hx
          rcases Array.mem_iff_getElem.mp this with ⟨i, hi, rfl⟩
          simp only [Array.getElem_extract]
          exact hmem _ (Array.getElem_mem _)


theorem ecInner_lookfree (nfa : NFA) (L L' : LookSet) (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT)
    (Pr : StateID → Prop) (hnl : ∀ x, Pr x → ∀ l n, nfa.state x ≠ .look l n)
    (hcl : ∀ x y, Pr x → nfa.EpsStepL LookSet.full x y → Pr y)
    (st0 : Stack × SparseSet × StateID) (h0 : CongRel nfa.states.size st0 st0) (hp : InvP Pr st0) :
    ecInner nfa L st0 = ecInner nfa L' st0 ∧ CongRel nfa.states.size (ecInner nfa L st0) (ecInner nfa L st0) ∧
      InvP Pr (ecInner nfa L st0) := by
  have := loop_eq2 (fun s' s : Stack × SparseSet × StateID => nfa.states.size - s'.2.1.len < nfa.states.size - s.2.1.len)
    (InvImage.wf (fun s : Stack × SparseSet × StateID => nfa.states.size - s.2.1.len) Nat.lt_wfRel.wf)
    (fun s => CongRel nfa.states.size s s ∧ InvP Pr s)
    (fun _ s => ecIn nfa L s) (fun _ s => ecIn nfa L' s) ?_ st0 ⟨h0, hp⟩
  · exact ⟨this.1, this.2.1, this.2.2⟩
  rintro s ⟨hc, hip⟩
  have hnol : ∀ l n, nfa.state s.2.2 ≠ .look l n := hnl _ hip.1
  refine ⟨ecIn_nolook nfa L L' s hnol, ?_⟩
  have hpr := ecIn_pr nfa L Pr hnl hcl s hip
  have hlenle := hc.wf.2.2.1
  rcases ecIn_congr nfa L hwf hsz s s hc with ⟨a, b, h1, h2, hab, _⟩ | ⟨a, b, h1, h2, hab, hlen⟩
  · rw [h1] at hpr ⊢
    rw [h1] at h2; cases h2
    exact ⟨hab, hpr⟩
  · rw [h1] at hpr ⊢
    rw [h1] at h2; cases h2
    have := hab.wf.2.2.1
    exact ⟨⟨hab, hpr⟩, by omega⟩


theorem ecOut_lookfree (nfa : NFA) (L L' : LookSet) (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT)
    (Pr : StateID → Prop) (hnl : ∀ x, Pr x → ∀ l n, nfa.state x ≠ .look l n)
    (hcl : ∀ x y, Pr x → nfa.EpsStepL LookSet.full x y → Pr y)
    (s : Stack × SparseSet) (hc : CongRelO nfa.states.size s s) (hp : ∀ x ∈ s.1.items, Pr x) :
    ecOut nfa L s = ecOut nfa L' s ∧
      match ecOut nfa L s with
      | .done a => CongRelO nfa.states.size a a ∧ ∀ x ∈ a.1.items, Pr x
      | .yield a => (CongRelO nfa.states.size a a ∧ ∀ x ∈ a.1.items, Pr x) ∧
          Prod.Lex (· < ·) (· < ·) (nfa.states.size - a.2.len, a.1.items.size)
            (nfa.states.size - s.2.len, s.1.items.size) := by
  obtain ⟨stk, set⟩ := s
  obtain ⟨hit, hlt, hw, hw', hm⟩ := hc
  dsimp only at hit hlt hw hw' hm hp ⊢
  by_cases hh : stk.items.size > 0
  · have hc0 : CongRel nfa.states.size (stk.pop, set, stk.items[stk.items.size - 1])
        (stk.pop, set, stk.items[stk.items.size - 1]) :=
      ⟨rfl, fun x hx => hlt x (mem_of_mem_pop' _ x hx), hw, hw, rfl, rfl, hlt _ (Array.getElem_mem _)⟩
    have hp0 : InvP Pr (stk.pop, set, stk.items[stk.items.size - 1]) :=
      ⟨hp _ (Array.getElem_mem _), fun x hx => hp x (mem_of_mem_pop' _ x hx)⟩
    obtain ⟨he, hr, hip⟩ := ecInner_lookfree nfa L L' hwf hsz Pr hnl hcl _ hc0 hp0
    have e1 : ecOut nfa L (stk, set) = .yield ((ecInner nfa L (stk.pop, set, stk.items[stk.items.size - 1])).1,
        (ecInner nfa L (stk.pop, set, stk.items[stk.items.size - 1])).2.1) := by simp [ecOut, hh]
    have e2 : ecOut nfa L' (stk, set) = .yield ((ecInner nfa L' (stk.pop, set, stk.items[stk.items.size - 1])).1,
        (ecInner nfa L' (stk.pop, set, stk.items[stk.items.size - 1])).2.1) := by simp [ecOut, hh]
    refine ⟨by rw [e1, e2, he], ?_⟩
    rw [e1]
    obtain ⟨hit', hlt', hw1, hw2, hm', _, _⟩ := hr
    refine ⟨⟨⟨hit', hlt', hw1, hw1, rfl⟩, hip.2⟩, ?_⟩
    rcases ecOut_congr nfa L hwf hsz (stk, set) (stk, set) ⟨hit, hlt, hw, hw', hm⟩ with
      ⟨a, b, h1, h2, hab⟩ | ⟨a, b, h1, h2, hab, hlex⟩
    · rw [e1] at h1; cases h1
    · rw [e1] at h1; cases h1; exact hlex
  · have e1 : ecOut nfa L (stk, set) = .done (stk, set) := by simp [ecOut, hh]
    have e2 : ecOut nfa L' (stk, set) = .done (stk, set) := by simp [ecOut, hh]
    refine ⟨by rw [e1, e2], ?_⟩
    rw [e1]
    exact ⟨⟨hit, hlt, hw, hw', hm⟩, hp⟩

theorem epsilonClosure_lookfree (nfa : NFA) (L L' : LookSet) (stack : Stack) (set : SparseSet) (sid : StateID)
    (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT) (hset : set.Wf nfa.states.size)
    (hstack : stack.items = #[]) (hsid : sid.asUsize < nfa.states.size)
    (Pr : StateID → Prop) (hnl : ∀ x, Pr x → ∀ l n, nfa.state x ≠ .look l n)
    (hcl : ∀ x y, Pr x → nfa.EpsStepL LookSet.full x y → Pr y) (hs : Pr sid) :
    epsilonClosure nfa sid L stack set = epsilonClosure nfa sid L' stack set := by
  rw [epsilonClosure_eq, epsilonClosure_eq]
  by_cases he : (!(nfa.state sid).isEpsilon) = true
  · simp only [he, ite_true]
  · simp only [he]
    have := loop_eq2 (fun s' s : Stack × SparseSet => Prod.Lex (· < ·) (· < ·) (nfa.states.size - s'.2.len, s'.1.items.size)
        (nfa.states.size - s.2.len, s.1.items.size))
      (InvImage.wf (fun s : Stack × SparseSet => (nfa.states.size - s.2.len, s.1.items.size))
        (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf)
      (fun s => CongRelO nfa.states.size s s ∧ ∀ x ∈ s.1.items, Pr x)
      (fun _ s => ecOut nfa L s) (fun _ s => ecOut nfa L' s) ?_ (stack.push sid, set)
      ⟨⟨by simp [Stack.push_items, hstack],
        fun x hx => by
          simp only [Stack.push_items, hstack] at hx
          have : x = sid := by simpa using hx
          subst this; exact hsid,
        hset, hset, rfl⟩,
        fun x hx => by
          simp only [Stack.push_items, hstack] at hx
          have : x = sid := by simpa using hx
          subst this; exact hs⟩
    · exact this.1
    rintro s ⟨hc, hp⟩
    obtain ⟨he, hm⟩ := ecOut_lookfree nfa L L' hwf hsz Pr hnl hcl s hc hp
    refine ⟨he, ?_⟩
    revert hm
    cases ecOut nfa L s <;> exact id


theorem full_contains (l : RegexSyntax.Hir.Look) : LookSet.full.contains l = true := by cases l <;> decide

theorem epsReachL_full {nfa : NFA} {L : LookSet} {S : StateID → Prop} {a c : StateID}
    (h : nfa.EpsReachL L S a c) : nfa.EpsReachL LookSet.full (fun _ => False) a c := by
  induction h with
  | refl a ha => exact .refl a id
  | step a b c ha hs t ih => exact .step a b c id (epsStepL_mono (fun l _ => full_contains l) hs) ih

theorem lookNeed_anStep_nolook (nfa : NFA) : ∀ (l : List StateID) (H : StateBuilderNFA), 9 ≤ H.repr.size →
    (∀ x ∈ l, ∀ k n, nfa.state x ≠ .look k n) →
    9 ≤ (l.foldl (anStep nfa) H).repr.size ∧
      ReprSlice.lookNeed (l.foldl (anStep nfa) H).repr = ReprSlice.lookNeed H.repr := by
  intro l
  induction l with
  | nil => intro H h _; exact ⟨h, rfl⟩
  | cons x xs ih =>
    intro H h hnl
    simp only [List.foldl_cons]
    have hx := hnl x (List.mem_cons_self ..)
    have hxs : ∀ y ∈ xs, ∀ k n, nfa.state y ≠ .look k n := fun y hy => hnl y (List.mem_cons_of_mem _ hy)
    cases hst : nfa.state x with
    | look k n => exact absurd hst (hx k n)
    | capture nx pid gi sl =>
      have e : anStep nfa H x = H := by simp [anStep, hst]
      rw [e]; exact ih H h hxs
    | byteRange t | sparse t | union alts | binaryUnion a b | fail | «match» pid =>
      all_goals
        have e : anStep nfa H x = H.addNfaStateId x := by simp [anStep, hst]
        rw [e]
        have h1 := lookNeed_foldl_add [x] H h
        have h2 := size_foldl_add [x] H
        simp only [List.foldl_cons, List.foldl_nil] at h1 h2
        obtain ⟨a, b⟩ := ih (H.addNfaStateId x) (Nat.le_trans h h2) hxs
        exact ⟨a, b.trans h1⟩

theorem addNfaStates_lookNeed_nolook (nfa : NFA) (set : SparseSet) (b : StateBuilderNFA)
    (hset : set.Wf nfa.states.size) (h9 : 9 ≤ b.repr.size) (hb : ReprSlice.lookNeed b.repr = LookSet.empty)
    (hnl : ∀ x ∈ SparseSet.members set, ∀ k n, nfa.state x ≠ .look k n) :
    (addNfaStates nfa set b).lookNeed = LookSet.empty := by
  have key : ∀ c : StateBuilderNFA, 9 ≤ c.repr.size → ReprSlice.lookNeed c.repr = LookSet.empty →
      (if c.lookNeed.isEmpty then c.setLookHave fun _ => LookSet.empty else c).lookNeed = LookSet.empty := by
    intro c h2 h
    have hE : c.lookNeed.isEmpty = true := by
      show (ReprSlice.lookNeed c.repr).isEmpty = true
      rw [h]; rfl
    simp only [hE, ite_true]
    exact (lookNeed_setLookHave c (fun _ => LookSet.empty) h2).trans h
  rw [addNfaStates_eq, SparseSet.iter_toList _ _ hset]
  obtain ⟨h2, h1⟩ := lookNeed_anStep_nolook nfa _ b h9 hnl
  exact key _ h2 (h1.trans hb)


theorem equiv_of_nolook (nfa : NFA) (S T : State) (hi : S.decode.ids = T.decode.ids) (h1 : S.isMatch = false)
    (h2 : T.isMatch = false) (n1 : S.lookNeed = LookSet.empty) (n2 : T.lookNeed = LookSet.empty) :
    S.lookNeed.isEmpty = true ∧ State.Equiv nfa S T := by
  have hm : ∀ U : State, U.isMatch = false → U.matchPatternIds = none := by
    intro U h
    simp only [State.matchPatternIds, ReprSlice.matchPatternIds]
    have : ReprSlice.isMatch U.bytes = false := h
    simp [this]
  have e : S.lookNeed.isEmpty = true := by rw [n1]; rfl
  refine ⟨e, hi, h1.trans h2.symm, (hm S h1).trans (hm T h2).symm, n1.trans n2.symm, fun h => ?_⟩
  rw [e] at h; exact absurd h (by decide)

/-- The look-behind builder of a start configuration, and the closure of the unanchored start from it. -/
def uB (nfa : NFA) (st : Start) : StateBuilderMatches :=
  setLookbehindFromStart nfa st StateBuilderEmpty.new.intoMatches

def uCl (nfa : NFA) (st : Start) : Stack × SparseSet :=
  epsilonClosure nfa nfa.startUnanchored (uB nfa st).lookHave {} (SparseSet.new nfa.states.size).clear

theorem startBuilder_universal (nfa : NFA) (st1 st2 : Start) (hwf : nfa.WF)
    (hsz : nfa.states.size ≤ StateID.LIMIT) (hpl : nfa.PrefixLooks) (huni : nfa.lookSetPrefixAny.isEmpty = true) :
    (startState0 nfa nfa.startUnanchored st1).lookNeed.isEmpty = true ∧
      State.Equiv nfa (startState0 nfa nfa.startUnanchored st1) (startState0 nfa nfa.startUnanchored st2) := by
  have hsid := hwf.unanchored_lt
  obtain ⟨hnw, hnm⟩ := sparseSet_new_wf nfa.states.size hsz
  obtain ⟨hnw', hnm'⟩ := Leangrep.RegexAutomata.Util.SparseSet.clear_wf hnw
  have hnl : ∀ x, nfa.EpsReachL LookSet.full (fun _ => False) nfa.startUnanchored x →
      ∀ l n, nfa.state x ≠ .look l n := by
    intro x hx l n hst
    have h1 := hpl x l n hx hst
    rw [lookSet_empty_of_isEmpty _ huni, contains_empty] at h1
    exact Bool.noConfusion h1
  have hcl : ∀ x y, nfa.EpsReachL LookSet.full (fun _ => False) nfa.startUnanchored x →
      nfa.EpsStepL LookSet.full x y → nfa.EpsReachL LookSet.full (fun _ => False) nfa.startUnanchored y :=
    fun x y hx hxy => hx.snoc hxy id
  have hs : nfa.EpsReachL LookSet.full (fun _ => False) nfa.startUnanchored nfa.startUnanchored := .refl _ id
  have side : ∀ st : Start,
      (uCl nfa st).2.Wf nfa.states.size ∧
        startState0 nfa nfa.startUnanchored st = (addNfaStates nfa (uCl nfa st).2 (uB nfa st).intoNfa).toState ∧
        (addNfaStates nfa (uCl nfa st).2 (uB nfa st).intoNfa).toState.lookNeed = LookSet.empty ∧
        (addNfaStates nfa (uCl nfa st).2 (uB nfa st).intoNfa).toState.isMatch = false ∧
        (addNfaStates nfa (uCl nfa st).2 (uB nfa st).intoNfa).toState.decode.ids =
          (SparseSet.members (uCl nfa st).2).filter (fun q => nfa.isCaptureState q = false) := by
    intro st
    obtain ⟨hw, hsize, hcl0, hprev, hrepr, hneed, hm⟩ := sls_basic nfa st
    replace hw : (uB nfa st).Wf := hw
    replace hcl0 : (uB nfa st).intoNfa.Closed := hcl0
    replace hprev : (uB nfa st).intoNfa.prevNfaStateId = StateID.ZERO := hprev
    replace hrepr : (uB nfa st).intoNfa.repr = (uB nfa st).bytes := hrepr
    replace hneed : (uB nfa st).intoNfa.lookNeed = LookSet.empty := hneed
    replace hm : ReprSlice.isMatch (uB nfa st).bytes = false := hm
    obtain ⟨hcw, hstk, new, hnew⟩ := epsilonClosure_spec nfa (uB nfa st).lookHave {} (SparseSet.new nfa.states.size).clear
      nfa.startUnanchored hwf hsz hnw' rfl hsid
    have hnolook : ∀ x ∈ SparseSet.members (uCl nfa st).2, ∀ k n, nfa.state x ≠ .look k n := by
      intro x hx
      have hx' : x ∈ SparseSet.members (epsilonClosure nfa nfa.startUnanchored (uB nfa st).lookHave {}
          (SparseSet.new nfa.states.size).clear).2 := hx
      rw [hnew.1, hnm'] at hx'
      have := (hnew.2.1 x).mp (by simpa using hx')
      exact hnl x (epsReachL_full this)
    have hA := addNfaStates_spec nfa (uCl nfa st).2 (uB nfa st).intoNfa hsz hcw hcl0 hprev hneed
    refine ⟨hcw, ?_, ?_, ?_, hA.2.1⟩
    · unfold startState0; rw [startBuilder_eq]; rfl
    · have h9 : 9 ≤ (uB nfa st).intoNfa.repr.size := by rw [hrepr]; exact hw.1
      exact addNfaStates_lookNeed_nolook nfa (uCl nfa st).2 (uB nfa st).intoNfa hcw h9 hneed hnolook
    · exact hA.2.2.1.trans (by rw [hrepr]; exact hm)
  obtain ⟨w1, e1, n1, m1, i1⟩ := side st1
  obtain ⟨w2, e2, n2, m2, i2⟩ := side st2
  have hclEq : uCl nfa st1 = uCl nfa st2 :=
    epsilonClosure_lookfree nfa (uB nfa st1).lookHave (uB nfa st2).lookHave {} (SparseSet.new nfa.states.size).clear
      nfa.startUnanchored hwf hsz hnw' rfl hsid
      (fun x => nfa.EpsReachL LookSet.full (fun _ => False) nfa.startUnanchored x) hnl hcl hs
  rw [e1, e2]
  have i1' : (addNfaStates nfa (uCl nfa st1).2 (uB nfa st1).intoNfa).toState.decode.ids =
      (SparseSet.members (uCl nfa st2).2).filter (fun q => nfa.isCaptureState q = false) := by rw [i1, hclEq]
  exact equiv_of_nolook nfa _ _ (i1'.trans i2.symm) m1 m2 n1 n2

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.startBuilder_universal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms startBuilder_universal

end Leangrep.RegexAutomata.Util.Determinize

/-! ## P20.17f: the byte classes: bytes of one class give equivalent states, and `Rep` crosses them (session 346)

`next_unit_congr`: `next` reads its unit only through `isByte`, `isEoi`, `isWordByte` and `matchesUnit`, so two units
that agree on those give one result (`next_eoi`: every payload of the end of input). -/
namespace Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexAutomata (StateID PatternID MatchKind)
open Leangrep.RegexSyntax.Hir (LookSet)
open Leangrep.RegexAutomata.Nfa.Thompson (NFA)
open Leangrep.RegexAutomata.Util (SparseSet SparseSets)
open Leangrep.RegexAutomata.Util.Start (Start StartByteMap)

/-- `next` reads its unit only through `isByte`, `isEoi`, `isWordByte` and `matchesUnit`. -/
theorem next_unit_congr (nfa : NFA) (kind : MatchKind) (sparses : SparseSets) (stack : Stack) (S : State)
    (E : StateBuilderEmpty) (u u' : Alphabet.Unit) (h1 : ∀ b, u.isByte b = u'.isByte b)
    (h2 : u.isEoi = u'.isEoi) (h3 : u.isWordByte = u'.isWordByte)
    (h4 : ∀ t : Leangrep.RegexAutomata.Nfa.Thompson.Transition, t.matchesUnit u = t.matchesUnit u')
    (h5 : ∀ t : Leangrep.RegexAutomata.Nfa.Thompson.SparseTransitions, t.matchesUnit u = t.matchesUnit u') :
    next nfa kind sparses stack S u E = next nfa kind sparses stack S u' E := by
  simp only [next, h1, h2, h3, h4, h5]

theorem next_eoi (nfa : NFA) (kind : MatchKind) (S : State) (n : UInt16) :
    succState nfa kind S (.eoi n) = succState nfa kind S (.eoi 0) := by
  unfold succState
  rw [next_unit_congr nfa kind _ _ S _ (.eoi n) (.eoi 0) (fun b => rfl) rfl rfl (fun t => rfl) (fun t => rfl)]

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.next_eoi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms next_eoi

end Leangrep.RegexAutomata.Util.Determinize

/-! ## P20.17f2: `next_ok` for any `MatchKind` (session 347)

`nextLoop_spec` and `nextTail_state` assume `kind = .leftmostFirst`. `next_ok` takes either kind; `.all` goes on past a
match state and adds one pattern ID per match state. `nextLoop_valid` is `nextLoop_spec` for both kinds, with the
validity facts only (the set `Wf`, the stack empty, the builder `MInv` with its size bounded by the number of states
passed) and `Blocks` for the states before the first one the loop stops at. `intoNfa_closed_big` is `intoNfa_closed`
with the bound `(size - 13) / 4 < 2 ^ 32` its proof needs: a builder of `.all` has up to `StateID.LIMIT` pattern IDs,
which is more than `2 ^ 30` of them, so `size < 2 ^ 32` is not available. -/
namespace Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexAutomata (StateID PatternID MatchKind)
open Leangrep.RegexSyntax.Hir (LookSet)
open Leangrep.RegexAutomata.Nfa.Thompson (NFA)
open Leangrep.RegexAutomata.Util (SparseSet SparseSets)
open Leangrep.RegexAutomata.Util.Start (Start StartByteMap)

theorem size_addMatchPatternId_le (b : StateBuilderMatches) (pid : PatternID) (h : b.Wf) :
    (b.addMatchPatternId pid).bytes.size ≤ max 21 (b.bytes.size + 4) := by
  obtain ⟨h9, hf, ht⟩ := h
  have h0 : 0 < b.bytes.size := by omega
  unfold StateBuilderMatches.addMatchPatternId ReprVec.addMatchPatternId
  simp only [Id.run, pure]
  by_cases hp : ReprSlice.hasPatternIds b.bytes = true
  · simp only [hp, Bool.not_true, Bool.false_eq_true, ite_false, size_writeU32]
    omega
  · have hp' : ReprSlice.hasPatternIds b.bytes = false := by simpa using hp
    have hs := hf hp'
    simp only [hp', Bool.not_false, ite_true]
    have e1 : (writeU32 b.bytes 0).size = 13 := by rw [size_writeU32]; omega
    have e2 : (ReprVec.setHasPatternIds (writeU32 b.bytes 0)).size = 13 := by rw [size_setHasPatternIds, e1]
    by_cases hz : (pid == PatternID.ZERO) = true
    · simp only [hz, ite_true, size_setIsMatch]; omega
    · simp only [hz, Bool.false_eq_true, ite_false]
      generalize ReprVec.setHasPatternIds (writeU32 b.bytes 0) = B at e2 ⊢
      by_cases hm : ReprSlice.isMatch B = true
      · simp only [hm, ite_true, size_writeU32, e2]; omega
      · simp only [hm, Bool.false_eq_true, ite_false, size_writeU32, size_setIsMatch, e2]; omega

theorem StateBuilderMatches.intoNfa_closed_big (b : StateBuilderMatches) (h : b.Wf)
    (hsize : (b.bytes.size - 13) / 4 < 4294967296) :
    b.intoNfa.Closed ∧ b.intoNfa.prevNfaStateId = StateID.ZERO := by
  refine ⟨?_, rfl⟩
  obtain ⟨h9, hf, ht⟩ := h
  by_cases hp : ReprSlice.hasPatternIds b.bytes = true
  · obtain ⟨h17, hm⟩ := ht hp
    have e : b.intoNfa.repr = (LookSet.mk (((b.bytes.size - 13) / 4).toUInt32)).writeRepr b.bytes 9 :=
      closeMatchPatternIds_eq _ hp
    have hsz : b.intoNfa.repr.size = b.bytes.size := by rw [e, size_writeRepr]
    have hh : ReprSlice.hasPatternIds b.intoNfa.repr = true := by
      rw [e]
      simp only [ReprSlice.hasPatternIds, getElem!_writeRepr_out (LookSet.mk (((b.bytes.size - 13) / 4).toUInt32)) b.bytes 9 (by omega) 0 (Or.inl (by omega))]
      exact hp
    have hr : Wire.readU32 b.intoNfa.repr 9 = ((b.bytes.size - 13) / 4).toUInt32 := by
      have := readRepr_writeRepr (LookSet.mk (((b.bytes.size - 13) / 4).toUInt32)) b.bytes 9 (by omega)
      rw [← e] at this
      exact congrArg LookSet.bits this
    have hn : (Wire.readU32 b.intoNfa.repr 9).toNat = (b.bytes.size - 13) / 4 := by
      rw [hr, UInt32.toNat_ofNat']
      · omega
    refine ⟨?_, by omega, fun _ => by omega⟩
    unfold ReprSlice.patternOffsetEnd ReprSlice.encodedPatternLen
    simp only [hh, Bool.not_true, Bool.false_eq_true, ite_false, hn, hsz]
    have : ((b.bytes.size - 13) / 4 == 0) = false := by simp; omega
    simp only [this, Bool.false_eq_true, ite_false]
    omega
  · have hp' : ReprSlice.hasPatternIds b.bytes = false := by simpa using hp
    have hs := hf hp'
    have e : b.intoNfa.repr = b.bytes := by
      simp [StateBuilderMatches.intoNfa, ReprVec.closeMatchPatternIds, Id.run, hp']
      rfl
    unfold StateBuilderNFA.Closed
    rw [e]
    refine ⟨?_, h9, fun h => by simp [hp'] at h⟩
    simp [ReprSlice.patternOffsetEnd, ReprSlice.encodedPatternLen, hp', hs]
/-- The states `nextLoop` goes on past: every state for `.all`, those before the first match state otherwise. -/
def goOn (nfa : NFA) (kind : MatchKind) (q : StateID) : Bool := !(nfa.isMatchState q && !kind.continuePastFirstMatch)

/-- What `nextLoop` keeps after the states `P` (every one passed the loop's `break`), for any `MatchKind`. -/
def NLV (nfa : NFA) (kind : MatchKind) (unit : Alphabet.Unit) (lh : LookSet) (s2 : SparseSet) (P : List StateID)
    (r : SparseSet × Stack × StateBuilderMatches) : Prop :=
  r.1.Wf nfa.states.size ∧ r.2.1.items = #[] ∧ MInv r.2.2 lh ∧ r.2.2.bytes.size ≤ 21 + 4 * P.length ∧
    (∀ q ∈ P, goOn nfa kind q = true) ∧
    Blocks nfa lh (P.flatMap (stepTargets nfa unit)) (SparseSet.members s2) (SparseSet.members r.1)

/-- What `nextLoop` gives for the whole list `L`. -/
def NLVFinal (nfa : NFA) (kind : MatchKind) (unit : Alphabet.Unit) (lh : LookSet) (s2 : SparseSet) (L : List StateID)
    (r : SparseSet × Stack × StateBuilderMatches) : Prop :=
  r.1.Wf nfa.states.size ∧ r.2.1.items = #[] ∧ MInv r.2.2 lh ∧ r.2.2.bytes.size ≤ 21 + 4 * L.length ∧
    Blocks nfa lh ((L.takeWhile (goOn nfa kind)).flatMap (stepTargets nfa unit))
      (SparseSet.members s2) (SparseSet.members r.1)

theorem NLV.final {nfa : NFA} {kind : MatchKind} {unit : Alphabet.Unit} {lh : LookSet} {s2 : SparseSet}
    {P : List StateID} {r : SparseSet × Stack × StateBuilderMatches} (h : NLV nfa kind unit lh s2 P r) :
    NLVFinal nfa kind unit lh s2 P r := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, h2, h3, h4, ?_⟩
  rw [takeWhile_self' _ _ h5]; exact h6

theorem NLV.skip {nfa : NFA} {kind : MatchKind} {unit : Alphabet.Unit} {lh : LookSet} {s2 : SparseSet}
    {P : List StateID} {r : SparseSet × Stack × StateBuilderMatches} (h : NLV nfa kind unit lh s2 P r) (a : StateID)
    (hg : goOn nfa kind a = true) (ht : stepTargets nfa unit a = []) : NLV nfa kind unit lh s2 (P ++ [a]) r := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, h2, h3, by simp only [List.length_append, List.length_singleton]; omega, ?_, ?_⟩
  · intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact h5 q hq
    · rw [List.mem_singleton.mp hq]; exact hg
  · rw [List.flatMap_append]; simpa [ht] using h6

theorem NLV.closure {nfa : NFA} {kind : MatchKind} {unit : Alphabet.Unit} {lh : LookSet} {s2 : SparseSet}
    {P : List StateID} (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT) {c2 : SparseSet} {stk : Stack}
    {B : StateBuilderMatches} (h : NLV nfa kind unit lh s2 P (c2, stk, B)) (a : StateID)
    (hg : goOn nfa kind a = true) (t : StateID) (ht : stepTargets nfa unit a = [t])
    (hlt : t.asUsize < nfa.states.size) :
    NLV nfa kind unit lh s2 (P ++ [a])
      ((epsilonClosure nfa t B.lookHave stk c2).2, (epsilonClosure nfa t B.lookHave stk c2).1, B) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  dsimp only at h1 h2 h3 h4 h6
  have hlh : B.lookHave = lh := h3.2.2.1
  obtain ⟨w1, w2, new, hmem, hnew, hcl⟩ := epsilonClosure_spec nfa B.lookHave stk c2 t hwf hsz h1 h2 hlt
  have hnew' : ∀ x, x ∈ new ↔ nfa.EpsReachL lh (· ∈ SparseSet.members c2) t x := by rw [← hlh]; exact hnew
  have hcl' : ∀ x ∈ new, ∀ y, nfa.EpsStepL lh x y → y ∈ SparseSet.members (epsilonClosure nfa t B.lookHave stk c2).2 := by
    intro x hx y hxy; exact hcl x hx y (by rw [hlh]; exact hxy)
  refine ⟨w1, w2, h3, by dsimp only; simp only [List.length_append, List.length_singleton]; omega, ?_, ?_⟩
  · intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact h5 q hq
    · rw [List.mem_singleton.mp hq]; exact hg
  · rw [List.flatMap_append, hmem]
    simp only [ht, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine Blocks.snoc h6 t new hnew' ?_
    intro x hx y hxy
    have := hcl' x hx y hxy
    rwa [hmem] at this

theorem nextLoop_valid (nfa : NFA) (kind : MatchKind) (unit : Alphabet.Unit) (s1 s2 : SparseSet)
    (b0 : StateBuilderMatches) (lh : LookSet) (stack : Stack) (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT)
    (hb0 : MInv b0 lh) (hb0s : b0.bytes.size ≤ 21) (hs1 : s1.Wf nfa.states.size) (hs2 : s2.Wf nfa.states.size)
    (hstack : stack.items = #[]) :
    (nextLoop nfa kind unit s1 b0 stack s2).2.2.Wf nfa.states.size ∧
      (nextLoop nfa kind unit s1 b0 stack s2).2.1.items = #[] ∧
      MInv (nextLoop nfa kind unit s1 b0 stack s2).1 lh ∧
      (nextLoop nfa kind unit s1 b0 stack s2).1.bytes.size ≤ 21 + 4 * (SparseSet.members s1).length ∧
      Blocks nfa lh
        (((SparseSet.members s1).takeWhile (goOn nfa kind)).flatMap (stepTargets nfa unit))
        (SparseSet.members s2) (SparseSet.members (nextLoop nfa kind unit s1 b0 stack s2).2.2) := by
  simp only [nextLoop, Id.run_bind, Id.run_pure]
  rw [← Array.forIn_toList, SparseSet.iter_toList s1 _ hs1]
  refine forIn_list_gen _ (fun x => x.asUsize < nfa.states.size) (NLV nfa kind unit lh s2)
    (NLVFinal nfa kind unit lh s2) (fun P b h => NLV.final h) ?_ (SparseSet.members s1) []
    (s2, stack, b0) (fun x hx => hs1.lt hx) ⟨hs2, hstack, hb0, by simpa using hb0s, nofun, ?_⟩
  · intro P a rest b hok hI
    obtain ⟨c2, stk, B⟩ := b
    have hI' := hI
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hI
    dsimp only at h1 h2 h3 h4
    have hlt : ∀ t, t ∈ (nfa.state a).succs → t.asUsize < nfa.states.size := fun t ht => hwf.succs_lt a hok t ht
    cases hst : nfa.state a with
    | union alts =>
      simp only [Id.run_pure]
      exact hI'.skip a (by simp [goOn, NFA.isMatchState, hst]) (by simp [stepTargets, hst])
    | binaryUnion x y =>
      simp only [Id.run_pure]
      exact hI'.skip a (by simp [goOn, NFA.isMatchState, hst]) (by simp [stepTargets, hst])
    | fail =>
      simp only [Id.run_pure]
      exact hI'.skip a (by simp [goOn, NFA.isMatchState, hst]) (by simp [stepTargets, hst])
    | look l n =>
      simp only [Id.run_pure]
      exact hI'.skip a (by simp [goOn, NFA.isMatchState, hst]) (by simp [stepTargets, hst])
    | capture n p g sl =>
      simp only [Id.run_pure]
      exact hI'.skip a (by simp [goOn, NFA.isMatchState, hst]) (by simp [stepTargets, hst])
    | «match» pid =>
      have hma : nfa.isMatchState a = true := by simp [NFA.isMatchState, hst]
      have hM := MInv_addMatchPatternId B lh pid h3
      have hS : (B.addMatchPatternId pid).bytes.size ≤ 21 + 4 * (P.length + 1) := by
        have := size_addMatchPatternId_le B pid h3.1
        omega
      by_cases hcp : kind.continuePastFirstMatch = true
      · simp only [hcp, Bool.not_true, Bool.false_eq_true, ite_false, Id.run_pure]
        refine ⟨h1, h2, hM, by simpa using hS, ?_, ?_⟩
        · intro q hq
          rcases List.mem_append.mp hq with hq | hq
          · exact h5 q hq
          · rw [List.mem_singleton.mp hq]; simp [goOn, hcp]
        · rw [List.flatMap_append]; simpa [stepTargets, hst] using h6
      · have hcp' : kind.continuePastFirstMatch = false := by simpa using hcp
        simp only [hcp', Bool.not_false, ite_true, Id.run_pure]
        refine ⟨h1, h2, hM, by simp only [List.length_append, List.length_cons]; omega, ?_⟩
        rw [takeWhile_stop _ a rest (by simp [goOn, hma, hcp']) P h5]
        exact h6
    | byteRange trans =>
      simp only
      have hg : goOn nfa kind a = true := by simp [goOn, NFA.isMatchState, hst]
      by_cases hm : trans.matchesUnit unit = true
      · simp only [hm, ite_true, Id.run_pure]
        exact NLV.closure hwf hsz hI' a hg trans.next (by simp [stepTargets, hst, hm])
          (hlt _ (by simp [hst, Nfa.Thompson.State.succs]))
      · simp only [hm]
        exact hI'.skip a hg (by simp [stepTargets, hst, hm])
    | sparse sp =>
      have hg : goOn nfa kind a = true := by simp [goOn, NFA.isMatchState, hst]
      simp only
      cases hmu : sp.matchesUnit unit with
      | none =>
        simp only [Id.run_pure]
        exact hI'.skip a hg (by simp [stepTargets, hst, hmu])
      | some nxt =>
        simp only [Id.run_pure]
        have hn : nxt.asUsize < nfa.states.size := by
          apply hlt
          unfold Nfa.Thompson.SparseTransitions.matchesUnit at hmu
          obtain ⟨b, _, hb⟩ := Option.bind_eq_some_iff.mp hmu
          obtain ⟨t, ht, e⟩ := matchesByte_mem sp b nxt hb
          simp only [hst, Nfa.Thompson.State.succs]
          exact List.mem_map.mpr ⟨t, ht, e⟩
        exact NLV.closure hwf hsz hI' a hg nxt (by simp [stepTargets, hst, hmu]) hn
  · simpa using Blocks.nil _

theorem nextTail_ok (nfa : NFA) (kind : MatchKind) (unit : Alphabet.Unit) (s1 s2 : SparseSet) (stack : Stack)
    (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT) (hs1 : s1.Wf nfa.states.size)
    (hs2 : s2.Wf nfa.states.size) (hstack : stack.items = #[]) :
    (nextTail nfa kind unit StateBuilderEmpty.new s1 s2 stack).1.toState.Ok nfa := by
  obtain ⟨lh, hz⟩ := tailBuilder_zinv nfa unit
  obtain ⟨hw2, hst, hMI, hsize, _⟩ := nextLoop_valid nfa kind unit s1 s2 (tailBuilder nfa unit StateBuilderEmpty.new) lh
    stack hwf hsz hz.1 (by have := hz.2.1; omega) hs1 hs2 hstack
  have hlen : (SparseSet.members s1).length ≤ StateID.LIMIT := by
    rw [SparseSet.length_members]; exact Nat.le_trans hs1.2.2.1 hsz
  have hL : StateID.LIMIT = 2147483647 := by decide
  rw [nextTail_eq]
  generalize nextLoop nfa kind unit s1 (tailBuilder nfa unit StateBuilderEmpty.new) stack s2 = L at hw2 hst hMI hsize ⊢
  obtain ⟨B, stk, S2⟩ := L
  dsimp only at hw2 hst hMI hsize ⊢
  obtain ⟨B', he, hc⟩ := tailFinish_cases nfa unit s1 B stk S2
  rw [he]
  have hF := FlagLike_cases B B' (by have := hMI.1.1; omega) hc
  have hM : B'.Wf ∧ (ReprSlice.lookNeed B'.bytes).isEmpty = true := by
    rcases hc with rfl | rfl | rfl | rfl
    · exact ⟨hMI.mfl.1, hMI.mfl.2.1⟩
    · exact ⟨hMI.setFW.1, hMI.setFW.2.1⟩
    · exact ⟨hMI.setHC.1, hMI.setHC.2.1⟩
    · exact ⟨hMI.setBoth.1, hMI.setBoth.2.1⟩
  have hcl := StateBuilderMatches.intoNfa_closed_big B' hM.1 (by have := hF.1; omega)
  have hneed : B'.intoNfa.lookNeed = LookSet.empty := by
    apply lookSet_empty_of_isEmpty
    have := (intoNfa_hdr B' hM.1).2.2.2
    simp only [StateBuilderNFA.lookNeed]
    rw [this]; exact hM.2
  exact (addNfaStates_spec nfa S2 B'.intoNfa hsz hw2 hcl.1 hcl.2 hneed).1

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.nextTail_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nextTail_ok

theorem next_ok (nfa : NFA) (kind : MatchKind) (S : State) (u : Alphabet.Unit) (hwf : nfa.WF)
    (hsz : nfa.states.size ≤ StateID.LIMIT) (hS : S.Ok nfa) :
    (succState nfa kind S u).Ok nfa := by
  have hnew := (SparseSet.resize_wf ({ len := 0, dense := #[], sparse := #[] } : SparseSet) nfa.states.size hsz)
  have hN : (SparseSet.new nfa.states.size).Wf nfa.states.size := hnew.1
  unfold succState
  exact next_head nfa kind (SparseSets.new nfa.states.size) {} S u StateBuilderEmpty.new
    (fun r => r.1.toState.Ok nfa) hwf hsz hS hN hN rfl
    (fun s1 s2 stk h1 h2 _ h4 _ => nextTail_ok nfa kind u s1 s2 stk hwf hsz h1 h2 h4)

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.next_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms next_ok

end Leangrep.RegexAutomata.Util.Determinize

namespace Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexAutomata (StateID PatternID MatchKind)
open Leangrep.RegexSyntax.Hir (LookSet)
open Leangrep.RegexAutomata.Nfa.Thompson (NFA)
open Leangrep.RegexAutomata.Util (SparseSet SparseSets)
open Leangrep.RegexAutomata.Util.Start (Start StartByteMap)
open Leangrep.RegexSyntax.Hir (Look)

/-! ## P20.17f4: `next_class` (PLAN.md P20.17f4, session 348)

`recomp_equiv` and `recomp_congr`: `recomp` (the NFA states `next` starts from) is the same for two states with the
same NFA states, `lookNeed` and (when it is not empty) flags and `lookHave` on the looks of the NFA, and for two
equivalent bytes: `lookAfter` is `lookHave` with the looks of the unit added (`lookGrowB`), read as bits (`tb`) to test
`(lookAfter \ lookHave) ∩ lookNeed` without a junk bit (`recomp_test_iff`), and the closure reads `lookHave` only at
look states (`epsilonClosure_look_agree`). `nextLoop_lock` is the lockstep version of `nextLoop` (any `MatchKind`): two
runs on sets with the same members, builders equal outside bytes 1 to 8 (`Agree`), units that move every state alike,
end in sets with the same members; `next_class` reads the result with `addNfaStates_equiv`. P20.17f3 (`next_scratch`)
can reuse `nextLoop_lock` with equal units and `lh1 = lh2`. Without a size bound (`next_class` has no `hsz`) the sets
`succState` makes are the panic default (`next_head_gen`, `next_big`): both runs end in the same dead state. -/

/-- bit `k` of a 32-bit word. -/
def tb (x : UInt32) (k : Nat) : Bool := x.toNat.testBit k

theorem tb_and (x y : UInt32) (k : Nat) : tb (x &&& y) k = (tb x k && tb y k) := by
  simp [tb, Nat.testBit_and]

theorem tb_or (x y : UInt32) (k : Nat) : tb (x ||| y) k = (tb x k || tb y k) := by
  simp [tb, Nat.testBit_or]

theorem tb_not (x : UInt32) (k : Nat) : tb (~~~x) k = (decide (k < 32) && !tb x k) := by
  have hx : x.toNat < 2 ^ 32 := x.toNat_lt
  have : UInt32.size - 1 - x.toNat = 2 ^ 32 - (x.toNat + 1) := by simp [UInt32.size]
  simp only [tb, UInt32.toNat_not, this]
  exact Nat.testBit_two_pow_sub_succ hx k

theorem tb_ext (x y : UInt32) (h : ∀ k, tb x k = tb y k) : x = y := by
  have : x.toNat = y.toNat := Nat.eq_of_testBit_eq h
  exact UInt32.toNat_inj.mp this

theorem tb_big (x : UInt32) (k : Nat) (hk : 32 ≤ k) : tb x k = false := by
  have hx : x.toNat < 2 ^ 32 := x.toNat_lt
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hk))

theorem tb_zero (k : Nat) : tb 0 k = false := by simp [tb]

/-- `x &&& 2^k ≠ 0` reads bit `k`. -/
theorem has_pow (k : Nat) (hk : k < 32) (r : UInt32) (hr : r.toNat = 2 ^ k) (x : UInt32) :
    (x &&& r != 0) = tb x k := by
  have key : ∀ i, tb (x &&& r) i = (tb x k && decide (i = k)) := by
    intro i
    rw [tb_and]
    have : tb r i = decide (i = k) := by
      simp only [tb, hr, Nat.testBit_two_pow]
      by_cases h : i = k
      · simp [h]
      · simp [h, Ne.symm h]
    rw [this]
    by_cases h : i = k
    · subst h; simp
    · simp [h]
  by_cases hb : tb x k = true
  · have : (x &&& r) ≠ 0 := by
      intro h0
      have := key k
      rw [h0, tb_zero] at this
      simp [hb] at this
    simpa [hb] using this
  · have hb' : tb x k = false := by simpa using hb
    have : (x &&& r) = 0 := by
      apply tb_ext; intro i
      rw [key i, hb', tb_zero]; simp
    simp [this, hb']
theorem look_has : ∀ l : Look, ∃ k, k < 18 ∧ ∀ x : UInt32, (x &&& l.asRepr != 0) = tb x k
  | .start => ⟨0, by decide, fun x => has_pow 0 (by decide) _ (by decide) x⟩
  | .«end» => ⟨1, by decide, fun x => has_pow 1 (by decide) _ (by decide) x⟩
  | .startLF => ⟨2, by decide, fun x => has_pow 2 (by decide) _ (by decide) x⟩
  | .endLF => ⟨3, by decide, fun x => has_pow 3 (by decide) _ (by decide) x⟩
  | .startCRLF => ⟨4, by decide, fun x => has_pow 4 (by decide) _ (by decide) x⟩
  | .endCRLF => ⟨5, by decide, fun x => has_pow 5 (by decide) _ (by decide) x⟩
  | .wordAscii => ⟨6, by decide, fun x => has_pow 6 (by decide) _ (by decide) x⟩
  | .wordAsciiNegate => ⟨7, by decide, fun x => has_pow 7 (by decide) _ (by decide) x⟩
  | .wordUnicode => ⟨8, by decide, fun x => has_pow 8 (by decide) _ (by decide) x⟩
  | .wordUnicodeNegate => ⟨9, by decide, fun x => has_pow 9 (by decide) _ (by decide) x⟩
  | .wordStartAscii => ⟨10, by decide, fun x => has_pow 10 (by decide) _ (by decide) x⟩
  | .wordEndAscii => ⟨11, by decide, fun x => has_pow 11 (by decide) _ (by decide) x⟩
  | .wordStartUnicode => ⟨12, by decide, fun x => has_pow 12 (by decide) _ (by decide) x⟩
  | .wordEndUnicode => ⟨13, by decide, fun x => has_pow 13 (by decide) _ (by decide) x⟩
  | .wordStartHalfAscii => ⟨14, by decide, fun x => has_pow 14 (by decide) _ (by decide) x⟩
  | .wordEndHalfAscii => ⟨15, by decide, fun x => has_pow 15 (by decide) _ (by decide) x⟩
  | .wordStartHalfUnicode => ⟨16, by decide, fun x => has_pow 16 (by decide) _ (by decide) x⟩
  | .wordEndHalfUnicode => ⟨17, by decide, fun x => has_pow 17 (by decide) _ (by decide) x⟩

theorem has_look (l : Look) : ∃ k, k < 18 ∧ ∀ x : UInt32, (x &&& l.asRepr != 0) = tb x k := look_has l

theorem look_of_idx (k : Nat) (hk : k < 18) : ∃ l : Look, ∀ x : UInt32, (x &&& l.asRepr != 0) = tb x k := by
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 := by omega
  rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨.start, fun x => has_pow 0 (by decide) _ (by decide) x⟩
  · exact ⟨.«end», fun x => has_pow 1 (by decide) _ (by decide) x⟩
  · exact ⟨.startLF, fun x => has_pow 2 (by decide) _ (by decide) x⟩
  · exact ⟨.endLF, fun x => has_pow 3 (by decide) _ (by decide) x⟩
  · exact ⟨.startCRLF, fun x => has_pow 4 (by decide) _ (by decide) x⟩
  · exact ⟨.endCRLF, fun x => has_pow 5 (by decide) _ (by decide) x⟩
  · exact ⟨.wordAscii, fun x => has_pow 6 (by decide) _ (by decide) x⟩
  · exact ⟨.wordAsciiNegate, fun x => has_pow 7 (by decide) _ (by decide) x⟩
  · exact ⟨.wordUnicode, fun x => has_pow 8 (by decide) _ (by decide) x⟩
  · exact ⟨.wordUnicodeNegate, fun x => has_pow 9 (by decide) _ (by decide) x⟩
  · exact ⟨.wordStartAscii, fun x => has_pow 10 (by decide) _ (by decide) x⟩
  · exact ⟨.wordEndAscii, fun x => has_pow 11 (by decide) _ (by decide) x⟩
  · exact ⟨.wordStartUnicode, fun x => has_pow 12 (by decide) _ (by decide) x⟩
  · exact ⟨.wordEndUnicode, fun x => has_pow 13 (by decide) _ (by decide) x⟩
  · exact ⟨.wordStartHalfAscii, fun x => has_pow 14 (by decide) _ (by decide) x⟩
  · exact ⟨.wordEndHalfAscii, fun x => has_pow 15 (by decide) _ (by decide) x⟩
  · exact ⟨.wordStartHalfUnicode, fun x => has_pow 16 (by decide) _ (by decide) x⟩
  · exact ⟨.wordEndHalfUnicode, fun x => has_pow 17 (by decide) _ (by decide) x⟩

/-- A word whose bits from 18 up are clear, and which meets no look's bit, is zero. -/
theorem bits_zero_of (x : UInt32) (hm : ∀ k, 18 ≤ k → tb x k = false) (h : ∀ l : Look, (x &&& l.asRepr != 0) = false) :
    x = 0 := by
  apply tb_ext; intro k
  rw [tb_zero]
  by_cases hk : k < 18
  · obtain ⟨l, hl⟩ := look_of_idx k hk
    rw [← hl x]; exact h l
  · exact hm k (by omega)

/-- The 18 looks' bits are all below bit 18. -/
theorem look_low (l : Look) (k : Nat) (hk : 18 ≤ k) : tb l.asRepr k = false := by
  cases l <;> simp only [Look.asRepr, tb] <;> (rw [Nat.testBit_lt_two_pow]; · exact Nat.lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by omega) hk))

/-- `X` is `H` with bits of looks only added. -/
def LkGrown (H X : LookSet) : Prop := ∃ I : UInt32, (∀ k, 18 ≤ k → tb I k = false) ∧ X.bits = H.bits ||| I

theorem LkGrown.refl (H : LookSet) : LkGrown H H := ⟨0, fun k _ => tb_zero k, by simp⟩

theorem LkGrown.insert {H X : LookSet} (h : LkGrown H X) (l : Look) : LkGrown H (X.insert l) := by
  obtain ⟨I, hI, hX⟩ := h
  refine ⟨I ||| l.asRepr, fun k hk => ?_, ?_⟩
  · rw [tb_or, hI k hk, look_low l k hk]; rfl
  · simp only [LookSet.insert, hX]
    apply tb_ext; intro k
    simp only [tb_or, Bool.or_assoc]


/-- `lookAfter`'s growth as a function of the five facts it reads of the unit (`\r`, `\n`, end of input, the line
terminator, a word byte), the direction and the state's two flags. -/
def lookGrowB (rev hc fw r n e lt w : Bool) (H : LookSet) : LookSet :=
  let H1 := if r = true then (if (!rev || !hc) = true then H.insert .endCRLF else H)
    else if n = true then (if (rev || !hc) = true then H.insert .endCRLF else H)
    else if e = true then (H.insert .«end» |>.insert .endLF |>.insert .endCRLF) else H
  let H2 := if lt = true then H1.insert .endLF else H1
  let H3 := if (hc && ((rev && !r) || (!rev && !n))) = true then H2.insert .startCRLF else H2
  let H4 := if (fw == w) = true then (H3.insert .wordAsciiNegate |>.insert .wordUnicodeNegate)
    else (H3.insert .wordAscii |>.insert .wordUnicode)
  let H5 := if (!w) = true then (H4.insert .wordEndHalfAscii |>.insert .wordEndHalfUnicode) else H4
  if (fw && !w) = true then (H5.insert .wordEndAscii |>.insert .wordEndUnicode)
  else if (!fw && w) = true then (H5.insert .wordStartAscii |>.insert .wordStartUnicode) else H5

/-- `lookAfter`'s do-block with the unit's facts as variables (copied). -/
def lookGrowD (rev hc fw r n e lt w : Bool) (H : LookSet) : LookSet := Id.run do
  let mut lookHave := H
  if r then
    if !rev || !hc then lookHave := lookHave.insert .endCRLF
  else if n then
    if rev || !hc then lookHave := lookHave.insert .endCRLF
  else if e then
    lookHave := lookHave.insert .«end» |>.insert .endLF |>.insert .endCRLF
  if lt then
    lookHave := lookHave.insert .endLF
  if hc && ((rev && !r) || (!rev && !n)) then
    lookHave := lookHave.insert .startCRLF
  if fw == w then
    lookHave := lookHave.insert .wordAsciiNegate |>.insert .wordUnicodeNegate
  else
    lookHave := lookHave.insert .wordAscii |>.insert .wordUnicode
  if !w then
    lookHave := lookHave.insert .wordEndHalfAscii |>.insert .wordEndHalfUnicode
  if fw && !w then
    lookHave := lookHave.insert .wordEndAscii |>.insert .wordEndUnicode
  else if !fw && w then
    lookHave := lookHave.insert .wordStartAscii |>.insert .wordStartUnicode
  return lookHave

theorem lookGrowD_eq (rev hc fw r n e lt w : Bool) (H : LookSet) :
    lookGrowD rev hc fw r n e lt w H = lookGrowB rev hc fw r n e lt w H := by
  cases rev <;> cases hc <;> cases fw <;> cases r <;> cases n <;> cases e <;> cases lt <;> cases w <;> rfl

theorem lookAfter_eq (nfa : NFA) (S : State) (u : Alphabet.Unit) :
    lookAfter nfa S u = lookGrowB nfa.isReverse S.isHalfCrlf S.isFromWord (u.isByte '\r'.toUInt8)
      (u.isByte '\n'.toUInt8) u.isEoi (u.isByte nfa.lookMatcher.getLineTerminator) u.isWordByte S.lookHave := by
  rw [← lookGrowD_eq]
  rfl

theorem LF_ite {H a b : LookSet} (c : Prop) [Decidable c] (ha : LkGrown H a) (hb : LkGrown H b) : LkGrown H (if c then a else b) := by
  split <;> assumption

theorem lookGrowB_form (rev hc fw r n e lt w : Bool) (H : LookSet) : LkGrown H (lookGrowB rev hc fw r n e lt w H) := by
  unfold lookGrowB
  simp only []
  have h1 : LkGrown H (if r = true then (if (!rev || !hc) = true then H.insert .endCRLF else H)
    else if n = true then (if (rev || !hc) = true then H.insert .endCRLF else H)
    else if e = true then (H.insert .«end» |>.insert .endLF |>.insert .endCRLF) else H) :=
    LF_ite _ (LF_ite _ ((LkGrown.refl H).insert _) (LkGrown.refl H))
      (LF_ite _ (LF_ite _ ((LkGrown.refl H).insert _) (LkGrown.refl H))
        (LF_ite _ ((((LkGrown.refl H).insert _).insert _).insert _) (LkGrown.refl H)))
  generalize (if r = true then (if (!rev || !hc) = true then H.insert .endCRLF else H)
    else if n = true then (if (rev || !hc) = true then H.insert .endCRLF else H)
    else if e = true then (H.insert .«end» |>.insert .endLF |>.insert .endCRLF) else H) = H1 at h1 ⊢
  have h2 := LF_ite (lt = true) (h1.insert .endLF) h1
  generalize (if lt = true then H1.insert .endLF else H1) = H2 at h2 ⊢
  have h3 := LF_ite ((hc && ((rev && !r) || (!rev && !n))) = true) (h2.insert .startCRLF) h2
  generalize (if (hc && ((rev && !r) || (!rev && !n))) = true then H2.insert .startCRLF else H2) = H3 at h3 ⊢
  have h4 := LF_ite ((fw == w) = true) ((h3.insert .wordAsciiNegate).insert .wordUnicodeNegate) ((h3.insert .wordAscii).insert .wordUnicode)
  generalize (if (fw == w) = true then (H3.insert .wordAsciiNegate |>.insert .wordUnicodeNegate)
    else (H3.insert .wordAscii |>.insert .wordUnicode)) = H4 at h4 ⊢
  have h5 := LF_ite ((!w) = true) ((h4.insert .wordEndHalfAscii).insert .wordEndHalfUnicode) h4
  generalize (if (!w) = true then (H4.insert .wordEndHalfAscii |>.insert .wordEndHalfUnicode) else H4) = H5 at h5 ⊢
  exact LF_ite _ ((h5.insert .wordEndAscii).insert .wordEndUnicode) (LF_ite _ ((h5.insert .wordStartAscii).insert .wordStartUnicode) h5)

theorem lookAfter_form (nfa : NFA) (S : State) (u : Alphabet.Unit) : LkGrown S.lookHave (lookAfter nfa S u) := by
  rw [lookAfter_eq]; exact lookGrowB_form _ _ _ _ _ _ _ _ _

theorem contains_ite_ls' (c : Prop) [Decidable c] (a b : LookSet) (l : Look) :
    (if c then a else b).contains l = if c then a.contains l else b.contains l := by
  split <;> rfl

theorem lookGrowB_congr (rev hc fw r n e lt w r' n' lt' w' : Bool) (H H' : LookSet) (l : Look)
    (hH : H.contains l = H'.contains l) (he : e = false ∨ (r = r' ∧ n = n'))
    (hcrlf : (l = .startCRLF ∨ l = .endCRLF) → r = r' ∧ n = n')
    (hlf : l = .endLF → lt = lt')
    (hw : (l = .wordAscii ∨ l = .wordAsciiNegate ∨ l = .wordUnicode ∨ l = .wordUnicodeNegate ∨ l = .wordStartAscii ∨
      l = .wordEndAscii ∨ l = .wordStartUnicode ∨ l = .wordEndUnicode ∨ l = .wordEndHalfAscii ∨ l = .wordEndHalfUnicode) →
      w = w') :
    (lookGrowB rev hc fw r n e lt w H).contains l = (lookGrowB rev hc fw r' n' e lt' w' H').contains l := by
  simp only [lookGrowB, contains_ite_ls', contains_insert_dec]
  rcases he with rfl | ⟨rfl, rfl⟩ <;>
  (cases l <;> simp at hcrlf hlf hw <;> (try obtain ⟨rfl, rfl⟩ := hcrlf) <;> (try subst hlf) <;> (try subst hw) <;> simp [hH])

theorem unit_u8_facts (a c : UInt8) : (Alphabet.Unit.u8 a).isByte c = (a == c) ∧ (Alphabet.Unit.u8 a).isEoi = false ∧
    (Alphabet.Unit.u8 a).isWordByte = RegexSyntax.isWordByte a := by
  simp [Alphabet.Unit.isByte, Alphabet.Unit.isEoi, Alphabet.Unit.isWordByte, Alphabet.Unit.asU8, Alphabet.Unit.asEoi]

/-- `lookAfter` agrees on a look of the NFA between two states that agree on it and on the two flags, read with
units that are equal or two equivalent bytes. -/
theorem lookAfter_congr (nfa : NFA) (S T : State) (u v : Alphabet.Unit) (l : Look)
    (hl : nfa.lookSetAny.contains l = true) (hH : S.lookHave.contains l = T.lookHave.contains l)
    (hfw : S.isFromWord = T.isFromWord) (hhc : S.isHalfCrlf = T.isHalfCrlf)
    (hu : u = v ∨ ∃ a b, u = .u8 a ∧ v = .u8 b ∧ nfa.ByteEquiv a b) :
    (lookAfter nfa S u).contains l = (lookAfter nfa T v).contains l := by
  rw [lookAfter_eq, lookAfter_eq, ← hfw, ← hhc]
  rcases hu with rfl | ⟨a, b, rfl, rfl, hab⟩
  · exact lookGrowB_congr _ _ _ _ _ _ _ _ _ _ _ _ _ _ l hH (Or.inr ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩) (fun _ => rfl)
      (fun _ => rfl)
  · obtain ⟨-, hlf, hcr, hww⟩ := hab
    obtain ⟨ha1, ha2, ha3⟩ := unit_u8_facts a '\r'.toUInt8
    obtain ⟨hb1, hb2, hb3⟩ := unit_u8_facts b '\r'.toUInt8
    obtain ⟨ha1', -, -⟩ := unit_u8_facts a '\n'.toUInt8
    obtain ⟨hb1', -, -⟩ := unit_u8_facts b '\n'.toUInt8
    obtain ⟨ha1'', -, -⟩ := unit_u8_facts a nfa.lookMatcher.getLineTerminator
    obtain ⟨hb1'', -, -⟩ := unit_u8_facts b nfa.lookMatcher.getLineTerminator
    rw [ha1, ha1', ha1'', ha2, ha3, hb1, hb1', hb1'', hb3]
    refine lookGrowB_congr _ _ _ _ _ _ _ _ _ _ _ _ _ _ l hH (Or.inl rfl) ?_ ?_ ?_
    · intro h
      have : nfa.lookSetAny.containsAnchorCrlf = true := by
        rcases h with rfl | rfl <;> simp [LookSet.containsAnchorCrlf, hl]
      exact hcr this
    · intro h
      have : nfa.lookSetAny.containsAnchorLf = true := by
        subst h; simp [LookSet.containsAnchorLf, hl]
      exact hlf this
    · intro h
      have : nfa.lookSetAny.containsWord = true := by
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [LookSet.containsWord, LookSet.containsWordAscii, LookSet.containsWordUnicode, hl]
      exact hww this

theorem contains_tb (l : Look) : ∃ k, k < 18 ∧ ∀ X : LookSet, X.contains l = tb X.bits k := by
  obtain ⟨k, hk, h⟩ := has_look l
  exact ⟨k, hk, fun X => h X.bits⟩

/-- The test `next` makes before it recomputes the closure, as a statement about looks: `A` is `H` with looks added
(so no junk bit is new), `N` is any set. -/
theorem recomp_test_iff (A H N : LookSet) (hA : LkGrown H A) :
    ((A.subtract H).intersect N).isEmpty = true ↔
      ∀ l, ¬ (A.contains l = true ∧ H.contains l = false ∧ N.contains l = true) := by
  obtain ⟨I, hI, hAI⟩ := hA
  have hz : ∀ k, tb ((A.subtract H).intersect N).bits k = ((tb A.bits k && (decide (k < 32) && !tb H.bits k)) && tb N.bits k) := by
    intro k
    simp only [LookSet.intersect, LookSet.subtract, tb_and, tb_not]
  constructor
  · intro h l ⟨h1, h2, h3⟩
    obtain ⟨k, hk, hc⟩ := contains_tb l
    have h0 : ((A.subtract H).intersect N).bits = 0 := by simpa [LookSet.isEmpty] using h
    have := hz k
    rw [h0, tb_zero, ← hc, ← hc, ← hc, h1, h2, h3] at this
    have hk32 : decide (k < 32) = true := by simp; omega
    rw [hk32] at this
    simp at this
  · intro h
    simp only [LookSet.isEmpty, beq_iff_eq]
    apply bits_zero_of
    · intro k hk
      rw [hz k, hAI, tb_or, hI k hk]
      cases tb H.bits k <;> simp
    · intro l
      obtain ⟨k, hk, hc⟩ := contains_tb l
      show (((A.subtract H).intersect N).contains l) = false
      have h' := h l
      rw [hc A, hc H, hc N] at h'
      rw [hc, hz k]
      have hk32 : decide (k < 32) = true := by simp; omega
      rw [hk32]
      revert h'
      cases tb A.bits k <;> cases tb H.bits k <;> cases tb N.bits k <;> simp

/-- `epsilonClosure` reads `lookHave` only at look states: two sets that agree on the look of every look state give
the same closure, for every stack and set (no invariant needed). -/
theorem epsilonClosure_look_agree (nfa : NFA) (L L' : LookSet)
    (h : ∀ q l n, nfa.state q = .look l n → L.contains l = L'.contains l)
    (sid : StateID) (stack : Stack) (set : SparseSet) :
    epsilonClosure nfa sid L stack set = epsilonClosure nfa sid L' stack set := by
  have hin : ecIn nfa L = ecIn nfa L' := by
    funext s
    cases hst : nfa.state s.2.2 with
    | look l n => simp only [ecIn, hst, h _ l n hst]
    | _ => simp [ecIn, hst]
  have hinner : ecInner nfa L = ecInner nfa L' := by
    funext s; simp only [ecInner, hin]
  have hout : ecOut nfa L = ecOut nfa L' := by
    funext s; simp only [ecOut, hinner]
  rw [epsilonClosure_eq, epsilonClosure_eq, hout]

/-- `recomp` agrees between two states with the same NFA states, the same `lookNeed`, and (when it is not empty) the
same flags and `lookHave` on the looks of the NFA, read on units that are equal or two equivalent bytes. -/
theorem recomp_congr (nfa : NFA) (S T : State) (u v : Alphabet.Unit) (hsum : nfa.LookSummary) (hS : S.Ok nfa)
    (hids : S.decode.ids = T.decode.ids) (hneed : S.lookNeed = T.lookNeed)
    (hne : S.lookNeed.isEmpty = false → S.isFromWord = T.isFromWord ∧ S.isHalfCrlf = T.isHalfCrlf ∧
      ∀ l, nfa.lookSetAny.contains l = true → S.lookHave.contains l = T.lookHave.contains l)
    (hu : u = v ∨ ∃ a b, u = .u8 a ∧ v = .u8 b ∧ nfa.ByteEquiv a b) :
    recomp nfa S u = recomp nfa T v := by
  obtain ⟨b, ids, -, -, -, -, -, -, hN⟩ := hS
  have hitl : S.iterNfaStateIds = T.iterNfaStateIds := Array.toList_inj.mp hids
  have hNany : ∀ l, S.lookNeed.contains l = true → nfa.lookSetAny.contains l = true := by
    intro l hl
    obtain ⟨x, -, n, hx⟩ := (hN l).mp hl
    exact hsum x l n hx
  unfold recomp
  simp only [← hitl, ← hneed]
  by_cases h1 : S.lookNeed.isEmpty = true
  · simp only [h1, ite_true]
  · have h1' : S.lookNeed.isEmpty = false := by simpa using h1
    obtain ⟨hfw, hhc, hH⟩ := hne h1'
    simp only [h1', Bool.false_eq_true, ite_false]
    have hAg : ∀ l, nfa.lookSetAny.contains l = true →
        (lookAfter nfa S u).contains l = (lookAfter nfa T v).contains l :=
      fun l hl => lookAfter_congr nfa S T u v l hl (hH l hl) hfw hhc hu
    have htest : (((lookAfter nfa S u).subtract S.lookHave).intersect S.lookNeed).isEmpty =
        (((lookAfter nfa T v).subtract T.lookHave).intersect S.lookNeed).isEmpty := by
      apply Bool.eq_iff_iff.mpr
      rw [recomp_test_iff _ _ _ (lookAfter_form nfa S u), recomp_test_iff _ _ _ (lookAfter_form nfa T v)]
      refine forall_congr' fun l => not_congr ?_
      by_cases hl : S.lookNeed.contains l = true
      · have hany := hNany l hl
        rw [hAg l hany, hH l hany]
      · have : S.lookNeed.contains l = false := by simpa using hl
        simp [this]
    have hcl : ∀ q l n, nfa.state q = .look l n → (lookAfter nfa S u).contains l = (lookAfter nfa T v).contains l :=
      fun q l n hq => hAg l (hsum q l n hq)
    have hf : (fun (p : Stack × SparseSet) id => epsilonClosure nfa id (lookAfter nfa S u) p.1 p.2) =
        (fun (p : Stack × SparseSet) id => epsilonClosure nfa id (lookAfter nfa T v) p.1 p.2) := by
      funext p id
      exact epsilonClosure_look_agree nfa _ _ hcl id p.1 p.2
    rw [htest, hf]

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.recomp_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms recomp_congr

theorem writeU32_eq_append (r : ByteArray) (n : UInt32) : writeU32 r n = r ++ writeU32 ByteArray.empty n := by
  unfold writeU32
  apply ByteArray.ext
  simp [ByteArray.push]
  rfl

theorem getElem!_append_right' (r t : ByteArray) (i : Nat) (h : r.size ≤ i) (h2 : i < r.size + t.size) :
    (r ++ t)[i]! = t[i - r.size]! := by
  have h3 : i < (r ++ t).size := by simpa [ByteArray.size_append] using h2
  have h4 : i - r.size < t.size := by omega
  rw [getElem!_pos (r ++ t) i h3, getElem!_pos t (i - r.size) h4]
  simp [ByteArray.getElem_append_right h]

theorem agree_append {r1 r2 : ByteArray} (h : Agree r1 r2) (t : ByteArray) : Agree (r1 ++ t) (r2 ++ t) := by
  have e : r2.size = r1.size := h.1.symm
  refine ⟨by simp [ByteArray.size_append, h.1], fun i hi => ?_⟩
  by_cases hlt : i < r1.size
  · rw [getElem!_append_left' _ _ _ hlt, getElem!_append_left' _ _ _ (by omega)]
    exact h.2 i hi
  · by_cases hj : i < r1.size + t.size
    · rw [getElem!_append_right' _ _ _ (by omega) hj, getElem!_append_right' _ _ _ (by omega) (by omega), e]
    · have h2 : ¬ i < (r1 ++ t).size := by rw [ByteArray.size_append]; omega
      have h3 : ¬ i < (r2 ++ t).size := by rw [ByteArray.size_append]; omega
      rw [getElem!_neg (r1 ++ t) i h2, getElem!_neg (r2 ++ t) i h3]

theorem agree_writeU32 {r1 r2 : ByteArray} (h : Agree r1 r2) (n : UInt32) : Agree (writeU32 r1 n) (writeU32 r2 n) := by
  rw [writeU32_eq_append r1, writeU32_eq_append r2]
  exact agree_append h _

theorem agree_set0 {r1 r2 : ByteArray} (h : Agree r1 r2) (h0 : 0 < r1.size) (c : UInt8) :
    Agree (r1.set! 0 (r1[0]! ||| c)) (r2.set! 0 (r2[0]! ||| c)) := by
  have h0' : 0 < r2.size := h.1 ▸ h0
  refine ⟨by simp [ByteArray.size_set!, h.1], fun i hi => ?_⟩
  rcases hi with rfl | hi
  · rw [getElem!_set!_zero r1 _ h0, getElem!_set!_zero r2 _ h0', h.2 0 (Or.inl rfl)]
  · rw [ByteArray.getElem!_set!, ByteArray.getElem!_set!]
    simp [show 0 ≠ i by omega]
    · exact h.2 i (Or.inr hi)
    · exact h0'
    · exact h0

theorem agree_addMatchPatternId {r1 r2 : ByteArray} (h : Agree r1 r2) (hs : 9 ≤ r1.size) (pid : PatternID) :
    Agree (ReprVec.addMatchPatternId r1 pid) (ReprVec.addMatchPatternId r2 pid) := by
  unfold ReprVec.addMatchPatternId
  simp only [Id.run, pure]
  have hp := h.hasPatternIds
  have a1 := agree_writeU32 h 0
  have a2 : Agree (ReprVec.setHasPatternIds (writeU32 r1 0)) (ReprVec.setHasPatternIds (writeU32 r2 0)) :=
    agree_set0 a1 (by rw [size_writeU32]; omega) 2
  have hm := a2.isMatch
  by_cases hp1 : ReprSlice.hasPatternIds r1 = true
  · have hp2 : ReprSlice.hasPatternIds r2 = true := hp ▸ hp1
    simp only [hp1, hp2, Bool.not_true, Bool.false_eq_true, ite_false]
    exact agree_writeU32 h _
  · have hp2 : ReprSlice.hasPatternIds r2 = false := by rw [← hp]; simpa using hp1
    have hp1' : ReprSlice.hasPatternIds r1 = false := by simpa using hp1
    simp only [hp1', hp2, Bool.not_false, ite_true]
    split
    · exact agree_set0 h (by omega) 1
    · by_cases hmm : ReprSlice.isMatch (ReprVec.setHasPatternIds (writeU32 r1 0)) = true
      · have hmm2 : ReprSlice.isMatch (ReprVec.setHasPatternIds (writeU32 r2 0)) = true := hm ▸ hmm
        simp only [hmm, hmm2, ite_true]
        exact agree_writeU32 (agree_writeU32 a2 0) _
      · have hmm1 : ReprSlice.isMatch (ReprVec.setHasPatternIds (writeU32 r1 0)) = false := by simpa using hmm
        have hmm2 : ReprSlice.isMatch (ReprVec.setHasPatternIds (writeU32 r2 0)) = false := hm ▸ hmm1
        simp only [hmm1, hmm2, Bool.false_eq_true, ite_false]
        exact agree_writeU32 (agree_set0 a2 (by rw [size_setHasPatternIds, size_writeU32]; omega) 1) _

theorem forIn_list_lock {α β γ : Type} (F : α → β → Id (ForInStep β)) (G : α → γ → Id (ForInStep γ)) (Ok : α → Prop)
    (R : β → γ → Prop)
    (hstep : ∀ a b c, Ok a → R b c →
      match (F a b).run, (G a c).run with
      | .yield b', .yield c' => R b' c'
      | .done b', .done c' => R b' c'
      | _, _ => False) :
    ∀ (l : List α) (b : β) (c : γ), (∀ x ∈ l, Ok x) → R b c →
      R (forIn (m := Id) l b F) (forIn (m := Id) l c G) := by
  intro l
  induction l with
  | nil => intro b c _ h; rw [List.forIn_nil, List.forIn_nil]; exact h
  | cons a l ih =>
    intro b c hok h
    have := hstep a b c (hok a (List.mem_cons_self ..)) h
    rw [List.forIn_cons, List.forIn_cons]
    change R (match F a b with | .done x => x | .yield x => forIn (m := Id) l x F)
      (match G a c with | .done x => x | .yield x => forIn (m := Id) l x G)
    revert this
    change (match F a b, G a c with
      | .yield b', .yield c' => R b' c'
      | .done b', .done c' => R b' c'
      | _, _ => False) → _
    generalize F a b = r1
    generalize G a c = r2
    cases r1 with
    | done x =>
      cases r2 with
      | done y => exact id
      | yield y => exact fun h => h.elim
    | yield x =>
      cases r2 with
      | done y => exact fun h => h.elim
      | yield y => exact fun h' => ih x y (fun z hz => hok z (List.mem_cons_of_mem _ hz)) h'

/-- The relation the lockstep loop keeps between its two states (the set, the stack, the builder): both sets valid with
the same members, both stacks empty, both builders `MInv` (with their own `lookHave`) and related by `R` (`Agree` for
`next_class`: equal outside bytes 1 to 8; `Eq` for `next_scratch`). -/
def LKI (nfa : NFA) (lh1 lh2 : LookSet) (R : StateBuilderMatches → StateBuilderMatches → Prop)
    (r1 r2 : SparseSet × Stack × StateBuilderMatches) : Prop :=
  r1.1.Wf nfa.states.size ∧ r2.1.Wf nfa.states.size ∧ SparseSet.members r1.1 = SparseSet.members r2.1 ∧
    r1.2.1.items = #[] ∧ r2.2.1.items = #[] ∧ MInv r1.2.2 lh1 ∧ MInv r2.2.2 lh2 ∧ R r1.2.2 r2.2.2

theorem LKI.closure {nfa : NFA} {lh1 lh2 : LookSet} {R : StateBuilderMatches → StateBuilderMatches → Prop}
    (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT)
    (hlk : ∀ q l n, nfa.state q = .look l n → lh1.contains l = lh2.contains l)
    {c1 c2 : SparseSet} {k1 k2 : Stack} {B1 B2 : StateBuilderMatches} (h : LKI nfa lh1 lh2 R (c1, k1, B1) (c2, k2, B2))
    (t : StateID) (ht : t.asUsize < nfa.states.size) :
    LKI nfa lh1 lh2 R ((epsilonClosure nfa t B1.lookHave k1 c1).2, (epsilonClosure nfa t B1.lookHave k1 c1).1, B1)
      ((epsilonClosure nfa t B2.lookHave k2 c2).2, (epsilonClosure nfa t B2.lookHave k2 c2).1, B2) := by
  obtain ⟨w1, w2, hm, e1, e2, m1, m2, ag⟩ := h
  dsimp only at w1 w2 hm e1 e2 m1 m2 ag
  have hl1 : B1.lookHave = lh1 := m1.2.2.1
  have hl2 : B2.lookHave = lh2 := m2.2.2.1
  have hE2 : epsilonClosure nfa t B2.lookHave k2 c2 = epsilonClosure nfa t lh1 k2 c2 := by
    rw [hl2]; exact epsilonClosure_look_agree nfa lh2 lh1 (fun q l n hq => (hlk q l n hq).symm) t k2 c2
  rw [hE2, hl1]
  obtain ⟨v1, s1, -⟩ := epsilonClosure_spec nfa lh1 k1 c1 t hwf hsz w1 e1 ht
  obtain ⟨v2, s2, -⟩ := epsilonClosure_spec nfa lh1 k2 c2 t hwf hsz w2 e2 ht
  exact ⟨v1, v2, epsilonClosure_congr nfa lh1 k1 k2 c1 c2 t hwf hsz w1 w2 hm e1 e2 ht, s1, s2, m1, m2, ag⟩

/-- The lockstep version of the step loop (any `MatchKind`): two runs of `nextLoop` over states with the same members,
from sets with the same members and builders related by `R` (each `MInv` with its own `lookHave`; the two agree on the
look of every look state; `R` is kept by adding the same pattern ID), on units that move every state alike
(`stepTargets`), end in sets with the same members and builders related by `R`. `next_class` takes `R` to be `Agree`
(equal outside bytes 1 to 8), `next_scratch` can take `Eq`. -/
theorem nextLoop_lock (nfa : NFA) (kind : MatchKind) (u1 u2 : Alphabet.Unit) (s1 s1' s2 s2' : SparseSet)
    (b1 b2 : StateBuilderMatches) (lh1 lh2 : LookSet) (R : StateBuilderMatches → StateBuilderMatches → Prop)
    (k1 k2 : Stack) (hwf : nfa.WF)
    (hsz : nfa.states.size ≤ StateID.LIMIT)
    (hst : ∀ q, q.asUsize < nfa.states.size → stepTargets nfa u1 q = stepTargets nfa u2 q)
    (hlk : ∀ q l n, nfa.state q = .look l n → lh1.contains l = lh2.contains l)
    (hb1 : MInv b1 lh1) (hb2 : MInv b2 lh2) (hag : R b1 b2)
    (hR : ∀ B B' pid, MInv B lh1 → MInv B' lh2 → R B B' → R (B.addMatchPatternId pid) (B'.addMatchPatternId pid))
    (hs1 : s1.Wf nfa.states.size) (hs1' : s1'.Wf nfa.states.size) (hm1 : SparseSet.members s1 = SparseSet.members s1')
    (hs2 : s2.Wf nfa.states.size) (hs2' : s2'.Wf nfa.states.size) (hm2 : SparseSet.members s2 = SparseSet.members s2')
    (hk1 : k1.items = #[]) (hk2 : k2.items = #[]) :
    LKI nfa lh1 lh2 R ((nextLoop nfa kind u1 s1 b1 k1 s2).2.2, (nextLoop nfa kind u1 s1 b1 k1 s2).2.1,
        (nextLoop nfa kind u1 s1 b1 k1 s2).1)
      ((nextLoop nfa kind u2 s1' b2 k2 s2').2.2, (nextLoop nfa kind u2 s1' b2 k2 s2').2.1,
        (nextLoop nfa kind u2 s1' b2 k2 s2').1) := by
  simp only [nextLoop, Id.run_bind, Id.run_pure]
  rw [← Array.forIn_toList, ← Array.forIn_toList, SparseSet.iter_toList s1 _ hs1, SparseSet.iter_toList s1' _ hs1', ← hm1]
  refine forIn_list_lock _ _ (fun x => x.asUsize < nfa.states.size) (LKI nfa lh1 lh2 R) ?_ (SparseSet.members s1) _ _
    (fun x hx => hs1.lt hx) ⟨hs2, hs2', hm2, hk1, hk2, hb1, hb2, hag⟩
  intro a b c hok hR
  obtain ⟨c2, stk, B⟩ := b
  obtain ⟨c2', stk', B'⟩ := c
  have hR' := hR
  obtain ⟨w1, w2, hm, e1, e2, m1, m2, ag⟩ := hR
  dsimp only at w1 w2 hm e1 e2 m1 m2 ag
  have hlt : ∀ t, t ∈ stepTargets nfa u1 a → t.asUsize < nfa.states.size :=
    fun t ht => hwf.succs_lt a hok t (stepTargets_succs nfa u1 a t ht)
  cases hs : nfa.state a with
  | union alts => simp only [Id.run_pure]; exact hR'
  | binaryUnion x y => simp only [Id.run_pure]; exact hR'
  | fail => simp only [Id.run_pure]; exact hR'
  | look l n => simp only [Id.run_pure]; exact hR'
  | capture n p g sl => simp only [Id.run_pure]; exact hR'
  | «match» pid =>
    have hM1 := MInv_addMatchPatternId B lh1 pid m1
    have hM2 := MInv_addMatchPatternId B' lh2 pid m2
    have hA : R (B.addMatchPatternId pid) (B'.addMatchPatternId pid) := hR B B' pid m1 m2 ag
    by_cases hcp : kind.continuePastFirstMatch = true
    · simp only [hcp, Bool.not_true, Bool.false_eq_true, ite_false, Id.run_pure]
      exact ⟨w1, w2, hm, e1, e2, hM1, hM2, hA⟩
    · have hcp' : kind.continuePastFirstMatch = false := by simpa using hcp
      simp only [hcp', Bool.not_false, ite_true, Id.run_pure]
      exact ⟨w1, w2, hm, e1, e2, hM1, hM2, hA⟩
  | byteRange trans =>
    simp only
    have h := hst a hok
    simp only [stepTargets, hs] at h
    by_cases hm1' : trans.matchesUnit u1 = true
    · have hm2' : trans.matchesUnit u2 = true := by
        cases hc : trans.matchesUnit u2
        · simp [hm1', hc] at h
        · rfl
      simp only [hm1', hm2', ite_true, Id.run_pure]
      exact LKI.closure hwf hsz hlk hR' trans.next (hlt _ (by simp [stepTargets, hs, hm1']))
    · have hm1'' : trans.matchesUnit u1 = false := by simpa using hm1'
      have hm2' : trans.matchesUnit u2 = false := by
        cases hc : trans.matchesUnit u2
        · rfl
        · simp [hm1'', hc] at h
      simp only [hm1'', hm2', Bool.false_eq_true, ite_false, Id.run_pure]
      exact hR'
  | sparse sp =>
    simp only
    have h := hst a hok
    simp only [stepTargets, hs] at h
    cases h1 : sp.matchesUnit u1 with
    | none =>
      have h2 : sp.matchesUnit u2 = none := by
        cases h2 : sp.matchesUnit u2 with
        | none => rfl
        | some y => simp [h1, h2] at h
      simp only [h2, Id.run_pure]
      exact hR'
    | some nxt =>
      have h2 : sp.matchesUnit u2 = some nxt := by
        cases h2 : sp.matchesUnit u2 with
        | none => simp [h1, h2] at h
        | some y => simp [h1, h2] at h; rw [h]
      simp only [h2, Id.run_pure]
      exact LKI.closure hwf hsz hlk hR' nxt (hlt _ (by simp [stepTargets, hs, h1]))

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.nextLoop_lock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nextLoop_lock

theorem agree_set_hi {r1 r2 : ByteArray} (h : Agree r1 r2) (i : Nat) (_hi : 9 ≤ i) (hlt : i < r1.size) (v : UInt8) :
    Agree (r1.set! i v) (r2.set! i v) := by
  have e : r2.size = r1.size := h.1.symm
  have hlt2 : i < r2.size := e ▸ hlt
  refine ⟨by simp [ByteArray.size_set!, h.1], fun j hj => ?_⟩
  simp only [ByteArray.getElem!_set!, hlt, hlt2]
  by_cases hij : i = j
  · simp [hij]
  · simp [hij]
    exact h.2 j hj

theorem agree_writeRepr9 {r1 r2 : ByteArray} (h : Agree r1 r2) (hs : 13 ≤ r1.size) (s : LookSet) :
    Agree (s.writeRepr r1 9) (s.writeRepr r2 9) := by
  have e : r2.size = r1.size := h.1.symm
  rw [writeRepr_eq, writeRepr_eq]
  have a1 := agree_set_hi h 9 (by omega) (by omega) (s.bits >>> 0).toUInt8
  have a2 := agree_set_hi a1 (9 + 1) (by omega) (by simp [ByteArray.size_set!]; omega) (s.bits >>> 8).toUInt8
  have a3 := agree_set_hi a2 (9 + 2) (by omega) (by simp [ByteArray.size_set!]; omega) (s.bits >>> 16).toUInt8
  exact agree_set_hi a3 (9 + 3) (by omega) (by simp [ByteArray.size_set!]; omega) (s.bits >>> 24).toUInt8

theorem agree_intoNfa {B1 B2 : StateBuilderMatches} (h : Agree B1.bytes B2.bytes) (w1 : B1.Wf) :
    Agree B1.intoNfa.repr B2.intoNfa.repr := by
  have hp := h.hasPatternIds
  by_cases hp1 : ReprSlice.hasPatternIds B1.bytes = true
  · have hp2 : ReprSlice.hasPatternIds B2.bytes = true := hp ▸ hp1
    have e1 : B1.intoNfa.repr = (LookSet.mk (((B1.bytes.size - 13) / 4).toUInt32)).writeRepr B1.bytes 9 :=
      closeMatchPatternIds_eq _ hp1
    have e2 : B2.intoNfa.repr = (LookSet.mk (((B2.bytes.size - 13) / 4).toUInt32)).writeRepr B2.bytes 9 :=
      closeMatchPatternIds_eq _ hp2
    rw [e1, e2, ← h.1]
    exact agree_writeRepr9 h (by have := (w1.2.2 hp1).1; omega) _
  · have hp1' : ReprSlice.hasPatternIds B1.bytes = false := by simpa using hp1
    have hp2 : ReprSlice.hasPatternIds B2.bytes = false := by rw [← hp]; exact hp1'
    rw [intoNfa_repr_nopid B1 hp1', intoNfa_repr_nopid B2 hp2]
    exact h

/-- What `addNfaStates` adds to `lookNeed`, one NFA state at a time: the look of a look state. -/
def lookStep (nfa : NFA) (s : LookSet) (x : StateID) : LookSet :=
  match nfa.state x with
  | .look k _ => s.insert k
  | _ => s

theorem lookNeed_foldl_anStep (nfa : NFA) : ∀ (l : List StateID) (H : StateBuilderNFA), 9 ≤ H.repr.size →
    9 ≤ (l.foldl (anStep nfa) H).repr.size ∧
      ReprSlice.lookNeed (l.foldl (anStep nfa) H).repr = l.foldl (lookStep nfa) (ReprSlice.lookNeed H.repr) := by
  intro l
  induction l with
  | nil => intro H h; exact ⟨h, rfl⟩
  | cons x xs ih =>
    intro H h
    simp only [List.foldl_cons]
    have h1 := lookNeed_foldl_add [x] H h
    have h2 := size_foldl_add [x] H
    simp only [List.foldl_cons, List.foldl_nil] at h1 h2
    cases hst : nfa.state x with
    | capture nx pid gi sl =>
      have e : anStep nfa H x = H := by simp [anStep, hst]
      rw [e]
      have e2 : lookStep nfa (ReprSlice.lookNeed H.repr) x = ReprSlice.lookNeed H.repr := by simp [lookStep, hst]
      rw [e2]; exact ih H h
    | look k n =>
      have e : anStep nfa H x = (H.addNfaStateId x).setLookNeed (·.insert k) := by simp [anStep, hst]
      rw [e]
      have h9 : 9 ≤ ((H.addNfaStateId x).setLookNeed (·.insert k)).repr.size := by
        rw [size_setLookNeed]; omega
      obtain ⟨a, b⟩ := ih _ h9
      refine ⟨a, ?_⟩
      rw [b, lookNeed_setLookNeed _ _ (by omega), h1]
      simp [lookStep, hst]
    | byteRange t | sparse t | union alts | binaryUnion a b | fail | «match» pid =>
      all_goals
        have e : anStep nfa H x = H.addNfaStateId x := by simp [anStep, hst]
        rw [e]
        obtain ⟨a, b⟩ := ih (H.addNfaStateId x) (by omega)
        refine ⟨a, ?_⟩
        rw [b, h1]
        simp [lookStep, hst]

/-- The state `addNfaStates` makes from two builders equal outside bytes 1 to 8 (finished headers with the same flags,
`lookHave` agreeing on the looks of the NFA) and two sets with the same members: equivalent states. -/
theorem addNfaStates_equiv (nfa : NFA) (hsz : nfa.states.size ≤ StateID.LIMIT) (S2 S2' : SparseSet)
    (hS2 : S2.Wf nfa.states.size) (hS2' : S2'.Wf nfa.states.size)
    (hmem : SparseSet.members S2 = SparseSet.members S2') (B B' : StateBuilderMatches) (lh lh' : LookSet) (fw hc : Bool)
    (hB : MFl B lh fw hc) (hB' : MFl B' lh' fw hc) (hag : Agree B.bytes B'.bytes)
    (hsize : (B.bytes.size - 13) / 4 < 4294967296)
    (hlh : ∀ l, nfa.lookSetAny.contains l = true → lh.contains l = lh'.contains l) :
    State.Equiv nfa (addNfaStates nfa S2 B.intoNfa).toState (addNfaStates nfa S2' B'.intoNfa).toState := by
  have hsize' : (B'.bytes.size - 13) / 4 < 4294967296 := by rw [← hag.1]; exact hsize
  have hcl := StateBuilderMatches.intoNfa_closed_big B hB.1 hsize
  have hcl' := StateBuilderMatches.intoNfa_closed_big B' hB'.1 hsize'
  have hneed : B.intoNfa.lookNeed = LookSet.empty := by
    apply lookSet_empty_of_isEmpty
    have := (intoNfa_hdr B hB.1).2.2.2
    simp only [StateBuilderNFA.lookNeed]
    rw [this]; exact hB.2.1
  have hneed' : B'.intoNfa.lookNeed = LookSet.empty := by
    apply lookSet_empty_of_isEmpty
    have := (intoNfa_hdr B' hB'.1).2.2.2
    simp only [StateBuilderNFA.lookNeed]
    rw [this]; exact hB'.2.1
  obtain ⟨-, sp1, sp2, sp3, sp4, sp5, sp6⟩ := addNfaStates_spec nfa S2 B.intoNfa hsz hS2 hcl.1 hcl.2 hneed
  obtain ⟨-, sq1, sq2, sq3, sq4, sq5, sq6⟩ := addNfaStates_spec nfa S2' B'.intoNfa hsz hS2' hcl'.1 hcl'.2 hneed'
  have iag := agree_intoNfa hag hB.1
  have hdr := intoNfa_hdr B hB.1
  have hdr' := intoNfa_hdr B' hB'.1
  -- the literal `lookNeed`
  have hLN : (addNfaStates nfa S2 B.intoNfa).toState.lookNeed = (addNfaStates nfa S2' B'.intoNfa).toState.lookNeed := by
    have key : ∀ (S : SparseSet) (b : StateBuilderNFA), S.Wf nfa.states.size → 9 ≤ b.repr.size →
        (addNfaStates nfa S b).toState.lookNeed =
          (SparseSet.members S).foldl (lookStep nfa) (ReprSlice.lookNeed b.repr) := by
      intro S b hS h9
      rw [addNfaStates_eq, SparseSet.iter_toList _ _ hS]
      obtain ⟨a, c⟩ := lookNeed_foldl_anStep nfa (SparseSet.members S) b h9
      by_cases he : ((SparseSet.members S).foldl (anStep nfa) b).lookNeed.isEmpty = true
      · simp only [he, ite_true]
        show ReprSlice.lookNeed (((SparseSet.members S).foldl (anStep nfa) b).setLookHave fun _ => LookSet.empty).repr = _
        rw [lookNeed_setLookHave _ _ a]; exact c
      · simp only [he, Bool.false_eq_true, ite_false]; exact c
    rw [key S2 _ hS2 hdr.1, key S2' _ hS2' hdr'.1, hmem]
    have e1 : ReprSlice.lookNeed B.intoNfa.repr = ReprSlice.lookNeed B'.intoNfa.repr := by
      have a := (lookSet_empty_of_isEmpty _ hB.2.1)
      have b := (lookSet_empty_of_isEmpty _ hB'.2.1)
      rw [hdr.2.2.2, hdr'.2.2.2, a, b]
    rw [e1]
  have hfw : ∀ (b : StateBuilderMatches) (X : State), b.Wf → ReprSlice.isFromWord b.bytes = fw →
      X.isFromWord = ReprSlice.isFromWord b.intoNfa.repr → X.isFromWord = fw := by
    intro b X hb h1 h2
    rw [h2]; simp only [ReprSlice.isFromWord, (intoNfa_hdr b hb).2.1]; exact h1
  have hhc : ∀ (b : StateBuilderMatches) (X : State), b.Wf → ReprSlice.isHalfCrlf b.bytes = hc →
      X.isHalfCrlf = ReprSlice.isHalfCrlf b.intoNfa.repr → X.isHalfCrlf = hc := by
    intro b X hb h1 h2
    rw [h2]; simp only [ReprSlice.isHalfCrlf, (intoNfa_hdr b hb).2.1]; exact h1
  refine ⟨?_, ?_, ?_, hLN, fun hne => ?_⟩
  · rw [sp1, sq1, hmem]
  · rw [sp2, sq2]; exact iag.isMatch
  · rw [sp5, sq5]
    show ReprSlice.matchPatternIds B.intoNfa.repr = ReprSlice.matchPatternIds B'.intoNfa.repr
    have hi := iterMatchPatternIds_foldl_add [] B.intoNfa B'.intoNfa.repr hcl.1 iag
    simp only [ReprSlice.matchPatternIds, iag.isMatch]
    simp only [List.foldl_nil] at hi
    rw [hi]
  · have hne' : (addNfaStates nfa S2' B'.intoNfa).toState.lookNeed.isEmpty = false := by rw [← hLN]; exact hne
    refine ⟨?_, ?_, fun l hl => ?_⟩
    · rw [hfw B _ hB.1 hB.2.2.2.1 sp3, hfw B' _ hB'.1 hB'.2.2.2.1 sq3]
    · rw [hhc B _ hB.1 hB.2.2.2.2 sp4, hhc B' _ hB'.1 hB'.2.2.2.2 sq4]
    · have e1 : (addNfaStates nfa S2 B.intoNfa).toState.lookHave = lh := by
        rw [sp6]; simp only [hne, Bool.false_eq_true, ite_false]
        show ReprSlice.lookHave B.intoNfa.repr = lh
        rw [hdr.2.2.1]; exact hB.2.2.1
      have e2 : (addNfaStates nfa S2' B'.intoNfa).toState.lookHave = lh' := by
        rw [sq6]; simp only [hne', Bool.false_eq_true, ite_false]
        show ReprSlice.lookHave B'.intoNfa.repr = lh'
        rw [hdr'.2.2.1]; exact hB'.2.2.1
      rw [e1, e2]; exact hlh l hl

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.addNfaStates_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms addNfaStates_equiv

theorem behindLook_congr (nfa : NFA) (a b : UInt8) (l : Look) (hl : nfa.lookSetAny.contains l = true)
    (hab : nfa.ByteEquiv a b) (hrev : nfa.isReverse = false) :
    (behindLook nfa a).contains l = (behindLook nfa b).contains l := by
  obtain ⟨-, hlf, hcr, hww⟩ := hab
  unfold behindLook
  simp only [hrev, contains_ite_ls', contains_insert_dec, contains_empty]
  have hlf' : l = .startLF → (a == nfa.lookMatcher.getLineTerminator) = (b == nfa.lookMatcher.getLineTerminator) := by
    intro h; subst h; exact hlf (by simp [LookSet.containsAnchorLf, hl])
  have hcr' : l = .startCRLF → (a == '\n'.toUInt8) = (b == '\n'.toUInt8) := by
    intro h; subst h; exact (hcr (by simp [LookSet.containsAnchorCrlf, hl])).2
  have hw' : (l = .wordStartHalfAscii ∨ l = .wordStartHalfUnicode) → RegexSyntax.isWordByte a = RegexSyntax.isWordByte b := by
    intro h; exact hww (by rcases h with rfl | rfl <;> simp [LookSet.containsWord, LookSet.containsWordAscii, LookSet.containsWordUnicode, hl])
  have hlc : l = .startLF → nfa.lookSetAny.containsAnchorLine = true := by
    intro h; subst h; simp [LookSet.containsAnchorLine, hl]
  have hcc : l = .startCRLF → nfa.lookSetAny.containsAnchorCrlf = true := by
    intro h; subst h; simp [LookSet.containsAnchorCrlf, hl]
  have hww' : (l = .wordStartHalfAscii ∨ l = .wordStartHalfUnicode) → nfa.lookSetAny.containsWord = true := by
    intro h; rcases h with rfl | rfl <;> simp [LookSet.containsWord, LookSet.containsWordAscii, LookSet.containsWordUnicode, hl]
  cases l <;> simp at hlf' hcr' hw' hlc hcc hww' ⊢
  · simp [hlc]; rw [Bool.eq_iff_iff] at hlf'; simpa [beq_iff_eq] using hlf'
  · simp [hcc]; rw [Bool.eq_iff_iff] at hcr'; simpa [beq_iff_eq] using hcr'
  · simp [hww', hw']
  · simp [hww', hw']

/-- The builder `tailFinish` hands to `addNfaStates`: the look-behind flags set for a state with NFA states. -/
def finB (nfa : NFA) (u : Alphabet.Unit) (s2 : SparseSet) (B : StateBuilderMatches) : StateBuilderMatches :=
  let B1 := if (!s2.isEmpty && nfa.lookSetAny.containsWord && u.isWordByte) = true then B.setIsFromWord else B
  if (!s2.isEmpty && nfa.lookSetAny.containsAnchorCrlf &&
      ((nfa.isReverse && u.isByte '\n'.toUInt8) || (!nfa.isReverse && u.isByte '\r'.toUInt8))) = true
    then B1.setIsHalfCrlf else B1

theorem tailFinish_eq (nfa : NFA) (u : Alphabet.Unit) (s1 : SparseSet) (B : StateBuilderMatches) (stk : Stack)
    (s2 : SparseSet) :
    tailFinish nfa u s1 B stk s2 = (addNfaStates nfa s2 (finB nfa u s2 B).intoNfa, ⟨s1, s2⟩, stk) := by
  unfold tailFinish finB
  simp only [Id.run, pure, bind]
  cases hE : s2.isEmpty <;> simp [hE]
  split <;> split <;> simp_all

theorem finB_mfl (nfa : NFA) (u : Alphabet.Unit) (s2 : SparseSet) (B : StateBuilderMatches) (lh : LookSet)
    (h : MInv B lh) :
    MFl (finB nfa u s2 B) lh (!s2.isEmpty && nfa.lookSetAny.containsWord && u.isWordByte)
      (!s2.isEmpty && nfa.lookSetAny.containsAnchorCrlf &&
        ((nfa.isReverse && u.isByte '\n'.toUInt8) || (!nfa.isReverse && u.isByte '\r'.toUInt8))) := by
  unfold finB
  cases hc1 : (!s2.isEmpty && nfa.lookSetAny.containsWord && u.isWordByte) <;>
  cases hc2 : (!s2.isEmpty && nfa.lookSetAny.containsAnchorCrlf &&
        ((nfa.isReverse && u.isByte '\n'.toUInt8) || (!nfa.isReverse && u.isByte '\r'.toUInt8))) <;>
  simp only [hc1, hc2, Bool.false_eq_true, ite_false, ite_true]
  · exact h.mfl
  · exact h.setHC
  · exact h.setFW
  · exact h.setBoth

theorem finB_pair (nfa : NFA) (a b : UInt8) (hab : nfa.ByteEquiv a b) (hrev : nfa.isReverse = false)
    (s2 s2' : SparseSet) (hE : s2.isEmpty = s2'.isEmpty) (B B' : StateBuilderMatches) (lh lh' : LookSet)
    (hB : MInv B lh) (hB' : MInv B' lh') (hag : Agree B.bytes B'.bytes) :
    ∃ fw hc, MFl (finB nfa (.u8 a) s2 B) lh fw hc ∧ MFl (finB nfa (.u8 b) s2' B') lh' fw hc ∧
      Agree (finB nfa (.u8 a) s2 B).bytes (finB nfa (.u8 b) s2' B').bytes := by
  obtain ⟨-, -, hcr, hww⟩ := hab
  have e1 : (!s2.isEmpty && nfa.lookSetAny.containsWord && (Alphabet.Unit.u8 a).isWordByte) =
      (!s2'.isEmpty && nfa.lookSetAny.containsWord && (Alphabet.Unit.u8 b).isWordByte) := by
    obtain ⟨-, -, h3⟩ := unit_u8_facts a 0
    obtain ⟨-, -, h3'⟩ := unit_u8_facts b 0
    rw [h3, h3', hE]
    cases hw : nfa.lookSetAny.containsWord
    · simp
    · rw [hww hw]
  have e2 : (!s2.isEmpty && nfa.lookSetAny.containsAnchorCrlf &&
        ((nfa.isReverse && (Alphabet.Unit.u8 a).isByte '\n'.toUInt8) ||
          (!nfa.isReverse && (Alphabet.Unit.u8 a).isByte '\r'.toUInt8))) =
      (!s2'.isEmpty && nfa.lookSetAny.containsAnchorCrlf &&
        ((nfa.isReverse && (Alphabet.Unit.u8 b).isByte '\n'.toUInt8) ||
          (!nfa.isReverse && (Alphabet.Unit.u8 b).isByte '\r'.toUInt8))) := by
    obtain ⟨h1, -, -⟩ := unit_u8_facts a '\r'.toUInt8
    obtain ⟨h1', -, -⟩ := unit_u8_facts b '\r'.toUInt8
    rw [(unit_u8_facts a '\n'.toUInt8).1, (unit_u8_facts b '\n'.toUInt8).1, h1, h1', hE, hrev]
    cases hc : nfa.lookSetAny.containsAnchorCrlf
    · simp
    · rw [(hcr hc).1]; simp
  refine ⟨_, _, finB_mfl nfa (.u8 a) s2 B lh hB, ?_, ?_⟩
  · have := finB_mfl nfa (.u8 b) s2' B' lh' hB'
    rw [← e1, ← e2] at this
    exact this
  · unfold finB
    rw [← e1, ← e2]
    have a0 : 0 < B.bytes.size := by have := hB.1.1; omega
    cases hc1 : (!s2.isEmpty && nfa.lookSetAny.containsWord && (Alphabet.Unit.u8 a).isWordByte) <;>
    cases hc2 : (!s2.isEmpty && nfa.lookSetAny.containsAnchorCrlf &&
        ((nfa.isReverse && (Alphabet.Unit.u8 a).isByte '\n'.toUInt8) ||
          (!nfa.isReverse && (Alphabet.Unit.u8 a).isByte '\r'.toUInt8))) <;>
    simp only [hc1, hc2, Bool.false_eq_true, ite_false, ite_true]
    · exact hag
    · exact agree_set0 hag a0 8
    · exact agree_set0 hag a0 4
    · exact agree_set0 (agree_set0 hag a0 4) (by simp [ByteArray.size_set!]; omega) 8

theorem stepTargets_equiv (nfa : NFA) (a b : UInt8) (hab : nfa.ByteEquiv a b) (q : StateID)
    (hq : q.asUsize < nfa.states.size) : stepTargets nfa (.u8 a) q = stepTargets nfa (.u8 b) q := by
  have h := hab.1 q hq
  unfold stepTargets
  cases hs : nfa.state q with
  | byteRange t =>
    rw [hs] at h
    simp only at h
    have ea : t.matchesUnit (.u8 a) = t.matchesByte a := by
      simp [Nfa.Thompson.Transition.matchesUnit, Alphabet.Unit.asU8]
    have eb : t.matchesUnit (.u8 b) = t.matchesByte b := by
      simp [Nfa.Thompson.Transition.matchesUnit, Alphabet.Unit.asU8]
    simp only [ea, eb, h]
  | sparse sp =>
    rw [hs] at h
    simp only at h
    have ea : sp.matchesUnit (.u8 a) = sp.matchesByte a := rfl
    have eb : sp.matchesUnit (.u8 b) = sp.matchesByte b := rfl
    simp only [ea, eb, h]
  | _ => rfl

theorem isEmpty_of_members (s s' : SparseSet) (h : SparseSet.members s = SparseSet.members s') :
    s.isEmpty = s'.isEmpty := by
  have := congrArg List.length h
  rw [SparseSet.length_members, SparseSet.length_members] at this
  simp [SparseSet.isEmpty, this]

theorem finB_size (nfa : NFA) (u : Alphabet.Unit) (s2 : SparseSet) (B : StateBuilderMatches) :
    (finB nfa u s2 B).bytes.size = B.bytes.size := by
  unfold finB
  split <;> split <;>
    simp [StateBuilderMatches.setIsFromWord, StateBuilderMatches.setIsHalfCrlf, ReprVec.setIsFromWord,
      ReprVec.setIsHalfCrlf, ByteArray.size_set!]

theorem zinv_agree {B1 B2 : StateBuilderMatches} {lh1 lh2 : LookSet} (h1 : ZInv B1 lh1) (h2 : ZInv B2 lh2) :
    Agree B1.bytes B2.bytes := by
  refine ⟨h1.2.1.trans h2.2.1.symm, fun i hi => ?_⟩
  rcases hi with rfl | hi
  · rw [h1.2.2, h2.2.2]
  · have a1 : ¬ i < B1.bytes.size := by have := h1.2.1; omega
    have a2 : ¬ i < B2.bytes.size := by have := h2.2.1; omega
    rw [getElem!_neg B1.bytes i a1, getElem!_neg B2.bytes i a2]

/-- `nextTail` on two equivalent bytes, from sets with the same members, gives equivalent states. -/
theorem nextTail_class (nfa : NFA) (kind : MatchKind) (a b : UInt8) (s1 s1' s2 s2' : SparseSet) (k k' : Stack)
    (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT) (hsum : nfa.LookSummary) (hrev : nfa.reverse = false)
    (hab : nfa.ByteEquiv a b) (hs1 : s1.Wf nfa.states.size) (hs1' : s1'.Wf nfa.states.size)
    (hm1 : SparseSet.members s1 = SparseSet.members s1') (hs2 : s2.Wf nfa.states.size) (hs2' : s2'.Wf nfa.states.size)
    (hm2 : SparseSet.members s2 = SparseSet.members s2') (hk : k.items = #[]) (hk' : k'.items = #[]) :
    State.Equiv nfa (nextTail nfa kind (.u8 a) StateBuilderEmpty.new s1 s2 k).1.toState
      (nextTail nfa kind (.u8 b) StateBuilderEmpty.new s1' s2' k').1.toState := by
  have hrev' : nfa.isReverse = false := hrev
  obtain ⟨lh1, z1⟩ := tailBuilder_zinv nfa (.u8 a)
  obtain ⟨lh2, z2⟩ := tailBuilder_zinv nfa (.u8 b)
  have e1 : lh1 = behindLook nfa a := z1.1.2.2.1.symm.trans (tailBuilder_lookHave nfa a hrev')
  have e2 : lh2 = behindLook nfa b := z2.1.2.2.1.symm.trans (tailBuilder_lookHave nfa b hrev')
  have hlh : ∀ l, nfa.lookSetAny.contains l = true → lh1.contains l = lh2.contains l := by
    intro l hl; rw [e1, e2]; exact behindLook_congr nfa a b l hl hab hrev'
  have hlk : ∀ q l n, nfa.state q = .look l n → lh1.contains l = lh2.contains l :=
    fun q l n hq => hlh l (hsum q l n hq)
  obtain ⟨hw2, hst2, hMI1, hsize1, -⟩ := nextLoop_valid nfa kind (.u8 a) s1 s2 (tailBuilder nfa (.u8 a) StateBuilderEmpty.new)
    lh1 k hwf hsz z1.1 (by have := z1.2.1; omega) hs1 hs2 hk
  have lock := nextLoop_lock nfa kind (.u8 a) (.u8 b) s1 s1' s2 s2' (tailBuilder nfa (.u8 a) StateBuilderEmpty.new)
    (tailBuilder nfa (.u8 b) StateBuilderEmpty.new) lh1 lh2 (fun B B' => Agree B.bytes B'.bytes) k k' hwf hsz (fun q hq => stepTargets_equiv nfa a b hab q hq)
    hlk z1.1 z2.1 (zinv_agree z1 z2) (fun _ _ pid m1 _ h => agree_addMatchPatternId h m1.1.1 pid)
    hs1 hs1' hm1 hs2 hs2' hm2 hk hk'
  rw [nextTail_eq, nextTail_eq, tailFinish_eq, tailFinish_eq]
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8⟩ := lock
  dsimp only at l1 l2 l3 l4 l5 l6 l7 l8 ⊢
  obtain ⟨fw, hc, f1, f2, f3⟩ := finB_pair nfa a b hab hrev' _ _ (isEmpty_of_members _ _ l3) _ _ lh1 lh2 l6 l7 l8
  have hlen : (SparseSet.members s1).length ≤ StateID.LIMIT := by
    rw [SparseSet.length_members]; exact Nat.le_trans hs1.2.2.1 hsz
  have hL : StateID.LIMIT = 2147483647 := by decide
  refine addNfaStates_equiv nfa hsz _ _ l1 l2 l3 _ _ lh1 lh2 fw hc f1 f2 f3 ?_ hlh
  rw [finB_size]
  omega

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.nextTail_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nextTail_class

theorem recomp_equiv (nfa : NFA) (S T : State) (u : Alphabet.Unit) (hsum : nfa.LookSummary) (hS : S.Ok nfa)
    (_hT : T.Ok nfa) (heq : State.Equiv nfa S T) : recomp nfa S u = recomp nfa T u :=
  recomp_congr nfa S T u u hsum hS heq.1 heq.2.2.2.1 heq.2.2.2.2 (Or.inl rfl)

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.recomp_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms recomp_equiv

set_option maxHeartbeats 2000000 in
/-- `next_head` without its size hypotheses: it only needs to know what `nextTail` is given. -/
theorem next_head_gen (nfa : NFA) (kind : MatchKind) (sparses : SparseSets) (stack : Stack) (S : State)
    (u : Alphabet.Unit) (E : StateBuilderEmpty) (Q : StateBuilderNFA × SparseSets × Stack → Prop)
    (T : ∀ s1 s2 stk, (s1, s2, stk) = headOf nfa S u sparses.set1.clear sparses.set2.clear stack →
      Q (nextTail nfa kind u E s1 s2 stk)) :
    Q (next nfa kind sparses stack S u E) := by
  simp only [nextTail, Id.run, pure, bind, nextTail_match_state, nextTail_match_option] at T
  simp (config := {maxSteps := 5000000}) only [next, Id.run, pure, bind]
  repeat' first
    | with_reducible refine T _ _ _ ?_
    | with_reducible refine ite_inv Q _ _ _ (fun _ => ?_) (fun _ => ?_)
  all_goals
    clear T
    simp_all [headOf, lookAfter, SparseSets.clear, closure_swap, forIn_id_yield, Id.run, pure]
    try (repeat' split <;> simp_all)

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.next_head_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms next_head_gen

theorem new_big (n : Nat) (h : ¬ n ≤ StateID.LIMIT) : SparseSet.new n = default := by
  simp [SparseSet.new, SparseSet.resize, h]

theorem insert_default (x : StateID) : (SparseSet.insert default x) = (default, true) := by
  have e : (default : SparseSet) = { len := 0, dense := #[], sparse := #[] } := rfl
  rw [e]
  simp [SparseSet.insert, SparseSet.contains, SparseSet.add, SparseSet.capacity]
  rfl

theorem foldl_insert_default (arr : Array StateID) :
    arr.foldl (fun s x => (s.insert x).1) (default : SparseSet) = default := by
  rw [← Array.foldl_toList]
  generalize arr.toList = l
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.foldl_cons, insert_default]; exact ih

theorem iter_default : (default : SparseSet).iter = #[] := by
  simp [SparseSet.iter, show (default : SparseSet).len = 0 from rfl]

theorem isEmpty_default : (default : SparseSet).isEmpty = true := rfl

theorem clear_default : (default : SparseSet).clear = default := rfl

theorem headOf_default (nfa : NFA) (S : State) (u : Alphabet.Unit) (stack : Stack) :
    headOf nfa S u default default stack = (default, default, stack) := by
  unfold headOf
  simp only [clear_default, foldl_insert_default, iter_default]
  split
  · rfl
  · split
    · rfl
    · simp [clear_default]

theorem next_big (nfa : NFA) (kind : MatchKind) (S : State) (u : Alphabet.Unit) (E : StateBuilderEmpty)
    (hsz : ¬ nfa.states.size ≤ StateID.LIMIT) :
    next nfa kind (SparseSets.new nfa.states.size) {} S u E = nextTail nfa kind u E default default {} := by
  refine next_head_gen nfa kind (SparseSets.new nfa.states.size) {} S u E
    (fun r => r = nextTail nfa kind u E default default {}) ?_
  intro s1 s2 stk h
  simp only [SparseSets.new, new_big _ hsz, clear_default, headOf_default] at h
  obtain ⟨rfl, rfl, rfl⟩ : s1 = default ∧ s2 = default ∧ stk = {} := by
    simpa [Prod.ext_iff] using h
  rfl

theorem setLookHave_final (b : StateBuilderNFA) (hc : b.Closed) (hp : b.prevNfaStateId = StateID.ZERO)
    (h0 : b.repr[0]! = 0) (hn : ReprSlice.lookNeed b.repr = LookSet.empty) :
    ∃ X : StateBuilderNFA, (b.setLookHave fun _ => LookSet.empty) = X ∧ X.Closed ∧ X.prevNfaStateId = StateID.ZERO ∧
      X.repr[0]! = 0 ∧ ReprSlice.lookNeed X.repr = LookSet.empty := by
  have h9 := hc.2.1
  refine ⟨_, rfl, (StateBuilderNFA.setLookHave_closed b _ hc).1, (StateBuilderNFA.setLookHave_closed b _ hc).2.trans hp, ?_, ?_⟩
  · show (ReprVec.setLookHave b.repr (fun _ => LookSet.empty))[0]! = 0
    simp only [ReprVec.setLookHave]
    rw [getElem!_writeRepr_out _ b.repr 1 (by omega) 0 (Or.inl (by omega)), h0]
  · rw [lookNeed_setLookHave b _ h9]; exact hn

theorem nextTail_big (nfa : NFA) (kind : MatchKind) (u : Alphabet.Unit) :
    ∃ X : StateBuilderNFA, (nextTail nfa kind u StateBuilderEmpty.new default default {}).1 = X ∧ X.Closed ∧
      X.prevNfaStateId = StateID.ZERO ∧ X.repr[0]! = 0 ∧ ReprSlice.lookNeed X.repr = LookSet.empty := by
  obtain ⟨lh, z⟩ := tailBuilder_zinv nfa u
  have hl : (nextLoop nfa kind u default (tailBuilder nfa u StateBuilderEmpty.new) {} default) =
      (tailBuilder nfa u StateBuilderEmpty.new, {}, default) := by
    simp [nextLoop, iter_default, Id.run]
    rfl
  rw [nextTail_eq, hl, tailFinish_eq]
  have hf : finB nfa u default (tailBuilder nfa u StateBuilderEmpty.new) = tailBuilder nfa u StateBuilderEmpty.new := by
    simp [finB, isEmpty_default]
  rw [hf]
  have hcl := StateBuilderMatches.intoNfa_closed _ z.1.1 (by have := z.2.1; omega)
  have hdr := intoNfa_hdr _ z.1.1
  have hneed : ReprSlice.lookNeed (tailBuilder nfa u StateBuilderEmpty.new).intoNfa.repr = LookSet.empty := by
    rw [hdr.2.2.2]; exact lookSet_empty_of_isEmpty _ z.1.2.2.2
  have h0 : (tailBuilder nfa u StateBuilderEmpty.new).intoNfa.repr[0]! = 0 := by rw [hdr.2.1]; exact z.2.2
  rw [addNfaStates_eq, iter_default]
  simp only [Array.toList_empty, List.foldl_nil]
  have hE : (tailBuilder nfa u StateBuilderEmpty.new).intoNfa.lookNeed.isEmpty = true := by
    show (ReprSlice.lookNeed _).isEmpty = true
    rw [hneed]; rfl
  simp only [hE, ite_true]
  exact setLookHave_final _ hcl.1 hcl.2 h0 hneed

theorem next_class_big (nfa : NFA) (kind : MatchKind) (S : State) (a b : UInt8)
    (hsz : ¬ nfa.states.size ≤ StateID.LIMIT) :
    State.Equiv nfa (succState nfa kind S (.u8 a)) (succState nfa kind S (.u8 b)) := by
  unfold succState
  rw [next_big nfa kind S _ _ hsz, next_big nfa kind S _ _ hsz]
  obtain ⟨X, hX, c1, p1, z1, n1⟩ := nextTail_big nfa kind (.u8 a)
  obtain ⟨Y, hY, c2, p2, z2, n2⟩ := nextTail_big nfa kind (.u8 b)
  rw [hX, hY]
  have ids : ∀ Z : StateBuilderNFA, Z.Closed → Z.prevNfaStateId = StateID.ZERO → Z.toState.decode.ids = [] := by
    intro Z hc hp
    exact State.decode_ids_addNfaStateIds Z [] hc hp (fun x hx => absurd hx (by simp))
  have im : ∀ Z : StateBuilderNFA, Z.repr[0]! = 0 → Z.toState.isMatch = false := by
    intro Z h; simp [State.isMatch, ReprSlice.isMatch, StateBuilderNFA.toState, h]
  exact (equiv_of_nolook nfa X.toState Y.toState ((ids X c1 p1).trans (ids Y c2 p2).symm) (im X z1) (im Y z2) n1 n2).2

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.next_class_big' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms next_class_big

theorem next_class (nfa : NFA) (kind : MatchKind) (S : State) (a b : UInt8) (hwf : nfa.WF)
    (hsum : nfa.LookSummary) (hrev : nfa.reverse = false) (hS : S.Ok nfa) (hab : nfa.ByteEquiv a b) :
    State.Equiv nfa (succState nfa kind S (.u8 a)) (succState nfa kind S (.u8 b)) := by
  by_cases hsz : nfa.states.size ≤ StateID.LIMIT
  · have hnew := (SparseSet.resize_wf ({ len := 0, dense := #[], sparse := #[] } : SparseSet) nfa.states.size hsz)
    have hN : (SparseSet.new nfa.states.size).Wf nfa.states.size := hnew.1
    have H : ∀ u : Alphabet.Unit, ∃ (s1 s2 : SparseSet) (stk : Stack), s1.Wf nfa.states.size ∧ s2.Wf nfa.states.size ∧
        s2.len = 0 ∧ stk.items = #[] ∧ SparseSet.members s1 = recomp nfa S u ∧
        succState nfa kind S u = (nextTail nfa kind u StateBuilderEmpty.new s1 s2 stk).1.toState := by
      intro u
      exact next_head nfa kind (SparseSets.new nfa.states.size) {} S u StateBuilderEmpty.new
        (fun r => ∃ (s1 s2 : SparseSet) (stk : Stack), s1.Wf nfa.states.size ∧ s2.Wf nfa.states.size ∧
          s2.len = 0 ∧ stk.items = #[] ∧ SparseSet.members s1 = recomp nfa S u ∧
          r.1.toState = (nextTail nfa kind u StateBuilderEmpty.new s1 s2 stk).1.toState)
        hwf hsz hS hN hN rfl (fun s1 s2 stk h1 h2 h3 h4 h5 => ⟨s1, s2, stk, h1, h2, h3, h4, h5, rfl⟩)
    obtain ⟨s1, s2, k, w1, w2, l2, k1, m1, e1⟩ := H (.u8 a)
    obtain ⟨s1', s2', k', w1', w2', l2', k1', m1', e2⟩ := H (.u8 b)
    rw [e1, e2]
    have hr : recomp nfa S (.u8 a) = recomp nfa S (.u8 b) :=
      recomp_congr nfa S S (.u8 a) (.u8 b) hsum hS rfl rfl (fun _ => ⟨rfl, rfl, fun _ _ => rfl⟩)
        (Or.inr ⟨a, b, rfl, rfl, hab⟩)
    have hm2 : SparseSet.members s2 = SparseSet.members s2' := by
      simp [SparseSet.members, l2, l2']
    exact nextTail_class nfa kind a b s1 s1' s2 s2' k k' hwf hsz hsum hrev hab w1 w1' (m1.trans (hr.trans m1'.symm))
      w2 w2' hm2 k1 k1'
  · exact next_class_big nfa kind S a b hsz

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.next_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms next_class

theorem rep_equiv (nfa : NFA) (input : Input) (anch : Bool) (k : Nat) (S T : State) (mat : Option HalfMatch)
    (th : List (StateID × Nat)) (rs : Option Nat) (hsum : nfa.LookSummary) (hrev : nfa.reverse = false)
    (hT : T.Ok nfa) (heq : State.Equiv nfa S T) (hrep : Rep nfa input anch k S mat th rs) :
    Rep nfa input anch k T mat th rs := by
  have hr := recomp_equiv nfa S T (unitAt input.haystack k) hsum hrep.ok hT heq
  exact
    { pos_range := hrep.pos_range
      ok := hT
      ids := by rw [← hr]; exact hrep.ids
      alive := fun h1 h2 => by rw [← heq.1]; exact hrep.alive h1 h2
      threads := hrep.threads
      closed := hrep.closed
      record := hrep.record
      covers := hrep.covers
      look := fun hne l hl => by
        rw [← heq.2.2.2.1] at hne
        obtain ⟨hfw, hhc, hH⟩ := heq.2.2.2.2 hne
        rw [← lookAfter_congr nfa S T _ _ l hl (hH l hl) hfw hhc (Or.inl rfl)]
        exact hrep.look hne l hl
      accounted := hrep.accounted
      prefix_last := fun h1 h2 => by rw [← hr] at h2 ⊢; exact hrep.prefix_last h1 h2
      noprefix := fun h1 h2 => by rw [← hr]; exact hrep.noprefix h1 h2 }

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.rep_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rep_equiv

end Leangrep.RegexAutomata.Util.Determinize

namespace Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexAutomata (StateID PatternID MatchKind)
open Leangrep.RegexSyntax.Hir (LookSet)
open Leangrep.RegexAutomata.Nfa.Thompson (NFA)
open Leangrep.RegexAutomata.Util (SparseSet SparseSets)

/-! ## Definitions for the tasks P20.17c16 to P20.17c23 (P20.17c2, part 3: the tasks that state `Rep`) -/

/-- Inside the haystack, the unit the DFA reads at `k` is the byte there. -/
theorem unitAt_eq (hay : ByteArray) (k : Nat) (hk : k < hay.size) : unitAt hay k = .u8 hay[k]! := by
  simp [unitAt, hk, getElem!_pos]

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.unitAt_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms unitAt_eq

/-- The state `nextTail` makes on the byte `b` from the sets `s1`, `s2` and the stack (`next`'s result is `nextTail`'s on
the sets `headOf` gives: `next_head`). -/
abbrev tailState (nfa : NFA) (kind : MatchKind) (b : UInt8) (s1 s2 : SparseSet) (stack : Stack) : State :=
  (nextTail nfa kind (.u8 b) StateBuilderEmpty.new s1 s2 stack).1.toState

/-- The match the search has recorded after the transition to `S'` at `k`: the new one (`S'` is a match state: the match
is seen one byte late, so it ends at `k`, with the first match pattern of `S'`), else the old one. -/
abbrev matAfter (S' : State) (k : Nat) (mat : Option HalfMatch) : Option HalfMatch :=
  if S'.isMatch then some (HalfMatch.new (S'.matchPattern 0) k) else mat

/-- The start of the recorded match after the transition: the start of the first match thread of the stepped list `th`,
if it has a match state, else the old one. -/
def rsAfter (nfa : NFA) (th : List (StateID × Nat)) (rs : Option Nat) : Option Nat :=
  match th.find? (fun t => nfa.isMatchState t.1) with
  | some t => some t.2
  | none => rs

/-- `next` steps the prefix's loop state: there is an unanchored prefix and the loop state is among the states of `R`
(`recomp`) before the first match state (the step loop stops at that one). -/
def LoopStepped (nfa : NFA) (R : List StateID) : Prop :=
  nfa.startAnchored ≠ nfa.startUnanchored ∧ nfa.prefixState ∈ R.takeWhile (fun q => !nfa.isMatchState q)

/-- What the thread list `th'` of the state `next` makes owes to the list `th` of the state it steps from, at position
`k` with `R = recomp nfa S (unitAt hay k)` (the interface of `next_th_same`, `next_th_grow`, `next_covers` and
`next_record`, as `PikeVM.nexts_spec` gives it for the PikeVM): (`tags`) every new thread has the start of a stepped
thread of `th` (one before the first match state), or `k + 1` when the loop state is stepped (the start closure); (`cover`)
every state reached, without a capture state, from the target of a byte move of a stepped thread has a thread with a start
at most that thread's; (`start`) when the loop state is stepped, every non-capture state the anchored start reaches
at `k + 1` has a thread with a start at most `k + 1`. -/
structure StepOf (nfa : NFA) (input : Input) (k : Nat) (R : List StateID) (th th' : List (StateID × Nat)) : Prop where
  tags : ∀ t ∈ th', (∃ q, (q, t.2) ∈ th.takeWhile (fun t => !nfa.isMatchState t.1)) ∨
    (t.2 = k + 1 ∧ LoopStepped nfa R)
  cover : ∀ t ∈ th.takeWhile (fun t => !nfa.isMatchState t.1), ∀ y x,
    NFA.Step nfa input.haystack input.haystackStart (t.1, k) (y, k + 1) →
    nfa.EpsReach input.haystack input.haystackStart (k + 1) (fun _ => False) y x →
    nfa.isCaptureState x = false → ∃ s', (x, s') ∈ th' ∧ s' ≤ t.2
  start : LoopStepped nfa R → ∀ x,
    nfa.EpsReach input.haystack input.haystackStart (k + 1) (fun _ => False) nfa.startAnchored x →
    nfa.isCaptureState x = false → ∃ s', (x, s') ∈ th' ∧ s' ≤ k + 1

end Leangrep.RegexAutomata.Util.Determinize

/-! ## `behindLook_sound` and `epsStep_agree` (P20.17c15b): the look facts `next` gives, and the DFA's step from a stored state

`behindLook_sound`: a direct proof by cases on the four looks `behindLook` can hold (`hsum` ties the Unicode half-start
look to `containsWordUnicode`, so that `hq` gives an ASCII byte, A-48). `epsStep_agree`: a look state `x` of the state's
ids has its look in `lookNeed` (`State.Ok`) and in `lookSetAny` (`hsum`), `LookOk` says what `lookAfter` holds is what the
matcher says, and `hng` with `lookAfter_mono` says it is what `lookHave` holds. -/

namespace Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexAutomata (StateID PatternID MatchKind)
open Leangrep.RegexSyntax.Hir (LookSet)
open Leangrep.RegexAutomata.Nfa.Thompson (NFA)
open Leangrep.RegexAutomata.Util (SparseSet SparseSets)
open Leangrep.RegexAutomata.Util.Look (LookMatcher)

theorem behindLook_sound (nfa : NFA) (input : Input) (k : Nat) (hsum : nfa.LookSummary) (hrev : nfa.reverse = false)
    (hhs : input.haystackStart ≤ k) (hk : k < input.haystack.size)
    (hq : nfa.lookSetAny.containsWordUnicode = true → input.haystack[k]! < 0x80) :
    ∀ q l n, nfa.state q = .look l n → (behindLook nfa input.haystack[k]!).contains l = true →
      nfa.lookMatcher.matches l input.haystack (k + 1) input.haystackStart = true := by
  intro q l n hq' hb
  have hl := hsum q l n hq'
  have hb0 : input.haystack[k]! = input.haystack[k] := by simp [getElem!_pos, hk]
  have hcu : l = .wordStartHalfUnicode → nfa.lookSetAny.containsWordUnicode = true := by
    intro h; subst h; simp [LookSet.containsWordUnicode, hl]
  have hst : input.haystackStart < k + 1 := by omega
  simp only [behindLook, NFA.isReverse, hrev, contains_ite_ls, contains_insert_dec, contains_empty] at hb
  unfold LookMatcher.«matches»
  rw [hb0] at hb hq
  have hk1 : k + 1 - 1 = k := by omega
  have hne : (k + 1 == input.haystackStart) = false := by simp; omega
  cases l <;> simp_all [LookMatcher.isStartLf, LookMatcher.isStartCrlf, LookMatcher.isStart,
    LookMatcher.isWordStartHalfAscii, LookMatcher.isWordStartHalfUnicode, LookMatcher.getLineTerminator, getElem!_pos]
  · split at hb <;> simp_all
  · rw [before_k1 _ _ _ hhs hk hq]; simp_all

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.behindLook_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms behindLook_sound

theorem u32_ne_zero_iff (x : UInt32) : x ≠ 0 ↔ ∃ j, j < 32 ∧ x.toBitVec.getLsbD j = true := by
  constructor
  · intro h
    refine Classical.byContradiction fun hc => ?_
    apply h
    apply UInt32.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have h1 : x.toBitVec.getLsbD j = false := Bool.eq_false_iff.mpr (fun h => hc ⟨j, hj, h⟩)
    rw [h1]; simp
  · rintro ⟨j, hj, h⟩ h0
    subst h0
    exact absurd h (by simp)

theorem u32_and_ne_zero_iff (x m : UInt32) : x &&& m ≠ 0 ↔ ∃ j, j < 32 ∧ x.toBitVec.getLsbD j = true ∧ m.toBitVec.getLsbD j = true := by
  rw [u32_ne_zero_iff]
  simp [UInt32.toBitVec_and, BitVec.getLsbD_and]

theorem u32_sub_inter (a b c m : UInt32) (hm : ∀ j, j < 32 → ∀ k, k < 32 → m.toBitVec.getLsbD j = true → m.toBitVec.getLsbD k = true → j = k)
    (h : a &&& ~~~b &&& c = 0) (ha : a &&& m ≠ 0) (hc : c &&& m ≠ 0) : b &&& m ≠ 0 := by
  rw [u32_and_ne_zero_iff] at ha hc ⊢
  obtain ⟨j, hj, haj, hmj⟩ := ha
  obtain ⟨k, hk, hck, hmk⟩ := hc
  have := hm j hj k hk hmj hmk
  subst this
  refine ⟨j, hj, ?_, hmj⟩
  refine Classical.byContradiction fun hb => ?_
  have hj' : j < 32 := hj
  have h2 : (a &&& ~~~b &&& c).toBitVec.getLsbD j = true := by
    simp [UInt32.toBitVec_and, haj, hck, hj]
    simpa [BitVec.getLsbD_eq_getElem hj'] using hb
  rw [h] at h2
  simp at h2

theorem contains_subtract_intersect (a b c : LookSet) (l : RegexSyntax.Hir.Look)
    (h : ((a.subtract b).intersect c).isEmpty = true) :
    a.contains l = true → c.contains l = true → b.contains l = true := by
  simp only [LookSet.subtract, LookSet.intersect, LookSet.isEmpty, LookSet.contains] at *
  simp only [beq_iff_eq] at h
  have := u32_sub_inter a.bits b.bits c.bits l.asRepr (by cases l <;> decide) h
  simpa using this

theorem isEmpty_false_of_contains (s : LookSet) (l : RegexSyntax.Hir.Look) (h : s.contains l = true) :
    s.isEmpty = false := by
  simp only [LookSet.isEmpty, LookSet.contains] at *
  cases hb : s.bits == 0
  · rfl
  · simp only [beq_iff_eq] at hb
    simp [hb] at h

theorem epsStep_agree (nfa : NFA) (input : Input) (k : Nat) (S : State) (x y : StateID)
    (hS : S.Ok nfa) (hsz : nfa.states.size ≤ StateID.LIMIT) (hsum : nfa.LookSummary) (hlook : LookOk nfa input k S)
    (hx : x ∈ S.decode.ids)
    (hng : ((lookAfter nfa S (unitAt input.haystack k)).subtract S.lookHave |>.intersect S.lookNeed).isEmpty = true) :
    nfa.EpsStepL S.lookHave x y ↔ nfa.EpsStep input.haystack input.haystackStart k x y := by
  have key : ∀ l n, nfa.state x = .look l n →
      (S.lookHave.contains l = true ↔ nfa.lookMatcher.matches l input.haystack k input.haystackStart = true) := by
    intro l n hst
    obtain ⟨b, ids, hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ := hS
    have hdec : S.decode.ids = ids := by
      have := State.decode_ids_addNfaStateIds b ids hb1 hb2 (fun x hx => Nat.lt_of_lt_of_le (hb3 x hx) hsz)
      rw [← hb6] at this
      exact this
    rw [hdec] at hx
    have hN : S.lookNeed.contains l = true := (hb7 l).mpr ⟨x, hx, n, hst⟩
    have hl := hsum x l n hst
    have hL := hlook (isEmpty_false_of_contains _ l hN) l hl
    rw [← hL]
    exact ⟨lookAfter_mono nfa S _ l, fun h => contains_subtract_intersect _ _ _ l hng h hN⟩
  rw [NFA.epsStep_iff]
  unfold NFA.EpsStepL
  cases hst : nfa.state x with
  | look l next => simp only [key l next hst]
  | _ => rfl

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.epsStep_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms epsStep_agree

end Leangrep.RegexAutomata.Util.Determinize

namespace Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexAutomata (StateID PatternID MatchKind)
open Leangrep.RegexSyntax.Hir (LookSet)
open Leangrep.RegexAutomata.Nfa.Thompson (NFA)
open Leangrep.RegexAutomata.Util (SparseSet SparseSets)

open Leangrep.RegexAutomata.Nfa.Thompson in
/-- The scan of `SparseTransitions.matchesByte`, on a sorted list of transitions with ranges: it finds a result iff some
transition's range holds the byte. -/
theorem matchesByte_scan (b : UInt8) : ∀ (l : List Transition),
    l.Pairwise (fun a c => a.end < c.start) → (∀ t ∈ l, t.start ≤ t.end) → ∀ m,
    (forIn (m := Id) l (none, ()) (fun (t : Transition) (_ : Option (Option StateID) × Unit) =>
      (if t.start > b then pure (ForInStep.done (some none, ()))
        else if t.matchesByte b = true then pure (ForInStep.done (some (some t.next), ()))
        else pure (ForInStep.yield (none, ())) : Id (ForInStep (Option (Option StateID) × Unit))))).1 = some (some m) ↔
      ∃ t ∈ l, (t.start ≤ b ∧ b ≤ t.end) ∧ t.next = m := by
  intro l
  induction l with
  | nil => intro _ _ m; simp
  | cons a l ih =>
    intro hp hle m
    rw [List.pairwise_cons] at hp
    have hmb : a.matchesByte b = true ↔ a.start ≤ b ∧ b ≤ a.end := by
      simp [Transition.matchesByte]
    have hale := hle a (List.mem_cons_self ..)
    have hrest : ∀ t ∈ l, a.end < t.start := hp.1
    have hno : ∀ t ∈ l, a.start ≤ b ∧ b ≤ a.end → ¬ (t.start ≤ b ∧ b ≤ t.end) := by
      intro t ht h1 h2
      have := hrest t ht
      simp only [UInt8.lt_iff_toNat_lt, UInt8.le_iff_toNat_le] at *
      omega
    by_cases h1 : a.start > b
    · simp only [List.forIn_cons, h1, ↓reduceIte, pure_bind]
      show (some none : Option (Option StateID)) = some (some m) ↔ _
      simp only [Option.some.injEq, reduceCtorEq, false_iff]
      rintro ⟨t, ht, hr, _⟩
      rcases List.mem_cons.mp ht with rfl | ht
      · simp only [GT.gt, UInt8.lt_iff_toNat_lt, UInt8.le_iff_toNat_le] at *; omega
      · have := hrest t ht
        simp only [GT.gt, UInt8.lt_iff_toNat_lt, UInt8.le_iff_toNat_le] at *; omega
    · by_cases h2 : a.matchesByte b = true
      · have h2' := hmb.mp h2
        simp only [List.forIn_cons, h1, h2, ↓reduceIte, pure_bind]
        show (some (some a.next) : Option (Option StateID)) = some (some m) ↔ _
        simp only [Option.some.injEq]
        constructor
        · intro h; exact ⟨a, List.mem_cons_self .., h2', h⟩
        · rintro ⟨t, ht, hr, e⟩
          rcases List.mem_cons.mp ht with rfl | ht
          · exact e
          · exact absurd hr (hno t ht h2')
      · have hf : a.matchesByte b = false := by simpa using h2
        simp only [List.forIn_cons, h1, hf, Bool.false_eq_true, ↓reduceIte, pure_bind]
        rw [ih hp.2 (fun t ht => hle t (List.mem_cons_of_mem _ ht)) m]
        constructor
        · rintro ⟨t, ht, h⟩; exact ⟨t, List.mem_cons_of_mem _ ht, h⟩
        · rintro ⟨t, ht, hr, e⟩
          rcases List.mem_cons.mp ht with rfl | ht
          · exact absurd (hmb.mpr hr) h2
          · exact ⟨t, ht, hr, e⟩

open Leangrep.RegexAutomata.Nfa.Thompson in
/-- `SparseTransitions.matchesByte` on sorted transitions with ranges: it gives `n` iff a transition whose range holds the
byte has target `n`. -/
theorem matchesByte_spec (s : SparseTransitions) (b : UInt8)
    (hsort : s.transitions.toList.Pairwise (fun a c => a.end < c.start))
    (hle : ∀ t ∈ s.transitions.toList, t.start ≤ t.end) (n : StateID) :
    s.matchesByte b = some n ↔ ∃ t ∈ s.transitions.toList, (t.start ≤ b ∧ b ≤ t.end) ∧ t.next = n := by
  unfold SparseTransitions.matchesByte
  simp only [Id.run_bind]
  rw [← Array.forIn_toList]
  simp only [Id.run]
  rw [← matchesByte_scan b _ hsort hle n]
  generalize forIn (m := Id) s.transitions.toList (none, ()) _ = r
  obtain ⟨r1, r2⟩ := r
  cases r1 with
  | none => simp
  | some m =>
    cases m with
    | none => simp
    | some v =>
      show some v = some n ↔ _
      simp

open Leangrep.RegexAutomata.Nfa.Thompson Leangrep.RegexSyntax.Hir in
theorem stepTargets_iff (nfa : NFA) (hay : ByteArray) (hs k : Nat) (b : UInt8) (q y : StateID) (hwf : nfa.WF)
    (hk : k < hay.size) (hb : hay[k]! = b) :
    y ∈ stepTargets nfa (.u8 b) q ↔ NFA.Step nfa hay hs (q, k) (y, k + 1) := by
  have hbk : BytesAt hay k [b] ↔ True := by
    rw [bytesAt_single_iff]
    simp [hk, ← hb, getElem!_pos]
  constructor
  · intro h
    cases hst : nfa.state q with
    | byteRange t =>
      simp only [stepTargets, hst] at h
      by_cases hm : t.matchesUnit (.u8 b) = true
      · simp only [hm, ↓reduceIte, List.mem_singleton] at h
        subst h
        have hm' : t.start ≤ b ∧ b ≤ t.end := by
          simpa [Transition.matchesUnit, Transition.matchesByte, Alphabet.Unit.asU8] using hm
        exact NFA.Step.byteRange q t k b hst (hbk.mpr trivial) hm'
      · simp [hm] at h
    | sparse sp =>
      simp only [stepTargets, hst] at h
      obtain ⟨hsort, hle⟩ := hwf.sparse_sorted q sp hst
      have h' : sp.matchesByte b = some y := by
        simpa [SparseTransitions.matchesUnit, Alphabet.Unit.asU8] using h
      obtain ⟨t, ht, hr, e⟩ := (matchesByte_spec sp b hsort hle y).mp h'
      subst e
      exact NFA.Step.sparse q sp t k b hst ht (hbk.mpr trivial) hr
    | _ => simp [stepTargets, hst] at h
  · intro h
    rcases NFA.Step.succ_cases h with ⟨tr, b', hst, hb', hr, rfl⟩ | ⟨sp, tr, b', hst, ht, hb', hr, rfl⟩
    · rw [bytesAt_single_iff] at hb'
      have : b' = b := by simp [hk, ← hb, getElem!_pos] at hb' ⊢; exact hb'.symm
      subst this
      simp [stepTargets, hst, Transition.matchesUnit, Transition.matchesByte, Alphabet.Unit.asU8, hr.1, hr.2]
    · rw [bytesAt_single_iff] at hb'
      have : b' = b := by simp [hk, ← hb, getElem!_pos] at hb' ⊢; exact hb'.symm
      subst this
      obtain ⟨hsort, hle⟩ := hwf.sparse_sorted q sp hst
      simp only [stepTargets, hst]
      have := (matchesByte_spec sp b' hsort hle tr.next).mpr ⟨tr, ht, hr, rfl⟩
      simp [SparseTransitions.matchesUnit, Alphabet.Unit.asU8, this]

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.stepTargets_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms stepTargets_iff
end Leangrep.RegexAutomata.Util.Determinize
namespace Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexAutomata (StateID PatternID MatchKind)
open Leangrep.RegexSyntax.Hir (LookSet)
open Leangrep.RegexAutomata.Nfa.Thompson (NFA)
open Leangrep.RegexAutomata.Util (SparseSet SparseSets)

/-! ## P20.17c17: `next_stage1` (session 374) -/

/-- The start of the thread of `th` that holds `q`; `k + 1` for a state no thread holds (the prefix's loop state). -/
def tagOf (th : List (StateID × Nat)) (k : Nat) (q : StateID) : Nat :=
  ((th.find? (fun t => t.1 == q)).map (·.2)).getD (k + 1)

theorem tagOf_of_mem (th : List (StateID × Nat)) (k : Nat) (hnd : (th.map (·.1)).Nodup) (q : StateID) (s : Nat)
    (h : (q, s) ∈ th) : tagOf th k q = s := by
  induction th with
  | nil => cases h
  | cons x xs ih =>
    have hnd' := List.nodup_cons.mp hnd
    unfold tagOf
    simp only [List.find?_cons]
    by_cases hx : x.1 == q
    · have hxq : x.1 = q := (stateID_beq_iff _ _).mp hx
      rcases List.mem_cons.mp h with he | h
      · subst he; simp [hx]
      · exfalso
        apply hnd'.1
        show x.1 ∈ xs.map (·.1)
        rw [hxq]
        exact List.mem_map.mpr ⟨(q, s), h, rfl⟩
    · have hx' : (x.1 == q) = false := by simpa using hx
      rcases List.mem_cons.mp h with he | h
      · subst he; exact absurd (by simp [stateID_beq_iff]) hx
      · simp only [hx']
        exact ih hnd'.2 h

theorem tagOf_of_not_mem (th : List (StateID × Nat)) (k : Nat) (q : StateID) (h : q ∉ th.map (·.1)) :
    tagOf th k q = k + 1 := by
  unfold tagOf
  have : th.find? (fun t => t.1 == q) = none := by
    rw [List.find?_eq_none]
    intro x hx hq
    exact h (List.mem_map.mpr ⟨x, hx, (stateID_beq_iff _ _).mp hq⟩)
  simp [this]

/-- `takeWhile` commutes with `filter` when what `filter` drops never stops `takeWhile`. -/
theorem takeWhile_filter_comm {α : Type} (p F : α → Bool) (hpF : ∀ x, p x = false → F x = true) :
    ∀ l : List α, (l.filter F).takeWhile p = (l.takeWhile p).filter F := by
  intro l
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases hF : F x = true
    · by_cases hp : p x = true
      · simp [hF, hp, ih]
      · have hp' : p x = false := by simpa using hp
        simp [hF, hp']
    · have hF' : F x = false := by simpa using hF
      have hp : p x = true := by
        cases hpx : p x
        · have := hpF x hpx; simp_all
        · rfl
      simp [hF', hp, ih]

/-- A state with a byte target is a byte range or sparse state: no capture state, and, when the NFA has an unanchored
prefix, a state `F` keeps (neither a prefix state nor a capture state) or the prefix's loop state. -/
theorem stepTargets_cls (nfa : NFA) (u : Alphabet.Unit) (q y : StateID) (hpre : nfa.PrefixShape)
    (h : y ∈ stepTargets nfa u q) :
    nfa.isCaptureState q = false ∧
      ((!nfa.isPrefixState q && !nfa.isCaptureState q) = true ∨
        (q = nfa.prefixState ∧ nfa.startAnchored ≠ nfa.startUnanchored)) := by
  have hnc : nfa.isCaptureState q = false := by
    unfold stepTargets at h
    unfold NFA.isCaptureState
    split at h <;> simp_all
  refine ⟨hnc, ?_⟩
  by_cases hne : nfa.startAnchored = nfa.startUnanchored
  · left
    have hb : (nfa.startAnchored != nfa.startUnanchored) = false := by
      have : (nfa.startAnchored == nfa.startUnanchored) = true := (stateID_beq_iff _ _).mpr hne
      simp [bne, this]
    have : nfa.isPrefixState q = false := by simp [NFA.isPrefixState, hb]
    simp [this, hnc]
  · by_cases hp : nfa.isPrefixState q = true
    · right
      refine ⟨?_, hne⟩
      have hp' := hp
      simp only [NFA.isPrefixState, bne, Bool.not_eq_true', Bool.and_eq_true, Bool.or_eq_true,
        stateID_beq_iff] at hp'
      rcases hp'.2 with rfl | e
      · exfalso
        have := (hpre hne).1
        unfold stepTargets at h
        rw [this] at h
        simp at h
      · exact e
    · left
      have : nfa.isPrefixState q = false := by simpa using hp
      simp [this, hnc]


/-- With an unanchored prefix, the loop state is a prefix state. -/
theorem isPrefixState_prefixState (nfa : NFA) (hne : nfa.startAnchored ≠ nfa.startUnanchored) :
    nfa.isPrefixState nfa.prefixState = true := by
  have hb : (nfa.startAnchored != nfa.startUnanchored) = true := by
    simp only [bne, Bool.not_eq_true', stateID_beq_false_iff]
    exact hne
  have hq : (nfa.prefixState == nfa.prefixState) = true := (stateID_beq_iff _ _).mpr rfl
  simp [NFA.isPrefixState, hb, hq]

/-- Nothing comes after the last element of a list without duplicates. -/
theorem last_not_before {α : Type} (R : List α) (a c : α) (hR : R.Nodup) (hl : R.getLast? = some a)
    (h : [a, c].Sublist R) : False := by
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hl
  have hnd := List.nodup_append.mp hR
  have hay : a ∉ ys := fun m => hnd.2.2 a m a (by simp) rfl
  obtain ⟨l1, l2, he, h1, h2⟩ := List.sublist_append_iff.mp h
  rcases l1 with _ | ⟨x1, _ | ⟨x2, l1⟩⟩
  · -- l2 = [a, c] <+ [a]
    have := h2.length_le
    simp at he; subst he; simp at this
  · simp only [List.nil_append, List.cons_append] at he
    have hx1 : x1 = a := by simpa using congrArg List.head? he |>.symm
    subst hx1
    exact hay (h1.subset (by simp))
  · simp only [List.cons_append] at he
    have hx1 : x1 = a := by simpa using congrArg List.head? he |>.symm
    subst hx1
    exact hay (h1.subset (by simp))

theorem tags_sorted (nfa : NFA) (k : Nat) (b : UInt8) (R : List StateID) (th : List (StateID × Nat))
    (hpre : nfa.PrefixShape) (hR : R.Nodup)
    (hids : R.filter (fun q => !nfa.isPrefixState q && !nfa.isCaptureState q) = th.map (·.1))
    (hthr : th.Pairwise (fun a c => a.2 ≤ c.2)) (hle : ∀ t ∈ th, t.2 ≤ k)
    (hlast : nfa.startAnchored ≠ nfa.startUnanchored → nfa.prefixState ∈ R →
      R.getLast? = some nfa.prefixState) :
    ((R.takeWhile (fun q => !nfa.isMatchState q)).flatMap
      (fun q => (stepTargets nfa (.u8 b) q).map (fun r => (r, tagOf th k q)))).Pairwise
        (fun a c => a.2 ≤ c.2) := by
  have hnd : (th.map (·.1)).Nodup := by rw [← hids]; exact hR.filter _
  rw [List.pairwise_flatMap]
  constructor
  · intro a _
    exact List.pairwise_map.mpr (List.pairwise_of_forall (fun _ _ => Nat.le_refl _))
  · rw [List.pairwise_iff_forall_sublist]
    intro a c hsub x hx y hy
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hy
    show tagOf th k a ≤ tagOf th k c
    have hsR : [a, c].Sublist R := hsub.trans (List.takeWhile_sublist _)
    have haR : a ∈ R := hsR.subset (by simp)
    have hcR : c ∈ R := hsR.subset (by simp)
    obtain ⟨-, hca⟩ := stepTargets_cls nfa _ a r hpre hr
    obtain ⟨-, hcc⟩ := stepTargets_cls nfa _ c r' hpre hr'
    -- a state of `th`
    have mem_th : ∀ q, q ∈ R → (!nfa.isPrefixState q && !nfa.isCaptureState q) = true → q ∈ th.map (·.1) := by
      intro q hq hF
      rw [← hids]; exact List.mem_filter.mpr ⟨hq, hF⟩
    have not_th : ∀ q, nfa.isPrefixState q = true → q ∉ th.map (·.1) := by
      intro q hq m
      rw [← hids] at m
      have := (List.mem_filter.mp m).2
      simp [hq] at this
    rcases hca with hFa | ⟨rfl, hne⟩
    · obtain ⟨⟨pa, spa⟩, hpa, hpa1⟩ := List.mem_map.mp (mem_th a haR hFa)
      simp only at hpa1; subst hpa1
      rw [tagOf_of_mem th k hnd _ _ hpa]
      rcases hcc with hFc | ⟨rfl, hne⟩
      · have hs2 : [pa, c].Sublist (th.map (·.1)) := by
          rw [← hids]
          have := hsR.filter (fun q => !nfa.isPrefixState q && !nfa.isCaptureState q)
          simpa [hFa, hFc] using this
        obtain ⟨l', hl', he⟩ := List.sublist_map_iff.mp hs2
        rcases l' with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, l⟩⟩⟩ <;> simp at he
        obtain ⟨he1, he2⟩ := he
        subst he1; subst he2
        have hp1 : (p1.1, p1.2) ∈ th := hl'.subset (by simp)
        have hp2 : (p2.1, p2.2) ∈ th := hl'.subset (by simp)
        rw [tagOf_of_mem th k hnd _ _ hp2]
        have hpw : ∀ {a c : StateID × Nat}, [a, c].Sublist th → a.2 ≤ c.2 := List.pairwise_iff_forall_sublist.mp hthr
        have := @hpw p1 p2 (by simpa using hl')
        have e : p1.2 = spa := by
          have := tagOf_of_mem th k hnd _ _ hp1
          rw [tagOf_of_mem th k hnd _ _ hpa] at this
          exact this.symm
        omega
      · have hpc := isPrefixState_prefixState nfa hne
        rw [tagOf_of_not_mem th k _ (not_th _ hpc)]
        have := hle _ hpa
        simp only at this
        omega
    · exfalso
      exact last_not_before R _ c hR (hlast hne haR) hsR

/-- A match state is neither a prefix state nor a capture state (so `takeWhile` before the first match state commutes
with the filter that drops the prefix and capture states). -/
theorem matchState_F (nfa : NFA) (hpre : nfa.PrefixShape) (q : StateID) (h : nfa.isMatchState q = true) :
    (!nfa.isPrefixState q && !nfa.isCaptureState q) = true := by
  have hq : ∃ p, nfa.state q = .match p := by
    unfold NFA.isMatchState at h
    split at h <;> simp_all
  obtain ⟨p, hp⟩ := hq
  have hnc : nfa.isCaptureState q = false := by simp [NFA.isCaptureState, hp]
  have hnp : nfa.isPrefixState q = false := by
    by_cases hne : nfa.startAnchored = nfa.startUnanchored
    · have hb : (nfa.startAnchored != nfa.startUnanchored) = false := by
        have : (nfa.startAnchored == nfa.startUnanchored) = true := (stateID_beq_iff _ _).mpr hne
        simp [bne, this]
      simp [NFA.isPrefixState, hb]
    · have := hpre hne
      rw [isPrefixState_false_iff nfa q hne]
      constructor
      · rintro rfl; rw [this.1] at hp; cases hp
      · rintro rfl; rw [this.2.1] at hp; cases hp
  simp [hnp, hnc]

open Leangrep.RegexAutomata.Nfa.Thompson in
/-- The loop state reads any byte and goes to the unanchored start: its only target. -/
theorem loop_targets (nfa : NFA) (b : UInt8) (hpre : nfa.PrefixShape) (hne : nfa.startAnchored ≠ nfa.startUnanchored)
    (y : StateID) : y ∈ stepTargets nfa (.u8 b) nfa.prefixState ↔ y = nfa.startUnanchored := by
  have := (hpre hne).2.1
  unfold stepTargets
  rw [this]
  have hm : (Transition.matchesUnit ⟨0, 255, nfa.startUnanchored⟩ (.u8 b)) = true := by
    simp [Transition.matchesUnit, Transition.matchesByte, Alphabet.Unit.asU8]
    rw [UInt8.le_iff_toNat_le]; have := b.toNat_lt; simp; omega
  simp [hm]

theorem next_stage1 (nfa : NFA) (kind : MatchKind) (input : Input) (anch : Bool) (k : Nat) (S : State)
    (mat : Option HalfMatch) (th : List (StateID × Nat)) (rs : Option Nat) (b : UInt8) (s1 s2 : SparseSet)
    (stack : Stack) (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT) (hpre : nfa.PrefixShape)
    (hkind : kind = .leftmostFirst) (hrev : nfa.reverse = false) (hv : input.ValidH) (hk : k < input.end)
    (hb : input.haystack[k]! = b) (hs1 : s1.Wf nfa.states.size) (hs2 : s2.Wf nfa.states.size) (hs2e : s2.len = 0)
    (hstack : stack.items = #[]) (hmem : SparseSet.members s1 = recomp nfa S (unitAt input.haystack k))
    (hrep : Rep nfa input anch k S mat th rs) :
    ∃ Wt : List (StateID × Nat),
      Wt.map (·.1) = SparseSet.members (nextTail nfa kind (.u8 b) StateBuilderEmpty.new s1 s2 stack).2.1.set2 ∧
      Wt.Pairwise (fun a c => a.2 ≤ c.2) ∧
      (∀ t ∈ Wt,
        (∃ q y, (q, t.2) ∈ th.takeWhile (fun t => !nfa.isMatchState t.1) ∧
          NFA.Step nfa input.haystack input.haystackStart (q, k) (y, k + 1) ∧
          nfa.EpsReachL (behindLook nfa b) (fun _ => False) y t.1) ∨
        (t.2 = k + 1 ∧ LoopStepped nfa (recomp nfa S (unitAt input.haystack k)) ∧
          nfa.EpsReachL (behindLook nfa b) (fun _ => False) nfa.startUnanchored t.1)) ∧
      (∀ t ∈ th.takeWhile (fun t => !nfa.isMatchState t.1), ∀ y,
        NFA.Step nfa input.haystack input.haystackStart (t.1, k) (y, k + 1) →
        ∀ x, nfa.EpsReachL (behindLook nfa b) (fun _ => False) y x → ∃ τ, (x, τ) ∈ Wt ∧ τ ≤ t.2) ∧
      (LoopStepped nfa (recomp nfa S (unitAt input.haystack k)) →
        ∀ x, nfa.EpsReachL (behindLook nfa b) (fun _ => False) nfa.startUnanchored x →
          ∃ τ, (x, τ) ∈ Wt ∧ τ ≤ k + 1) := by
  obtain ⟨hnd, -, -, -⟩ := recomp_blocks nfa S (unitAt input.haystack k) hwf hsz hrep.ok
  have hblk := nextTail_blocks nfa kind b s1 s2 stack hwf hsz hkind hrev hs1 hs2 hstack
  have hm2 : SparseSet.members s2 = [] := by simp [SparseSet.members, hs2e]
  rw [hmem, hm2] at hblk
  generalize SparseSet.members (nextTail nfa kind (.u8 b) StateBuilderEmpty.new s1 s2 stack).2.1.set2 = W at hblk ⊢
  generalize hR : recomp nfa S (unitAt input.haystack k) = R at hnd hblk hrep ⊢
  have hids := hrep.ids
  rw [hR] at hids
  have hlast := hrep.prefix_last
  rw [hR] at hlast
  have hksz : k < input.haystack.size := Nat.lt_of_lt_of_le hk hv.end_le
  have hle : ∀ t ∈ th, t.2 ≤ k := fun t ht => (hrep.threads.2 t ht).2.1
  have hthd : (th.map (·.1)).Nodup := by rw [← hids]; exact hnd.filter _
  have hsiff := fun q y => stepTargets_iff nfa input.haystack input.haystackStart k b q y hwf hksz hb
  -- the tagged roots
  have hsorted := tags_sorted nfa k b R th hpre hnd hids hrep.threads.1 hle hlast
  have hrtmap : ((R.takeWhile (fun q => !nfa.isMatchState q)).flatMap
      (fun q => (stepTargets nfa (.u8 b) q).map (fun r => (r, tagOf th k q)))).map (·.1) =
      (R.takeWhile (fun q => !nfa.isMatchState q)).flatMap (stepTargets nfa (.u8 b)) := by
    rw [List.map_flatMap]
    congr 1
    funext q
    simp [Function.comp_def]
  generalize hrt : (R.takeWhile (fun q => !nfa.isMatchState q)).flatMap
      (fun q => (stepTargets nfa (.u8 b) q).map (fun r => (r, tagOf th k q))) = rt at hsorted hrtmap
  rw [← hrtmap] at hblk
  obtain ⟨Wt, h1, h2, h3, -, h5⟩ := blocks_tag nfa (behindLook nfa b) rt W hsorted hblk
  have hrtmem : ∀ q y, q ∈ R.takeWhile (fun q => !nfa.isMatchState q) → y ∈ stepTargets nfa (.u8 b) q →
      (y, tagOf th k q) ∈ rt := by
    intro q y hq hy
    rw [← hrt]
    exact List.mem_flatMap.mpr ⟨q, hq, List.mem_map.mpr ⟨y, hy, rfl⟩⟩
  -- the stepped threads
  have hT : (th.takeWhile (fun t => !nfa.isMatchState t.1)).map (·.1) =
      (R.takeWhile (fun q => !nfa.isMatchState q)).filter (fun q => !nfa.isPrefixState q && !nfa.isCaptureState q) := by
    have := List.takeWhile_map (f := fun t : StateID × Nat => t.1) (p := fun q => !nfa.isMatchState q) (l := th)
    rw [← hids] at this
    rw [takeWhile_filter_comm _ _ (fun x hx => matchState_F nfa hpre x (by simpa using hx))] at this
    exact this.symm
  have hstep : ∀ q s, (q, s) ∈ th.takeWhile (fun t => !nfa.isMatchState t.1) →
      q ∈ R.takeWhile (fun q => !nfa.isMatchState q) ∧ tagOf th k q = s := by
    intro q s hs
    have hm : q ∈ (th.takeWhile (fun t => !nfa.isMatchState t.1)).map (·.1) := List.mem_map.mpr ⟨(q, s), hs, rfl⟩
    rw [hT] at hm
    exact ⟨(List.mem_filter.mp hm).1, tagOf_of_mem th k hthd q s ((List.takeWhile_sublist _).subset hs)⟩
  have hloopTag : ∀ hne : nfa.startAnchored ≠ nfa.startUnanchored, tagOf th k nfa.prefixState = k + 1 := by
    intro hne
    apply tagOf_of_not_mem
    intro m
    rw [← hids] at m
    have := (List.mem_filter.mp m).2
    simp [isPrefixState_prefixState nfa hne] at this
  refine ⟨Wt, h1, h2, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨r, hr, hre⟩ := h3 t ht
    rw [← hrt] at hr
    obtain ⟨q, hq, hm⟩ := List.mem_flatMap.mp hr
    obtain ⟨r', hr', e⟩ := List.mem_map.mp hm
    have e1 : r' = r := congrArg Prod.fst e
    have e2 : tagOf th k q = t.2 := congrArg Prod.snd e
    subst e1
    obtain ⟨-, hca⟩ := stepTargets_cls nfa _ q r' hpre hr'
    rcases hca with hF | ⟨rfl, hne⟩
    · left
      have hm : q ∈ (th.takeWhile (fun t => !nfa.isMatchState t.1)).map (·.1) := by
        rw [hT]; exact List.mem_filter.mpr ⟨hq, hF⟩
      obtain ⟨⟨q', s⟩, hs, hq'⟩ := List.mem_map.mp hm
      have hq'' : q' = q := hq'
      rw [hq''] at hs
      have := (hstep _ _ hs).2
      refine ⟨q, r', ?_, (hsiff q r').mp hr', hre⟩
      rw [← e2, this]; exact hs
    · right
      have hy := (loop_targets nfa b hpre hne r').mp hr'
      subst hy
      exact ⟨by rw [← e2, hloopTag hne], ⟨hne, hq⟩, hre⟩
  · intro t ht y hst x hx
    obtain ⟨hq, hts⟩ := hstep t.1 t.2 ht
    obtain ⟨τ, hτ, hle'⟩ := h5 (y, tagOf th k t.1) (hrtmem t.1 y hq ((hsiff t.1 y).mpr hst)) x hx
    exact ⟨τ, hτ, hts ▸ hle'⟩
  · rintro ⟨hne, hq⟩ x hx
    have hy := (loop_targets nfa b hpre hne nfa.startUnanchored).mpr rfl
    obtain ⟨τ, hτ, hle'⟩ := h5 _ (hrtmem _ _ hq hy) x hx
    exact ⟨τ, hτ, by rw [hloopTag hne] at hle'; exact hle'⟩

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.next_stage1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms next_stage1

end Leangrep.RegexAutomata.Util.Determinize

namespace Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexAutomata (StateID PatternID MatchKind)
open Leangrep.RegexSyntax.Hir (LookSet)
open Leangrep.RegexAutomata.Nfa.Thompson (NFA)
open Leangrep.RegexAutomata.Util (SparseSet SparseSets)

/-! ## P20.17c18: `next_th_same` (session 375) -/

/-- Without a look state, a look set changes nothing in an epsilon step. -/
theorem epsStepL_nolook (nfa : NFA) (hay : ByteArray) (hs pos : Nat) (lh : LookSet) (x y : StateID)
    (hx : ∀ l n, nfa.state x ≠ .look l n) :
    nfa.EpsStepL lh x y ↔ nfa.EpsStep hay hs pos x y := by
  rw [NFA.epsStep_iff]
  unfold NFA.EpsStepL
  cases hst : nfa.state x with
  | look l next => exact absurd hst (hx l next)
  | _ => exact Iff.rfl

/-- A true-look chain from a member of a set closed under the true steps, on which the two kinds of step agree, is a
chain under the look facts. -/
theorem epsReach_toL (nfa : NFA) (hay : ByteArray) (hs pos : Nat) (lh : LookSet) (S : StateID → Prop)
    (W : List StateID) (hcl : ∀ x ∈ W, ∀ y, nfa.EpsStep hay hs pos x y → y ∈ W)
    (hag : ∀ x ∈ W, ∀ y, nfa.EpsStep hay hs pos x y → nfa.EpsStepL lh x y) {a c : StateID}
    (h : nfa.EpsReach hay hs pos S a c) (ha : a ∈ W) : nfa.EpsReachL lh S a c := by
  induction h with
  | refl a h => exact .refl a h
  | step a b c ha' hab _ ih => exact .step a b c ha' (hag a ha b hab) (ih (hcl a ha b hab))

/-- With one start state there is no prefix state. -/
theorem isPrefixState_of_eq (nfa : NFA) (h : nfa.startAnchored = nfa.startUnanchored) (q : StateID) :
    nfa.isPrefixState q = false := by
  have e : (nfa.startUnanchored == nfa.startUnanchored) = true := (stateID_beq_iff _ _).mpr rfl
  simp [NFA.isPrefixState, h, bne, e]

/-- `succ_not_prefix` without the two-starts hypothesis. -/
theorem succ_not_prefix' (nfa : NFA) (a n : StateID) (hpre : nfa.PrefixShape) (ha : a.asUsize < nfa.states.size)
    (hnp : nfa.isPrefixState a = false) (hn : n ∈ (nfa.state a).succs) : nfa.isPrefixState n = false := by
  by_cases hne : nfa.startAnchored = nfa.startUnanchored
  · exact isPrefixState_of_eq nfa hne n
  · exact succ_not_prefix nfa a n hpre hne ha hnp hn

/-- `prefix_avoid` without the two-starts hypothesis. -/
theorem prefix_avoid' (nfa : NFA) (lh : LookSet) (S : StateID → Prop) (a x : StateID) (hwf : nfa.WF)
    (hpre : nfa.PrefixShape) (ha : a.asUsize < nfa.states.size) (hnp : nfa.isPrefixState a = false)
    (h : nfa.EpsReachL lh S a x) : nfa.isPrefixState x = false := by
  by_cases hne : nfa.startAnchored = nfa.startUnanchored
  · exact isPrefixState_of_eq nfa hne x
  · exact prefix_avoid nfa lh S a x hwf hpre hne ha hnp h

/-- What a built state says about its IDs: below the state count, and `lookNeed` holds the looks of its look states. -/
theorem Ok_facts (nfa : NFA) (S : State) (hS : S.Ok nfa) (hsz : nfa.states.size ≤ StateID.LIMIT) :
    (∀ x ∈ S.decode.ids, x.asUsize < nfa.states.size) ∧
    (∀ l, S.lookNeed.contains l = true ↔ ∃ x ∈ S.decode.ids, ∃ n, nfa.state x = .look l n) := by
  obtain ⟨b, ids, hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ := hS
  have hdec : S.decode.ids = ids := by
    have := State.decode_ids_addNfaStateIds b ids hb1 hb2 (fun x hx => Nat.lt_of_lt_of_le (hb3 x hx) hsz)
    rw [← hb6] at this
    exact this
  rw [hdec]
  exact ⟨hb3, hb7⟩

theorem next_th_same (nfa : NFA) (kind : MatchKind) (input : Input) (anch : Bool) (k : Nat) (S : State)
    (mat : Option HalfMatch) (th : List (StateID × Nat)) (rs : Option Nat) (b : UInt8) (s1 s2 : SparseSet)
    (stack : Stack) (S' : State) (hS' : S' = tailState nfa kind b s1 s2 stack) (hwf : nfa.WF)
    (hsz : nfa.states.size ≤ StateID.LIMIT) (hpre : nfa.PrefixShape) (hsum : nfa.LookSummary)
    (hkind : kind = .leftmostFirst) (hrev : nfa.reverse = false) (hv : input.ValidH) (hk : k < input.end)
    (hb : input.haystack[k]! = b)
    (hq : nfa.lookSetAny.containsWordUnicode = true →
      input.haystack[k]! < 0x80 ∧ (k + 1 < input.haystack.size → input.haystack[k + 1]! < 0x80))
    (hs1 : s1.Wf nfa.states.size) (hs2 : s2.Wf nfa.states.size) (hs2e : s2.len = 0) (hstack : stack.items = #[])
    (hmem : SparseSet.members s1 = recomp nfa S (unitAt input.haystack k))
    (hrep : Rep nfa input anch k S mat th rs)
    (hcase : recomp nfa S' (unitAt input.haystack (k + 1)) = S'.decode.ids ∧
      (S'.lookNeed.isEmpty = true ∨
        ((lookAfter nfa S' (unitAt input.haystack (k + 1))).subtract S'.lookHave |>.intersect S'.lookNeed).isEmpty =
          true)) :
    ∃ th' : List (StateID × Nat),
      (recomp nfa S' (unitAt input.haystack (k + 1))).filter
          (fun q => !nfa.isPrefixState q && !nfa.isCaptureState q) = th'.map (·.1) ∧
        nfa.Threads input (k + 1) th' ∧
        nfa.EpsClosedNC input.haystack input.haystackStart (k + 1) (th'.map (·.1)) ∧
        StepOf nfa input k (recomp nfa S (unitAt input.haystack k)) th th' := by
  subst hb
  have hksz : k < input.haystack.size := Nat.lt_of_lt_of_le hk hv.end_le
  have hhs : input.haystackStart ≤ k := Nat.le_trans hv.hs_le hrep.pos_range.1
  obtain ⟨-, hlt, -, -⟩ := recomp_blocks nfa S (unitAt input.haystack k) hwf hsz hrep.ok
  obtain ⟨Wt, h1, h2, h3, h4, h5⟩ := next_stage1 nfa kind input anch k S mat th rs input.haystack[k]! s1 s2 stack hwf hsz
    hpre hkind hrev hv hk rfl hs1 hs2 hs2e hstack hmem hrep
  obtain ⟨hOk, -, -, -, hids', -, -⟩ := nextTail_state nfa kind (.u8 input.haystack[k]!) s1 s2 stack hwf hsz hkind
    hs1 hs2 hstack
  have hOk' : S'.Ok nfa := by rw [hS']; exact hOk
  have hflags := nextTail_flags nfa kind input.haystack[k]! hrev s1 s2 stack
  have hflags' : S'.lookNeed.isEmpty = false →
      S'.isFromWord = (nfa.lookSetAny.containsWord && RegexSyntax.isWordByte input.haystack[k]!) ∧
        S'.isHalfCrlf = (nfa.lookSetAny.containsAnchorCrlf && input.haystack[k]! == '\r'.toUInt8) ∧
        S'.lookHave = behindLook nfa input.haystack[k]! := by
    rw [hS']; exact hflags
  have hlook : LookOk nfa input (k + 1) S' := look_step nfa input k S' hsum hrev hhs hksz hq hflags'
  obtain ⟨hidlt, hneed⟩ := Ok_facts nfa S' hOk' hsz
  have hblk := nextTail_blocks nfa kind input.haystack[k]! s1 s2 stack hwf hsz hkind hrev hs1 hs2 hstack
  have hm2 : SparseSet.members s2 = [] := by simp [SparseSet.members, hs2e]
  rw [hmem, hm2] at hblk
  have hWclL := hblk.closed (fun x hx => by simp at hx)
  have hids'' : S'.decode.ids = (SparseSet.members (nextTail nfa kind (.u8 input.haystack[k]!)
      StateBuilderEmpty.new s1 s2 stack).2.1.set2).filter (fun q => nfa.isCaptureState q = false) := by
    rw [hS']; exact hids'
  generalize SparseSet.members (nextTail nfa kind (.u8 input.haystack[k]!) StateBuilderEmpty.new s1 s2 stack).2.1.set2
    = W at h1 hWclL hids''
  have hng : S'.lookNeed.isEmpty = false →
      ((lookAfter nfa S' (unitAt input.haystack (k + 1))).subtract S'.lookHave |>.intersect S'.lookNeed).isEmpty =
        true := by
    intro h
    rcases hcase.2 with h' | h'
    · rw [h] at h'; exact absurd h' (by simp)
    · exact h'
  have hlookb : ∀ q l n, nfa.state q = .look l n → (behindLook nfa input.haystack[k]!).contains l = true →
      nfa.lookMatcher.matches l input.haystack (k + 1) input.haystackStart = true :=
    behindLook_sound nfa input k hsum hrev hhs hksz (fun h => (hq h).1)
  -- on `W` the true steps are the steps under the look facts of the byte
  have hag : ∀ x ∈ W, ∀ y, nfa.EpsStepL (behindLook nfa input.haystack[k]!) x y ↔
      nfa.EpsStep input.haystack input.haystackStart (k + 1) x y := by
    intro x hx y
    by_cases hlk : ∃ l n, nfa.state x = .look l n
    · obtain ⟨l, n, hst⟩ := hlk
      have hcx : nfa.isCaptureState x = false := by simp [NFA.isCaptureState, hst]
      have hxids : x ∈ S'.decode.ids := by
        rw [hids'']; exact List.mem_filter.mpr ⟨hx, by simpa using hcx⟩
      have hN : S'.lookNeed.contains l = true := (hneed l).mpr ⟨x, hxids, n, hst⟩
      have hne : S'.lookNeed.isEmpty = false := isEmpty_false_of_contains _ l hN
      have hlh := (hflags' hne).2.2
      have := epsStep_agree nfa input (k + 1) S' x y hOk' hsz hsum hlook hxids (hng hne)
      rw [hlh] at this
      exact this
    · exact epsStepL_nolook nfa input.haystack input.haystackStart (k + 1) _ x y
        (fun l n h => hlk ⟨l, n, h⟩)
  have hWcl : ∀ x ∈ W, ∀ y, nfa.EpsStep input.haystack input.haystackStart (k + 1) x y → y ∈ W :=
    fun x hx y h => hWclL x hx y ((hag x hx y).mpr h)
  have hF' : ∀ q, (!nfa.isPrefixState q && !nfa.isCaptureState q) = true ↔
      nfa.isPrefixState q = false ∧ nfa.isCaptureState q = false := by
    intro q; simp
  obtain ⟨th', hth'⟩ : ∃ th' : List (StateID × Nat),
      th' = Wt.filter (fun t => !nfa.isPrefixState t.1 && !nfa.isCaptureState t.1) := ⟨_, rfl⟩
  have hmemth : ∀ t, t ∈ th' ↔ t ∈ Wt ∧ nfa.isPrefixState t.1 = false ∧ nfa.isCaptureState t.1 = false := by
    intro t; rw [hth', List.mem_filter, hF']
  have hmapmem : ∀ x, x ∈ th'.map (·.1) ↔ x ∈ W ∧ nfa.isPrefixState x = false ∧ nfa.isCaptureState x = false := by
    intro x
    constructor
    · intro hx
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      obtain ⟨h1', h2', h3'⟩ := (hmemth t).mp ht
      exact ⟨by rw [← h1]; exact List.mem_map.mpr ⟨t, h1', rfl⟩, h2', h3'⟩
    · rintro ⟨hx, h2', h3'⟩
      rw [← h1] at hx
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      exact List.mem_map.mpr ⟨t, (hmemth t).mpr ⟨ht, h2', h3'⟩, rfl⟩
  have hthF : ∀ t ∈ th, t.1.asUsize < nfa.states.size ∧ nfa.isPrefixState t.1 = false := by
    intro t ht
    have : t.1 ∈ (recomp nfa S (unitAt input.haystack k)).filter
        (fun q => !nfa.isPrefixState q && !nfa.isCaptureState q) := by
      rw [hrep.ids]; exact List.mem_map.mpr ⟨t, ht, rfl⟩
    obtain ⟨hm, hf⟩ := List.mem_filter.mp this
    exact ⟨hlt _ hm, ((hF' _).mp hf).1⟩
  refine ⟨th', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the ids
    have hids3 : th'.map (·.1) = W.filter (fun q => !nfa.isPrefixState q && !nfa.isCaptureState q) := by
      rw [hth', ← h1, List.filter_map]; rfl
    rw [hcase.1, hids'', List.filter_filter, hids3]
    apply List.filter_congr
    intro q _
    cases nfa.isPrefixState q <;> cases nfa.isCaptureState q <;> simp
  · -- the threads
    refine ⟨List.Pairwise.sublist (by rw [hth']; exact List.filter_sublist) h2, ?_⟩
    intro t ht
    obtain ⟨htW, hnp, hnc⟩ := (hmemth t).mp ht
    rcases h3 t htW with ⟨q, y, hq', hst, hre⟩ | ⟨ht2, ⟨hne, -⟩, hre⟩
    · obtain ⟨hs0, hs1', hpath⟩ := hrep.threads.2 (q, t.2) ((List.takeWhile_sublist _).subset hq')
      refine ⟨hs0, by omega, ?_⟩
      have hre' := epsReachL_sound nfa input.haystack input.haystackStart (k + 1) _ _ y t.1 hlookb hre
      exact hpath.trans (.step _ (y, k + 1) _ hst hre'.toPath)
    · have hsh := hpre hne
      have hcl := prefix_closure nfa (behindLook nfa input.haystack[k]!) (fun _ => False) nfa.startUnanchored
        nfa.startAnchored nfa.prefixState t.1 hsh.1
        (by simp [hsh.2.1, Leangrep.RegexAutomata.Nfa.Thompson.State.isEpsilon]) hre
      have hpos := hrep.pos_range
      refine ⟨by omega, by omega, ?_⟩
      rcases hcl with h | h | h
      · exfalso
        have := ((isPrefixState_false_iff nfa t.1 hne).mp hnp).1
        exact this h
      · exfalso
        have := ((isPrefixState_false_iff nfa t.1 hne).mp hnp).2
        exact this h
      · have hre' := epsReachL_sound nfa input.haystack input.haystackStart (k + 1) _ _ _ t.1 hlookb h
        rw [ht2]
        exact hre'.toPath
  · -- closed up to captures
    have hNc : ∀ x y, nfa.NcStep input.haystack input.haystackStart (k + 1) x y → x ∈ W →
        x.asUsize < nfa.states.size → nfa.isPrefixState x = false →
        y ∈ W ∧ nfa.isCaptureState y = false ∧ nfa.isPrefixState y = false := by
      intro x y h
      induction h with
      | direct x y hst hy =>
        intro hx hlt' hnp
        have hy' := step_mem_succs nfa _ _ x y (k + 1) (k + 1) hst
        exact ⟨hWcl x hx y hst, hy, succ_not_prefix' nfa x y hpre hlt' hnp hy'⟩
      | viaCap x c y hst hc t ih =>
        intro hx hlt' hnp
        have hc' := step_mem_succs nfa _ _ x c (k + 1) (k + 1) hst
        exact ih (hWcl x hx c hst) (hwf.succs_lt x hlt' c hc') (succ_not_prefix' nfa x c hpre hlt' hnp hc')
    intro x hx y hxy
    obtain ⟨hxW, hxp, hxc⟩ := (hmapmem x).mp hx
    have hxids : x ∈ S'.decode.ids := by
      rw [hids'']; exact List.mem_filter.mpr ⟨hxW, by simpa using hxc⟩
    obtain ⟨hyW, hyc, hyp⟩ := hNc x y hxy hxW (hidlt x hxids) hxp
    exact (hmapmem y).mpr ⟨hyW, hyp, hyc⟩
  · -- tags
    intro t ht
    have htW := ((hmemth t).mp ht).1
    rcases h3 t htW with ⟨q, y, hq', -, -⟩ | ⟨ht2, hls, -⟩
    · exact Or.inl ⟨q, hq'⟩
    · exact Or.inr ⟨ht2, hls⟩
  · -- cover
    intro t ht y x hst hreach hcx
    obtain ⟨τ0, hτ0, -⟩ := h4 t ht y hst y (.refl y (fun h => h))
    have hyW : y ∈ W := by rw [← h1]; exact List.mem_map.mpr ⟨(y, τ0), hτ0, rfl⟩
    have hreL := epsReach_toL nfa input.haystack input.haystackStart (k + 1) (behindLook nfa input.haystack[k]!)
      (fun _ => False) W hWcl (fun x hx y hxy => (hag x hx y).mpr hxy) hreach hyW
    obtain ⟨τ, hτ, hle⟩ := h4 t ht y hst x hreL
    obtain ⟨htlt, htp⟩ := hthF t ((List.takeWhile_sublist _).subset ht)
    have hy' := step_mem_succs nfa _ _ t.1 y k (k + 1) hst
    have hyp := succ_not_prefix' nfa t.1 y hpre htlt htp hy'
    have hxp := prefix_avoid' nfa _ _ y x hwf hpre (hwf.succs_lt t.1 htlt y hy') hyp hreL
    exact ⟨τ, (hmemth _).mpr ⟨hτ, hxp, hcx⟩, hle⟩
  · -- the start closure
    rintro ⟨hne, hq'⟩ x hreach hcx
    have hsh := hpre hne
    have hstep : nfa.EpsStepL (behindLook nfa input.haystack[k]!) nfa.startUnanchored nfa.startAnchored := by
      simp [NFA.EpsStepL, hsh.1]
    obtain ⟨τ0, hτ0, -⟩ := h5 ⟨hne, hq'⟩ nfa.startUnanchored (.refl _ (fun h => h))
    have huW : nfa.startUnanchored ∈ W := by rw [← h1]; exact List.mem_map.mpr ⟨(_, τ0), hτ0, rfl⟩
    have haW : nfa.startAnchored ∈ W := hWclL _ huW _ hstep
    have hreL := epsReach_toL nfa input.haystack input.haystackStart (k + 1) (behindLook nfa input.haystack[k]!)
      (fun _ => False) W hWcl (fun x hx y hxy => (hag x hx y).mpr hxy) hreach haW
    obtain ⟨τ, hτ, hle⟩ := h5 ⟨hne, hq'⟩ x (.step _ _ _ (fun h => h) hstep hreL)
    have hxp := prefix_avoid' nfa _ _ nfa.startAnchored x hwf hpre hwf.anchored_lt
      ((isPrefixState_false_iff nfa _ hne).mpr ⟨hne, hsh.2.2.1⟩) hreL
    exact ⟨τ, (hmemth _).mpr ⟨hτ, hxp, hcx⟩, hle⟩

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.next_th_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms next_th_same

end Leangrep.RegexAutomata.Util.Determinize

namespace Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexAutomata (StateID PatternID MatchKind)
open Leangrep.RegexSyntax.Hir (LookSet)
open Leangrep.RegexAutomata.Nfa.Thompson (NFA)
open Leangrep.RegexAutomata.Util (SparseSet SparseSets)

/-! ## P20.17c19: `next_th_grow` (session 376) -/

/-- A chain under a look set is a chain under a bigger one. -/
theorem epsReachL_mono' {nfa : NFA} {lh lh' : LookSet} (hm : ∀ l, lh.contains l = true → lh'.contains l = true)
    {S : StateID → Prop} {a c : StateID} (h : nfa.EpsReachL lh S a c) : nfa.EpsReachL lh' S a c := by
  induction h with
  | refl a ha => exact .refl a ha
  | step a b c ha hs _ ih => exact .step a b c ha (epsStepL_mono hm hs) ih

/-- Chains join. -/
theorem epsReachL_trans' {nfa : NFA} {lh : LookSet} {S : StateID → Prop} {a b c : StateID}
    (h1 : nfa.EpsReachL lh S a b) (h2 : nfa.EpsReachL lh S b c) : nfa.EpsReachL lh S a c := by
  induction h1 with
  | refl a ha => exact h2
  | step a b' c' ha hs _ ih => exact .step a b' c ha hs (ih h2)

/-- A true chain from a member of a set closed under `EpsStepL` to a non-capture state: its capture states are
passed by `EpsStepL` steps (a capture state is no look state), up to the first non-capture state `z`, which is a member
of the set, reached by an `EpsReachL` chain; the rest of the chain is a true chain from `z`. -/
theorem eps_first_noncap (nfa : NFA) (hay : ByteArray) (hs pos : Nat) (lh : LookSet) (W : List StateID)
    (hcl : ∀ x ∈ W, ∀ y, nfa.EpsStepL lh x y → y ∈ W) {a x : StateID}
    (h : nfa.EpsReach hay hs pos (fun _ => False) a x) (ha : a ∈ W) (hcx : nfa.isCaptureState x = false) :
    ∃ z, z ∈ W ∧ nfa.isCaptureState z = false ∧ nfa.EpsReachL lh (fun _ => False) a z ∧
      nfa.EpsReach hay hs pos (fun _ => False) z x := by
  induction h with
  | refl a h => exact ⟨a, ha, hcx, .refl a h, .refl a h⟩
  | step a b c h1 hab t ih =>
    by_cases hca : nfa.isCaptureState a = false
    · exact ⟨a, ha, hca, .refl a h1, .step a b c h1 hab t⟩
    · have hcap : nfa.isCaptureState a = true := by simpa using hca
      have hnl : ∀ l n, nfa.state a ≠ .look l n := by
        intro l n hst; simp [NFA.isCaptureState, hst] at hcap
      have hL : nfa.EpsStepL lh a b := (epsStepL_nolook nfa hay hs pos lh a b hnl).mpr hab
      obtain ⟨z, hz, hzc, hr, ht⟩ := ih (hcl a ha b hL) hcx
      exact ⟨z, hz, hzc, .step a b z h1 hL hr, ht⟩

theorem next_th_grow (nfa : NFA) (kind : MatchKind) (input : Input) (anch : Bool) (k : Nat) (S : State)
    (mat : Option HalfMatch) (th : List (StateID × Nat)) (rs : Option Nat) (b : UInt8) (s1 s2 : SparseSet)
    (stack : Stack) (S' : State) (hS' : S' = tailState nfa kind b s1 s2 stack) (hwf : nfa.WF)
    (hsz : nfa.states.size ≤ StateID.LIMIT) (hpre : nfa.PrefixShape) (hsum : nfa.LookSummary)
    (hkind : kind = .leftmostFirst) (hrev : nfa.reverse = false) (hv : input.ValidH) (hk : k < input.end)
    (hb : input.haystack[k]! = b)
    (hq : nfa.lookSetAny.containsWordUnicode = true →
      input.haystack[k]! < 0x80 ∧ (k + 1 < input.haystack.size → input.haystack[k + 1]! < 0x80))
    (hs1 : s1.Wf nfa.states.size) (hs2 : s2.Wf nfa.states.size) (hs2e : s2.len = 0) (hstack : stack.items = #[])
    (hmem : SparseSet.members s1 = recomp nfa S (unitAt input.haystack k))
    (hrep : Rep nfa input anch k S mat th rs)
    (hcase : S'.lookNeed.isEmpty = false ∧
      ((lookAfter nfa S' (unitAt input.haystack (k + 1))).subtract S'.lookHave |>.intersect S'.lookNeed).isEmpty =
        false) :
    ∃ th' : List (StateID × Nat),
      (recomp nfa S' (unitAt input.haystack (k + 1))).filter
          (fun q => !nfa.isPrefixState q && !nfa.isCaptureState q) = th'.map (·.1) ∧
        nfa.Threads input (k + 1) th' ∧
        nfa.EpsClosedNC input.haystack input.haystackStart (k + 1) (th'.map (·.1)) ∧
        StepOf nfa input k (recomp nfa S (unitAt input.haystack k)) th th' := by
  subst hb
  have hksz : k < input.haystack.size := Nat.lt_of_lt_of_le hk hv.end_le
  have hhs : input.haystackStart ≤ k := Nat.le_trans hv.hs_le hrep.pos_range.1
  obtain ⟨-, hlt, -, -⟩ := recomp_blocks nfa S (unitAt input.haystack k) hwf hsz hrep.ok
  obtain ⟨Wt, h1, h2, h3, h4, h5⟩ := next_stage1 nfa kind input anch k S mat th rs input.haystack[k]! s1 s2 stack hwf hsz
    hpre hkind hrev hv hk rfl hs1 hs2 hs2e hstack hmem hrep
  obtain ⟨hOk, -, -, -, hids', -, -⟩ := nextTail_state nfa kind (.u8 input.haystack[k]!) s1 s2 stack hwf hsz hkind
    hs1 hs2 hstack
  have hOk' : S'.Ok nfa := by rw [hS']; exact hOk
  have hflags := nextTail_flags nfa kind input.haystack[k]! hrev s1 s2 stack
  have hflags' : S'.lookNeed.isEmpty = false →
      S'.isFromWord = (nfa.lookSetAny.containsWord && RegexSyntax.isWordByte input.haystack[k]!) ∧
        S'.isHalfCrlf = (nfa.lookSetAny.containsAnchorCrlf && input.haystack[k]! == '\r'.toUInt8) ∧
        S'.lookHave = behindLook nfa input.haystack[k]! := by
    rw [hS']; exact hflags
  have hlook : LookOk nfa input (k + 1) S' := look_step nfa input k S' hsum hrev hhs hksz hq hflags'
  obtain ⟨hidlt, -⟩ := Ok_facts nfa S' hOk' hsz
  have hlh : S'.lookHave = behindLook nfa input.haystack[k]! := (hflags' hcase.1).2.2
  obtain ⟨-, hlt2, -, hrb2⟩ := recomp_blocks nfa S' (unitAt input.haystack (k + 1)) hwf hsz hOk'
  have hblk2 : Blocks nfa (lookAfter nfa S' (unitAt input.haystack (k + 1))) S'.decode.ids []
      (recomp nfa S' (unitAt input.haystack (k + 1))) := by
    rcases hrb2 with ⟨-, h | h⟩ | ⟨-, -, h⟩
    · exact absurd (h.symm.trans hcase.1) (by decide)
    · exact absurd (h.symm.trans hcase.2) (by decide)
    · exact h
  have hblk := nextTail_blocks nfa kind input.haystack[k]! s1 s2 stack hwf hsz hkind hrev hs1 hs2 hstack
  have hm2 : SparseSet.members s2 = [] := by simp [SparseSet.members, hs2e]
  rw [hmem, hm2] at hblk
  have hWclL := hblk.closed (fun x hx => by simp at hx)
  have hids'' : S'.decode.ids = (SparseSet.members (nextTail nfa kind (.u8 input.haystack[k]!)
      StateBuilderEmpty.new s1 s2 stack).2.1.set2).filter (fun q => nfa.isCaptureState q = false) := by
    rw [hS']; exact hids'
  generalize SparseSet.members (nextTail nfa kind (.u8 input.haystack[k]!) StateBuilderEmpty.new s1 s2 stack).2.1.set2
    = W at h1 hWclL hids''
  -- the look facts at `k + 1`
  have hlookA : ∀ q l n, nfa.state q = .look l n →
      ((lookAfter nfa S' (unitAt input.haystack (k + 1))).contains l = true ↔
        nfa.lookMatcher.matches l input.haystack (k + 1) input.haystackStart = true) :=
    fun q l n hst => hlook hcase.1 l (hsum q l n hst)
  have hsoundA : ∀ q l n, nfa.state q = .look l n →
      (lookAfter nfa S' (unitAt input.haystack (k + 1))).contains l = true →
      nfa.lookMatcher.matches l input.haystack (k + 1) input.haystackStart = true :=
    fun q l n hst hc => (hlookA q l n hst).mp hc
  have hlookb : ∀ q l n, nfa.state q = .look l n → (behindLook nfa input.haystack[k]!).contains l = true →
      nfa.lookMatcher.matches l input.haystack (k + 1) input.haystackStart = true :=
    behindLook_sound nfa input k hsum hrev hhs hksz (fun h => (hq h).1)
  have hm : ∀ l, (behindLook nfa input.haystack[k]!).contains l = true →
      (lookAfter nfa S' (unitAt input.haystack (k + 1))).contains l = true :=
    fun l h => lookAfter_mono nfa S' _ l (by rw [hlh]; exact h)
  -- the roots of the second stage: the stage-1 list without capture states
  obtain ⟨Wnc, hWnc⟩ : ∃ Wnc, Wnc = Wt.filter (fun t => !nfa.isCaptureState t.1) := ⟨_, rfl⟩
  have hWncmem : ∀ t, t ∈ Wnc ↔ t ∈ Wt ∧ nfa.isCaptureState t.1 = false := by
    intro t; rw [hWnc, List.mem_filter]; simp
  have hWncmap : Wnc.map (·.1) = S'.decode.ids := by
    rw [hids'', hWnc, ← h1, List.filter_map]
    apply congrArg
    apply List.filter_congr
    intro t _
    simp
  have hsorted : Wnc.Pairwise (fun a c => a.2 ≤ c.2) :=
    List.Pairwise.sublist (by rw [hWnc]; exact List.filter_sublist) h2
  have hblk2' : Blocks nfa (lookAfter nfa S' (unitAt input.haystack (k + 1))) (Wnc.map (·.1)) []
      (recomp nfa S' (unitAt input.haystack (k + 1))) := by
    rw [hWncmap]; exact hblk2
  obtain ⟨Vt, g1, g2, g3, g4, g5⟩ := blocks_tag nfa _ Wnc _ hsorted hblk2'
  have hVcl : ∀ x ∈ recomp nfa S' (unitAt input.haystack (k + 1)), ∀ y,
      nfa.EpsStep input.haystack input.haystackStart (k + 1) x y →
        y ∈ recomp nfa S' (unitAt input.haystack (k + 1)) :=
    fun x hx y h => g4 x hx y ((epsStepL_iff nfa _ _ (k + 1) _ x y hlookA).mpr h)
  have hF' : ∀ q, (!nfa.isPrefixState q && !nfa.isCaptureState q) = true ↔
      nfa.isPrefixState q = false ∧ nfa.isCaptureState q = false := by
    intro q; simp
  obtain ⟨th', hth'⟩ : ∃ th' : List (StateID × Nat),
      th' = Vt.filter (fun t => !nfa.isPrefixState t.1 && !nfa.isCaptureState t.1) := ⟨_, rfl⟩
  have hmemth : ∀ t, t ∈ th' ↔ t ∈ Vt ∧ nfa.isPrefixState t.1 = false ∧ nfa.isCaptureState t.1 = false := by
    intro t; rw [hth', List.mem_filter, hF']
  have hmapmem : ∀ x, x ∈ th'.map (·.1) ↔ x ∈ recomp nfa S' (unitAt input.haystack (k + 1)) ∧
      nfa.isPrefixState x = false ∧ nfa.isCaptureState x = false := by
    intro x
    constructor
    · intro hx
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      obtain ⟨a1, a2, a3⟩ := (hmemth t).mp ht
      exact ⟨by rw [← g1]; exact List.mem_map.mpr ⟨t, a1, rfl⟩, a2, a3⟩
    · rintro ⟨hx, a2, a3⟩
      rw [← g1] at hx
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      exact List.mem_map.mpr ⟨t, (hmemth t).mpr ⟨ht, a2, a3⟩, rfl⟩
  have hthF : ∀ t ∈ th, t.1.asUsize < nfa.states.size ∧ nfa.isPrefixState t.1 = false := by
    intro t ht
    have : t.1 ∈ (recomp nfa S (unitAt input.haystack k)).filter
        (fun q => !nfa.isPrefixState q && !nfa.isCaptureState q) := by
      rw [hrep.ids]; exact List.mem_map.mpr ⟨t, ht, rfl⟩
    obtain ⟨hm', hf⟩ := List.mem_filter.mp this
    exact ⟨hlt _ hm', ((hF' _).mp hf).1⟩
  -- a member of the new list has a root of the stage-1 list
  have hroot : ∀ t ∈ th', ∃ r, (r, t.2) ∈ Wt ∧ nfa.isCaptureState r = false ∧
      nfa.EpsReachL (lookAfter nfa S' (unitAt input.haystack (k + 1))) (fun _ => False) r t.1 := by
    intro t ht
    obtain ⟨r, hr, hre⟩ := g3 t ((hmemth t).mp ht).1
    obtain ⟨hrWt, hrc⟩ := (hWncmem _).mp hr
    exact ⟨r, hrWt, hrc, hre⟩
  refine ⟨th', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the ids
    rw [hth', ← g1, List.filter_map]; rfl
  · -- the threads
    refine ⟨List.Pairwise.sublist (by rw [hth']; exact List.filter_sublist) g2, ?_⟩
    intro t ht
    obtain ⟨-, hnp, -⟩ := (hmemth t).mp ht
    obtain ⟨r, hrWt, -, hre⟩ := hroot t ht
    have hreT := epsReachL_sound nfa input.haystack input.haystackStart (k + 1) _ _ r t.1 hsoundA hre
    rcases h3 (r, t.2) hrWt with ⟨q, y, hq', hst, hre0⟩ | ⟨ht2, ⟨hne, -⟩, hre0⟩
    · obtain ⟨hs0, hs1', hpath⟩ := hrep.threads.2 (q, t.2) ((List.takeWhile_sublist _).subset hq')
      refine ⟨hs0, by omega, ?_⟩
      have hre1 := epsReachL_sound nfa input.haystack input.haystackStart (k + 1) _ _ y r hlookb hre0
      exact hpath.trans (.step _ (y, k + 1) _ hst (hre1.toPath.trans hreT.toPath))
    · have ht2' : t.2 = k + 1 := ht2
      have hsh := hpre hne
      have hch : nfa.EpsReachL (lookAfter nfa S' (unitAt input.haystack (k + 1))) (fun _ => False)
          nfa.startUnanchored t.1 := epsReachL_trans' (epsReachL_mono' hm hre0) hre
      have hcl := prefix_closure nfa (lookAfter nfa S' (unitAt input.haystack (k + 1))) (fun _ => False)
        nfa.startUnanchored nfa.startAnchored nfa.prefixState t.1 hsh.1
        (by simp [hsh.2.1, Leangrep.RegexAutomata.Nfa.Thompson.State.isEpsilon]) hch
      have hpos := hrep.pos_range
      refine ⟨by omega, by omega, ?_⟩
      rcases hcl with h | h | h
      · exfalso
        have := ((isPrefixState_false_iff nfa t.1 hne).mp hnp).1
        exact this h
      · exfalso
        have := ((isPrefixState_false_iff nfa t.1 hne).mp hnp).2
        exact this h
      · have hre' := epsReachL_sound nfa input.haystack input.haystackStart (k + 1) _ _ _ t.1 hsoundA h
        rw [ht2']
        exact hre'.toPath
  · -- closed up to captures
    have hNc : ∀ x y, nfa.NcStep input.haystack input.haystackStart (k + 1) x y →
        x ∈ recomp nfa S' (unitAt input.haystack (k + 1)) → x.asUsize < nfa.states.size →
        nfa.isPrefixState x = false →
        y ∈ recomp nfa S' (unitAt input.haystack (k + 1)) ∧ nfa.isCaptureState y = false ∧
          nfa.isPrefixState y = false := by
      intro x y h
      induction h with
      | direct x y hst hy =>
        intro hx hlt' hnp
        have hy' := step_mem_succs nfa _ _ x y (k + 1) (k + 1) hst
        exact ⟨hVcl x hx y hst, hy, succ_not_prefix' nfa x y hpre hlt' hnp hy'⟩
      | viaCap x c y hst hc t ih =>
        intro hx hlt' hnp
        have hc' := step_mem_succs nfa _ _ x c (k + 1) (k + 1) hst
        exact ih (hVcl x hx c hst) (hwf.succs_lt x hlt' c hc') (succ_not_prefix' nfa x c hpre hlt' hnp hc')
    intro x hx y hxy
    obtain ⟨hxV, hxp, -⟩ := (hmapmem x).mp hx
    obtain ⟨hyV, hyc, hyp⟩ := hNc x y hxy hxV (hlt2 x hxV) hxp
    exact (hmapmem y).mpr ⟨hyV, hyp, hyc⟩
  · -- tags
    intro t ht
    obtain ⟨r, hrWt, -, -⟩ := hroot t ht
    rcases h3 (r, t.2) hrWt with ⟨q, y, hq', -, -⟩ | ⟨ht2, hls, -⟩
    · exact Or.inl ⟨q, hq'⟩
    · exact Or.inr ⟨ht2, hls⟩
  · -- cover
    intro t ht y x hst hreach hcx
    obtain ⟨τ0, hτ0, -⟩ := h4 t ht y hst y (.refl y (fun h => h))
    have hyW : y ∈ W := by rw [← h1]; exact List.mem_map.mpr ⟨(y, τ0), hτ0, rfl⟩
    obtain ⟨z, hzW, hzc, hyz, hzx⟩ := eps_first_noncap nfa input.haystack input.haystackStart (k + 1)
      (behindLook nfa input.haystack[k]!) W hWclL hreach hyW hcx
    obtain ⟨τ, hτ, hle⟩ := h4 t ht y hst z hyz
    have hzxL := (epsReachL_iff nfa input.haystack input.haystackStart (k + 1) _ _ z x hlookA).mpr hzx
    obtain ⟨τ', hτ', hle'⟩ := g5 (z, τ) ((hWncmem _).mpr ⟨hτ, hzc⟩) x hzxL
    obtain ⟨htlt, htp⟩ := hthF t ((List.takeWhile_sublist _).subset ht)
    have hy' := step_mem_succs nfa _ _ t.1 y k (k + 1) hst
    have hyp := succ_not_prefix' nfa t.1 y hpre htlt htp hy'
    have hzp := prefix_avoid' nfa _ _ y z hwf hpre (hwf.succs_lt t.1 htlt y hy') hyp hyz
    have hzlt : z.asUsize < nfa.states.size := by
      apply hidlt z
      rw [hids'']; exact List.mem_filter.mpr ⟨hzW, by simpa using hzc⟩
    have hxp := prefix_avoid' nfa _ _ z x hwf hpre hzlt hzp hzxL
    exact ⟨τ', (hmemth (x, τ')).mpr ⟨hτ', hxp, hcx⟩, Nat.le_trans hle' hle⟩
  · -- the start closure
    rintro ⟨hne, hq'⟩ x hreach hcx
    have hsh := hpre hne
    have hstep : nfa.EpsStepL (behindLook nfa input.haystack[k]!) nfa.startUnanchored nfa.startAnchored := by
      simp [NFA.EpsStepL, hsh.1]
    obtain ⟨τ0, hτ0, -⟩ := h5 ⟨hne, hq'⟩ nfa.startUnanchored (.refl _ (fun h => h))
    have huW : nfa.startUnanchored ∈ W := by rw [← h1]; exact List.mem_map.mpr ⟨(_, τ0), hτ0, rfl⟩
    have haW : nfa.startAnchored ∈ W := hWclL _ huW _ hstep
    obtain ⟨z, hzW, hzc, haz, hzx⟩ := eps_first_noncap nfa input.haystack input.haystackStart (k + 1)
      (behindLook nfa input.haystack[k]!) W hWclL hreach haW hcx
    obtain ⟨τ, hτ, hle⟩ := h5 ⟨hne, hq'⟩ z (.step _ _ _ (fun h => h) hstep haz)
    have hzxL := (epsReachL_iff nfa input.haystack input.haystackStart (k + 1) _ _ z x hlookA).mpr hzx
    obtain ⟨τ', hτ', hle'⟩ := g5 (z, τ) ((hWncmem _).mpr ⟨hτ, hzc⟩) x hzxL
    have hzp := prefix_avoid' nfa _ _ nfa.startAnchored z hwf hpre hwf.anchored_lt
      ((isPrefixState_false_iff nfa _ hne).mpr ⟨hne, hsh.2.2.1⟩) haz
    have hzlt : z.asUsize < nfa.states.size := by
      apply hidlt z
      rw [hids'']; exact List.mem_filter.mpr ⟨hzW, by simpa using hzc⟩
    have hxp := prefix_avoid' nfa _ _ z x hwf hpre hzlt hzp hzxL
    exact ⟨τ', (hmemth (x, τ')).mpr ⟨hτ', hxp, hcx⟩, Nat.le_trans hle' hle⟩

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.next_th_grow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms next_th_grow

end Leangrep.RegexAutomata.Util.Determinize
namespace Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexAutomata (StateID PatternID MatchKind)
open Leangrep.RegexSyntax.Hir (LookSet)
open Leangrep.RegexAutomata.Nfa.Thompson (NFA)
open Leangrep.RegexAutomata.Util (SparseSet SparseSets)

/-! ## P20.17c20: `next_prefix` (session 377) -/

/-- Filtering keeps the last element when it satisfies the predicate. -/
theorem getLast?_filter_of {α : Type} (p : α → Bool) (X : List α) (l : α) (hX : X.getLast? = some l)
    (hp : p l = true) : (X.filter p).getLast? = some l := by
  obtain ⟨L0, rfl⟩ := List.getLast?_eq_some_iff.mp hX
  simp [List.filter_append, hp]

/-- A list all of whose members satisfy the predicate is its own `takeWhile`. -/
theorem takeWhile_of_all' {α : Type} (f : α → Bool) : ∀ L : List α, (∀ x ∈ L, f x = true) → L.takeWhile f = L := by
  intro L
  induction L with
  | nil => intro _; rfl
  | cons y L ih =>
    intro h
    simp only [List.takeWhile_cons, h y (List.mem_cons_self ..), ite_true]
    rw [ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem next_prefix (nfa : NFA) (kind : MatchKind) (input : Input) (anch : Bool) (k : Nat) (S : State)
    (mat : Option HalfMatch) (th : List (StateID × Nat)) (rs : Option Nat) (b : UInt8) (s1 s2 : SparseSet)
    (stack : Stack) (S' : State) (hS' : S' = tailState nfa kind b s1 s2 stack) (hwf : nfa.WF)
    (hsz : nfa.states.size ≤ StateID.LIMIT) (hpre : nfa.PrefixShape) (hsum : nfa.LookSummary)
    (hkind : kind = .leftmostFirst) (hrev : nfa.reverse = false) (hv : input.ValidH)
    (hanch : anch = nfa.isAlwaysStartAnchored) (hk : k < input.end) (hb : input.haystack[k]! = b)
    (hs1 : s1.Wf nfa.states.size) (hs2 : s2.Wf nfa.states.size) (hs2e : s2.len = 0) (hstack : stack.items = #[])
    (hmem : SparseSet.members s1 = recomp nfa S (unitAt input.haystack k))
    (hrep : Rep nfa input anch k S mat th rs) :
    (anch = false → matAfter S' k mat = none → nfa.prefixState ∈ S'.decode.ids) ∧
      (nfa.startAnchored ≠ nfa.startUnanchored → nfa.prefixState ∈ recomp nfa S' (unitAt input.haystack (k + 1)) →
        (recomp nfa S' (unitAt input.haystack (k + 1))).getLast? = some nfa.prefixState) ∧
      (nfa.startAnchored ≠ nfa.startUnanchored → (matAfter S' k mat).isSome = true →
        nfa.prefixState ∉ recomp nfa S' (unitAt input.haystack (k + 1))) := by
  have hksz : k < input.haystack.size := Nat.lt_of_lt_of_le hk hv.end_le
  subst hb
  obtain ⟨hnd, hlt, hsub, -⟩ := recomp_blocks nfa S (unitAt input.haystack k) hwf hsz hrep.ok
  obtain ⟨hOk, -, -, -, hids', hmatch, -⟩ := nextTail_state nfa kind (.u8 input.haystack[k]!) s1 s2 stack hwf hsz hkind
    hs1 hs2 hstack
  have hOk' : S'.Ok nfa := by rw [hS']; exact hOk
  have hflags := nextTail_flags nfa kind input.haystack[k]! hrev s1 s2 stack
  have hflags' : S'.lookNeed.isEmpty = false → S'.lookHave = behindLook nfa input.haystack[k]! := by
    rw [hS']; exact fun h => (hflags h).2.2
  obtain ⟨hidlt, -⟩ := Ok_facts nfa S' hOk' hsz
  obtain ⟨-, hlt2, -, hrb2⟩ := recomp_blocks nfa S' (unitAt input.haystack (k + 1)) hwf hsz hOk'
  have hblk := nextTail_blocks nfa kind input.haystack[k]! s1 s2 stack hwf hsz hkind hrev hs1 hs2 hstack
  have hm2 : SparseSet.members s2 = [] := by simp [SparseSet.members, hs2e]
  rw [hmem, hm2] at hblk
  have hWcl := hblk.closed (fun x hx => by simp at hx)
  have hids'' : S'.decode.ids = (SparseSet.members (nextTail nfa kind (.u8 input.haystack[k]!)
      StateBuilderEmpty.new s1 s2 stack).2.1.set2).filter (fun q => nfa.isCaptureState q = false) := by
    rw [hS']; exact hids'
  have hmatch' : S'.isMatch = ((recomp nfa S (unitAt input.haystack k)).find? nfa.isMatchState).isSome := by
    rw [hS', ← hmem]; exact hmatch
  have hlast := nextTail_last nfa kind input.haystack[k]! s1 s2 stack hwf hsz hkind hrev hs1 hs2 hs2e hstack hpre
  generalize SparseSet.members (nextTail nfa kind (.u8 input.haystack[k]!) StateBuilderEmpty.new s1 s2 stack).2.1.set2
    = W at hblk hWcl hids'' hlast
  have hsuP : ∀ hne : nfa.startAnchored ≠ nfa.startUnanchored, nfa.startUnanchored ∈ W → nfa.prefixState ∈ W := by
    intro hne hx
    refine hWcl _ hx _ ?_
    simp [NFA.EpsStepL, (hpre hne).1]
  have hpcap : nfa.startAnchored ≠ nfa.startUnanchored → nfa.isCaptureState nfa.prefixState = false := by
    intro hne
    simp [NFA.isCaptureState, (hpre hne).2.1]
  refine ⟨?_, ?_, ?_⟩
  · -- alive
    intro hanch0 hmat
    have hne : nfa.startAnchored ≠ nfa.startUnanchored := by
      have h := hanch
      rw [hanch0] at h
      simp only [NFA.isAlwaysStartAnchored] at h
      exact (stateID_beq_false_iff _ _).mp h.symm
    have hm : S'.isMatch = false ∧ mat = none := by
      unfold matAfter at hmat
      by_cases hm : S'.isMatch = true
      · simp [hm] at hmat
      · simp only [hm, Bool.false_eq_true, ite_false] at hmat
        exact ⟨by simpa using hm, hmat⟩
    rw [hm.1] at hmatch'
    have hnm : ∀ x ∈ recomp nfa S (unitAt input.haystack k), nfa.isMatchState x = false := by
      have h : (recomp nfa S (unitAt input.haystack k)).find? nfa.isMatchState = none := by
        cases h : (recomp nfa S (unitAt input.haystack k)).find? nfa.isMatchState
        · rfl
        · rw [h] at hmatch'; simp at hmatch'
      intro x hx
      have := List.find?_eq_none.mp h x hx
      simpa using this
    have hpR : nfa.prefixState ∈ recomp nfa S (unitAt input.haystack k) :=
      hsub _ (hrep.alive hanch0 hm.2)
    have hpT : nfa.prefixState ∈ (recomp nfa S (unitAt input.haystack k)).takeWhile
        (fun q => !nfa.isMatchState q) := by
      rw [takeWhile_of_all' _ _ (fun x hx => by simp [hnm x hx])]
      exact hpR
    have hsuW : nfa.startUnanchored ∈ W := by
      refine hblk.root_mem _ (List.mem_flatMap.mpr ⟨nfa.prefixState, hpT, ?_⟩)
      exact (loop_targets nfa _ hpre hne _).mpr rfl
    have := hsuP hne hsuW
    rw [hids'']
    exact List.mem_filter.mpr ⟨this, by simp [hpcap hne]⟩
  · -- prefix_last
    intro hne hp'
    have hpW : nfa.prefixState ∈ W := by
      rcases hrb2 with ⟨he, _⟩ | ⟨_, _, h⟩
      · rw [he, hids''] at hp'
        exact (List.mem_filter.mp hp').1
      · refine Classical.byContradiction fun hnW => ?_
        have hsuW : nfa.startUnanchored ∉ W := fun h => hnW (hsuP hne h)
        have hidnp : ∀ x ∈ S'.decode.ids, nfa.isPrefixState x = false := by
          intro x hx
          have hxW := (List.mem_filter.mp (hids'' ▸ hx)).1
          refine (isPrefixState_false_iff nfa x hne).mpr ⟨?_, ?_⟩
          · rintro rfl; exact hsuW hxW
          · rintro rfl; exact hnW hxW
        have := h.noprefix hwf hpre hne (fun x hx => by simp at hx)
          (fun r hr => ⟨hidlt r hr, hidnp r hr⟩) _ hp'
        rw [isPrefixState_prefixState nfa hne] at this
        exact absurd this (by decide)
    obtain ⟨A, X, hW, hX, hreach⟩ := hlast hne (by rw [hmem]; exact hrep.prefix_last hne) hpW
    have hsucap : nfa.isCaptureState nfa.startUnanchored = false := by
      simp [NFA.isCaptureState, (hpre hne).1]
    have hX' : (X.filter (fun q => nfa.isCaptureState q = false)).getLast? = some nfa.prefixState :=
      getLast?_filter_of _ X _ hX (by simp [hpcap hne])
    have hids3 : S'.decode.ids = A.filter (fun q => nfa.isCaptureState q = false) ++ nfa.startUnanchored ::
        X.filter (fun q => nfa.isCaptureState q = false) := by
      rw [hids'', hW, List.filter_append, List.filter_cons_of_pos (by simp [hsucap])]
    rcases hrb2 with ⟨he, _⟩ | ⟨h1, h2, _⟩
    · rw [he, hids3]; exact getLast?_mid _ _ _ _ hX'
    · refine recomp_last nfa S' _ _ _ hwf hsz hOk' hpre hne hids3 hX' ?_
      intro x hx
      rw [hflags' h1]
      exact hreach x (List.mem_filter.mp hx).1
  · -- noprefix
    intro hne hsome
    have hpnot : nfa.prefixState ∉ (recomp nfa S (unitAt input.haystack k)).takeWhile
        (fun q => !nfa.isMatchState q) := by
      have hpm : nfa.isMatchState nfa.prefixState = false := by
        simp [NFA.isMatchState, (hpre hne).2.1]
      by_cases hm : S'.isMatch = true
      · intro hp
        have hpR := (List.takeWhile_sublist _).subset hp
        have hl := hrep.prefix_last hne hpR
        rw [hm] at hmatch'
        obtain ⟨m, hmR, hmm⟩ := List.find?_isSome.mp hmatch'.symm
        obtain ⟨L0, hL⟩ := List.getLast?_eq_some_iff.mp hl
        have hmne : m ≠ nfa.prefixState := by rintro rfl; rw [hpm] at hmm; exact absurd hmm (by decide)
        have hmL0 : m ∈ L0 := by
          rw [hL] at hmR
          rcases List.mem_append.mp hmR with h | h
          · exact h
          · exact absurd (List.mem_singleton.mp h) hmne
        have hpL0 : nfa.prefixState ∉ L0 := by
          have := hnd
          rw [hL] at this
          exact fun h => (List.nodup_append.mp this).2.2 _ h _ (by simp) rfl
        rw [hL] at hp
        exact takeWhile_snoc_not_mem _ _ L0 ⟨m, hmL0, by simp [hmm]⟩ hpL0 hp
      · have hmat : mat.isSome = true := by
          unfold matAfter at hsome
          simpa [hm] using hsome
        exact fun hp => hrep.noprefix hne hmat ((List.takeWhile_sublist _).subset hp)
    have hroots := roots_noprefix nfa (.u8 input.haystack[k]!) hwf hpre hne _
      (fun q hq => hlt q ((List.takeWhile_sublist _).subset hq)) hpnot
    have hWnp := hblk.noprefix hwf hpre hne (fun x hx => by simp at hx) hroots
    have hidnp : ∀ x ∈ S'.decode.ids, nfa.isPrefixState x = false := fun x hx =>
      hWnp x (List.mem_filter.mp (hids'' ▸ hx)).1
    intro hp
    rcases hrb2 with ⟨he, _⟩ | ⟨_, _, h⟩
    · rw [he] at hp
      have := hidnp _ hp
      rw [isPrefixState_prefixState nfa hne] at this
      exact absurd this (by decide)
    · have := h.noprefix hwf hpre hne (fun x hx => by simp at hx)
        (fun r hr => ⟨hidlt r hr, hidnp r hr⟩) _ hp
      rw [isPrefixState_prefixState nfa hne] at this
      exact absurd this (by decide)

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.next_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms next_prefix

end Leangrep.RegexAutomata.Util.Determinize
namespace Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexAutomata (StateID PatternID MatchKind)
open Leangrep.RegexSyntax.Hir (LookSet)
open Leangrep.RegexAutomata.Nfa.Thompson (NFA)
open Leangrep.RegexAutomata.Util (SparseSet SparseSets)

/-! ## P20.17c21: `rsAfter_spec`, `next_covers` (session 378) -/

theorem rsAfter_spec (nfa : NFA) (th : List (StateID × Nat)) (rs : Option Nat)
    (hsorted : th.Pairwise (fun a c => a.2 ≤ c.2)) (hrec : ∀ r, rs = some r → ∀ t ∈ th, t.2 ≤ r) :
    (∀ r, rs = some r → ∃ r', rsAfter nfa th rs = some r' ∧ r' ≤ r) ∧
      (∀ t ∈ th, t ∉ th.takeWhile (fun t => !nfa.isMatchState t.1) →
        ∃ r', rsAfter nfa th rs = some r' ∧ r' ≤ t.2) ∧
      (∀ r', (th.find? (fun t => nfa.isMatchState t.1)).map (·.2) = some r' →
        ∀ t ∈ th.takeWhile (fun t => !nfa.isMatchState t.1), t.2 ≤ r') := by
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    cases hf : th.find? (fun t => nfa.isMatchState t.1) with
    | none => exact ⟨r, by simp [rsAfter, hf, hr], Nat.le_refl _⟩
    | some x => exact ⟨x.2, by simp [rsAfter, hf], hrec r hr x (List.mem_of_find?_eq_some hf)⟩
  · intro t ht htn
    obtain ⟨x, hx, hle⟩ := Nfa.Thompson.list_find_sorted hsorted t ht htn
    exact ⟨x.2, by simp [rsAfter, hx], hle⟩
  · intro r' hr' t ht
    cases hf : th.find? (fun t => nfa.isMatchState t.1) with
    | none => simp [hf] at hr'
    | some x =>
      simp only [hf, Option.map_some, Option.some.injEq] at hr'
      subst hr'
      exact Nfa.Thompson.list_sorted_before hsorted hf t ht

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.rsAfter_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rsAfter_spec

theorem next_covers (nfa : NFA) (input : Input) (anch : Bool) (k : Nat) (S : State) (mat : Option HalfMatch)
    (th th' : List (StateID × Nat)) (rs : Option Nat) (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT)
    (hpre : nfa.PrefixShape) (hanch : anch = nfa.isAlwaysStartAnchored) (hk : k < input.end)
    (hrep : Rep nfa input anch k S mat th rs)
    (hstep : StepOf nfa input k (recomp nfa S (unitAt input.haystack k)) th th') :
    nfa.CoversNC input anch (k + 1) (k + 1 + 1) th' (rsAfter nfa th rs) := by
  have hsorted := hrep.threads.1
  have hrec : ∀ r, rs = some r → ∀ t ∈ th, t.2 ≤ r := by
    intro r hr
    rcases hrep.record with ⟨_, h⟩ | ⟨r0, p, e, _, h1, _, _, h2⟩
    · rw [h] at hr; cases hr
    · rw [h1] at hr; cases hr; exact h2
  obtain ⟨hR1, hR3, -⟩ := rsAfter_spec nfa th rs hsorted hrec
  intro s q hs1 hs2 hanc hcap hp hu
  by_cases hsk : s ≤ k
  · obtain ⟨q0, t, hp0, hst, hee⟩ := NFA.Path.byte_split hp hsk
    have hu0 := NFA.Useful.of_step hu hst hee
    have hcap0 : nfa.isCaptureState q0 = false := by
      rcases NFA.Step.succ_cases hst with ⟨tr, b, h, _⟩ | ⟨sp, tr, b, h, _⟩ <;>
        simp [NFA.isCaptureState, h]
    rcases hrep.covers s q0 hs1 (by omega) hanc hcap0 hp0 hu0 with ⟨s'', hmem, hle⟩ | ⟨r, hr, hrs⟩
    · by_cases hin : (q0, s'') ∈ th.takeWhile (fun t => !nfa.isMatchState t.1)
      · obtain ⟨s', hs', hle'⟩ := hstep.cover _ hin t q hst hee hcap
        exact Or.inl ⟨s', hs', Nat.le_trans hle' hle⟩
      · obtain ⟨r', hr', hle'⟩ := hR3 _ hmem hin
        exact Or.inr ⟨r', hr', Nat.le_trans hle' hle⟩
    · obtain ⟨r', hr', hle'⟩ := hR1 r hr
      exact Or.inr ⟨r', hr', Nat.le_trans hle' hrs⟩
  · have hsk' : s = k + 1 := by omega
    subst hsk'
    have hee := NFA.Path.eps hp
    have hrange := hrep.pos_range
    have hanc0 : anch = false := by
      cases anch with
      | false => rfl
      | true => have := hanc rfl; omega
    by_cases hls : LoopStepped nfa (recomp nfa S (unitAt input.haystack k))
    · obtain ⟨s', hs', hle⟩ := hstep.start hls q hee hcap
      exact Or.inl ⟨s', hs', hle⟩
    · obtain ⟨-, -, hsub, -⟩ := recomp_blocks nfa S (unitAt input.haystack k) hwf hsz hrep.ok
      by_cases hm : ∃ m ∈ recomp nfa S (unitAt input.haystack k), nfa.isMatchState m = true
      · obtain ⟨m, hmR, hmm⟩ := hm
        have hmids : m ∈ th.map (·.1) := by
          rw [← hrep.ids]
          exact List.mem_filter.mpr ⟨hmR, matchState_F nfa hpre m hmm⟩
        obtain ⟨t, htm, rfl⟩ := List.mem_map.mp hmids
        have hsome : (th.find? (fun t => nfa.isMatchState t.1)).isSome = true :=
          List.find?_isSome.mpr ⟨t, htm, hmm⟩
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsome
        have hxm := List.mem_of_find?_eq_some hx
        have := (hrep.threads.2 x hxm).2.1
        exact Or.inr ⟨x.2, by simp [rsAfter, hx], by omega⟩
      · have hnm : ∀ m ∈ recomp nfa S (unitAt input.haystack k), nfa.isMatchState m = false := by
          intro m hm'
          cases h : nfa.isMatchState m
          · rfl
          · exact absurd ⟨m, hm', h⟩ hm
        have htw : (recomp nfa S (unitAt input.haystack k)).takeWhile (fun q => !nfa.isMatchState q) =
            recomp nfa S (unitAt input.haystack k) := by
          apply takeWhile_of_all'
          intro x hx; simp [hnm x hx]
        have hne : nfa.startAnchored ≠ nfa.startUnanchored := by
          intro h
          have : nfa.isAlwaysStartAnchored = true := (stateID_beq_iff _ _).mpr h
          rw [hanc0] at hanch
          rw [this] at hanch
          cases hanch
        have hpR : nfa.prefixState ∉ recomp nfa S (unitAt input.haystack k) := by
          intro h
          exact hls ⟨hne, by rw [htw]; exact h⟩
        have hmat : mat ≠ none := by
          intro hm0
          exact hpR (hsub _ (hrep.alive hanc0 hm0))
        rcases hrep.record with ⟨h1, _⟩ | ⟨r, p, e, _, h1, hmatch, he, _⟩
        · exact absurd h1 hmat
        · obtain ⟨r', hr', hle'⟩ := hR1 r h1
          have := hmatch.start_le
          exact Or.inr ⟨r', hr', by omega⟩

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.next_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms next_covers

end Leangrep.RegexAutomata.Util.Determinize

namespace Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexAutomata (StateID PatternID MatchKind)
open Leangrep.RegexSyntax.Hir (LookSet)
open Leangrep.RegexAutomata.Nfa.Thompson (NFA)
open Leangrep.RegexAutomata.Util (SparseSet SparseSets)

/-! ## P20.17c22: `next_record` (session 379) -/

/-- With a match state in `R`, `prefix_last` (the loop state is last) and `PrefixShape` (the loop state is no match
state) say the loop state is not among the states before the first match state: the loop is not stepped. -/
theorem loop_not_stepped_of_match (nfa : NFA) (R : List StateID) (hpre : nfa.PrefixShape) (hnd : R.Nodup)
    (hlast : nfa.startAnchored ≠ nfa.startUnanchored → nfa.prefixState ∈ R → R.getLast? = some nfa.prefixState)
    (m : StateID) (hm : m ∈ R) (hmm : nfa.isMatchState m = true) : LoopStepped nfa R → False := by
  rintro ⟨hne, hp⟩
  have hpR : nfa.prefixState ∈ R := (List.takeWhile_sublist _).subset hp
  obtain ⟨L0, hL⟩ := List.getLast?_eq_some_iff.mp (hlast hne hpR)
  have hpm : nfa.isMatchState nfa.prefixState = false := by
    have := (hpre hne).2.1
    simp [NFA.isMatchState, this]
  subst hL
  have hnot : nfa.prefixState ∉ L0 := by
    intro h
    have := List.nodup_append.mp hnd
    exact this.2.2 _ h _ (List.mem_singleton_self _) rfl
  have hmL0 : m ∈ L0 := by
    rcases List.mem_append.mp hm with h | h
    · exact h
    · have : m = nfa.prefixState := List.mem_singleton.mp h
      rw [this, hpm] at hmm
      cases hmm
  exact takeWhile_snoc_not_mem (fun q => !nfa.isMatchState q) nfa.prefixState L0 ⟨m, hmL0, by simp [hmm]⟩ hnot hp

theorem next_record (nfa : NFA) (input : Input) (anch : Bool) (k : Nat) (S : State) (mat : Option HalfMatch)
    (th th' : List (StateID × Nat)) (rs : Option Nat) (S' : State) (hwf : nfa.WF)
    (hsz : nfa.states.size ≤ StateID.LIMIT) (hpre : nfa.PrefixShape) (hv : input.ValidH) (hno : input.anchored = .no)
    (hsa : nfa.StartsAnchored) (hanch : anch = nfa.isAlwaysStartAnchored) (hk : k < input.end)
    (hrep : Rep nfa input anch k S mat th rs)
    (hstep : StepOf nfa input k (recomp nfa S (unitAt input.haystack k)) th th')
    (hM : S'.isMatch = ((recomp nfa S (unitAt input.haystack k)).find? nfa.isMatchState).isSome)
    (hP : ∀ m pid, (recomp nfa S (unitAt input.haystack k)).find? nfa.isMatchState = some m →
      nfa.state m = .match pid → S'.matchPattern 0 = pid) :
    ((matAfter S' k mat = none ∧ rsAfter nfa th rs = none) ∨
      ∃ r p e, matAfter S' k mat = some (HalfMatch.new p e) ∧ rsAfter nfa th rs = some r ∧
        nfa.InputMatchH input p r e ∧ e < k + 1 ∧ ∀ t ∈ th', t.2 ≤ r) ∧
      nfa.Accounted input (k + 1) (rsAfter nfa th rs) := by
  have hsorted := hrep.threads.1
  have hrec : ∀ r, rs = some r → ∀ t ∈ th, t.2 ≤ r := by
    intro r hr
    rcases hrep.record with ⟨_, h⟩ | ⟨r0, p, e, _, h1, _, _, h2⟩
    · rw [h] at hr; cases hr
    · rw [h1] at hr; cases hr; exact h2
  obtain ⟨hR1, hR3, hR3'⟩ := rsAfter_spec nfa th rs hsorted hrec
  obtain ⟨hnd, -, -, -⟩ := recomp_blocks nfa S (unitAt input.haystack k) hwf hsz hrep.ok
  have hacc : nfa.Accounted input (k + 1) (rsAfter nfa th rs) := by
    intro pid s e hm he
    by_cases hek : e < k
    · obtain ⟨r, hr, hle⟩ := hrep.accounted pid s e hm hek
      obtain ⟨r', hr', hle'⟩ := hR1 r hr
      exact ⟨r', hr', by omega⟩
    · have hek' : e = k := by omega
      subst hek'
      have hanch' := NFA.anch_start hv hno hsa hanch hm
      have hsle : s ≤ e := hm.start_le
      obtain ⟨hs1, hend, hacc⟩ := hm
      rw [hno] at hacc
      obtain ⟨m, hpath, hstate⟩ := hacc
      have hu : nfa.Useful input m e := ⟨pid, e, hend, m, NFA.Path.refl _, hstate⟩
      have hcap : nfa.isCaptureState m = false := by simp [NFA.isCaptureState, hstate]
      rcases hrep.covers s m hs1 (by omega) hanch' hcap hpath hu with ⟨s'', hmem, hle⟩ | ⟨r, hr, hrs⟩
      · have hnot : (m, s'') ∉ th.takeWhile (fun t => !nfa.isMatchState t.1) := by
          intro hin
          have := Nfa.Thompson.list_mem_takeWhile _ _ _ hin
          simp [NFA.isMatchState, hstate] at this
        obtain ⟨r', hr', hle'⟩ := hR3 _ hmem hnot
        exact ⟨r', hr', Nat.le_trans hle' hle⟩
      · obtain ⟨r', hr', hle'⟩ := hR1 r hr
        exact ⟨r', hr', Nat.le_trans hle' hrs⟩
  refine ⟨?_, hacc⟩
  cases hf : (recomp nfa S (unitAt input.haystack k)).find? nfa.isMatchState with
  | none =>
    have hMf : S'.isMatch = false := by rw [hM, hf]; rfl
    have hmat : matAfter S' k mat = mat := by simp [matAfter, hMf]
    have hrsA : rsAfter nfa th rs = rs := by
      have hf' : th.find? (fun t => nfa.isMatchState t.1) = none := by
        rw [List.find?_eq_none]
        intro t ht hmt
        have h1 : t.1 ∈ (recomp nfa S (unitAt input.haystack k)).filter
            (fun q => !nfa.isPrefixState q && !nfa.isCaptureState q) := by
          rw [hrep.ids]; exact List.mem_map_of_mem ht
        have h2 := (List.mem_filter.mp h1).1
        have := List.find?_eq_none.mp hf t.1 h2
        simp [hmt] at this
      simp [rsAfter, hf']
    rw [hmat, hrsA]
    rcases hrep.record with ⟨h1, h2⟩ | ⟨r, p, e, h1, h2, h3, h4, h5⟩
    · exact Or.inl ⟨h1, h2⟩
    · refine Or.inr ⟨r, p, e, h1, h2, h3, by omega, ?_⟩
      intro t ht
      rcases hstep.tags t ht with ⟨q, hq⟩ | ⟨-, hls⟩
      · exact h5 (q, t.2) ((List.takeWhile_sublist _).subset hq)
      · exact (hrep.noprefix hls.1 (by simp [h1]) ((List.takeWhile_sublist _).subset hls.2)).elim
  | some m =>
    have hmR := List.mem_of_find?_eq_some hf
    have hmm : nfa.isMatchState m = true := List.find?_some hf
    obtain ⟨pid, hpid⟩ : ∃ pid, nfa.state m = .match pid := by
      unfold NFA.isMatchState at hmm
      split at hmm <;> simp_all
    have hPm := hP m pid hf hpid
    have hMt : S'.isMatch = true := by rw [hM, hf]; rfl
    have hmat : matAfter S' k mat = some (HalfMatch.new pid k) := by simp [matAfter, hMt, hPm]
    have e1 : (th.map (·.1)).find? nfa.isMatchState = some m := by
      rw [← hrep.ids, List.find?_filter]
      rw [← hf]
      congr 1
      funext a
      cases h : nfa.isMatchState a
      · simp
      · simp [matchState_F nfa hpre a h]
    rw [List.find?_map] at e1
    obtain ⟨x, hx0, hxm⟩ := Option.map_eq_some_iff.mp e1
    have hx : th.find? (fun t => nfa.isMatchState t.1) = some x := hx0
    have hxmem := List.mem_of_find?_eq_some hx
    have hrsA : rsAfter nfa th rs = some x.2 := by simp [rsAfter, hx]
    rw [hmat, hrsA]
    refine Or.inr ⟨x.2, pid, k, rfl, rfl, ?_, Nat.lt_succ_self _, ?_⟩
    · obtain ⟨hs1, hle, hpath⟩ := hrep.threads.2 x hxmem
      refine ⟨hs1, Nat.le_of_lt hk, ?_⟩
      rw [hno]
      exact ⟨x.1, hpath, by rw [hxm]; exact hpid⟩
    · intro t ht
      rcases hstep.tags t ht with ⟨q, hq⟩ | ⟨-, hls⟩
      · exact hR3' x.2 (by simp [hx]) (q, t.2) hq
      · exact (loop_not_stepped_of_match nfa _ hpre hnd (fun hne => hrep.prefix_last hne) m hmR hmm hls).elim

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.next_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms next_record

end Leangrep.RegexAutomata.Util.Determinize

namespace Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexAutomata (StateID PatternID MatchKind)
open Leangrep.RegexSyntax.Hir (LookSet)
open Leangrep.RegexAutomata.Nfa.Thompson (NFA)
open Leangrep.RegexAutomata.Util (SparseSet SparseSets)

theorem next_rep (nfa : NFA) (kind : MatchKind) (input : Input) (anch : Bool) (k : Nat) (S : State)
    (mat : Option HalfMatch) (th : List (StateID × Nat)) (rs : Option Nat)
    (sparses : SparseSets) (stack : Stack)
    (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT) (hpre : nfa.PrefixShape) (hsum : nfa.LookSummary)
    (hrev : nfa.reverse = false) (hkind : kind = .leftmostFirst) (hv : input.ValidH) (hno : input.anchored = .no)
    (hsa : nfa.StartsAnchored)
    (hanch : anch = nfa.isAlwaysStartAnchored) (hk : k < input.end)
    (hq : nfa.lookSetAny.containsWordUnicode = true →
      input.haystack[k]! < 0x80 ∧ (k + 1 < input.haystack.size → input.haystack[k + 1]! < 0x80))
    (hs1 : sparses.set1.Wf nfa.states.size) (hs2 : sparses.set2.Wf nfa.states.size) (hstack : stack.items = #[])
    (hrep : Rep nfa input anch k S mat th rs) :
    (next nfa kind sparses stack S (unitAt input.haystack k) StateBuilderEmpty.new).2.1.set1.Wf nfa.states.size ∧
      (next nfa kind sparses stack S (unitAt input.haystack k) StateBuilderEmpty.new).2.1.set2.Wf nfa.states.size ∧
      (next nfa kind sparses stack S (unitAt input.haystack k) StateBuilderEmpty.new).2.2.items = #[] ∧
      ∃ th' rs', Rep nfa input anch (k + 1) (next nfa kind sparses stack S (unitAt input.haystack k) StateBuilderEmpty.new).1.toState
        (if (next nfa kind sparses stack S (unitAt input.haystack k) StateBuilderEmpty.new).1.toState.isMatch then
          some (HalfMatch.new
            ((next nfa kind sparses stack S (unitAt input.haystack k) StateBuilderEmpty.new).1.toState.matchPattern 0) k)
         else mat) th' rs' := by
  have hksz : k < input.haystack.size := Nat.lt_of_lt_of_le hk hv.end_le
  have hu : unitAt input.haystack k = .u8 input.haystack[k]! := unitAt_eq _ _ hksz
  have hhs : input.haystackStart ≤ k := Nat.le_trans hv.hs_le hrep.pos_range.1
  refine next_head nfa kind sparses stack S (unitAt input.haystack k) StateBuilderEmpty.new
    (fun r => r.2.1.set1.Wf nfa.states.size ∧ r.2.1.set2.Wf nfa.states.size ∧ r.2.2.items = #[] ∧
      ∃ th' rs', Rep nfa input anch (k + 1) r.1.toState (matAfter r.1.toState k mat) th' rs')
    hwf hsz hrep.ok hs1 hs2 hstack ?_
  intro s1 s2 stk h1 h2 h2e hstk hmem
  obtain ⟨b, hb⟩ : ∃ b, input.haystack[k]! = b := ⟨_, rfl⟩
  rw [hu, hb]
  obtain ⟨hS'ok0, hset1, hset2, hstk', hids0, hM0, hP0⟩ := nextTail_state nfa kind (.u8 b) s1 s2 stk hwf hsz hkind h1 h2 hstk
  have hflags := nextTail_flags nfa kind b hrev s1 s2 stk
  obtain ⟨S', hS'⟩ : ∃ S', S' = tailState nfa kind b s1 s2 stk := ⟨_, rfl⟩
  have e : (nextTail nfa kind (.u8 b) StateBuilderEmpty.new s1 s2 stk).1.toState = S' := hS'.symm
  rw [e]
  have hS'ok : S'.Ok nfa := by rw [hS']; exact hS'ok0
  have hids : S'.decode.ids = (SparseSet.members (nextTail nfa kind (.u8 b) StateBuilderEmpty.new s1 s2 stk).2.1.set2).filter
      (fun q => nfa.isCaptureState q = false) := by rw [hS']; exact hids0
  have hM : S'.isMatch = ((SparseSet.members s1).find? nfa.isMatchState).isSome := by rw [hS']; exact hM0
  have hP : ∀ m pid, (SparseSet.members s1).find? nfa.isMatchState = some m → nfa.state m = .match pid →
      S'.matchPattern 0 = pid := by rw [hS']; exact hP0
  have hlook : LookOk nfa input (k + 1) S' := by
    subst hS'
    refine look_step nfa input k _ hsum hrev hhs hksz hq ?_
    rw [hb]; exact hflags
  obtain ⟨th', hids', hthr', hcl', hstep'⟩ : ∃ th' : List (StateID × Nat),
      (recomp nfa S' (unitAt input.haystack (k + 1))).filter
          (fun q => !nfa.isPrefixState q && !nfa.isCaptureState q) = th'.map (·.1) ∧
        nfa.Threads input (k + 1) th' ∧
        nfa.EpsClosedNC input.haystack input.haystackStart (k + 1) (th'.map (·.1)) ∧
        StepOf nfa input k (recomp nfa S (unitAt input.haystack k)) th th' := by
    rcases (recomp_blocks nfa S' (unitAt input.haystack (k + 1)) hwf hsz hS'ok).2.2.2 with hc | ⟨hc1, hc2, _⟩
    · exact next_th_same nfa kind input anch k S mat th rs b s1 s2 stk S' hS' hwf hsz hpre hsum hkind hrev hv hk hb hq
        h1 h2 h2e hstk hmem hrep hc
    · exact next_th_grow nfa kind input anch k S mat th rs b s1 s2 stk S' hS' hwf hsz hpre hsum hkind hrev hv hk hb hq
        h1 h2 h2e hstk hmem hrep ⟨hc1, hc2⟩
  obtain ⟨halive, hplast, hnopre⟩ := next_prefix nfa kind input anch k S mat th rs b s1 s2 stk S' hS' hwf hsz hpre hsum
    hkind hrev hv hanch hk hb h1 h2 h2e hstk hmem hrep
  have hcov := next_covers nfa input anch k S mat th th' rs hwf hsz hpre hanch hk hrep hstep'
  obtain ⟨hrecord, hacc⟩ := next_record nfa input anch k S mat th th' rs S' hwf hsz hpre hv hno hsa hanch hk hrep hstep'
    (by rw [hM, hmem]) (fun m pid hm1 hm2 => hP m pid (by rw [hmem]; exact hm1) hm2)
  refine ⟨?_, hset2, hstk', th', rsAfter nfa th rs, ?_⟩
  · rw [hset1]; exact h1
  · have hpr := hrep.pos_range
    exact { pos_range := ⟨by omega, by omega⟩, ok := hS'ok, ids := hids', alive := halive, threads := hthr',
            closed := hcl', record := hrecord, covers := hcov, look := hlook, accounted := hacc,
            prefix_last := hplast, noprefix := hnopre }

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.next_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms next_rep

end Leangrep.RegexAutomata.Util.Determinize

namespace Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexAutomata (StateID PatternID MatchKind)
open Leangrep.RegexSyntax.Hir (LookSet)
open Leangrep.RegexAutomata.Nfa.Thompson (NFA)
open Leangrep.RegexAutomata.Util (SparseSet SparseSets)
open Leangrep.RegexAutomata.Util.Start (Start StartByteMap)
open Leangrep.RegexAutomata.Util.Look (LookMatcher)

/-! ## `start_look` (PLAN.md P20.17e2): the start state's look-around facts are right at `input.start`

The builder `setLookbehindFromStart` makes depends on the byte before the search (through `StartByteMap`) or on the
haystack's start. `sbm_get` gives the map's value for every byte (the 256 entries are `M0`, a closed array, then the
line terminator's entry), `flags_byte` and `flags_text` say what the builder's two flags and `lookHave` are (`SxQ`: a
builder with an `SxI` description satisfying a predicate; the `if`s of `setLookbehindFromStart` and the setters are
walked backwards, as `sls_ex` does, by `flags_arms`). The start builder's `lookHave` differs from `behindLook` outside
`lookSetAny` (an LF look makes `.lineLF` insert `startCRLF`), so `look_step` (P20.17b1) does not apply as it stands:
`look_step2` is a copy of it whose flag hypothesis is that agreement on `lookSetAny` only, and `look_text` is the
same for the haystack's start. -/

def M0 : Array Start := Id.run do
  let mut map := Array.replicate 256 Start.nonWordByte
  map := map.set! '\n'.toNat .lineLF
  map := map.set! '\r'.toNat .lineCR
  map := map.set! '_'.toNat .wordByte
  for (lo, hi) in [('0', '9'), ('A', 'Z'), ('a', 'z')] do
    for b in [lo.toNat:hi.toNat + 1] do
      map := map.set! b .wordByte
  return map

theorem new_eq (lm : LookMatcher) : StartByteMap.new lm =
    ⟨if lm.getLineTerminator != '\r'.toUInt8 && lm.getLineTerminator != '\n'.toUInt8
      then M0.set! lm.getLineTerminator.toNat .customLineTerminator else M0⟩ := by
  unfold StartByteMap.new M0
  by_cases h : (lm.getLineTerminator != '\r'.toUInt8 && lm.getLineTerminator != '\n'.toUInt8) = true
  · simp only [h, ite_true]; rfl
  · simp only [h]; rfl



def F0 (b : UInt8) : Start :=
  if Leangrep.RegexSyntax.isWordByte b then .wordByte else if b == '\n'.toUInt8 then .lineLF
  else if b == '\r'.toUInt8 then .lineCR else .nonWordByte

theorem M0_size : M0.size = 256 := by decide +kernel

theorem start_asU8_inj {a b : Start} (h : a.asU8 = b.asU8) : a = b := by
  cases a <;> cases b <;> simp_all [Start.asU8]

theorem M0_get_all : (List.range 256).all (fun i => M0[i]!.asU8 == (F0 i.toUInt8).asU8) = true := by decide +kernel

theorem M0_get (b : UInt8) : M0[b.toNat]! = F0 b := by
  have := List.all_eq_true.mp M0_get_all b.toNat (List.mem_range.mpr b.toNat_lt)
  simp only [beq_iff_eq, UInt8.ofNat_toNat] at this
  exact start_asU8_inj this

theorem sbm_get (lm : LookMatcher) (b : UInt8) : (StartByteMap.new lm).get b =
    if (lm.getLineTerminator != '\r'.toUInt8 && lm.getLineTerminator != '\n'.toUInt8 && b == lm.getLineTerminator) = true
      then .customLineTerminator else F0 b := by
  rw [new_eq]
  simp only [StartByteMap.get]
  by_cases h : (lm.getLineTerminator != '\r'.toUInt8 && lm.getLineTerminator != '\n'.toUInt8) = true
  · simp only [h, ite_true, Array.set!_eq_setIfInBounds, Bool.true_and]
    have hb : b.toNat < (M0.setIfInBounds lm.getLineTerminator.toNat Start.customLineTerminator).size := by
      simp only [Array.size_setIfInBounds]; rw [M0_size]; exact b.toNat_lt
    rw [getElem!_pos (M0.setIfInBounds lm.getLineTerminator.toNat Start.customLineTerminator) b.toNat hb,
      Array.getElem_setIfInBounds (by rw [M0_size]; exact b.toNat_lt)]
    by_cases e : b == lm.getLineTerminator
    · have : lm.getLineTerminator.toNat = b.toNat := by simp at e; rw [e]
      simp [this, e]
    · have : ¬ lm.getLineTerminator.toNat = b.toNat := by
        intro h2; apply e; simp; exact (UInt8.toNat_inj.mp h2.symm)
      have hb' : b.toNat < M0.size := by rw [M0_size]; exact b.toNat_lt
      rw [← getElem!_pos M0 b.toNat hb']
      simp [this, e, M0_get]
  · have h' : (lm.getLineTerminator != '\r'.toUInt8 && lm.getLineTerminator != '\n'.toUInt8 && b == lm.getLineTerminator) = false := by
      revert h; cases (lm.getLineTerminator != '\r'.toUInt8 && lm.getLineTerminator != '\n'.toUInt8) <;> simp
    simp only [h, Bool.false_eq_true, ite_false]
    exact M0_get b

/-- A builder with an `SxI` description satisfying `P`. -/
def SxQ (b : StateBuilderMatches) (P : Bool → Bool → LookSet → Prop) : Prop :=
  ∃ fw hc lh, SxI b fw hc lh ∧ P fw hc lh

theorem SxQ_new {P : Bool → Bool → LookSet → Prop} (h : P false false LookSet.empty) :
    SxQ StateBuilderEmpty.new.intoMatches P := ⟨_, _, _, SxI_new, h⟩

theorem SxQ_LH {b : StateBuilderMatches} {P : Bool → Bool → LookSet → Prop} (f : LookSet → LookSet)
    (h : SxQ b (fun fw hc lh => P fw hc (f lh))) : SxQ (b.setLookHave f) P := by
  obtain ⟨fw, hc, lh, h1, h2⟩ := h; exact ⟨_, _, _, SxI_setLH f h1, h2⟩

theorem SxQ_FW {b : StateBuilderMatches} {P : Bool → Bool → LookSet → Prop}
    (h : SxQ b (fun _ hc lh => P true hc lh)) : SxQ b.setIsFromWord P := by
  obtain ⟨fw, hc, lh, h1, h2⟩ := h; exact ⟨_, _, _, SxI_setFW h1, h2⟩

theorem SxQ_HC {b : StateBuilderMatches} {P : Bool → Bool → LookSet → Prop}
    (h : SxQ b (fun fw _ lh => P fw true lh)) : SxQ b.setIsHalfCrlf P := by
  obtain ⟨fw, hc, lh, h1, h2⟩ := h; exact ⟨_, _, _, SxI_setHC h1, h2⟩

theorem SxQ_ite (c : Prop) [Decidable c] {a b : StateBuilderMatches} {P : Bool → Bool → LookSet → Prop}
    (ha : c → SxQ a P) (hb : ¬ c → SxQ b P) : SxQ (if c then a else b) P := by
  split
  · exact ha ‹_›
  · exact hb ‹_›

def FlagsFor (nfa : NFA) (b : UInt8) (fw hc : Bool) (lh : LookSet) : Prop :=
  fw = (nfa.lookSetAny.containsWord && RegexSyntax.isWordByte b) ∧
  hc = (nfa.lookSetAny.containsAnchorCrlf && b == '\r'.toUInt8) ∧
  ∀ l, nfa.lookSetAny.contains l = true → lh.contains l = (behindLook nfa b).contains l

theorem wb_n : RegexSyntax.isWordByte '\n'.toUInt8 = false := by decide
theorem wb_r : RegexSyntax.isWordByte '\r'.toUInt8 = false := by decide
theorem beq_nr : ('\n'.toUInt8 == '\r'.toUInt8) = false := by decide
theorem beq_rn : ('\r'.toUInt8 == '\n'.toUInt8) = false := by decide

theorem look_gates (nfa : NFA) (l : RegexSyntax.Hir.Look) (hl : nfa.lookSetAny.contains l = true) :
    ((l = .startLF ∨ l = .endLF ∨ l = .startCRLF ∨ l = .endCRLF) → nfa.lookSetAny.containsAnchorLine = true) ∧
    ((l = .startCRLF ∨ l = .endCRLF) → nfa.lookSetAny.containsAnchorCrlf = true) ∧
    ((l = .wordAscii ∨ l = .wordAsciiNegate ∨ l = .wordStartAscii ∨ l = .wordEndAscii ∨
      l = .wordStartHalfAscii ∨ l = .wordEndHalfAscii ∨ l = .wordUnicode ∨ l = .wordUnicodeNegate ∨ l = .wordStartUnicode ∨ l = .wordEndUnicode ∨
      l = .wordStartHalfUnicode ∨ l = .wordEndHalfUnicode) → nfa.lookSetAny.containsWord = true) ∧
    ((l = .start ∨ l = .end) → nfa.lookSetAny.containsAnchorHaystack = true) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; rcases h with rfl | rfl | rfl | rfl <;> simp [LookSet.containsAnchorLine, hl]
  · intro h; rcases h with rfl | rfl <;> simp [LookSet.containsAnchorCrlf, hl]
  · intro h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [LookSet.containsWord, LookSet.containsWordAscii, LookSet.containsWordUnicode, hl]
  · intro h; rcases h with rfl | rfl <;> simp [LookSet.containsAnchorHaystack, hl]


/-- Closes the goals the arms of `setLookbehindFromStart` leave (a copy of the arm's flags, per branch). -/
macro "flags_arms" hrev:ident : tactic => `(tactic| (
  have hn : ∀ P, P false false LookSet.empty → SxQ StateBuilderEmpty.new.intoMatches P := fun P h => SxQ_new h
  unfold setLookbehindFromStart
  generalize StateBuilderEmpty.new.intoMatches = b0 at hn ⊢
  simp only [Id.run, pure, NFA.isReverse, $hrev:ident, Bool.false_eq_true, ↓reduceIte]
  repeat' first
    | refine SxQ_ite _ (fun _ => ?_) (fun _ => ?_)
    | refine SxQ_LH _ ?_
    | refine SxQ_FW ?_
    | refine SxQ_HC ?_
    | refine hn _ ?_
  all_goals
    unfold FlagsFor
    refine ⟨?_, ?_, fun l hl => ?_⟩
    · simp_all [wb_n, wb_r, beq_nr, beq_rn]
    · simp_all [wb_n, wb_r, beq_nr, beq_rn]
    · obtain ⟨hcl, hcc, hcw, hca⟩ := look_gates _ l hl
      simp only [behindLook, NFA.isReverse, $hrev:ident, contains_ite_ls, contains_insert_dec, contains_empty]
      generalize (NFA.lookSetAny _).containsAnchorLine = cl at *
      generalize (NFA.lookSetAny _).containsAnchorCrlf = cc at *
      generalize (NFA.lookSetAny _).containsWord = cw at *
      generalize (NFA.lookMatcher _).getLineTerminator = lt at *
      cases l <;> simp_all [wb_n, wb_r, beq_nr, beq_rn]
      all_goals first | done | (intro h; subst h; simp_all)))

theorem flags_lineLF (nfa : NFA) (hrev : nfa.reverse = false) :
    SxQ (setLookbehindFromStart nfa .lineLF StateBuilderEmpty.new.intoMatches) (FlagsFor nfa '\n'.toUInt8) := by
  flags_arms hrev

theorem flags_lineCR (nfa : NFA) (hrev : nfa.reverse = false) :
    SxQ (setLookbehindFromStart nfa .lineCR StateBuilderEmpty.new.intoMatches) (FlagsFor nfa '\r'.toUInt8) := by
  flags_arms hrev

theorem flags_nonWordByte (nfa : NFA) (hrev : nfa.reverse = false) (b : UInt8)
    (hw : RegexSyntax.isWordByte b = false) (hn : (b == '\n'.toUInt8) = false) (hr : (b == '\r'.toUInt8) = false)
    (hlt : (b == nfa.lookMatcher.getLineTerminator) = false) :
    SxQ (setLookbehindFromStart nfa .nonWordByte StateBuilderEmpty.new.intoMatches) (FlagsFor nfa b) := by
  flags_arms hrev

theorem flags_wordByte (nfa : NFA) (hrev : nfa.reverse = false) (b : UInt8)
    (hw : RegexSyntax.isWordByte b = true) (hn : (b == '\n'.toUInt8) = false) (hr : (b == '\r'.toUInt8) = false)
    (hlt : (b == nfa.lookMatcher.getLineTerminator) = false) :
    SxQ (setLookbehindFromStart nfa .wordByte StateBuilderEmpty.new.intoMatches) (FlagsFor nfa b) := by
  flags_arms hrev

theorem flags_custom (nfa : NFA) (hrev : nfa.reverse = false) (b : UInt8)
    (hb : b = nfa.lookMatcher.getLineTerminator) (hn : (b == '\n'.toUInt8) = false) (hr : (b == '\r'.toUInt8) = false) :
    SxQ (setLookbehindFromStart nfa .customLineTerminator StateBuilderEmpty.new.intoMatches) (FlagsFor nfa b) := by
  subst hb
  flags_arms hrev

/-- `lookHave` of the start builder at the haystack's start. -/
def textLook (nfa : NFA) : LookSet :=
  let h := LookSet.empty
  let h := if nfa.lookSetAny.containsAnchorHaystack then h.insert .start else h
  let h := if nfa.lookSetAny.containsAnchorLine then (h.insert .startLF).insert .startCRLF else h
  if nfa.lookSetAny.containsWord then (h.insert .wordStartHalfAscii).insert .wordStartHalfUnicode else h

theorem flags_text (nfa : NFA) :
    SxQ (setLookbehindFromStart nfa .text StateBuilderEmpty.new.intoMatches)
      (fun fw hc lh => fw = false ∧ hc = false ∧ lh = textLook nfa) := by
  have hn : ∀ P, P false false LookSet.empty → SxQ StateBuilderEmpty.new.intoMatches P := fun P h => SxQ_new h
  unfold setLookbehindFromStart
  generalize StateBuilderEmpty.new.intoMatches = b0 at hn ⊢
  simp only [Id.run, pure]
  repeat' first
    | refine SxQ_ite _ (fun _ => ?_) (fun _ => ?_)
    | refine SxQ_LH _ ?_
    | refine SxQ_FW ?_
    | refine SxQ_HC ?_
    | refine hn _ ?_
  all_goals
    simp only [textLook]
    simp_all

theorem look_step2 (nfa : NFA) (input : Input) (k : Nat) (B : State) (hsum : nfa.LookSummary)
    (hrev : nfa.reverse = false) (hhs : input.haystackStart ≤ k) (hk : k < input.haystack.size)
    (hq : nfa.lookSetAny.containsWordUnicode = true →
      input.haystack[k]! < 0x80 ∧ (k + 1 < input.haystack.size → input.haystack[k + 1]! < 0x80))
    (hflags : B.lookNeed.isEmpty = false →
      B.isFromWord = (nfa.lookSetAny.containsWord && RegexSyntax.isWordByte input.haystack[k]!) ∧
        B.isHalfCrlf = (nfa.lookSetAny.containsAnchorCrlf && input.haystack[k]! == '\r'.toUInt8) ∧
        ∀ l, nfa.lookSetAny.contains l = true →
          B.lookHave.contains l = (behindLook nfa input.haystack[k]!).contains l) :
    LookOk nfa input (k + 1) B := by
  intro hne l hl
  obtain ⟨hFW, hHC, hLH⟩ := hflags hne
  have hLH := hLH l hl
  unfold lookAfter
  simp only [Id.run, pure, NFA.isReverse, hrev, hLH, hFW, hHC, behindLook, contains_ite_id, contains_ite_ls, contains_insert_dec, contains_empty]
  have hst : input.haystackStart < k + 1 := by omega
  unfold LookMatcher.«matches»
  have hb0 : input.haystack[k]! = input.haystack[k] := by simp [getElem!_pos, hk]
  rw [hb0] at hq hFW hHC hLH ⊢
  have hcl : (l = .startLF ∨ l = .endLF ∨ l = .startCRLF ∨ l = .endCRLF) →
      nfa.lookSetAny.containsAnchorLine = true := by
    intro h; rcases h with rfl | rfl | rfl | rfl <;> simp [LookSet.containsAnchorLine, hl]
  have hcc : (l = .startCRLF ∨ l = .endCRLF) → nfa.lookSetAny.containsAnchorCrlf = true := by
    intro h; rcases h with rfl | rfl <;> simp [LookSet.containsAnchorCrlf, hl]
  have hcu : (l = .wordUnicode ∨ l = .wordUnicodeNegate ∨ l = .wordStartUnicode ∨ l = .wordEndUnicode ∨
      l = .wordStartHalfUnicode ∨ l = .wordEndHalfUnicode) → nfa.lookSetAny.containsWordUnicode = true := by
    intro h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [LookSet.containsWordUnicode, hl]
  have hcw : (l = .wordAscii ∨ l = .wordAsciiNegate ∨ l = .wordStartAscii ∨ l = .wordEndAscii ∨
      l = .wordStartHalfAscii ∨ l = .wordEndHalfAscii ∨ l = .wordUnicode ∨ l = .wordUnicodeNegate ∨ l = .wordStartUnicode ∨ l = .wordEndUnicode ∨
      l = .wordStartHalfUnicode ∨ l = .wordEndHalfUnicode) → nfa.lookSetAny.containsWord = true := by
    intro h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [LookSet.containsWord, LookSet.containsWordAscii, LookSet.containsWordUnicode, hl]
  clear hl hLH hFW hHC hsum hb0 hne
  generalize nfa.lookSetAny.containsAnchorLine = cl at *
  generalize nfa.lookSetAny.containsAnchorCrlf = cc at *
  generalize nfa.lookSetAny.containsWordUnicode = cwu at *
  generalize nfa.lookSetAny.containsWord = cw at *
  generalize hlt : nfa.lookMatcher.getLineTerminator = lt
  by_cases hk1 : k + 1 < input.haystack.size
  · have hu : unitAt input.haystack (k + 1) = .u8 input.haystack[k+1] := by simp [unitAt, hk1]
    have hb1 : input.haystack[k+1]! = input.haystack[k+1] := by simp [getElem!_pos, hk1]
    rw [hu]
    rw [hb1] at hq
    have hlt' : nfa.lookMatcher.lineterm = lt := hlt
    have hk1' : ¬ input.haystack.size ≤ k + 1 := by omega
    have hB : cwu = true → Util.Look.IsWordChar.before input.haystack (k + 1) input.haystackStart =
        if RegexSyntax.isWordByte input.haystack[k] then 1 else 0 := fun h =>
      before_k1 _ _ _ hhs hk (hq h).1
    have hA : cwu = true → Util.Look.IsWordChar.after input.haystack (k + 1) =
        if RegexSyntax.isWordByte input.haystack[k + 1] then 1 else 0 := fun h =>
      after_k1 _ _ hk1 ((hq h).2 hk1)
    cases l <;> simp [Alphabet.Unit.isByte, Alphabet.Unit.isWordByte, Alphabet.Unit.isEoi, Alphabet.Unit.asU8, Alphabet.Unit.asEoi,
       LookMatcher.isStart, LookMatcher.isEnd, LookMatcher.isStartLf, LookMatcher.isEndLf, LookMatcher.isStartCrlf, LookMatcher.isEndCrlf, LookMatcher.getLineTerminator, LookMatcher.isWordAscii, LookMatcher.isWordAsciiNegate, LookMatcher.isWordStartAscii, LookMatcher.isWordEndAscii, LookMatcher.isWordStartHalfAscii, LookMatcher.isWordEndHalfAscii,
       LookMatcher.isWordUnicode, LookMatcher.isWordUnicodeNegate, LookMatcher.isWordStartUnicode, LookMatcher.isWordEndUnicode, LookMatcher.isWordStartHalfUnicode, LookMatcher.isWordEndHalfUnicode,
       Util.Look.IsWordChar.rev, Util.Look.IsWordChar.fwd, hB, hA, hk1', 
       hlt', hhs, hst, hk, hk1, Nat.ne_of_gt, Nat.ne_of_lt, hcl, hcc, hcu, hcw] at hq ⊢
    all_goals first
      | done
      | (generalize RegexSyntax.isWordByte input.haystack[k] = w0
         generalize RegexSyntax.isWordByte input.haystack[k + 1] = w1
         cases w0 <;> cases w1 <;> simp)
      | (by_cases h1 : input.haystack[k] = '\r'.toUInt8 <;> by_cases h2 : input.haystack[k + 1] = '\n'.toUInt8 <;> simp [h1, h2])
  · have hke : input.haystack.size = k + 1 := by omega
    have hu : unitAt input.haystack (k + 1) = .eoi 0 := by simp [unitAt, hk1]
    rw [hu]
    have hlt' : nfa.lookMatcher.lineterm = lt := hlt
    have hA : cwu = true → Util.Look.IsWordChar.after input.haystack (k + 1) = 0 := fun h =>
      after_end _ _ hk1
    have hB : cwu = true → Util.Look.IsWordChar.before input.haystack (k + 1) input.haystackStart =
        if RegexSyntax.isWordByte input.haystack[k] then 1 else 0 := fun h =>
      before_k1 _ _ _ hhs hk (hq h).1
    cases l <;> simp [hke, Alphabet.Unit.isByte, Alphabet.Unit.isWordByte, Alphabet.Unit.isEoi, Alphabet.Unit.asU8, Alphabet.Unit.asEoi,
       LookMatcher.isStart, LookMatcher.isEnd, LookMatcher.isStartLf, LookMatcher.isEndLf, LookMatcher.isStartCrlf, LookMatcher.isEndCrlf, LookMatcher.isWordAscii, LookMatcher.isWordAsciiNegate, LookMatcher.isWordStartAscii, LookMatcher.isWordEndAscii, LookMatcher.isWordStartHalfAscii, LookMatcher.isWordEndHalfAscii,
       LookMatcher.isWordUnicode, LookMatcher.isWordUnicodeNegate, LookMatcher.isWordStartUnicode, LookMatcher.isWordEndUnicode, LookMatcher.isWordStartHalfUnicode, LookMatcher.isWordEndHalfUnicode,
       Util.Look.IsWordChar.rev, Util.Look.IsWordChar.fwd, hB, hA, 
       hlt', hhs, hst, hk, Nat.ne_of_gt, Nat.ne_of_lt, hcl, hcc, hcu, hcw] at hq ⊢
    all_goals first
      | done
      | exact or_comm
      | (generalize RegexSyntax.isWordByte input.haystack[k] = w0
         cases w0 <;> simp)

theorem look_text (nfa : NFA) (input : Input) (B : State) (hsum : nfa.LookSummary)
    (hrev : nfa.reverse = false) (hle : input.haystackStart ≤ input.haystack.size)
    (hq : nfa.lookSetAny.containsWordUnicode = true →
      input.haystackStart < input.haystack.size → input.haystack[input.haystackStart]! < 0x80)
    (hflags : B.lookNeed.isEmpty = false →
      B.isFromWord = false ∧ B.isHalfCrlf = false ∧ B.lookHave = textLook nfa) :
    LookOk nfa input input.haystackStart B := by
  intro hne l hl
  obtain ⟨hFW, hHC, hLH⟩ := hflags hne
  unfold lookAfter
  simp only [Id.run, pure, NFA.isReverse, hrev, hLH, hFW, hHC, textLook, contains_ite_id, contains_ite_ls, contains_insert_dec, contains_empty]
  unfold LookMatcher.«matches»
  have hB0 : Util.Look.IsWordChar.before input.haystack input.haystackStart input.haystackStart = 0 := by
    simp [Util.Look.IsWordChar.before]
  have hcl : (l = .startLF ∨ l = .endLF ∨ l = .startCRLF ∨ l = .endCRLF) →
      nfa.lookSetAny.containsAnchorLine = true := by
    intro h; rcases h with rfl | rfl | rfl | rfl <;> simp [LookSet.containsAnchorLine, hl]
  have hcc : (l = .startCRLF ∨ l = .endCRLF) → nfa.lookSetAny.containsAnchorCrlf = true := by
    intro h; rcases h with rfl | rfl <;> simp [LookSet.containsAnchorCrlf, hl]
  have hcu : (l = .wordUnicode ∨ l = .wordUnicodeNegate ∨ l = .wordStartUnicode ∨ l = .wordEndUnicode ∨
      l = .wordStartHalfUnicode ∨ l = .wordEndHalfUnicode) → nfa.lookSetAny.containsWordUnicode = true := by
    intro h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [LookSet.containsWordUnicode, hl]
  have hcw : (l = .wordAscii ∨ l = .wordAsciiNegate ∨ l = .wordStartAscii ∨ l = .wordEndAscii ∨
      l = .wordStartHalfAscii ∨ l = .wordEndHalfAscii ∨ l = .wordUnicode ∨ l = .wordUnicodeNegate ∨ l = .wordStartUnicode ∨ l = .wordEndUnicode ∨
      l = .wordStartHalfUnicode ∨ l = .wordEndHalfUnicode) → nfa.lookSetAny.containsWord = true := by
    intro h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [LookSet.containsWord, LookSet.containsWordAscii, LookSet.containsWordUnicode, hl]
  have hch : (l = .start ∨ l = .end) → nfa.lookSetAny.containsAnchorHaystack = true := by
    intro h; rcases h with rfl | rfl <;> simp [LookSet.containsAnchorHaystack, hl]
  clear hl hLH hFW hHC hsum hne
  generalize nfa.lookSetAny.containsAnchorLine = cl at *
  generalize nfa.lookSetAny.containsAnchorCrlf = cc at *
  generalize nfa.lookSetAny.containsWordUnicode = cwu at *
  generalize nfa.lookSetAny.containsWord = cw at *
  generalize nfa.lookSetAny.containsAnchorHaystack = ch at *
  generalize hlt : nfa.lookMatcher.getLineTerminator = lt
  have hlt' : nfa.lookMatcher.lineterm = lt := hlt
  by_cases hk1 : input.haystackStart < input.haystack.size
  · have hu : unitAt input.haystack input.haystackStart = .u8 input.haystack[input.haystackStart] := by simp [unitAt, hk1]
    have hb1 : input.haystack[input.haystackStart]! = input.haystack[input.haystackStart] := by simp [getElem!_pos, hk1]
    rw [hu]
    rw [hb1] at hq
    have hA : cwu = true → Util.Look.IsWordChar.after input.haystack input.haystackStart =
        if RegexSyntax.isWordByte input.haystack[input.haystackStart] then 1 else 0 := fun h => by
      unfold Util.Look.IsWordChar.after
      simp [hk1, (hq h hk1)]
    have hne1 : ¬ input.haystackStart = input.haystack.size := by omega
    cases l <;> simp [hne1, Alphabet.Unit.isByte, Alphabet.Unit.isWordByte, Alphabet.Unit.isEoi, Alphabet.Unit.asU8, Alphabet.Unit.asEoi,
       LookMatcher.isStart, LookMatcher.isEnd, LookMatcher.isStartLf, LookMatcher.isEndLf, LookMatcher.isStartCrlf, LookMatcher.isEndCrlf, LookMatcher.getLineTerminator, LookMatcher.isWordAscii, LookMatcher.isWordAsciiNegate, LookMatcher.isWordStartAscii, LookMatcher.isWordEndAscii, LookMatcher.isWordStartHalfAscii, LookMatcher.isWordEndHalfAscii,
       LookMatcher.isWordUnicode, LookMatcher.isWordUnicodeNegate, LookMatcher.isWordStartUnicode, LookMatcher.isWordEndUnicode, LookMatcher.isWordStartHalfUnicode, LookMatcher.isWordEndHalfUnicode,
       Util.Look.IsWordChar.rev, Util.Look.IsWordChar.fwd, hB0, hA, hlt', hk1, hcl, hcc, hcu, hcw, hch] at hq ⊢
    all_goals first
      | done
      | (generalize RegexSyntax.isWordByte input.haystack[input.haystackStart] = w1
         cases w1 <;> cases cw <;> simp_all)
  · have hke : input.haystack.size = input.haystackStart := by omega
    have hu : unitAt input.haystack input.haystackStart = .eoi 0 := by simp [unitAt, hk1]
    rw [hu]
    have hA : cwu = true → Util.Look.IsWordChar.after input.haystack input.haystackStart = 0 := fun h =>
      after_end _ _ hk1
    cases l <;> simp [hke, Alphabet.Unit.isByte, Alphabet.Unit.isWordByte, Alphabet.Unit.isEoi, Alphabet.Unit.asU8, Alphabet.Unit.asEoi,
       LookMatcher.isStart, LookMatcher.isEnd, LookMatcher.isStartLf, LookMatcher.isEndLf, LookMatcher.isStartCrlf, LookMatcher.isEndCrlf, LookMatcher.getLineTerminator, LookMatcher.isWordAscii, LookMatcher.isWordAsciiNegate, LookMatcher.isWordStartAscii, LookMatcher.isWordEndAscii, LookMatcher.isWordStartHalfAscii, LookMatcher.isWordEndHalfAscii,
       LookMatcher.isWordUnicode, LookMatcher.isWordUnicodeNegate, LookMatcher.isWordStartUnicode, LookMatcher.isWordEndUnicode, LookMatcher.isWordStartHalfUnicode, LookMatcher.isWordEndHalfUnicode,
       Util.Look.IsWordChar.rev, Util.Look.IsWordChar.fwd, hB0, hA, hlt', hcl, hcc, hcu, hcw, hch] at hq ⊢
    all_goals first
      | done
      | simp_all

theorem flags_byte (nfa : NFA) (hrev : nfa.reverse = false) (b : UInt8) :
    SxQ (setLookbehindFromStart nfa ((StartByteMap.new nfa.lookMatcher).get b) StateBuilderEmpty.new.intoMatches)
      (FlagsFor nfa b) := by
  rw [sbm_get]
  by_cases h1 : (nfa.lookMatcher.getLineTerminator != '\r'.toUInt8 && nfa.lookMatcher.getLineTerminator != '\n'.toUInt8 &&
      b == nfa.lookMatcher.getLineTerminator) = true
  · rw [ite_eq_left h1]
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h1
    obtain ⟨⟨h2, h3⟩, h4⟩ := h1
    refine flags_custom nfa hrev b h4 ?_ ?_
    · rw [h4]; simpa using h3
    · rw [h4]; simpa using h2
  · rw [ite_eq_right h1]
    have hlt : ∀ x : UInt8, (x == '\n'.toUInt8) = false → (x == '\r'.toUInt8) = false →
        (b == nfa.lookMatcher.getLineTerminator) = true → b = x → False := by
      intro x hx1 hx2 hb hbx
      apply h1
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hb ⊢
      refine ⟨⟨?_, ?_⟩, hb⟩
      · intro h; rw [← hb] at h; rw [h] at hbx; subst hbx; simp at hx2
      · intro h; rw [← hb] at h; rw [h] at hbx; subst hbx; simp at hx1
    unfold F0
    by_cases hw : RegexSyntax.isWordByte b = true
    · rw [ite_eq_left hw]
      have hn : (b == '\n'.toUInt8) = false := by
        cases e : (b == '\n'.toUInt8)
        · rfl
        · simp at e; subst e; rw [wb_n] at hw; exact absurd hw (by simp)
      have hr : (b == '\r'.toUInt8) = false := by
        cases e : (b == '\r'.toUInt8)
        · rfl
        · simp at e; subst e; rw [wb_r] at hw; exact absurd hw (by simp)
      refine flags_wordByte nfa hrev b hw hn hr ?_
      cases e : (b == nfa.lookMatcher.getLineTerminator)
      · rfl
      · exact (hlt b hn hr e rfl).elim
    · rw [ite_eq_right hw]
      by_cases hn : (b == '\n'.toUInt8) = true
      · rw [ite_eq_left hn]; simp at hn; subst hn; exact flags_lineLF nfa hrev
      · rw [ite_eq_right hn]
        by_cases hr : (b == '\r'.toUInt8) = true
        · rw [ite_eq_left hr]; simp at hr; subst hr; exact flags_lineCR nfa hrev
        · rw [ite_eq_right hr]
          have hn' : (b == '\n'.toUInt8) = false := by simpa using hn
          have hr' : (b == '\r'.toUInt8) = false := by simpa using hr
          refine flags_nonWordByte nfa hrev b (by simpa using hw) hn' hr' ?_
          cases e : (b == nfa.lookMatcher.getLineTerminator)
          · rfl
          · exact (hlt b hn' hr' e rfl).elim

theorem start_look (nfa : NFA) (input : Input) (nfaStartId : StateID) (stack : Stack) (set : SparseSet)
    (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT) (hsum : nfa.LookSummary)
    (hrev : nfa.reverse = false) (hv : input.ValidH) (hse : input.start ≤ input.end) (hid : nfaStartId.asUsize < nfa.states.size)
    (hset : set.Wf nfa.states.size) (hstack : stack.items = #[])
    (hq : nfa.lookSetAny.containsWordUnicode = true →
      (input.start < input.haystack.size → input.haystack[input.start]! < 0x80) ∧
      (input.haystackStart < input.start → input.haystack[input.start - 1]! < 0x80)) :
    LookOk nfa input input.start
      (startBuilder nfa nfaStartId (startOfLB nfa (Util.Start.Config.fromInputForward input).lookBehind)
        stack set).1.toState := by
  have hS : ∀ st : Start, ∃ set2, (startBuilder nfa nfaStartId st stack set).1.toState =
      (addNfaStates nfa set2 (setLookbehindFromStart nfa st StateBuilderEmpty.new.intoMatches).intoNfa).toState :=
    fun st => ⟨_, rfl⟩
  obtain ⟨set2, hS0⟩ := hS (startOfLB nfa (Util.Start.Config.fromInputForward input).lookBehind)
  rw [hS0]
  have hse' : input.start ≤ input.haystack.size := Nat.le_trans hse hv.end_le
  by_cases hst : input.start = input.haystackStart
  · have hlb : (Util.Start.Config.fromInputForward input).lookBehind = none := by
      simp [Util.Start.Config.fromInputForward, hst]
    rw [hlb]
    simp only [startOfLB]
    obtain ⟨fw, hc, lh, ⟨hI, _⟩, hf, hc', hl⟩ := flags_text nfa
    rw [hst]
    refine look_text nfa input _ hsum hrev (by omega) (fun h h2 => ?_) (fun hr => ?_)
    · have := ((hq h).1 (by omega))
      rwa [hst] at this
    · obtain ⟨_, a, c, d⟩ := hI.finish nfa set2 hr
      exact ⟨a.trans hf, c.trans hc', d.trans hl⟩
  · have hlt : input.haystackStart < input.start := by have := hv.hs_le; omega
    have hk : input.start - 1 < input.haystack.size := by omega
    have hlb : (Util.Start.Config.fromInputForward input).lookBehind = some input.haystack[input.start - 1]! := by
      simp [Util.Start.Config.fromInputForward, hst, getElem?_pos, hk, getElem!_pos]
    rw [hlb]
    simp only [startOfLB]
    obtain ⟨fw, hc, lh, ⟨hI, _⟩, hfw, hhc, hlook⟩ := flags_byte nfa hrev input.haystack[input.start - 1]!
    have ek : input.start - 1 + 1 = input.start := by omega
    suffices h : LookOk nfa input (input.start - 1 + 1) _ by rwa [ek] at h
    refine look_step2 nfa input (input.start - 1) _ hsum hrev (by omega) hk
      (fun h => ⟨(hq h).2 hlt, fun hk1 => by rw [ek] at hk1 ⊢; exact (hq h).1 hk1⟩) (fun hr => by
        obtain ⟨_, a, c, d⟩ := hI.finish nfa set2 hr
        exact ⟨a.trans hfw, c.trans hhc, fun l hl => by
          have d' : State.lookHave (addNfaStates nfa set2 (setLookbehindFromStart nfa ((StartByteMap.new nfa.lookMatcher).get input.haystack[input.start - 1]!) StateBuilderEmpty.new.intoMatches).intoNfa).toState = lh := d
          rw [d']; exact hlook l hl⟩)

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.start_look' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms start_look

end Leangrep.RegexAutomata.Util.Determinize

namespace Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexAutomata (StateID PatternID MatchKind)
open Leangrep.RegexSyntax.Hir (LookSet)
open Leangrep.RegexAutomata.Nfa.Thompson (NFA)
open Leangrep.RegexAutomata.Util (SparseSet SparseSets)
open Leangrep.RegexAutomata.Util.Start (Start StartByteMap)

/-! ## P20.17e3: `startBuilder_rep` (session 383)

The start state is `Rep` at `input.start`. The witness thread list is `recomp`'s IDs (without the prefix's states and the
capture states), each started at `input.start`. `startNew` gives the closure of `startUnanchored` under the builder's look
facts (its members, closure, IDs, and with a prefix its shape); `startW` hides the two cases of `recomp_blocks` (the IDs
again, or the closure of each again under `lookAfter`) behind one list `W`, closed under the true epsilon steps and
reached from `startUnanchored`. -/

/-- `EpsReachL` avoiding fewer states. -/
theorem epsReachL_avoid {nfa : NFA} {lh : LookSet} {S S' : StateID → Prop} (hS : ∀ x, S' x → S x)
    {a c : StateID} (h : nfa.EpsReachL lh S a c) : nfa.EpsReachL lh S' a c := by
  induction h with
  | refl a ha => exact .refl a (fun h => ha (hS a h))
  | step a b c ha hs _ ih => exact .step a b c (fun h => ha (hS a h)) hs ih

/-- Two look sets give one chain from a member of a set closed under the first, when no member is a look state. -/
theorem epsReachL_nolook {nfa : NFA} {lh lh' : LookSet} {S : StateID → Prop} (W : List StateID)
    (hcl : ∀ x ∈ W, ∀ y, nfa.EpsStepL lh x y → y ∈ W) (hnl : ∀ x ∈ W, ∀ l n, nfa.state x ≠ .look l n)
    {a c : StateID} (h : nfa.EpsReachL lh S a c) (ha : a ∈ W) : nfa.EpsReachL lh' S a c := by
  induction h with
  | refl a h => exact .refl a h
  | step a b c h1 hs _ ih =>
    have e1 := (epsStepL_nolook nfa ByteArray.empty 0 0 lh a b (hnl a ha)).mp hs
    exact .step a b c h1 ((epsStepL_nolook nfa ByteArray.empty 0 0 lh' a b (hnl a ha)).mpr e1) (ih (hcl a ha b hs))

/-- A chain under the look facts, on a set closed under them where they agree with the true steps, is a true chain. -/
theorem epsReachL_toTrue (nfa : NFA) (hay : ByteArray) (hs pos : Nat) (lh : LookSet) {S : StateID → Prop}
    (W : List StateID) (hcl : ∀ x ∈ W, ∀ y, nfa.EpsStepL lh x y → y ∈ W)
    (hag : ∀ x ∈ W, ∀ y, nfa.EpsStepL lh x y → nfa.EpsStep hay hs pos x y) {a c : StateID}
    (h : nfa.EpsReachL lh S a c) (ha : a ∈ W) : nfa.EpsReach hay hs pos S a c := by
  induction h with
  | refl a h => exact .refl a h
  | step a b c h1 hst _ ih => exact .step a b c h1 (hag a ha b hst) (ih (hcl a ha b hst))

/-- `prefix_closure` for the true steps. -/
theorem prefix_closure_true (nfa : NFA) (hay : ByteArray) (hs pos : Nat) (S : StateID → Prop) (sid a p x : StateID)
    (hsid : nfa.state sid = .binaryUnion a p) (hp : (nfa.state p).isEpsilon = false)
    (h : nfa.EpsReach hay hs pos S sid x) : x = sid ∨ x = p ∨ nfa.EpsReach hay hs pos S a x := by
  cases h with
  | refl _ _ => exact Or.inl rfl
  | step _ b _ _ hst t =>
    have hb : b = a ∨ b = p := by
      rw [NFA.epsStep_iff, hsid] at hst
      exact hst
    rcases hb with hb | hb
    · subst hb
      exact Or.inr (Or.inr t)
    · subst hb
      cases t with
      | refl _ _ => exact Or.inr (Or.inl rfl)
      | step _ b' _ _ h2 _ =>
        rw [NFA.epsStep_iff] at h2
        revert h2 hp
        cases nfa.state b <;> simp [Leangrep.RegexAutomata.Nfa.Thompson.State.isEpsilon]


/-- The closure of the start builder: what `epsilonClosure_spec` says of it, the state's IDs, and (with the prefix) its shape. -/
theorem startNew (nfa : NFA) (st : Start) (stack : Stack) (set : SparseSet) (B : StateBuilderMatches)
    (S : State) (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT) (hpre : nfa.PrefixShape)
    (hset : set.Wf nfa.states.size) (hstack : stack.items = #[])
    (hB : B = setLookbehindFromStart nfa st StateBuilderEmpty.new.intoMatches)
    (hS : S = (startBuilder nfa nfa.startUnanchored st stack set).1.toState) :
    ∃ new : List StateID,
      (∀ r, r ∈ new ↔ nfa.EpsReachL B.lookHave (fun _ => False) nfa.startUnanchored r) ∧
      (∀ x ∈ new, ∀ y, nfa.EpsStepL B.lookHave x y → y ∈ new) ∧
      S.decode.ids = new.filter (fun q => nfa.isCaptureState q = false) ∧
      (S.lookNeed.isEmpty = false → S.lookHave = B.lookHave) ∧
      (nfa.startAnchored ≠ nfa.startUnanchored → ∃ X0, new = nfa.startUnanchored :: X0 ++ [nfa.prefixState] ∧
        ∀ x ∈ X0, nfa.EpsReachL B.lookHave (fun _ => False) nfa.startUnanchored x) := by
  have hsl : nfa.startUnanchored.asUsize < nfa.states.size := hwf.unanchored_lt
  obtain ⟨hw, hsize, hcl, hprev, hrepr, hneed, hm⟩ := sls_basic nfa st
  rw [← hB] at hw hsize hcl hprev hrepr hneed hm
  have hcw := Leangrep.RegexAutomata.Util.SparseSet.clear_wf hset
  obtain ⟨hcw', hstk, new, hnew⟩ := epsilonClosure_spec nfa B.lookHave stack set.clear nfa.startUnanchored hwf hsz
    hcw.1 hstack hsl
  rw [hcw.2] at hnew
  have hA := addNfaStates_spec nfa (epsilonClosure nfa nfa.startUnanchored B.lookHave stack set.clear).2 B.intoNfa hsz hcw'
    hcl hprev hneed
  have hSe : S = (addNfaStates nfa (epsilonClosure nfa nfa.startUnanchored B.lookHave stack set.clear).2
      B.intoNfa).toState := by
    rw [hS, startBuilder_eq, hB]
  obtain ⟨hmem, hreach, hclosed⟩ := hnew
  have hmem' : SparseSet.members (epsilonClosure nfa nfa.startUnanchored B.lookHave stack set.clear).2 = new := by
    rw [hmem]; rfl
  refine ⟨new, fun r => ?_, ?_, ?_, ?_, ?_⟩
  · rw [hreach r]
    constructor
    · exact epsReachL_avoid (fun x hx => by cases hx)
    · exact epsReachL_avoid (fun x hx => by cases hx)
  · intro x hx y hxy
    rw [← hmem']; exact hclosed x hx y hxy
  · rw [hSe, hA.2.1, hmem']
  · intro h
    rw [hSe] at h ⊢
    rw [hA.2.2.2.2.2.2]
    simp only [h]
    show ReprSlice.lookHave B.intoNfa.repr = ReprSlice.lookHave B.bytes
    rw [hrepr]
  · intro hne
    obtain ⟨hsu, hpst, hap, hpsu, hrest⟩ := hpre hne
    have hpe : (nfa.state nfa.prefixState).isEpsilon = false := by rw [hpst]; rfl
    have hpp : nfa.isPrefixState nfa.prefixState = true := by
      cases h : nfa.isPrefixState nfa.prefixState
      · exact absurd rfl ((isPrefixState_false_iff nfa _ hne).mp h).2
      · rfl
    have hsp : nfa.isPrefixState nfa.startUnanchored = true := by
      cases h : nfa.isPrefixState nfa.startUnanchored
      · exact absurd rfl ((isPrefixState_false_iff nfa _ hne).mp h).1
      · rfl
    have ha0 : nfa.isPrefixState nfa.startAnchored = false :=
      (isPrefixState_false_iff nfa _ hne).mpr ⟨hne, hap⟩
    obtain ⟨X, hX, hXr⟩ := epsilonClosure_last nfa B.lookHave stack set.clear nfa.startUnanchored nfa.startAnchored
      nfa.prefixState hwf hsz hcw.1 hstack hsl hsu hpe (by rw [hcw.2]; nofun) (by rw [hcw.2]; nofun)
      (fun y hy hyp => by
        have := prefix_avoid nfa B.lookHave _ _ y hwf hpre hne hwf.anchored_lt ha0 hy
        rw [hyp, hpp] at this; cases this)
    rw [hmem', hcw.2] at hX
    refine ⟨X, by rw [hX]; simp, fun x hx => epsReachL_avoid (fun y hy => by cases hy) (by rw [hcw.2] at hXr; exact hXr x hx)⟩


/-- A block list reaches each member from a root, with nothing avoided. -/
theorem Blocks.reach {nfa : NFA} {lh : LookSet} {rs V0 W : List StateID} (h : Blocks nfa lh rs V0 W) :
    ∀ x ∈ W, x ∈ V0 ∨ ∃ r ∈ rs, nfa.EpsReachL lh (fun _ => False) r x := by
  induction h with
  | nil V => intro x hx; exact Or.inl hx
  | cons r rs V new W hnew hcl t ih =>
    intro x hx
    rcases ih x hx with h | ⟨r', hr', hre⟩
    · rcases List.mem_append.mp h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨r, List.mem_cons_self .., epsReachL_avoid (fun y hy => hy.elim) ((hnew x).mp h)⟩
    · exact Or.inr ⟨r', List.mem_cons_of_mem _ hr', hre⟩

theorem startW (nfa : NFA) (input : Input) (S : State) (new : List StateID) (LH : LookSet)
    (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT) (hsum : nfa.LookSummary) (hOk : S.Ok nfa)
    (hlook : LookOk nfa input input.start S)
    (hnew : ∀ r, r ∈ new ↔ nfa.EpsReachL LH (fun _ => False) nfa.startUnanchored r)
    (hcl : ∀ x ∈ new, ∀ y, nfa.EpsStepL LH x y → y ∈ new)
    (hids : S.decode.ids = new.filter (fun q => nfa.isCaptureState q = false))
    (hLH : S.lookNeed.isEmpty = false → S.lookHave = LH) :
    ∃ W : List StateID,
      (∀ x, nfa.isCaptureState x = false → (x ∈ recomp nfa S (unitAt input.haystack input.start) ↔ x ∈ W)) ∧
      (∀ x ∈ W, ∀ y, nfa.EpsStep input.haystack input.haystackStart input.start x y → y ∈ W) ∧
      (∀ x ∈ W, nfa.EpsReach input.haystack input.haystackStart input.start (fun _ => False)
        nfa.startUnanchored x) := by
  obtain ⟨hnd, hlt, hsub, hcase⟩ := recomp_blocks nfa S (unitAt input.haystack input.start) hwf hsz hOk
  obtain ⟨hidlt, hneed⟩ := Ok_facts nfa S hOk hsz
  rcases hcase with ⟨he, hng'⟩ | ⟨hne1, hng2, hblk⟩
  · have hag : ∀ x ∈ new, ∀ y, nfa.EpsStepL LH x y ↔
        nfa.EpsStep input.haystack input.haystackStart input.start x y := by
      intro x hx y
      by_cases hlk : ∃ l n, nfa.state x = .look l n
      · obtain ⟨l, n, hst⟩ := hlk
        have hcx : nfa.isCaptureState x = false := by simp [NFA.isCaptureState, hst]
        have hxids : x ∈ S.decode.ids := by
          rw [hids]; exact List.mem_filter.mpr ⟨hx, by simpa using hcx⟩
        have hN : S.lookNeed.contains l = true := (hneed l).mpr ⟨x, hxids, n, hst⟩
        have hne : S.lookNeed.isEmpty = false := isEmpty_false_of_contains _ l hN
        have hng : ((lookAfter nfa S (unitAt input.haystack input.start)).subtract S.lookHave
            |>.intersect S.lookNeed).isEmpty = true := by
          rcases hng' with h' | h'
          · rw [hne] at h'; exact absurd h' (by simp)
          · exact h'
        have := epsStep_agree nfa input input.start S x y hOk hsz hsum hlook hxids hng
        rw [hLH hne] at this
        exact this
      · exact epsStepL_nolook nfa input.haystack input.haystackStart input.start _ x y
          (fun l n h => hlk ⟨l, n, h⟩)
    refine ⟨new, ?_, ?_, ?_⟩
    · intro x hx
      rw [he, hids, List.mem_filter]
      simp [hx]
    · intro x hx y hxy
      exact hcl x hx y ((hag x hx y).mpr hxy)
    · intro x hx
      exact epsReachL_toTrue nfa input.haystack input.haystackStart input.start LH new hcl
        (fun a ha b hab => (hag a ha b).mp hab) ((hnew x).mp hx) ((hnew _).mpr (.refl _ (fun h => h)))
  · have hlA : ∀ q l n, nfa.state q = .look l n →
        ((lookAfter nfa S (unitAt input.haystack input.start)).contains l = true ↔
          nfa.lookMatcher.matches l input.haystack input.start input.haystackStart = true) :=
      fun q l n h => hlook hne1 l (hsum q l n h)
    have hmono : ∀ l, LH.contains l = true →
        (lookAfter nfa S (unitAt input.haystack input.start)).contains l = true := by
      intro l hl
      exact lookAfter_mono nfa S _ l (by rw [hLH hne1]; exact hl)
    refine ⟨recomp nfa S (unitAt input.haystack input.start), fun x _ => Iff.rfl, ?_, ?_⟩
    · intro x hx y hxy
      exact hblk.closed (fun x hx => by simp at hx) x hx y
        ((epsStepL_iff nfa input.haystack input.haystackStart input.start _ x y hlA).mpr hxy)
    · intro x hx
      rcases hblk.reach x hx with h | ⟨r, hr, hre⟩
      · simp at h
      · have hrn : r ∈ new := by
          rw [hids] at hr; exact (List.mem_filter.mp hr).1
        have h1 := epsReachL_mono' hmono ((hnew r).mp hrn)
        exact (epsReachL_iff nfa input.haystack input.haystackStart input.start _ _ _ _ hlA).mp
          (epsReachL_trans' h1 hre)

theorem startBuilder_rep (nfa : NFA) (input : Input) (anch : Bool) (stack : Stack) (set : SparseSet)
    (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT) (hpre : nfa.PrefixShape) (hsum : nfa.LookSummary)
    (hrev : nfa.reverse = false) (hv : input.ValidH) (hse : input.start ≤ input.end) (hno : input.anchored = .no) (hsa : nfa.StartsAnchored)
    (hanch : anch = nfa.isAlwaysStartAnchored)
    (hq : nfa.lookSetAny.containsWordUnicode = true →
      (input.start < input.haystack.size → input.haystack[input.start]! < 0x80) ∧
      (input.haystackStart < input.start → input.haystack[input.start - 1]! < 0x80))
    (hset : set.Wf nfa.states.size) (hstack : stack.items = #[]) :
    ∃ th, Rep nfa input anch input.start
      (startBuilder nfa nfa.startUnanchored
        (startOfLB nfa (Util.Start.Config.fromInputForward input).lookBehind) stack set).1.toState none th none := by
  have hsl : nfa.startUnanchored.asUsize < nfa.states.size := hwf.unanchored_lt
  generalize hst : startOfLB nfa (Util.Start.Config.fromInputForward input).lookBehind = st at *
  obtain ⟨S, hS⟩ : ∃ S, S = (startBuilder nfa nfa.startUnanchored st stack set).1.toState := ⟨_, rfl⟩
  rw [← hS]
  have hOk : S.Ok nfa := by
    rw [hS]; exact (startBuilder_spec nfa nfa.startUnanchored st stack set hwf hsz hset hstack hsl).2.2.1
  have hlook : LookOk nfa input input.start S := by
    rw [hS, ← hst]; exact start_look nfa input nfa.startUnanchored stack set hwf hsz hsum hrev hv hse hsl hset hstack hq
  obtain ⟨new, hnew, hcl, hids, hLH, hpfx⟩ := startNew nfa st stack set _ S hwf hsz hpre hset hstack rfl hS
  obtain ⟨W, hWa, hWb, hWc⟩ := startW nfa input S new _ hwf hsz hsum hOk hlook hnew hcl hids hLH
  obtain ⟨hnd, hlt, hsub, -⟩ := recomp_blocks nfa S (unitAt input.haystack input.start) hwf hsz hOk
  have hsid_new : nfa.startUnanchored ∈ new := (hnew _).mpr (.refl _ (fun h => h))
  have hmemL : ∀ x, x ∈ (recomp nfa S (unitAt input.haystack input.start)).filter
        (fun q => !nfa.isPrefixState q && !nfa.isCaptureState q) ↔
      x ∈ recomp nfa S (unitAt input.haystack input.start) ∧ nfa.isPrefixState x = false ∧
        nfa.isCaptureState x = false := by
    intro x; rw [List.mem_filter]; simp
  have hp0 : ∀ x, x ∈ new → nfa.isCaptureState x = false → x ∈ recomp nfa S (unitAt input.haystack input.start) := by
    intro x hx hc
    exact hsub x (by rw [hids]; exact List.mem_filter.mpr ⟨hx, by simpa using hc⟩)
  refine ⟨((recomp nfa S (unitAt input.haystack input.start)).filter
      (fun q => !nfa.isPrefixState q && !nfa.isCaptureState q)).map (fun x => (x, input.start)), ?_⟩
  refine
    { pos_range := ⟨Nat.le_refl _, hse⟩
      ok := hOk
      ids := by simp [List.map_map, Function.comp_def]
      alive := ?_
      threads := ?_
      closed := ?_
      record := Or.inl ⟨rfl, rfl⟩
      covers := ?_
      look := hlook
      accounted := ?_
      prefix_last := ?_
      noprefix := fun _ h => by simp at h }
  · -- alive
    intro hanchF _
    have hne : nfa.startAnchored ≠ nfa.startUnanchored := by
      intro h
      have : nfa.isAlwaysStartAnchored = true := by
        unfold NFA.isAlwaysStartAnchored; exact (stateID_beq_iff _ _).mpr h
      rw [hanch, this] at hanchF; exact absurd hanchF (by simp)
    obtain ⟨X0, hX0, -⟩ := hpfx hne
    obtain ⟨-, hpst, -, -, -⟩ := hpre hne
    rw [hids]
    refine List.mem_filter.mpr ⟨by rw [hX0]; simp, ?_⟩
    simp [NFA.isCaptureState, hpst]
  · -- threads
    refine ⟨List.pairwise_map.mpr (List.pairwise_of_forall (fun _ _ => Nat.le_refl _)), ?_⟩
    intro t ht
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
    obtain ⟨hxr, hnp, hcx⟩ := (hmemL x).mp hx
    refine ⟨Nat.le_refl _, Nat.le_refl _, ?_⟩
    have hreach := hWc x ((hWa x hcx).mp hxr)
    by_cases hne : nfa.startAnchored = nfa.startUnanchored
    · rw [hne]; exact hreach.toPath
    · obtain ⟨hsu, hpst, hap, hpsu, hrest⟩ := hpre hne
      have hpe : (nfa.state nfa.prefixState).isEpsilon = false := by rw [hpst]; rfl
      have h1 := (isPrefixState_false_iff nfa x hne).mp hnp
      rcases prefix_closure_true nfa input.haystack input.haystackStart input.start _ _ _ _ x hsu hpe hreach with
        h | h | h
      · exact absurd h h1.1
      · exact absurd h h1.2
      · exact h.toPath
  · -- closed
    have hNc : ∀ x y, nfa.NcStep input.haystack input.haystackStart input.start x y → x ∈ W →
        x.asUsize < nfa.states.size → nfa.isPrefixState x = false →
        y ∈ W ∧ nfa.isCaptureState y = false ∧ nfa.isPrefixState y = false := by
      intro x y h
      induction h with
      | direct x y hst hy =>
        intro hx hlt' hnp
        have hy' := step_mem_succs nfa _ _ x y _ _ hst
        exact ⟨hWb x hx y hst, hy, succ_not_prefix' nfa x y hpre hlt' hnp hy'⟩
      | viaCap x c y hst hc t ih =>
        intro hx hlt' hnp
        have hc' := step_mem_succs nfa _ _ x c _ _ hst
        exact ih (hWb x hx c hst) (hwf.succs_lt x hlt' c hc') (succ_not_prefix' nfa x c hpre hlt' hnp hc')
    intro x hx y hxy
    rw [List.map_map] at hx ⊢
    obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hx
    obtain ⟨hxr, hnp, hcx⟩ := (hmemL x').mp hx'
    obtain ⟨hyW, hyc, hyp⟩ := hNc x' y hxy ((hWa x' hcx).mp hxr) (hlt _ hxr) hnp
    exact List.mem_map.mpr ⟨y, (hmemL y).mpr ⟨(hWa y hyc).mpr hyW, hyp, hyc⟩, rfl⟩
  · -- covers
    intro s q hs1 hs2 _ hcq hp _
    have hs : s = input.start := by omega
    subst hs
    have hreach : nfa.EpsReach input.haystack input.haystackStart input.start (fun _ => False) nfa.startUnanchored q := by
      by_cases hne : nfa.startAnchored = nfa.startUnanchored
      · rw [← hne]; exact hp.eps
      · obtain ⟨hsu, -⟩ := hpre hne
        refine .step _ nfa.startAnchored _ (fun h => h) ?_ hp.eps
        rw [NFA.epsStep_iff, hsu]; exact Or.inl rfl
    obtain ⟨z, hz, hzc, -, hzq⟩ := eps_first_noncap nfa input.haystack input.haystackStart input.start _ new hcl hreach
      hsid_new hcq
    have hzW : z ∈ W := (hWa z hzc).mp (hp0 z hz hzc)
    have hqW : q ∈ W := NFA.EpsReach.mem_of_closed hzq (fun x hx y hxy => hWb x hx y hxy) hzW
    have hqp : nfa.isPrefixState q = false := by
      by_cases hne : nfa.startAnchored = nfa.startUnanchored
      · exact isPrefixState_of_eq nfa hne q
      · exact path_not_prefix nfa input.haystack input.haystackStart input.start input.start q hwf hpre hne hp
    exact Or.inl ⟨input.start, List.mem_map.mpr ⟨q, (hmemL q).mpr ⟨(hWa q hcq).mpr hqW, hqp, hcq⟩, rfl⟩, Nat.le_refl _⟩
  · -- accounted
    intro pid s e hm he
    exfalso
    obtain ⟨hs, -, hmatch⟩ := hm
    rw [hno] at hmatch
    obtain ⟨m, hp, -⟩ := hmatch
    have := NFA.Path.pos_le hp
    omega
  · -- prefix_last
    intro hne _
    obtain ⟨X0, hX0, -⟩ := hpfx hne
    obtain ⟨hsu, hpst, hap, hpsu, hrest⟩ := hpre hne
    have hcs : nfa.isCaptureState nfa.startUnanchored = false := by simp [NFA.isCaptureState, hsu]
    have hcp : nfa.isCaptureState nfa.prefixState = false := by simp [NFA.isCaptureState, hpst]
    have hnl : S.lookNeed.isEmpty = true → ∀ x ∈ new, ∀ l n, nfa.state x ≠ .look l n := by
      intro hlnE x hx l n hst
      have hcx : nfa.isCaptureState x = false := by simp [NFA.isCaptureState, hst]
      have hxids : x ∈ S.decode.ids := by rw [hids]; exact List.mem_filter.mpr ⟨hx, by simpa using hcx⟩
      obtain ⟨-, hneed⟩ := Ok_facts nfa S hOk hsz
      have hN := (hneed l).mpr ⟨x, hxids, n, hst⟩
      have hNe := isEmpty_false_of_contains _ l hN
      rw [hlnE] at hNe; exact absurd hNe (by simp)
    have hids' : S.decode.ids = [] ++ nfa.startUnanchored :: (X0.filter (fun q => nfa.isCaptureState q = false) ++
        [nfa.prefixState]) := by
      rw [hids, hX0]; simp [List.filter_append, hcs, hcp]
    refine recomp_last nfa S _ [] _ hwf hsz hOk hpre hne hids' (List.getLast?_eq_some_iff.mpr ⟨_, rfl⟩) ?_
    intro x hx
    have hxn : x ∈ new := by
      rw [hX0]
      rcases List.mem_append.mp hx with h | h
      · simp [(List.mem_filter.mp h).1]
      · simp at h; subst h; simp
    have h := (hnew x).mp hxn
    cases hl : S.lookNeed.isEmpty
    · rw [hLH hl]; exact h
    · exact epsReachL_nolook new hcl (hnl hl) h hsid_new

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.startBuilder_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms startBuilder_rep

end Leangrep.RegexAutomata.Util.Determinize

namespace Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexAutomata (StateID PatternID MatchKind)
open Leangrep.RegexSyntax.Hir (LookSet)
open Leangrep.RegexAutomata.Nfa.Thompson (NFA)
open Leangrep.RegexAutomata.Util (SparseSet SparseSets)
open Leangrep.RegexAutomata.Util.Start (Start StartByteMap)

theorem finB_congr (nfa : NFA) (u : Alphabet.Unit) (s s' : SparseSet) (h : SparseSet.members s = SparseSet.members s')
    (B : StateBuilderMatches) : finB nfa u s B = finB nfa u s' B := by
  unfold finB
  rw [isEmpty_of_members _ _ h]

/-- `nextTail` does not depend on the scratch sets: from two valid pairs `s1`, `s2` and `s1'`, `s2'` with the same
members it gives the same state (`nextLoop_lock` with the builder relation `Eq`). -/
theorem nextTail_scratch (nfa : NFA) (kind : MatchKind) (u : Alphabet.Unit) (s1 s1' s2 s2' : SparseSet) (k k' : Stack)
    (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT)
    (hs1 : s1.Wf nfa.states.size) (hs1' : s1'.Wf nfa.states.size)
    (hm1 : SparseSet.members s1 = SparseSet.members s1') (hs2 : s2.Wf nfa.states.size) (hs2' : s2'.Wf nfa.states.size)
    (hm2 : SparseSet.members s2 = SparseSet.members s2') (hk : k.items = #[]) (hk' : k'.items = #[]) :
    (nextTail nfa kind u StateBuilderEmpty.new s1 s2 k).1.toState =
      (nextTail nfa kind u StateBuilderEmpty.new s1' s2' k').1.toState := by
  obtain ⟨lh, z⟩ := tailBuilder_zinv nfa u
  have lock := nextLoop_lock nfa kind u u s1 s1' s2 s2' (tailBuilder nfa u StateBuilderEmpty.new)
    (tailBuilder nfa u StateBuilderEmpty.new) lh lh Eq k k' hwf hsz (fun _ _ => rfl) (fun _ _ _ _ => rfl) z.1 z.1 rfl
    (fun _ _ pid _ _ h => congrArg (·.addMatchPatternId pid) h) hs1 hs1' hm1 hs2 hs2' hm2 hk hk'
  rw [nextTail_eq, nextTail_eq, tailFinish_eq, tailFinish_eq]
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8⟩ := lock
  dsimp only at l1 l2 l3 l4 l5 l6 l7 l8 ⊢
  rw [l8, finB_congr nfa u _ _ l3, addNfaStates_eq, addNfaStates_eq, SparseSet.iter_toList _ _ l1,
    SparseSet.iter_toList _ _ l2, l3]

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.nextTail_scratch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nextTail_scratch

theorem next_scratch (nfa : NFA) (kind : MatchKind) (sparses : SparseSets) (stack : Stack) (S : State)
    (u : Alphabet.Unit) (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT) (hS : S.Ok nfa)
    (hs1 : sparses.set1.Wf nfa.states.size)
    (hs2 : sparses.set2.Wf nfa.states.size) (hstack : stack.items = #[]) :
    (next nfa kind sparses stack S u StateBuilderEmpty.new).1.toState = succState nfa kind S u := by
  have hN : (SparseSet.new nfa.states.size).Wf nfa.states.size := (sparseSet_new_wf _ hsz).1
  have H : ∀ (sp : SparseSets) (stk0 : Stack), sp.set1.Wf nfa.states.size → sp.set2.Wf nfa.states.size →
      stk0.items = #[] → ∃ (s1 s2 : SparseSet) (stk : Stack), s1.Wf nfa.states.size ∧ s2.Wf nfa.states.size ∧
        s2.len = 0 ∧ stk.items = #[] ∧ SparseSet.members s1 = recomp nfa S u ∧
        (next nfa kind sp stk0 S u StateBuilderEmpty.new).1.toState =
          (nextTail nfa kind u StateBuilderEmpty.new s1 s2 stk).1.toState := by
    intro sp stk0 h1 h2 h3
    exact next_head nfa kind sp stk0 S u StateBuilderEmpty.new
      (fun r => ∃ (s1 s2 : SparseSet) (stk : Stack), s1.Wf nfa.states.size ∧ s2.Wf nfa.states.size ∧
        s2.len = 0 ∧ stk.items = #[] ∧ SparseSet.members s1 = recomp nfa S u ∧
        r.1.toState = (nextTail nfa kind u StateBuilderEmpty.new s1 s2 stk).1.toState)
      hwf hsz hS h1 h2 h3 (fun s1 s2 stk w1 w2 l2 k1 m1 => ⟨s1, s2, stk, w1, w2, l2, k1, m1, rfl⟩)
  obtain ⟨s1, s2, k, w1, w2, l2, k1, m1, e1⟩ := H sparses stack hs1 hs2 hstack
  obtain ⟨s1', s2', k', w1', w2', l2', k1', m1', e2⟩ := H (SparseSets.new nfa.states.size) {} hN hN rfl
  rw [e1]
  unfold succState
  rw [e2]
  exact nextTail_scratch nfa kind u s1 s1' s2 s2' k k' hwf hsz w1 w1' (m1.trans m1'.symm) w2 w2'
    (by simp [SparseSet.members, l2, l2']) k1 k1'

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.next_scratch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms next_scratch

end Leangrep.RegexAutomata.Util.Determinize
