import Leangrep.RegexAutomata.Util.Determinize
import Leangrep.RegexAutomata.Util.Determinize.State
import LeangrepProofs.RegexAutomata.Nfa.Thompson.PikeVM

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
    ∃ r p e, mat = some (HalfMatch.new p e) ∧ rs = some r ∧ nfa.InputMatch input p r e ∧ e < k ∧ ∀ t ∈ th, t.2 ≤ r
  covers : nfa.CoversNC input anch k (k + 1) th rs
  look : LookOk nfa input k S
  accounted : nfa.Accounted input k rs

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
