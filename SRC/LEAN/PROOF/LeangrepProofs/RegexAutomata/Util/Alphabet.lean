import CODE.Leangrep.RegexAutomata.Util.Alphabet

/-!
# Proofs about `Leangrep/RegexAutomata/Util/Alphabet.lean` (PLAN.md P18.5b)

`ByteSet` is four machine words since P18.5b. Until then it was one `Nat` of 256 bits, bit `b` being
byte `b`, and its operations were the ones on that number: `add` was `bits ||| (1 <<< b)`, `contains`
was `bits.testBit b`, `remove` was `bits - (1 <<< b)` when the bit was set, `isEmpty` was `bits == 0`,
and `fromBytes` built `low ||| (high <<< 128)` from two numbers of sixteen bytes. `ByteSet.toNat` gives
that number, and the theorems here say that each operation on the words is the old operation on it
(PLAN.md Phase 18 rule 1, for a change of representation: decode to the old one and prove equality
there).

Main theorems: `toNat_empty`, `contains_eq`, `toNat_add`, `toNat_remove`, `isEmpty_eq`, `toNat_ofNat`
and `fromBytes_toNat` (the operations), and `toNat_lt`, `toNat_inj`, `ofNat_toNat` and `beq_eq` (a set
is its number: the number has 256 bits, two sets with the same number are the same four words, and
`==`, which compares the words, compares the numbers). `containsRange`, `iter`, `iterRanges`, `writeTo`
and every function of `ByteClassSet` are written with these operations, and their text did not change
(`writeTo` reads `toNat` where it read the field).

The proof reads the number bit by bit (`testBit_toNat`: bit `i` is bit `i % 64` of word `i / 64`) and
splits on the word a byte falls in. `or_two_pow_eq_add` (setting a clear bit adds its power of two) is
what turns the bit `remove` clears into the subtraction the old code made. No decision procedure for
bit vectors is used (PLAN.md Phase 13 rule 5): every guard lists `propext`, `Classical.choice` and
`Quot.sound` at most.
-/

namespace Leangrep.RegexAutomata.Util.Alphabet
namespace ByteSet
open Wire

theorem word_testBit_ge (w : UInt64) (i : Nat) (h : 64 ≤ i) : w.toNat.testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le w.toNat_lt (Nat.pow_le_pow_right (by decide) h))

theorem testBit_toNat (s : ByteSet) (i : Nat) :
    s.toNat.testBit i =
      if i < 64 then s.w0.toNat.testBit i
      else if i < 128 then s.w1.toNat.testBit (i - 64)
      else if i < 192 then s.w2.toNat.testBit (i - 128)
      else s.w3.toNat.testBit (i - 192) := by
  simp only [toNat, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases h1 : i < 64
  · have e1 : decide (i ≥ 64) = false := by simp; omega
    have e2 : decide (i ≥ 128) = false := by simp; omega
    have e3 : decide (i ≥ 192) = false := by simp; omega
    simp [h1, e1, e2, e3]
  · by_cases h2 : i < 128
    · have e0 := word_testBit_ge s.w0 i (by omega)
      have e1 : decide (i ≥ 64) = true := by simp; omega
      have e2 : decide (i ≥ 128) = false := by simp; omega
      have e3 : decide (i ≥ 192) = false := by simp; omega
      simp [h1, h2, e0, e1, e2, e3]
    · by_cases h3 : i < 192
      · have e0 := word_testBit_ge s.w0 i (by omega)
        have e1 := word_testBit_ge s.w1 (i - 64) (by omega)
        have e2 : decide (i ≥ 128) = true := by simp; omega
        have e3 : decide (i ≥ 192) = false := by simp; omega
        simp [h1, h2, h3, e0, e1, e2, e3]
      · have e0 := word_testBit_ge s.w0 i (by omega)
        have e1 := word_testBit_ge s.w1 (i - 64) (by omega)
        have e2 := word_testBit_ge s.w2 (i - 128) (by omega)
        have e3 : decide (i ≥ 192) = true := by simp; omega
        simp [h1, h2, h3, e0, e1, e2, e3]

theorem shift_toNat (b : UInt8) : (b &&& 63).toUInt64.toNat = b.toNat % 64 := by
  rw [UInt8.toNat_toUInt64, UInt8.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod b.toNat 6

theorem mask_toNat (b : UInt8) : ((1 : UInt64) <<< (b &&& 63).toUInt64).toNat = 2 ^ (b.toNat % 64) := by
  have hlt : b.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
  rw [UInt64.toNat_shiftLeft, shift_toNat, Nat.mod_eq_of_lt hlt]
  have h1 : (1 : UInt64).toNat = 1 := rfl
  rw [h1, Nat.one_shiftLeft]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hlt)

theorem word_contains (w : UInt64) (b : UInt8) :
    ((w >>> (b &&& 63).toUInt64) &&& 1 != 0) = w.toNat.testBit (b.toNat % 64) := by
  have hlt : b.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
  have hn : ((w >>> (b &&& 63).toUInt64) &&& 1).toNat = 1 &&& (w.toNat >>> (b.toNat % 64)) := by
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, shift_toNat, Nat.mod_eq_of_lt hlt, Nat.and_comm]
    rfl
  generalize (w >>> (b &&& 63).toUInt64) &&& 1 = x at hn
  unfold Nat.testBit
  rw [← hn]
  by_cases hx : x = 0
  · subst hx; rfl
  · have h2 : x.toNat ≠ 0 := fun e => hx (UInt64.toNat_inj.mp e)
    have l : (x != 0) = true := by simpa using hx
    have r : (x.toNat != 0) = true := by simpa using h2
    rw [l, r]

/-- The four tests `add`, `contains` and `remove` make on a byte, as tests on its number. -/
theorem lt64 (b : UInt8) : b < 64 ↔ b.toNat < 64 := UInt8.lt_iff_toNat_lt
theorem lt128 (b : UInt8) : b < 128 ↔ b.toNat < 128 := UInt8.lt_iff_toNat_lt
theorem lt192 (b : UInt8) : b < 192 ↔ b.toNat < 192 := UInt8.lt_iff_toNat_lt

theorem toNat_empty : ByteSet.empty.toNat = 0 := rfl

/-- info: 'Leangrep.RegexAutomata.Util.Alphabet.ByteSet.toNat_empty' depends on axioms: [propext] -/
#guard_msgs in
#print axioms toNat_empty

/-- `contains` is the bit test it was. -/
theorem contains_eq (s : ByteSet) (b : UInt8) : s.contains b = s.toNat.testBit b.toNat := by
  have hb : b.toNat < 256 := b.toNat_lt
  rw [testBit_toNat]
  unfold contains
  simp only [lt64, lt128, lt192]
  by_cases h1 : b.toNat < 64
  · simp only [h1, ↓reduceIte]
    rw [word_contains, Nat.mod_eq_of_lt h1]
  · by_cases h2 : b.toNat < 128
    · simp only [h1, h2, ↓reduceIte]
      rw [word_contains, show b.toNat % 64 = b.toNat - 64 by omega]
    · by_cases h3 : b.toNat < 192
      · simp only [h1, h2, h3, ↓reduceIte]
        rw [word_contains, show b.toNat % 64 = b.toNat - 128 by omega]
      · simp only [h1, h2, h3, ↓reduceIte]
        rw [word_contains, show b.toNat % 64 = b.toNat - 192 by omega]

/-- info: 'Leangrep.RegexAutomata.Util.Alphabet.ByteSet.contains_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms contains_eq

/-- Bit `j` of a word with a byte's mask set, for `j` below 64. -/
theorem or_mask_testBit (w : UInt64) (b : UInt8) (j : Nat) :
    (w ||| (1 : UInt64) <<< (b &&& 63).toUInt64).toNat.testBit j =
      (w.toNat.testBit j || decide (b.toNat % 64 = j)) := by
  rw [UInt64.toNat_or, Nat.testBit_or, mask_toNat, Nat.testBit_two_pow]

/-- Bit `i` of a set with `b` added. -/
theorem testBit_add (s : ByteSet) (b : UInt8) (i : Nat) :
    (s.add b).toNat.testBit i = (s.toNat.testBit i || decide (b.toNat = i)) := by
  have hb : b.toNat < 256 := b.toNat_lt
  unfold add
  simp only [lt64, lt128, lt192]
  by_cases h1 : b.toNat < 64
  · simp only [h1, ↓reduceIte]
    rw [testBit_toNat, testBit_toNat]
    by_cases i1 : i < 64
    · simp only [i1, ↓reduceIte, or_mask_testBit, Nat.mod_eq_of_lt h1]
    · have e : decide (b.toNat = i) = false := by simp; omega
      simp only [i1, ↓reduceIte, e, Bool.or_false]
  · by_cases h2 : b.toNat < 128
    · simp only [h1, h2, ↓reduceIte]
      rw [testBit_toNat, testBit_toNat]
      by_cases i1 : i < 64
      · have e : decide (b.toNat = i) = false := by simp; omega
        simp only [i1, ↓reduceIte, e, Bool.or_false]
      · by_cases i2 : i < 128
        · have e : decide (b.toNat % 64 = i - 64) = decide (b.toNat = i) := by
            apply decide_eq_decide.mpr; omega
          simp only [i1, i2, ↓reduceIte, or_mask_testBit, e]
        · have e : decide (b.toNat = i) = false := by simp; omega
          simp only [i1, i2, ↓reduceIte, e, Bool.or_false]
    · by_cases h3 : b.toNat < 192
      · simp only [h1, h2, h3, ↓reduceIte]
        rw [testBit_toNat, testBit_toNat]
        by_cases i1 : i < 64
        · have e : decide (b.toNat = i) = false := by simp; omega
          simp only [i1, ↓reduceIte, e, Bool.or_false]
        · by_cases i2 : i < 128
          · have e : decide (b.toNat = i) = false := by simp; omega
            simp only [i1, i2, ↓reduceIte, e, Bool.or_false]
          · by_cases i3 : i < 192
            · have e : decide (b.toNat % 64 = i - 128) = decide (b.toNat = i) := by
                apply decide_eq_decide.mpr; omega
              simp only [i1, i2, i3, ↓reduceIte, or_mask_testBit, e]
            · have e : decide (b.toNat = i) = false := by simp; omega
              simp only [i1, i2, i3, ↓reduceIte, e, Bool.or_false]
      · simp only [h1, h2, h3, ↓reduceIte]
        rw [testBit_toNat, testBit_toNat]
        by_cases i1 : i < 64
        · have e : decide (b.toNat = i) = false := by simp; omega
          simp only [i1, ↓reduceIte, e, Bool.or_false]
        · by_cases i2 : i < 128
          · have e : decide (b.toNat = i) = false := by simp; omega
            simp only [i1, i2, ↓reduceIte, e, Bool.or_false]
          · by_cases i3 : i < 192
            · have e : decide (b.toNat = i) = false := by simp; omega
              simp only [i1, i2, i3, ↓reduceIte, e, Bool.or_false]
            · by_cases i4 : i < 256
              · have e : decide (b.toNat % 64 = i - 192) = decide (b.toNat = i) := by
                  apply decide_eq_decide.mpr; omega
                simp only [i1, i2, i3, ↓reduceIte, or_mask_testBit, e]
              · have e : decide (b.toNat = i) = false := by simp; omega
                have e0 := word_testBit_ge s.w3 (i - 192) (by omega)
                have e1 := word_testBit_ge (s.w3 ||| (1 : UInt64) <<< (b &&& 63).toUInt64) (i - 192) (by omega)
                simp only [i1, i2, i3, ↓reduceIte, e, e0, e1, Bool.or_false]

/-- `add` is the `|||` it was. -/
theorem toNat_add (s : ByteSet) (b : UInt8) : (s.add b).toNat = s.toNat ||| (1 <<< b.toNat) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_add, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]

/-- info: 'Leangrep.RegexAutomata.Util.Alphabet.ByteSet.toNat_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms toNat_add

/-- Bit `j` of a word with a byte's mask cleared, for `j` below 64. -/
theorem and_notMask_testBit (w : UInt64) (b : UInt8) (j : Nat) (hj : j < 64) :
    (w &&& ~~~((1 : UInt64) <<< (b &&& 63).toUInt64)).toNat.testBit j =
      (w.toNat.testBit j && !decide (b.toNat % 64 = j)) := by
  have hlt : b.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
  have hp : 2 ^ (b.toNat % 64) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hlt
  have e : UInt64.size - 1 - 2 ^ (b.toNat % 64) = 2 ^ 64 - (2 ^ (b.toNat % 64) + 1) := by
    have : UInt64.size = 2 ^ 64 := rfl
    omega
  rw [UInt64.toNat_and, Nat.testBit_and, UInt64.toNat_not, mask_toNat, e,
    Nat.testBit_two_pow_sub_succ hp, Nat.testBit_two_pow]
  simp [hj]

/-- Bit `i` of a set with `b` removed. -/
theorem testBit_remove (s : ByteSet) (b : UInt8) (i : Nat) :
    (s.remove b).toNat.testBit i = (s.toNat.testBit i && !decide (b.toNat = i)) := by
  have hb : b.toNat < 256 := b.toNat_lt
  unfold remove
  simp only [lt64, lt128, lt192]
  by_cases h1 : b.toNat < 64
  · simp only [h1, ↓reduceIte]
    rw [testBit_toNat, testBit_toNat]
    by_cases i1 : i < 64
    · simp only [i1, ↓reduceIte, and_notMask_testBit _ b i i1, Nat.mod_eq_of_lt h1]
    · have e : decide (b.toNat = i) = false := by simp; omega
      simp only [i1, ↓reduceIte, e, Bool.not_false, Bool.and_true]
  · by_cases h2 : b.toNat < 128
    · simp only [h1, h2, ↓reduceIte]
      rw [testBit_toNat, testBit_toNat]
      by_cases i1 : i < 64
      · have e : decide (b.toNat = i) = false := by simp; omega
        simp only [i1, ↓reduceIte, e, Bool.not_false, Bool.and_true]
      · by_cases i2 : i < 128
        · have e : decide (b.toNat % 64 = i - 64) = decide (b.toNat = i) := by
            apply decide_eq_decide.mpr; omega
          simp only [i1, i2, ↓reduceIte, and_notMask_testBit _ b (i - 64) (by omega), e]
        · have e : decide (b.toNat = i) = false := by simp; omega
          simp only [i1, i2, ↓reduceIte, e, Bool.not_false, Bool.and_true]
    · by_cases h3 : b.toNat < 192
      · simp only [h1, h2, h3, ↓reduceIte]
        rw [testBit_toNat, testBit_toNat]
        by_cases i1 : i < 64
        · have e : decide (b.toNat = i) = false := by simp; omega
          simp only [i1, ↓reduceIte, e, Bool.not_false, Bool.and_true]
        · by_cases i2 : i < 128
          · have e : decide (b.toNat = i) = false := by simp; omega
            simp only [i1, i2, ↓reduceIte, e, Bool.not_false, Bool.and_true]
          · by_cases i3 : i < 192
            · have e : decide (b.toNat % 64 = i - 128) = decide (b.toNat = i) := by
                apply decide_eq_decide.mpr; omega
              simp only [i1, i2, i3, ↓reduceIte, and_notMask_testBit _ b (i - 128) (by omega), e]
            · have e : decide (b.toNat = i) = false := by simp; omega
              simp only [i1, i2, i3, ↓reduceIte, e, Bool.not_false, Bool.and_true]
      · simp only [h1, h2, h3, ↓reduceIte]
        rw [testBit_toNat, testBit_toNat]
        by_cases i1 : i < 64
        · have e : decide (b.toNat = i) = false := by simp; omega
          simp only [i1, ↓reduceIte, e, Bool.not_false, Bool.and_true]
        · by_cases i2 : i < 128
          · have e : decide (b.toNat = i) = false := by simp; omega
            simp only [i1, i2, ↓reduceIte, e, Bool.not_false, Bool.and_true]
          · by_cases i3 : i < 192
            · have e : decide (b.toNat = i) = false := by simp; omega
              simp only [i1, i2, i3, ↓reduceIte, e, Bool.not_false, Bool.and_true]
            · by_cases i4 : i < 256
              · have e : decide (b.toNat % 64 = i - 192) = decide (b.toNat = i) := by
                  apply decide_eq_decide.mpr; omega
                simp only [i1, i2, i3, ↓reduceIte, and_notMask_testBit _ b (i - 192) (by omega), e]
              · have e : decide (b.toNat = i) = false := by simp; omega
                have e0 := word_testBit_ge s.w3 (i - 192) (by omega)
                have e1 := word_testBit_ge (s.w3 &&& ~~~((1 : UInt64) <<< (b &&& 63).toUInt64))
                  (i - 192) (by omega)
                simp only [i1, i2, i3, ↓reduceIte, e, e0, e1, Bool.not_false, Bool.and_true]

/-- Setting a clear bit adds its power of two. -/
theorem or_two_pow_eq_add (x k : Nat) (h : x.testBit k = false) : x ||| 2 ^ k = x + 2 ^ k := by
  have hdiv : x / 2 ^ k % 2 = 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq] at h
    have := Nat.mod_lt (x / 2 ^ k) (show 0 < 2 by decide)
    have h' : ¬ x / 2 ^ k % 2 = 1 := by simpa using h
    omega
  have hc : x % 2 ^ (k + 1) = x % 2 ^ k := by
    rw [Nat.mod_pow_succ, hdiv, Nat.mul_zero, Nat.add_zero]
  have hlt : x % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  have hx : 2 ^ (k + 1) * (x / 2 ^ (k + 1)) + x % 2 ^ k = x := by
    have := Nat.div_add_mod x (2 ^ (k + 1))
    rw [hc] at this
    exact this
  have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
  have hlt1 : x % 2 ^ k < 2 ^ (k + 1) := by omega
  have hlt2 : x % 2 ^ k + 2 ^ k < 2 ^ (k + 1) := by omega
  generalize x / 2 ^ (k + 1) = q at hx
  generalize x % 2 ^ k = r at hx hlt hlt1 hlt2
  have e1 := Nat.two_pow_add_eq_or_of_lt hlt1 q
  have e2 := Nat.or_two_pow_eq_add_of_lt hlt
  have e3 := Nat.two_pow_add_eq_or_of_lt hlt2 q
  rw [← hx, e1, Nat.or_assoc, e2, ← e3, ← e1, Nat.add_assoc]

/-- `remove` is the subtraction it was, made when the bit is set. -/
theorem toNat_remove (s : ByteSet) (b : UInt8) :
    (s.remove b).toNat = if s.toNat.testBit b.toNat then s.toNat - (1 <<< b.toNat) else s.toNat := by
  by_cases hbit : s.toNat.testBit b.toNat = true
  · simp only [hbit, ↓reduceIte, Nat.one_shiftLeft]
    have hclear : (s.remove b).toNat.testBit b.toNat = false := by
      rw [testBit_remove]; simp
    have hsum : (s.remove b).toNat + 2 ^ b.toNat = s.toNat := by
      rw [← or_two_pow_eq_add _ _ hclear]
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_or, testBit_remove, Nat.testBit_two_pow]
      by_cases hi : b.toNat = i
      · subst hi; simp [hbit]
      · simp [hi]
    omega
  · have hbit' : s.toNat.testBit b.toNat = false := by simpa using hbit
    simp only [hbit', Bool.false_eq_true, ↓reduceIte]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [testBit_remove]
    by_cases hi : b.toNat = i
    · subst hi; simp [hbit']
    · simp [hi]

/-- info: 'Leangrep.RegexAutomata.Util.Alphabet.ByteSet.toNat_remove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms toNat_remove

/-! ### A set is its number -/

/-- The number has 256 bits. -/
theorem toNat_lt (s : ByteSet) : s.toNat < 2 ^ 256 := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [testBit_toNat]
  have h1 : ¬ i < 64 := by omega
  have h2 : ¬ i < 128 := by omega
  have h3 : ¬ i < 192 := by omega
  simp only [h1, h2, h3, ↓reduceIte]
  exact word_testBit_ge s.w3 (i - 192) (by omega)

/-- info: 'Leangrep.RegexAutomata.Util.Alphabet.ByteSet.toNat_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms toNat_lt

/-- Two words with the same bits below 64 are equal. -/
theorem word_ext (a b : UInt64) (h : ∀ j, j < 64 → a.toNat.testBit j = b.toNat.testBit j) : a = b := by
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 64
  · exact h j hj
  · rw [word_testBit_ge a j (by omega), word_testBit_ge b j (by omega)]

/-- Two sets with the same number are the same four words. -/
theorem toNat_inj (a b : ByteSet) (h : a.toNat = b.toNat) : a = b := by
  have key : ∀ i, a.toNat.testBit i = b.toNat.testBit i := fun i => by rw [h]
  have e0 : a.w0 = b.w0 := word_ext _ _ fun j hj => by
    have := key j
    rw [testBit_toNat, testBit_toNat] at this
    simpa only [hj, ↓reduceIte] using this
  have e1 : a.w1 = b.w1 := word_ext _ _ fun j hj => by
    have := key (j + 64)
    rw [testBit_toNat, testBit_toNat] at this
    have h1 : ¬ j + 64 < 64 := by omega
    have h2 : j + 64 < 128 := by omega
    simpa only [h1, h2, ↓reduceIte, Nat.add_sub_cancel] using this
  have e2 : a.w2 = b.w2 := word_ext _ _ fun j hj => by
    have := key (j + 128)
    rw [testBit_toNat, testBit_toNat] at this
    have h1 : ¬ j + 128 < 64 := by omega
    have h2 : ¬ j + 128 < 128 := by omega
    have h3 : j + 128 < 192 := by omega
    simpa only [h1, h2, h3, ↓reduceIte, Nat.add_sub_cancel] using this
  have e3 : a.w3 = b.w3 := word_ext _ _ fun j hj => by
    have := key (j + 192)
    rw [testBit_toNat, testBit_toNat] at this
    have h1 : ¬ j + 192 < 64 := by omega
    have h2 : ¬ j + 192 < 128 := by omega
    have h3 : ¬ j + 192 < 192 := by omega
    simpa only [h1, h2, h3, ↓reduceIte, Nat.add_sub_cancel] using this
  cases a; cases b
  simp only at e0 e1 e2 e3
  rw [e0, e1, e2, e3]

/-- info: 'Leangrep.RegexAutomata.Util.Alphabet.ByteSet.toNat_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms toNat_inj

/-- `==` compares the numbers. -/
theorem beq_eq (a b : ByteSet) : (a == b) = (a.toNat == b.toNat) := by
  by_cases h : a = b
  · subst h
    have : (a == a) = true := by
      cases a
      simp [BEq.beq, instBEqByteSet.beq]
    simp [this]
  · have h' : ¬ a.toNat = b.toNat := fun e => h (toNat_inj a b e)
    have : (a == b) = false := by
      cases a; cases b
      simp only [ByteSet.mk.injEq, not_and] at h
      simp [BEq.beq, instBEqByteSet.beq]
      exact h
    simp [this, h']

/-- info: 'Leangrep.RegexAutomata.Util.Alphabet.ByteSet.beq_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms beq_eq

/-- `isEmpty` is the comparison with 0 it was. -/
theorem isEmpty_eq (s : ByteSet) : s.isEmpty = (s.toNat == 0) := by
  have z : (0 : UInt64).toNat = 0 := rfl
  have key : (s.w0 ||| s.w1 ||| s.w2 ||| s.w3) = 0 ↔ s.toNat = 0 := by
    rw [← UInt64.toNat_inj, z]
    simp only [toNat, UInt64.toNat_or, Nat.or_eq_zero_iff, Nat.shiftLeft_eq_zero_iff]
  unfold isEmpty
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact key

/-- info: 'Leangrep.RegexAutomata.Util.Alphabet.ByteSet.isEmpty_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isEmpty_eq

/-- `ofNat` keeps the 256 low bits of a number. -/
theorem toNat_ofNat (n : Nat) : (ByteSet.ofNat n).toNat = n % 2 ^ 256 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_toNat, Nat.testBit_mod_two_pow]
  simp only [ofNat, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h1 : i < 64
  · have l : i < 256 := by omega
    simp only [h1, l, ↓reduceIte, decide_true, Bool.true_and]
  · by_cases h2 : i < 128
    · have l : i < 256 := by omega
      have l' : i - 64 < 64 := by omega
      have e : 64 + (i - 64) = i := by omega
      simp only [h1, h2, l, l', e, ↓reduceIte, decide_true, Bool.true_and]
    · by_cases h3 : i < 192
      · have l : i < 256 := by omega
        have l' : i - 128 < 64 := by omega
        have e : 128 + (i - 128) = i := by omega
        simp only [h1, h2, h3, l, l', e, ↓reduceIte, decide_true, Bool.true_and]
      · have e : 192 + (i - 192) = i := by omega
        by_cases h4 : i < 256
        · have l' : i - 192 < 64 := by omega
          simp only [h1, h2, h3, h4, l', e, ↓reduceIte, decide_true, Bool.true_and]
        · have l' : ¬ i - 192 < 64 := by omega
          simp only [h1, h2, h3, h4, l', ↓reduceIte, decide_false, Bool.false_and]

/-- info: 'Leangrep.RegexAutomata.Util.Alphabet.ByteSet.toNat_ofNat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms toNat_ofNat

/-- A set is the set of its number. -/
theorem ofNat_toNat (s : ByteSet) : ByteSet.ofNat s.toNat = s :=
  toNat_inj _ _ (by rw [toNat_ofNat, Nat.mod_eq_of_lt (toNat_lt s)])

/-- info: 'Leangrep.RegexAutomata.Util.Alphabet.ByteSet.ofNat_toNat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ofNat_toNat

/-! ### `fromBytes` -/

/-- Sixteen bytes read as a number are below `2 ^ 128`. -/
theorem readU128_lt (slice : ByteArray) (off : Nat) : readU128 slice off < 2 ^ 128 := by
  have step : ∀ (l : List Nat) (acc : Nat), acc < 2 ^ 128 → (∀ i, i ∈ l → i < 16) →
      List.foldl (fun n i => n ||| (slice[off + i]!.toNat <<< (8 * i))) acc l < 2 ^ 128 := by
    intro l
    induction l with
    | nil => intro acc h _; exact h
    | cons a l ih =>
      intro acc h hl
      rw [List.foldl_cons]
      apply ih
      · apply Nat.or_lt_two_pow h
        have ha : a < 16 := hl a (by simp)
        have hb : slice[off + a]!.toNat < 2 ^ 8 := (slice[off + a]!).toNat_lt
        rw [Nat.shiftLeft_eq]
        calc slice[off + a]!.toNat * 2 ^ (8 * a) < 2 ^ 8 * 2 ^ (8 * a) :=
              Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos _)
          _ = 2 ^ (8 + 8 * a) := by rw [Nat.pow_add]
          _ ≤ 2 ^ 128 := Nat.pow_le_pow_right (by decide) (by omega)
      · intro i hi; exact hl i (by simp [hi])
  simp only [readU128, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    List.forIn_pure_yield_eq_foldl]
  exact step _ 0 (Nat.two_pow_pos 128) (by intro i hi; simp [List.mem_range'] at hi; omega)

/-- `fromBytes` reads the number it read: the low bucket and, from the same offset (D-024), the high
one. Written with `Except.map`, the right side is the body of `fromBytes` before P18.5b, the number
in place of the set. -/
theorem fromBytes_toNat (slice : ByteArray) (off : Nat) :
    (ByteSet.fromBytes slice off).map (fun p => (p.1.toNat, p.2)) =
      (do
        checkSliceLen slice off 32 "byte set"
        let (low, nr1) ← tryReadU128 slice off "byte set low bucket"
        let (high, nr2) ← tryReadU128 slice off "byte set high bucket"
        return (low ||| (high <<< 128), nr1 + nr2)) := by
  have hlt := readU128_lt slice off
  have hbound : readU128 slice off ||| (readU128 slice off <<< 128) < 2 ^ 256 := by
    apply Nat.or_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by decide)))
    rw [Nat.shiftLeft_eq]
    calc readU128 slice off * 2 ^ 128 < 2 ^ 128 * 2 ^ 128 :=
          Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos _)
      _ = 2 ^ 256 := by rw [← Nat.pow_add]
  unfold fromBytes tryReadU128 checkSliceLen
  by_cases h32 : slice.size - off < 32
  · simp [h32, Except.map, bind, Except.bind]
  · by_cases h16 : slice.size - off < 16
    · omega
    · simp [h32, h16, Except.map, bind, Except.bind, pure, Except.pure, toNat_ofNat,
        Nat.mod_eq_of_lt hbound]

/-- info: 'Leangrep.RegexAutomata.Util.Alphabet.ByteSet.fromBytes_toNat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fromBytes_toNat

end ByteSet
end Leangrep.RegexAutomata.Util.Alphabet
