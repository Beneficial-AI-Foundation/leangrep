/-!
# Facts about masks of `UInt32` (PLAN.md P13.16, P13.21)

The lemmas say nothing about the port: they are what the UTF-8 proofs need of `x &&& ~~~m` and
`x ||| m` for the masks `m = 2^k - 1` of `Utf8Sequences.splitContinuation`. They are proved by hand
(DECISIONS.md A-25: P13.16 used a bit-blasting decision procedure, whose per-lemma axiom P13.21,
session 194, removed): move to `Nat`, where `x &&& ~~~m` is `x - x % 2^k` and `x ||| m` is `x - x % 2^k + (2^k - 1)`, and
finish with `omega`. The `Nat` helpers are the generic-in-the-mask proofs of
`LeangrepProofs/RegexSyntax/Utf8.lean` (copied from the port, P13.41), here with `k = 6`.

Lemmas: `or_mask_lt`.
-/
namespace Leangrep.Proofs.BitMask

private theorem testBit_notMask (k i : Nat) (hk : k ≤ 32) :
    (UInt32.size - 1 - (2 ^ k - 1)).testBit i = decide (k ≤ i ∧ i < 32) := by
  have h1 : UInt32.size - 1 - (2 ^ k - 1) = 2 ^ k * (2 ^ (32 - k) - 1) := by
    have h2 : 2 ^ k * 2 ^ (32 - k) = 2 ^ 32 := by rw [← Nat.pow_add]; congr 1; omega
    have h3 : 0 < 2 ^ k := Nat.two_pow_pos k
    have h4 : 0 < 2 ^ (32 - k) := Nat.two_pow_pos _
    have h5 : UInt32.size = 2 ^ 32 := rfl
    rw [Nat.mul_sub, Nat.mul_one, h2, h5]
    omega
  rw [h1, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one]
  by_cases h : k ≤ i <;> by_cases h' : i < 32 <;> simp [h, h'] <;> omega

private theorem and_notMask (x k : Nat) (hx : x < 2 ^ 32) (hk : k ≤ 32) :
    x &&& (UInt32.size - 1 - (2 ^ k - 1)) = 2 ^ k * (x / 2 ^ k) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, testBit_notMask k i hk, Nat.testBit_two_pow_mul, Nat.testBit_div_two_pow]
  by_cases h : k ≤ i
  · by_cases h' : i < 32
    · simp [h, h']
    · have : x.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
      have : x.testBit (i - k + k) = false := by rw [Nat.sub_add_cancel h]; assumption
      simp [*]
  · simp [h]

private theorem or_mask (x k : Nat) :
    x ||| (2 ^ k - 1) = 2 ^ k * (x / 2 ^ k) + (2 ^ k - 1) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hp : 2 ^ k - 1 < 2 ^ k := Nat.sub_lt (Nat.two_pow_pos k) (by decide)
  rw [Nat.testBit_or, Nat.testBit_two_pow_mul_add _ hp, Nat.testBit_div_two_pow,
    Nat.testBit_two_pow_sub_one]
  by_cases h : i < k
  · simp [h]
  · simp [h]; rw [Nat.sub_add_cancel (by omega)]

private theorem arith (a x y : Nat) (ha : 0 < a) (hxy : x ≤ y) (h : x - x % a ≠ y - y % a) :
    x - x % a + (a - 1) < y := by
  have hx := Nat.div_add_mod x a
  have hy := Nat.div_add_mod y a
  have hxm := Nat.mod_lt x ha
  have hym := Nat.mod_lt y ha
  have hq : x / a ≤ y / a := Nat.div_le_div_right hxy
  have hne : x / a ≠ y / a := by
    intro e
    apply h
    rw [e] at hx
    omega
  have hlt : x / a + 1 ≤ y / a := by omega
  have hmul : a * (x / a + 1) ≤ a * (y / a) := Nat.mul_le_mul_left a hlt
  rw [Nat.mul_add, Nat.mul_one] at hmul
  omega

/-- Two values whose high parts (all but the low six bits) differ, the smaller `x` first: setting
all six low bits of `x` still leaves it below `y`. -/
theorem or_mask_lt (x y : UInt32) (h : (x &&& ~~~0x3F) ≠ (y &&& ~~~0x3F)) (hxy : x ≤ y) :
    (x ||| 0x3F) < y := by
  have hm : (0x3F : UInt32).toNat = 2 ^ 6 - 1 := by decide
  have hn : ∀ z : UInt32, (z &&& ~~~0x3F).toNat = z.toNat - z.toNat % 2 ^ 6 := by
    intro z
    have := Nat.div_add_mod z.toNat (2 ^ 6)
    rw [UInt32.toNat_and, UInt32.toNat_not, hm, and_notMask z.toNat 6 z.toNat_lt_size (by decide)]
    omega
  have h' : x.toNat - x.toNat % 2 ^ 6 ≠ y.toNat - y.toNat % 2 ^ 6 := by
    rw [← hn x, ← hn y]
    exact fun e => h (UInt32.toNat_inj.1 e)
  have hor : (x ||| 0x3F).toNat = x.toNat - x.toNat % 2 ^ 6 + (2 ^ 6 - 1) := by
    have := Nat.div_add_mod x.toNat (2 ^ 6)
    rw [UInt32.toNat_or, hm, or_mask x.toNat 6]
    omega
  rw [UInt32.lt_iff_toNat_lt, hor]
  exact arith _ _ _ (Nat.two_pow_pos 6) (UInt32.le_iff_toNat_le.1 hxy) h'

/-- info: 'Leangrep.Proofs.BitMask.or_mask_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms or_mask_lt

end Leangrep.Proofs.BitMask
