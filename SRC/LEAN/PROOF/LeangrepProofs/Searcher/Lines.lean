import CODE.Leangrep.Searcher.Lines
import PROOF.LeangrepProofs.Memchr
import SPEC.LeangrepSpec.Defs.Searcher.Lines

/-!
# Lines: `LineStep.next`, `Lines.locate` and `Lines.countRange`

Proofs about `Leangrep/Searcher/Lines.lean` (`searcher/src/lines.rs`). `IsLine t bytes stop s e`
says `[s, e)` is a line of `bytes[.. stop]`: not empty, no terminator before its last byte, and
it ends with a terminator or at `stop`.

Main theorems:
* `LineStep.next_spec`: `next` returns `none` exactly when the range is empty, and otherwise the
  line that starts at `pos` (an `IsLine`) with the stepper moved to its end.
* `locate_zero_spec`: `Lines.locate` on the zero-width range at `i` returns the line that holds
  `i`: an `IsLine` that starts at 0 or just after a terminator.

* `countRange_eq` and `count_eq` (P13.11): `Lines.countRange` and `Lines.count` count the bytes equal
  to the terminator in the range, by induction on the `USize` loop `Lines.countFrom` (its result is
  `acc` plus the matches, and does not wrap).
* `countFromWords_eq` (P21.2): the loop `countRange` runs, eight bytes a step, is `Lines.countFrom`.

The two line theorems go through `memchr_eq_some_iff`, `memchr_eq_none_iff`, `memrchr_eq_some_iff` and
`memrchr_eq_none_iff` of `LeangrepProofs/Memchr.lean`.
-/

namespace Leangrep.Searcher
open Leangrep.Matcher

-- (a definition the specs are stated with: moved to `SPEC/LeangrepSpec/Defs/Searcher/Lines.lean`)

/-- primary-spec (grep-searcher): `LineStep.next` returns the next line of the range and moves past it, or `none`
exactly when the range is used up. -/
theorem LineStep.next_spec (st : LineStep) (bytes : ByteArray) (h : st.end ≤ bytes.size)
    (hsz : bytes.size < USize.size) :
    (st.next bytes = none ↔ st.end ≤ st.pos) ∧
    (∀ s e st', st.next bytes = some ((s, e), st') →
      s = st.pos ∧ IsLine st.lineTerm bytes st.end s e ∧ st' = { st with pos := e }) := by
  have hmin : min st.end bytes.size = st.end := Nat.min_eq_left h
  unfold LineStep.next
  cases hm : Memchr.memchr st.lineTerm bytes st.pos st.end with
  | some i =>
    rw [Memchr.memchr_eq_some_iff _ _ _ _ _ hsz, hmin] at hm
    obtain ⟨h1, h2, h3, h4⟩ := hm
    refine ⟨?_, ?_⟩
    · simp only [reduceCtorEq, false_iff]; omega
    · intro s e st' hs
      simp only [Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hs
      refine ⟨rfl, ⟨by omega, by omega, ?_, Or.inl ?_⟩, rfl⟩
      · intro j hj1 hj2
        have := h4 j hj1 (by omega)
        simpa using this
      · simpa using h3
  | none =>
    rw [Memchr.memchr_eq_none_iff _ _ _ _ hsz, hmin] at hm
    by_cases hp : st.pos < st.end
    · simp only [hp, ite_true]
      refine ⟨by simp; omega, ?_⟩
      intro s e st' hs
      simp only [Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hs
      refine ⟨rfl, ⟨hp, Nat.le_refl _, ?_, Or.inr rfl⟩, rfl⟩
      intro j hj1 hj2
      exact hm j hj1 (by omega)
    · simp only [hp, ite_false]
      refine ⟨by simp; omega, ?_⟩
      intro s e st' hs
      simp at hs

/-- info: 'Leangrep.Searcher.LineStep.next_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LineStep.next_spec

/-- `locate` on the zero-width range the fast path passes: the line that holds offset `i`. -/
theorem locate_zero_spec (bytes : ByteArray) (t : UInt8) (i : Nat) (hi : i < bytes.size)
    (hsz : bytes.size < USize.size) :
    let l := Lines.locate bytes t (Match.zero i)
    l.start ≤ i ∧ i < l.end ∧ IsLine t bytes bytes.size l.start l.end ∧
      (l.start = 0 ∨ bytes[l.start - 1]! = t) := by
  have hmin : min i bytes.size = i := Nat.min_eq_left (Nat.le_of_lt hi)
  have hmin2 : min bytes.size bytes.size = bytes.size := Nat.min_self _
  -- the start `a`
  obtain ⟨a, ha, haI, haT, hP⟩ : ∃ a, ((Memchr.memrchr t bytes 0 i).map (· + 1) |>.getD 0) = a ∧
      a ≤ i ∧ (a = 0 ∨ bytes[a - 1]! = t) ∧ ∀ j, a ≤ j → j < i → bytes[j]! ≠ t := by
    cases hr : Memchr.memrchr t bytes 0 i with
    | some k =>
      rw [Memchr.memrchr_eq_some_iff _ _ _ _ _ hsz, hmin] at hr
      obtain ⟨_, h2, h3, h4⟩ := hr
      refine ⟨k + 1, rfl, by omega, Or.inr (by simpa using h3), ?_⟩
      intro j hj1 hj2
      have := h4 j (by omega) hj2
      simpa using this
    | none =>
      rw [Memchr.memrchr_eq_none_iff _ _ _ _ hsz, hmin] at hr
      exact ⟨0, rfl, by omega, Or.inl rfl, fun j _ hj => hr j (by omega) hj⟩
  have hc : ¬ (i > a ∧ bytes[i - 1]! == t) := by
    rintro ⟨h1, h2⟩
    exact hP (i - 1) (by omega) (by omega) (by simpa using h2)
  -- the end `e`
  obtain ⟨e, he, haE, heS, hQ, hT⟩ : ∃ e, ((Memchr.memchr t bytes i).map (· + 1) |>.getD bytes.size) = e ∧
      i < e ∧ e ≤ bytes.size ∧ (∀ j, i ≤ j → j + 1 < e → bytes[j]! ≠ t) ∧
      (bytes[e - 1]! = t ∨ e = bytes.size) := by
    cases hr : Memchr.memchr t bytes i with
    | some k =>
      rw [Memchr.memchr_eq_some_iff _ _ _ _ _ hsz, hmin2] at hr
      obtain ⟨h1, h2, h3, h4⟩ := hr
      refine ⟨k + 1, rfl, by omega, by omega, ?_, Or.inl (by simpa using h3)⟩
      intro j hj1 hj2
      have := h4 j hj1 (by omega)
      simpa using this
    | none =>
      rw [Memchr.memchr_eq_none_iff _ _ _ _ hsz, hmin2] at hr
      exact ⟨bytes.size, rfl, hi, Nat.le_refl _, fun j hj1 hj2 => hr j hj1 (by omega), Or.inr rfl⟩
  intro l
  have hl : l = Match.new a e := by
    show Lines.locate bytes t (Match.zero i) = _
    unfold Lines.locate
    simp only [Match.zero]
    have hc' : ¬ ((decide (i > a) && bytes[i - 1]! == t) = true) := by simpa using hc
    simp only [ha, he, hc', Bool.false_eq_true, ite_false]
  rw [hl]
  have hae : a ≤ e := by omega
  simp only [Match.new, hae, ite_true]
  refine ⟨haI, haE, ⟨by omega, heS, ?_, hT⟩, haT⟩
  intro j hj1 hj2
  by_cases hji : j < i
  · exact hP j hj1 hji
  · exact hQ j (by omega) hj2

/-- info: 'Leangrep.Searcher.locate_zero_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms locate_zero_spec

/-- A list count over `range (m + 1)` peels its first index. -/
private theorem length_filter_range_succ (p : Nat → Bool) (m : Nat) :
    ((List.range (m + 1)).filter p).length =
      (if p 0 then 1 else 0) + ((List.range m).filter fun d => p (d + 1)).length := by
  rw [List.range_succ_eq_map, List.filter_cons]
  by_cases h : p 0 = true
  · simp [h, List.filter_map, Function.comp_def]; omega
  · simp [h, List.filter_map, Function.comp_def]

/-- `Lines.countFrom` adds the matching indices of `[i, stop)` to `acc`; the sum stays below
`USize.size`, so it does not wrap. -/
private theorem countFrom_spec (t : UInt8) (bytes : ByteArray) (stop : USize)
    (h : stop.toNat ≤ bytes.size) :
    ∀ (n : Nat) (i acc : USize), stop.toNat - i.toNat = n → i.toNat ≤ stop.toNat →
      acc.toNat + n < USize.size →
      (Lines.countFrom t bytes i stop h acc).toNat =
        acc.toNat + ((List.range n).filter fun d => bytes[i.toNat + d]! == t).length := by
  intro n
  induction n with
  | zero =>
    intro i acc hn hle _
    have hi : ¬ i < stop := by rw [USize.lt_iff_toNat_lt]; omega
    rw [Lines.countFrom]; simp [hi]
  | succ n ih =>
    intro i acc hn hle hacc
    have hi : i < stop := by rw [USize.lt_iff_toNat_lt]; omega
    have hlt := USize.lt_iff_toNat_lt.mp hi
    have hs := Leangrep.Proofs.toNat_succ_of_lt i stop hi
    have hu := Leangrep.Proofs.uget_eq bytes i (Nat.lt_of_lt_of_le hlt h)
    rw [Lines.countFrom]; simp only [hi, dite_true, hu]
    rw [length_filter_range_succ]
    have e : ∀ d, bytes[(i + 1).toNat + d]! = bytes[i.toNat + (d + 1)]! := by
      intro d; rw [hs]; congr 1; omega
    by_cases hb : (bytes[i.toNat]! == t) = true
    · have hacc1 : (acc + 1).toNat = acc.toNat + 1 := by
        rw [USize.toNat_add]
        have h1 : (1 : USize).toNat = 1 := by simp
        rw [h1]; exact Nat.mod_eq_of_lt (by have := USize.size_eq_two_pow; omega)
      simp only [hb, ite_true, Nat.add_zero]
      rw [ih (i + 1) (acc + 1) (by omega) (by omega) (by omega), hacc1]
      simp only [e]; omega
    · have hb' : (bytes[i.toNat]! == t) = false := by simpa using hb
      simp only [hb', Bool.false_eq_true, ite_false]
      rw [ih (i + 1) acc (by omega) (by omega) (by omega)]
      simp only [e, hb', Bool.false_eq_true, ite_false, Nat.add_zero]
      omega

/-! ### `countFromWords` is `countFrom` (PLAN.md P21.2)

`Lines.countFromWords` reads eight bytes as one word (`word8`) and counts its bytes equal to the
terminator with `zeroBytes`. The proof moves the word to `Nat` as eight byte lanes (`Lanes.L`): `&&&`,
`|||` and `^^^` act lane by lane (`and_lane`, `or_lane`, `xor_lane`, by `Nat.testBit`), the additions
and the complement are linear arithmetic on the lanes (`omega`), one byte's flag is decided for all
256 values (`byte_flag`), and the multiply that adds the eight flags is decided for the 256 flag
patterns (`sum_L`). Then eight steps of `countFrom` are one word step (`countFrom_eight`). -/

namespace Lanes

/-- Eight byte lanes as one number, the first lowest. -/
def L (a0 a1 a2 a3 a4 a5 a6 a7 : Nat) : Nat :=
  a0 + 256 * (a1 + 256 * (a2 + 256 * (a3 + 256 * (a4 + 256 * (a5 + 256 * (a6 + 256 * a7))))))

theorem lane_testBit (a A i : Nat) (ha : a < 256) :
    (a + 256 * A).testBit i = if i < 8 then a.testBit i else A.testBit (i - 8) := by
  have h : a + 256 * A = 2 ^ 8 * A + a := by omega
  rw [h, Nat.testBit_two_pow_mul_add _ (by omega)]

theorem and_lane (a c A C : Nat) (ha : a < 256) (hc : c < 256) :
    (a + 256 * A) &&& (c + 256 * C) = (a &&& c) + 256 * (A &&& C) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, lane_testBit _ _ _ ha, lane_testBit _ _ _ hc,
    lane_testBit _ _ _ (Nat.lt_of_le_of_lt Nat.and_le_left ha)]
  split <;> simp [Nat.testBit_and]

theorem or_lane (a c A C : Nat) (ha : a < 256) (hc : c < 256) :
    (a + 256 * A) ||| (c + 256 * C) = (a ||| c) + 256 * (A ||| C) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, lane_testBit _ _ _ ha, lane_testBit _ _ _ hc,
    lane_testBit _ _ _ (Nat.or_lt_two_pow (n := 8) ha hc)]
  split <;> simp [Nat.testBit_or]

theorem xor_lane (a c A C : Nat) (ha : a < 256) (hc : c < 256) :
    (a + 256 * A) ^^^ (c + 256 * C) = (a ^^^ c) + 256 * (A ^^^ C) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor, lane_testBit _ _ _ ha, lane_testBit _ _ _ hc,
    lane_testBit _ _ _ (Nat.xor_lt_two_pow (n := 8) ha hc)]
  split <;> simp [Nat.testBit_xor]

set_option maxRecDepth 100000 in
/-- One byte of `zeroBytes`' flag word: `0x80` for a zero byte, else 0. -/
theorem byte_flag : ∀ a, a < 256 →
    (255 - (((a &&& 127) + 127) ||| a)) &&& 128 = if a = 0 then 128 else 0 := by decide

/-- `zeroBytes`' flag word on numbers. -/
def zl (x : Nat) : Nat :=
  (2 ^ 64 - 1 - (((x &&& 0x7f7f7f7f7f7f7f7f) + 0x7f7f7f7f7f7f7f7f) ||| x)) &&& 0x8080808080808080

def flag (a : Nat) : Nat := if a = 0 then 1 else 0

theorem L_and (a0 a1 a2 a3 a4 a5 a6 a7 c0 c1 c2 c3 c4 c5 c6 c7 : Nat)
    (h0 : a0 < 256) (h1 : a1 < 256) (h2 : a2 < 256) (h3 : a3 < 256) (h4 : a4 < 256) (h5 : a5 < 256) (h6 : a6 < 256)
    (k0 : c0 < 256) (k1 : c1 < 256) (k2 : c2 < 256) (k3 : c3 < 256) (k4 : c4 < 256) (k5 : c5 < 256) (k6 : c6 < 256) :
    L a0 a1 a2 a3 a4 a5 a6 a7 &&& L c0 c1 c2 c3 c4 c5 c6 c7 =
      L (a0 &&& c0) (a1 &&& c1) (a2 &&& c2) (a3 &&& c3) (a4 &&& c4) (a5 &&& c5) (a6 &&& c6) (a7 &&& c7) := by
  unfold L
  rw [and_lane _ _ _ _ h0 k0, and_lane _ _ _ _ h1 k1, and_lane _ _ _ _ h2 k2, and_lane _ _ _ _ h3 k3,
    and_lane _ _ _ _ h4 k4, and_lane _ _ _ _ h5 k5, and_lane _ _ _ _ h6 k6]

theorem L_or (a0 a1 a2 a3 a4 a5 a6 a7 c0 c1 c2 c3 c4 c5 c6 c7 : Nat)
    (h0 : a0 < 256) (h1 : a1 < 256) (h2 : a2 < 256) (h3 : a3 < 256) (h4 : a4 < 256) (h5 : a5 < 256) (h6 : a6 < 256)
    (k0 : c0 < 256) (k1 : c1 < 256) (k2 : c2 < 256) (k3 : c3 < 256) (k4 : c4 < 256) (k5 : c5 < 256) (k6 : c6 < 256) :
    L a0 a1 a2 a3 a4 a5 a6 a7 ||| L c0 c1 c2 c3 c4 c5 c6 c7 =
      L (a0 ||| c0) (a1 ||| c1) (a2 ||| c2) (a3 ||| c3) (a4 ||| c4) (a5 ||| c5) (a6 ||| c6) (a7 ||| c7) := by
  unfold L
  rw [or_lane _ _ _ _ h0 k0, or_lane _ _ _ _ h1 k1, or_lane _ _ _ _ h2 k2, or_lane _ _ _ _ h3 k3,
    or_lane _ _ _ _ h4 k4, or_lane _ _ _ _ h5 k5, or_lane _ _ _ _ h6 k6]

theorem L_xor (a0 a1 a2 a3 a4 a5 a6 a7 c0 c1 c2 c3 c4 c5 c6 c7 : Nat)
    (h0 : a0 < 256) (h1 : a1 < 256) (h2 : a2 < 256) (h3 : a3 < 256) (h4 : a4 < 256) (h5 : a5 < 256) (h6 : a6 < 256)
    (k0 : c0 < 256) (k1 : c1 < 256) (k2 : c2 < 256) (k3 : c3 < 256) (k4 : c4 < 256) (k5 : c5 < 256) (k6 : c6 < 256) :
    L a0 a1 a2 a3 a4 a5 a6 a7 ^^^ L c0 c1 c2 c3 c4 c5 c6 c7 =
      L (a0 ^^^ c0) (a1 ^^^ c1) (a2 ^^^ c2) (a3 ^^^ c3) (a4 ^^^ c4) (a5 ^^^ c5) (a6 ^^^ c6) (a7 ^^^ c7) := by
  unfold L
  rw [xor_lane _ _ _ _ h0 k0, xor_lane _ _ _ _ h1 k1, xor_lane _ _ _ _ h2 k2, xor_lane _ _ _ _ h3 k3,
    xor_lane _ _ _ _ h4 k4, xor_lane _ _ _ _ h5 k5, xor_lane _ _ _ _ h6 k6]

/-- The low seven bits plus 127 stay in the byte. -/
theorem low7 (a : Nat) : (a &&& 127) + 127 < 256 := by
  have : a &&& 127 ≤ 127 := Nat.and_le_right
  omega

theorem mid_lt (a : Nat) (ha : a < 256) : ((a &&& 127) + 127) ||| a < 256 :=
  Nat.or_lt_two_pow (n := 8) (low7 a) ha

/-- The flag word of eight lanes: `0x80` in the lane of each zero byte. -/
theorem zl_L (a0 a1 a2 a3 a4 a5 a6 a7 : Nat)
    (h0 : a0 < 256) (h1 : a1 < 256) (h2 : a2 < 256) (h3 : a3 < 256) (h4 : a4 < 256) (h5 : a5 < 256) (h6 : a6 < 256)
    (h7 : a7 < 256) :
    zl (L a0 a1 a2 a3 a4 a5 a6 a7) =
      L (128 * flag a0) (128 * flag a1) (128 * flag a2) (128 * flag a3) (128 * flag a4) (128 * flag a5)
        (128 * flag a6) (128 * flag a7) := by
  have e7 : (0x7f7f7f7f7f7f7f7f : Nat) = L 127 127 127 127 127 127 127 127 := by decide
  have e8 : (0x8080808080808080 : Nat) = L 128 128 128 128 128 128 128 128 := by decide
  unfold zl
  rw [e7, e8, L_and _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)]
  have s : ∀ u0 u1 u2 u3 u4 u5 u6 u7 : Nat, L u0 u1 u2 u3 u4 u5 u6 u7 + L 127 127 127 127 127 127 127 127 =
      L (u0 + 127) (u1 + 127) (u2 + 127) (u3 + 127) (u4 + 127) (u5 + 127) (u6 + 127) (u7 + 127) := by
    intros; unfold L; omega
  rw [s, L_or _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (low7 a0) (low7 a1) (low7 a2) (low7 a3) (low7 a4) (low7 a5) (low7 a6)
    h0 h1 h2 h3 h4 h5 h6]
  have n : ∀ g0 g1 g2 g3 g4 g5 g6 g7 : Nat, g0 < 256 → g1 < 256 → g2 < 256 → g3 < 256 → g4 < 256 → g5 < 256 →
      g6 < 256 → g7 < 256 → 2 ^ 64 - 1 - L g0 g1 g2 g3 g4 g5 g6 g7 =
        L (255 - g0) (255 - g1) (255 - g2) (255 - g3) (255 - g4) (255 - g5) (255 - g6) (255 - g7) := by
    intros; unfold L; omega
  rw [n _ _ _ _ _ _ _ _ (mid_lt a0 h0) (mid_lt a1 h1) (mid_lt a2 h2) (mid_lt a3 h3) (mid_lt a4 h4) (mid_lt a5 h5)
    (mid_lt a6 h6) (mid_lt a7 h7),
    L_and _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    byte_flag a0 h0, byte_flag a1 h1, byte_flag a2 h2, byte_flag a3 h3, byte_flag a4 h4, byte_flag a5 h5,
    byte_flag a6 h6, byte_flag a7 h7]
  simp only [flag]
  congr 1 <;> split <;> rfl

/-- The multiply adds the eight flags into the top byte. -/
theorem sum_L (e0 e1 e2 e3 e4 e5 e6 e7 : Nat) (h0 : e0 ≤ 1) (h1 : e1 ≤ 1) (h2 : e2 ≤ 1) (h3 : e3 ≤ 1)
    (h4 : e4 ≤ 1) (h5 : e5 ≤ 1) (h6 : e6 ≤ 1) (h7 : e7 ≤ 1) :
    (L (128 * e0) (128 * e1) (128 * e2) (128 * e3) (128 * e4) (128 * e5) (128 * e6) (128 * e7) / 128 *
      0x0101010101010101 % 2 ^ 64) / 2 ^ 56 = e0 + e1 + e2 + e3 + e4 + e5 + e6 + e7 := by
  have c0 : e0 = 0 ∨ e0 = 1 := by omega
  have c1 : e1 = 0 ∨ e1 = 1 := by omega
  have c2 : e2 = 0 ∨ e2 = 1 := by omega
  have c3 : e3 = 0 ∨ e3 = 1 := by omega
  have c4 : e4 = 0 ∨ e4 = 1 := by omega
  have c5 : e5 = 0 ∨ e5 = 1 := by omega
  have c6 : e6 = 0 ∨ e6 = 1 := by omega
  have c7 : e7 = 0 ∨ e7 = 1 := by omega
  rcases c0 with rfl | rfl <;> rcases c1 with rfl | rfl <;> rcases c2 with rfl | rfl <;>
    rcases c3 with rfl | rfl <;> rcases c4 with rfl | rfl <;> rcases c5 with rfl | rfl <;>
    rcases c6 with rfl | rfl <;> rcases c7 with rfl | rfl <;> decide


open Lines

theorem zeroBytes_toNat (w : UInt64) :
    (zeroBytes w).toNat = (zl w.toNat / 128 * 0x0101010101010101 % 2 ^ 64) / 2 ^ 56 := by
  have hw := w.toNat_lt
  have hand : w.toNat &&& 0x7f7f7f7f7f7f7f7f ≤ 0x7f7f7f7f7f7f7f7f := Nat.and_le_right
  simp only [zeroBytes, zl, UInt64.toNat_shiftRight, UInt64.toNat_mul, UInt64.toNat_and, UInt64.toNat_not,
    UInt64.toNat_or, UInt64.toNat_add, UInt64.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have e : ((w.toNat &&& 0x7f7f7f7f7f7f7f7f) + 0x7f7f7f7f7f7f7f7f) % 18446744073709551616 =
      (w.toNat &&& 0x7f7f7f7f7f7f7f7f) + 0x7f7f7f7f7f7f7f7f := Nat.mod_eq_of_lt (by omega)
  simp [e]

/-- A byte widened and shifted into lane `k`. -/
theorem lane_shift (b : UInt8) (k : UInt64) (n : Nat) (hn : k.toNat = n) (hk : n ≤ 56) :
    (b.toUInt64 <<< k).toNat = b.toNat * 2 ^ n := by
  have hb := b.toNat_lt
  have hk' : k.toNat % 64 = n := by rw [hn]; exact Nat.mod_eq_of_lt (by omega)
  rw [UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64, hk', Nat.shiftLeft_eq]
  apply Nat.mod_eq_of_lt
  calc b.toNat * 2 ^ n ≤ 255 * 2 ^ 56 :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) hk)
    _ < 2 ^ 64 := by decide

/-- Eight bytes joined by `|||` are the eight lanes. -/
theorem join8 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    (b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24) |||
      (b4.toUInt64 <<< 32) ||| (b5.toUInt64 <<< 40) ||| (b6.toUInt64 <<< 48) ||| (b7.toUInt64 <<< 56)).toNat =
      L b0.toNat b1.toNat b2.toNat b3.toNat b4.toNat b5.toNat b6.toNat b7.toNat := by
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt; have h3 := b3.toNat_lt
  have h4 := b4.toNat_lt; have h5 := b5.toNat_lt; have h6 := b6.toNat_lt; have h7 := b7.toNat_lt
  simp only [UInt64.toNat_or, lane_shift _ 8 8 rfl (by decide), lane_shift _ 16 16 rfl (by decide),
    lane_shift _ 24 24 rfl (by decide), lane_shift _ 32 32 rfl (by decide), lane_shift _ 40 40 rfl (by decide),
    lane_shift _ 48 48 rfl (by decide), lane_shift _ 56 56 rfl (by decide), UInt8.toNat_toUInt64]
  have o : ∀ (x y n : Nat), x < 2 ^ n → x ||| y * 2 ^ n = x + y * 2 ^ n := by
    intro x y n hx
    rw [Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hx, Nat.add_comm]
  rw [o b0.toNat b1.toNat 8 (by omega), o _ b2.toNat 16 (by omega), o _ b3.toNat 24 (by omega),
    o _ b4.toNat 32 (by omega), o _ b5.toNat 40 (by omega), o _ b6.toNat 48 (by omega),
    o _ b7.toNat 56 (by omega)]
  unfold L; omega

theorem flag_xor (b t : UInt8) : flag (b.toNat ^^^ t.toNat) = if b == t then 1 else 0 := by
  have h : (b.toNat ^^^ t.toNat = 0) ↔ b = t := by
    rw [← UInt8.toNat_xor, ← UInt8.xor_eq_zero_iff, ← UInt8.toNat_inj]; rfl
  unfold flag
  by_cases hb : b = t
  · simp [hb]
  · have : ¬ (b.toNat ^^^ t.toNat = 0) := fun e => hb (h.mp e)
    simp [this, hb]

/-- The word step counts the bytes equal to `t` among the eight. -/
theorem count8 (t b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    (zeroBytes ((b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24) |||
      (b4.toUInt64 <<< 32) ||| (b5.toUInt64 <<< 40) ||| (b6.toUInt64 <<< 48) ||| (b7.toUInt64 <<< 56)) ^^^
        (t.toUInt64 * 0x0101010101010101))).toNat =
      (if b0 == t then 1 else 0) + (if b1 == t then 1 else 0) + (if b2 == t then 1 else 0) +
      (if b3 == t then 1 else 0) + (if b4 == t then 1 else 0) + (if b5 == t then 1 else 0) +
      (if b6 == t then 1 else 0) + (if b7 == t then 1 else 0) := by
  have ht := t.toNat_lt
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt; have h3 := b3.toNat_lt
  have h4 := b4.toNat_lt; have h5 := b5.toNat_lt; have h6 := b6.toNat_lt; have h7 := b7.toNat_lt
  have hp : (t.toUInt64 * 0x0101010101010101).toNat =
      L t.toNat t.toNat t.toNat t.toNat t.toNat t.toNat t.toNat t.toNat := by
    rw [UInt64.toNat_mul, UInt8.toNat_toUInt64]
    show t.toNat * 0x0101010101010101 % 2 ^ 64 = _
    unfold L; omega
  have x : ∀ b : UInt8, b.toNat ^^^ t.toNat < 256 := fun b => Nat.xor_lt_two_pow (n := 8) b.toNat_lt ht
  have f : ∀ a, flag a ≤ 1 := by intro a; unfold flag; split <;> omega
  rw [zeroBytes_toNat, UInt64.toNat_xor, join8, hp,
    L_xor _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 ht ht ht ht ht ht ht,
    zl_L _ _ _ _ _ _ _ _ (x b0) (x b1) (x b2) (x b3) (x b4) (x b5) (x b6) (x b7),
    sum_L _ _ _ _ _ _ _ _ (f _) (f _) (f _) (f _) (f _) (f _) (f _) (f _)]
  simp only [flag_xor]

end Lanes

open Lines Lanes

/-- One step of `countFrom`, the count as a sum. -/
private theorem countFrom_step (t : UInt8) (bytes : ByteArray) (i stop : USize) (h : stop.toNat ≤ bytes.size)
    (acc : USize) (hi : i < stop) :
    Lines.countFrom t bytes i stop h acc =
      Lines.countFrom t bytes (i + 1) stop h
        (acc + (if bytes.uget i (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hi) h) == t then 1 else 0)) := by
  rw [Lines.countFrom]
  simp only [hi, dite_true]
  split <;> simp

private theorem toNat_add_room (i stop k : USize) (n : Nat) (hn : k.toNat = n) (hk : n ≤ 8)
    (h8 : i.toNat + 8 ≤ stop.toNat) : (i + k).toNat = i.toNat + n := by
  have hsz := stop.toNat_lt_size
  have := USize.size_eq_two_pow
  rw [USize.toNat_add, hn]
  exact Nat.mod_eq_of_lt (by omega)

private theorem ofNat_flag (c : Bool) : USize.ofNat (if c then 1 else 0) = if c then 1 else 0 := by
  cases c <;> rfl

/-- Eight steps of `countFrom` are one word step. -/
private theorem countFrom_eight (t : UInt8) (bytes : ByteArray) (i stop : USize) (h : stop.toNat ≤ bytes.size)
    (acc : USize) (hroom : i.toNat + 8 ≤ stop.toNat) :
    Lines.countFrom t bytes i stop h acc =
      Lines.countFrom t bytes (i + 8) stop h
        (acc + (zeroBytes (word8 bytes i stop hroom h ^^^ (t.toUInt64 * 0x0101010101010101))).toUSize) := by
  have n1 := toNat_add_room i stop 1 1 (by simp) (by omega) hroom
  have n2 := toNat_add_room i stop 2 2 (by simp) (by omega) hroom
  have n3 := toNat_add_room i stop 3 3 (by simp) (by omega) hroom
  have n4 := toNat_add_room i stop 4 4 (by simp) (by omega) hroom
  have n5 := toNat_add_room i stop 5 5 (by simp) (by omega) hroom
  have n6 := toNat_add_room i stop 6 6 (by simp) (by omega) hroom
  have n7 := toNat_add_room i stop 7 7 (by simp) (by omega) hroom
  have l0 : i < stop := USize.lt_iff_toNat_lt.mpr (by omega)
  have l1 : i + 1 < stop := USize.lt_iff_toNat_lt.mpr (by omega)
  have l2 : i + 2 < stop := USize.lt_iff_toNat_lt.mpr (by omega)
  have l3 : i + 3 < stop := USize.lt_iff_toNat_lt.mpr (by omega)
  have l4 : i + 4 < stop := USize.lt_iff_toNat_lt.mpr (by omega)
  have l5 : i + 5 < stop := USize.lt_iff_toNat_lt.mpr (by omega)
  have l6 : i + 6 < stop := USize.lt_iff_toNat_lt.mpr (by omega)
  have l7 : i + 7 < stop := USize.lt_iff_toNat_lt.mpr (by omega)
  have e2 : i + 1 + 1 = i + 2 := by grind
  have e3 : i + 2 + 1 = i + 3 := by grind
  have e4 : i + 3 + 1 = i + 4 := by grind
  have e5 : i + 4 + 1 = i + 5 := by grind
  have e6 : i + 5 + 1 = i + 6 := by grind
  have e7 : i + 6 + 1 = i + 7 := by grind
  have e8 : i + 7 + 1 = i + 8 := by grind
  rw [countFrom_step t bytes i stop h acc l0, countFrom_step t bytes (i + 1) stop h _ l1, e2,
    countFrom_step t bytes (i + 2) stop h _ l2, e3, countFrom_step t bytes (i + 3) stop h _ l3, e4,
    countFrom_step t bytes (i + 4) stop h _ l4, e5, countFrom_step t bytes (i + 5) stop h _ l5, e6,
    countFrom_step t bytes (i + 6) stop h _ l6, e7, countFrom_step t bytes (i + 7) stop h _ l7, e8]
  congr 1
  have hz : ∀ x : UInt64, x.toUSize = USize.ofNat x.toNat := fun _ => rfl
  unfold word8
  rw [hz, count8]
  simp only [USize.ofNat_add, ofNat_flag, USize.add_assoc]

/-- The word loop is the byte loop (PLAN.md P21.2). -/
theorem countFromWords_eq (t : UInt8) (bytes : ByteArray) (stop : USize) (h : stop.toNat ≤ bytes.size) :
    ∀ (n : Nat) (i acc : USize), stop.toNat - i.toNat = n →
      Lines.countFromWords t bytes i stop h acc = Lines.countFrom t bytes i stop h acc := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro i acc hn
    rw [Lines.countFromWords]
    split
    · rename_i hi
      split
      · rename_i h8
        have h2 := USize.lt_iff_toNat_lt.mp hi
        have h1 := USize.le_iff_toNat_le.mp h8
        rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (Nat.le_of_lt h2))] at h1
        have h3 : (8 : USize).toNat = 8 := by simp
        have hroom : i.toNat + 8 ≤ stop.toNat := by omega
        have n8 := toNat_add_room i stop 8 8 (by simp) (by omega) hroom
        rw [ih (stop.toNat - (i + 8).toNat) (by omega) (i + 8) _ rfl]
        exact (countFrom_eight t bytes i stop h acc hroom).symm
      · rfl
    · rename_i hi
      rw [Lines.countFrom]; simp [hi]

/-- info: 'Leangrep.Searcher.countFromWords_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms countFromWords_eq


/-- primary-spec (grep-searcher): `Lines.countRange` is the number of terminator bytes in the range. -/
theorem countRange_eq (bytes : ByteArray) (t : UInt8) (start stop : Nat) (hsz : bytes.size < USize.size) :
    Lines.countRange bytes t start stop =
      ((List.range (min stop bytes.size - start)).filter fun d => bytes[start + d]! == t).length := by
  have ht : min stop bytes.size < USize.size := by omega
  have hs : min start (min stop bytes.size) < USize.size := by omega
  have e1 : (min stop bytes.size).toUSize.toNat = min stop bytes.size := by
    simp [Nat.toUSize, Nat.mod_eq_of_lt ht]
  have e2 : (min start (min stop bytes.size)).toUSize.toNat = min start (min stop bytes.size) := by
    simp [Nat.toUSize, Nat.mod_eq_of_lt hs]
  have hle : (min stop bytes.size).toUSize.toNat ≤ bytes.size := by omega
  unfold Lines.countRange
  simp only [hle, dite_true]
  rw [countFromWords_eq t bytes _ hle _ _ _ rfl]
  have hn : (min stop bytes.size).toUSize.toNat - (min start (min stop bytes.size)).toUSize.toNat =
      min stop bytes.size - start := by rw [e1, e2]; omega
  rw [countFrom_spec t bytes _ hle (min stop bytes.size - start) _ 0 hn (by rw [e1, e2]; omega) (by simp; omega), e2]
  have hst : min start (min stop bytes.size) = start ∨ min stop bytes.size - start = 0 := by omega
  rcases hst with h | h
  · rw [h]; simp
  · rw [h]; simp

/-- info: 'Leangrep.Searcher.countRange_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms countRange_eq

/-- primary-spec (grep-searcher): `Lines.count` is the number of terminator bytes in the buffer.
For P13.11, where `count` becomes `countRange`: a `USize` loop, exact below `USize.size`. -/
theorem count_eq (bytes : ByteArray) (t : UInt8) (hsz : bytes.size < USize.size) :
    Lines.count bytes t = ((List.range bytes.size).filter fun i => bytes[i]! == t).length := by
  show Lines.countRange bytes t = _
  rw [countRange_eq bytes t 0 bytes.size hsz]
  simp

/-- info: 'Leangrep.Searcher.count_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms count_eq

end Leangrep.Searcher
