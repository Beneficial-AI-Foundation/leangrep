import CODE.Leangrep.RegexSyntax.Utf8
import PROOF.LeangrepProofs.RegexSyntax.Hir.Interval
import SPEC.LeangrepSpec.Defs.RegexSyntax.Utf8

/-!
# Proofs about `Leangrep/RegexSyntax/Utf8.lean` (PLAN.md P13.42 to P13.44)

`Utf8Sequences.new lo hi` turns a range of scalar values into byte-range sequences. `Utf8Compiler.add` (the
forward NFA compiler) needs them in an order where each sequence differs from the previous at its first
non-shared position and is greater there; Rust asserts it and the port dropped the assert.

Main theorems (about `(Utf8Sequences.new lo hi).toArray`): `toArray_shape` (every sequence is single bytes, then
one range, then `[80-BF]`s), `toArray_first` and `toArray_last` (for `lo ≤ hi`, the first sequence accepts the
encoding of `lo` and the last that of `hi`), and `toArray_ordered` (the assert as a theorem: consecutive
sequences are a `Step` apart).

The proof, in the order of the file. `encN` gives the bytes of an encoding as naturals (`String.utf8EncodeChar`
without the `UInt8` wrapping); `enc_lt` (encodings are ordered, with the first differing position) and
`shape_core` (a range no continuation split cuts has equal bytes up to a position, then `80`s against `BF`s)
are `omega` after a case split on the length classes. A *leaf* range (`LeafN`: valid, a scalar range, no length
split, no continuation split) gives the sequence `seqOf`, which `Spans` the encodings of its two ends
(`leaf_spans`) and has `Shape` (`leaf_shape`); two shaped leaves with the first before the second are a `Step`
apart (`step_of_leaves`). The stack of `next` is read as a list of ranges, top first (`Lst`); the invariant `Inv`
says its ranges are in order (`Before`, on points, so empty ranges need no care) and below U+10FFFF. One
step of `next` replaces the top range by `Pieces` (`pieces_split`, `pieces_length`, `pieces_cont`: the
mask facts of `splitContinuation` are copied here from the port, where they are `private`) or yields a
leaf; `next_spec` (by `next.induct`) says what that does to the points of the stack, and `go_spec` (by
`toArray.go.induct`) that `toArray` collects leaf ranges in order, covering every scalar value of the stack.
The mask facts are proved by hand, so no guard lists an axiom beyond the three.

P13.43 adds the language of the sequences: `toArray_accepts_iff` (the sequences of `new lo hi` accept
exactly the encodings of the scalar values of `[lo, hi]`, whole strings only) and `byte_covered` (every byte of
such an encoding lies in a byte range of some sequence). The leaf ranges of `toArray_spec` do the work: for a
leaf `[a, b]`, `leaf_fwd` says the encodings of the numbers between `a` and `b` have bytes between those of
`a` and of `b`, `leaf_bwd` (by `leaf_bwd2` to `leaf_bwd4` and `digits2` to `digits4`, which build the number
from the bytes) the converse, and `leaf_lang` puts them together with `leaf_spans` and `matches_iff`.

P13.44 adds `classSequences_ordered`: the sequences of the ranges of a sorted class (`SortedU`), one range after
another, are in the compiler's order. `sortedU_lt` turns the neighbour condition into one for every pair of
ranges, `classLeaves` (by induction on the ranges, with `toArray_spec` for each) writes the whole list as the
sequences of leaf ranges in order (leaves of different ranges are `Before` each other because they lie inside
their ranges), and `ordered_of_leaves` (the proof of `toArray_ordered`, for any such list of leaves) gives
`Ordered`. No seam lemma and no `toArray_first` or `toArray_last` is needed.

P18.5a adds `toArrayFast_eq`, in the last section of the file: `Utf8Sequences.toArrayFast`, the loop the
compiler and grep-regex call since P18.5a, returns the array `toArray` returns, for every iterator. So the
theorems above, which are about `toArray`, are about the sequences the compiler reads. With it:
`find_lengthBoundary`, `contSplit_eq` and `encodeRange_eq` (the three pieces the loop is written with are
the two tests and the leaf of `next`).
-/

namespace Leangrep.RegexSyntax.Utf8
open Leangrep.RegexSyntax.Hir

-- (a definition the specs are stated with: moved to `SPEC/LeangrepSpec/Defs/RegexSyntax/Utf8.lean`)

-- (a definition the specs are stated with: moved to `SPEC/LeangrepSpec/Defs/RegexSyntax/Utf8.lean`)

-- (a definition the specs are stated with: moved to `SPEC/LeangrepSpec/Defs/RegexSyntax/Utf8.lean`)

-- (a definition the specs are stated with: moved to `SPEC/LeangrepSpec/Defs/RegexSyntax/Utf8.lean`)

-- (a definition the specs are stated with: moved to `SPEC/LeangrepSpec/Defs/RegexSyntax/Utf8.lean`)

/-! ### The bytes of an encoding, as naturals -/

/-- A scalar value as a natural. -/
def SV (v : Nat) : Prop := v < 0xD800 ∨ (0xDFFF < v ∧ v < 0x110000)

/-- `String.utf8EncodeChar`, with every byte unwrapped to a natural. -/
def encN (v : Nat) : List Nat :=
  if v ≤ 127 then [v]
  else if v ≤ 2047 then [v / 64 % 32 + 192, v % 64 + 128]
  else if v ≤ 65535 then [v / 4096 % 16 + 224, v / 64 % 64 + 128, v % 64 + 128]
  else [v / 262144 % 8 + 240, v / 4096 % 64 + 128, v / 64 % 64 + 128, v % 64 + 128]

theorem encode_map (c : Char) : (String.utf8EncodeChar c).map UInt8.toNat = encN c.val.toNat := by
  have hc : c.toNat = c.val.toNat := rfl
  simp only [String.utf8EncodeChar, encN]
  split
  · simp [UInt8.toNat_ofNat']; omega
  · split
    · simp [UInt8.toNat_ofNat']; omega
    · split
      · simp [UInt8.toNat_ofNat']; omega
      · simp [UInt8.toNat_ofNat']; omega

theorem enc_size (c : Char) : (enc c).size = (encN c.val.toNat).length := by
  rw [← encode_map]; simp [enc, ByteArray.size]

theorem ba_get (l : List UInt8) (j : Nat) :
    (ByteArray.mk l.toArray)[j]!.toNat = (l.map UInt8.toNat)[j]! := by
  by_cases h : j < l.length
  · have h2 : j < (ByteArray.mk l.toArray).size := by simp [ByteArray.size, h]
    rw [getElem!_pos (ByteArray.mk l.toArray) j h2]
    simp [h]
    rfl
  · have h2 : ¬ j < (ByteArray.mk l.toArray).size := by simp [ByteArray.size, h]
    rw [getElem!_neg (ByteArray.mk l.toArray) j h2]
    simp [h]
    rfl

theorem enc_get (c : Char) (j : Nat) : (enc c)[j]!.toNat = (encN c.val.toNat)[j]! := by
  rw [← encode_map]; exact ba_get _ _

/-! ### Sequences -/

theorem len_le_four (s : Utf8Sequence) : 1 ≤ s.len ∧ s.len ≤ 4 := by
  cases s <;> simp [Utf8Sequence.len, Utf8Sequence.asSlice]

theorem matches_iff (s : Utf8Sequence) (b : ByteArray) :
    s.matches b = true ↔ s.len ≤ b.size ∧ ∀ j, j < s.len →
      s.asSlice[j]!.start ≤ b[j]! ∧ b[j]! ≤ s.asSlice[j]!.end := by
  cases s with
  | one r0 => simp [Utf8Sequence.matches, Utf8Sequence.len, Utf8Sequence.asSlice, Utf8Range.matches]
  | two r0 r1 =>
    simp only [Utf8Sequence.matches, Utf8Sequence.len, Utf8Sequence.asSlice, Utf8Range.matches]
    simp
    intro _
    constructor
    · rintro ⟨h0, h1⟩ j hj
      match j, hj with
      | 0, _ => simpa using h0
      | 1, _ => simpa using h1
    · intro h
      exact ⟨by simpa using h 0 (by omega), by simpa using h 1 (by omega)⟩
  | three r0 r1 r2 =>
    simp only [Utf8Sequence.matches, Utf8Sequence.len, Utf8Sequence.asSlice, Utf8Range.matches]
    simp
    intro _
    constructor
    · rintro ⟨h0, h1, h2⟩ j hj
      match j, hj with
      | 0, _ => simpa using h0
      | 1, _ => simpa using h1
      | 2, _ => simpa using h2
    · intro h
      exact ⟨by simpa using h 0 (by omega), by simpa using h 1 (by omega),
        by simpa using h 2 (by omega)⟩
  | four r0 r1 r2 r3 =>
    simp only [Utf8Sequence.matches, Utf8Sequence.len, Utf8Sequence.asSlice, Utf8Range.matches]
    simp
    intro _
    constructor
    · rintro ⟨h0, h1, h2, h3⟩ j hj
      match j, hj with
      | 0, _ => simpa using h0
      | 1, _ => simpa using h1
      | 2, _ => simpa using h2
      | 3, _ => simpa using h3
    · intro h
      exact ⟨by simpa using h 0 (by omega), by simpa using h 1 (by omega),
        by simpa using h 2 (by omega), by simpa using h 3 (by omega)⟩

/-! ### Facts about `encN` -/

theorem encN_1 (v : Nat) (h : v ≤ 127) : encN v = [v] := by simp [encN, h]

theorem encN_2 (v : Nat) (h1 : 127 < v) (h2 : v ≤ 2047) :
    encN v = [v / 64 % 32 + 192, v % 64 + 128] := by
  simp [encN, show ¬ v ≤ 127 by omega, h2]

theorem encN_3 (v : Nat) (h1 : 2047 < v) (h2 : v ≤ 65535) :
    encN v = [v / 4096 % 16 + 224, v / 64 % 64 + 128, v % 64 + 128] := by
  simp [encN, show ¬ v ≤ 127 by omega, show ¬ v ≤ 2047 by omega, h2]

theorem encN_4 (v : Nat) (h1 : 65535 < v) :
    encN v = [v / 262144 % 8 + 240, v / 4096 % 64 + 128, v / 64 % 64 + 128, v % 64 + 128] := by
  simp [encN, show ¬ v ≤ 127 by omega, show ¬ v ≤ 2047 by omega, show ¬ v ≤ 65535 by omega]

/-- The continuation bytes of an encoding lie in `80..BF`. -/
theorem encN_cont (v : Nat) (j : Nat) (hj1 : 1 ≤ j) (hj2 : j < (encN v).length) :
    128 ≤ (encN v)[j]! ∧ (encN v)[j]! ≤ 191 := by
  by_cases h1 : v ≤ 127
  · rw [encN_1 v h1] at hj2; simp at hj2; omega
  by_cases h2 : v ≤ 2047
  · rw [encN_2 v (by omega) h2] at hj2 ⊢
    simp at hj2
    obtain rfl : j = 1 := by omega
    simp; omega
  by_cases h3 : v ≤ 65535
  · rw [encN_3 v (by omega) h3] at hj2 ⊢
    simp at hj2
    rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl <;> simp <;> omega
  · rw [encN_4 v (by omega)] at hj2 ⊢
    simp at hj2
    rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl <;> simp <;> omega

/-- Encodings are ordered: for `b < a`, the first position where they differ holds a smaller byte
in `b`'s encoding. (If the lengths differ, that position is the lead byte.) -/
theorem enc_lt (b a : Nat) (h : b < a) (ha : a < 0x110000) :
    ∃ k, k < (encN b).length ∧ k < (encN a).length ∧ (∀ j, j < k → (encN b)[j]! = (encN a)[j]!) ∧
      (encN b)[k]! < (encN a)[k]! := by
  by_cases hb1 : b ≤ 127 <;> by_cases hb2 : b ≤ 2047 <;> by_cases hb3 : b ≤ 65535 <;>
  by_cases ha1 : a ≤ 127 <;> by_cases ha2 : a ≤ 2047 <;> by_cases ha3 : a ≤ 65535 <;>
  by_cases e0 : b / 262144 = a / 262144 <;> by_cases e1 : b / 4096 = a / 4096 <;>
    by_cases e2 : b / 64 = a / 64
  all_goals first
    | (exfalso; omega)
    | skip
  all_goals simp only [encN, hb1, hb2, hb3, ha1, ha2, ha3, ↓reduceIte]
  all_goals first
    | exact ⟨0, by simp, by simp, fun j hj => by omega, by simp; omega⟩
    | exact ⟨1, by simp, by simp,
        fun j hj => by obtain rfl : j = 0 := by omega
                       simp; omega, by simp; omega⟩
    | exact ⟨2, by simp, by simp,
        fun j hj => by rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp <;> omega,
        by simp; omega⟩
    | exact ⟨3, by simp, by simp,
        fun j hj => by rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> simp <;> omega,
        by simp; omega⟩

/-- The core of `toArray_shape`, on naturals: a range `[a, b]` of scalar values that no length split and
no continuation split cuts (`l1` to `l3`, `c1` to `c3`) has encodings of one length, equal up to a
position `k`, a smaller byte at `k`, and then `80`s against `BF`s. -/
theorem shape_core (a b : Nat) (hab : a ≤ b) (hb : b < 0x110000)
    (l1 : ¬ (a ≤ 127 ∧ 127 < b)) (l2 : ¬ (a ≤ 2047 ∧ 2047 < b)) (l3 : ¬ (a ≤ 65535 ∧ 65535 < b))
    (c1 : a / 64 = b / 64 ∨ (a % 64 = 0 ∧ b % 64 = 63))
    (c2 : a / 4096 = b / 4096 ∨ (a % 4096 = 0 ∧ b % 4096 = 4095))
    (c3 : a / 262144 = b / 262144 ∨ (a % 262144 = 0 ∧ b % 262144 = 262143)) :
    (encN b).length = (encN a).length ∧ ∃ k, k < (encN a).length ∧
      (∀ j, j < k → (encN a)[j]! = (encN b)[j]!) ∧
      (∀ j, k < j → j < (encN a).length → (encN a)[j]! = 128 ∧ (encN b)[j]! = 191) ∧
      (encN a)[k]! ≤ (encN b)[k]! := by
  by_cases hb1 : b ≤ 127 <;> by_cases hb2 : b ≤ 2047 <;> by_cases hb3 : b ≤ 65535 <;>
  by_cases ha1 : a ≤ 127 <;> by_cases ha2 : a ≤ 2047 <;> by_cases ha3 : a ≤ 65535 <;>
  by_cases e0 : a / 262144 = b / 262144 <;> by_cases e1 : a / 4096 = b / 4096 <;>
    by_cases e2 : a / 64 = b / 64
  all_goals first
    | (exfalso; omega)
    | skip
  all_goals simp only [encN, hb1, hb2, hb3, ha1, ha2, ha3, ↓reduceIte]
  all_goals refine ⟨by simp, ?_⟩
  all_goals first
    | (refine ⟨0, ?_, ?_, ?_, ?_⟩
       · simp
       · intro j hj; omega
       · intro j hj1 hj2
         simp at hj2
         rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3 ∨ 4 ≤ j) with rfl | rfl | rfl | h <;>
           first | omega | (simp; omega)
       · simp; omega)
    | (refine ⟨1, ?_, ?_, ?_, ?_⟩
       · simp
       · intro j hj
         obtain rfl : j = 0 := by omega
         simp; omega
       · intro j hj1 hj2
         simp at hj2
         rcases (by omega : j = 2 ∨ j = 3 ∨ 4 ≤ j) with rfl | rfl | h <;>
           first | omega | (simp; omega)
       · simp; omega)
    | (refine ⟨2, ?_, ?_, ?_, ?_⟩
       · simp
       · intro j hj
         rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp <;> omega
       · intro j hj1 hj2
         simp at hj2
         rcases (by omega : j = 3 ∨ 4 ≤ j) with rfl | h <;> first | omega | (simp; omega)
       · simp; omega)
    | (refine ⟨3, ?_, ?_, ?_, ?_⟩
       · simp
       · intro j hj
         rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> simp <;> omega
       · intro j hj1 hj2; simp at hj2; omega
       · simp; omega)

/-! ### Leaf ranges: the sequence `next` yields, its shape and what it spans -/

/-- The ranges of `s` start with the bytes of the encoding of `a` and end with those of `b`. -/
def Spans (s : Utf8Sequence) (a b : Nat) : Prop :=
  s.len = (encN a).length ∧ (encN b).length = (encN a).length ∧
    ∀ j, j < s.len → s.asSlice[j]!.start.toNat = (encN a)[j]! ∧ s.asSlice[j]!.end.toNat = (encN b)[j]!

/-- The sequence `next` yields for a range no rule splits any more. -/
def seqOf (r : ScalarRange) : Utf8Sequence :=
  match r.asAscii with
  | some a => .one a
  | none => Utf8Sequence.fromEncodedRange r.encode.1 r.encode.2

/-- What `next` knows of a range it yields, on the bounds `a` and `b`. -/
def LeafN (a b : Nat) : Prop :=
  a ≤ b ∧ b < 0x110000 ∧ (b ≤ 0xD7FF ∨ 0xE000 ≤ a) ∧
    ¬ (a ≤ 127 ∧ 127 < b) ∧ ¬ (a ≤ 2047 ∧ 2047 < b) ∧ ¬ (a ≤ 65535 ∧ 65535 < b) ∧
    (b ≤ 127 ∨ ((a / 64 = b / 64 ∨ (a % 64 = 0 ∧ b % 64 = 63)) ∧
      (a / 4096 = b / 4096 ∨ (a % 4096 = 0 ∧ b % 4096 = 4095)) ∧
      (a / 262144 = b / 262144 ∨ (a % 262144 = 0 ∧ b % 262144 = 262143))))

theorem sv_of_leafN (a b : Nat) (h : LeafN a b) : SV a ∧ SV b := by
  obtain ⟨h1, h2, h3, -⟩ := h
  unfold SV; omega

theorem ofNat_val (a : Nat) (h : SV a) : (Char.ofNat a).val.toNat = a :=
  char_toNat_ofNat a h

theorem asAscii_some (r : ScalarRange) (hv : r.start.toNat ≤ r.end.toNat) (h : r.end.toNat ≤ 127) :
    r.asAscii = some ⟨r.start.toUInt8, r.end.toUInt8⟩ := by
  have : r.isAscii = true := by
    simp only [ScalarRange.isAscii, ScalarRange.isValid, Bool.and_eq_true, decide_eq_true_eq,
      UInt32.le_iff_toNat_le]
    exact ⟨hv, by simpa using h⟩
  simp [ScalarRange.asAscii, this]

theorem asAscii_none (r : ScalarRange) (h : 127 < r.end.toNat) : r.asAscii = none := by
  have : r.isAscii = false := by
    simp only [ScalarRange.isAscii, Bool.and_eq_false_iff, decide_eq_false_iff_not,
      UInt32.le_iff_toNat_le]
    right; simpa using h
  simp [ScalarRange.asAscii, this]

theorem ofNat_toUInt8 (a : UInt32) (h : a.toNat ≤ 127) : a.toUInt8.toNat = a.toNat := by
  rw [UInt32.toNat_toUInt8]; omega

theorem utf8_2 (a : Nat) (hs : SV a) (h1 : 127 < a) (h2 : a ≤ 2047) :
    String.utf8EncodeChar (Char.ofNat a) = [UInt8.ofNat (a / 64 % 32 + 192), UInt8.ofNat (a % 64 + 128)] := by
  unfold String.utf8EncodeChar
  simp only [ofNat_val a hs]
  simp [show ¬ a ≤ 127 by omega, h2]

theorem utf8_3 (a : Nat) (hs : SV a) (h1 : 2047 < a) (h2 : a ≤ 65535) :
    String.utf8EncodeChar (Char.ofNat a) =
      [UInt8.ofNat (a / 4096 % 16 + 224), UInt8.ofNat (a / 64 % 64 + 128), UInt8.ofNat (a % 64 + 128)] := by
  unfold String.utf8EncodeChar
  simp only [ofNat_val a hs]
  simp [show ¬ a ≤ 127 by omega, show ¬ a ≤ 2047 by omega, h2]

theorem utf8_4 (a : Nat) (hs : SV a) (h1 : 65535 < a) :
    String.utf8EncodeChar (Char.ofNat a) =
      [UInt8.ofNat (a / 262144 % 8 + 240), UInt8.ofNat (a / 4096 % 64 + 128),
        UInt8.ofNat (a / 64 % 64 + 128), UInt8.ofNat (a % 64 + 128)] := by
  unfold String.utf8EncodeChar
  simp only [ofNat_val a hs]
  simp [show ¬ a ≤ 127 by omega, show ¬ a ≤ 2047 by omega, show ¬ a ≤ 65535 by omega]

theorem leaf_spans (r : ScalarRange) (h : LeafN r.start.toNat r.end.toNat) :
    Spans (seqOf r) r.start.toNat r.end.toNat := by
  have hsv := sv_of_leafN _ _ h
  obtain ⟨hab, hb, hsur, l1, l2, l3, hc⟩ := h
  by_cases h127 : r.end.toNat ≤ 127
  · rw [seqOf, asAscii_some r hab h127]
    have ha : r.start.toNat ≤ 127 := by omega
    simp only [Spans, Utf8Sequence.len, Utf8Sequence.asSlice]
    rw [encN_1 _ ha, encN_1 _ h127]
    refine ⟨by simp, by simp, ?_⟩
    intro j hj
    obtain rfl : j = 0 := by simp at hj; omega
    simp [ofNat_toUInt8 _ ha, ofNat_toUInt8 _ h127]
  · rw [seqOf, asAscii_none r (by omega)]
    simp only [ScalarRange.encode]
    have ha : 127 < r.start.toNat := by omega
    by_cases hb2 : r.end.toNat ≤ 2047
    · rw [utf8_2 _ hsv.1 ha (by omega), utf8_2 _ hsv.2 (by omega) hb2]
      simp only [Utf8Sequence.fromEncodedRange, Spans, Utf8Sequence.len, Utf8Sequence.asSlice]
      rw [encN_2 _ ha (by omega), encN_2 _ (by omega) hb2]
      refine ⟨by simp, by simp, ?_⟩
      intro j hj
      simp at hj
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp [UInt8.toNat_ofNat'] <;> omega
    by_cases hb3 : r.end.toNat ≤ 65535
    · rw [utf8_3 _ hsv.1 (by omega) (by omega), utf8_3 _ hsv.2 (by omega) hb3]
      simp only [Utf8Sequence.fromEncodedRange, Spans, Utf8Sequence.len, Utf8Sequence.asSlice]
      rw [encN_3 _ (by omega) (by omega), encN_3 _ (by omega) hb3]
      refine ⟨by simp, by simp, ?_⟩
      intro j hj
      simp at hj
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
        simp [UInt8.toNat_ofNat'] <;> omega
    · rw [utf8_4 _ hsv.1 (by omega), utf8_4 _ hsv.2 (by omega)]
      simp only [Utf8Sequence.fromEncodedRange, Spans, Utf8Sequence.len, Utf8Sequence.asSlice]
      rw [encN_4 _ (by omega), encN_4 _ (by omega)]
      refine ⟨by simp, by simp, ?_⟩
      intro j hj
      simp at hj
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
        simp [UInt8.toNat_ofNat'] <;> omega

theorem shape_of_spans (s : Utf8Sequence) (a b : Nat) (hs : Spans s a b)
    (hk : ∃ k, k < (encN a).length ∧ (∀ j, j < k → (encN a)[j]! = (encN b)[j]!) ∧
      (∀ j, k < j → j < (encN a).length → (encN a)[j]! = 128 ∧ (encN b)[j]! = 191) ∧
      (encN a)[k]! ≤ (encN b)[k]!) : Shape s := by
  obtain ⟨k, hk1, hk2, hk3, hk4⟩ := hk
  obtain ⟨hl, -, hg⟩ := hs
  refine ⟨k, by omega, ?_, ?_, ?_⟩
  · intro j hj
    have := hg j (by omega)
    apply UInt8.toNat_inj.1
    rw [this.1, this.2]; exact hk2 j hj
  · intro j hj1 hj2
    have := hg j hj2
    have h := hk3 j hj1 (by omega)
    refine ⟨UInt8.toNat_inj.1 ?_, UInt8.toNat_inj.1 ?_⟩
    · rw [this.1, h.1]; rfl
    · rw [this.2, h.2]; rfl
  · have := hg k (by omega)
    rw [UInt8.le_iff_toNat_le, this.1, this.2]; exact hk4

theorem leaf_shape (r : ScalarRange) (h : LeafN r.start.toNat r.end.toNat) : Shape (seqOf r) := by
  refine shape_of_spans _ _ _ (leaf_spans r h) ?_
  obtain ⟨hab, hb, hsur, l1, l2, l3, hc⟩ := h
  by_cases h127 : r.end.toNat ≤ 127
  · have ha : r.start.toNat ≤ 127 := by omega
    rw [encN_1 _ ha, encN_1 _ h127]
    exact ⟨0, by simp, fun j hj => by omega, fun j hj1 hj2 => by simp at hj2; omega, by simpa using hab⟩
  · obtain ⟨c1, c2, c3⟩ := hc.resolve_left h127
    obtain ⟨-, hk⟩ := shape_core _ _ hab hb l1 l2 l3 c1 c2 c3
    exact hk

/-- Every byte range of a shaped sequence has its bounds in order. -/
theorem shape_le (s : Utf8Sequence) (hs : Shape s) (j : Nat) (hj : j < s.len) :
    s.asSlice[j]!.start ≤ s.asSlice[j]!.end := by
  obtain ⟨k, hk, h1, h2, h3⟩ := hs
  rcases Nat.lt_trichotomy j k with h | rfl | h
  · rw [h1 j h]; exact UInt8.le_refl _
  · exact h3
  · rw [(h2 j h hj).1, (h2 j h hj).2]; decide

/-- A sequence that shapes and spans `a` and `b` accepts the encodings of both. -/
theorem accepts_of_spans (s : Utf8Sequence) (a b : Nat) (hs : Spans s a b) (hsh : Shape s)
    (c : Char) (hc : c.val.toNat = a ∨ c.val.toNat = b) : Accepts s (enc c) := by
  obtain ⟨hl, hl2, hg⟩ := hs
  have hsz : (enc c).size = (encN c.val.toNat).length := enc_size c
  have hlen : (encN c.val.toNat).length = s.len := by
    rcases hc with h | h <;> rw [h]; · exact hl.symm
    · rw [hl2]; exact hl.symm
  refine ⟨by omega, (matches_iff _ _).2 ⟨by omega, ?_⟩⟩
  intro j hj
  have hb := enc_get c j
  have hle := shape_le s hsh j hj
  have := hg j hj
  rw [UInt8.le_iff_toNat_le] at hle
  rw [UInt8.le_iff_toNat_le, UInt8.le_iff_toNat_le]
  rcases hc with h | h <;> rw [h] at hb
  · rw [hb, this.1]; omega
  · rw [hb, this.2]; omega

theorem range_ext (x y : Utf8Range) (h1 : x.start = y.start) (h2 : x.end = y.end) : x = y := by
  cases x; cases y; simp_all

/-- Two shaped sequences, spanning `[a, b]` and `[a', b']` with `b < a'`, are a `Step` apart. -/
theorem step_of_leaves (p t : Utf8Sequence) (a b a' b' : Nat)
    (hp : Spans p a b) (ht : Spans t a' b') (shp : Shape p) (sht : Shape t)
    (hlt : b < a') (ha' : a' < 0x110000) : Step p t := by
  obtain ⟨k0, hk0b, hk0a, heq, hlt0⟩ := enc_lt b a' hlt ha'
  obtain ⟨hpl, hpl2, hpg⟩ := hp
  obtain ⟨htl, htl2, htg⟩ := ht
  obtain ⟨kp, hkp, hp1, hp2, hp3⟩ := shp
  obtain ⟨kt, hkt, ht1, ht2, ht3⟩ := sht
  have hk0p : k0 ≤ kp := by
    refine Nat.not_lt.1 (fun hcon => ?_)
    have h1 := (hp2 k0 (by omega) (by omega)).2
    have h2 := (hpg k0 (by omega)).2
    have h3 := (encN_cont a' k0 (by omega) hk0a).2
    rw [UInt8.toNat_inj.2 h1] at h2
    have : (0xBF : UInt8).toNat = 191 := rfl
    omega
  have hk0t : k0 ≤ kt := by
    refine Nat.not_lt.1 (fun hcon => ?_)
    have h1 := (ht2 k0 (by omega) (by omega)).1
    have h2 := (htg k0 (by omega)).1
    have h3 := (encN_cont b k0 (by omega) hk0b).1
    rw [h1] at h2
    have : (0x80 : UInt8).toNat = 128 := rfl
    omega
  refine ⟨k0, by omega, by omega, ?_, ?_⟩
  · intro j hj
    have a1 := hpg j (by omega)
    have a2 := htg j (by omega)
    have b1 := hp1 j (by omega)
    have b2 := ht1 j (by omega)
    have b3 := heq j hj
    apply range_ext
    · apply UInt8.toNat_inj.1
      rw [a1.1, a2.1]
      have := congrArg UInt8.toNat b1
      rw [a1.1, a1.2] at this
      omega
    · apply UInt8.toNat_inj.1
      rw [a1.2, a2.2]
      have := congrArg UInt8.toNat b2
      rw [a2.1, a2.2] at this
      omega
  · rw [UInt8.lt_iff_toNat_lt, (hpg k0 (by omega)).2, (htg k0 (by omega)).1]
    exact hlt0

/-! ### One step of `next`, case by case (the equations the recursion unfolds to) -/

section
open Utf8Sequences

theorem next_none (x : Utf8Sequences) (hb : x.rangeStack.back? = none) : x.next = none := by
  rw [next]; split
  · rfl
  · simp_all

theorem next_split (x : Utf8Sequences) (r : ScalarRange) (hb : x.rangeStack.back? = some r)
    (p n : ScalarRange) (hs : r.split = some (p, n)) :
    x.next = (((⟨x.rangeStack.pop⟩ : Utf8Sequences).push n.start n.end).push p.start p.end).next := by
  rw [next]; split
  · simp_all
  · rename_i r' hb'
    rw [hb] at hb'; cases hb'
    split
    · rename_i r1 r2 hs'
      rw [hs] at hs'; cases hs'; rfl
    · rename_i hs'; rw [hs] at hs'; cases hs'

theorem next_skip (x : Utf8Sequences) (r : ScalarRange) (hb : x.rangeStack.back? = some r)
    (hs : r.split = none) (hv : r.isValid = false) :
    x.next = (⟨x.rangeStack.pop⟩ : Utf8Sequences).next := by
  rw [next]; split
  · simp_all
  · rename_i r' hb'
    rw [hb] at hb'; cases hb'
    split
    · rename_i r1 r2 hs'; rw [hs] at hs'; cases hs'
    · simp [hv]

theorem next_length (x : Utf8Sequences) (r : ScalarRange) (hb : x.rangeStack.back? = some r)
    (hs : r.split = none) (hv : ¬ r.isValid = false) (i : Nat)
    (hl : (List.range' 1 (MAX_UTF8_BYTES - 1)).find? (fun i =>
        let max := maxScalarValue i
        r.start ≤ max && max < r.end) = some i) :
    x.next = (((⟨x.rangeStack.pop⟩ : Utf8Sequences).push (maxScalarValue i + 1) r.end).push r.start
      (maxScalarValue i)).next := by
  rw [next]; split
  · simp_all
  · rename_i r' hb'
    rw [hb] at hb'; cases hb'
    split
    · rename_i r1 r2 hs'; rw [hs] at hs'; cases hs'
    · rw [dite_eq_right_of_eq_false (eq_false hv)]
      split
      · rename_i i' hl'
        rw [hl] at hl'; cases hl'; rfl
      · rename_i hl'; rw [hl] at hl'; cases hl'

theorem next_ascii (x : Utf8Sequences) (r : ScalarRange) (hb : x.rangeStack.back? = some r)
    (hs : r.split = none) (hv : ¬ r.isValid = false)
    (hl : (List.range' 1 (MAX_UTF8_BYTES - 1)).find? (fun i =>
        let max := maxScalarValue i
        r.start ≤ max && max < r.end) = none)
    (a : Utf8Range) (ha : r.asAscii = some a) :
    x.next = some (.one a, (⟨x.rangeStack.pop⟩ : Utf8Sequences)) := by
  rw [next]; split
  · simp_all
  · rename_i r' hb'
    rw [hb] at hb'; cases hb'
    split
    · rename_i r1 r2 hs'; rw [hs] at hs'; cases hs'
    · rw [dite_eq_right_of_eq_false (eq_false hv)]
      split
      · rename_i i' hl'; rw [hl] at hl'; cases hl'
      · rename_i hl'
        split
        · rename_i a' ha'; rw [ha] at ha'; cases ha'; rfl
        · rename_i ha'; rw [ha] at ha'; cases ha'

theorem next_cont (x : Utf8Sequences) (r : ScalarRange) (hb : x.rangeStack.back? = some r)
    (hs : r.split = none) (hv : ¬ r.isValid = false)
    (hl : (List.range' 1 (MAX_UTF8_BYTES - 1)).find? (fun i =>
        let max := maxScalarValue i
        r.start ≤ max && max < r.end) = none)
    (ha : r.asAscii = none) (p n : ScalarRange) (hc : splitContinuation r = some (p, n)) :
    x.next = (((⟨x.rangeStack.pop⟩ : Utf8Sequences).push p.start p.end).push n.start n.end).next := by
  rw [next]; split
  · simp_all
  · rename_i r' hb'
    rw [hb] at hb'; cases hb'
    split
    · rename_i r1 r2 hs'; rw [hs] at hs'; cases hs'
    · rw [dite_eq_right_of_eq_false (eq_false hv)]
      split
      · rename_i i' hl'; rw [hl] at hl'; cases hl'
      · rename_i hl'
        split
        · rename_i a' ha'; rw [ha] at ha'; cases ha'
        · rename_i ha'
          split
          · rename_i p' n' hc'; rw [hc] at hc'; cases hc'; rfl
          · rename_i hc'; rw [hc] at hc'; cases hc'

theorem next_leaf (x : Utf8Sequences) (r : ScalarRange) (hb : x.rangeStack.back? = some r)
    (hs : r.split = none) (hv : ¬ r.isValid = false)
    (hl : (List.range' 1 (MAX_UTF8_BYTES - 1)).find? (fun i =>
        let max := maxScalarValue i
        r.start ≤ max && max < r.end) = none)
    (ha : r.asAscii = none) (hc : splitContinuation r = none) :
    x.next = some (Utf8Sequence.fromEncodedRange r.encode.1 r.encode.2,
      (⟨x.rangeStack.pop⟩ : Utf8Sequences)) := by
  rw [next]; split
  · simp_all
  · rename_i r' hb'
    rw [hb] at hb'; cases hb'
    split
    · rename_i r1 r2 hs'; rw [hs] at hs'; cases hs'
    · rw [dite_eq_right_of_eq_false (eq_false hv)]
      split
      · rename_i i' hl'; rw [hl] at hl'; cases hl'
      · rename_i hl'
        split
        · rename_i a' ha'; rw [ha] at ha'; cases ha'
        · rename_i ha'
          split
          · rename_i p' n' hc'; rw [hc] at hc'; cases hc'
          · rfl

end

/-! ### The mask facts of `splitContinuation` (copied from the port, where they are `private`) -/

section
open Utf8Sequences

theorem testBit_notMask (k i : Nat) (hk : k ≤ 32) :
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

theorem and_notMask (x k : Nat) (hx : x < 2 ^ 32) (hk : k ≤ 32) :
    x &&& (UInt32.size - 1 - (2 ^ k - 1)) = 2 ^ k * (x / 2 ^ k) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, testBit_notMask k i hk, Nat.testBit_two_pow_mul, Nat.testBit_div_two_pow]
  by_cases h : k ≤ i
  · by_cases h' : i < 32
    · simp [h, h']
    · have : x.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
      have : x.testBit (i - k + k) = false := by rw [Nat.sub_add_cancel h]; assumption
      simp [*]
  · simp [h]

theorem or_mask (x k : Nat) :
    x ||| (2 ^ k - 1) = 2 ^ k * (x / 2 ^ k) + (2 ^ k - 1) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hp : 2 ^ k - 1 < 2 ^ k := Nat.sub_lt (Nat.two_pow_pos k) (by decide)
  rw [Nat.testBit_or, Nat.testBit_two_pow_mul_add _ hp, Nat.testBit_div_two_pow,
    Nat.testBit_two_pow_sub_one]
  by_cases h : i < k
  · simp [h]
  · simp [h]; rw [Nat.sub_add_cancel (by omega)]


theorem arith (a x y : Nat) (ha : 0 < a) (hxy : x ≤ y) (h : x - x % a ≠ y - y % a) :
    x - x % a + (a - 1) < y ∧ x < y - y % a := by
  have hx := Nat.div_add_mod x a
  have hy := Nat.div_add_mod y a
  have hxm := Nat.mod_lt x ha
  have hym := Nat.mod_lt y ha
  have hq : x / a ≤ y / a := Nat.div_le_div_right hxy
  have hne : x / a ≠ y / a := by
    intro e
    apply h
    have := Nat.div_add_mod x a
    have := Nat.div_add_mod y a
    rw [e] at *
    omega
  have hlt : x / a + 1 ≤ y / a := by omega
  have hmul : a * (x / a + 1) ≤ a * (y / a) := Nat.mul_le_mul_left a hlt
  rw [Nat.mul_add, Nat.mul_one] at hmul
  omega


theorem lt32 (x : UInt32) : x.toNat < 2 ^ 32 := x.toNat_lt_size

theorem toNat_or_mask (x m : UInt32) (k : Nat) (hm : m.toNat = 2 ^ k - 1) :
    (x ||| m).toNat = x.toNat - x.toNat % 2 ^ k + (2 ^ k - 1) := by
  have := Nat.div_add_mod x.toNat (2 ^ k)
  rw [UInt32.toNat_or, hm, or_mask x.toNat k]
  omega

theorem toNat_and_notMask (x m : UInt32) (k : Nat) (hk : k ≤ 32)
    (hm : m.toNat = 2 ^ k - 1) : (x &&& ~~~m).toNat = x.toNat - x.toNat % 2 ^ k := by
  have := Nat.div_add_mod x.toNat (2 ^ k)
  rw [UInt32.toNat_and, UInt32.toNat_not, hm, and_notMask x.toNat k (lt32 x) hk]
  omega

theorem le_or_mask (x m : UInt32) (k : Nat) (hm : m.toNat = 2 ^ k - 1) : x ≤ (x ||| m) := by
  rw [UInt32.le_iff_toNat_le, toNat_or_mask x m k hm]
  have := Nat.mod_lt x.toNat (Nat.two_pow_pos k)
  have := Nat.mod_le x.toNat (2 ^ k)
  omega

theorem or_mask_lt (x y m : UInt32) (k : Nat) (hk : k ≤ 32) (hm : m.toNat = 2 ^ k - 1)
    (h : (x &&& ~~~m) ≠ (y &&& ~~~m)) (hxy : x ≤ y) : (x ||| m) < y := by
  have h' : x.toNat - x.toNat % 2 ^ k ≠ y.toNat - y.toNat % 2 ^ k := by
    rw [← toNat_and_notMask x m k hk hm, ← toNat_and_notMask y m k hk hm]
    exact fun e => h (UInt32.toNat_inj.1 e)
  rw [UInt32.lt_iff_toNat_lt, toNat_or_mask x m k hm]
  exact (arith _ _ _ (Nat.two_pow_pos k) (UInt32.le_iff_toNat_le.1 hxy) h').1

theorem and_mask_le (y m : UInt32) (k : Nat) (hk : k ≤ 32) (hm : m.toNat = 2 ^ k - 1) :
    (y &&& ~~~m) ≤ y := by
  rw [UInt32.le_iff_toNat_le, toNat_and_notMask y m k hk hm]
  omega

theorem lt_and_mask (x y m : UInt32) (k : Nat) (hk : k ≤ 32) (hm : m.toNat = 2 ^ k - 1)
    (h : (x &&& ~~~m) ≠ (y &&& ~~~m)) (hxy : x ≤ y) : x < (y &&& ~~~m) := by
  have h' : x.toNat - x.toNat % 2 ^ k ≠ y.toNat - y.toNat % 2 ^ k := by
    rw [← toNat_and_notMask x m k hk hm, ← toNat_and_notMask y m k hk hm]
    exact fun e => h (UInt32.toNat_inj.1 e)
  rw [UInt32.lt_iff_toNat_lt, toNat_and_notMask y m k hk hm]
  exact (arith _ _ _ (Nat.two_pow_pos k) (UInt32.le_iff_toNat_le.1 hxy) h').2

theorem toNat_add_one (x y : UInt32) (h : x < y) : (x + 1).toNat = x.toNat + 1 := by
  have := UInt32.lt_iff_toNat_lt.1 h
  rw [UInt32.toNat_add]
  have : y.toNat < 2 ^ 32 := y.toNat_lt_size
  simp; omega

theorem toNat_sub_one (x : UInt32) (h : 0 < x.toNat) : (x - 1).toNat = x.toNat - 1 := by
  have : x.toNat < 2 ^ 32 := x.toNat_lt_size
  rw [UInt32.toNat_sub]
  simp; omega


theorem toNat_and_mask (x m : UInt32) (k : Nat) (hm : m.toNat = 2 ^ k - 1) :
    (x &&& m).toNat = x.toNat % 2 ^ k := by
  rw [UInt32.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]

theorem toNat_and_notMask' (x m : UInt32) (k : Nat) (hk : k ≤ 32) (hm : m.toNat = 2 ^ k - 1) :
    (x &&& ~~~m).toNat = 2 ^ k * (x.toNat / 2 ^ k) := by
  rw [UInt32.toNat_and, UInt32.toNat_not, hm, and_notMask x.toNat k (lt32 x) hk]

end

/-! ### The range stack: points, order, and what one split keeps -/

/-- `x` is in the range (a range with `start > end` has no points). -/
def In (r : ScalarRange) (x : Nat) : Prop := r.start.toNat ≤ x ∧ x ≤ r.end.toNat

/-- `x` is in some range of the list. -/
def Cov (L : List ScalarRange) (x : Nat) : Prop := ∃ r, r ∈ L ∧ In r x

/-- Every point of `a` is below every point of `b`. -/
def Before (a b : ScalarRange) : Prop := ∀ x y, In a x → In b y → x < y

/-- The invariant of a stack, top first: its ranges are in order, and no point is above U+10FFFF. -/
def Inv (L : List ScalarRange) : Prop :=
  L.Pairwise Before ∧ ∀ r, r ∈ L → ∀ x, In r x → x < 0x110000

/-- The stack as a list, top first. -/
def Lst (st : Array ScalarRange) : List ScalarRange := st.toList.reverse

theorem Lst_push (st : Array ScalarRange) (a : ScalarRange) : Lst (st.push a) = a :: Lst st := by
  simp [Lst, Array.toList_push]

theorem Lst_empty : Lst #[] = [] := rfl

/-- The pieces `ps` of `r` (top first) that a step puts in its place. -/
structure Pieces (r : ScalarRange) (ps : List ScalarRange) : Prop where
  sub : ∀ q, q ∈ ps → ∀ x, In q x → In r x
  ord : ps.Pairwise Before
  cover : ∀ x, SV x → In r x → ∃ q, q ∈ ps ∧ In q x

theorem pieces_two (r p n : ScalarRange) (h1 : ∀ x, In p x → In r x) (h2 : ∀ x, In n x → In r x)
    (h3 : Before p n) (h4 : ∀ x, SV x → In r x → In p x ∨ In n x) : Pieces r [p, n] := by
  refine ⟨?_, ?_, ?_⟩
  · intro q hq x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact h1 x hx
    · exact h2 x hx
  · simpa using h3
  · intro x hx hr
    rcases h4 x hx hr with h | h
    · exact ⟨p, by simp, h⟩
    · exact ⟨n, by simp, h⟩

theorem pieces_nil (r : ScalarRange) (h : r.start.toNat > r.end.toNat) : Pieces r [] := by
  refine ⟨by simp, by simp, ?_⟩
  intro x _ hr
  unfold In at hr; omega

/-- Replacing the top range by its pieces keeps the invariant, loses no scalar value, and gains none. -/
theorem refine_step (r : ScalarRange) (rest ps : List ScalarRange) (hinv : Inv (r :: rest))
    (hp : Pieces r ps) :
    Inv (ps ++ rest) ∧ (∀ x, Cov (ps ++ rest) x → Cov (r :: rest) x) ∧
      (∀ x, SV x → Cov (r :: rest) x → Cov (ps ++ rest) x) := by
  obtain ⟨hpw, hbd⟩ := hinv
  rw [List.pairwise_cons] at hpw
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [List.pairwise_append]
    refine ⟨hp.ord, hpw.2, ?_⟩
    intro a ha b hb x y hx hy
    exact hpw.1 b hb x y (hp.sub a ha x hx) hy
  · intro q hq x hx
    rcases List.mem_append.1 hq with h | h
    · exact hbd r (by simp) x (hp.sub q h x hx)
    · exact hbd q (by simp [h]) x hx
  · rintro x ⟨q, hq, hx⟩
    rcases List.mem_append.1 hq with h | h
    · exact ⟨r, by simp, hp.sub q h x hx⟩
    · exact ⟨q, by simp [h], hx⟩
  · rintro x hx ⟨q, hq, hqx⟩
    rcases List.mem_cons.1 hq with rfl | h
    · obtain ⟨q', hq', hx'⟩ := hp.cover x hx hqx
      exact ⟨q', List.mem_append.2 (Or.inl hq'), hx'⟩
    · exact ⟨q, List.mem_append.2 (Or.inr h), hqx⟩

theorem pieces_split (r p n : ScalarRange) (h : r.split = some (p, n)) : Pieces r [p, n] := by
  unfold ScalarRange.split at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt32.lt_iff_toNat_lt] at hc
    obtain ⟨h1, h2⟩ := hc
    have e1 : (0xD7FF : UInt32).toNat = 55295 := rfl
    have e2 : (0xE000 : UInt32).toNat = 57344 := rfl
    have h3 := UInt32.lt_iff_toNat_lt.1 h2
    refine pieces_two _ _ _ ?_ ?_ ?_ ?_
    · intro x hx; simp only [In] at hx ⊢; omega
    · intro x hx; simp only [In] at hx ⊢; omega
    · intro x y hx hy; simp only [In] at hx hy; omega
    · intro x hx hr; simp only [In, SV] at hx hr ⊢; omega
  · simp at h

theorem maxSV_le (i : Nat) (hi : i ∈ List.range' 1 (MAX_UTF8_BYTES - 1)) :
    (maxScalarValue i).toNat ≤ 0xFFFF := by
  have : i = 1 ∨ i = 2 ∨ i = 3 := by
    simp only [List.mem_range'_1, MAX_UTF8_BYTES] at hi; omega
  rcases this with rfl | rfl | rfl <;> decide

theorem maxSV_val (i : Nat) (hi : i ∈ List.range' 1 (MAX_UTF8_BYTES - 1)) :
    (maxScalarValue i).toNat = 127 ∨ (maxScalarValue i).toNat = 2047 ∨
      (maxScalarValue i).toNat = 65535 := by
  have : i = 1 ∨ i = 2 ∨ i = 3 := by
    simp only [List.mem_range'_1, MAX_UTF8_BYTES] at hi; omega
  rcases this with rfl | rfl | rfl <;> decide

theorem pieces_length (r : ScalarRange) (i : Nat)
    (h : (List.range' 1 (MAX_UTF8_BYTES - 1)).find? (fun i =>
      let max := maxScalarValue i
      r.start ≤ max && max < r.end) = some i) :
    Pieces r [⟨r.start, maxScalarValue i⟩, ⟨maxScalarValue i + 1, r.end⟩] := by
  have hi := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  have hM := maxSV_le i hi
  simp only [Bool.and_eq_true, decide_eq_true_eq, UInt32.le_iff_toNat_le, UInt32.lt_iff_toNat_lt] at hp
  have e1 : (maxScalarValue i + 1).toNat = (maxScalarValue i).toNat + 1 := by
    rw [UInt32.toNat_add]; simp; omega
  refine pieces_two _ _ _ ?_ ?_ ?_ ?_
  · intro x hx; simp only [In] at hx ⊢; omega
  · intro x hx; simp only [In] at hx ⊢; rw [e1] at hx; omega
  · intro x y hx hy; simp only [In] at hx hy; rw [e1] at hy; omega
  · intro x hx hr; simp only [In] at hx hr ⊢; rw [e1]; omega

theorem pieces_cont (r p n : ScalarRange) (hv : r.start.toNat ≤ r.end.toNat)
    (h : Utf8Sequences.splitContinuation r = some (p, n)) : Pieces r [n, p] := by
  unfold Utf8Sequences.splitContinuation at h
  rw [List.findSome?_eq_some_iff] at h
  obtain ⟨l₁, i, l₂, hl, hf, -⟩ := h
  have hi : i ∈ List.range' 1 (MAX_UTF8_BYTES - 1) := by rw [hl]; simp
  have hi' : i = 1 ∨ i = 2 ∨ i = 3 := by
    simp only [List.mem_range'_1, MAX_UTF8_BYTES] at hi; omega
  generalize hmdef : ((1 : UInt32) <<< (6 * i).toUInt32) - 1 = m at hf
  have hk : 6 * i ≤ 32 := by omega
  have hm : m.toNat = 2 ^ (6 * i) - 1 := by
    rw [← hmdef]; rcases hi' with rfl | rfl | rfl <;> decide
  have hv' : r.start ≤ r.end := UInt32.le_iff_toNat_le.2 hv
  dsimp only at hf
  by_cases c1 : (r.start &&& ~~~m) = (r.end &&& ~~~m)
  · simp [c1] at hf
  · by_cases c2 : (r.start &&& m) = 0
    · by_cases c3 : (r.end &&& m) = m
      · simp [c1, c2, c3] at hf
      · simp [c1, c2, c3] at hf
        obtain ⟨rfl, rfl⟩ := hf
        have h1 := lt_and_mask r.start r.end m (6 * i) hk hm c1 hv'
        have h2 := and_mask_le r.end m (6 * i) hk hm
        have h1' := UInt32.lt_iff_toNat_lt.1 h1
        have h2' := UInt32.le_iff_toNat_le.1 h2
        have e := toNat_sub_one (r.end &&& ~~~m) (by omega)
        refine pieces_two _ _ _ ?_ ?_ ?_ ?_
        · intro x hx; simp only [In] at hx ⊢; rw [e] at hx; omega
        · intro x hx; simp only [In] at hx ⊢; omega
        · intro x y hx hy; simp only [In] at hx hy; rw [e] at hx; omega
        · intro x hx hr; simp only [In] at hx hr ⊢; rw [e]; omega
    · simp [c1, c2] at hf
      obtain ⟨rfl, rfl⟩ := hf
      have h1 := or_mask_lt r.start r.end m (6 * i) hk hm c1 hv'
      have h2 := le_or_mask r.start m (6 * i) hm
      have e := toNat_add_one (r.start ||| m) r.end h1
      have h1' := UInt32.lt_iff_toNat_lt.1 h1
      have h2' := UInt32.le_iff_toNat_le.1 h2
      refine pieces_two _ _ _ ?_ ?_ ?_ ?_
      · intro x hx; simp only [In] at hx ⊢; omega
      · intro x hx; simp only [In] at hx ⊢; rw [e] at hx; omega
      · intro x y hx hy; simp only [In] at hx hy; rw [e] at hy; omega
      · intro x hx hr; simp only [In] at hx hr ⊢; rw [e]; omega

/-- A range that `splitContinuation` leaves whole has, for each `i`, equal high parts or a full tail. -/
theorem cont_none (r : ScalarRange) (h : Utf8Sequences.splitContinuation r = none) :
    (r.start.toNat / 64 = r.end.toNat / 64 ∨
      (r.start.toNat % 64 = 0 ∧ r.end.toNat % 64 = 63)) ∧
    (r.start.toNat / 4096 = r.end.toNat / 4096 ∨
      (r.start.toNat % 4096 = 0 ∧ r.end.toNat % 4096 = 4095)) ∧
    (r.start.toNat / 262144 = r.end.toNat / 262144 ∨
      (r.start.toNat % 262144 = 0 ∧ r.end.toNat % 262144 = 262143)) := by
  unfold Utf8Sequences.splitContinuation at h
  rw [List.findSome?_eq_none_iff] at h
  have key : ∀ i, i ∈ List.range' 1 (MAX_UTF8_BYTES - 1) →
      r.start.toNat / 2 ^ (6 * i) = r.end.toNat / 2 ^ (6 * i) ∨
        (r.start.toNat % 2 ^ (6 * i) = 0 ∧ r.end.toNat % 2 ^ (6 * i) = 2 ^ (6 * i) - 1) := by
    intro i hi
    have hi' : i = 1 ∨ i = 2 ∨ i = 3 := by
      simp only [List.mem_range'_1, MAX_UTF8_BYTES] at hi; omega
    have hf := h i hi
    generalize hmdef : ((1 : UInt32) <<< (6 * i).toUInt32) - 1 = m at hf
    have hk : 6 * i ≤ 32 := by omega
    have hm : m.toNat = 2 ^ (6 * i) - 1 := by
      rw [← hmdef]; rcases hi' with rfl | rfl | rfl <;> decide
    dsimp only at hf
    have hpos := Nat.two_pow_pos (6 * i)
    by_cases c1 : (r.start &&& ~~~m) = (r.end &&& ~~~m)
    · left
      have := congrArg UInt32.toNat c1
      rw [toNat_and_notMask', toNat_and_notMask'] at this
      exact Nat.eq_of_mul_eq_mul_left hpos this
      all_goals assumption
    · right
      by_cases c2 : (r.start &&& m) = 0
      · by_cases c3 : (r.end &&& m) = m
        · refine ⟨?_, ?_⟩
          · have := congrArg UInt32.toNat c2
            rw [toNat_and_mask _ _ _ hm] at this; simpa using this
          · have := congrArg UInt32.toNat c3
            rw [toNat_and_mask _ _ _ hm, hm] at this; exact this
        · simp [c1, c2, c3] at hf
      · simp [c1, c2] at hf
  obtain ⟨k1, k2, k3⟩ : _ ∧ _ ∧ _ := ⟨key 1 (by decide), key 2 (by decide), key 3 (by decide)⟩
  exact ⟨by simpa using k1, by simpa using k2, by simpa using k3⟩

theorem isValid_iff (r : ScalarRange) : r.isValid = true ↔ r.start.toNat ≤ r.end.toNat := by
  simp [ScalarRange.isValid, UInt32.le_iff_toNat_le]

theorem asAscii_le (r : ScalarRange) (a : Utf8Range) (h : r.asAscii = some a) :
    r.end.toNat ≤ 127 := by
  unfold ScalarRange.asAscii at h
  split at h
  · rename_i hc
    simp only [ScalarRange.isAscii, Bool.and_eq_true, decide_eq_true_eq, UInt32.le_iff_toNat_le] at hc
    simpa using hc.2
  · simp at h

theorem split_none (r : ScalarRange) (h : r.split = none) :
    r.end.toNat ≤ 0xD7FF ∨ 0xE000 ≤ r.start.toNat := by
  unfold ScalarRange.split at h
  split at h
  · simp at h
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt32.lt_iff_toNat_lt, not_and] at hc
    have e1 : (0xD7FF : UInt32).toNat = 55295 := rfl
    have e2 : (0xE000 : UInt32).toNat = 57344 := rfl
    by_cases h1 : r.start.toNat < (0xE000 : UInt32).toNat
    · have h2 : ¬ (0xD7FF : UInt32) < r.end := hc h1
      rw [UInt32.lt_iff_toNat_lt] at h2
      omega
    · omega

theorem find_none (r : ScalarRange)
    (hl : (List.range' 1 (MAX_UTF8_BYTES - 1)).find? (fun i =>
      let max := maxScalarValue i
      r.start ≤ max && max < r.end) = none) :
    ¬ (r.start.toNat ≤ 127 ∧ 127 < r.end.toNat) ∧ ¬ (r.start.toNat ≤ 2047 ∧ 2047 < r.end.toNat) ∧
      ¬ (r.start.toNat ≤ 65535 ∧ 65535 < r.end.toNat) := by
  rw [List.find?_eq_none] at hl
  have key : ∀ i, i ∈ List.range' 1 (MAX_UTF8_BYTES - 1) →
      ¬ (r.start.toNat ≤ (maxScalarValue i).toNat ∧ (maxScalarValue i).toNat < r.end.toNat) := by
    intro i hi hcon
    apply hl i hi
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt32.le_iff_toNat_le, UInt32.lt_iff_toNat_lt]
    exact hcon
  have k1 := key 1 (by decide)
  have k2 := key 2 (by decide)
  have k3 := key 3 (by decide)
  have e1 : (maxScalarValue 1).toNat = 127 := by decide
  have e2 : (maxScalarValue 2).toNat = 2047 := by decide
  have e3 : (maxScalarValue 3).toNat = 65535 := by decide
  rw [e1] at k1; rw [e2] at k2; rw [e3] at k3
  exact ⟨k1, k2, k3⟩

theorem leafN_of (r : ScalarRange) (hb : ∀ x, In r x → x < 0x110000)
    (hs : r.split = none) (hv : ¬ r.isValid = false)
    (hl : (List.range' 1 (MAX_UTF8_BYTES - 1)).find? (fun i =>
      let max := maxScalarValue i
      r.start ≤ max && max < r.end) = none)
    (hx : (∃ a, r.asAscii = some a) ∨ (r.asAscii = none ∧ Utf8Sequences.splitContinuation r = none)) :
    LeafN r.start.toNat r.end.toNat := by
  have hab : r.start.toNat ≤ r.end.toNat := (isValid_iff r).1 (by simpa using hv)
  obtain ⟨l1, l2, l3⟩ := find_none r hl
  refine ⟨hab, hb _ ⟨hab, Nat.le_refl _⟩, split_none r hs, l1, l2, l3, ?_⟩
  rcases hx with ⟨a, ha⟩ | ⟨-, hc⟩
  · exact Or.inl (asAscii_le r a ha)
  · exact Or.inr (cont_none r hc)

/-! ### What one call of `next` does to the stack -/

/-- What `next` guarantees on a stack `L` (top first): at the end, no scalar value is left; otherwise it yields
the sequence of a leaf range `ρ`, which holds only points of `L`, is below every point left, and with the stack
left covers every scalar value of `L`. -/
def NextSpec (L : List ScalarRange) : Option (Utf8Sequence × Utf8Sequences) → Prop
  | none => ∀ x, SV x → ¬ Cov L x
  | some (s, it') => ∃ ρ : ScalarRange, LeafN ρ.start.toNat ρ.end.toNat ∧ s = seqOf ρ ∧
      Inv (Lst it'.rangeStack) ∧ (∀ x, In ρ x → Cov L x) ∧
      (∀ x, Cov (Lst it'.rangeStack) x → Cov L x) ∧
      (∀ x, SV x → Cov L x → In ρ x ∨ Cov (Lst it'.rangeStack) x) ∧
      (∀ x y, In ρ x → Cov (Lst it'.rangeStack) y → x < y)

theorem spec_transfer (L L' : List ScalarRange) (o : Option (Utf8Sequence × Utf8Sequences))
    (h1 : ∀ x, Cov L' x → Cov L x) (h2 : ∀ x, SV x → Cov L x → Cov L' x) (hn : NextSpec L' o) :
    NextSpec L o := by
  cases o with
  | none => exact fun x hx hc => hn x hx (h2 x hx hc)
  | some v =>
    obtain ⟨s, it'⟩ := v
    obtain ⟨ρ, hl, hs, hi, a1, a2, a3, a4⟩ := hn
    exact ⟨ρ, hl, hs, hi, fun x hx => h1 x (a1 x hx), fun x hx => h1 x (a2 x hx),
      fun x hx hc => a3 x hx (h2 x hx hc), a4⟩

theorem spec_rec (r : ScalarRange) (ys : Array ScalarRange) (ps : List ScalarRange)
    (hp : Pieces r ps) (new : Utf8Sequences) (hnew : Lst new.rangeStack = ps ++ Lst ys)
    (ih : Inv (Lst new.rangeStack) → NextSpec (Lst new.rangeStack) new.next)
    (hinv : Inv (r :: Lst ys)) : NextSpec (r :: Lst ys) new.next := by
  obtain ⟨i1, c1, c2⟩ := refine_step r (Lst ys) ps hinv hp
  rw [← hnew] at i1 c1 c2
  exact spec_transfer _ _ _ c1 c2 (ih i1)

theorem spec_leaf (r : ScalarRange) (ys : Array ScalarRange) (hinv : Inv (r :: Lst ys))
    (hl : LeafN r.start.toNat r.end.toNat) (s : Utf8Sequence) (hs : s = seqOf r) :
    NextSpec (r :: Lst ys) (some (s, ⟨ys⟩)) := by
  obtain ⟨hpw, hbd⟩ := hinv
  rw [List.pairwise_cons] at hpw
  refine ⟨r, hl, hs, ⟨hpw.2, fun q hq => hbd q (List.mem_cons_of_mem _ hq)⟩, ?_, ?_, ?_, ?_⟩
  · intro x hx; exact ⟨r, List.mem_cons_self, hx⟩
  · rintro x ⟨q, hq, hx⟩; exact ⟨q, List.mem_cons_of_mem _ hq, hx⟩
  · rintro x _ ⟨q, hq, hx⟩
    rcases List.mem_cons.1 hq with rfl | h
    · exact Or.inl hx
    · exact Or.inr ⟨q, h, hx⟩
  · rintro x y hx ⟨q, hq, hy⟩
    exact hpw.1 q hq x y hx hy

theorem next_spec (x : Utf8Sequences) : Inv (Lst x.rangeStack) → NextSpec (Lst x.rangeStack) x.next := by
  induction x using Utf8Sequences.next.induct with
  | case1 x hb =>
    intro _
    rw [next_none x hb, Array.back?_eq_none_iff.1 hb, Lst_empty]
    exact fun y _ ⟨q, hq, _⟩ => by simp at hq
  | case2 x r hb rest p n hs ih =>
    obtain ⟨st⟩ := x
    obtain ⟨ys, rfl⟩ := Array.back?_eq_some_iff.1 hb
    intro hinv
    simp only [rest, Array.pop_push] at ih
    rw [next_split _ r hb p n hs]
    simp only [Lst_push, Array.pop_push] at hinv ⊢
    exact spec_rec r ys [p, n] (pieces_split r p n hs) _
      (by simp [Utf8Sequences.push, Lst_push]) ih hinv
  | case3 x r hb rest hs hv ih =>
    obtain ⟨st⟩ := x
    obtain ⟨ys, rfl⟩ := Array.back?_eq_some_iff.1 hb
    intro hinv
    simp only [rest, Array.pop_push] at ih
    rw [next_skip _ r hb hs hv]
    simp only [Lst_push, Array.pop_push] at hinv ⊢
    have h1 : ¬ r.start.toNat ≤ r.end.toNat := fun h => by
      have := (isValid_iff r).2 h; simp_all
    exact spec_rec r ys [] (pieces_nil r (by omega)) ⟨ys⟩ (by simp) ih hinv
  | case4 x r hb rest hs hv i hl mx ih =>
    obtain ⟨st⟩ := x
    obtain ⟨ys, rfl⟩ := Array.back?_eq_some_iff.1 hb
    intro hinv
    simp only [rest, Array.pop_push] at ih
    rw [next_length _ r hb hs hv i hl]
    simp only [Lst_push, Array.pop_push] at hinv ⊢
    exact spec_rec r ys _ (pieces_length r i hl) _
      (by simp [Utf8Sequences.push, Lst_push]) ih hinv
  | case5 x r hb hs hv hl a ha =>
    obtain ⟨st⟩ := x
    obtain ⟨ys, rfl⟩ := Array.back?_eq_some_iff.1 hb
    intro hinv
    rw [next_ascii _ r hb hs hv hl a ha]
    simp only [Lst_push, Array.pop_push] at hinv ⊢
    exact spec_leaf r ys hinv
      (leafN_of r (fun x hx => hinv.2 r List.mem_cons_self x hx) hs hv hl (Or.inl ⟨a, ha⟩)) _
      (by simp [seqOf, ha])
  | case6 x r hb rest hs hv hl ha p n hc ih =>
    obtain ⟨st⟩ := x
    obtain ⟨ys, rfl⟩ := Array.back?_eq_some_iff.1 hb
    intro hinv
    simp only [rest, Array.pop_push] at ih
    rw [next_cont _ r hb hs hv hl ha p n hc]
    simp only [Lst_push, Array.pop_push] at hinv ⊢
    have hv' : r.start.toNat ≤ r.end.toNat := (isValid_iff r).1 (by simpa using hv)
    exact spec_rec r ys [n, p] (pieces_cont r p n hv' hc) _
      (by simp [Utf8Sequences.push, Lst_push]) ih hinv
  | case7 x r hb hs hv hl ha hc st he =>
    obtain ⟨st⟩ := x
    obtain ⟨ys, rfl⟩ := Array.back?_eq_some_iff.1 hb
    intro hinv
    rw [next_leaf _ r hb hs hv hl ha hc]
    simp only [Lst_push, Array.pop_push] at hinv ⊢
    exact spec_leaf r ys hinv
      (leafN_of r (fun x hx => hinv.2 r List.mem_cons_self x hx) hs hv hl (Or.inr ⟨ha, hc⟩)) _
      (by simp [seqOf, ha])

/-! ### `toArray`: the leaf ranges, in order -/

theorem go_some (it : Utf8Sequences) (acc : Array Utf8Sequence) (s : Utf8Sequence) (it' : Utf8Sequences)
    (h : it.next = some (s, it')) : Utf8Sequences.toArray.go it acc = Utf8Sequences.toArray.go it' (acc.push s) := by
  rw [Utf8Sequences.toArray.go]
  split
  · rename_i s' it'' h'; rw [h] at h'; cases h'; rfl
  · rename_i h'; rw [h] at h'; cases h'

theorem go_none (it : Utf8Sequences) (acc : Array Utf8Sequence) (h : it.next = none) :
    Utf8Sequences.toArray.go it acc = acc := by
  rw [Utf8Sequences.toArray.go]
  split
  · rename_i s' it'' h'; rw [h] at h'; cases h'
  · rfl

/-- What `go` collects from a stack: the sequences of leaf ranges `ρs`, in order, that together cover
the scalar values of the stack and nothing else. -/
def GoSpec (st : Array ScalarRange) (acc res : Array Utf8Sequence) : Prop :=
  ∃ ρs : List ScalarRange, res = acc ++ (ρs.map seqOf).toArray ∧
    (∀ ρ, ρ ∈ ρs → LeafN ρ.start.toNat ρ.end.toNat) ∧ ρs.Pairwise Before ∧
    (∀ ρ, ρ ∈ ρs → ∀ x, In ρ x → Cov (Lst st) x) ∧
    (∀ x, SV x → Cov (Lst st) x → ∃ ρ, ρ ∈ ρs ∧ In ρ x)

theorem go_spec (it : Utf8Sequences) (acc : Array Utf8Sequence) :
    Inv (Lst it.rangeStack) → GoSpec it.rangeStack acc (Utf8Sequences.toArray.go it acc) := by
  induction it, acc using Utf8Sequences.toArray.go.induct with
  | case1 it acc s it' h ih =>
    intro hinv
    have hs := next_spec it hinv
    rw [h] at hs
    obtain ⟨ρ, hl, hseq, hi', a1, a2, a3, a4⟩ := hs
    rw [go_some it acc s it' h]
    obtain ⟨ρs, hres, hleaf, hord, hcov, hcover⟩ := ih hi'
    refine ⟨ρ :: ρs, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hres, hseq]
      apply Array.ext'
      simp
    · intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact hl
      · exact hleaf q hq
    · rw [List.pairwise_cons]
      exact ⟨fun q hq x y hx hy => a4 x y hx (hcov q hq y hy), hord⟩
    · intro q hq x hx
      rcases List.mem_cons.1 hq with rfl | hq
      · exact a1 x hx
      · exact a2 x (hcov q hq x hx)
    · intro x hx hc
      rcases a3 x hx hc with h1 | h1
      · exact ⟨ρ, List.mem_cons_self, h1⟩
      · obtain ⟨q, hq, hqx⟩ := hcover x hx h1
        exact ⟨q, List.mem_cons_of_mem _ hq, hqx⟩
  | case2 it acc h =>
    intro hinv
    have hs := next_spec it hinv
    rw [h] at hs
    rw [go_none it acc h]
    refine ⟨[], by simp, by simp, by simp, by simp, ?_⟩
    intro x hx hc
    exact absurd hc (hs x hx)

/-- What `toArray` of `new lo hi` is: the sequences of leaf ranges, in order, that lie in `[lo, hi]` and cover
every scalar value of it. -/
theorem toArray_spec (lo hi : Char) :
    ∃ ρs : List ScalarRange, (Utf8Sequences.new lo hi).toArray = (ρs.map seqOf).toArray ∧
      (∀ ρ, ρ ∈ ρs → LeafN ρ.start.toNat ρ.end.toNat) ∧ ρs.Pairwise Before ∧
      (∀ ρ, ρ ∈ ρs → ∀ x, In ρ x → lo.toNat ≤ x ∧ x ≤ hi.toNat) ∧
      (∀ x, SV x → lo.toNat ≤ x → x ≤ hi.toNat → ∃ ρ, ρ ∈ ρs ∧ In ρ x) := by
  have hinv : Inv (Lst (Utf8Sequences.new lo hi).rangeStack) := by
    refine ⟨by simp [Utf8Sequences.new, Lst], ?_⟩
    intro r hr x hx
    simp only [Utf8Sequences.new, Lst] at hr
    simp at hr
    subst hr
    have := char_valid hi
    simp only [In] at hx
    have h : hi.toNat = hi.val.toNat := rfl
    omega
  have hcov : ∀ x, Cov (Lst (Utf8Sequences.new lo hi).rangeStack) x ↔ lo.toNat ≤ x ∧ x ≤ hi.toNat := by
    intro x
    simp [Utf8Sequences.new, Lst, Cov, In]
  obtain ⟨ρs, hres, hleaf, hord, hc1, hc2⟩ := go_spec (Utf8Sequences.new lo hi) #[] hinv
  refine ⟨ρs, ?_, hleaf, hord, ?_, ?_⟩
  · simpa [Utf8Sequences.toArray] using hres
  · intro ρ hρ x hx; exact (hcov x).1 (hc1 ρ hρ x hx)
  · intro x hx h1 h2; exact hc2 x hx ((hcov x).2 ⟨h1, h2⟩)

/-! ### The four theorems -/

theorem toArray_shape (lo hi : Char) : ∀ s, s ∈ (Utf8Sequences.new lo hi).toArray.toList → Shape s := by
  obtain ⟨ρs, hres, hleaf, -⟩ := toArray_spec lo hi
  intro s hs
  rw [hres] at hs
  simp only [List.mem_map] at hs
  obtain ⟨ρ, hρ, rfl⟩ := hs
  exact leaf_shape ρ (hleaf ρ hρ)

/-- info: 'Leangrep.RegexSyntax.Utf8.toArray_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms toArray_shape

theorem toArray_first (lo hi : Char) (h : lo ≤ hi) :
    ∃ s, (Utf8Sequences.new lo hi).toArray[0]? = some s ∧ Accepts s (enc lo) := by
  obtain ⟨ρs, hres, hleaf, hord, hbd, hcov⟩ := toArray_spec lo hi
  have hlo := char_valid lo
  have hle := (char_le_iff lo hi).1 h
  obtain ⟨ρ, hρ, hin⟩ := hcov lo.toNat hlo (Nat.le_refl _) hle
  cases ρs with
  | nil => simp at hρ
  | cons ρ0 tl =>
    have hl0 := hleaf ρ0 List.mem_cons_self
    have hlow := (hbd ρ0 List.mem_cons_self ρ0.start.toNat ⟨Nat.le_refl _, hl0.1⟩).1
    have hin0 : In ρ0 lo.toNat := by
      rcases List.mem_cons.1 hρ with rfl | hρ'
      · exact hin
      · have hord' := (List.pairwise_cons.1 hord).1 ρ hρ'
        have := hord' ρ0.start.toNat lo.toNat ⟨Nat.le_refl _, hl0.1⟩ hin
        omega
    have hstart : ρ0.start.toNat = lo.toNat := by
      have := hin0.1
      omega
    refine ⟨seqOf ρ0, ?_, ?_⟩
    · rw [hres]; simp
    · exact accepts_of_spans _ _ _ (leaf_spans ρ0 hl0) (leaf_shape ρ0 hl0) lo (Or.inl hstart.symm)

/-- info: 'Leangrep.RegexSyntax.Utf8.toArray_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms toArray_first

theorem toArray_last (lo hi : Char) (h : lo ≤ hi) :
    ∃ s, (Utf8Sequences.new lo hi).toArray.back? = some s ∧ Accepts s (enc hi) := by
  obtain ⟨ρs, hres, hleaf, hord, hbd, hcov⟩ := toArray_spec lo hi
  have hhi := char_valid hi
  have hle := (char_le_iff lo hi).1 h
  obtain ⟨ρ, hρ, hin⟩ := hcov hi.toNat hhi hle (Nat.le_refl _)
  rcases List.eq_nil_or_concat ρs with rfl | ⟨L, ρl, rfl⟩
  · simp at hρ
  · simp only [List.concat_eq_append] at *
    have hl := hleaf ρl (by simp)
    have hup := (hbd ρl (by simp) ρl.start.toNat ⟨Nat.le_refl _, hl.1⟩).2
    have hin_l : In ρl hi.toNat := by
      rcases List.mem_append.1 hρ with h1 | h1
      · have := (List.pairwise_append.1 hord).2.2 ρ h1 ρl (by simp)
        have := this hi.toNat ρl.start.toNat hin ⟨Nat.le_refl _, hl.1⟩
        omega
      · simp at h1; subst h1; exact hin
    have hend : ρl.end.toNat = hi.toNat := by
      have := (hbd ρl (by simp) ρl.end.toNat ⟨hl.1, Nat.le_refl _⟩).2
      have := hin_l.2
      omega
    refine ⟨seqOf ρl, ?_, accepts_of_spans _ _ _ (leaf_spans ρl hl) (leaf_shape ρl hl) hi (Or.inr hend.symm)⟩
    rw [hres]; simp

/-- info: 'Leangrep.RegexSyntax.Utf8.toArray_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms toArray_last

theorem toArray_ordered (lo hi : Char) : Ordered (Utf8Sequences.new lo hi).toArray := by
  obtain ⟨ρs, hres, hleaf, hord, -⟩ := toArray_spec lo hi
  rw [hres]
  intro i hi'
  simp only [List.size_toArray, List.length_map] at hi'
  have h1 : i < ρs.length := by omega
  have e1 : (ρs.map seqOf).toArray[i]! = seqOf ρs[i] := by
    rw [getElem!_pos _ i (by simp; omega)]; simp
  have e2 : (ρs.map seqOf).toArray[i + 1]! = seqOf ρs[i + 1] := by
    rw [getElem!_pos _ (i + 1) (by simp; omega)]; simp
  rw [e1, e2]
  have hb := List.pairwise_iff_getElem.1 hord i (i + 1) h1 hi' (by omega)
  have l1 := hleaf ρs[i] (List.getElem_mem h1)
  have l2 := hleaf ρs[i + 1] (List.getElem_mem hi')
  exact step_of_leaves _ _ _ _ _ _ (leaf_spans _ l1) (leaf_spans _ l2) (leaf_shape _ l1)
    (leaf_shape _ l2) (hb _ _ ⟨l1.1, Nat.le_refl _⟩ ⟨Nat.le_refl _, l2.1⟩)
    (by have := l2.1; have := l2.2.1; omega)

/-- info: 'Leangrep.RegexSyntax.Utf8.toArray_ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms toArray_ordered

/-! ### The language of a leaf -/

/-- Bytes of encodings between those of `a` and `b`: every `v` in `[a, b]` of a leaf. -/
theorem leaf_fwd (a b v : Nat) (h : LeafN a b) (hav : a ≤ v) (hvb : v ≤ b) :
    (encN v).length = (encN a).length ∧ (encN b).length = (encN a).length ∧
      ∀ j, j < (encN a).length → (encN a)[j]! ≤ (encN v)[j]! ∧ (encN v)[j]! ≤ (encN b)[j]! := by
  obtain ⟨hab, hb, hsur, l1, l2, l3, hc⟩ := h
  by_cases h127 : b ≤ 127
  · rw [encN_1 a (by omega), encN_1 v (by omega), encN_1 b h127]
    refine ⟨by simp, by simp, ?_⟩
    intro j hj
    obtain rfl : j = 0 := by simp at hj; omega
    simp; omega
  obtain ⟨c1, c2, c3⟩ := hc.resolve_left h127
  by_cases hb2 : b ≤ 2047
  · rw [encN_2 a (by omega) (by omega), encN_2 v (by omega) (by omega), encN_2 b (by omega) hb2]
    refine ⟨by simp, by simp, ?_⟩
    intro j hj
    simp at hj
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp <;> omega
  by_cases hb3 : b ≤ 65535
  · rw [encN_3 a (by omega) (by omega), encN_3 v (by omega) (by omega), encN_3 b (by omega) hb3]
    refine ⟨by simp, by simp, ?_⟩
    intro j hj
    simp at hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> simp <;> omega
  · rw [encN_4 a (by omega), encN_4 v (by omega), encN_4 b (by omega)]
    refine ⟨by simp, by simp, ?_⟩
    intro j hj
    simp at hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> simp <;> omega

theorem digits2 (y0 y1 : Nat) (h0 : 192 ≤ y0 ∧ y0 ≤ 223) (h1 : 128 ≤ y1 ∧ y1 ≤ 191)
    (h2 : 127 < (y0 - 192) * 64 + (y1 - 128)) :
    encN ((y0 - 192) * 64 + (y1 - 128)) = [y0, y1] := by
  rw [encN_2 _ h2 (by omega)]
  have e0 : ((y0 - 192) * 64 + (y1 - 128)) / 64 % 32 + 192 = y0 := by omega
  have e1 : ((y0 - 192) * 64 + (y1 - 128)) % 64 + 128 = y1 := by omega
  rw [e0, e1]

theorem digits3 (y0 y1 y2 : Nat) (h0 : 224 ≤ y0 ∧ y0 ≤ 239) (h1 : 128 ≤ y1 ∧ y1 ≤ 191)
    (h2 : 128 ≤ y2 ∧ y2 ≤ 191) (h3 : 2047 < (y0 - 224) * 4096 + (y1 - 128) * 64 + (y2 - 128)) :
    encN ((y0 - 224) * 4096 + (y1 - 128) * 64 + (y2 - 128)) = [y0, y1, y2] := by
  rw [encN_3 _ h3 (by omega)]
  have e0 : ((y0 - 224) * 4096 + (y1 - 128) * 64 + (y2 - 128)) / 4096 % 16 + 224 = y0 := by omega
  have e1 : ((y0 - 224) * 4096 + (y1 - 128) * 64 + (y2 - 128)) / 64 % 64 + 128 = y1 := by omega
  have e2 : ((y0 - 224) * 4096 + (y1 - 128) * 64 + (y2 - 128)) % 64 + 128 = y2 := by omega
  rw [e0, e1, e2]

theorem digits4 (y0 y1 y2 y3 : Nat) (h0 : 240 ≤ y0 ∧ y0 ≤ 247) (h1 : 128 ≤ y1 ∧ y1 ≤ 191)
    (h2 : 128 ≤ y2 ∧ y2 ≤ 191) (h3 : 128 ≤ y3 ∧ y3 ≤ 191)
    (h4 : 65535 < (y0 - 240) * 262144 + (y1 - 128) * 4096 + (y2 - 128) * 64 + (y3 - 128)) :
    encN ((y0 - 240) * 262144 + (y1 - 128) * 4096 + (y2 - 128) * 64 + (y3 - 128)) =
      [y0, y1, y2, y3] := by
  rw [encN_4 _ h4]
  have e0 : ((y0 - 240) * 262144 + (y1 - 128) * 4096 + (y2 - 128) * 64 + (y3 - 128)) / 262144 % 8 + 240 = y0 := by omega
  have e1 : ((y0 - 240) * 262144 + (y1 - 128) * 4096 + (y2 - 128) * 64 + (y3 - 128)) / 4096 % 64 + 128 = y1 := by omega
  have e2 : ((y0 - 240) * 262144 + (y1 - 128) * 4096 + (y2 - 128) * 64 + (y3 - 128)) / 64 % 64 + 128 = y2 := by omega
  have e3 : ((y0 - 240) * 262144 + (y1 - 128) * 4096 + (y2 - 128) * 64 + (y3 - 128)) % 64 + 128 = y3 := by omega
  rw [e0, e1, e2, e3]

theorem leaf_bwd2 (a b : Nat) (ha : 127 < a) (hab : a ≤ b) (hb : b ≤ 2047)
    (y0 y1 : Nat)
    (h0 : a / 64 % 32 + 192 ≤ y0 ∧ y0 ≤ b / 64 % 32 + 192)
    (h1 : a % 64 + 128 ≤ y1 ∧ y1 ≤ b % 64 + 128) :
    a ≤ (y0 - 192) * 64 + (y1 - 128) ∧ (y0 - 192) * 64 + (y1 - 128) ≤ b ∧
      encN ((y0 - 192) * 64 + (y1 - 128)) = [y0, y1] := by
  refine ⟨by omega, by omega, digits2 y0 y1 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)⟩

theorem leaf_bwd3 (a b : Nat) (ha : 2047 < a) (hab : a ≤ b) (hb : b ≤ 65535)
    (c1 : a / 64 = b / 64 ∨ (a % 64 = 0 ∧ b % 64 = 63))
    (c2 : a / 4096 = b / 4096 ∨ (a % 4096 = 0 ∧ b % 4096 = 4095)) (y0 y1 y2 : Nat)
    (h0 : a / 4096 % 16 + 224 ≤ y0 ∧ y0 ≤ b / 4096 % 16 + 224)
    (h1 : a / 64 % 64 + 128 ≤ y1 ∧ y1 ≤ b / 64 % 64 + 128)
    (h2 : a % 64 + 128 ≤ y2 ∧ y2 ≤ b % 64 + 128) :
    a ≤ (y0 - 224) * 4096 + (y1 - 128) * 64 + (y2 - 128) ∧
      (y0 - 224) * 4096 + (y1 - 128) * 64 + (y2 - 128) ≤ b ∧
      encN ((y0 - 224) * 4096 + (y1 - 128) * 64 + (y2 - 128)) = [y0, y1, y2] := by
  have hv : a ≤ (y0 - 224) * 4096 + (y1 - 128) * 64 + (y2 - 128) ∧
      (y0 - 224) * 4096 + (y1 - 128) * 64 + (y2 - 128) ≤ b := by
    rcases c1 with c1 | c1 <;> rcases c2 with c2 | c2 <;> omega
  exact ⟨hv.1, hv.2, digits3 y0 y1 y2 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩ (by omega)⟩

theorem leaf_bwd4 (a b : Nat) (ha : 65535 < a) (hab : a ≤ b) (hb : b < 0x110000)
    (c1 : a / 64 = b / 64 ∨ (a % 64 = 0 ∧ b % 64 = 63))
    (c2 : a / 4096 = b / 4096 ∨ (a % 4096 = 0 ∧ b % 4096 = 4095))
    (c3 : a / 262144 = b / 262144 ∨ (a % 262144 = 0 ∧ b % 262144 = 262143)) (y0 y1 y2 y3 : Nat)
    (h0 : a / 262144 % 8 + 240 ≤ y0 ∧ y0 ≤ b / 262144 % 8 + 240)
    (h1 : a / 4096 % 64 + 128 ≤ y1 ∧ y1 ≤ b / 4096 % 64 + 128)
    (h2 : a / 64 % 64 + 128 ≤ y2 ∧ y2 ≤ b / 64 % 64 + 128)
    (h3 : a % 64 + 128 ≤ y3 ∧ y3 ≤ b % 64 + 128) :
    a ≤ (y0 - 240) * 262144 + (y1 - 128) * 4096 + (y2 - 128) * 64 + (y3 - 128) ∧
      (y0 - 240) * 262144 + (y1 - 128) * 4096 + (y2 - 128) * 64 + (y3 - 128) ≤ b ∧
      encN ((y0 - 240) * 262144 + (y1 - 128) * 4096 + (y2 - 128) * 64 + (y3 - 128)) =
        [y0, y1, y2, y3] := by
  have hv : a ≤ (y0 - 240) * 262144 + (y1 - 128) * 4096 + (y2 - 128) * 64 + (y3 - 128) ∧
      (y0 - 240) * 262144 + (y1 - 128) * 4096 + (y2 - 128) * 64 + (y3 - 128) ≤ b := by
    rcases c1 with c1 | c1 <;> rcases c2 with c2 | c2 <;> rcases c3 with c3 | c3 <;> omega
  exact ⟨hv.1, hv.2, digits4 y0 y1 y2 y3 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)⟩

/-- The converse: numbers `x j` between the bytes of `a` and of `b` are the bytes of a `v` in `[a, b]`. -/
theorem leaf_bwd (a b : Nat) (h : LeafN a b) (x : Nat → Nat)
    (hx : ∀ j, j < (encN a).length → (encN a)[j]! ≤ x j ∧ x j ≤ (encN b)[j]!) :
    ∃ v, a ≤ v ∧ v ≤ b ∧ ∀ j, j < (encN a).length → x j = (encN v)[j]! := by
  obtain ⟨hab, hb, hsur, l1, l2, l3, hc⟩ := h
  by_cases h127 : b ≤ 127
  · rw [encN_1 a (by omega), encN_1 b h127] at hx
    have h0 := hx 0 (by simp)
    simp at h0
    refine ⟨x 0, by omega, by omega, ?_⟩
    intro j hj
    rw [encN_1 a (by omega)] at hj
    obtain rfl : j = 0 := by simp at hj; omega
    rw [encN_1 _ (by omega)]; simp
  obtain ⟨c1, c2, c3⟩ := hc.resolve_left h127
  by_cases hb2 : b ≤ 2047
  · rw [encN_2 a (by omega) (by omega), encN_2 b (by omega) hb2] at hx
    have h0 := hx 0 (by simp)
    have h1 := hx 1 (by simp)
    simp at h0 h1
    obtain ⟨p1, p2, p3⟩ := leaf_bwd2 a b (by omega) hab hb2 _ _ h0 h1
    refine ⟨_, p1, p2, ?_⟩
    intro j hj
    rw [encN_2 a (by omega) (by omega)] at hj
    rw [p3]
    simp at hj
    clear p1 p2 p3 h0 h1 c1 c2 c3 hx
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp
  by_cases hb3 : b ≤ 65535
  · rw [encN_3 a (by omega) (by omega), encN_3 b (by omega) hb3] at hx
    have h0 := hx 0 (by simp)
    have h1 := hx 1 (by simp)
    have h2 := hx 2 (by simp)
    simp at h0 h1 h2
    obtain ⟨p1, p2, p3⟩ := leaf_bwd3 a b (by omega) hab hb3 c1 c2 _ _ _ h0 h1 h2
    refine ⟨_, p1, p2, ?_⟩
    intro j hj
    rw [encN_3 a (by omega) (by omega)] at hj
    rw [p3]
    simp at hj
    clear p1 p2 p3 h0 h1 h2 c1 c2 c3 hx
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> simp
  · have ha4 : 65535 < a := by omega
    rw [encN_4 a ha4, encN_4 b (by omega)] at hx
    have h0 := hx 0 (by simp)
    have h1 := hx 1 (by simp)
    have h2 := hx 2 (by simp)
    have h3 := hx 3 (by simp)
    simp at h0 h1 h2 h3
    obtain ⟨p1, p2, p3⟩ := leaf_bwd4 a b ha4 hab hb c1 c2 c3 _ _ _ _ h0 h1 h2 h3
    refine ⟨_, p1, p2, ?_⟩
    intro j hj
    rw [encN_4 a ha4] at hj
    rw [p3]
    simp at hj
    clear p1 p2 p3 h0 h1 h2 h3 c1 c2 c3 hx
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> simp

theorem ba_ext (bb cc : ByteArray) (hs : bb.size = cc.size)
    (h : ∀ j, j < bb.size → bb[j]!.toNat = cc[j]!.toNat) : bb = cc := by
  apply ByteArray.ext
  apply Array.ext hs
  intro j h1 h2
  have h3 := h j h1
  rw [getElem!_pos bb j h1, getElem!_pos cc j (by rw [← hs]; exact h1)] at h3
  exact UInt8.toNat_inj.1 h3

/-- The language of a leaf: the byte strings its sequence accepts are the encodings of the scalar
values of the leaf range. -/
theorem leaf_lang (ρ : ScalarRange) (h : LeafN ρ.start.toNat ρ.end.toNat) (bb : ByteArray) :
    Accepts (seqOf ρ) bb ↔
      ∃ c : Char, ρ.start.toNat ≤ c.val.toNat ∧ c.val.toNat ≤ ρ.end.toNat ∧ bb = enc c := by
  obtain ⟨hl, hl2, hg⟩ := leaf_spans ρ h
  constructor
  · rintro ⟨hlen, hm⟩
    obtain ⟨-, hm2⟩ := (matches_iff _ _).1 hm
    obtain ⟨v, hv1, hv2, hv3⟩ := leaf_bwd _ _ h (fun j => bb[j]!.toNat) (fun j hj => by
      have h1 := hm2 j (by omega)
      have g := hg j (by omega)
      rw [UInt8.le_iff_toNat_le, UInt8.le_iff_toNat_le, g.1, g.2] at h1
      exact h1)
    have hsv : SV v := by
      have h' := h
      obtain ⟨hab, hb, hsur, -⟩ := h'
      unfold SV; omega
    have hf := (leaf_fwd _ _ v h hv1 hv2).1
    refine ⟨Char.ofNat v, by rw [ofNat_val v hsv]; exact hv1, by rw [ofNat_val v hsv]; exact hv2, ?_⟩
    apply ba_ext
    · rw [enc_size, ofNat_val v hsv]; omega
    · intro j hj
      rw [enc_get, ofNat_val v hsv]
      exact hv3 j (by omega)
  · rintro ⟨c, h1, h2, rfl⟩
    have hf := leaf_fwd _ _ c.val.toNat h h1 h2
    have hs := enc_size c
    refine ⟨by omega, (matches_iff _ _).2 ⟨by omega, ?_⟩⟩
    intro j hj
    have g := hg j hj
    have b := enc_get c j
    have hh := hf.2.2 j (by omega)
    rw [UInt8.le_iff_toNat_le, UInt8.le_iff_toNat_le, g.1, g.2, b]
    exact hh

/-- Both directions: the sequences of a range accept exactly the encodings of its scalar values. -/
theorem toArray_accepts_iff (lo hi : Char) (b : ByteArray) :
    (∃ s, s ∈ (Utf8Sequences.new lo hi).toArray.toList ∧ Accepts s b) ↔
      ∃ c : Char, lo ≤ c ∧ c ≤ hi ∧ b = enc c := by
  obtain ⟨ρs, hres, hleaf, hord, hbd, hcov⟩ := toArray_spec lo hi
  constructor
  · rintro ⟨s, hs, hacc⟩
    rw [hres] at hs
    simp only [List.mem_map] at hs
    obtain ⟨ρ, hρ, rfl⟩ := hs
    obtain ⟨c, h1, h2, rfl⟩ := (leaf_lang ρ (hleaf ρ hρ) b).1 hacc
    have i := hbd ρ hρ c.val.toNat ⟨h1, h2⟩
    exact ⟨c, (char_le_iff _ _).2 i.1, (char_le_iff _ _).2 i.2, rfl⟩
  · rintro ⟨c, h1, h2, rfl⟩
    obtain ⟨ρ, hρ, hin⟩ := hcov c.toNat (char_valid c) ((char_le_iff _ _).1 h1)
      ((char_le_iff _ _).1 h2)
    refine ⟨seqOf ρ, ?_, (leaf_lang ρ (hleaf ρ hρ) _).2 ⟨c, hin.1, hin.2, rfl⟩⟩
    rw [hres]
    simp only [List.mem_map]
    exact ⟨ρ, hρ, rfl⟩

/-- info: 'Leangrep.RegexSyntax.Utf8.toArray_accepts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms toArray_accepts_iff

/-- primary-spec (regex-syntax): the UTF-8 sequences of a range accept exactly the encodings of its scalar values, and
are in order: the union of `toArray_accepts_iff` and `toArray_ordered`. -/
theorem toArray_accepts_ordered (lo hi : Char) :
    (∀ b : ByteArray, (∃ s, s ∈ (Utf8Sequences.new lo hi).toArray.toList ∧ Accepts s b) ↔
      ∃ c : Char, lo ≤ c ∧ c ≤ hi ∧ b = enc c) ∧
    Ordered (Utf8Sequences.new lo hi).toArray :=
  ⟨toArray_accepts_iff lo hi, toArray_ordered lo hi⟩

/-- info: 'Leangrep.RegexSyntax.Utf8.toArray_accepts_ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms toArray_accepts_ordered

/-- The half `GrepRegex.nonMatchingBytes` needs: every byte of a member's encoding lies in a
range of a sequence, so removing all ranges removes every byte a match can hold. -/
theorem byte_covered (lo hi c : Char) (h1 : lo ≤ c) (h2 : c ≤ hi) (b : UInt8) (hb : b ∈ String.utf8EncodeChar c) :
    ∃ s, s ∈ (Utf8Sequences.new lo hi).toArray.toList ∧ ∃ r, r ∈ s.asSlice.toList ∧ r.start ≤ b ∧ b ≤ r.end := by
  obtain ⟨s, hs, hlen, hm⟩ := (toArray_accepts_iff lo hi (enc c)).2 ⟨c, h1, h2, rfl⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  have hsz : (enc c).size = (String.utf8EncodeChar c).length := by simp [enc, ByteArray.size]
  obtain ⟨-, hm2⟩ := (matches_iff _ _).1 hm
  have h3 := hm2 j (by omega)
  have e : (enc c)[j]! = (String.utf8EncodeChar c)[j] := by
    rw [getElem!_pos (enc c) j (by omega)]
    rfl
  rw [e] at h3
  refine ⟨s, hs, s.asSlice[j]!, ?_, h3⟩
  have : j < s.asSlice.toList.length := by
    have : s.asSlice.size = s.len := rfl
    simp; omega
  rw [getElem!_pos s.asSlice j (by simp [Utf8Sequence.len] at hlen ⊢; omega)]
  simp

/-- info: 'Leangrep.RegexSyntax.Utf8.byte_covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms byte_covered

/-! ### The sequences of a class (P13.44) -/

/-- The sequences `cUnicodeClass` feeds the forward compiler, in its order. -/
def classSequences (rs : Array ClassUnicodeRange) : Array Utf8Sequence :=
  rs.foldl (init := #[]) fun acc r => acc ++ (Utf8Sequences.new r.start r.end).toArray

/-- The `foldl` of `classSequences` as a list of the sequences of each range, in order. -/
theorem foldl_append_toList (l : List ClassUnicodeRange) (acc : Array Utf8Sequence) :
    l.foldl (fun acc r => acc ++ (Utf8Sequences.new r.start r.end).toArray) acc =
      acc ++ (l.flatMap fun r => (Utf8Sequences.new r.start r.end).toArray.toList).toArray := by
  induction l generalizing acc with
  | nil => simp
  | cons r tl ih =>
    rw [List.foldl_cons, ih, List.flatMap_cons]
    apply Array.ext'
    simp

/-- Sorted ranges: every range ends below the start of every later one. -/
theorem sortedU_lt (rs : Array ClassUnicodeRange) (h : SortedU rs) (i j : Nat) (hij : i < j)
    (hj : j < rs.size) : rs[i]!.end.toNat < rs[j]!.start.toNat := by
  obtain ⟨hv, hs⟩ := h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
  induction d with
  | zero => exact (char_lt_iff _ _).1 (hs i hj)
  | succ d ih =>
    show rs[i]!.end.toNat < rs[i + d + 1 + 1]!.start.toNat
    have h1 := ih (by omega) (by omega)
    have h2 := (char_lt_iff _ _).1 (hs (i + d + 1) (by omega))
    have h3 : rs[i + d + 1]!.start ≤ rs[i + d + 1]!.end := by
      have := hv rs[i + d + 1]! (by
        rw [getElem!_pos rs (i + d + 1) (by omega)]
        exact Array.getElem_mem_toList _)
      exact this
    have h4 := (char_le_iff _ _).1 h3
    omega

/-- Leaves of the ranges of a sorted list: the sequences of the ranges are those of leaves in order. -/
theorem classLeaves (l : List ClassUnicodeRange)
    (hl : l.Pairwise fun a b => a.end.toNat < b.start.toNat) :
    ∃ ρs : List ScalarRange,
      (l.flatMap fun r => (Utf8Sequences.new r.start r.end).toArray.toList) = ρs.map seqOf ∧
      (∀ ρ, ρ ∈ ρs → LeafN ρ.start.toNat ρ.end.toNat) ∧ ρs.Pairwise Before ∧
      (∀ ρ, ρ ∈ ρs → ∃ r, r ∈ l ∧ ∀ x, In ρ x → r.start.toNat ≤ x ∧ x ≤ r.end.toNat) := by
  induction l with
  | nil => exact ⟨[], by simp, by simp, by simp, by simp⟩
  | cons r tl ih =>
    obtain ⟨hr, hl'⟩ := List.pairwise_cons.1 hl
    obtain ⟨ρ2, e2, l2, o2, b2⟩ := ih hl'
    obtain ⟨ρ1, e1, l1, o1, b1, -⟩ := toArray_spec r.start r.end
    refine ⟨ρ1 ++ ρ2, ?_, ?_, ?_, ?_⟩
    · rw [List.flatMap_cons, e2, e1]
      simp
    · intro ρ hρ
      rcases List.mem_append.1 hρ with h | h
      · exact l1 ρ h
      · exact l2 ρ h
    · rw [List.pairwise_append]
      refine ⟨o1, o2, ?_⟩
      intro a ha b hb x y hx hy
      obtain ⟨r', hr', hb'⟩ := b2 b hb
      have h1 := (b1 a ha x hx).2
      have h2 := (hb' y hy).1
      have h3 := hr r' hr'
      omega
    · intro ρ hρ
      rcases List.mem_append.1 hρ with h | h
      · exact ⟨r, List.mem_cons_self, b1 ρ h⟩
      · obtain ⟨r', hr', hb'⟩ := b2 ρ h
        exact ⟨r', List.mem_cons_of_mem _ hr', hb'⟩

/-- Leaves of increasing ranges, in order, yield sequences that are a `Step` apart. -/
theorem ordered_of_leaves (ρs : List ScalarRange) (hleaf : ∀ ρ, ρ ∈ ρs → LeafN ρ.start.toNat ρ.end.toNat)
    (hord : ρs.Pairwise Before) : Ordered (ρs.map seqOf).toArray := by
  intro i hi'
  simp only [List.size_toArray, List.length_map] at hi'
  have h1 : i < ρs.length := by omega
  have e1 : (ρs.map seqOf).toArray[i]! = seqOf ρs[i] := by
    rw [getElem!_pos _ i (by simp; omega)]; simp
  have e2 : (ρs.map seqOf).toArray[i + 1]! = seqOf ρs[i + 1] := by
    rw [getElem!_pos _ (i + 1) (by simp; omega)]; simp
  rw [e1, e2]
  have hb := List.pairwise_iff_getElem.1 hord i (i + 1) h1 hi' (by omega)
  have l1 := hleaf ρs[i] (List.getElem_mem h1)
  have l2 := hleaf ρs[i + 1] (List.getElem_mem hi')
  exact step_of_leaves _ _ _ _ _ _ (leaf_spans _ l1) (leaf_spans _ l2) (leaf_shape _ l1)
    (leaf_shape _ l2) (hb _ _ ⟨l1.1, Nat.le_refl _⟩ ⟨Nat.le_refl _, l2.1⟩)
    (by have := l2.1; have := l2.2.1; omega)

/-- primary-spec (regex-syntax): the UTF-8 sequences of a sorted class are in order; what they accept is not stated
here.
Sorted and disjoint class ranges are enough (run: canonical, adjacent, and the results of
`negate` with the D7FF|E000 pair). Unsorted or overlapping ranges are not (3,320 of 6,000 fail). -/
theorem classSequences_ordered (rs : Array ClassUnicodeRange) (h : SortedU rs) : Ordered (classSequences rs) := by
  have hp : rs.toList.Pairwise fun a b => a.end.toNat < b.start.toNat := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have := sortedU_lt rs h i j hij (by simpa using hj)
    rw [getElem!_pos rs i (by simpa using hi), getElem!_pos rs j (by simpa using hj)] at this
    simpa using this
  obtain ⟨ρs, e, hleaf, hord, -⟩ := classLeaves rs.toList hp
  have : classSequences rs = (ρs.map seqOf).toArray := by
    unfold classSequences
    rw [← Array.foldl_toList, foldl_append_toList, e]
    simp
  rw [this]
  exact ordered_of_leaves ρs hleaf hord

/-- info: 'Leangrep.RegexSyntax.Utf8.classSequences_ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms classSequences_ordered

/-! ### P18.5a: `toArrayFast` is `toArray`

`toArrayFast.go` makes the steps of `next` one after the other on the range stack. Its tests are those
of `next` written out: `lengthBoundary` for the first loop (`find_lengthBoundary`), `contSplit` for
`splitContinuation` (`contSplit_eq`), and a leaf's sequence comes from `ScalarRange.encodeRange`, which
is `fromEncodedRange` of `encode` on every range (`encodeRange_eq`: where both ends are scalar values of
one encoded length, the bytes are core's `String.utf8EncodeCharFast`, which is `String.utf8EncodeChar`;
elsewhere the function is that expression). `go_fast_eq` follows the recursion of `toArrayFast.go`
(`toArrayFast.go.induct`): each of its seven cases is one of the equations of `next` above (`next_none`
to `next_leaf`), and `go_congr`, `go_some` or `go_none` carries it to `toArray.go`. The lemmas the port
keeps `private` for its termination proof (`split_of_cross`, `split_of_not_cross`, `find_lengthBoundary`,
`contSplit_eq`, `back_of_pos`) are proved here again under the same names. -/

section
open Utf8Sequences

/-- `r.split`, when its test holds. -/
theorem split_of_cross (r : ScalarRange) (h : (r.start < 0xE000 && r.end > 0xD7FF) = true) :
    r.split = some (⟨r.start, 0xD7FF⟩, ⟨0xE000, r.end⟩) := by
  simp [ScalarRange.split, h]

theorem split_of_not_cross (r : ScalarRange)
    (h : ¬ (r.start < 0xE000 && r.end > 0xD7FF) = true) : r.split = none := by
  simp [ScalarRange.split, h]

/-- `lengthBoundary` is the first loop of `next`. -/
theorem find_lengthBoundary (r : ScalarRange) :
    ((List.range' 1 (MAX_UTF8_BYTES - 1)).find? (fun i =>
      let max := maxScalarValue i
      r.start ≤ max && max < r.end)).map maxScalarValue = lengthBoundary r := by
  have hl : List.range' 1 (MAX_UTF8_BYTES - 1) = [1, 2, 3] := by decide
  rw [hl]
  unfold lengthBoundary
  simp only [List.find?_cons, List.find?_nil, maxScalarValue]
  split <;> rename_i h1
  · simp [h1, maxScalarValue]
  · split <;> rename_i h2
    · simp [h1, h2, maxScalarValue]
    · split <;> rename_i h3
      · simp [h1, h2, h3, maxScalarValue]
      · simp [h1, h2, h3]

/-- info: 'Leangrep.RegexSyntax.Utf8.find_lengthBoundary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms find_lengthBoundary

/-- `contSplit` is `splitContinuation`. -/
theorem contSplit_eq (r : ScalarRange) : contSplit r = Utf8Sequences.splitContinuation r := by
  have hf : Utf8Sequences.splitContinuation r =
      (List.range' 1 (MAX_UTF8_BYTES - 1)).findSome? fun i =>
        contRound r (((1 : UInt32) <<< (6 * i).toUInt32) - 1) := rfl
  have hl : List.range' 1 (MAX_UTF8_BYTES - 1) = [1, 2, 3] := by decide
  have m1 : ((1 : UInt32) <<< (6 * 1).toUInt32) - 1 = 0x3F := by decide
  have m2 : ((1 : UInt32) <<< (6 * 2).toUInt32) - 1 = 0xFFF := by decide
  have m3 : ((1 : UInt32) <<< (6 * 3).toUInt32) - 1 = 0x3FFFF := by decide
  rw [hf, hl]
  simp only [List.findSome?_cons, List.findSome?_nil, m1, m2, m3]
  unfold contSplit
  cases contRound r 0x3F <;> cases contRound r 0xFFF <;> cases contRound r 0x3FFFF <;> rfl

/-- info: 'Leangrep.RegexSyntax.Utf8.contSplit_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms contSplit_eq

/-- A scalar value read back from its `Char`. -/
theorem ofNat_val_eq (x : UInt32) (h : SV x.toNat) : (Char.ofNat x.toNat).val = x :=
  UInt32.toNat_inj.mp (ofNat_val x.toNat h)

/-- `encodeRange` is the expression `next` builds a leaf's sequence with, on every range. -/
theorem encodeRange_eq (r : ScalarRange) :
    r.encodeRange = Utf8Sequence.fromEncodedRange r.encode.1 r.encode.2 := by
  unfold ScalarRange.encodeRange
  dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have n1 := UInt32.lt_iff_toNat_lt.mp h1
    have n2 := UInt32.le_iff_toNat_le.mp h2
    have n3 := UInt32.lt_iff_toNat_lt.mp h3
    have n4 := UInt32.le_iff_toNat_le.mp h4
    simp only [UInt32.reduceToNat] at n1 n2 n3 n4
    have hs := ofNat_val_eq r.start (by unfold SV; omega)
    have he := ofNat_val_eq r.end (by unfold SV; omega)
    have c1 : ¬ r.start ≤ 0x7f := by rw [UInt32.le_iff_toNat_le]; simp only [UInt32.reduceToNat]; omega
    have c2 : ¬ r.end ≤ 0x7f := by rw [UInt32.le_iff_toNat_le]; simp only [UInt32.reduceToNat]; omega
    simp only [ScalarRange.encode, String.utf8EncodeChar_eq_utf8EncodeCharFast,
      String.utf8EncodeCharFast, hs, he, c1, c2, h2, h4, ↓reduceIte, Utf8Sequence.fromEncodedRange]
  · split
    · rename_i h
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
      have n1 := UInt32.lt_iff_toNat_lt.mp h1
      have n2 := UInt32.le_iff_toNat_le.mp h2
      have n3 := UInt32.lt_iff_toNat_lt.mp h3
      have n4 := UInt32.le_iff_toNat_le.mp h4
      have n5 : r.start.toNat < 0xD800 ∨ 0xDFFF < r.start.toNat := by
        rcases h5 with h | h
        · left; simpa only [UInt32.reduceToNat] using UInt32.lt_iff_toNat_lt.mp h
        · right; simpa only [UInt32.reduceToNat] using UInt32.lt_iff_toNat_lt.mp h
      have n6 : r.end.toNat < 0xD800 ∨ 0xDFFF < r.end.toNat := by
        rcases h6 with h | h
        · left; simpa only [UInt32.reduceToNat] using UInt32.lt_iff_toNat_lt.mp h
        · right; simpa only [UInt32.reduceToNat] using UInt32.lt_iff_toNat_lt.mp h
      simp only [UInt32.reduceToNat] at n1 n2 n3 n4
      have hs := ofNat_val_eq r.start (by unfold SV; omega)
      have he := ofNat_val_eq r.end (by unfold SV; omega)
      have c1 : ¬ r.start ≤ 0x7f := by rw [UInt32.le_iff_toNat_le]; simp only [UInt32.reduceToNat]; omega
      have c2 : ¬ r.end ≤ 0x7f := by rw [UInt32.le_iff_toNat_le]; simp only [UInt32.reduceToNat]; omega
      have c3 : ¬ r.start ≤ 0x7ff := by rw [UInt32.le_iff_toNat_le]; simp only [UInt32.reduceToNat]; omega
      have c4 : ¬ r.end ≤ 0x7ff := by rw [UInt32.le_iff_toNat_le]; simp only [UInt32.reduceToNat]; omega
      simp only [ScalarRange.encode, String.utf8EncodeChar_eq_utf8EncodeCharFast,
        String.utf8EncodeCharFast, hs, he, c1, c2, c3, c4, h2, h4, ↓reduceIte,
        Utf8Sequence.fromEncodedRange]
    · split
      · rename_i h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
        have n1 := UInt32.lt_iff_toNat_lt.mp h1
        have n2 := UInt32.le_iff_toNat_le.mp h2
        have n3 := UInt32.lt_iff_toNat_lt.mp h3
        have n4 := UInt32.le_iff_toNat_le.mp h4
        simp only [UInt32.reduceToNat] at n1 n2 n3 n4
        have hs := ofNat_val_eq r.start (by unfold SV; omega)
        have he := ofNat_val_eq r.end (by unfold SV; omega)
        have c1 : ¬ r.start ≤ 0x7f := by rw [UInt32.le_iff_toNat_le]; simp only [UInt32.reduceToNat]; omega
        have c2 : ¬ r.end ≤ 0x7f := by rw [UInt32.le_iff_toNat_le]; simp only [UInt32.reduceToNat]; omega
        have c3 : ¬ r.start ≤ 0x7ff := by rw [UInt32.le_iff_toNat_le]; simp only [UInt32.reduceToNat]; omega
        have c4 : ¬ r.end ≤ 0x7ff := by rw [UInt32.le_iff_toNat_le]; simp only [UInt32.reduceToNat]; omega
        have c5 : ¬ r.start ≤ 0xffff := by rw [UInt32.le_iff_toNat_le]; simp only [UInt32.reduceToNat]; omega
        have c6 : ¬ r.end ≤ 0xffff := by rw [UInt32.le_iff_toNat_le]; simp only [UInt32.reduceToNat]; omega
        simp only [ScalarRange.encode, String.utf8EncodeChar_eq_utf8EncodeCharFast,
          String.utf8EncodeCharFast, hs, he, c1, c2, c3, c4, c5, c6, ↓reduceIte,
          Utf8Sequence.fromEncodedRange]
      · rfl

/-- info: 'Leangrep.RegexSyntax.Utf8.encodeRange_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms encodeRange_eq

/-- `toArray.go` reads its iterator through `next` only. -/
theorem go_congr (it it2 : Utf8Sequences) (acc : Array Utf8Sequence) (h : it.next = it2.next) :
    toArray.go it acc = toArray.go it2 acc := by
  cases hn : it2.next with
  | none => rw [go_none it acc (h.trans hn), go_none it2 acc hn]
  | some p =>
    obtain ⟨s, it'⟩ := p
    rw [go_some it acc s it' (h.trans hn), go_some it2 acc s it' hn]

theorem back_of_pos (st : Array ScalarRange) (h : 0 < st.size) :
    st.back? = some st[st.size - 1] := by
  simp [Array.back?]

/-- The loop of `toArrayFast` is the loop of `toArray`, on every stack and from every start. -/
theorem go_fast_eq (st : Array ScalarRange) (acc : Array Utf8Sequence) :
    toArrayFast.go st acc = toArray.go ⟨st⟩ acc := by
  induction st, acc using toArrayFast.go.induct with
  | case1 st acc h r hs ih =>
    have hb := back_of_pos st h
    simp only [r] at hs ih
    rw [toArrayFast.go]
    simp only [h, hs, ↓reduceDIte]
    rw [ih]
    exact (go_congr _ _ acc (next_split ⟨st⟩ _ hb _ _ (split_of_cross _ hs))).symm
  | case2 st acc h r hs hv ih =>
    have hb := back_of_pos st h
    simp only [r] at hs hv
    rw [toArrayFast.go]
    simp only [h, hs, hv, ↓reduceDIte, Bool.false_eq_true]
    rw [ih]
    exact (go_congr _ _ acc (next_skip ⟨st⟩ _ hb (split_of_not_cross _ hs) hv)).symm
  | case3 st acc h r hs hv max hl ih =>
    have hb := back_of_pos st h
    simp only [r] at hs hv hl ih
    have hf := find_lengthBoundary st[st.size - 1]
    rw [hl] at hf
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp hf
    rw [toArrayFast.go]
    simp only [h, hs, hv, ↓reduceDIte, Bool.false_eq_true, Bool.true_eq_false]
    split
    · rename_i max' hl'
      rw [hl] at hl'; cases hl'
      rw [ih]
      exact (go_congr _ _ acc (next_length ⟨st⟩ _ hb (split_of_not_cross _ hs) hv i hi)).symm
    · rename_i hl'; rw [hl] at hl'; cases hl'
  | case4 st acc h r hs hv hl ha ih =>
    have hb := back_of_pos st h
    simp only [r] at hs hv hl ha ih
    have hf := find_lengthBoundary st[st.size - 1]
    rw [hl] at hf
    have hfind := Option.map_eq_none_iff.mp hf
    have hv' : st[st.size - 1].start.toNat ≤ st[st.size - 1].end.toNat :=
      (isValid_iff _).mp (by simpa using hv)
    have ha' : st[st.size - 1].end.toNat ≤ 127 := by
      simpa only [UInt32.reduceToNat] using UInt32.le_iff_toNat_le.mp ha
    rw [toArrayFast.go]
    simp only [h, hs, hv, ↓reduceDIte, Bool.false_eq_true, Bool.true_eq_false]
    split
    · rename_i max' hl'; rw [hl] at hl'; cases hl'
    · simp only [ha, ↓reduceIte]
      rw [ih]
      exact (go_some ⟨st⟩ acc _ _ (next_ascii ⟨st⟩ _ hb (split_of_not_cross _ hs) hv hfind _
        (asAscii_some _ hv' ha'))).symm
  | case5 st acc h r hs hv hl ha pushed narrowed hc ih =>
    have hb := back_of_pos st h
    simp only [r] at hs hv hl ha hc ih
    have hf := find_lengthBoundary st[st.size - 1]
    rw [hl] at hf
    have hfind := Option.map_eq_none_iff.mp hf
    have ha' : 127 < st[st.size - 1].end.toNat := by
      have : ¬ st[st.size - 1].end.toNat ≤ (127 : UInt32).toNat := fun c =>
        ha (UInt32.le_iff_toNat_le.mpr c)
      simp only [UInt32.reduceToNat] at this
      omega
    rw [toArrayFast.go]
    simp only [h, hs, hv, ↓reduceDIte, Bool.false_eq_true, Bool.true_eq_false]
    split
    · rename_i max' hl'; rw [hl] at hl'; cases hl'
    · simp only [ha, ↓reduceIte]
      split
      · rename_i p n hc'
        rw [hc] at hc'; cases hc'
        rw [ih]
        exact (go_congr _ _ acc (next_cont ⟨st⟩ _ hb (split_of_not_cross _ hs) hv hfind
          (asAscii_none _ ha') pushed narrowed (by rw [← contSplit_eq]; exact hc))).symm
      · rename_i hc'; rw [hc] at hc'; cases hc'
  | case6 st acc h r hs hv hl ha hc ih =>
    have hb := back_of_pos st h
    simp only [r] at hs hv hl ha hc ih
    have hf := find_lengthBoundary st[st.size - 1]
    rw [hl] at hf
    have hfind := Option.map_eq_none_iff.mp hf
    have ha' : 127 < st[st.size - 1].end.toNat := by
      have : ¬ st[st.size - 1].end.toNat ≤ (127 : UInt32).toNat := fun c =>
        ha (UInt32.le_iff_toNat_le.mpr c)
      simp only [UInt32.reduceToNat] at this
      omega
    rw [toArrayFast.go]
    simp only [h, hs, hv, ↓reduceDIte, Bool.false_eq_true, Bool.true_eq_false]
    split
    · rename_i max' hl'; rw [hl] at hl'; cases hl'
    · simp only [ha, ↓reduceIte]
      split
      · rename_i p n hc'; rw [hc] at hc'; cases hc'
      · rw [ih, encodeRange_eq]
        exact (go_some ⟨st⟩ acc _ _ (next_leaf ⟨st⟩ _ hb (split_of_not_cross _ hs) hv hfind
          (asAscii_none _ ha') (by rw [← contSplit_eq]; exact hc))).symm
  | case7 st acc h =>
    rw [toArrayFast.go]
    simp only [h, ↓reduceDIte]
    have hb : st.back? = none := by
      have : st.size = 0 := by omega
      simp [Array.back?, this]
    exact (go_none ⟨st⟩ acc (next_none ⟨st⟩ hb)).symm

/-- `toArrayFast` returns the array `toArray` returns, for every iterator. -/
theorem toArrayFast_eq (it : Utf8Sequences) : it.toArrayFast = it.toArray :=
  go_fast_eq it.rangeStack #[]

/-- info: 'Leangrep.RegexSyntax.Utf8.toArrayFast_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms toArrayFast_eq
end

end Leangrep.RegexSyntax.Utf8
