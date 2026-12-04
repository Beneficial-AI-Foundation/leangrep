import PROOF.LeangrepProofs.RegexSyntax.Hir
import PROOF.LeangrepProofs.RegexSyntax.Utf8
import CODE.Leangrep.GrepRegex.NonMatching

/-!
# Proofs about `Leangrep/GrepRegex/NonMatching.lean` (PLAN.md P20.5)

The Rust file is `grep-regex/src/non_matching.rs`. `nonMatchingBytes_spec` (A3): no match of a
well-formed HIR contains a byte of `nonMatchingBytes h`.

`Matcher.ByteSet` is four words (`Leangrep/Matcher.lean`), not the `Util.Alphabet.ByteSet` of
`LeangrepProofs/RegexAutomata/Util/Alphabet.lean`, so that module's lemmas do not apply. Here
`contains_remove_mono` and `contains_remove_self` (one `remove` never sets a bit and clears its own), by
`get_modify` (the word `Array.modify` writes) and `w_mono` and `w_self` (the word facts), give
`removeAll_mono` and `removeAll_hit` (`removeAll` is a `foldl` of `remove` over the bytes of its range,
`removeAll_eq`) through `foldl_mono` and `foldl_hit`. `rmb_mono` says `removeMatchingBytes` only shrinks
a set (by induction on `WF`); `rmb_spec` says it removes each byte of a match (by induction on `WF`;
`rep_spec` and `seq_spec` walk a repetition's copies and a concatenation's members through
`rep_succ_iff` and `seq_cons_iff`). A literal's bytes are the bytes the haystack holds there
(`bytesAt_get`; `bytearray_foldl_eq` turns the port's `ByteArray.foldl` into a list fold). A Unicode
class's byte lies in a range of a sequence of `Utf8Sequences.new` (`Utf8.byte_covered`, P13.43), which
`removeMatchingBytes` reads with `toArrayFast` (`Utf8.toArrayFast_eq`, P18.5a). A look-around has
`e = s`, so no byte.
-/

namespace Leangrep.GrepRegex
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir
open Leangrep.RegexAutomata.Util.Look (LookMatcher)
open Leangrep.Matcher (ByteSet)

theorem bytesAt_get {hay : ByteArray} {s : Nat} {w : List UInt8} (hb : BytesAt hay s w) (k : Nat)
    (hk : k < w.length) : hay[s + k]! = w[k] := by
  unfold BytesAt at hb
  have hlen : k < ((hay.data.toList.drop s).take w.length).length := by rw [hb]; exact hk
  have hl : hay.data.toList.length = hay.size := by rw [Array.length_toList]; rfl
  have h1 : s + k < hay.data.toList.length := by simp [hl] at hlen; omega
  have h2 := List.getElem_of_eq hb hlen
  rw [List.getElem_take, List.getElem_drop] at h2
  rw [← h2]
  have h3 : s + k < hay.size := by rw [Array.length_toList] at h1; exact h1
  rw [getElem!_pos hay (s + k) h3]
  simp
  rfl

theorem loop_eq {β : Type} (f : β → UInt8 → β) (as : ByteArray) (stop : Nat) (h : stop ≤ as.size) :
    ∀ (i j : Nat) (b : β), (ByteArray.foldlM.loop (m := Id) (fun x1 x2 => pure (f x1 x2)) as stop h i j b)
      = (((as.data.toList.take stop).drop j).take i).foldl f b := by
  intro i
  induction i with
  | zero => intro j b; rw [ByteArray.foldlM.loop.eq_1]; split <;> simp <;> rfl
  | succ i ih =>
    intro j b
    rw [ByteArray.foldlM.loop.eq_1]
    split
    · rename_i hlt
      refine (ih (j + 1) (f b as[j])).trans ?_
      have hj : j < (as.data.toList.take stop).length := by simp; omega
      rw [List.drop_eq_getElem_cons hj, List.take_succ_cons, List.foldl_cons]
      simp
      rfl
    · rename_i hlt
      have : (as.data.toList.take stop).length ≤ j := by simp; omega
      simp [List.drop_eq_nil_of_le this]
      rfl

theorem bytearray_foldl_eq {β : Type} (f : β → UInt8 → β) (init : β) (as : ByteArray) :
    as.foldl f init = as.data.toList.foldl f init := by
  simp only [ByteArray.foldl, ByteArray.foldlM]
  simp only [Nat.le_refl, ↓reduceDIte, Id.run]
  rw [loop_eq]
  have hl : as.data.toList.length = as.size := by rw [Array.length_toList]; rfl
  rw [Nat.sub_zero, List.drop_zero, List.take_of_length_le (l := as.data.toList) (by omega)]
  rw [List.take_of_length_le (l := as.data.toList) (by omega)]

theorem w_mono (w m mb : UInt64) (h : w &&& mb = 0) : (w &&& ~~~m) &&& mb = 0 := by
  rw [UInt64.and_assoc, UInt64.and_comm (~~~m), ← UInt64.and_assoc, h]
  simp

theorem w_self (w m : UInt64) : (w &&& ~~~m) &&& m = 0 := by
  apply UInt64.toBitVec_inj.1
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_not, UInt64.toBitVec_zero]
  rw [BitVec.and_assoc, BitVec.and_comm (~~~m.toBitVec), BitVec.and_not_self]
  simp

theorem get_modify (a : Array UInt64) (i : Nat) (m : UInt64) (k : Nat) :
    (a.modify i (fun x => x &&& ~~~m))[k]! = if i = k then a[k]! &&& ~~~m else a[k]! := by
  by_cases hk : k < a.size
  · have hk' : k < (a.modify i (fun x => x &&& ~~~m)).size := by simpa using hk
    rw [getElem!_pos _ k hk', getElem!_pos _ k hk, Array.getElem_modify]
  · have hk' : ¬ k < (a.modify i (fun x => x &&& ~~~m)).size := by simpa using hk
    rw [getElem!_neg _ k hk', getElem!_neg _ k hk]
    split
    · exact (UInt64.zero_and).symm
    · rfl

theorem contains_remove_mono (s : ByteSet) (x b : UInt8) (h : s.contains b = false) :
    (s.remove x).contains b = false := by
  unfold ByteSet.contains ByteSet.remove at *
  rw [get_modify]
  split
  · simp only [bne_eq_false_iff_eq] at *
    exact w_mono _ _ _ h
  · exact h

theorem contains_remove_self (s : ByteSet) (x : UInt8) : (s.remove x).contains x = false := by
  unfold ByteSet.contains ByteSet.remove
  simp [get_modify, w_self]

theorem foldl_mono {α : Type} (f : ByteSet → α → ByteSet) (b : UInt8) :
    ∀ (L : List α), (∀ x ∈ L, ∀ s, s.contains b = false → (f s x).contains b = false) →
      ∀ s, s.contains b = false → (L.foldl f s).contains b = false
  | [], _, _, hs => hs
  | x :: L, hf, s, hs =>
    foldl_mono f b L (fun y hy => hf y (List.mem_cons_of_mem _ hy)) _
      (hf x (List.mem_cons_self ..) s hs)

theorem foldl_hit {α : Type} (f : ByteSet → α → ByteSet) (b : UInt8) :
    ∀ (L : List α) (a : α), a ∈ L → (∀ x ∈ L, ∀ s, s.contains b = false → (f s x).contains b = false) →
      (∀ s, (f s a).contains b = false) → ∀ s, (L.foldl f s).contains b = false
  | [], a, ha, _, _, _ => by cases ha
  | x :: L, a, ha, hf, hh, s => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact foldl_mono f b L (fun y hy => hf y (List.mem_cons_of_mem _ hy)) _ (hh s)
    · exact foldl_hit f b L a ha (fun y hy => hf y (List.mem_cons_of_mem _ hy)) hh _

theorem removeAll_eq (s : ByteSet) (a e : UInt8) : s.removeAll a e =
    ((List.range' a.toNat (e.toNat + 1 - a.toNat)).map (·.toUInt8)).foldl ByteSet.remove s := rfl

theorem removeAll_mono (s : ByteSet) (a e b : UInt8) (h : s.contains b = false) :
    (s.removeAll a e).contains b = false := by
  rw [removeAll_eq]
  exact foldl_mono _ b _ (fun x _ s hs => contains_remove_mono s x b hs) s h

theorem removeAll_hit (s : ByteSet) (a e b : UInt8) (h1 : a ≤ b) (h2 : b ≤ e) :
    (s.removeAll a e).contains b = false := by
  rw [removeAll_eq]
  refine foldl_hit _ b _ b ?_ (fun x _ s hs => contains_remove_mono s x b hs) (fun s => contains_remove_self s b) s
  rw [List.mem_map]
  refine ⟨b.toNat, ?_, by simp⟩
  rw [List.mem_range'_1]
  rw [UInt8.le_iff_toNat_le] at h1 h2
  omega

theorem rmb_repetition (rep : Repetition) (p : Properties) (set : ByteSet) :
    removeMatchingBytes ⟨.repetition rep, p⟩ set = removeMatchingBytes rep.sub set := by
  cases rep; rw [removeMatchingBytes.eq_def]

theorem rmb_capture (cap : Capture) (p : Properties) (set : ByteSet) :
    removeMatchingBytes ⟨.capture cap, p⟩ set = removeMatchingBytes cap.sub set := by
  cases cap; rw [removeMatchingBytes.eq_def]

theorem rmb_concat (xs : Array Hir) (p : Properties) (set : ByteSet) :
    removeMatchingBytes ⟨.concat xs, p⟩ set = xs.foldl (fun set x => removeMatchingBytes x set) set := by
  rw [removeMatchingBytes.eq_def]

theorem rmb_alternation (xs : Array Hir) (p : Properties) (set : ByteSet) :
    removeMatchingBytes ⟨.alternation xs, p⟩ set = xs.foldl (fun set x => removeMatchingBytes x set) set := by
  rw [removeMatchingBytes.eq_def]

theorem rmb_literal (lit : Literal) (p : Properties) (set : ByteSet) :
    removeMatchingBytes ⟨.literal lit, p⟩ set = lit.bytes.foldl (·.remove ·) set := by
  rw [removeMatchingBytes.eq_def]

theorem rmb_classBytes (cls : ClassBytes) (p : Properties) (set : ByteSet) :
    removeMatchingBytes ⟨.class (.bytes cls), p⟩ set =
      cls.ranges.foldl (fun set r => set.removeAll r.start r.end) set := by
  rw [removeMatchingBytes.eq_def]

theorem rmb_classUnicode (cls : ClassUnicode) (p : Properties) (set : ByteSet) :
    removeMatchingBytes ⟨.class (.unicode cls), p⟩ set =
      cls.ranges.foldl (init := set) fun set range =>
        (Utf8.Utf8Sequences.new range.start range.end).toArrayFast.foldl (init := set) fun set seq =>
          seq.asSlice.foldl (fun set br => set.removeAll br.start br.end) set := by
  rw [removeMatchingBytes.eq_def]

theorem foldl_arr_mono (b : UInt8) {α : Type} (f : ByteSet → α → ByteSet) (xs : Array α)
    (hf : ∀ x ∈ xs.toList, ∀ s, s.contains b = false → (f s x).contains b = false)
    (s : ByteSet) (hs : s.contains b = false) : (xs.foldl f s).contains b = false := by
  rw [← Array.foldl_toList]
  exact foldl_mono f b _ hf s hs

theorem bytes_foldl_mono (b : UInt8) (bs : ByteArray) (s : ByteSet) (hs : s.contains b = false) :
    (bs.foldl (·.remove ·) s).contains b = false := by
  rw [bytearray_foldl_eq]
  exact foldl_mono _ b _ (fun x _ s hs => contains_remove_mono s x b hs) s hs

theorem rmb_mono (b : UInt8) (h : Hir) (hwf : h.WF) :
    ∀ set : ByteSet, set.contains b = false → (removeMatchingBytes h set).contains b = false := by
  induction hwf with
  | empty => intro set hs; rw [removeMatchingBytes.eq_def]; exact hs
  | literal lit =>
    intro set hs; rw [removeMatchingBytes.eq_def]; exact bytes_foldl_mono b _ set hs
  | classBytes cls _ =>
    intro set hs; rw [removeMatchingBytes.eq_def]
    exact foldl_arr_mono b _ _ (fun r _ s hs => removeAll_mono s _ _ b hs) set hs
  | classUnicode cls _ =>
    intro set hs; rw [removeMatchingBytes.eq_def]
    refine foldl_arr_mono b _ _ (fun r _ s hs => ?_) set hs
    refine foldl_arr_mono b _ _ (fun q _ s hs => ?_) s hs
    exact foldl_arr_mono b _ _ (fun r _ s hs => removeAll_mono s _ _ b hs) s hs
  | look l =>
    intro set hs; rw [removeMatchingBytes.eq_def]
    cases l <;> first
      | exact hs
      | exact contains_remove_mono _ _ _ hs
      | exact contains_remove_mono _ _ _ (contains_remove_mono _ _ _ hs)
  | repetition rep _ _ ih => intro set hs; rw [rmb_repetition]; exact ih set hs
  | capture cap _ ih => intro set hs; rw [rmb_capture]; exact ih set hs
  | concat subs _ ih =>
    intro set hs; rw [removeMatchingBytes.eq_def]
    exact foldl_arr_mono b _ _ (fun x hx s hs => ih x hx s hs) set hs
  | alternation subs _ ih =>
    intro set hs; rw [removeMatchingBytes.eq_def]
    exact foldl_arr_mono b _ _ (fun x hx s hs => ih x hx s hs) set hs

theorem foldl_arr_hit (b : UInt8) {α : Type} (f : ByteSet → α → ByteSet) (xs : Array α) (a : α)
    (ha : a ∈ xs.toList)
    (hf : ∀ x ∈ xs.toList, ∀ s, s.contains b = false → (f s x).contains b = false)
    (hh : ∀ s, (f s a).contains b = false) (s : ByteSet) : (xs.foldl f s).contains b = false := by
  rw [← Array.foldl_toList]
  exact foldl_hit f b _ a ha hf hh s

/-- The bytes a repetition's copies cover are covered by one copy's. -/
theorem rep_spec {lm : LookMatcher} {hay : ByteArray} {hs : Nat} (x : Hir)
    (hx : ∀ s e, Matches lm hay hs x s e → ∀ (set : ByteSet) j, s ≤ j → j < e →
      (removeMatchingBytes x set).contains hay[j]! = false) :
    ∀ n s e, MatchesRep lm hay hs x n s e → ∀ (set : ByteSet) j, s ≤ j → j < e →
      (removeMatchingBytes x set).contains hay[j]! = false := by
  intro n
  induction n with
  | zero =>
    intro s e h set j h1 h2
    rw [rep_zero_iff] at h
    omega
  | succ n ih =>
    intro s e h set j h1 h2
    obtain ⟨m, hm1, hm2⟩ := rep_succ_iff.1 h
    by_cases hjm : j < m
    · exact hx s m hm1 set j h1 hjm
    · exact ih m e hm2 set j (by omega) h2

theorem seq_spec {lm : LookMatcher} {hay : ByteArray} {hs : Nat} :
    ∀ (L : List Hir), (∀ x ∈ L, x.WF ∧ ∀ s e, Matches lm hay hs x s e → ∀ (set : ByteSet) j, s ≤ j → j < e →
      (removeMatchingBytes x set).contains hay[j]! = false) →
    ∀ s e, MatchesSeq lm hay hs L s e → ∀ (set : ByteSet) j, s ≤ j → j < e →
      (L.foldl (fun set x => removeMatchingBytes x set) set).contains hay[j]! = false
  | [], _, s, e, h, set, j, h1, h2 => by
    rw [seq_nil_iff] at h
    omega
  | x :: L, hL, s, e, h, set, j, h1, h2 => by
    obtain ⟨m, hm1, hm2⟩ := seq_cons_iff.1 h
    rw [List.foldl_cons]
    by_cases hjm : j < m
    · exact foldl_mono _ _ L (fun y hy s hs => rmb_mono _ y (hL y (List.mem_cons_of_mem _ hy)).1 s hs) _
        ((hL x (List.mem_cons_self ..)).2 s m hm1 set j h1 hjm)
    · exact seq_spec L (fun y hy => hL y (List.mem_cons_of_mem _ hy)) m e hm2 _ j (by omega) h2

theorem spec_literal (lit : Literal) (p : Properties) (lm : LookMatcher) (hay : ByteArray) (hs s e : Nat)
    (hm : Matches lm hay hs ⟨.literal lit, p⟩ s e) (set : ByteSet) (j : Nat) (h1 : s ≤ j) (h2 : j < e) :
    (removeMatchingBytes ⟨.literal lit, p⟩ set).contains hay[j]! = false := by
  obtain ⟨hb, rfl⟩ := matches_literal_iff.1 hm
  obtain ⟨k, rfl⟩ : ∃ k, j = s + k := ⟨j - s, by omega⟩
  have hk : k < lit.bytes.data.toList.length := by rw [Array.length_toList]; show k < lit.bytes.size; omega
  rw [bytesAt_get hb k hk, rmb_literal, bytearray_foldl_eq]
  exact foldl_hit _ _ _ _ (List.getElem_mem hk) (fun x _ s hs => contains_remove_mono s x _ hs)
    (fun s => contains_remove_self s _) set

theorem spec_classBytes (cls : ClassBytes) (p : Properties) (lm : LookMatcher) (hay : ByteArray) (hs s e : Nat)
    (hm : Matches lm hay hs ⟨.class (.bytes cls), p⟩ s e) (set : ByteSet) (j : Nat) (h1 : s ≤ j) (h2 : j < e) :
    (removeMatchingBytes ⟨.class (.bytes cls), p⟩ set).contains hay[j]! = false := by
  obtain ⟨b, hb, ⟨r, hr, hr1, hr2⟩, rfl⟩ := matches_classBytes_iff.1 hm
  obtain rfl : j = s + 0 := by omega
  have hg := bytesAt_get hb 0 (by simp)
  rw [Nat.add_zero] at hg
  simp only [List.getElem_cons_zero] at hg
  rw [hg, rmb_classBytes]
  exact foldl_arr_hit (α := ClassBytesRange) b (fun set r => set.removeAll r.start r.end) cls.ranges r hr
    (fun r' _ s' hs' => removeAll_mono s' r'.start r'.end b hs')
    (fun s' => removeAll_hit s' r.start r.end b hr1 hr2) set

theorem spec_classUnicode (cls : ClassUnicode) (p : Properties) (lm : LookMatcher) (hay : ByteArray)
    (hs s e : Nat) (hm : Matches lm hay hs ⟨.class (.unicode cls), p⟩ s e) (set : ByteSet) (j : Nat)
    (h1 : s ≤ j) (h2 : j < e) :
    (removeMatchingBytes ⟨.class (.unicode cls), p⟩ set).contains hay[j]! = false := by
  obtain ⟨c, hb, ⟨r, hr, hr1, hr2⟩, rfl⟩ := matches_classUnicode_iff.1 hm
  obtain ⟨k, rfl⟩ : ∃ k, j = s + k := ⟨j - s, by omega⟩
  have hk : k < (String.utf8EncodeChar c).length := by omega
  rw [bytesAt_get hb k hk]
  obtain ⟨sq, hsq, rg, hrg, hg1, hg2⟩ := Utf8.byte_covered r.start r.end c hr1 hr2 _ (List.getElem_mem hk)
  generalize (String.utf8EncodeChar c)[k] = bb at hg1 hg2 ⊢
  rw [rmb_classUnicode]
  refine foldl_arr_hit (α := ClassUnicodeRange) bb _ cls.ranges r hr ?_ ?_ set
  · intro r' _ s' hs'
    refine foldl_arr_mono _ _ _ ?_ s' hs'
    intro q _ s'' hs''
    exact foldl_arr_mono _ _ _ (fun r'' _ s3 hs3 => removeAll_mono s3 _ _ _ hs3) s'' hs''
  · intro s'
    show (Array.foldl _ s' (Utf8.Utf8Sequences.new r.start r.end).toArrayFast).contains _ = false
    rw [Utf8.toArrayFast_eq]
    refine foldl_arr_hit _ _ _ sq hsq ?_ ?_ s'
    · intro q _ s'' hs''
      exact foldl_arr_mono _ _ _ (fun r'' _ s3 hs3 => removeAll_mono s3 _ _ _ hs3) s'' hs''
    · intro s''
      exact foldl_arr_hit (α := Utf8.Utf8Range) bb (fun set br => set.removeAll br.start br.end) sq.asSlice rg hrg
        (fun r'' _ s3 hs3 => removeAll_mono s3 r''.start r''.end bb hs3)
        (fun s3 => removeAll_hit s3 rg.start rg.end bb hg1 hg2) s''

theorem rmb_spec (h : Hir) (hwf : h.WF) :
    ∀ (lm : LookMatcher) (hay : ByteArray) (hs s e : Nat), Matches lm hay hs h s e →
      ∀ (set : ByteSet) j, s ≤ j → j < e → (removeMatchingBytes h set).contains hay[j]! = false := by
  induction hwf with
  | empty =>
    intro lm hay hs s e hm set j h1 h2
    rw [matches_empty_iff] at hm
    omega
  | literal lit => exact fun lm hay hs s e hm set j h1 h2 => spec_literal lit _ lm hay hs s e hm set j h1 h2
  | classBytes cls _ => exact fun lm hay hs s e hm set j h1 h2 => spec_classBytes cls _ lm hay hs s e hm set j h1 h2
  | classUnicode cls _ =>
    exact fun lm hay hs s e hm set j h1 h2 => spec_classUnicode cls _ lm hay hs s e hm set j h1 h2
  | look l =>
    intro lm hay hs s e hm set j h1 h2
    obtain ⟨_, rfl⟩ := matches_look_iff.1 hm
    omega
  | repetition rep _ _ ih =>
    intro lm hay hs s e hm set j h1 h2
    obtain ⟨n, _, _, hr⟩ := matches_repetition_iff.1 hm
    rw [rmb_repetition]
    exact rep_spec rep.sub (fun s e hm set j h1 h2 => ih lm hay hs s e hm set j h1 h2) n s e hr set j h1 h2
  | capture cap _ ih =>
    intro lm hay hs s e hm set j h1 h2
    rw [rmb_capture]
    exact ih lm hay hs s e (matches_capture_iff.1 hm) set j h1 h2
  | concat subs hsubs ih =>
    intro lm hay hs s e hm set j h1 h2
    rw [rmb_concat, ← Array.foldl_toList]
    exact seq_spec subs.toList (fun x hx => ⟨hsubs x hx, fun s e hm set j h1 h2 =>
      ih x hx lm hay hs s e hm set j h1 h2⟩) s e (matches_concat_iff.1 hm) set j h1 h2
  | alternation subs hsubs ih =>
    intro lm hay hs s e hm set j h1 h2
    obtain ⟨x, hx, hxm⟩ := matches_alternation_iff.1 hm
    rw [rmb_alternation]
    exact foldl_arr_hit _ _ _ x hx (fun y hy s hs => rmb_mono _ y (hsubs y hy) s hs)
      (fun s' => ih x hx lm hay hs s e hxm s' j h1 h2) set

/-- primary-spec (A3): no match of an HIR contains a byte of `nonMatchingBytes`. -/
theorem nonMatchingBytes_spec (h : Hir) (hwf : h.WF) (lm : LookMatcher) (hay : ByteArray) (hs s e : Nat)
    (hm : Matches lm hay hs h s e) (j : Nat) (hj1 : s ≤ j) (hj2 : j < e) :
    (nonMatchingBytes h).contains hay[j]! = false := by
  exact rmb_spec h hwf lm hay hs s e hm ByteSet.full j hj1 hj2

/-- info: 'Leangrep.GrepRegex.nonMatchingBytes_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nonMatchingBytes_spec

end Leangrep.GrepRegex
