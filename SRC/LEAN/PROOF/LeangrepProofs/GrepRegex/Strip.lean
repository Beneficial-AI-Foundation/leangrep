import PROOF.LeangrepProofs.RegexSyntax.Hir
import PROOF.LeangrepProofs.RegexSyntax.Hir.Interval
import PROOF.LeangrepProofs.RegexSyntax.Utf8
import PROOF.LeangrepProofs.GrepRegex.NonMatching
import CODE.Leangrep.GrepRegex.Strip

/-!
# Proofs about `Leangrep/GrepRegex/Strip.lean` (PLAN.md P20.8)

The Rust file is `grep-regex/src/strip.rs`. `stripFromMatchAscii_spec` (A3): a successful strip of a
well-formed HIR is well formed and matches what the HIR matches, less the matches that contain the byte.

The port's equation is unfolded once per constructor (`strip_empty` to `strip_alternation`; `strip_lt`: a
byte of 128 or more is an error). `strip_aux` is the induction on `WF`, one case per constructor, through the
smart constructors' theorems (P20.7). `Avoid hay byte s e` says the byte does not occur in `hay[s:e]`; it splits
at a point between (`avoid_split`). A repetition's copies (`rep_strip`), a concatenation's members (`seq_strip`)
and an alternation's alternates (`alt_strip`) carry it, the lists related by `F2` (`mapM_ok`: a successful
`mapM` in `Except` relates each member to its result). A class loses the byte's range by `difference`
(`memB_difference`, `memU_difference`, P13.38; `canonB_new`, `canonU_new` for the one-range class, P13.33):
`has_diffB` and `has_diffU` give the members. For a Unicode class `enc_avoid` says a match avoids the ASCII
byte exactly when its scalar is not the byte's: an ASCII scalar is one byte (`enc_ascii`), a larger one has all
its bytes at least `0x80` (`enc_big`, from `encN`).
-/

namespace Leangrep.GrepRegex
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir
open Leangrep.RegexAutomata.Util.Look (LookMatcher)

/-! ### The port's equation, one constructor at a time -/

theorem ge128 {byte : UInt8} (hb : byte.toNat < 128) : ¬ byte ≥ 128 := by
  have : (128 : UInt8).toNat = 128 := rfl
  simp only [ge_iff_le, UInt8.le_iff_toNat_le, this]; omega

theorem strip_lt (h h' : Hir) (byte : UInt8) (hok : stripFromMatchAscii h byte = .ok h') : byte.toNat < 128 := by
  rw [stripFromMatchAscii] at hok
  by_cases hc : byte.toNat < 128
  · exact hc
  · have : byte ≥ 128 := by
      have : (128 : UInt8).toNat = 128 := rfl
      simp only [ge_iff_le, UInt8.le_iff_toNat_le, this]; omega
    simp only [this, ↓reduceIte] at hok
    cases hok

theorem strip_empty (byte : UInt8) (hb : byte.toNat < 128) (p : Properties) :
    stripFromMatchAscii ⟨.empty, p⟩ byte = .ok Hir.empty := by
  rw [stripFromMatchAscii]
  simp only [ge128 hb, ↓reduceIte]
  rfl

theorem strip_literal (byte : UInt8) (hb : byte.toNat < 128) (lit : Literal) (p : Properties) :
    stripFromMatchAscii ⟨.literal lit, p⟩ byte =
      if lit.bytes.toList.contains byte = true then
        .error (.new (.notAllowed (Char.ofNat byte.toNat).toString)) else .ok (Hir.literal lit.bytes) := by
  rw [stripFromMatchAscii]
  simp only [ge128 hb, ↓reduceIte]
  rfl

theorem strip_unicode (byte : UInt8) (hb : byte.toNat < 128) (cls : ClassUnicode) (p : Properties) :
    stripFromMatchAscii ⟨.class (.unicode cls), p⟩ byte =
      if cls.ranges.isEmpty = true then .ok (Hir.class (.unicode cls)) else
      if (cls.difference (ClassUnicode.new
          #[ClassUnicodeRange.new (Char.ofNat byte.toNat) (Char.ofNat byte.toNat)])).ranges.isEmpty = true
      then .error (.new (.notAllowed (Char.ofNat byte.toNat).toString)) else
      .ok (Hir.class (.unicode (cls.difference (ClassUnicode.new
          #[ClassUnicodeRange.new (Char.ofNat byte.toNat) (Char.ofNat byte.toNat)])))) := by
  rw [stripFromMatchAscii]
  simp only [ge128 hb, ↓reduceIte]
  rfl

theorem strip_bytes (byte : UInt8) (hb : byte.toNat < 128) (cls : ClassBytes) (p : Properties) :
    stripFromMatchAscii ⟨.class (.bytes cls), p⟩ byte =
      if cls.ranges.isEmpty = true then .ok (Hir.class (.bytes cls)) else
      if (cls.difference (ClassBytes.new #[ClassBytesRange.new byte byte])).ranges.isEmpty = true
      then .error (.new (.notAllowed (Char.ofNat byte.toNat).toString)) else
      .ok (Hir.class (.bytes (cls.difference (ClassBytes.new #[ClassBytesRange.new byte byte])))) := by
  rw [stripFromMatchAscii]
  simp only [ge128 hb, ↓reduceIte]
  rfl

theorem strip_look (byte : UInt8) (hb : byte.toNat < 128) (l : Look) (p : Properties) :
    stripFromMatchAscii ⟨.look l, p⟩ byte = .ok (Hir.look l) := by
  rw [stripFromMatchAscii]
  simp only [ge128 hb, ↓reduceIte]
  rfl

theorem strip_rep (byte : UInt8) (hb : byte.toNat < 128) (x : Repetition) (p : Properties) :
    stripFromMatchAscii ⟨.repetition x, p⟩ byte =
      (stripFromMatchAscii x.sub byte).bind fun s => .ok (Hir.repetition { x with sub := s }) := by
  rw [stripFromMatchAscii]
  simp only [ge128 hb, ↓reduceIte]
  cases x
  rfl

theorem strip_capture (byte : UInt8) (hb : byte.toNat < 128) (x : Capture) (p : Properties) :
    stripFromMatchAscii ⟨.capture x, p⟩ byte =
      (stripFromMatchAscii x.sub byte).bind fun s => .ok (Hir.capture { x with sub := s }) := by
  rw [stripFromMatchAscii]
  simp only [ge128 hb, ↓reduceIte]
  cases x
  rfl

theorem strip_concat (byte : UInt8) (hb : byte.toNat < 128) (xs : Array Hir) (p : Properties) :
    stripFromMatchAscii ⟨.concat xs, p⟩ byte =
      (xs.mapM (stripFromMatchAscii · byte)).bind fun s => .ok (Hir.concat s) := by
  rw [stripFromMatchAscii]
  simp only [ge128 hb, ↓reduceIte]
  rfl

theorem strip_alternation (byte : UInt8) (hb : byte.toNat < 128) (xs : Array Hir) (p : Properties) :
    stripFromMatchAscii ⟨.alternation xs, p⟩ byte =
      (xs.mapM (stripFromMatchAscii · byte)).bind fun s => .ok (Hir.alternation s) := by
  rw [stripFromMatchAscii]
  simp only [ge128 hb, ↓reduceIte]
  rfl

/-! ### `mapM` over `Except` -/

/-- Two lists, member by member related. -/
inductive F2 {α β : Type} (P : α → β → Prop) : List α → List β → Prop
  | nil : F2 P [] []
  | cons {a : α} {b : β} {l : List α} {l' : List β} : P a b → F2 P l l' → F2 P (a :: l) (b :: l')

theorem mapM_ok {α β ε : Type} (g : α → Except ε β) (P : α → β → Prop) :
    ∀ (l : List α), (∀ x ∈ l, ∀ c, g x = .ok c → P x c) → ∀ cs : List β, l.mapM g = .ok cs → F2 P l cs := by
  intro l
  induction l with
  | nil =>
    intro _ cs h
    simp only [List.mapM_nil, pure, Except.pure] at h
    cases h
    exact .nil
  | cons a l ih =>
    intro hl cs h
    rw [List.mapM_cons] at h
    cases hg : g a with
    | error e => rw [hg] at h; cases h
    | ok c =>
      rw [hg] at h
      cases ht : l.mapM g with
      | error e => rw [ht] at h; cases h
      | ok cs' =>
        rw [ht] at h
        have h' : c :: cs' = cs := by injection h
        subst h'
        exact .cons (hl a (List.mem_cons_self ..) c hg)
          (ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) cs' ht)

theorem array_mapM_ok {α β ε : Type} (g : α → Except ε β) (P : α → β → Prop) (xs : Array α)
    (hl : ∀ x ∈ xs.toList, ∀ c, g x = .ok c → P x c) (cs : Array β) (h : xs.mapM g = .ok cs) :
    F2 P xs.toList cs.toList := by
  rw [Array.mapM_eq_mapM_toList] at h
  cases ht : xs.toList.mapM g with
  | error e => rw [ht] at h; cases h
  | ok cl =>
    rw [ht] at h
    have h' : cl.toArray = cs := by injection h
    subst h'
    simpa using mapM_ok g P xs.toList hl cl ht

/-! ### `ByteArray.toList` -/

theorem toList_loop (a : ByteArray) : ∀ (n i : Nat) (r : List UInt8), a.size - i = n →
    ByteArray.toList.loop a i r = r.reverse ++ a.data.toList.drop i := by
  intro n
  induction n with
  | zero =>
    intro i r hn
    rw [ByteArray.toList.loop]
    have : ¬ i < a.size := by omega
    simp only [this, ite_false]
    have hs : a.data.toList.length = a.size := Array.length_toList
    have : a.data.toList.length ≤ i := by omega
    simp [List.drop_eq_nil_of_le this]
  | succ n ih =>
    intro i r hn
    rw [ByteArray.toList.loop]
    have hi : i < a.size := by omega
    simp only [hi, ite_true]
    rw [ih (i + 1) _ (by omega)]
    have hs : a.data.toList.length = a.size := Array.length_toList
    have hi' : i < a.data.toList.length := by omega
    rw [List.drop_eq_getElem_cons hi']
    have : a.get! i = a.data[i] := getElem!_pos a.data i hi
    simp [this]

theorem toList_eq_data (a : ByteArray) : a.toList = a.data.toList := by
  unfold ByteArray.toList
  rw [toList_loop a _ 0 [] rfl]; simp

/-! ### `Avoid` -/

/-- The byte does not occur in `hay[s:e]`. -/
def Avoid (hay : ByteArray) (byte : UInt8) (s e : Nat) : Prop :=
  ∀ j, s ≤ j → j < e → hay[j]! ≠ byte

theorem avoid_nil {hay : ByteArray} {byte : UInt8} {s e : Nat} (h : e ≤ s) : Avoid hay byte s e :=
  fun _ h1 h2 => absurd (Nat.lt_of_lt_of_le h2 h) (Nat.not_lt.mpr h1)

theorem avoid_split {hay : ByteArray} {byte : UInt8} {s m e : Nat} (h1 : s ≤ m) (h2 : m ≤ e) :
    Avoid hay byte s e ↔ Avoid hay byte s m ∧ Avoid hay byte m e := by
  unfold Avoid
  constructor
  · intro h
    exact ⟨fun j a b => h j a (by omega), fun j a b => h j (by omega) b⟩
  · rintro ⟨a, b⟩ j j1 j2
    by_cases hj : j < m
    · exact a j j1 hj
    · exact b j (by omega) j2

/-- A stripped member: well formed, and matching what the member matches without the byte. -/
def Stripped (byte : UInt8) (x c : Hir) : Prop :=
  c.WF ∧ ∀ (lm : LookMatcher) (hay : ByteArray) (hs s e : Nat),
    Matches lm hay hs c s e ↔ Matches lm hay hs x s e ∧ Avoid hay byte s e

theorem f2_wf {byte : UInt8} {L L' : List Hir} (h : F2 (Stripped byte) L L') : ∀ c ∈ L', c.WF := by
  induction h with
  | nil => simp
  | @cons x c xs cs hc _ ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hc.1
    · exact ih y hy

section
variable {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {byte : UInt8}

theorem rep_strip {x c : Hir} (hc : Stripped byte x c) :
    ∀ (n s e : Nat), MatchesRep lm hay hs c n s e ↔ MatchesRep lm hay hs x n s e ∧ Avoid hay byte s e := by
  intro n
  induction n with
  | zero =>
    intro s e
    rw [rep_zero_iff, rep_zero_iff]
    constructor
    · intro h; exact ⟨h, avoid_nil (by omega)⟩
    · exact fun h => h.1
  | succ n ih =>
    intro s e
    rw [rep_succ_iff, rep_succ_iff]
    constructor
    · rintro ⟨m, h1, h2⟩
      have a1 := (hc.2 lm hay hs s m).1 h1
      have a2 := (ih m e).1 h2
      have sp1 := (Matches.span a1.1).1
      have sp2 := (MatchesRep.span a2.1).1
      exact ⟨⟨m, a1.1, a2.1⟩, (avoid_split sp1 sp2).2 ⟨a1.2, a2.2⟩⟩
    · rintro ⟨⟨m, h1, h2⟩, ha⟩
      have sp1 := (Matches.span h1).1
      have sp2 := (MatchesRep.span h2).1
      obtain ⟨b1, b2⟩ := (avoid_split sp1 sp2).1 ha
      exact ⟨m, (hc.2 lm hay hs s m).2 ⟨h1, b1⟩, (ih m e).2 ⟨h2, b2⟩⟩

theorem seq_strip {L L' : List Hir} (h : F2 (Stripped byte) L L') :
    ∀ (s e : Nat), MatchesSeq lm hay hs L' s e ↔ MatchesSeq lm hay hs L s e ∧ Avoid hay byte s e := by
  induction h with
  | nil =>
    intro s e
    rw [seq_nil_iff]
    constructor
    · intro h; exact ⟨h, avoid_nil (by omega)⟩
    · exact fun h => h.1
  | @cons x c xs cs hc _ ih =>
    intro s e
    rw [seq_cons_iff, seq_cons_iff]
    constructor
    · rintro ⟨m, h1, h2⟩
      have a1 := (hc.2 lm hay hs s m).1 h1
      have a2 := (ih m e).1 h2
      have sp1 := (Matches.span a1.1).1
      have sp2 := (MatchesSeq.span a2.1).1
      exact ⟨⟨m, a1.1, a2.1⟩, (avoid_split sp1 sp2).2 ⟨a1.2, a2.2⟩⟩
    · rintro ⟨⟨m, h1, h2⟩, ha⟩
      have sp1 := (Matches.span h1).1
      have sp2 := (MatchesSeq.span h2).1
      obtain ⟨b1, b2⟩ := (avoid_split sp1 sp2).1 ha
      exact ⟨m, (hc.2 lm hay hs s m).2 ⟨h1, b1⟩, (ih m e).2 ⟨h2, b2⟩⟩

theorem alt_strip {L L' : List Hir} (h : F2 (Stripped byte) L L') :
    ∀ (s e : Nat),
      (∃ y ∈ L', Matches lm hay hs y s e) ↔ (∃ x ∈ L, Matches lm hay hs x s e) ∧ Avoid hay byte s e := by
  induction h with
  | nil =>
    intro s e
    simp
  | @cons x c xs cs hc _ ih =>
    intro s e
    constructor
    · rintro ⟨y, hy, hm⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · have a := (hc.2 lm hay hs s e).1 hm
        exact ⟨⟨x, List.mem_cons_self .., a.1⟩, a.2⟩
      · obtain ⟨⟨x', hx', hm'⟩, ha⟩ := (ih s e).1 ⟨y, hy, hm⟩
        exact ⟨⟨x', List.mem_cons_of_mem _ hx', hm'⟩, ha⟩
    · rintro ⟨⟨y, hy, hm⟩, ha⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨c, List.mem_cons_self .., (hc.2 lm hay hs s e).2 ⟨hm, ha⟩⟩
      · obtain ⟨y', hy', hm'⟩ := (ih s e).2 ⟨⟨y, hy, hm⟩, ha⟩
        exact ⟨y', List.mem_cons_of_mem _ hy', hm'⟩

end

/-! ### Classes -/

open Leangrep.RegexSyntax.Utf8 (encN encode_map encN_2 encN_3 encN_4)

theorem sortedB_of_canon {rs : Array ClassBytesRange} (h : CanonB rs) : SortedB rs :=
  ⟨h.1, fun k hk => by have := h.2 k hk; rw [UInt8.lt_iff_toNat_lt]; omega⟩

theorem sortedU_of_canon {rs : Array ClassUnicodeRange} (h : CanonU rs) : SortedU rs :=
  ⟨h.1, fun k hk => by have := h.2 k hk; rw [char_lt_iff]; omega⟩

theorem valid_oneB (byte : UInt8) : ValidB #[ClassBytesRange.new byte byte] := by
  intro r hr
  simp [ClassBytesRange.new] at hr
  subst hr; exact UInt8.le_refl _

theorem valid_oneU (ch : Char) : ValidU #[ClassUnicodeRange.new ch ch] := by
  intro r hr
  simp [ClassUnicodeRange.new] at hr
  subst hr; exact Char.le_refl _

theorem canon_oneB (byte : UInt8) : CanonB (ClassBytes.new #[ClassBytesRange.new byte byte]).ranges :=
  canonB_new _ (valid_oneB byte)

theorem canon_oneU (ch : Char) : CanonU (ClassUnicode.new #[ClassUnicodeRange.new ch ch]).ranges :=
  canonU_new _ (valid_oneU ch)

theorem has_diffB (cls : ClassBytes) (hc : CanonB cls.ranges) (byte b : UInt8) :
    (cls.difference (ClassBytes.new #[ClassBytesRange.new byte byte])).Has b ↔ cls.Has b ∧ b ≠ byte := by
  have h := memB_difference cls.set (ClassBytes.new #[ClassBytesRange.new byte byte]).set
    (sortedB_of_canon hc) (sortedB_of_canon (canon_oneB byte)) b
  have hm : MemB (ClassBytes.new #[ClassBytesRange.new byte byte]).set.ranges b ↔ b = byte := by
    show MemB (IntervalSet.new #[ClassBytesRange.new byte byte]).ranges b ↔ _
    rw [memB_new _ (valid_oneB byte)]
    constructor
    · rintro ⟨r, hr, h1, h2⟩
      simp [ClassBytesRange.new] at hr
      subst hr; exact UInt8.le_antisymm h2 h1
    · intro h
      exact ⟨ClassBytesRange.new byte byte, by simp, by simp [ClassBytesRange.new, h]⟩
  rw [hm] at h
  exact h

theorem has_diffU (cls : ClassUnicode) (hc : CanonU cls.ranges) (ch c : Char) :
    (cls.difference (ClassUnicode.new #[ClassUnicodeRange.new ch ch])).Has c ↔ cls.Has c ∧ c ≠ ch := by
  have h := memU_difference cls.set (ClassUnicode.new #[ClassUnicodeRange.new ch ch]).set
    (sortedU_of_canon hc) (sortedU_of_canon (canon_oneU ch)) c
  have hm : MemU (ClassUnicode.new #[ClassUnicodeRange.new ch ch]).set.ranges c ↔ c = ch := by
    show MemU (IntervalSet.new #[ClassUnicodeRange.new ch ch]).ranges c ↔ _
    rw [memU_new _ (valid_oneU ch)]
    constructor
    · rintro ⟨r, hr, h1, h2⟩
      simp [ClassUnicodeRange.new] at hr
      subst hr; exact Char.le_antisymm h2 h1
    · intro h
      exact ⟨ClassUnicodeRange.new ch ch, by simp, by simp [ClassUnicodeRange.new, h]⟩
  rw [hm] at h
  exact h

theorem not_hasB_of_empty {cls : ClassBytes} (he : cls.ranges.isEmpty = true) (b : UInt8) : ¬ cls.Has b := by
  rintro ⟨r, hr, _⟩
  rw [Array.isEmpty_iff.mp he] at hr
  simp at hr

theorem not_hasU_of_empty {cls : ClassUnicode} (he : cls.ranges.isEmpty = true) (c : Char) : ¬ cls.Has c := by
  rintro ⟨r, hr, _⟩
  rw [Array.isEmpty_iff.mp he] at hr
  simp at hr

/-! ### The bytes of an encoding -/

theorem enc_big (c : Char) (hc : 127 < c.toNat) (b : UInt8) (hb : b ∈ String.utf8EncodeChar c) :
    128 ≤ b.toNat := by
  have hm := encode_map c
  have hmem : b.toNat ∈ encN c.val.toNat := by rw [← hm]; exact List.mem_map_of_mem hb
  have hv : c.val.toNat = c.toNat := rfl
  rw [hv] at hmem
  by_cases h2 : c.toNat ≤ 2047
  · rw [encN_2 _ hc h2] at hmem; simp at hmem; omega
  by_cases h3 : c.toNat ≤ 65535
  · rw [encN_3 _ (by omega) h3] at hmem; simp at hmem; omega
  · rw [encN_4 _ (by omega)] at hmem; simp at hmem; omega

theorem toUInt8_eq_iff (n : Nat) (hn : n < 256) (b : UInt8) : n.toUInt8 = b ↔ n = b.toNat := by
  constructor
  · intro h; rw [← h]; simp [Nat.toUInt8]; omega
  · intro h; apply UInt8.toNat_inj.mp; simp [Nat.toUInt8]; omega

theorem enc_avoid (c ch : Char) (byte : UInt8) (hb : byte.toNat < 128) (hch : ch.toNat = byte.toNat)
    (hay : ByteArray) (s : Nat) (hba : BytesAt hay s (String.utf8EncodeChar c)) :
    Avoid hay byte s (s + (String.utf8EncodeChar c).length) ↔ c ≠ ch := by
  by_cases hc : c.toNat ≤ 127
  · have he := enc_ascii c hc
    have hl : (String.utf8EncodeChar c).length = 1 := by rw [he]; rfl
    have hh : hay[s]! = c.toNat.toUInt8 := by
      have := bytesAt_get hba 0 (by omega)
      simpa [he] using this
    have key : hay[s]! = byte ↔ c = ch := by
      rw [hh, toUInt8_eq_iff _ (by omega)]
      constructor
      · intro h; exact Char.ext (UInt32.toNat_inj.mp (by
          have h1 : c.val.toNat = c.toNat := rfl
          have h2 : ch.val.toNat = ch.toNat := rfl
          omega))
      · intro h; subst h; omega
    constructor
    · intro hav hcc
      exact hav s (Nat.le_refl _) (by omega) (key.2 hcc)
    · intro hne j j1 j2
      obtain rfl : j = s := by omega
      exact fun h => hne (key.1 h)
  · have hne : c ≠ ch := by
      intro h; subst h; omega
    refine ⟨fun _ => hne, fun _ j j1 j2 => ?_⟩
    have hk : j - s < (String.utf8EncodeChar c).length := by omega
    have := bytesAt_get hba (j - s) hk
    rw [show s + (j - s) = j by omega] at this
    rw [this]
    intro heq
    have h1 := enc_big c (by omega) _ (List.getElem_mem hk)
    rw [heq] at h1
    omega

/-! ### The induction -/

theorem strip_aux (byte : UInt8) (h : Hir) (hwf : h.WF) :
    ∀ h', stripFromMatchAscii h byte = .ok h' → Stripped byte h h' := by
  induction hwf with
  | empty =>
    intro h' hok
    have hb := strip_lt _ _ _ hok
    rw [strip_empty byte hb] at hok
    have he : Hir.empty = h' := by injection hok
    subst he
    obtain ⟨hw, hm⟩ := empty_spec
    refine ⟨hw, fun lm hay hs s e => ?_⟩
    rw [hm, matches_empty_iff]
    constructor
    · intro h; exact ⟨h, avoid_nil (by omega)⟩
    · exact fun h => h.1
  | literal lit =>
    intro h' hok
    have hb := strip_lt _ _ _ hok
    rw [strip_literal byte hb] at hok
    split at hok
    · cases hok
    · rename_i hn
      have he : Hir.literal lit.bytes = h' := by injection hok
      subst he
      obtain ⟨hw, hm⟩ := literal_spec lit.bytes
      refine ⟨hw, fun lm hay hs s e => ?_⟩
      rw [hm, matches_literal_iff]
      constructor
      · rintro ⟨hba, he⟩
        refine ⟨⟨hba, he⟩, fun j j1 j2 => ?_⟩
        have hk : j - s < lit.bytes.data.toList.length := by
          rw [Array.length_toList]; change j - s < lit.bytes.size; omega
        have := bytesAt_get hba (j - s) hk
        rw [show s + (j - s) = j by omega] at this
        rw [this]
        intro heq
        apply hn
        rw [toList_eq_data]
        exact List.contains_iff_mem.mpr (heq ▸ List.getElem_mem hk)
      · exact fun h => h.1
  | classBytes cls hcan =>
    intro h' hok
    have hb := strip_lt _ _ _ hok
    rw [strip_bytes byte hb] at hok
    split at hok
    · rename_i he
      have he' : Hir.class (.bytes cls) = h' := by injection hok
      subst he'
      obtain ⟨hw, hm⟩ := class_spec (.bytes cls) hcan
      refine ⟨hw, fun lm hay hs s e => ?_⟩
      rw [hm, matches_classBytes_iff]
      constructor
      · rintro ⟨b, _, hh, _⟩; exact absurd hh (not_hasB_of_empty he b)
      · intro h
        obtain ⟨b, _, hh, _⟩ := h.1
        exact absurd hh (not_hasB_of_empty he b)
    · split at hok
      · cases hok
      · have he' : Hir.class (.bytes (cls.difference (ClassBytes.new #[ClassBytesRange.new byte byte]))) = h' := by
          injection hok
        subst he'
        have hcan' : CanonB (cls.difference (ClassBytes.new #[ClassBytesRange.new byte byte])).ranges :=
          canonB_difference cls.set _ hcan (canon_oneB byte)
        obtain ⟨hw, hm⟩ := class_spec (.bytes (cls.difference (ClassBytes.new #[ClassBytesRange.new byte byte]))) hcan'
        refine ⟨hw, fun lm hay hs s e => ?_⟩
        rw [hm, matches_classBytes_iff, matches_classBytes_iff]
        constructor
        · rintro ⟨b, hba, hh, he⟩
          obtain ⟨hh1, hne⟩ := (has_diffB cls hcan byte b).mp hh
          refine ⟨⟨b, hba, hh1, he⟩, fun j j1 j2 => ?_⟩
          obtain rfl : j = s := by omega
          have := bytesAt_get hba 0 (by simp)
          simp only [Nat.add_zero] at this
          rw [this]
          exact hne
        · rintro ⟨⟨b, hba, hh, he⟩, hav⟩
          refine ⟨b, hba, (has_diffB cls hcan byte b).mpr ⟨hh, ?_⟩, he⟩
          have := bytesAt_get hba 0 (by simp)
          simp only [Nat.add_zero] at this
          have h2 := hav s (Nat.le_refl _) (by omega)
          rw [this] at h2
          exact h2
  | classUnicode cls hcan =>
    intro h' hok
    have hb := strip_lt _ _ _ hok
    rw [strip_unicode byte hb] at hok
    have hch : (Char.ofNat byte.toNat).toNat = byte.toNat := char_ascii_ofNat _ (by omega)
    split at hok
    · rename_i he
      have he' : Hir.class (.unicode cls) = h' := by injection hok
      subst he'
      obtain ⟨hw, hm⟩ := class_spec (.unicode cls) hcan
      refine ⟨hw, fun lm hay hs s e => ?_⟩
      rw [hm, matches_classUnicode_iff]
      constructor
      · rintro ⟨c, _, hh, _⟩; exact absurd hh (not_hasU_of_empty he c)
      · intro h
        obtain ⟨c, _, hh, _⟩ := h.1
        exact absurd hh (not_hasU_of_empty he c)
    · split at hok
      · cases hok
      · have he' : Hir.class (.unicode (cls.difference (ClassUnicode.new
            #[ClassUnicodeRange.new (Char.ofNat byte.toNat) (Char.ofNat byte.toNat)]))) = h' := by
          injection hok
        subst he'
        have hcan' : CanonU (cls.difference (ClassUnicode.new
            #[ClassUnicodeRange.new (Char.ofNat byte.toNat) (Char.ofNat byte.toNat)])).ranges :=
          canonU_difference cls.set _ hcan (canon_oneU _)
        obtain ⟨hw, hm⟩ := class_spec (.unicode (cls.difference (ClassUnicode.new
            #[ClassUnicodeRange.new (Char.ofNat byte.toNat) (Char.ofNat byte.toNat)]))) hcan'
        refine ⟨hw, fun lm hay hs s e => ?_⟩
        rw [hm, matches_classUnicode_iff, matches_classUnicode_iff]
        constructor
        · rintro ⟨c, hba, hh, he⟩
          obtain ⟨hh1, hne⟩ := (has_diffU cls hcan _ c).mp hh
          refine ⟨⟨c, hba, hh1, he⟩, ?_⟩
          rw [he]
          exact (enc_avoid c _ byte hb hch hay s hba).mpr hne
        · rintro ⟨⟨c, hba, hh, he⟩, hav⟩
          subst he
          exact ⟨c, hba, (has_diffU cls hcan _ c).mpr ⟨hh, (enc_avoid c _ byte hb hch hay s hba).mp hav⟩, rfl⟩
  | look l =>
    intro h' hok
    have hb := strip_lt _ _ _ hok
    rw [strip_look byte hb] at hok
    have he : Hir.look l = h' := by injection hok
    subst he
    obtain ⟨hw, hm⟩ := look_spec l
    refine ⟨hw, fun lm hay hs s e => ?_⟩
    rw [hm, matches_look_iff]
    constructor
    · intro h; exact ⟨⟨h.2, h.1⟩, avoid_nil (by omega)⟩
    · intro h; exact ⟨h.1.2, h.1.1⟩
  | repetition rep hm hsub ih =>
    intro h' hok
    have hb := strip_lt _ _ _ hok
    rw [strip_rep byte hb] at hok
    cases hs : stripFromMatchAscii rep.sub byte with
    | error e => rw [hs] at hok; cases hok
    | ok sub' =>
      rw [hs] at hok
      have he : Hir.repetition { rep with sub := sub' } = h' := by injection hok
      subst he
      have hc := ih sub' hs
      obtain ⟨hw, hm2⟩ := repetition_spec { rep with sub := sub' } hc.1 hm
      refine ⟨hw, fun lm hay hs' s e => ?_⟩
      rw [hm2, matches_repetition_iff, matches_repetition_iff]
      constructor
      · rintro ⟨n, h1, h2, h3⟩
        have := (rep_strip hc n s e).mp h3
        exact ⟨⟨n, h1, h2, this.1⟩, this.2⟩
      · rintro ⟨⟨n, h1, h2, h3⟩, ha⟩
        exact ⟨n, h1, h2, (rep_strip hc n s e).mpr ⟨h3, ha⟩⟩
  | capture cap hsub ih =>
    intro h' hok
    have hb := strip_lt _ _ _ hok
    rw [strip_capture byte hb] at hok
    cases hs : stripFromMatchAscii cap.sub byte with
    | error e => rw [hs] at hok; cases hok
    | ok sub' =>
      rw [hs] at hok
      have he : Hir.capture { cap with sub := sub' } = h' := by injection hok
      subst he
      have hc := ih sub' hs
      obtain ⟨hw, hm⟩ := capture_spec { cap with sub := sub' } hc.1
      refine ⟨hw, fun lm hay hs' s e => ?_⟩
      rw [hm, matches_capture_iff]
      exact hc.2 lm hay hs' s e
  | concat subs hsubs ih =>
    intro h' hok
    have hb := strip_lt _ _ _ hok
    rw [strip_concat byte hb] at hok
    cases hs : subs.mapM (stripFromMatchAscii · byte) with
    | error e => rw [hs] at hok; cases hok
    | ok subs' =>
      rw [hs] at hok
      have he : Hir.concat subs' = h' := by injection hok
      subst he
      have hf := array_mapM_ok (stripFromMatchAscii · byte) (Stripped byte) subs ih subs' hs
      obtain ⟨hw, hm⟩ := concat_spec subs' (f2_wf hf)
      refine ⟨hw, fun lm hay hs' s e => ?_⟩
      rw [hm, matches_concat_iff]
      exact seq_strip hf s e
  | alternation subs hsubs ih =>
    intro h' hok
    have hb := strip_lt _ _ _ hok
    rw [strip_alternation byte hb] at hok
    cases hs : subs.mapM (stripFromMatchAscii · byte) with
    | error e => rw [hs] at hok; cases hok
    | ok subs' =>
      rw [hs] at hok
      have he : Hir.alternation subs' = h' := by injection hok
      subst he
      have hf := array_mapM_ok (stripFromMatchAscii · byte) (Stripped byte) subs ih subs' hs
      obtain ⟨hw, hm⟩ := alternation_spec subs' (f2_wf hf)
      refine ⟨hw, fun lm hay hs' s e => ?_⟩
      rw [hm, matches_alternation_iff]
      exact alt_strip hf s e

/-- primary-spec (A3): a stripped HIR matches what the HIR matches, less the matches that contain the byte. -/
theorem stripFromMatchAscii_spec (h h' : Hir) (hwf : h.WF) (byte : UInt8)
    (hok : stripFromMatchAscii h byte = .ok h') :
    h'.WF ∧ ∀ (lm : LookMatcher) (hay : ByteArray) (hs s e : Nat),
      Matches lm hay hs h' s e ↔ Matches lm hay hs h s e ∧ ∀ j, s ≤ j → j < e → hay[j]! ≠ byte := by
  exact strip_aux byte h hwf h' hok

/-- info: 'Leangrep.GrepRegex.stripFromMatchAscii_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms stripFromMatchAscii_spec

end Leangrep.GrepRegex
