import PROOF.LeangrepProofs.GrepRegex.HirBytes
import PROOF.LeangrepProofs.RegexSyntax.Hir

/-!
# The smart constructors keep `HirBytes` (PLAN.md P20.20d1)

The Rust file is regex-syntax `hir/mod.rs` (`Hir::concat`, `Hir::alternation`, `Hir::class`, `Hir::repetition`, with
`lift_common_prefix`), as ported in `Leangrep/RegexSyntax/Hir.lean`. If every leaf of the HIRs a smart constructor is given
satisfies `P` (`HirBytes P`, P20.20b), so does the HIR it makes. They are the steps of `stripFromMatchAscii_bytes` (P20.20d2),
where a stripped HIR is rebuilt with them.

`hirBytes_repetition`, `hirBytes_class`: `Hir.repetition` returns `empty`, its sub or the node; `Hir.class` returns `fail`, a
literal (the bytes of its one member, `classBytes_literal` and `classUnicode_literal` of P20.7) or the class.
`hirBytes_concat`: the two `for` loops of `Hir.concat` as P20.7's `concat_eq` unfolds them (`cInner`, `cOuter`, `cTail`,
`cFinish`), under the invariant `BInv`: the members kept so far and the pending literal's bytes satisfy `P`.
`hirBytes_alternation`: `alternationGo` by its fuel, as `alternationGo_spec` (the flattening loop `aStep`, `aRest`'s cases,
`lift_deconstruct` for `liftCommonPrefixGo`). A class `alternationGo` makes (`singletonChars`, `singletonBytes`,
`classChars`, `classBytes`) matches what some member matches (P20.7's `singletonChars_class`, `classChars_spec`, ...), so a
member of the class is a scalar value (or byte) some member matches at a haystack of its UTF-8 bytes, and `HirBytes.matches`
(P20.20b) of that member gives `P` of the bytes (`hasU_bytes`, `hasB_bytes`); no look inside the leaves is needed.

No lean-regex file is followed (PLAN.md Phase 20 rule 3: a module that follows none cites none).
-/

namespace Leangrep.GrepRegex
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir Leangrep.RegexAutomata
open Leangrep.RegexAutomata.Util.Look (LookMatcher)

theorem hirBytes_empty (P : UInt8 → Prop) : HirBytes P Hir.empty := HirBytes.empty _

theorem hirBytes_fail (P : UInt8 → Prop) : HirBytes P Hir.fail := by
  unfold Hir.fail
  refine HirBytes.classBytes _ _ ?_
  intro b hb
  obtain ⟨r, hr, -⟩ := hb
  have : ClassBytes.empty.ranges = #[] := by decide
  rw [this] at hr
  simp at hr

theorem hirBytes_literal (P : UInt8 → Prop) (bytes : ByteArray) (h : ∀ x ∈ bytes.data.toList, P x) :
    HirBytes P (Hir.literal bytes) := by
  unfold Hir.literal
  by_cases hb : bytes.isEmpty = true
  · simp only [hb, ite_true]; exact hirBytes_empty P
  · simp only [hb, Bool.false_eq_true, ite_false]
    exact HirBytes.literal _ _ h

theorem hirBytes_class_aux (P : UInt8 → Prop) (cls : Hir.Class) (hc : cls.Canon)
    (h : match cls with
      | .bytes c => ∀ b, c.Has b → P b
      | .unicode c => ∀ ch, c.Has ch → ∀ x ∈ String.utf8EncodeChar ch, P x) :
    HirBytes P (Hir.class cls) := by
  unfold Hir.class
  by_cases he : cls.isEmpty = true
  · simp only [he, ite_true]; exact hirBytes_fail P
  · simp only [he, Bool.false_eq_true, ite_false]
    rcases hl : cls.literal with _ | bytes
    · simp only []
      cases cls with
      | bytes c => exact HirBytes.classBytes _ _ h
      | unicode c => exact HirBytes.classUnicode _ _ h
    · simp only []
      apply hirBytes_literal
      cases cls with
      | bytes x =>
        obtain ⟨b, rfl, hh⟩ := classBytes_literal hl
        intro y hy
        have : y = b := by simpa using hy
        subst this
        exact h y ((hh y).mpr rfl)
      | unicode x =>
        obtain ⟨ch, hb, hh⟩ := classUnicode_literal hl
        rw [hb]
        exact h ch ((hh ch).mpr rfl)

/-! ### `hirBytes_concat` -/

/-- The loop's invariant: the array's members and the pending literal's bytes satisfy `P`. -/
def BInv (P : UInt8 → Prop) (st : Array Hir × Option ByteArray) : Prop :=
  (∀ x ∈ st.1.toList, HirBytes P x) ∧ ∀ w, st.2 = some w → ∀ x ∈ w.data.toList, P x

theorem bInv_lit {P : UInt8 → Prop} {st : Array Hir × Option ByteArray} (hI : BInv P st) (bytes : ByteArray)
    (hb : ∀ x ∈ bytes.data.toList, P x) :
    BInv P (st.1, some (st.2.getD ByteArray.empty ++ bytes)) := by
  refine ⟨hI.1, ?_⟩
  intro w hw
  simp only [Option.some.injEq] at hw
  subst hw
  intro x hx
  rw [ByteArray.data_append, Array.toList_append, List.mem_append] at hx
  rcases hx with hx | hx
  · cases hp : st.2 with
    | none => simp [hp] at hx
    | some prior =>
      simp only [hp, Option.getD_some] at hx
      exact hI.2 prior hp x hx
  · exact hb x hx

theorem bInv_push_none {P : UInt8 → Prop} {st : Array Hir × Option ByteArray} (hI : BInv P st)
    (x : Hir) (hx : HirBytes P x) : BInv P (st.1.push x, st.2) := by
  refine ⟨?_, hI.2⟩
  intro y hy
  rw [Array.toList_push, List.mem_append] at hy
  rcases hy with hy | hy
  · exact hI.1 y hy
  · rw [List.mem_singleton.mp hy]; exact hx

theorem bInv_push_some {P : UInt8 → Prop} {st : Array Hir × Option ByteArray} (hI : BInv P st)
    {prior : ByteArray} (h : st.2 = some prior) (x : Hir) (hx : HirBytes P x) :
    BInv P ((st.1.push (Hir.literal prior)).push x, none) := by
  refine ⟨?_, fun w hw => by cases hw⟩
  intro y hy
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hy
  rcases hy with (hy | hy) | hy
  · exact hI.1 y hy
  · rw [hy]; exact hirBytes_literal P prior (hI.2 prior h)
  · rw [hy]; exact hx

theorem cInner_bytes {P : UInt8 → Prop} {b b' : Array Hir × Option ByteArray} (x : Hir) (hx : HirBytes P x)
    (hI : BInv P b) (h : cInner x b = ForInStep.yield b') : BInv P b' := by
  obtain ⟨k, p⟩ := x
  unfold cInner at h
  split at h
  · rename_i bytes hk
    cases h
    simp only at hk
    subst hk
    cases hx with
    | literal _ _ hb => exact bInv_lit hI bytes hb
  · split at h
    · rename_i prior hp
      cases h
      exact bInv_push_some hI hp _ hx
    · rename_i hp
      cases h
      exact bInv_push_none hI _ hx

theorem cInner_loop_bytes {P : UInt8 → Prop} (l : List Hir) (hl : ∀ x ∈ l, HirBytes P x) :
    ∀ (st : Array Hir × Option ByteArray), BInv P st → BInv P (forIn (m := Id) l st cInner) := by
  have := forIn_rel cInner (fun l b r => (∀ x ∈ l, HirBytes P x) → BInv P b → BInv P r)
    (fun b _ hI => by simpa using hI)
    (fun x xs b b' r h hr hw hI => by
      have h1 := cInner_bytes x (hw x (List.mem_cons_self ..)) hI h
      exact hr (fun y hy => hw y (List.mem_cons_of_mem _ hy)) h1)
    (fun x xs b b' h => by
      exfalso
      unfold cInner at h
      split at h
      · cases h
      · split at h <;> cases h)
    l
  intro st hI
  exact this st hl hI

theorem cOuter_bytes {P : UInt8 → Prop} {b b' : Array Hir × Option ByteArray} (x : Hir) (hx : HirBytes P x)
    (hI : BInv P b) (h : cOuter x b = ForInStep.yield b') : BInv P b' := by
  obtain ⟨k, p⟩ := x
  unfold cOuter at h
  split at h
  · rename_i bytes hk
    cases h
    simp only at hk
    subst hk
    cases hx with
    | literal _ _ hb => exact bInv_lit hI bytes hb
  · rename_i subs2 hk
    cases h
    simp only at hk
    subst hk
    cases hx with
    | concat _ _ hw => exact cInner_loop_bytes subs2.toList hw b hI
  · rename_i hk
    cases h
    exact hI
  · split at h
    · rename_i prior hp
      cases h
      exact bInv_push_some hI hp _ hx
    · rename_i hp
      cases h
      exact bInv_push_none hI _ hx

theorem cOuter_loop_bytes {P : UInt8 → Prop} (l : List Hir) (hl : ∀ x ∈ l, HirBytes P x) :
    ∀ (st : Array Hir × Option ByteArray), BInv P st → BInv P (forIn (m := Id) l st cOuter) := by
  have := forIn_rel cOuter (fun l b r => (∀ x ∈ l, HirBytes P x) → BInv P b → BInv P r)
    (fun b _ hI => by simpa using hI)
    (fun x xs b b' r h hr hw hI => by
      have h1 := cOuter_bytes x (hw x (List.mem_cons_self ..)) hI h
      exact hr (fun y hy => hw y (List.mem_cons_of_mem _ hy)) h1)
    (fun x xs b b' h => by
      exfalso
      unfold cOuter at h
      split at h
      · cases h
      · cases h
      · cases h
      · split at h <;> cases h)
    l
  intro st hI
  exact this st hl hI

theorem cTail_bytes {P : UInt8 → Prop} (new : Array Hir) (h : ∀ x ∈ new.toList, HirBytes P x) :
    HirBytes P (cTail new) := by
  rcases new with ⟨_ | ⟨x, _ | ⟨y, t⟩⟩⟩
  · exact hirBytes_empty P
  · exact h x (List.mem_cons_self ..)
  · exact HirBytes.concat _ _ h

theorem cFinish_bytes {P : UInt8 → Prop} {r : Array Hir × Option ByteArray} (hI : BInv P r) :
    HirBytes P (cFinish r) := by
  unfold cFinish
  rcases hp : r.2 with _ | prior
  · simp only []
    exact cTail_bytes r.1 hI.1
  · simp only []
    refine cTail_bytes _ ?_
    intro y hy
    rw [Array.toList_push, List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | hy
    · exact hI.1 y hy
    · rw [hy]; exact hirBytes_literal P prior (hI.2 prior hp)

/-- The smart constructors keep `HirBytes` (concat flattens and merges literals; alternation makes classes and lifts
prefixes; class makes a literal of a one-scalar class; repetition drops or keeps its sub). WF is what P20.7's class and
alternation lemmas need. -/
theorem hirBytes_concat (P : UInt8 → Prop) (subs : Array Hir) (hwf : ∀ x ∈ subs.toList, x.WF)
    (h : ∀ x ∈ subs.toList, HirBytes P x) : HirBytes P (Hir.concat subs) := by
  have _ := hwf
  rw [concat_eq]
  have h0 : BInv P ((#[] : Array Hir), (none : Option ByteArray)) :=
    ⟨by intro x hx; simp at hx, fun w hw => by cases hw⟩
  exact cFinish_bytes (cOuter_loop_bytes subs.toList h _ h0)

/-- info: 'Leangrep.GrepRegex.hirBytes_concat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hirBytes_concat

/-! ### `hirBytes_alternation` -/

theorem bytesAt_self (w : List UInt8) : BytesAt ⟨w.toArray⟩ 0 w := by
  simp [BytesAt]

/-- The bytes of `w`, which stand where a match of `x` is, satisfy `P` (`HirBytes.matches`). -/
theorem bytes_of_matches (P : UInt8 → Prop) {x : Hir} (hx : HirBytes P x) {lm : LookMatcher} {hay : ByteArray}
    {hs s e : Nat} (hm : Matches lm hay hs x s e) (w : List UInt8) (hw : BytesAt hay s w)
    (he : s + w.length ≤ e) : ∀ y ∈ w, P y := by
  intro y hy
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  have h1 := bytesAt_get hw j hj
  have h2 := HirBytes.matches P x hx lm hay hs s e hm (s + j) (by omega) (by omega)
  rw [h1] at h2
  exact h2

theorem hasU_bytes (P : UInt8 → Prop) (cls : ClassUnicode) (hirs : Array Hir)
    (hall : ∀ x ∈ hirs.toList, HirBytes P x)
    (hm : ∀ (lm : LookMatcher) (hay : ByteArray) (hs s e : Nat),
      Matches lm hay hs ⟨.class (.unicode cls), Properties.empty⟩ s e → ∃ x ∈ hirs.toList, Matches lm hay hs x s e) :
    ∀ ch, cls.Has ch → ∀ x ∈ String.utf8EncodeChar ch, P x := by
  intro ch hch
  have hmm : Matches ({} : LookMatcher) ⟨(String.utf8EncodeChar ch).toArray⟩ 0
      ⟨.class (.unicode cls), Properties.empty⟩ 0 (0 + (String.utf8EncodeChar ch).length) :=
    .classUnicode cls _ 0 ch (bytesAt_self _) hch
  obtain ⟨x, hx, hmx⟩ := hm _ _ _ _ _ hmm
  exact bytes_of_matches P (hall x hx) hmx _ (bytesAt_self _) (Nat.le_refl _)

theorem hasB_bytes (P : UInt8 → Prop) (cls : ClassBytes) (hirs : Array Hir)
    (hall : ∀ x ∈ hirs.toList, HirBytes P x)
    (hm : ∀ (lm : LookMatcher) (hay : ByteArray) (hs s e : Nat),
      Matches lm hay hs ⟨.class (.bytes cls), Properties.empty⟩ s e → ∃ x ∈ hirs.toList, Matches lm hay hs x s e) :
    ∀ b, cls.Has b → P b := by
  intro b hb
  have hmm : Matches ({} : LookMatcher) ⟨[b].toArray⟩ 0 ⟨.class (.bytes cls), Properties.empty⟩ 0 (0 + 1) :=
    .classBytes cls _ 0 b (bytesAt_self [b]) hb
  obtain ⟨x, hx, hmx⟩ := hm _ _ _ _ _ hmm
  exact bytes_of_matches P (hall x hx) hmx [b] (bytesAt_self _) (Nat.le_refl _) b (List.mem_singleton_self b)

/-- A class that matches what some member of `hirs` matches has `HirBytes` if the members do. -/
theorem class_matches_of (cls : Class) (hc : cls.Canon) (hirs : Array Hir)
    (H : ∀ (lm : LookMatcher) (hay : ByteArray) (hs s e : Nat),
      Matches lm hay hs (Hir.class cls) s e ↔ ∃ x ∈ hirs.toList, Matches lm hay hs x s e) :
    ∀ (lm : LookMatcher) (hay : ByteArray) (hs s e : Nat),
      Matches lm hay hs ⟨.class cls, Properties.empty⟩ s e → ∃ x ∈ hirs.toList, Matches lm hay hs x s e := by
  intro lm hay hs s e hm
  rw [matches_class_props _ _ (Properties.class cls)] at hm
  exact (H lm hay hs s e).mp (((class_spec cls hc).2 lm hay hs s e).mpr hm)

theorem singletonChars_canon (chars : Array Char) :
    Class.Canon (.unicode (.new (chars.map fun ch => ⟨ch, ch⟩))) := by
  have hv : ValidU (chars.map fun ch => (⟨ch, ch⟩ : ClassUnicodeRange)) := by
    intro r hr
    simp only [Array.toList_map, List.mem_map] at hr
    obtain ⟨ch, -, rfl⟩ := hr
    exact Char.le_refl _
  exact canonU_new _ hv

theorem singletonBytes_canon (bs : Array UInt8) :
    Class.Canon (.bytes (.new (bs.map fun b => ⟨b, b⟩))) := by
  have hv : ValidB (bs.map fun b => (⟨b, b⟩ : ClassBytesRange)) := by
    intro r hr
    simp only [Array.toList_map, List.mem_map] at hr
    obtain ⟨b, -, rfl⟩ := hr
    exact UInt8.le_refl _
  exact canonB_new _ hv

/-- A class built by the alternation of `hirs` has `HirBytes`. -/
theorem class_bytes_of (P : UInt8 → Prop) (cls : Class) (hc : cls.Canon) (hirs : Array Hir)
    (hall : ∀ x ∈ hirs.toList, HirBytes P x)
    (hm : ∀ (lm : LookMatcher) (hay : ByteArray) (hs s e : Nat),
      Matches lm hay hs ⟨.class cls, Properties.empty⟩ s e → ∃ x ∈ hirs.toList, Matches lm hay hs x s e) :
    HirBytes P (Hir.class cls) := by
  refine hirBytes_class_aux P cls hc ?_
  cases cls with
  | unicode c => exact hasU_bytes P c hirs hall hm
  | bytes c => exact hasB_bytes P c hirs hall hm

theorem aStep_loop_bytes (P : UInt8 → Prop) (l : List Hir) (hl : ∀ x ∈ l, HirBytes P x) :
    ∀ (acc : Array Hir), (∀ x ∈ acc.toList, HirBytes P x) →
      ∀ x ∈ (forIn (m := Id) l acc aStep).toList, HirBytes P x := by
  have := forIn_rel aStep (fun l b r => (∀ x ∈ l, HirBytes P x) → (∀ x ∈ b.toList, HirBytes P x) →
      ∀ x ∈ r.toList, HirBytes P x)
    (fun b _ hb => hb)
    (fun x xs b b' r hf hr hw hb => by
      obtain ⟨k, p⟩ := x
      have hxw := hw _ (List.mem_cons_self ..)
      have hrest : ∀ y ∈ xs, HirBytes P y := fun y hy => hw y (List.mem_cons_of_mem _ hy)
      have key : ∀ y ∈ b'.toList, HirBytes P y := by
        unfold aStep at hf
        split at hf
        · rename_i subs2 hk
          have hk' : k = HirKind.alternation subs2 := hk
          subst hk'
          cases hf
          cases hxw with
          | alternation _ _ hw2 =>
            intro y hy
            rw [Array.toList_append, List.mem_append] at hy
            rcases hy with hy | hy
            · exact hb y hy
            · exact hw2 y hy
        · cases hf
          intro y hy
          rw [Array.toList_push, List.mem_append] at hy
          rcases hy with hy | hy
          · exact hb y hy
          · rw [List.mem_singleton.mp hy]; exact hxw
      exact hr hrest key)
    (fun x xs b b' hd => by
      exfalso
      unfold aStep at hd
      split at hd <;> cases hd)
    l
  intro acc hb
  exact this acc hl hb

theorem aRest_bytes (P : UInt8 → Prop) (fuel : Nat) (new : Array Hir) (hw : ∀ x ∈ new.toList, x.WF)
    (hP : ∀ x ∈ new.toList, HirBytes P x)
    (hl : ∀ r, liftCommonPrefixGo fuel new = some r → HirBytes P r) : HirBytes P (aRest fuel new) := by
  unfold aRest
  by_cases h0 : (new.size == 0) = true
  · simp only [h0, ite_true]
    exact hirBytes_fail P
  · simp only [h0, Bool.false_eq_true, ite_false]
    by_cases h1 : (new.size == 1) = true
    · simp only [h1, ite_true]
      have hsz : new.size = 1 := by simpa using h1
      exact hP _ (getElem!_mem new 0 (by omega))
    · simp only [h1, Bool.false_eq_true, ite_false]
      rcases hc : singletonChars new with _ | chars
      · rcases hb : singletonBytes new with _ | bs
        · rcases hcc : classChars new with _ | cls
          · rcases hcb : classBytes new with _ | cls
            · rcases hlf : liftCommonPrefixGo fuel new with _ | r
              · exact HirBytes.alternation _ _ hP
              · exact hl r hlf
            · obtain ⟨hcan, hm⟩ := classBytes_spec new hw cls hcb
              exact class_bytes_of P cls hcan new hP (fun lm hay hs s e h => (hm lm hay hs s e).mp h)
          · obtain ⟨hcan, hm⟩ := classChars_spec new hw cls hcc
            exact class_bytes_of P cls hcan new hP (fun lm hay hs s e h => (hm lm hay hs s e).mp h)
        · exact class_bytes_of P _ (singletonBytes_canon bs) new hP
            (class_matches_of _ (singletonBytes_canon bs) new (singletonBytes_class new bs hb).2)
      · exact class_bytes_of P _ (singletonChars_canon chars) new hP
          (class_matches_of _ (singletonChars_canon chars) new (singletonChars_class new chars hc).2)

theorem lift_bytes (P : UInt8 → Prop) (fuel : Nat)
    (ih : ∀ subs : Array Hir, (∀ x ∈ subs.toList, x.WF) → (∀ x ∈ subs.toList, HirBytes P x) →
      HirBytes P (alternationGo fuel subs))
    (hirs : Array Hir) (hwf : ∀ x ∈ hirs.toList, x.WF) (hP : ∀ x ∈ hirs.toList, HirBytes P x) (r : Hir)
    (h : liftCommonPrefixGo (fuel + 1) hirs = some r) : HirBytes P r := by
  obtain ⟨first, p0, len, hk0, hsz, hne, hI, G, hG, rfl⟩ := lift_deconstruct fuel hirs r h
  have hl : hirs.toList = (⟨.concat first, p0⟩ : Hir) :: hirs.toList.drop 1 := by
    have e := @List.getElem_cons_drop _ hirs.toList 0 (by simp; omega)
    have e2 : hirs.toList[0]'(by simp; omega) = hirs[0]! := by
      rw [getElem!_pos hirs 0 (by omega)]; rfl
    rw [e2, hk0] at e
    simpa using e.symm
  have hfirstw : (⟨.concat first, p0⟩ : Hir).WF := hwf _ (by rw [hl]; exact List.mem_cons_self ..)
  have hfirstP : HirBytes P ⟨.concat first, p0⟩ := hP _ (by rw [hl]; exact List.mem_cons_self ..)
  have hall : ∀ x ∈ hirs.toList, ∃ xs p, x = ⟨.concat xs, p⟩ := by
    intro x hx
    rw [hl] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨first, p0, rfl⟩
    · obtain ⟨xs, p, rfl, -⟩ := hI.2 x hx
      exact ⟨xs, p, rfl⟩
  have hmapmem : ∀ y ∈ (hirs.map G).toList,
      ∃ x ∈ hirs.toList, ∃ xs p, x = ⟨.concat xs, p⟩ ∧ y = concat (xs.extract len) := by
    intro y hy
    simp only [Array.toList_map, List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨xs, p, rfl⟩ := hall x hx
    exact ⟨_, hx, xs, p, rfl, hG xs p⟩
  have hsufw : ∀ y ∈ (hirs.map G).toList, y.WF := by
    intro y hy
    obtain ⟨x, hx, xs, p, rfl, rfl⟩ := hmapmem y hy
    exact (concat_elem_spec xs p (hwf _ hx) len).1
  have hsufP : ∀ y ∈ (hirs.map G).toList, HirBytes P y := by
    intro y hy
    obtain ⟨x, hx, xs, p, rfl, rfl⟩ := hmapmem y hy
    have hwx := hwf _ hx
    have hPx := hP _ hx
    cases hwx with
    | concat _ hw =>
      cases hPx with
      | concat _ _ hp =>
        refine hirBytes_concat P _ ?_ ?_
        · intro z hz
          rw [extract_toList_drop] at hz
          exact hw z (List.mem_of_mem_drop hz)
        · intro z hz
          rw [extract_toList_drop] at hz
          exact hp z (List.mem_of_mem_drop hz)
  have halt_wf := (alternationGo_spec fuel _ hsufw).1
  have halt_P := ih _ hsufw hsufP
  generalize alternationGo fuel (hirs.map G) = alt at halt_wf halt_P ⊢
  have hfw : ∀ y ∈ ((first.extract 0 len).push alt).toList, y.WF := by
    intro y hy
    rw [Array.toList_push, List.mem_append, extract_toList_take first len hI.1] at hy
    rcases hy with hy | hy
    · cases hfirstw with
      | concat _ hw => exact hw y (List.mem_of_mem_take hy)
    · rw [List.mem_singleton.mp hy]; exact halt_wf
  have hfP : ∀ y ∈ ((first.extract 0 len).push alt).toList, HirBytes P y := by
    intro y hy
    rw [Array.toList_push, List.mem_append, extract_toList_take first len hI.1] at hy
    rcases hy with hy | hy
    · cases hfirstP with
      | concat _ _ hp => exact hp y (List.mem_of_mem_take hy)
    · rw [List.mem_singleton.mp hy]; exact halt_P
  exact hirBytes_concat P _ hfw hfP

theorem altGo_bytes (P : UInt8 → Prop) : ∀ (fuel : Nat) (subs : Array Hir),
    (∀ x ∈ subs.toList, x.WF) → (∀ x ∈ subs.toList, HirBytes P x) → HirBytes P (alternationGo fuel subs) := by
  intro fuel
  induction fuel with
  | zero =>
    intro subs hwf hP
    rw [alternationGo_eq]
    obtain ⟨hw, -⟩ := aStep_loop subs.toList hwf [] #[] (by intro x hx; simp at hx)
      (fun lm hay hs s e => by simp)
    exact aRest_bytes P 0 _ hw (aStep_loop_bytes P subs.toList hP #[] (by intro x hx; simp at hx))
      (fun r hr => by rw [lift_zero] at hr; cases hr)
  | succ f ih =>
    intro subs hwf hP
    rw [alternationGo_eq]
    obtain ⟨hw, -⟩ := aStep_loop subs.toList hwf [] #[] (by intro x hx; simp at hx)
      (fun lm hay hs s e => by simp)
    have hP' := aStep_loop_bytes P subs.toList hP #[] (by intro x hx; simp at hx)
    exact aRest_bytes P (f + 1) _ hw hP' (fun r hr => lift_bytes P f ih _ hw hP' r hr)

theorem hirBytes_alternation (P : UInt8 → Prop) (subs : Array Hir) (hwf : ∀ x ∈ subs.toList, x.WF)
    (h : ∀ x ∈ subs.toList, HirBytes P x) : HirBytes P (Hir.alternation subs) := by
  exact altGo_bytes P _ subs hwf h

/-- info: 'Leangrep.GrepRegex.hirBytes_alternation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hirBytes_alternation

theorem hirBytes_class (P : UInt8 → Prop) (cls : Hir.Class) (hc : cls.Canon)
    (h : match cls with
      | .bytes c => ∀ b, c.Has b → P b
      | .unicode c => ∀ ch, c.Has ch → ∀ x ∈ String.utf8EncodeChar ch, P x) :
    HirBytes P (Hir.class cls) := by
  exact hirBytes_class_aux P cls hc h

/-- info: 'Leangrep.GrepRegex.hirBytes_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hirBytes_class

theorem hirBytes_repetition (P : UInt8 → Prop) (rep : Repetition) (h : HirBytes P rep.sub) :
    HirBytes P (Hir.repetition rep) := by
  unfold Hir.repetition
  generalize hr : (if rep.sub.props.maximumLen == some 0 then
      { rep with min := min rep.min 1, max := some (match rep.max with
                                                      | some n => min n 1
                                                      | none => 1) }
    else rep) = rep'
  have hs : rep'.sub = rep.sub := by
    rw [← hr]; split <;> rfl
  dsimp only
  split
  · exact hirBytes_empty P
  · split
    · rw [hs]; exact h
    · exact HirBytes.repetition _ _ (by rw [hs]; exact h)

/-- info: 'Leangrep.GrepRegex.hirBytes_repetition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hirBytes_repetition

end Leangrep.GrepRegex
