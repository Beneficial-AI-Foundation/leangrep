import PROOF.LeangrepProofs.RegexAutomata.Hybrid.Dfa

/-!
# Every prefilter reads only the span it is given (moved from `GrepRegex/FoldMatches.lean`, PLAN.md P21.20)

A prefilter's search of the copy `a[..e]` is its search of `a` for a span ending at `e` (`Choice.find_extract`), when
it is `Util.Prefilter.Choice.isLocal` on `a`: `findByte_cut` (memchr, memchr2, memchr3), `byteSetFind_cut`,
`memmemFind_cut` (the one-byte search, the rare-byte prefilter `prefilterFind_cut` and the loops of Two-Way, private in
`Leangrep/Memchr.lean`, reached through the `memTW.*` aliases), `rabinKarpFindAt_cut`, `findAtSkip_cut` (the Lean body
of Teddy) and `ahoCorasickFind_cut` (for every automaton). P21.12 and P21.17 proved them in
`GrepRegex/FoldMatches.lean` for the matcher's override; P21.20 moved them here, below the lazy DFA's proofs, which
read them for the end of `Input` (`Hybrid/SearchEnd.lean`). `find_cut` stays in `FoldMatches.lean`, from
`Choice.find_extract`. Names, statements and axiom guards are unchanged.
-/

namespace Leangrep.GrepRegex
open Leangrep.RegexAutomata

/-! ## Every prefilter reads only its span -/

private theorem getElem!_extract (a : ByteArray) (e i : Nat) (hi : i < e) (he : e ≤ a.size) :
    (a.extract 0 e)[i]! = a[i]! := by
  have h1 : i < (a.extract 0 e).size := by rw [ByteArray.size_extract]; omega
  rw [getElem!_pos (a.extract 0 e) i h1, getElem!_pos a i (by omega), ByteArray.getElem_extract h1]
  simp

private theorem uget_cut (a : ByteArray) (e : Nat) (i : USize) (h1 : i.toNat < (a.extract 0 e).size)
    (h2 : i.toNat < a.size) : (a.extract 0 e).uget i h1 = a.uget i h2 := by
  show (a.extract 0 e)[i.toNat] = a[i.toNat]
  rw [ByteArray.getElem_extract]
  simp

private theorem findByteFrom_cut (p : UInt8 → Bool) (a : ByteArray) (e : Nat)
    (stop : USize) (h1 : stop.toNat ≤ (a.extract 0 e).size) (h2 : stop.toNat ≤ a.size) :
    ∀ i : USize, Memchr.findByteFrom p (a.extract 0 e) i stop h1 = Memchr.findByteFrom p a i stop h2 := by
  intro i
  induction i using Memchr.findByteFrom.induct p (a.extract 0 e) stop h1 with
  | case1 i hi hp =>
    conv => lhs; rw [Memchr.findByteFrom]
    conv => rhs; rw [Memchr.findByteFrom]
    have hi' := (USize.lt_iff_toNat_lt).mp hi
    rw [uget_cut a e i _ (by omega)] at hp
    simp only [hi, dite_true, uget_cut a e i _ (by omega : i.toNat < a.size), hp, ite_true]
  | case2 i hi hp ih =>
    conv => lhs; rw [Memchr.findByteFrom]
    conv => rhs; rw [Memchr.findByteFrom]
    have hi' := (USize.lt_iff_toNat_lt).mp hi
    rw [uget_cut a e i _ (by omega)] at hp
    simp only [hi, dite_true, uget_cut a e i _ (by omega : i.toNat < a.size), hp, Bool.false_eq_true, ite_false]
    exact ih
  | case3 i hi =>
    conv => lhs; rw [Memchr.findByteFrom]
    conv => rhs; rw [Memchr.findByteFrom]
    simp [hi]

/-- `findByte` of `a[..e]` over `[start, e)` is `findByte` of `a` over the same range. -/
theorem findByte_cut (p : UInt8 → Bool) (a : ByteArray) (start e : Nat) (he : e ≤ a.size) :
    Memchr.findByte p (a.extract 0 e) start e = Memchr.findByte p a start e := by
  have hs : (a.extract 0 e).size = e := by rw [ByteArray.size_extract]; omega
  have hle : e.toUSize.toNat ≤ e := by simp only [Nat.toUSize_eq, USize.toNat_ofNat']; exact Nat.mod_le _ _
  unfold Memchr.findByte Memchr.clamp
  simp only [hs, Nat.min_self, Nat.min_eq_left he]
  rw [dite_eq_left (hs ▸ hle), dite_eq_left (Nat.le_trans hle he)]
  rw [findByteFrom_cut p a e]

/-- `byteSetFind` of `a[..e]` over `[start, stop)`, `stop ≤ e`, is `byteSetFind` of `a`. -/
theorem byteSetFind_cut (set a : ByteArray) (e : Nat) (he : e ≤ a.size) :
    ∀ (n start stop : Nat), stop - start = n → stop ≤ e →
      Util.Prefilter.Choice.byteSetFind set (a.extract 0 e) start stop =
        Util.Prefilter.Choice.byteSetFind set a start stop := by
  intro n
  induction n with
  | zero =>
    intro start stop hn hs
    conv => lhs; rw [Util.Prefilter.Choice.byteSetFind]
    conv => rhs; rw [Util.Prefilter.Choice.byteSetFind]
    simp [show ¬ start < stop by omega]
  | succ n ih =>
    intro start stop hn hs
    conv => lhs; rw [Util.Prefilter.Choice.byteSetFind]
    conv => rhs; rw [Util.Prefilter.Choice.byteSetFind]
    have hlt : start < stop := by omega
    simp only [hlt, ite_true, getElem!_extract a e start (by omega) he]
    rw [ih (start + 1) stop (by omega) hs]

/-! ### memmem: the one-byte search, the rare-byte prefilter and Two-Way -/

/- FRAGILE: this `run_cmd` reaches into the port's PRIVATE constants `matchRight`, `findSmall.left` and `findLarge.leftOk`
of `Leangrep.Memchr.memmem.TwoWay` and `preFind` of `Leangrep.Memchr.memmem` (`Leangrep/Memchr.lean`) by their mangled
names (`_private.CODE.Leangrep.Memchr.0.…`) and gives them the aliases `memTW.*`, next to the ones
`LeangrepProofs/RegexAutomata/Hybrid/Dfa.lean` adds (`memTW.findSmall`, `memTW.findLarge`, `memTW.smallStep`,
`memTW.largeStep`, `memTW.smallStep_ge`, `memTW.largeStep_ge`, `memTW.matchRight_ge`), which this file reuses. Why:
`twoWayFind_cut` needs an induction on the loops of `TwoWay.find`, and no public lemma about them exists. Failure mode: a
rename or a change of privacy in `Leangrep/Memchr.lean` turns the `memTW.*` names into a build error here, not a wrong
proof. -/
open Lean Elab Command in
run_cmd do
  let pfx := Name.mkNum (`_private.CODE.Leangrep.Memchr) 0
  for n in [`matchRight, `findSmall.left, `findLarge.leftOk] do
    modifyEnv fun env => addAlias env (`memTW ++ n) (pfx ++ `Leangrep.Memchr.memmem.TwoWay ++ n)
  modifyEnv fun env => addAlias env `memTW.preFind (pfx ++ `Leangrep.Memchr.memmem.preFind)

private theorem memchr_cut (b : UInt8) (a : ByteArray) (start e : Nat) (he : e ≤ a.size) :
    Memchr.memchr b (a.extract 0 e) start e = Memchr.memchr b a start e := by
  simp only [Memchr.memchr, findByte_cut _ a start e he]

open Memchr.memmem in
private theorem prefilterGo_cut (pf : Prefilter) (a : ByteArray) (e pos : Nat) (he : e ≤ a.size) :
    ∀ (k i : Nat), e - i = k → Prefilter.find.go pf (a.extract 0 e) pos e i = Prefilter.find.go pf a pos e i := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro i hk
    conv => lhs; rw [Prefilter.find.go]
    conv => rhs; rw [Prefilter.find.go]
    by_cases hi : i < e
    · simp only [hi, ↓reduceIte, memchr_cut _ a i e he]
      cases Memchr.memchr pf.byte1 a i e with
      | none => rfl
      | some found =>
        dsimp only
        by_cases h1 : found < pos + pf.index1
        · simp only [h1, ↓reduceIte]
          exact ih _ (by omega) _ rfl
        · simp only [h1, ↓reduceIte]
          by_cases h2 : found - pf.index1 + pf.index2 < e
          · rw [getElem!_extract a e _ h2 he]
            split
            · rfl
            · exact ih _ (by omega) _ rfl
          · simp only [h2, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            exact ih _ (by omega) _ rfl
    · simp only [hi, ↓reduceIte]

/-- memmem's rare-byte prefilter on the copy `a[..e]`, up to `e`, is the prefilter on `a`. -/
theorem prefilterFind_cut (pf : Memchr.memmem.Prefilter) (a : ByteArray) (pos e : Nat) (he : e ≤ a.size) :
    pf.find (a.extract 0 e) pos e = pf.find a pos e := by
  unfold Memchr.memmem.Prefilter.find
  exact prefilterGo_cut pf a e pos he _ pos rfl

/-- info: 'Leangrep.GrepRegex.prefilterFind_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prefilterFind_cut

private theorem matchRight_cut (a needle : ByteArray) (e pos : Nat) (he : e ≤ a.size) (hp : pos + needle.size ≤ e) :
    ∀ (k i : Nat), needle.size - i = k →
      memTW.matchRight (a.extract 0 e) needle pos i = memTW.matchRight a needle pos i := by
  intro k
  induction k with
  | zero =>
    intro i hk
    conv => lhs; rw [memTW.matchRight]
    conv => rhs; rw [memTW.matchRight]
    simp [show ¬ i < needle.size by omega]
  | succ k ih =>
    intro i hk
    conv => lhs; rw [memTW.matchRight]
    conv => rhs; rw [memTW.matchRight]
    rw [getElem!_extract a e (pos + i) (by omega) he, ih (i + 1) (by omega)]

private theorem left_cut (a needle : ByteArray) (e pos shift : Nat) (he : e ≤ a.size)
    (hp : pos + needle.size ≤ e) :
    ∀ j, j < needle.size →
      memTW.findSmall.left (a.extract 0 e) needle pos shift j = memTW.findSmall.left a needle pos shift j := by
  intro j
  induction j with
  | zero =>
    intro hj
    conv => lhs; rw [memTW.findSmall.left]
    conv => rhs; rw [memTW.findSmall.left]
    simp
  | succ j ih =>
    intro hj
    conv => lhs; rw [memTW.findSmall.left]
    conv => rhs; rw [memTW.findSmall.left]
    rw [getElem!_extract a e (pos + (j + 1)) (by omega) he]
    simp only [Nat.add_sub_cancel, ih (by omega)]

private theorem leftOk_cut (a needle : ByteArray) (e pos : Nat) (he : e ≤ a.size) (hp : pos + needle.size ≤ e) :
    ∀ j, j ≤ needle.size →
      memTW.findLarge.leftOk (a.extract 0 e) needle pos j = memTW.findLarge.leftOk a needle pos j := by
  intro j
  induction j with
  | zero => intro; simp only [memTW.findLarge.leftOk]
  | succ j ih =>
    intro hj
    simp only [memTW.findLarge.leftOk, getElem!_extract a e (pos + j) (by omega) he, ih (by omega)]

open Memchr.memmem in
private theorem smallStep_cut (tw : TwoWay) (pre : Option Prefilter) (a : ByteArray) (e pos shift : Nat)
    (ps : PrefilterState) (he : e ≤ a.size) :
    memTW.smallStep tw pre (a.extract 0 e) e pos shift ps = memTW.smallStep tw pre a e pos shift ps := by
  simp only [memTW.smallStep, memTW.preFind, prefilterFind_cut _ a pos e he]

open Memchr.memmem in
private theorem largeStep_cut (pre : Option Prefilter) (a : ByteArray) (e pos : Nat)
    (ps : PrefilterState) (he : e ≤ a.size) :
    memTW.largeStep pre (a.extract 0 e) e pos ps = memTW.largeStep pre a e pos ps := by
  simp only [memTW.largeStep, memTW.preFind, prefilterFind_cut _ a pos e he]

open Memchr.memmem in
private theorem smallStep_shift {tw : TwoWay} {pre : Option Prefilter} {hay : ByteArray}
    {stop pos shift pos' shift' i : Nat} {ps ps' : PrefilterState}
    (h : memTW.smallStep tw pre hay stop pos shift ps = some (pos', shift', i, ps')) :
    shift' = 0 ∨ shift' = shift := by
  simp only [memTW.smallStep, memTW.preFind] at h
  repeat' split at h
  all_goals simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  all_goals omega

open Memchr.memmem in
private theorem findSmall_cut (tw : TwoWay) (pre : Option Prefilter) (a needle : ByteArray) (e period : Nat)
    (hn : 0 < needle.size) (hp : 0 < period) (he : e ≤ a.size) (hc : tw.criticalPos < needle.size) :
    ∀ (m pos shift : Nat) (ps : PrefilterState), e + 1 - pos ≤ m → shift < needle.size →
      memTW.findSmall tw pre (a.extract 0 e) needle e period pos shift ps hn hp =
        memTW.findSmall tw pre a needle e period pos shift ps hn hp := by
  intro m
  induction m with
  | zero =>
    intro pos shift ps hm hsh
    conv => lhs; rw [memTW.findSmall]
    conv => rhs; rw [memTW.findSmall]
    simp [show ¬ pos + needle.size ≤ e by omega]
  | succ m ih =>
    intro pos shift ps hm hsh
    conv => lhs; rw [memTW.findSmall]
    conv => rhs; rw [memTW.findSmall]
    by_cases hc0 : pos + needle.size ≤ e
    · simp only [hc0, ↓reduceIte]
      split
      · rename_i hs1
        rw [smallStep_cut tw pre a e pos shift ps he] at hs1
        split
        · rfl
        · rename_i hs2; rw [hs1] at hs2; cases hs2
      · rename_i pos1 shift1 i1 ps1 hs1
        rw [smallStep_cut tw pre a e pos shift ps he] at hs1
        symm
        split
        · rename_i hs2; rw [hs1] at hs2; cases hs2
        · rename_i pos2 shift2 i2 ps2 hs2
          rw [hs1] at hs2
          simp only [Option.some.injEq, Prod.mk.injEq] at hs2
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hs2
          obtain ⟨hp1, hci⟩ := memTW.smallStep_ge hs1
          have hsh1 := smallStep_shift hs1
          by_cases hgt : pos1 + needle.size > e
          · simp only [hgt, ↓reduceIte]
          · simp only [hgt, ↓reduceIte]
            have hle : pos1 + needle.size ≤ e := by omega
            have hmr := memTW.matchRight_ge a needle pos1 i1
            rw [getElem!_extract a e (pos1 + needle.size - 1) (by omega) he,
              matchRight_cut a needle e pos1 he hle _ i1 rfl,
              left_cut a needle e pos1 shift1 he hle _ hc,
              getElem!_extract a e (pos1 + shift1) (by omega) he]
            rw [ih _ _ _ (by omega) hn, ih _ _ _ (by omega) hn, ih _ _ _ (by omega) (by omega)]
    · simp only [hc0, ↓reduceIte]

open Memchr.memmem in
private theorem findLarge_cut (tw : TwoWay) (pre : Option Prefilter) (a needle : ByteArray) (e shift : Nat)
    (hn : 0 < needle.size) (hs : 0 < shift) (he : e ≤ a.size) (hc : tw.criticalPos < needle.size) :
    ∀ (m pos : Nat) (ps : PrefilterState), e + 1 - pos ≤ m →
      memTW.findLarge tw pre (a.extract 0 e) needle e shift pos ps hn hs =
        memTW.findLarge tw pre a needle e shift pos ps hn hs := by
  intro m
  induction m with
  | zero =>
    intro pos ps hm
    conv => lhs; rw [memTW.findLarge]
    conv => rhs; rw [memTW.findLarge]
    simp [show ¬ pos + needle.size ≤ e by omega]
  | succ m ih =>
    intro pos ps hm
    conv => lhs; rw [memTW.findLarge]
    conv => rhs; rw [memTW.findLarge]
    by_cases hc0 : pos + needle.size ≤ e
    · simp only [hc0, ↓reduceIte]
      split
      · rename_i hs1
        rw [largeStep_cut pre a e pos ps he] at hs1
        split
        · rfl
        · rename_i hs2; rw [hs1] at hs2; cases hs2
      · rename_i pos1 ps1 hs1
        rw [largeStep_cut pre a e pos ps he] at hs1
        symm
        split
        · rename_i hs2; rw [hs1] at hs2; cases hs2
        · rename_i pos2 ps2 hs2
          rw [hs1] at hs2
          simp only [Option.some.injEq, Prod.mk.injEq] at hs2
          obtain ⟨rfl, rfl⟩ := hs2
          have hp1 := memTW.largeStep_ge hs1
          by_cases hgt : pos1 + needle.size > e
          · simp only [hgt, ↓reduceIte]
          · simp only [hgt, ↓reduceIte]
            have hle : pos1 + needle.size ≤ e := by omega
            have hmr := memTW.matchRight_ge a needle pos1 tw.criticalPos
            rw [getElem!_extract a e (pos1 + needle.size - 1) (by omega) he,
              matchRight_cut a needle e pos1 he hle _ _ rfl,
              leftOk_cut a needle e pos1 he hle _ (by omega)]
            rw [ih _ _ (by omega), ih _ _ (by omega), ih _ _ (by omega)]
    · simp only [hc0, ↓reduceIte]

open Memchr.memmem in
private theorem twoWayFind_cut (tw : TwoWay) (pre : Option Prefilter) (a needle : ByteArray) (start e : Nat)
    (he : e ≤ a.size) (hc : tw.criticalPos < needle.size) :
    tw.find pre (a.extract 0 e) needle start e = tw.find pre a needle start e := by
  unfold TwoWay.find
  by_cases hn : needle.size = 0
  · simp only [hn, ↓reduceDIte]
  · simp only [hn, ↓reduceDIte]
    cases tw.shift with
    | small period =>
      dsimp only
      by_cases hp : 0 < period
      · simp only [hp, ↓reduceDIte]
        exact findSmall_cut tw pre a needle e period _ hp he hc _ _ _ _ (Nat.le_refl _) (by omega)
      · simp only [hp, ↓reduceDIte]
    | large shift =>
      dsimp only
      by_cases hs : 0 < shift
      · simp only [hs, ↓reduceDIte]
        exact findLarge_cut tw pre a needle e shift _ hs he hc _ _ _ (Nat.le_refl _)
      · simp only [hs, ↓reduceDIte]

/-- A memmem finder's search of the copy `a[..e]`, up to `e`, is its search of `a`, when its Two-Way critical
position is inside its needle (`RegexMatcher.preLocal`). -/
theorem memmemFind_cut (f : Memchr.memmem.Finder) (a : ByteArray) (start e : Nat) (he : e ≤ a.size)
    (hc : ∀ tw pre, f.kind = .twoWay tw pre → tw.criticalPos < f.needle.size) :
    f.find (a.extract 0 e) start e = f.find a start e := by
  have hs : (a.extract 0 e).size = e := by rw [ByteArray.size_extract]; omega
  unfold Memchr.memmem.Finder.find Memchr.clamp
  simp only [hs, Nat.min_self, Nat.min_eq_left he]
  split
  · rfl
  · cases hk : f.kind with
    | empty => rfl
    | oneByte b => exact memchr_cut b a _ e he
    | twoWay tw pre => exact twoWayFind_cut tw pre a f.needle _ e he (hc tw pre hk)

/-- info: 'Leangrep.GrepRegex.memmemFind_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms memmemFind_cut

/-! ### Rabin-Karp: the rolling scan and the skip scan (Teddy's Lean body) -/

open AhoCorasick.Packed in
private theorem verify_cut (rk : RabinKarp) (id : Nat) (a : ByteArray) (e pos stop : Nat) (he : e ≤ a.size)
    (hs : stop ≤ e) : rk.verify id (a.extract 0 e) pos stop = rk.verify id a pos stop := by
  rw [verify_eq, verify_eq]
  by_cases h : pos + rk.patterns[id]!.size ≤ stop
  · simp only [h, decide_true, Bool.true_and]
    congr 1
    funext j hj
    rw [getElem!_extract a e (pos + j) (by omega) he]
  · simp only [h, decide_false, Bool.false_and]

open AhoCorasick.Packed in
private theorem checkBucketGo_cut (rk : RabinKarp) (hash : UInt64) (a : ByteArray) (e pos stop : Nat)
    (he : e ≤ a.size) (hs : stop ≤ e) (bucket : Array (UInt64 × Nat)) :
    ∀ (k i : Nat), bucket.size - i = k →
      RabinKarp.checkBucket.go rk hash (a.extract 0 e) pos stop bucket i =
        RabinKarp.checkBucket.go rk hash a pos stop bucket i := by
  intro k
  induction k with
  | zero =>
    intro i hk
    conv => lhs; rw [RabinKarp.checkBucket.go]
    conv => rhs; rw [RabinKarp.checkBucket.go]
    simp [show ¬ i < bucket.size by omega]
  | succ k ih =>
    intro i hk
    conv => lhs; rw [RabinKarp.checkBucket.go]
    conv => rhs; rw [RabinKarp.checkBucket.go]
    have hi : i < bucket.size := by omega
    simp only [hi, ↓reduceDIte, verify_cut rk _ a e pos stop he hs, ih (i + 1) (by omega)]

open AhoCorasick.Packed in
private theorem checkBucket_cut (rk : RabinKarp) (hash : UInt64) (a : ByteArray) (e pos stop : Nat)
    (he : e ≤ a.size) (hs : stop ≤ e) :
    rk.checkBucket hash (a.extract 0 e) pos stop = rk.checkBucket hash a pos stop := by
  unfold RabinKarp.checkBucket
  exact checkBucketGo_cut rk hash a e pos stop he hs _ _ 0 rfl

open AhoCorasick.Packed in
private theorem checkGroup_cut (rk : RabinKarp) (group : Array Nat) (a : ByteArray) (e pos stop : Nat)
    (he : e ≤ a.size) (hs : stop ≤ e) :
    ∀ (k i : Nat), group.size - i = k →
      rk.checkGroup group (a.extract 0 e) pos stop i = rk.checkGroup group a pos stop i := by
  intro k
  induction k with
  | zero =>
    intro i hk
    conv => lhs; rw [RabinKarp.checkGroup]
    conv => rhs; rw [RabinKarp.checkGroup]
    simp [show ¬ i < group.size by omega]
  | succ k ih =>
    intro i hk
    conv => lhs; rw [RabinKarp.checkGroup]
    conv => rhs; rw [RabinKarp.checkGroup]
    have hi : i < group.size := by omega
    simp only [hi, ↓reduceDIte, verify_cut rk _ a e pos stop he hs, ih (i + 1) (by omega)]

open AhoCorasick.Packed in
private theorem hashRange_cut (a : ByteArray) (e pos len : Nat) (he : e ≤ a.size) (hp : pos + len ≤ e) :
    RabinKarp.hashRange (a.extract 0 e) pos len = RabinKarp.hashRange a pos len := by
  have key : ∀ (k i : Nat) (h : UInt64), len - i = k →
      RabinKarp.hashRange.go (a.extract 0 e) pos len i h = RabinKarp.hashRange.go a pos len i h := by
    intro k
    induction k with
    | zero =>
      intro i h hk
      conv => lhs; rw [RabinKarp.hashRange.go]
      conv => rhs; rw [RabinKarp.hashRange.go]
      simp [show ¬ i < len by omega]
    | succ k ih =>
      intro i h hk
      conv => lhs; rw [RabinKarp.hashRange.go]
      conv => rhs; rw [RabinKarp.hashRange.go]
      have hi : i < len := by omega
      simp only [hi, ↓reduceIte, getElem!_extract a e (pos + i) (by omega) he]
      exact ih _ _ (by omega)
  unfold RabinKarp.hashRange
  exact key _ 0 0 rfl

open AhoCorasick.Packed in
private theorem findFrom_cut (rk : RabinKarp) (a : ByteArray) (e : Nat) (he : e ≤ a.size) :
    ∀ (k pos : Nat) (hash : UInt64), e - pos = k →
      rk.findFrom (a.extract 0 e) e pos hash = rk.findFrom a e pos hash := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro pos hash hk
    conv => lhs; rw [RabinKarp.findFrom]
    conv => rhs; rw [RabinKarp.findFrom]
    rw [checkBucket_cut rk hash a e pos e he (Nat.le_refl _)]
    cases rk.checkBucket hash a pos e with
    | some m => rfl
    | none =>
      dsimp only
      by_cases h : pos + rk.hashLen ≥ e
      · simp only [h, ↓reduceIte]
      · simp only [h, ↓reduceIte, getElem!_extract a e pos (by omega) he,
          getElem!_extract a e (pos + rk.hashLen) (by omega) he]
        exact ih _ (by omega) _ _ rfl

/-- The rolling Rabin-Karp scan of the copy `a[..e]`, up to `e`, is its scan of `a`. -/
theorem rabinKarpFindAt_cut (rk : AhoCorasick.Packed.RabinKarp) (a : ByteArray) (pos e : Nat) (he : e ≤ a.size) :
    rk.findAt (a.extract 0 e) pos e = rk.findAt a pos e := by
  have hs : (a.extract 0 e).size = e := by rw [ByteArray.size_extract]; omega
  unfold AhoCorasick.Packed.RabinKarp.findAt
  simp only [hs, Nat.min_self, Nat.min_eq_left he]
  by_cases h : pos + rk.hashLen > e
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]
    rw [hashRange_cut a e pos rk.hashLen he (by omega)]
    exact findFrom_cut rk a e he _ pos _ rfl

/-- info: 'Leangrep.GrepRegex.rabinKarpFindAt_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rabinKarpFindAt_cut

open AhoCorasick.Packed in
private theorem scanSet_cut (set a : ByteArray) (e : Nat) (hs : set.size = 256)
    (lim : USize) (h1 : lim.toNat ≤ (a.extract 0 e).size) (h2 : lim.toNat ≤ a.size) :
    ∀ (k : Nat) (i : USize), lim.toNat - i.toNat = k →
      RabinKarp.scanSet set (a.extract 0 e) i lim hs h1 = RabinKarp.scanSet set a i lim hs h2 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro i hk
    conv => lhs; rw [RabinKarp.scanSet]
    conv => rhs; rw [RabinKarp.scanSet]
    by_cases hi : i < lim
    · have hi' := USize.lt_iff_toNat_lt.mp hi
      have hsucc : (i + 1).toNat = i.toNat + 1 := by
        rw [USize.toNat_add]
        have h1' : (1 : USize).toNat = 1 := by simp
        rw [h1']
        exact Nat.mod_eq_of_lt (by have := lim.toNat_lt_size; have := USize.size_eq_two_pow; omega)
      simp only [hi, ↓reduceDIte, uget_cut a e i _ (by omega : i.toNat < a.size)]
      rw [ih _ (by omega) (i + 1) rfl]
    · simp only [hi, ↓reduceDIte]

open AhoCorasick.Packed in
private theorem candidate_cut (rk : RabinKarp) (s : RabinKarp.Skip) (a : ByteArray) (e pos : Nat) (b : UInt8)
    (he : e ≤ a.size) (hp : pos + rk.hashLen ≤ e) :
    rk.candidate s (a.extract 0 e) pos e b = rk.candidate s a pos e b := by
  unfold RabinKarp.candidate
  rw [hashRange_cut a e pos rk.hashLen he hp, checkBucket_cut rk _ a e pos e he (Nat.le_refl _),
    checkGroup_cut rk _ a e pos e he (Nat.le_refl _) _ 0 rfl]

open AhoCorasick.Packed in
private theorem findSkipFrom_cut (rk : RabinKarp) (s : RabinKarp.Skip) (a : ByteArray) (e : Nat) (lim : USize)
    (h1 : lim.toNat ≤ (a.extract 0 e).size) (h2 : lim.toNat ≤ a.size) (he : e ≤ a.size)
    (hhl : rk.hashLen ≤ e) (hlim : lim.toNat + rk.hashLen ≤ e + s.k + 1) (hle : lim.toNat ≤ e) :
    ∀ (k : Nat) (i : USize), lim.toNat - i.toNat = k →
      rk.findSkipFrom s (a.extract 0 e) e lim h1 i = rk.findSkipFrom s a e lim h2 i := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro i hk
    conv => lhs; rw [RabinKarp.findSkipFrom]
    conv => rhs; rw [RabinKarp.findSkipFrom]
    rw [scanSet_cut s.set a e s.hs lim h1 h2 _ i rfl]
    generalize hj : RabinKarp.scanSet s.set a i lim s.hs h2 = j
    by_cases hc : i ≤ j ∧ j < lim
    · simp only [hc, and_self, ↓reduceDIte]
      have hj1 := USize.le_iff_toNat_le.mp hc.1
      have hj2 := USize.lt_iff_toNat_lt.mp hc.2
      rw [getElem!_extract a e j.toNat (by omega) he, candidate_cut rk s a e _ _ he (by omega)]
      cases rk.candidate s a (j.toNat - s.k) e a[j.toNat]! with
      | some m => rfl
      | none =>
        dsimp only
        have hsucc : (j + 1).toNat = j.toNat + 1 := by
          rw [USize.toNat_add]
          have h1' : (1 : USize).toNat = 1 := by simp
          rw [h1']
          exact Nat.mod_eq_of_lt (by have := lim.toNat_lt_size; have := USize.size_eq_two_pow; omega)
        exact ih _ (by omega) _ rfl
    · simp only [hc, ↓reduceDIte]

/-- The skip scan (the Lean body of Teddy) of the copy `a[..e]`, up to `e`, is its scan of `a`, when the skip
table's offset is below the hash length and `a` has fewer than `USize.size` bytes (`RegexMatcher.preLocal`; every
table `Skip.new` builds: `Skip.new_wf`, and every haystack at run time). -/
theorem findAtSkip_cut (rk : AhoCorasick.Packed.RabinKarp) (s : AhoCorasick.Packed.RabinKarp.Skip) (a : ByteArray)
    (pos e : Nat) (he : e ≤ a.size) (hk : s.k < rk.hashLen) (hsz : a.size < USize.size) :
    rk.findAtSkip s (a.extract 0 e) pos e = rk.findAtSkip s a pos e := by
  have hs : (a.extract 0 e).size = e := by rw [ByteArray.size_extract]; omega
  unfold AhoCorasick.Packed.RabinKarp.findAtSkip
  simp only [hs, Nat.min_self, Nat.min_eq_left he, show e < USize.size by omega, hsz, ↓reduceIte]
  by_cases h : pos + rk.hashLen > e
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]
    have hlim : (e - rk.hashLen + s.k + 1).toUSize.toNat = e - rk.hashLen + s.k + 1 := by
      simp only [Nat.toUSize_eq, USize.toNat_ofNat']
      exact Nat.mod_eq_of_lt (by rw [← USize.size_eq_two_pow]; omega)
    have h1 : (e - rk.hashLen + s.k + 1).toUSize.toNat ≤ e := by omega
    have h1' : (e - rk.hashLen + s.k + 1).toUSize.toNat ≤ (a.extract 0 e).size := by rw [hs]; exact h1
    have h2 : (e - rk.hashLen + s.k + 1).toUSize.toNat ≤ a.size := Nat.le_trans h1 he
    simp only [h1, h2, ↓reduceDIte]
    exact findSkipFrom_cut rk s a e (e - rk.hashLen + s.k + 1).toUSize h1' h2 he (by omega) (by omega) h1 _ _ rfl

/-- info: 'Leangrep.GrepRegex.findAtSkip_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms findAtSkip_cut

/-! ### Aho-Corasick: the forward scan, for every automaton -/

private theorem findFwdGo_cut {A : Type} [AhoCorasick.Automaton A] (aut : A) (a : ByteArray) (e : Nat)
    (he : e ≤ a.size) (anchored : Bool) (start : Nat) :
    ∀ (k pos : Nat), e - pos = k → ∀ (sid : Nat) (mat : Option AhoCorasick.Packed.Match),
      AhoCorasick.findFwdGo aut (a.extract 0 e) anchored start e pos sid mat =
        AhoCorasick.findFwdGo aut a anchored start e pos sid mat := by
  intro k
  induction k with
  | zero =>
    intro pos hk sid mat
    conv => lhs; rw [AhoCorasick.findFwdGo]
    conv => rhs; rw [AhoCorasick.findFwdGo]
    simp [show ¬ pos < e by omega]
  | succ k ih =>
    intro pos hk sid mat
    conv => lhs; rw [AhoCorasick.findFwdGo]
    conv => rhs; rw [AhoCorasick.findFwdGo]
    have hp : pos < e := by omega
    simp only [hp, ↓reduceIte, getElem!_extract a e pos hp he, ih (pos + 1) (by omega)]

/-- An Aho-Corasick search of the copy `a[..e]`, up to `e`, is its search of `a`, for every automaton. -/
theorem ahoCorasickFind_cut (ac : AhoCorasick.AhoCorasick) (a : ByteArray) (start e : Nat) (he : e ≤ a.size) :
    ac.find (a.extract 0 e) start e = ac.find a start e := by
  have hs : (a.extract 0 e).size = e := by rw [ByteArray.size_extract]; omega
  cases ac with
  | noncontiguous n =>
    simp only [AhoCorasick.AhoCorasick.find, AhoCorasick.tryFindFwd, hs, Nat.min_self, Nat.min_eq_left he]
    split
    · rfl
    · exact findFwdGo_cut n a e he _ _ _ _ rfl _ _
  | dfa d =>
    simp only [AhoCorasick.AhoCorasick.find, AhoCorasick.tryFindFwd, hs, Nat.min_self, Nat.min_eq_left he]
    split
    · rfl
    · exact findFwdGo_cut d a e he _ _ _ _ rfl _ _

/-- info: 'Leangrep.GrepRegex.ahoCorasickFind_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ahoCorasickFind_cut

/-! ### Every prefilter -/

/-- A prefilter's search of the copy `a[..e]` is its search of `a`, for a span ending at `e`, when it is
`Util.Prefilter.Choice.isLocal` on `a` (PLAN.md P21.20: `find_cut`'s argument, without grep-matcher's `cutAt`). -/
theorem Choice.find_extract (c : Util.Prefilter.Choice) (a : ByteArray) (hc : c.isLocal a = true) (start e : Nat)
    (hlt : e < a.size) : c.find (a.extract 0 e) ⟨start, e⟩ = c.find a ⟨start, e⟩ := by
  have he : e ≤ a.size := Nat.le_of_lt hlt
  have hs : (a.extract 0 e).size = e := by rw [ByteArray.size_extract]; omega
  cases c with
  | memchr b => simp only [Util.Prefilter.Choice.find, Memchr.memchr, findByte_cut _ a start e he]
  | memchr2 b1 b2 => simp only [Util.Prefilter.Choice.find, Memchr.memchr2, findByte_cut _ a start e he]
  | memchr3 b1 b2 b3 => simp only [Util.Prefilter.Choice.find, Memchr.memchr3, findByte_cut _ a start e he]
  | byteSet set =>
    simp only [Util.Prefilter.Choice.find, hs, Nat.min_self, Nat.min_eq_left he]
    rw [byteSetFind_cut set a e he (e - start) start e rfl (Nat.le_refl _)]
  | memmem f =>
    simp only [Util.Prefilter.Choice.find]
    rw [memmemFind_cut f a start e he]
    intro tw pre hk
    simp only [Util.Prefilter.Choice.isLocal, hk, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact hc.2
  | rabinKarp rk skip =>
    cases skip with
    | none =>
      simp only [Util.Prefilter.Choice.find, hs, Nat.min_self, Nat.min_eq_left he]
      rw [rabinKarpFindAt_cut rk a start e he]
    | some sk =>
      simp only [Util.Prefilter.Choice.isLocal, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      have hsz : a.size < USize.size := by rw [← hc.1]; exact a.usize.toNat_lt_size
      simp only [Util.Prefilter.Choice.find, AhoCorasick.Packed.Teddy.find, hs, Nat.min_self,
        Nat.min_eq_left he]
      rw [findAtSkip_cut rk sk a start e he hc.2 hsz]
  | ahoCorasick ac rk =>
    simp only [Util.Prefilter.Choice.find, hs, Nat.min_self, Nat.min_eq_left he]
    rw [ahoCorasickFind_cut ac a start e he]

/-- info: 'Leangrep.GrepRegex.Choice.find_extract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Choice.find_extract

/-- A local prefilter's haystack can be indexed by a `USize`. -/
theorem Choice.isLocal_size (c : Util.Prefilter.Choice) (a : ByteArray) (hc : c.isLocal a = true) :
    a.size < USize.size := by
  unfold Util.Prefilter.Choice.isLocal at hc
  rw [Bool.and_eq_true, beq_iff_eq] at hc
  rw [← hc.1]; exact a.usize.toNat_lt_size

end Leangrep.GrepRegex
