import Leangrep.Globset
import LeangrepProofs.Basic

/-!
# Proofs about `Leangrep/Globset.lean` (PLAN.md P13.50 to P13.56)

The glob set's bookkeeping. Main theorem so far, in plain words:

* `addTo_getD`: `GlobSet.addTo m key i`, the function that files a glob's index under a key, pushes
  `i` onto the array of `key.toUTF8` and leaves every other key alone.

* `forIn'_range_yield`, `fileOne`, `fileAll`, `new_loop` (P13.51): `GlobSet.new`'s loop over the globs
  is a fold of `fileOne` over `List.range globs.size`; `new_loop` is the `rw` that finds it.
* `fileAll_lits` to `fileAll_regexes` (ten, one per table): what each table holds afterwards, the
  indices of the globs filed under each key, ascending (the array tables: the entries in order).

The `ByteArray` instances `Std.HashMap`'s lemmas ask for (`LawfulBEq`, `LawfulHashable`) are in
`LeangrepProofs/Basic.lean`.
-/

namespace Leangrep.Globset

theorem addTo_getD (m : Std.HashMap ByteArray (Array Nat)) (key : String) (i : Nat) (k : ByteArray) :
    (GlobSet.addTo m key i).getD k #[] = if key.toUTF8 = k then (m.getD k #[]).push i else m.getD k #[] := by
  unfold GlobSet.addTo
  rw [Std.HashMap.getD_alter]
  by_cases h : key.toUTF8 = k
  · subst h; simp [Std.HashMap.getD_eq_getD_getElem?]
  · have h' : ¬ (key.toUTF8 == k) = true := by simpa using h
    simp only [h', h, Bool.false_eq_true, ite_false]

/-- A `for h : i in [0:n]` loop whose body always yields is a fold over `List.range n`. -/
theorem forIn'_range_yield {m : Type → Type} [Monad m] [LawfulMonad m] {β : Type} (n : Nat) (init : β)
    (body : (i : Nat) → i ∈ [0:n] → β → m (ForInStep β)) (f : Nat → β → β)
    (hb : ∀ i h s, body i h s = pure (ForInStep.yield (f i s))) :
    forIn' [0:n] init body = pure (List.foldl (fun s i => f i s) init (List.range n)) := by
  have hbody : body = fun i h s => pure (ForInStep.yield (f i s)) := by
    funext i h s; exact hb i h s
  subst hbody
  simp only [Std.Legacy.Range.forIn'_eq_forIn'_range', Std.Legacy.Range.size, List.forIn'_pure_yield_eq_foldl]
  have : (n - 0 + 1 - 1) / 1 = n := by omega
  rw [this, List.foldl_attach (f := fun b x => f x b), List.range_eq_range']

abbrev Tables := Std.HashMap ByteArray (Array Nat) × Std.HashMap ByteArray (Array Nat) × Std.HashMap ByteArray (Array Nat) ×
  Array (ByteArray × Nat) × Array (ByteArray × Nat) × Std.HashMap ByteArray (Array (Nat × String)) ×
  Array (ByteArray × Nat) × Array (ByteArray × Nat) × Array (ByteArray × Nat × String) × Array (Nat × String)

def fileOne (g : Glob) (i : Nat) (s : Tables) : Tables :=
  match MatchStrategy.new g with
  | .literal lit => (GlobSet.addTo s.1 lit i, s.2)
  | .basenameLiteral lit => (s.1, GlobSet.addTo s.2.1 lit i, s.2.2)
  | .extension ext => (s.1, s.2.1, GlobSet.addTo s.2.2.1 ext i, s.2.2.2)
  | .prefix pre => (s.1, s.2.1, s.2.2.1, s.2.2.2.1.push (pre.toUTF8, i), s.2.2.2.2)
  | .suffix suffix component =>
    ((if component then GlobSet.addTo s.1 (suffix.drop 1).toString i else s.1), s.2.1, s.2.2.1, s.2.2.2.1,
      s.2.2.2.2.1.push (suffix.toUTF8, i), s.2.2.2.2.2)
  | .requiredExtension ext =>
    (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1,
      s.2.2.2.2.2.1.alter ext.toUTF8 (fun v => some ((v.getD #[]).push (i, g.regex))), s.2.2.2.2.2.2)
  | .basenamePrefix lit =>
    (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1.push (lit.toUTF8, i), s.2.2.2.2.2.2.2)
  | .basenameSuffix lit =>
    (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1,
      s.2.2.2.2.2.2.2.1.push (lit.toUTF8, i), s.2.2.2.2.2.2.2.2)
  | .component lit =>
    (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.1,
      s.2.2.2.2.2.2.2.2.1.push (lit.toUTF8, i, g.regex), s.2.2.2.2.2.2.2.2.2)
  | .regex =>
    (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.1,
      s.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.push (i, g.regex))

def fileAll (globs : Array Glob) : Tables :=
  List.foldl (fun s i => fileOne globs[i]! i s) (∅, ∅, ∅, #[], #[], ∅, #[], #[], #[], #[]) (List.range globs.size)

set_option linter.unusedVariables false in
/-- The `rw` that P13.52 starts from: in `GlobSet.new`'s unfolded definition the loop is found and the
side goal (the body always yields `fileOne`) is `cases` on the strategy. -/
theorem new_loop (globs : Array Glob) (set : GlobSet) (h : GlobSet.new globs = .ok set) (hne : globs.isEmpty = false) :
    True := by
  unfold GlobSet.new at h
  simp only [hne, Bool.false_eq_true, ite_false] at h
  rw [forIn'_range_yield globs.size _ _ (fun i s => fileOne globs[i]! i s)] at h
  · simp only [pure_bind] at h
    trivial
  · intro i hi s
    have hi' : i < globs.size := hi.2.1
    simp only [getElem!_pos globs i hi']
    unfold fileOne
    generalize MatchStrategy.new globs[i] = st
    cases st
    case suffix suf comp => cases comp <;> rfl
    all_goals rfl

/-- `fileAll` after the first `N` globs. -/
def fileN (globs : Array Glob) (N : Nat) : Tables :=
  List.foldl (fun s i => fileOne globs[i]! i s) (∅, ∅, ∅, #[], #[], ∅, #[], #[], #[], #[]) (List.range N)

theorem fileAll_eq_fileN (globs : Array Glob) : fileAll globs = fileN globs globs.size := rfl

theorem fileN_succ (globs : Array Glob) (N : Nat) :
    fileN globs (N + 1) = fileOne globs[N]! N (fileN globs N) := by
  simp [fileN, List.range_succ, List.foldl_append]

/-- `alter` that pushes onto the entry of `key`: what `getD` sees. -/
theorem alter_push_getD {α : Type} (m : Std.HashMap ByteArray (Array α)) (key : ByteArray) (x : α)
    (k : ByteArray) :
    (m.alter key fun v => some ((v.getD #[]).push x)).getD k #[] =
      if key = k then (m.getD k #[]).push x else m.getD k #[] := by
  rw [Std.HashMap.getD_alter]
  by_cases h : key = k
  · subst h; simp [Std.HashMap.getD_eq_getD_getElem?]
  · have h' : ¬ (key == k) = true := by simpa using h
    simp only [h', h, Bool.false_eq_true, ite_false]

/-- Filtering by a key and mapping is the `filterMap` that keeps an element when its key is `key`. -/
theorem filterMap_key {α : Type} (o : Nat → Option ByteArray) (v : Nat → α) (key : ByteArray) (l : List Nat) :
    (l.filterMap fun i => match o i with | some k => if k = key then some (v i) else none | none => none) =
      (l.filter fun i => match o i with | some k => decide (k = key) | none => false).map v := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filterMap_cons, List.filter_cons]
    rcases ho : o a with _ | k
    · simp [ih]
    · by_cases hk : k = key <;> simp [hk, ih]

/-- A table that is an array: it holds, in order, what the globs filed under it. -/
theorem arr_table {α : Type} (T : Tables → Array α) (ef : MatchStrategy → Glob → Nat → Option α)
    (hinit : T (∅, ∅, ∅, #[], #[], ∅, #[], #[], #[], #[]) = #[])
    (hstep : ∀ g i s, T (fileOne g i s) =
      match ef (MatchStrategy.new g) g i with | some x => (T s).push x | none => T s)
    (globs : Array Glob) (N : Nat) :
    (T (fileN globs N)).toList = (List.range N).filterMap fun i => ef (MatchStrategy.new globs[i]!) globs[i]! i := by
  induction N with
  | zero => simp [fileN, hinit]
  | succ N ih =>
    rw [fileN_succ, hstep, List.range_succ, List.filterMap_append]
    rcases ho : ef (MatchStrategy.new globs[N]!) globs[N]! N with _ | x
    · simpa [ho] using ih
    · simp [ho, ih]

/-- A table that is a map from keys to arrays: the entry of `key` holds, in order, what the globs
filed under `key`. -/
theorem map_table {α : Type} (T : Tables → Std.HashMap ByteArray (Array α))
    (kf : MatchStrategy → Option ByteArray) (vf : Glob → Nat → α)
    (hinit : T (∅, ∅, ∅, #[], #[], ∅, #[], #[], #[], #[]) = ∅)
    (hstep : ∀ g i s, T (fileOne g i s) =
      match kf (MatchStrategy.new g) with
      | some k => (T s).alter k fun v => some ((v.getD #[]).push (vf g i))
      | none => T s)
    (globs : Array Glob) (N : Nat) (key : ByteArray) :
    ((T (fileN globs N)).getD key #[]).toList =
      ((List.range N).filter fun i => match kf (MatchStrategy.new globs[i]!) with
        | some k => decide (k = key)
        | none => false).map fun i => vf globs[i]! i := by
  rw [← filterMap_key (fun i => kf (MatchStrategy.new globs[i]!)) (fun i => vf globs[i]! i)]
  induction N with
  | zero => simp [fileN, hinit]
  | succ N ih =>
    rw [fileN_succ, hstep, List.range_succ, List.filterMap_append]
    rcases ho : kf (MatchStrategy.new globs[N]!) with _ | k
    · simpa [ho] using ih
    · simp only [alter_push_getD]
      by_cases hk : k = key
      · simp [hk, ih, ho]
      · simp [hk, ih, ho]

/-- Each strategy case of `fileOne` (and of a table's key or entry function) by `rfl`, the `suffix`
case on its `Bool`. -/
local macro "strategy_cases" : tactic =>
  `(tactic| (generalize MatchStrategy.new _ = st; cases st <;> first | rfl | (rename_i c; cases c <;> rfl)))

def filedLiteral (globs : Array Glob) (key : ByteArray) : List Nat :=
  (List.range globs.size).filter fun i =>
    match MatchStrategy.new globs[i]! with
    | .literal lit => lit.toUTF8 = key
    | .suffix suf true => (suf.drop 1).toString.toUTF8 = key
    | _ => false

theorem fileAll_lits (globs : Array Glob) (key : ByteArray) :
    ((fileAll globs).1.getD key #[]).toList = filedLiteral globs key := by
  rw [fileAll_eq_fileN, map_table (fun t => t.1)
    (fun st => match st with
      | .literal l => some l.toUTF8
      | .suffix s true => some (s.drop 1).toString.toUTF8
      | _ => none)
    (fun _ i => i) rfl ?_ globs globs.size key]
  · simp only [filedLiteral, List.map_id']
    congr 1; funext i
    strategy_cases
  · intro g i s
    unfold fileOne
    strategy_cases

/-- info: 'Leangrep.Globset.fileAll_lits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fileAll_lits

theorem fileAll_baseLits (globs : Array Glob) (key : ByteArray) :
    ((fileAll globs).2.1.getD key #[]).toList =
      (List.range globs.size).filter fun i =>
        match MatchStrategy.new globs[i]! with
        | .basenameLiteral lit => lit.toUTF8 = key
        | _ => false := by
  rw [fileAll_eq_fileN, map_table (fun t => t.2.1)
    (fun st => match st with | .basenameLiteral l => some l.toUTF8 | _ => none)
    (fun _ i => i) rfl ?_ globs globs.size key]
  · simp only [List.map_id']
    congr 1; funext i
    strategy_cases
  · intro g i s
    unfold fileOne
    strategy_cases

/-- info: 'Leangrep.Globset.fileAll_baseLits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fileAll_baseLits

theorem fileAll_exts (globs : Array Glob) (key : ByteArray) :
    ((fileAll globs).2.2.1.getD key #[]).toList =
      (List.range globs.size).filter fun i =>
        match MatchStrategy.new globs[i]! with
        | .extension ext => ext.toUTF8 = key
        | _ => false := by
  rw [fileAll_eq_fileN, map_table (fun t => t.2.2.1)
    (fun st => match st with | .extension l => some l.toUTF8 | _ => none)
    (fun _ i => i) rfl ?_ globs globs.size key]
  · simp only [List.map_id']
    congr 1; funext i
    strategy_cases
  · intro g i s
    unfold fileOne
    strategy_cases

/-- info: 'Leangrep.Globset.fileAll_exts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fileAll_exts

theorem fileAll_prefixes (globs : Array Glob) :
    (fileAll globs).2.2.2.1.toList =
      (List.range globs.size).filterMap fun i =>
        match MatchStrategy.new globs[i]! with
        | .prefix pre => some (pre.toUTF8, i)
        | _ => none := by
  rw [fileAll_eq_fileN, arr_table (fun t => t.2.2.2.1)
    (fun st _ i => match st with | .prefix pre => some (pre.toUTF8, i) | _ => none) rfl ?_ globs globs.size]
  intro g i s
  unfold fileOne
  strategy_cases

/-- info: 'Leangrep.Globset.fileAll_prefixes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fileAll_prefixes

theorem fileAll_suffixes (globs : Array Glob) :
    (fileAll globs).2.2.2.2.1.toList =
      (List.range globs.size).filterMap fun i =>
        match MatchStrategy.new globs[i]! with
        | .suffix suf _ => some (suf.toUTF8, i)
        | _ => none := by
  rw [fileAll_eq_fileN, arr_table (fun t => t.2.2.2.2.1)
    (fun st _ i => match st with | .suffix suf _ => some (suf.toUTF8, i) | _ => none) rfl ?_ globs globs.size]
  intro g i s
  unfold fileOne
  strategy_cases

/-- info: 'Leangrep.Globset.fileAll_suffixes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fileAll_suffixes

theorem fileAll_requiredExts (globs : Array Glob) (key : ByteArray) :
    ((fileAll globs).2.2.2.2.2.1.getD key #[]).toList =
      ((List.range globs.size).filter fun i =>
        match MatchStrategy.new globs[i]! with
        | .requiredExtension ext => ext.toUTF8 = key
        | _ => false).map fun i => (i, globs[i]!.regex) := by
  rw [fileAll_eq_fileN, map_table (fun t => t.2.2.2.2.2.1)
    (fun st => match st with | .requiredExtension l => some l.toUTF8 | _ => none)
    (fun g i => (i, g.regex)) rfl ?_ globs globs.size key]
  · congr 2; funext i
    strategy_cases
  · intro g i s
    unfold fileOne
    strategy_cases

/-- info: 'Leangrep.Globset.fileAll_requiredExts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fileAll_requiredExts

theorem fileAll_basePrefixes (globs : Array Glob) :
    (fileAll globs).2.2.2.2.2.2.1.toList =
      (List.range globs.size).filterMap fun i =>
        match MatchStrategy.new globs[i]! with
        | .basenamePrefix lit => some (lit.toUTF8, i)
        | _ => none := by
  rw [fileAll_eq_fileN, arr_table (fun t => t.2.2.2.2.2.2.1)
    (fun st _ i => match st with | .basenamePrefix lit => some (lit.toUTF8, i) | _ => none) rfl ?_ globs globs.size]
  intro g i s
  unfold fileOne
  strategy_cases

/-- info: 'Leangrep.Globset.fileAll_basePrefixes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fileAll_basePrefixes

theorem fileAll_baseSuffixes (globs : Array Glob) :
    (fileAll globs).2.2.2.2.2.2.2.1.toList =
      (List.range globs.size).filterMap fun i =>
        match MatchStrategy.new globs[i]! with
        | .basenameSuffix lit => some (lit.toUTF8, i)
        | _ => none := by
  rw [fileAll_eq_fileN, arr_table (fun t => t.2.2.2.2.2.2.2.1)
    (fun st _ i => match st with | .basenameSuffix lit => some (lit.toUTF8, i) | _ => none) rfl ?_ globs globs.size]
  intro g i s
  unfold fileOne
  strategy_cases

/-- info: 'Leangrep.Globset.fileAll_baseSuffixes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fileAll_baseSuffixes

theorem fileAll_components (globs : Array Glob) :
    (fileAll globs).2.2.2.2.2.2.2.2.1.toList =
      (List.range globs.size).filterMap fun i =>
        match MatchStrategy.new globs[i]! with
        | .component lit => some (lit.toUTF8, i, globs[i]!.regex)
        | _ => none := by
  rw [fileAll_eq_fileN, arr_table (fun t => t.2.2.2.2.2.2.2.2.1)
    (fun st g i => match st with | .component lit => some (lit.toUTF8, i, g.regex) | _ => none) rfl ?_ globs globs.size]
  intro g i s
  unfold fileOne
  strategy_cases

/-- info: 'Leangrep.Globset.fileAll_components' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fileAll_components

theorem fileAll_regexes (globs : Array Glob) :
    (fileAll globs).2.2.2.2.2.2.2.2.2.toList =
      (List.range globs.size).filterMap fun i =>
        match MatchStrategy.new globs[i]! with
        | .regex => some (i, globs[i]!.regex)
        | _ => none := by
  rw [fileAll_eq_fileN, arr_table (fun t => t.2.2.2.2.2.2.2.2.2)
    (fun st g i => match st with | .regex => some (i, g.regex) | _ => none) rfl ?_ globs globs.size]
  intro g i s
  unfold fileOne
  strategy_cases

/-- info: 'Leangrep.Globset.fileAll_regexes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fileAll_regexes

end Leangrep.Globset
