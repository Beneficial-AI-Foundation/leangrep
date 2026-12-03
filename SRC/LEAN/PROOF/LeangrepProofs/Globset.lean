import CODE.Leangrep.Globset
import PROOF.LeangrepProofs.Basic
import PROOF.LeangrepProofs.Globset.Glob
import PROOF.LeangrepProofs.AhoCorasick.Packed.RabinKarp

/-!
# Proofs about `Leangrep/Globset.lean` (PLAN.md P13.50 to P13.56)

The glob set's bookkeeping. Main theorem so far, in plain words:

* `addTo_getD`: `GlobSet.addTo m key i`, the function that files a glob's index under a key, pushes
  `i` onto the array of `key.toUTF8` and leaves every other key alone.

* `forIn'_range_yield`, `fileOne`, `fileAll`, `new_loop` (P13.51): `GlobSet.new`'s loop over the globs
  is a fold of `fileOne` over `List.range globs.size`; `new_loop` is the `rw` that finds it.
* `fileAll_lits` to `fileAll_regexes` (ten, one per table): what each table holds afterwards, the
  indices of the globs filed under each key, ascending (the array tables: the entries in order).

* `GlobSet.new_len`, `GlobSet.new_strats_literal` to `GlobSet.new_strats_regex` (ten, one per strategy;
  P13.52): the strategies the set holds are the populated tables of `fileAll`, and each holds its table
  (for `requiredExtension`, `component` and `regex`: its entries are the table's, each regex the
  `newRegex` of its glob's regex, `ReqOK`, `CompOKc`, `CompOK`). `fileAll_*_rk`: a populated table of
  needles gives a searcher (the needles are not empty).

* `Strategy.hits`, `Strategy.matchesInto_append_K` (seven, one per table strategy; P13.54 adds the other
  three and assembles `Strategy.matchesInto_append`), `literal_hits` (P13.53): the indices a strategy
  returns for a candidate, as a list, and that `matchesInto` appends them to `out`.
* `K_hits_iff` (seven; P13.53): the indices a table strategy returns for `Candidate.fromBytes p`, with
  the tables of `fileAll globs`: `basenameLiteral`, `extension` (for a path with a file name:
  `HasName`), `prefix`, `basenamePrefix`, `basenameSuffix` return exactly the globs of their kind
  that match `p` (`GlobMatches`); `literal` and `suffix` are stated by key, because the glob
  `**/foo/bar` is filed in both tables: `literal_hits_iff` (a `.literal` glob that matches, or a
  `.suffix suf true` glob with `p = suf.drop 1`), `suffix_hits_iff` (every `.suffix` glob whose
  suffix ends `p`). The searchers (`prefix`, `suffix`, ...) take `rk` with `RabinKarp.new` (resp.
  `newSuffix`) of the table's needles `= some rk`, which `fileAll_*_rk` supplies.

* `RegexAgrees`, `UsesRegex` (P13.54): the link that stays tested, not proved (A-25): a glob's regex,
  run by the regex engine, decides `GlobMatches`; and the three strategies that rest on it.
* `regex_hits_iff`, `requiredExtension_hits_iff`, `component_hits_iff` (P13.54): under `RegexAgrees` of
  the globs of that kind, the strategy returns exactly the globs of its kind that match `p`
  (`requiredExtension` for a path with a file name, `HasName`: a match has the glob's extension,
  `requiredExt_spec`; `component`: a match has the glob's literal at a component start,
  `componentLiteral_spec`, where `component_hits` says the scan looks). `Strategy.matchesInto_append_K`
  for these three, and `Strategy.matchesInto_append`, the printed one, for all ten constructors.

* `GlobSet.matchesCandidate_mem`, `GlobSet.matchesCandidate_sorted` (P13.55): `matchesCandidate`
  (the fold of the strategies, `Array.mergeSort`, then the dedup fold) returns exactly the members
  of the strategies' `hits` (for a non-empty set), and is `Pairwise (· < ·)`; the helpers are
  `foldl_matchesInto` (the fold is the concatenation), `dedup_aux` (the dedup of a `Pairwise (· ≤ ·)`
  list) and `matchesCandidate_facts` (both at once).

* `GlobSet.matchesCandidate_spec` (P13.56), **the primary theorem of the glob half**: for a set `GlobSet.new`
  built, a path with a file name (`HasName`), and `RegexAgrees` for the globs whose strategy runs a regex
  (`UsesRegex`), `matchesCandidate` returns exactly the indices `i < globs.size` of the globs that match
  (`GlobMatches`), ascending, each once. `strat_sound` (`→`: any strategy of the set, by its `K_hits_iff`)
  and `strat_complete` (`←`: the glob's own strategy, its table non-empty by `fileAll_*`, in the set by
  `new_strats_*`; a `.suffix suf true` glob that matches by `p = suf.drop 1` is found by the `literal`
  strategy, otherwise by `suffix`) are the two halves; `map_isEmpty_false` and `arr_isEmpty_false` are
  "a table with an entry is not empty".
  What stays tested, not proved (A-25): `RegexAgrees` (the glob's regex decides `GlobMatches`); the
  `hre` hypothesis is exactly that.

The `ByteArray` instances `Std.HashMap`'s lemmas ask for (`LawfulBEq`, `LawfulHashable`) are in
`LeangrepProofs/Basic.lean`.
-/

namespace Leangrep.Globset
open RegexAutomata AhoCorasick.Packed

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

/-! ### P13.52: the tail of `GlobSet.new`

`GlobSet.new`'s tail (after the loop) is a chain of ten `if`s on `strats`; Lean's `do` unfolds it to a tree
of `2^10` leaves. `tail1` to `tail10` are its ten stages as functions (the join points of the `do`, written
out): `new_tail` shows by `rfl` that `GlobSet.new` is `tail1` of `fileAll`, and each stage's lemma
(`tail8_spec` and the others) is one `split`. -/

def tail10 (t : Tables) (n : Nat) (strats : Array Strategy) : Except Error GlobSet :=
  if !t.2.2.2.2.2.2.2.2.2.isEmpty then do
    let rs ← t.2.2.2.2.2.2.2.2.2.mapM fun (i, re) =>
      (newRegex re).mapError (fun e => { e with glob := none }) |>.map (i, ·)
    return { len := n, strats := strats.push (.regex rs) }
  else return { len := n, strats }

def tail9 (t : Tables) (n : Nat) (strats : Array Strategy) : Except Error GlobSet := do
  if let some rk := AhoCorasick.Packed.RabinKarp.new (t.2.2.2.2.2.2.2.2.1.map (·.1)) then
    let compiled ← t.2.2.2.2.2.2.2.2.1.mapM fun (lit, i, re) =>
      (newRegex re).mapError (fun e => { e with glob := none }) |>.map (lit, i, ·)
    tail10 t n (strats.push (.component compiled rk))
  else tail10 t n strats

def tail8 (t : Tables) (n : Nat) (strats : Array Strategy) : Except Error GlobSet := do
  if !t.2.2.2.2.2.1.isEmpty then
    let mut m : Std.HashMap ByteArray (Array (Nat × Meta.Regex)) := {}
    for (ext, rs) in t.2.2.2.2.2.1.toList do
      let mut compiled := #[]
      for (i, re) in rs do compiled := compiled.push (i, ← newRegex re)
      m := m.insert ext compiled
    tail9 t n (strats.push (.requiredExtension m))
  else tail9 t n strats

def tail7 (t : Tables) (n : Nat) (strats : Array Strategy) : Except Error GlobSet :=
  if let some rk := AhoCorasick.Packed.RabinKarp.new (t.2.2.2.2.2.2.1.map (·.1)) then
    tail8 t n (strats.push (.basenamePrefix t.2.2.2.2.2.2.1 rk))
  else tail8 t n strats

def tail6 (t : Tables) (n : Nat) (strats : Array Strategy) : Except Error GlobSet :=
  if let some rk := AhoCorasick.Packed.RabinKarp.newSuffix (t.2.2.2.2.2.2.2.1.map (·.1)) then
    tail7 t n (strats.push (.basenameSuffix t.2.2.2.2.2.2.2.1 rk))
  else tail7 t n strats

def tail5 (t : Tables) (n : Nat) (strats : Array Strategy) : Except Error GlobSet :=
  if let some rk := AhoCorasick.Packed.RabinKarp.new (t.2.2.2.1.map (·.1)) then
    tail6 t n (strats.push (.prefix t.2.2.2.1 rk))
  else tail6 t n strats

def tail4 (t : Tables) (n : Nat) (strats : Array Strategy) : Except Error GlobSet :=
  if let some rk := AhoCorasick.Packed.RabinKarp.newSuffix (t.2.2.2.2.1.map (·.1)) then
    tail5 t n (strats.push (.suffix t.2.2.2.2.1 rk))
  else tail5 t n strats

def tail3 (t : Tables) (n : Nat) (strats : Array Strategy) : Except Error GlobSet :=
  if !t.1.isEmpty then tail4 t n (strats.push (.literal t.1)) else tail4 t n strats

def tail2 (t : Tables) (n : Nat) (strats : Array Strategy) : Except Error GlobSet :=
  if !t.2.1.isEmpty then tail3 t n (strats.push (.basenameLiteral t.2.1)) else tail3 t n strats

def tail1 (t : Tables) (n : Nat) (strats : Array Strategy) : Except Error GlobSet :=
  if !t.2.2.1.isEmpty then tail2 t n (strats.push (.extension t.2.2.1)) else tail2 t n strats

theorem new_tail (globs : Array Glob) (hne : globs.isEmpty = false) :
    GlobSet.new globs = tail1 (fileAll globs) globs.size #[] := by
  unfold GlobSet.new
  simp only [hne, Bool.false_eq_true, ite_false]
  rw [forIn'_range_yield globs.size _ _ (fun i s => fileOne globs[i]! i s)]
  · simp only [pure_bind]
    rfl
  · intro i hi s
    have hi' : i < globs.size := hi.2.1
    simp only [getElem!_pos globs i hi']
    unfold fileOne
    generalize MatchStrategy.new globs[i] = st
    cases st
    case suffix suf comp => cases comp <;> rfl
    all_goals rfl
/-- info: 'Leangrep.Globset.new_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms new_tail

/-- `List.Forall₂` (core has none): the lists are as long and related entry by entry. -/
def Rel2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: as, b :: bs => R a b ∧ Rel2 R as bs
  | _, _ => False

theorem Rel2.mono {α β : Type} {R S : α → β → Prop} (hRS : ∀ a b, R a b → S a b) :
    ∀ (l : List α) (r : List β), Rel2 R l r → Rel2 S l r
  | [], [], _ => trivial
  | a :: as, b :: bs, h => ⟨hRS a b h.1, Rel2.mono hRS as bs h.2⟩

/-- A compiled regex entry and its source. -/
def CompOK (a : Nat × Meta.Regex) (b : Nat × String) : Prop := a.1 = b.1 ∧ newRegex b.2 = .ok a.2

def CompOKc (a : ByteArray × Nat × Meta.Regex) (b : ByteArray × Nat × String) : Prop :=
  a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ newRegex b.2.2 = .ok a.2.2

def ReqOK (T : Std.HashMap ByteArray (Array (Nat × String))) (m : Std.HashMap ByteArray (Array (Nat × Meta.Regex))) :
    Prop :=
  ∀ key, Rel2 CompOK (m.getD key #[]).toList (T.getD key #[]).toList

local macro "exc" h:ident : tactic =>
  `(tactic| simp [pure, Except.pure, bind, Except.bind, Functor.map, Except.map, Except.mapError] at $h:ident)

theorem rel2_mapM {α β ε : Type} (f : α → Except ε β) :
    ∀ (l : List α) (rs : List β), l.mapM f = .ok rs → Rel2 (fun b a => f a = .ok b) rs l
  | [], rs, h => by
    exc h; subst h; trivial
  | a :: l, rs, h => by
    rw [List.mapM_cons] at h
    cases hx : f a with
    | error e => simp [hx] at h; exc h
    | ok b =>
      cases hl : l.mapM f with
      | error e => simp [hx, hl] at h; exc h
      | ok bs =>
        simp [hx, hl] at h; exc h
        subst h
        exact ⟨hx, rel2_mapM f l bs hl⟩

theorem rel2_mapM_array {α β ε : Type} (f : α → Except ε β) (l : Array α) (rs : Array β)
    (h : l.mapM f = .ok rs) : Rel2 (fun b a => f a = .ok b) rs.toList l.toList := by
  rw [Array.mapM_eq_mapM_toList] at h
  cases hl : l.toList.mapM f with
  | error e => simp [hl] at h; exc h
  | ok bs =>
    simp [hl] at h; exc h
    subst h
    exact rel2_mapM f l.toList bs hl

def Fin10 (t : Tables) (pre : List Strategy) (set : GlobSet) : Prop :=
  ∃ ro : Option (Array (Nat × Meta.Regex)),
    ro.isSome = !t.2.2.2.2.2.2.2.2.2.isEmpty ∧
    (∀ rs, ro = some rs → Rel2 CompOK rs.toList t.2.2.2.2.2.2.2.2.2.toList) ∧
    set.strats.toList = pre ++ ro.toList.map Strategy.regex

theorem tail10_spec (t : Tables) (n : Nat) (a : Array Strategy) (set : GlobSet) (h : tail10 t n a = .ok set) :
    set.len = n ∧ Fin10 t a.toList set := by
  unfold tail10 at h
  split at h
  · rename_i hc
    simp only [Bind.bind, Except.bind] at h
    split at h
    · simp at h
    · rename_i rs hm
      exc h
      subst h
      refine ⟨rfl, some rs, by simpa using hc, ?_, by simp⟩
      intro rs' hrs
      cases hrs
      refine Rel2.mono ?_ _ _ (rel2_mapM_array _ _ _ hm)
      intro a b hab
      cases hn : newRegex b.2 with
      | error e => simp [hn, Except.map, Except.mapError] at hab
      | ok r => simp [hn, Except.map, Except.mapError] at hab; subst hab; exact ⟨rfl, hn⟩
  · rename_i hc
    exc h
    subst h
    refine ⟨rfl, none, by simpa using hc, by simp, by simp⟩

def Fin9 (t : Tables) (pre : List Strategy) (set : GlobSet) : Prop :=
  ∃ co : Option (Array (ByteArray × Nat × Meta.Regex) × AhoCorasick.Packed.RabinKarp),
    co.isSome = (AhoCorasick.Packed.RabinKarp.new (t.2.2.2.2.2.2.2.2.1.map (·.1))).isSome ∧
    (∀ cs rk, co = some (cs, rk) →
      AhoCorasick.Packed.RabinKarp.new (t.2.2.2.2.2.2.2.2.1.map (·.1)) = some rk ∧
        Rel2 CompOKc cs.toList t.2.2.2.2.2.2.2.2.1.toList) ∧
    Fin10 t (pre ++ co.toList.map fun c => Strategy.component c.1 c.2) set

theorem tail9_spec (t : Tables) (n : Nat) (a : Array Strategy) (set : GlobSet) (h : tail9 t n a = .ok set) :
    set.len = n ∧ Fin9 t a.toList set := by
  unfold tail9 at h
  split at h
  · rename_i rk hrk
    simp only [Bind.bind, Except.bind] at h
    split at h
    · simp at h
    · rename_i cs hm
      obtain ⟨hlen, hf⟩ := tail10_spec _ _ _ _ h
      refine ⟨hlen, some (cs, rk), by simp [hrk], ?_, by simpa using hf⟩
      intro cs' rk' hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      refine ⟨hrk, Rel2.mono ?_ _ _ (rel2_mapM_array _ _ _ hm)⟩
      intro a b hab
      cases hn : newRegex b.2.2 with
      | error e => simp [hn, Except.map, Except.mapError] at hab
      | ok r => simp [hn, Except.map, Except.mapError] at hab; subst hab; exact ⟨rfl, rfl, hn⟩
  · rename_i hno
    obtain ⟨hlen, hf⟩ := tail10_spec _ _ _ _ h
    refine ⟨hlen, none, ?_, by simp, by simpa using hf⟩
    cases hr : AhoCorasick.Packed.RabinKarp.new (t.2.2.2.2.2.2.2.2.1.map (·.1)) with
    | none => rfl
    | some rk => exact (hno rk hr).elim


/-- The inner loop of the required-extension compile: one entry per source entry, in order. -/
theorem inner_loop (rs : List (Nat × String)) : ∀ (init c : Array (Nat × Meta.Regex)),
    (forIn rs init fun (x : Nat × String) (s : Array (Nat × Meta.Regex)) =>
      (do let v ← newRegex x.snd; pure (ForInStep.yield (s.push (x.fst, v))) : Except Error _)) = Except.ok c →
    ∃ tl, c.toList = init.toList ++ tl ∧ Rel2 CompOK tl rs := by
  induction rs with
  | nil =>
    intro init c h
    simp [pure, Except.pure] at h
    subst h
    exact ⟨[], by simp, trivial⟩
  | cons x l ih =>
    intro init c h
    rw [List.forIn_cons] at h
    cases hn : newRegex x.snd with
    | error e => simp [hn] at h; exc h
    | ok v =>
      simp only [hn] at h
      simp [pure, Except.pure, bind, Except.bind] at h
      obtain ⟨tl, h1, h2⟩ := ih _ c h
      refine ⟨(x.1, v) :: tl, by simp [h1], ⟨rfl, hn⟩, h2⟩


/-- The outer loop: after it, a key of the list holds the compiled entries of its source (every
source entry of a key is the same, `T`'s), and any other key is as it was. -/
theorem outer_loop (T : Std.HashMap ByteArray (Array (Nat × String)))
    (l : List (ByteArray × Array (Nat × String))) (hl : ∀ kv ∈ l, T[kv.1]? = some kv.2) :
    ∀ (m0 m : Std.HashMap ByteArray (Array (Nat × Meta.Regex))),
    (forIn l m0 fun (x : ByteArray × Array (Nat × String)) (s : Std.HashMap ByteArray (Array (Nat × Meta.Regex))) =>
      (do let v ← (forIn x.snd (#[] : Array (Nat × Meta.Regex)) fun (x : Nat × String) (s : Array (Nat × Meta.Regex)) =>
            (do let v ← newRegex x.snd; pure (ForInStep.yield (s.push (x.fst, v))) : Except Error _))
          pure (ForInStep.yield (s.insert x.fst v)) : Except Error _)) = Except.ok m →
    ∀ key, (key ∈ l.map (·.1) → Rel2 CompOK (m.getD key #[]).toList (T.getD key #[]).toList) ∧
      (key ∉ l.map (·.1) → m.getD key #[] = m0.getD key #[]) := by
  induction l with
  | nil =>
    intro m0 m h key
    simp [pure, Except.pure] at h
    subst h
    simp
  | cons x l ih =>
    intro m0 m h key
    rw [List.forIn_cons] at h
    rw [← Array.forIn_toList] at h
    have hx : T[x.1]? = some x.2 := hl x (List.mem_cons_self ..)
    cases hi : (forIn x.snd.toList (#[] : Array (Nat × Meta.Regex)) fun (x : Nat × String) (s : Array (Nat × Meta.Regex)) =>
        (do let v ← newRegex x.snd; pure (ForInStep.yield (s.push (x.fst, v))) : Except Error _)) with
    | error e => rw [hi] at h; exc h
    | ok v =>
      rw [hi] at h
      simp only [pure, Except.pure, bind, Except.bind] at h
      obtain ⟨hih1, hih2⟩ := ih (fun kv hkv => hl kv (List.mem_cons_of_mem _ hkv)) _ m h key
      obtain ⟨tl, htl, hrel⟩ := inner_loop x.snd.toList #[] v hi
      by_cases hk : x.1 = key
      · subst hk
        have hmem : x.1 ∈ (x :: l).map (·.1) := by simp
        refine ⟨fun _ => ?_, fun hn => absurd hmem hn⟩
        by_cases hin : x.1 ∈ l.map (·.1)
        · exact (hih1 hin)
        · have := hih2 hin
          rw [this, Std.HashMap.getD_insert]
          simp
          have : T.getD x.1 #[] = x.2 := by
            rw [Std.HashMap.getD_eq_getD_getElem?, hx]; rfl
          rw [this]
          simpa [htl] using hrel
      · have hne : (x.1 == key) = false := by simpa using hk
        constructor
        · intro hmem
          have : key ∈ l.map (·.1) := by
            simp at hmem; rcases hmem with h | h
            · exact absurd h.symm hk
            · simpa using h
          exact hih1 this
        · intro hn
          have hn' : key ∉ l.map (·.1) := fun h => hn (by simp [h])
          rw [hih2 hn', Std.HashMap.getD_insert]
          simp [hne]
def Fin8 (t : Tables) (pre : List Strategy) (set : GlobSet) : Prop :=
  ∃ mo : Option (Std.HashMap ByteArray (Array (Nat × Meta.Regex))),
    mo.isSome = !t.2.2.2.2.2.1.isEmpty ∧ (∀ m, mo = some m → ReqOK t.2.2.2.2.2.1 m) ∧
    Fin9 t (pre ++ mo.toList.map Strategy.requiredExtension) set

theorem tail8_spec (t : Tables) (n : Nat) (a : Array Strategy) (set : GlobSet) (h : tail8 t n a = .ok set) :
    set.len = n ∧ Fin8 t a.toList set := by
  unfold tail8 at h
  split at h
  · rename_i hc
    simp only [Bind.bind, Except.bind] at h
    split at h
    · simp at h
    · rename_i m hm
      obtain ⟨hlen, hf⟩ := tail9_spec _ _ _ _ h
      refine ⟨hlen, some m, by simpa using hc, ?_, by simpa using hf⟩
      intro m' hm'
      cases hm'
      have hl : ∀ kv ∈ t.2.2.2.2.2.1.toList, t.2.2.2.2.2.1[kv.1]? = some kv.2 := fun kv hkv =>
        (Std.HashMap.mem_toList_iff_getElem?_eq_some (k := kv.1) (v := kv.2)).1 hkv
      intro key
      obtain ⟨h1, h2⟩ := outer_loop _ _ hl ∅ m (by simpa [Bind.bind, Except.bind] using hm) key
      cases hv : t.2.2.2.2.2.1[key]? with
      | none =>
        have hnot : key ∉ t.2.2.2.2.2.1.toList.map (·.1) := by
          intro hmem
          obtain ⟨⟨k', v'⟩, hkv, hk'⟩ := List.mem_map.1 hmem
          have := (Std.HashMap.mem_toList_iff_getElem?_eq_some (k := k') (v := v')).1 hkv
          simp only at hk'
          rw [hk', hv] at this
          cases this
        rw [h2 hnot]
        simp [Std.HashMap.getD_eq_getD_getElem?, hv, Rel2]
      | some v =>
        exact h1 (List.mem_map.2 ⟨(key, v), (Std.HashMap.mem_toList_iff_getElem?_eq_some).2 hv, rfl⟩)
  · rename_i hc
    obtain ⟨hlen, hf⟩ := tail9_spec _ _ _ _ h
    refine ⟨hlen, none, by simpa using hc, by simp, by simpa using hf⟩

/-- The strategy a table that is a map gives, when it is populated. -/
def sIf (c : Bool) (s : Strategy) : List Strategy := if c then [s] else []


/-- What stages 7 down to 1 add: the strategies of the seven tables that take no compiled regex, in order. -/
def P7 (t : Tables) : List Strategy :=
  (RabinKarp.new (t.2.2.2.2.2.2.1.map (·.1))).toList.map (Strategy.basenamePrefix t.2.2.2.2.2.2.1)
def P6 (t : Tables) : List Strategy :=
  (RabinKarp.newSuffix (t.2.2.2.2.2.2.2.1.map (·.1))).toList.map (Strategy.basenameSuffix t.2.2.2.2.2.2.2.1) ++ P7 t
def P5 (t : Tables) : List Strategy :=
  (RabinKarp.new (t.2.2.2.1.map (·.1))).toList.map (Strategy.prefix t.2.2.2.1) ++ P6 t
def P4 (t : Tables) : List Strategy :=
  (RabinKarp.newSuffix (t.2.2.2.2.1.map (·.1))).toList.map (Strategy.suffix t.2.2.2.2.1) ++ P5 t
def P3 (t : Tables) : List Strategy := sIf (!t.1.isEmpty) (.literal t.1) ++ P4 t
def P2 (t : Tables) : List Strategy := sIf (!t.2.1.isEmpty) (.basenameLiteral t.2.1) ++ P3 t
def P1 (t : Tables) : List Strategy := sIf (!t.2.2.1.isEmpty) (.extension t.2.2.1) ++ P2 t

theorem tail7_spec (t : Tables) (n : Nat) (a : Array Strategy) (set : GlobSet) (h : tail7 t n a = .ok set) :
    set.len = n ∧ Fin8 t (a.toList ++ P7 t) set := by
  unfold tail7 at h
  split at h
  · rename_i rk hrk
    obtain ⟨hlen, hf⟩ := tail8_spec _ _ _ _ h
    exact ⟨hlen, by simpa [P7, hrk] using hf⟩
  · rename_i hno
    obtain ⟨hlen, hf⟩ := tail8_spec _ _ _ _ h
    refine ⟨hlen, ?_⟩
    cases hr : RabinKarp.new (t.2.2.2.2.2.2.1.map (·.1)) with
    | none => simpa [P7, hr] using hf
    | some rk => exact (hno rk hr).elim

theorem tail6_spec (t : Tables) (n : Nat) (a : Array Strategy) (set : GlobSet) (h : tail6 t n a = .ok set) :
    set.len = n ∧ Fin8 t (a.toList ++ P6 t) set := by
  unfold tail6 at h
  split at h
  · rename_i rk hrk
    obtain ⟨hlen, hf⟩ := tail7_spec _ _ _ _ h
    exact ⟨hlen, by simpa [P6, hrk] using hf⟩
  · rename_i hno
    obtain ⟨hlen, hf⟩ := tail7_spec _ _ _ _ h
    refine ⟨hlen, ?_⟩
    cases hr : RabinKarp.newSuffix (t.2.2.2.2.2.2.2.1.map (·.1)) with
    | none => simpa [P6, hr] using hf
    | some rk => exact (hno rk hr).elim

theorem tail5_spec (t : Tables) (n : Nat) (a : Array Strategy) (set : GlobSet) (h : tail5 t n a = .ok set) :
    set.len = n ∧ Fin8 t (a.toList ++ P5 t) set := by
  unfold tail5 at h
  split at h
  · rename_i rk hrk
    obtain ⟨hlen, hf⟩ := tail6_spec _ _ _ _ h
    exact ⟨hlen, by simpa [P5, hrk] using hf⟩
  · rename_i hno
    obtain ⟨hlen, hf⟩ := tail6_spec _ _ _ _ h
    refine ⟨hlen, ?_⟩
    cases hr : RabinKarp.new (t.2.2.2.1.map (·.1)) with
    | none => simpa [P5, hr] using hf
    | some rk => exact (hno rk hr).elim

theorem tail4_spec (t : Tables) (n : Nat) (a : Array Strategy) (set : GlobSet) (h : tail4 t n a = .ok set) :
    set.len = n ∧ Fin8 t (a.toList ++ P4 t) set := by
  unfold tail4 at h
  split at h
  · rename_i rk hrk
    obtain ⟨hlen, hf⟩ := tail5_spec _ _ _ _ h
    exact ⟨hlen, by simpa [P4, hrk] using hf⟩
  · rename_i hno
    obtain ⟨hlen, hf⟩ := tail5_spec _ _ _ _ h
    refine ⟨hlen, ?_⟩
    cases hr : RabinKarp.newSuffix (t.2.2.2.2.1.map (·.1)) with
    | none => simpa [P4, hr] using hf
    | some rk => exact (hno rk hr).elim

theorem tail3_spec (t : Tables) (n : Nat) (a : Array Strategy) (set : GlobSet) (h : tail3 t n a = .ok set) :
    set.len = n ∧ Fin8 t (a.toList ++ P3 t) set := by
  unfold tail3 at h
  split at h
  · rename_i hc
    obtain ⟨hlen, hf⟩ := tail4_spec _ _ _ _ h
    exact ⟨hlen, by simpa [P3, sIf, hc] using hf⟩
  · rename_i hc
    obtain ⟨hlen, hf⟩ := tail4_spec _ _ _ _ h
    exact ⟨hlen, by simpa [P3, sIf, hc] using hf⟩

theorem tail2_spec (t : Tables) (n : Nat) (a : Array Strategy) (set : GlobSet) (h : tail2 t n a = .ok set) :
    set.len = n ∧ Fin8 t (a.toList ++ P2 t) set := by
  unfold tail2 at h
  split at h
  · rename_i hc
    obtain ⟨hlen, hf⟩ := tail3_spec _ _ _ _ h
    exact ⟨hlen, by simpa [P2, sIf, hc] using hf⟩
  · rename_i hc
    obtain ⟨hlen, hf⟩ := tail3_spec _ _ _ _ h
    exact ⟨hlen, by simpa [P2, sIf, hc] using hf⟩

theorem tail1_spec (t : Tables) (n : Nat) (a : Array Strategy) (set : GlobSet) (h : tail1 t n a = .ok set) :
    set.len = n ∧ Fin8 t (a.toList ++ P1 t) set := by
  unfold tail1 at h
  split at h
  · rename_i hc
    obtain ⟨hlen, hf⟩ := tail2_spec _ _ _ _ h
    exact ⟨hlen, by simpa [P1, sIf, hc] using hf⟩
  · rename_i hc
    obtain ⟨hlen, hf⟩ := tail2_spec _ _ _ _ h
    exact ⟨hlen, by simpa [P1, sIf, hc] using hf⟩

theorem new_strats (globs : Array Glob) (set : GlobSet) (h : GlobSet.new globs = .ok set)
    (hne : globs.isEmpty = false) : set.len = globs.size ∧ Fin8 (fileAll globs) (P1 (fileAll globs)) set := by
  rw [new_tail globs hne] at h
  simpa using tail1_spec _ _ _ _ h

/-- info: 'Leangrep.Globset.new_strats' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms new_strats

theorem GlobSet.new_len (globs : Array Glob) (set : GlobSet) (h : GlobSet.new globs = .ok set) :
    set.len = globs.size := by
  by_cases he : globs.isEmpty = true
  · unfold GlobSet.new at h
    simp only [he, ite_true] at h
    exc h
    subst h
    simp only [GlobSet.empty]
    have hs : globs.size = 0 := by simpa [Array.isEmpty] using he
    exact hs.symm
  · have he' : globs.isEmpty = false := by simpa using he
    exact (new_strats globs set h he').1

/-- info: 'Leangrep.Globset.GlobSet.new_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GlobSet.new_len

theorem GlobSet.new_strats_literal (globs : Array Glob) (set : GlobSet) (h : GlobSet.new globs = .ok set)
    (hne : globs.isEmpty = false) :
    (∀ m, Strategy.literal m ∈ set.strats.toList → m = (fileAll globs).1) ∧
    ((fileAll globs).1.isEmpty = false → Strategy.literal (fileAll globs).1 ∈ set.strats.toList) := by
  obtain ⟨-, mo, hmo, hmo', co, hco, hco', ro, hro, hro', hl⟩ := new_strats globs set h hne
  constructor
  · intro m hm
    rw [hl] at hm
    simp [P1, P2, P3, P4, P5, P6, P7, sIf] at hm
    exact hm.2
  · intro hT
    rw [hl]
    simp [P1, P2, P3, P4, P5, P6, P7, sIf, hT]

/-- info: 'Leangrep.Globset.GlobSet.new_strats_literal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GlobSet.new_strats_literal

theorem GlobSet.new_strats_basenameLiteral (globs : Array Glob) (set : GlobSet) (h : GlobSet.new globs = .ok set)
    (hne : globs.isEmpty = false) :
    (∀ m, Strategy.basenameLiteral m ∈ set.strats.toList → m = (fileAll globs).2.1) ∧
    ((fileAll globs).2.1.isEmpty = false → Strategy.basenameLiteral (fileAll globs).2.1 ∈ set.strats.toList) := by
  obtain ⟨-, mo, hmo, hmo', co, hco, hco', ro, hro, hro', hl⟩ := new_strats globs set h hne
  constructor
  · intro m hm
    rw [hl] at hm
    simp [P1, P2, P3, P4, P5, P6, P7, sIf] at hm
    exact hm.2
  · intro hT
    rw [hl]
    simp [P1, P2, P3, P4, P5, P6, P7, sIf, hT]

/-- info: 'Leangrep.Globset.GlobSet.new_strats_basenameLiteral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GlobSet.new_strats_basenameLiteral

theorem GlobSet.new_strats_extension (globs : Array Glob) (set : GlobSet) (h : GlobSet.new globs = .ok set)
    (hne : globs.isEmpty = false) :
    (∀ m, Strategy.extension m ∈ set.strats.toList → m = (fileAll globs).2.2.1) ∧
    ((fileAll globs).2.2.1.isEmpty = false → Strategy.extension (fileAll globs).2.2.1 ∈ set.strats.toList) := by
  obtain ⟨-, mo, hmo, hmo', co, hco, hco', ro, hro, hro', hl⟩ := new_strats globs set h hne
  constructor
  · intro m hm
    rw [hl] at hm
    simp [P1, P2, P3, P4, P5, P6, P7, sIf] at hm
    exact hm.2
  · intro hT
    rw [hl]
    simp [P1, P2, P3, P4, P5, P6, P7, sIf, hT]

/-- info: 'Leangrep.Globset.GlobSet.new_strats_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GlobSet.new_strats_extension

theorem GlobSet.new_strats_prefix (globs : Array Glob) (set : GlobSet) (h : GlobSet.new globs = .ok set)
    (hne : globs.isEmpty = false) :
    (∀ lits rk, Strategy.prefix lits rk ∈ set.strats.toList →
      lits = (fileAll globs).2.2.2.1 ∧ RabinKarp.new (lits.map (·.1)) = some rk) ∧
    (∀ rk, RabinKarp.new ((fileAll globs).2.2.2.1.map (·.1)) = some rk →
      Strategy.prefix (fileAll globs).2.2.2.1 rk ∈ set.strats.toList) := by
  obtain ⟨-, mo, hmo, hmo', co, hco, hco', ro, hro, hro', hl⟩ := new_strats globs set h hne
  constructor
  · intro lits rk hm
    rw [hl] at hm
    simp [P1, P2, P3, P4, P5, P6, P7, sIf] at hm
    obtain ⟨h1, rfl⟩ := hm
    exact ⟨rfl, h1⟩
  · intro rk hrk
    rw [hl]
    simp [P1, P2, P3, P4, P5, P6, P7, sIf, hrk]

/-- info: 'Leangrep.Globset.GlobSet.new_strats_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GlobSet.new_strats_prefix

theorem GlobSet.new_strats_suffix (globs : Array Glob) (set : GlobSet) (h : GlobSet.new globs = .ok set)
    (hne : globs.isEmpty = false) :
    (∀ lits rk, Strategy.suffix lits rk ∈ set.strats.toList →
      lits = (fileAll globs).2.2.2.2.1 ∧ RabinKarp.newSuffix (lits.map (·.1)) = some rk) ∧
    (∀ rk, RabinKarp.newSuffix ((fileAll globs).2.2.2.2.1.map (·.1)) = some rk →
      Strategy.suffix (fileAll globs).2.2.2.2.1 rk ∈ set.strats.toList) := by
  obtain ⟨-, mo, hmo, hmo', co, hco, hco', ro, hro, hro', hl⟩ := new_strats globs set h hne
  constructor
  · intro lits rk hm
    rw [hl] at hm
    simp [P1, P2, P3, P4, P5, P6, P7, sIf] at hm
    obtain ⟨h1, rfl⟩ := hm
    exact ⟨rfl, h1⟩
  · intro rk hrk
    rw [hl]
    simp [P1, P2, P3, P4, P5, P6, P7, sIf, hrk]

/-- info: 'Leangrep.Globset.GlobSet.new_strats_suffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GlobSet.new_strats_suffix

theorem GlobSet.new_strats_basenameSuffix (globs : Array Glob) (set : GlobSet) (h : GlobSet.new globs = .ok set)
    (hne : globs.isEmpty = false) :
    (∀ lits rk, Strategy.basenameSuffix lits rk ∈ set.strats.toList →
      lits = (fileAll globs).2.2.2.2.2.2.2.1 ∧ RabinKarp.newSuffix (lits.map (·.1)) = some rk) ∧
    (∀ rk, RabinKarp.newSuffix ((fileAll globs).2.2.2.2.2.2.2.1.map (·.1)) = some rk →
      Strategy.basenameSuffix (fileAll globs).2.2.2.2.2.2.2.1 rk ∈ set.strats.toList) := by
  obtain ⟨-, mo, hmo, hmo', co, hco, hco', ro, hro, hro', hl⟩ := new_strats globs set h hne
  constructor
  · intro lits rk hm
    rw [hl] at hm
    simp [P1, P2, P3, P4, P5, P6, P7, sIf] at hm
    obtain ⟨h1, rfl⟩ := hm
    exact ⟨rfl, h1⟩
  · intro rk hrk
    rw [hl]
    simp [P1, P2, P3, P4, P5, P6, P7, sIf, hrk]

/-- info: 'Leangrep.Globset.GlobSet.new_strats_basenameSuffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GlobSet.new_strats_basenameSuffix

theorem GlobSet.new_strats_basenamePrefix (globs : Array Glob) (set : GlobSet) (h : GlobSet.new globs = .ok set)
    (hne : globs.isEmpty = false) :
    (∀ lits rk, Strategy.basenamePrefix lits rk ∈ set.strats.toList →
      lits = (fileAll globs).2.2.2.2.2.2.1 ∧ RabinKarp.new (lits.map (·.1)) = some rk) ∧
    (∀ rk, RabinKarp.new ((fileAll globs).2.2.2.2.2.2.1.map (·.1)) = some rk →
      Strategy.basenamePrefix (fileAll globs).2.2.2.2.2.2.1 rk ∈ set.strats.toList) := by
  obtain ⟨-, mo, hmo, hmo', co, hco, hco', ro, hro, hro', hl⟩ := new_strats globs set h hne
  constructor
  · intro lits rk hm
    rw [hl] at hm
    simp [P1, P2, P3, P4, P5, P6, P7, sIf] at hm
    obtain ⟨h1, rfl⟩ := hm
    exact ⟨rfl, h1⟩
  · intro rk hrk
    rw [hl]
    simp [P1, P2, P3, P4, P5, P6, P7, sIf, hrk]

/-- info: 'Leangrep.Globset.GlobSet.new_strats_basenamePrefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GlobSet.new_strats_basenamePrefix

theorem rel2_map {α β γ : Type} {R : α → β → Prop} (f : α → γ) (g : β → γ) (hR : ∀ a b, R a b → f a = g b) :
    ∀ (l : List α) (r : List β), Rel2 R l r → l.map f = r.map g
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨hR a b h.1, rel2_map f g hR as bs h.2⟩

theorem GlobSet.new_strats_requiredExtension (globs : Array Glob) (set : GlobSet) (h : GlobSet.new globs = .ok set)
    (hne : globs.isEmpty = false) :
    (∀ m, Strategy.requiredExtension m ∈ set.strats.toList → ReqOK (fileAll globs).2.2.2.2.2.1 m) ∧
    ((fileAll globs).2.2.2.2.2.1.isEmpty = false → ∃ m, Strategy.requiredExtension m ∈ set.strats.toList) := by
  obtain ⟨-, mo, hmo, hmo', co, hco, hco', ro, hro, hro', hl⟩ := new_strats globs set h hne
  constructor
  · intro m hm
    rw [hl] at hm
    simp [P1, P2, P3, P4, P5, P6, P7, sIf] at hm
    exact hmo' m hm
  · intro hT
    have hs : mo.isSome = true := by rw [hmo, hT]; rfl
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 hs
    exact ⟨m, by rw [hl]; simp [hm]⟩

/-- info: 'Leangrep.Globset.GlobSet.new_strats_requiredExtension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GlobSet.new_strats_requiredExtension

theorem GlobSet.new_strats_component (globs : Array Glob) (set : GlobSet) (h : GlobSet.new globs = .ok set)
    (hne : globs.isEmpty = false) :
    (∀ cs rk, Strategy.component cs rk ∈ set.strats.toList →
      Rel2 CompOKc cs.toList (fileAll globs).2.2.2.2.2.2.2.2.1.toList ∧
        RabinKarp.new (cs.map (·.1)) = some rk) ∧
    (∀ rk, RabinKarp.new ((fileAll globs).2.2.2.2.2.2.2.2.1.map (·.1)) = some rk →
      ∃ cs, Strategy.component cs rk ∈ set.strats.toList) := by
  obtain ⟨-, mo, hmo, hmo', co, hco, hco', ro, hro, hro', hl⟩ := new_strats globs set h hne
  constructor
  · intro cs rk hm
    rw [hl] at hm
    simp [P1, P2, P3, P4, P5, P6, P7, sIf] at hm
    obtain ⟨h1, h2⟩ := hco' cs rk hm
    refine ⟨h2, ?_⟩
    have : cs.map (·.1) = (fileAll globs).2.2.2.2.2.2.2.2.1.map (·.1) := by
      apply Array.toList_inj.1
      simpa using rel2_map (fun x => x.1) (fun x => x.1) (fun a b hab => hab.1) _ _ h2
    rw [this]; exact h1
  · intro rk hrk
    have hs : co.isSome = true := by rw [hco, hrk]; rfl
    obtain ⟨⟨cs, rk'⟩, hc⟩ := Option.isSome_iff_exists.1 hs
    have := (hco' cs rk' hc).1
    rw [hrk] at this
    cases this
    exact ⟨cs, by rw [hl]; simp [hc]⟩

/-- info: 'Leangrep.Globset.GlobSet.new_strats_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GlobSet.new_strats_component

theorem GlobSet.new_strats_regex (globs : Array Glob) (set : GlobSet) (h : GlobSet.new globs = .ok set)
    (hne : globs.isEmpty = false) :
    (∀ rs, Strategy.regex rs ∈ set.strats.toList →
      Rel2 CompOK rs.toList (fileAll globs).2.2.2.2.2.2.2.2.2.toList) ∧
    ((fileAll globs).2.2.2.2.2.2.2.2.2.isEmpty = false → ∃ rs, Strategy.regex rs ∈ set.strats.toList) := by
  obtain ⟨-, mo, hmo, hmo', co, hco, hco', ro, hro, hro', hl⟩ := new_strats globs set h hne
  constructor
  · intro rs hm
    rw [hl] at hm
    simp [P1, P2, P3, P4, P5, P6, P7, sIf] at hm
    exact hro' rs hm
  · intro hT
    have hs : ro.isSome = true := by rw [hro, hT]; rfl
    obtain ⟨rs, hr⟩ := Option.isSome_iff_exists.1 hs
    exact ⟨rs, by rw [hl]; simp [hr]⟩



/-- info: 'Leangrep.Globset.GlobSet.new_strats_regex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GlobSet.new_strats_regex

theorem new_eq_prefix (g : Glob) (pre : String) (h : MatchStrategy.new g = .prefix pre) : g.prefix = some pre := by
  unfold MatchStrategy.new at h
  repeat' split at h
  all_goals first | (simp at h; done) | (injection h with h; subst h; assumption)

theorem new_eq_suffix (g : Glob) (suf : String) (comp : Bool) (h : MatchStrategy.new g = .suffix suf comp) :
    g.suffix = some (suf, comp) := by
  unfold MatchStrategy.new at h
  repeat' split at h
  all_goals first | (simp at h; done) | (injection h with h1 h2; subst h1 h2; assumption)

theorem new_eq_basenamePrefix (g : Glob) (lit : String) (h : MatchStrategy.new g = .basenamePrefix lit) :
    g.basenamePrefix = some lit := by
  unfold MatchStrategy.new at h
  repeat' split at h
  all_goals first | (simp at h; done) | (injection h with h; subst h; assumption)

theorem new_eq_basenameSuffix (g : Glob) (lit : String) (h : MatchStrategy.new g = .basenameSuffix lit) :
    g.basenameSuffix = some lit := by
  unfold MatchStrategy.new at h
  repeat' split at h
  all_goals first | (simp at h; done) | (injection h with h; subst h; assumption)

theorem new_eq_component (g : Glob) (lit : String) (h : MatchStrategy.new g = .component lit) :
    g.componentLiteral = some lit := by
  unfold MatchStrategy.new at h
  repeat' split at h
  all_goals first | (simp at h; done) | (injection h with h; subst h; assumption)

theorem basenamePrefix_ne_empty (g : Glob) (lit : String) (h : g.basenamePrefix = some lit) : lit ≠ "" := by
  unfold Glob.basenamePrefix at h
  intro hl
  subst hl
  simp [Option.bind_eq_some_iff] at h

theorem basenameSuffix_ne_empty (g : Glob) (lit : String) (h : g.basenameSuffix = some lit) : lit ≠ "" := by
  unfold Glob.basenameSuffix at h
  intro hl
  subst hl
  simp [Option.bind_eq_some_iff] at h

theorem componentLiteral_ne_empty (g : Glob) (lit : String) (h : g.componentLiteral = some lit) : lit ≠ "" := by
  unfold Glob.componentLiteral at h
  intro hl
  subst hl
  simp [Option.bind_eq_some_iff] at h





theorem rabinKarp_new_some (pats : Array ByteArray) (hg : (!pats.isEmpty && pats.all fun x => !x.isEmpty) = true) :
    ∃ rk, RabinKarp.new pats = some rk := by
  simp only [RabinKarp.new, guard, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    List.forIn_pure_yield_eq_foldl, bind_pure_comp]
  simp [hg]

theorem rabinKarp_newSuffix_some (pats : Array ByteArray)
    (hg : (!pats.isEmpty && pats.all fun x => !x.isEmpty) = true) :
    ∃ rk, RabinKarp.newSuffix pats = some rk := by
  obtain ⟨rk0, h0⟩ := rabinKarp_new_some pats hg
  simp only [RabinKarp.newSuffix, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    List.forIn_pure_yield_eq_foldl, bind_pure_comp, h0]
  simp

theorem guard_of {α : Type} (T : Array (ByteArray × α)) (hT : T.isEmpty = false)
    (he : ∀ e ∈ T.toList, e.1.isEmpty = false) :
    (!(T.map (·.1)).isEmpty && (T.map (·.1)).all fun x => !x.isEmpty) = true := by
  have h1 : (T.map (·.1)).isEmpty = false := by simpa [Array.isEmpty] using hT
  rw [h1]
  simp only [Bool.not_false, Bool.true_and, Array.all_eq_true]
  intro i hi
  have hi' : i < T.size := by simpa using hi
  have := he T[i] (by simp)
  simp [this]



theorem toUTF8_isEmpty_false (s : String) (h : s ≠ "") : s.toUTF8.isEmpty = false := by
  simpa [ByteArray.isEmpty] using h


theorem fileAll_prefixes_ne (globs : Array Glob) : ∀ e ∈ (fileAll globs).2.2.2.1.toList, e.1.isEmpty = false := by
  intro e he
  rw [fileAll_prefixes] at he
  obtain ⟨i, _, hi⟩ := List.mem_filterMap.1 he
  revert hi
  generalize hs : MatchStrategy.new globs[i]! = st
  cases st <;> simp
  rename_i pre
  intro h
  subst h
  exact toUTF8_isEmpty_false _ (prefix_ne_empty _ _ (new_eq_prefix _ _ hs))

theorem fileAll_suffixes_ne (globs : Array Glob) : ∀ e ∈ (fileAll globs).2.2.2.2.1.toList, e.1.isEmpty = false := by
  intro e he
  rw [fileAll_suffixes] at he
  obtain ⟨i, _, hi⟩ := List.mem_filterMap.1 he
  revert hi
  generalize hs : MatchStrategy.new globs[i]! = st
  cases st <;> simp
  rename_i suf comp
  intro h
  subst h
  exact toUTF8_isEmpty_false _ (suffix_ne_empty _ _ _ (new_eq_suffix _ _ _ hs))

theorem fileAll_basePrefixes_ne (globs : Array Glob) : ∀ e ∈ (fileAll globs).2.2.2.2.2.2.1.toList, e.1.isEmpty = false := by
  intro e he
  rw [fileAll_basePrefixes] at he
  obtain ⟨i, _, hi⟩ := List.mem_filterMap.1 he
  revert hi
  generalize hs : MatchStrategy.new globs[i]! = st
  cases st <;> simp
  rename_i lit
  intro h
  subst h
  exact toUTF8_isEmpty_false _ (basenamePrefix_ne_empty _ _ (new_eq_basenamePrefix _ _ hs))

theorem fileAll_baseSuffixes_ne (globs : Array Glob) : ∀ e ∈ (fileAll globs).2.2.2.2.2.2.2.1.toList, e.1.isEmpty = false := by
  intro e he
  rw [fileAll_baseSuffixes] at he
  obtain ⟨i, _, hi⟩ := List.mem_filterMap.1 he
  revert hi
  generalize hs : MatchStrategy.new globs[i]! = st
  cases st <;> simp
  rename_i lit
  intro h
  subst h
  exact toUTF8_isEmpty_false _ (basenameSuffix_ne_empty _ _ (new_eq_basenameSuffix _ _ hs))

theorem fileAll_components_ne (globs : Array Glob) : ∀ e ∈ (fileAll globs).2.2.2.2.2.2.2.2.1.toList, e.1.isEmpty = false := by
  intro e he
  rw [fileAll_components] at he
  obtain ⟨i, _, hi⟩ := List.mem_filterMap.1 he
  revert hi
  generalize hs : MatchStrategy.new globs[i]! = st
  cases st <;> simp
  rename_i lit
  intro h
  subst h
  exact toUTF8_isEmpty_false _ (componentLiteral_ne_empty _ _ (new_eq_component _ _ hs))

theorem fileAll_prefixes_rk (globs : Array Glob) (hT : (fileAll globs).2.2.2.1.isEmpty = false) :
    ∃ rk, RabinKarp.new ((fileAll globs).2.2.2.1.map (·.1)) = some rk :=
  rabinKarp_new_some _ (guard_of _ hT (fileAll_prefixes_ne globs))

/-- info: 'Leangrep.Globset.fileAll_prefixes_rk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fileAll_prefixes_rk

theorem fileAll_suffixes_rk (globs : Array Glob) (hT : (fileAll globs).2.2.2.2.1.isEmpty = false) :
    ∃ rk, RabinKarp.newSuffix ((fileAll globs).2.2.2.2.1.map (·.1)) = some rk :=
  rabinKarp_newSuffix_some _ (guard_of _ hT (fileAll_suffixes_ne globs))

/-- info: 'Leangrep.Globset.fileAll_suffixes_rk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fileAll_suffixes_rk

theorem fileAll_basePrefixes_rk (globs : Array Glob) (hT : (fileAll globs).2.2.2.2.2.2.1.isEmpty = false) :
    ∃ rk, RabinKarp.new ((fileAll globs).2.2.2.2.2.2.1.map (·.1)) = some rk :=
  rabinKarp_new_some _ (guard_of _ hT (fileAll_basePrefixes_ne globs))

/-- info: 'Leangrep.Globset.fileAll_basePrefixes_rk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fileAll_basePrefixes_rk

theorem fileAll_baseSuffixes_rk (globs : Array Glob) (hT : (fileAll globs).2.2.2.2.2.2.2.1.isEmpty = false) :
    ∃ rk, RabinKarp.newSuffix ((fileAll globs).2.2.2.2.2.2.2.1.map (·.1)) = some rk :=
  rabinKarp_newSuffix_some _ (guard_of _ hT (fileAll_baseSuffixes_ne globs))

/-- info: 'Leangrep.Globset.fileAll_baseSuffixes_rk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fileAll_baseSuffixes_rk

theorem fileAll_components_rk (globs : Array Glob) (hT : (fileAll globs).2.2.2.2.2.2.2.2.1.isEmpty = false) :
    ∃ rk, RabinKarp.new ((fileAll globs).2.2.2.2.2.2.2.2.1.map (·.1)) = some rk :=
  rabinKarp_new_some _ (guard_of _ hT (fileAll_components_ne globs))

/-- info: 'Leangrep.Globset.fileAll_components_rk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fileAll_components_rk

/-! ### P13.53: what the seven table strategies return -/

/-- `Strategy.matchesInto` from an empty array, as a list. -/
def Strategy.hits (s : Strategy) (c : Candidate) : List Nat := (s.matchesInto c #[]).toList

theorem arr_foldl_push {α : Type} (ids : Array Nat) (f : Nat → α) (out : Array α) :
    (ids.foldl (init := out) fun out id => out.push (f id)).toList = out.toList ++ ids.toList.map f := by
  rw [← Array.foldl_toList]
  generalize ids.toList = l
  induction l generalizing out with
  | nil => simp
  | cons a l ih => simp [List.foldl_cons]

/-- info: 'Leangrep.Globset.arr_foldl_push' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms arr_foldl_push

theorem Strategy.matchesInto_append_literal (m : Std.HashMap ByteArray (Array Nat)) (c : Candidate)
    (out : Array Nat) :
    (Strategy.literal m).matchesInto c out = out ++ (Strategy.literal m).matchesInto c #[] := by
  simp [Strategy.matchesInto]

/-- info: 'Leangrep.Globset.Strategy.matchesInto_append_literal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strategy.matchesInto_append_literal

theorem Strategy.matchesInto_append_basenameLiteral (m : Std.HashMap ByteArray (Array Nat))
    (c : Candidate) (out : Array Nat) :
    (Strategy.basenameLiteral m).matchesInto c out =
      out ++ (Strategy.basenameLiteral m).matchesInto c #[] := by
  simp only [Strategy.matchesInto]
  split <;> simp

/-- info: 'Leangrep.Globset.Strategy.matchesInto_append_basenameLiteral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Strategy.matchesInto_append_basenameLiteral

theorem Strategy.matchesInto_append_extension (m : Std.HashMap ByteArray (Array Nat))
    (c : Candidate) (out : Array Nat) :
    (Strategy.extension m).matchesInto c out = out ++ (Strategy.extension m).matchesInto c #[] := by
  simp only [Strategy.matchesInto]
  split <;> simp

/-- info: 'Leangrep.Globset.Strategy.matchesInto_append_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strategy.matchesInto_append_extension

theorem Strategy.matchesInto_append_prefix (lits : Array (ByteArray × Nat)) (rk : RabinKarp)
    (c : Candidate) (out : Array Nat) :
    (Strategy.prefix lits rk).matchesInto c out = out ++ (Strategy.prefix lits rk).matchesInto c #[] := by
  apply Array.toList_inj.mp
  simp only [Strategy.matchesInto]
  rw [arr_foldl_push _ (fun id => lits[id]!.2), Array.toList_append,
    arr_foldl_push _ (fun id => lits[id]!.2)]
  simp

/-- info: 'Leangrep.Globset.Strategy.matchesInto_append_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strategy.matchesInto_append_prefix

theorem Strategy.matchesInto_append_suffix (lits : Array (ByteArray × Nat)) (rk : RabinKarp)
    (c : Candidate) (out : Array Nat) :
    (Strategy.suffix lits rk).matchesInto c out = out ++ (Strategy.suffix lits rk).matchesInto c #[] := by
  apply Array.toList_inj.mp
  simp only [Strategy.matchesInto]
  rw [arr_foldl_push _ (fun id => lits[id]!.2), Array.toList_append,
    arr_foldl_push _ (fun id => lits[id]!.2)]
  simp

/-- info: 'Leangrep.Globset.Strategy.matchesInto_append_suffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strategy.matchesInto_append_suffix

theorem Strategy.matchesInto_append_basenamePrefix (lits : Array (ByteArray × Nat)) (rk : RabinKarp)
    (c : Candidate) (out : Array Nat) :
    (Strategy.basenamePrefix lits rk).matchesInto c out =
      out ++ (Strategy.basenamePrefix lits rk).matchesInto c #[] := by
  apply Array.toList_inj.mp
  simp only [Strategy.matchesInto]
  rw [arr_foldl_push _ (fun id => lits[id]!.2), Array.toList_append,
    arr_foldl_push _ (fun id => lits[id]!.2)]
  simp

/-- info: 'Leangrep.Globset.Strategy.matchesInto_append_basenamePrefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strategy.matchesInto_append_basenamePrefix

theorem Strategy.matchesInto_append_basenameSuffix (lits : Array (ByteArray × Nat)) (rk : RabinKarp)
    (c : Candidate) (out : Array Nat) :
    (Strategy.basenameSuffix lits rk).matchesInto c out =
      out ++ (Strategy.basenameSuffix lits rk).matchesInto c #[] := by
  apply Array.toList_inj.mp
  simp only [Strategy.matchesInto]
  rw [arr_foldl_push _ (fun id => lits[id]!.2), Array.toList_append,
    arr_foldl_push _ (fun id => lits[id]!.2)]
  simp

/-- info: 'Leangrep.Globset.Strategy.matchesInto_append_basenameSuffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strategy.matchesInto_append_basenameSuffix

theorem literal_hits (m : Std.HashMap ByteArray (Array Nat)) (c : Candidate) :
    (Strategy.literal m).hits c = (m.getD c.path #[]).toList := by
  simp [Strategy.hits, Strategy.matchesInto]

/-- info: 'Leangrep.Globset.literal_hits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms literal_hits

theorem basenameLiteral_ne_empty (g : Glob) (lit : String) (h : g.basenameLiteral = some lit) :
    lit ≠ "" := by
  obtain ⟨rest, hr, hl⟩ : ∃ rest, g.basenameTokens = some rest ∧ literalString rest = some lit := by
    simpa [Glob.basenameLiteral, Option.bind_eq_some_iff] using h
  have hlb := literalString_eq rest lit hl
  have hne := basenameTokens_ne g rest hr
  intro hl0
  subst hl0
  generalize rest.toList = ts at hlb hne
  cases ts with
  | nil => exact hne rfl
  | cons t ts =>
    cases t <;> simp [litBytes] at hlb

/-- info: 'Leangrep.Globset.basenameLiteral_ne_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms basenameLiteral_ne_empty

theorem new_eq_basenameLiteral (g : Glob) (lit : String) (h : MatchStrategy.new g = .basenameLiteral lit) :
    g.basenameLiteral = some lit := by
  unfold MatchStrategy.new at h
  repeat' split at h
  all_goals first | (simp at h; done) | (injection h with h; subst h; assumption)

theorem new_eq_literal (g : Glob) (lit : String) (h : MatchStrategy.new g = .literal lit) :
    g.literal = some lit := by
  unfold MatchStrategy.new at h
  repeat' split at h
  all_goals first | (simp at h; done) | (injection h with h; subst h; assumption)

theorem new_eq_ext (g : Glob) (ext : String) (h : MatchStrategy.new g = .extension ext) :
    g.ext = some ext := by
  unfold MatchStrategy.new at h
  repeat' split at h
  all_goals first | (simp at h; done) | (injection h with h; subst h; assumption)

theorem ext_ne_empty (g : Glob) (ext : String) (h : g.ext = some ext) : ext ≠ "" := by
  obtain ⟨-, pre, rest, -, -, -, -, he⟩ := ext_tokens g ext h
  intro h0
  rw [he] at h0
  have := congrArg String.length h0
  simp at this

/-- info: 'Leangrep.Globset.ext_ne_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ext_ne_empty

theorem occurs_prefix_iff (a b : ByteArray) : Occurs a b 0 b.size ↔ Strategy.startsWith a b = true := by
  unfold Occurs Strategy.startsWith
  simp only [Nat.zero_add, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    beq_iff_eq]
  exact and_congr_right fun _ => ⟨fun h x hx => (h x hx).symm, fun h x hx => (h x hx).symm⟩

theorem occurs_suffix_iff (a b : ByteArray) :
    (a.size ≤ b.size ∧ Occurs a b (b.size - a.size) b.size) ↔ Strategy.endsWith a b = true := by
  unfold Occurs Strategy.endsWith
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨h1, -, h3⟩
    exact ⟨h1, fun i hi => (h3 i hi).symm⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by omega, fun i hi => (h2 i hi).symm⟩

/-- The glob indices a searcher strategy returns: those of the needles `Q` holds of, given that
`ids` are exactly the ids of those needles. -/
theorem searcher_mem (lits : Array (ByteArray × Nat)) (Q : ByteArray → Prop) (ids : Array Nat)
    (hid : ∀ id, id ∈ ids.toList ↔ id < lits.size ∧ Q lits[id]!.1) (j : Nat) :
    j ∈ (ids.foldl (init := #[]) fun out id => out.push lits[id]!.2).toList ↔
      ∃ e ∈ lits.toList, Q e.1 ∧ e.2 = j := by
  rw [arr_foldl_push _ (fun id => lits[id]!.2)]
  simp only [List.nil_append, List.mem_map]
  constructor
  · rintro ⟨id, hm, rfl⟩
    obtain ⟨hlt, hq⟩ := (hid id).mp hm
    exact ⟨lits[id]!, by simp [getElem!_pos, hlt],
      hq, rfl⟩
  · rintro ⟨e, he, hq, rfl⟩
    obtain ⟨id, hlt, rfl⟩ := List.mem_iff_getElem.mp he
    have hlt' : id < lits.size := by simpa using hlt
    have e : lits.toList[id] = lits[id]! := by simp [hlt']
    rw [e] at hq ⊢
    exact ⟨id, (hid id).mpr ⟨hlt', hq⟩, rfl⟩

/-- info: 'Leangrep.Globset.searcher_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms searcher_mem

theorem basenameLiteral_hits_iff (globs : Array Glob) (p : ByteArray) (hp : HasName p) (j : Nat) :
    j ∈ (Strategy.basenameLiteral (fileAll globs).2.1).hits (Candidate.fromBytes p) ↔
      j < globs.size ∧ (∃ lit, MatchStrategy.new globs[j]! = .basenameLiteral lit) ∧
        GlobMatches globs[j]! p := by
  have hh : (Strategy.basenameLiteral (fileAll globs).2.1).hits (Candidate.fromBytes p) =
      if (Candidate.fromBytes p).basename.isEmpty then []
      else ((fileAll globs).2.1.getD (Candidate.fromBytes p).basename #[]).toList := by
    simp only [Strategy.hits, Strategy.matchesInto]
    split <;> simp
  rw [hh]
  generalize hB : (Candidate.fromBytes p).basename = B
  have hmem : j ∈ ((fileAll globs).2.1.getD B #[]).toList ↔
      j < globs.size ∧ ∃ lit, MatchStrategy.new globs[j]! = .basenameLiteral lit ∧ lit.toUTF8 = B := by
    rw [fileAll_baseLits, List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨hj, hf⟩
      refine ⟨hj, ?_⟩
      revert hf
      cases h : MatchStrategy.new globs[j]! <;> simp
    · rintro ⟨hj, lit, hl, hb⟩
      refine ⟨hj, ?_⟩
      rw [hl]
      simpa using hb
  have hspec : ∀ lit, MatchStrategy.new globs[j]! = .basenameLiteral lit →
      (GlobMatches globs[j]! p ↔ lit.toUTF8 = B) := by
    intro lit hl
    rw [basenameLiteral_spec _ lit (new_eq_basenameLiteral _ _ hl) p hp, hB]
    exact eq_comm
  have hne : ∀ lit, MatchStrategy.new globs[j]! = .basenameLiteral lit → lit.toUTF8.isEmpty = false :=
    fun lit hl => toUTF8_isEmpty_false _ (basenameLiteral_ne_empty _ _ (new_eq_basenameLiteral _ _ hl))
  by_cases hE : B.isEmpty = true
  · simp only [hE, ↓reduceIte]
    simp only [List.not_mem_nil, false_iff]
    rintro ⟨-, ⟨lit, hl⟩, hm⟩
    have := (hspec lit hl).mp hm
    rw [← this, hne lit hl] at hE
    exact absurd hE (by decide)
  · have hE' : B.isEmpty = false := by simpa using hE
    simp only [hE', Bool.false_eq_true, ↓reduceIte]
    rw [hmem]
    constructor
    · rintro ⟨hj, lit, hl, hb⟩
      exact ⟨hj, ⟨lit, hl⟩, (hspec lit hl).mpr hb⟩
    · rintro ⟨hj, ⟨lit, hl⟩, hm⟩
      exact ⟨hj, lit, hl, (hspec lit hl).mp hm⟩

/-- info: 'Leangrep.Globset.basenameLiteral_hits_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms basenameLiteral_hits_iff

theorem extension_hits_iff (globs : Array Glob) (p : ByteArray) (hp : HasName p) (j : Nat) :
    j ∈ (Strategy.extension (fileAll globs).2.2.1).hits (Candidate.fromBytes p) ↔
      j < globs.size ∧ (∃ ext, MatchStrategy.new globs[j]! = .extension ext) ∧
        GlobMatches globs[j]! p := by
  have hh : (Strategy.extension (fileAll globs).2.2.1).hits (Candidate.fromBytes p) =
      if (Candidate.fromBytes p).ext.isEmpty then []
      else ((fileAll globs).2.2.1.getD (Candidate.fromBytes p).ext #[]).toList := by
    simp only [Strategy.hits, Strategy.matchesInto]
    split <;> simp
  rw [hh]
  generalize hB : (Candidate.fromBytes p).ext = B
  have hmem : j ∈ ((fileAll globs).2.2.1.getD B #[]).toList ↔
      j < globs.size ∧ ∃ ext, MatchStrategy.new globs[j]! = .extension ext ∧ ext.toUTF8 = B := by
    rw [fileAll_exts, List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨hj, hf⟩
      refine ⟨hj, ?_⟩
      revert hf
      cases h : MatchStrategy.new globs[j]! <;> simp
    · rintro ⟨hj, ext, hl, hb⟩
      refine ⟨hj, ?_⟩
      rw [hl]
      simpa using hb
  have hspec : ∀ ext, MatchStrategy.new globs[j]! = .extension ext →
      (GlobMatches globs[j]! p ↔ ext.toUTF8 = B) := by
    intro ext hl
    rw [ext_spec _ ext (new_eq_ext _ _ hl) p hp, hB]
    exact eq_comm
  have hne : ∀ ext, MatchStrategy.new globs[j]! = .extension ext → ext.toUTF8.isEmpty = false :=
    fun ext hl => toUTF8_isEmpty_false _ (ext_ne_empty _ _ (new_eq_ext _ _ hl))
  by_cases hE : B.isEmpty = true
  · simp only [hE, ↓reduceIte]
    simp only [List.not_mem_nil, false_iff]
    rintro ⟨-, ⟨ext, hl⟩, hm⟩
    have := (hspec ext hl).mp hm
    rw [← this, hne ext hl] at hE
    exact absurd hE (by decide)
  · have hE' : B.isEmpty = false := by simpa using hE
    simp only [hE', Bool.false_eq_true, ↓reduceIte]
    rw [hmem]
    constructor
    · rintro ⟨hj, ext, hl, hb⟩
      exact ⟨hj, ⟨ext, hl⟩, (hspec ext hl).mpr hb⟩
    · rintro ⟨hj, ⟨ext, hl⟩, hm⟩
      exact ⟨hj, ext, hl, (hspec ext hl).mp hm⟩

/-- info: 'Leangrep.Globset.extension_hits_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms extension_hits_iff

theorem literal_hits_filed (globs : Array Glob) (c : Candidate) (j : Nat) :
    j ∈ (Strategy.literal (fileAll globs).1).hits c ↔ j ∈ filedLiteral globs c.path := by
  rw [literal_hits, fileAll_lits]

/-- info: 'Leangrep.Globset.literal_hits_filed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms literal_hits_filed

theorem filedLiteral_literal (globs : Array Glob) (j : Nat) (hj : j < globs.size) (lit : String)
    (h : MatchStrategy.new globs[j]! = .literal lit) (p : ByteArray) :
    j ∈ filedLiteral globs p ↔ GlobMatches globs[j]! p := by
  rw [literal_spec _ lit (new_eq_literal _ _ h) p]
  simp only [filedLiteral, List.mem_filter, List.mem_range, hj, h, true_and, decide_eq_true_eq]
  exact eq_comm

/-- info: 'Leangrep.Globset.filedLiteral_literal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms filedLiteral_literal

theorem filedLiteral_suffix (globs : Array Glob) (j : Nat) (hj : j < globs.size) (suf : String)
    (h : MatchStrategy.new globs[j]! = .suffix suf true) (p : ByteArray) :
    j ∈ filedLiteral globs p ↔ p = (suf.drop 1).toString.toUTF8 := by
  simp only [filedLiteral, List.mem_filter, List.mem_range, hj, h, true_and, decide_eq_true_eq]
  exact eq_comm

/-- info: 'Leangrep.Globset.filedLiteral_suffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms filedLiteral_suffix

theorem literal_hits_iff (globs : Array Glob) (p : ByteArray) (j : Nat) :
    j ∈ (Strategy.literal (fileAll globs).1).hits (Candidate.fromBytes p) ↔
      j < globs.size ∧
        ((∃ lit, MatchStrategy.new globs[j]! = .literal lit ∧ GlobMatches globs[j]! p) ∨
         (∃ suf, MatchStrategy.new globs[j]! = .suffix suf true ∧
            p = (suf.drop 1).toString.toUTF8)) := by
  rw [literal_hits_filed]
  change j ∈ filedLiteral globs p ↔ _
  constructor
  · intro hmem
    have hj : j < globs.size := by
      unfold filedLiteral at hmem
      exact List.mem_range.mp (List.mem_filter.mp hmem).1
    refine ⟨hj, ?_⟩
    have hf := (List.mem_filter.mp hmem).2
    cases h : MatchStrategy.new globs[j]! with
    | literal lit => exact Or.inl ⟨lit, rfl, (filedLiteral_literal globs j hj lit h p).mp hmem⟩
    | suffix suf comp =>
      cases comp
      · simp [h] at hf
      · exact Or.inr ⟨suf, rfl, (filedLiteral_suffix globs j hj suf h p).mp hmem⟩
    | _ => simp [h] at hf
  · rintro ⟨hj, ⟨lit, hl, hm⟩ | ⟨suf, hl, hp⟩⟩
    · exact (filedLiteral_literal globs j hj lit hl p).mpr hm
    · exact (filedLiteral_suffix globs j hj suf hl p).mpr hp

/-- info: 'Leangrep.Globset.literal_hits_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms literal_hits_iff

theorem map_fst_getElem! (lits : Array (ByteArray × Nat)) (id : Nat) (h : id < lits.size) :
    (lits.map (·.1))[id]! = lits[id]!.1 := by
  simp [h]

theorem suffix_hits_iff (globs : Array Glob) (rk : RabinKarp)
    (hrk : RabinKarp.newSuffix ((fileAll globs).2.2.2.2.1.map (·.1)) = some rk) (p : ByteArray)
    (j : Nat) :
    j ∈ (Strategy.suffix (fileAll globs).2.2.2.2.1 rk).hits (Candidate.fromBytes p) ↔
      j < globs.size ∧ ∃ suf comp, MatchStrategy.new globs[j]! = .suffix suf comp ∧
        Strategy.endsWith suf.toUTF8 p = true := by
  generalize hL : (fileAll globs).2.2.2.2.1 = lits at hrk
  have hid : ∀ id, id ∈ (rk.suffixIds (Candidate.fromBytes p).path).toList ↔
      id < lits.size ∧ Strategy.endsWith lits[id]!.1 p = true := by
    intro id
    rw [suffixIds_spec _ rk hrk]
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq,
      Array.size_map]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [map_fst_getElem! _ _ h1] at h2
      exact (occurs_suffix_iff _ _).mp h2
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [map_fst_getElem! _ _ h1]
      exact (occurs_suffix_iff _ _).mpr h2
  change j ∈ ((rk.suffixIds (Candidate.fromBytes p).path).foldl (init := #[])
    fun out id => out.push lits[id]!.2).toList ↔ _
  rw [searcher_mem lits (fun pat => Strategy.endsWith pat p = true) _ hid, ← hL, fileAll_suffixes]
  simp only [List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨e, ⟨i, hi, he⟩, hq, hj⟩
    cases h : MatchStrategy.new globs[i]! with
    | suffix suf comp =>
      simp only [h, Option.some.injEq] at he
      subst he
      subst hj
      exact ⟨hi, suf, comp, h, hq⟩
    | _ => simp [h] at he
  · rintro ⟨hj, suf, comp, h, hq⟩
    exact ⟨(suf.toUTF8, j), ⟨j, hj, by simp [h]⟩, hq, rfl⟩

/-- info: 'Leangrep.Globset.suffix_hits_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms suffix_hits_iff

theorem prefix_hits_iff (globs : Array Glob) (rk : RabinKarp)
    (hrk : RabinKarp.new ((fileAll globs).2.2.2.1.map (·.1)) = some rk) (p : ByteArray) (j : Nat) :
    j ∈ (Strategy.prefix (fileAll globs).2.2.2.1 rk).hits (Candidate.fromBytes p) ↔
      j < globs.size ∧ (∃ pre, MatchStrategy.new globs[j]! = .prefix pre) ∧ GlobMatches globs[j]! p := by
  generalize hL : (fileAll globs).2.2.2.1 = lits at hrk
  have hid : ∀ id, id ∈ (rk.prefixIds (Candidate.fromBytes p).path).toList ↔
      id < lits.size ∧ Strategy.startsWith lits[id]!.1 p = true := by
    intro id
    rw [prefixIds_spec _ rk hrk]
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq,
      Array.size_map]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [map_fst_getElem! _ _ h1] at h2
      exact (occurs_prefix_iff _ _).mp h2
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [map_fst_getElem! _ _ h1]
      exact (occurs_prefix_iff _ _).mpr h2
  change j ∈ ((rk.prefixIds (Candidate.fromBytes p).path).foldl (init := #[])
    fun out id => out.push lits[id]!.2).toList ↔ _
  rw [searcher_mem lits (fun pat => Strategy.startsWith pat p = true) _ hid, ← hL, fileAll_prefixes]
  simp only [List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨e, ⟨i, hi, he⟩, hq, hj⟩
    cases h : MatchStrategy.new globs[i]! with
    | «prefix» pre =>
      simp only [h, Option.some.injEq] at he
      subst he
      subst hj
      exact ⟨hi, ⟨pre, h⟩, (prefix_spec _ pre h p).mpr hq⟩
    | _ => simp [h] at he
  · rintro ⟨hj, ⟨pre, h⟩, hm⟩
    exact ⟨(pre.toUTF8, j), ⟨j, hj, by simp [h]⟩, (prefix_spec _ pre h p).mp hm, rfl⟩

/-- info: 'Leangrep.Globset.prefix_hits_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prefix_hits_iff

theorem basenamePrefix_hits_iff (globs : Array Glob) (rk : RabinKarp)
    (hrk : RabinKarp.new ((fileAll globs).2.2.2.2.2.2.1.map (·.1)) = some rk) (p : ByteArray) (j : Nat) :
    j ∈ (Strategy.basenamePrefix (fileAll globs).2.2.2.2.2.2.1 rk).hits (Candidate.fromBytes p) ↔
      j < globs.size ∧ (∃ pre, MatchStrategy.new globs[j]! = .basenamePrefix pre) ∧ GlobMatches globs[j]! p := by
  generalize hL : (fileAll globs).2.2.2.2.2.2.1 = lits at hrk
  have hid : ∀ id, id ∈ (rk.prefixIds (Pathutil.lastComponent (Candidate.fromBytes p).path)).toList ↔
      id < lits.size ∧ Strategy.startsWith lits[id]!.1 (Pathutil.lastComponent p) = true := by
    intro id
    rw [prefixIds_spec _ rk hrk]
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq,
      Array.size_map]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [map_fst_getElem! _ _ h1] at h2
      exact (occurs_prefix_iff _ _).mp h2
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [map_fst_getElem! _ _ h1]
      exact (occurs_prefix_iff _ _).mpr h2
  change j ∈ ((rk.prefixIds (Pathutil.lastComponent (Candidate.fromBytes p).path)).foldl (init := #[])
    fun out id => out.push lits[id]!.2).toList ↔ _
  rw [searcher_mem lits (fun pat => Strategy.startsWith pat (Pathutil.lastComponent p) = true) _ hid, ← hL, fileAll_basePrefixes]
  simp only [List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨e, ⟨i, hi, he⟩, hq, hj⟩
    cases h : MatchStrategy.new globs[i]! with
    | basenamePrefix pre =>
      simp only [h, Option.some.injEq] at he
      subst he
      subst hj
      exact ⟨hi, ⟨pre, h⟩, (basenamePrefix_spec _ pre (new_eq_basenamePrefix _ _ h) p).mpr hq⟩
    | _ => simp [h] at he
  · rintro ⟨hj, ⟨pre, h⟩, hm⟩
    exact ⟨(pre.toUTF8, j), ⟨j, hj, by simp [h]⟩, (basenamePrefix_spec _ pre (new_eq_basenamePrefix _ _ h) p).mp hm, rfl⟩

/-- info: 'Leangrep.Globset.basenamePrefix_hits_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms basenamePrefix_hits_iff

theorem basenameSuffix_hits_iff (globs : Array Glob) (rk : RabinKarp)
    (hrk : RabinKarp.newSuffix ((fileAll globs).2.2.2.2.2.2.2.1.map (·.1)) = some rk) (p : ByteArray) (j : Nat) :
    j ∈ (Strategy.basenameSuffix (fileAll globs).2.2.2.2.2.2.2.1 rk).hits (Candidate.fromBytes p) ↔
      j < globs.size ∧ (∃ pre, MatchStrategy.new globs[j]! = .basenameSuffix pre) ∧ GlobMatches globs[j]! p := by
  generalize hL : (fileAll globs).2.2.2.2.2.2.2.1 = lits at hrk
  have hid : ∀ id, id ∈ (rk.suffixIds (Pathutil.lastComponent (Candidate.fromBytes p).path)).toList ↔
      id < lits.size ∧ Strategy.endsWith lits[id]!.1 (Pathutil.lastComponent p) = true := by
    intro id
    rw [suffixIds_spec _ rk hrk]
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq,
      Array.size_map]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [map_fst_getElem! _ _ h1] at h2
      exact (occurs_suffix_iff _ _).mp h2
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [map_fst_getElem! _ _ h1]
      exact (occurs_suffix_iff _ _).mpr h2
  change j ∈ ((rk.suffixIds (Pathutil.lastComponent (Candidate.fromBytes p).path)).foldl (init := #[])
    fun out id => out.push lits[id]!.2).toList ↔ _
  rw [searcher_mem lits (fun pat => Strategy.endsWith pat (Pathutil.lastComponent p) = true) _ hid, ← hL, fileAll_baseSuffixes]
  simp only [List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨e, ⟨i, hi, he⟩, hq, hj⟩
    cases h : MatchStrategy.new globs[i]! with
    | basenameSuffix pre =>
      simp only [h, Option.some.injEq] at he
      subst he
      subst hj
      exact ⟨hi, ⟨pre, h⟩, (basenameSuffix_spec _ pre (new_eq_basenameSuffix _ _ h) p).mpr hq⟩
    | _ => simp [h] at he
  · rintro ⟨hj, ⟨pre, h⟩, hm⟩
    exact ⟨(pre.toUTF8, j), ⟨j, hj, by simp [h]⟩, (basenameSuffix_spec _ pre (new_eq_basenameSuffix _ _ h) p).mp hm, rfl⟩

/-- info: 'Leangrep.Globset.basenameSuffix_hits_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms basenameSuffix_hits_iff

/-! ### P13.54: what the three regex strategies return -/

/-- The link that stays tested, not proved: the glob's regex, run by the regex engine, decides
`GlobMatches`. (Run: 0 of 25,271,140; and `Matches` against Rust's answers: 0 of 118,456.) -/
def RegexAgrees (g : Glob) : Prop :=
  ∀ re, newRegex g.re = .ok re → ∀ p : ByteArray, re.isMatch (.new p) = true ↔ GlobMatches g p

/-- The strategies that run a glob's regex: for these the guarantee rests on `RegexAgrees`. -/
def UsesRegex : MatchStrategy → Prop
  | .regex | .requiredExtension _ | .component _ => True
  | _ => False

theorem rel2_mem_left {α β : Type} {R : α → β → Prop} :
    ∀ (l : List α) (r : List β), Rel2 R l r → ∀ a ∈ l, ∃ b ∈ r, R a b
  | [], [], _, a, ha => by simp at ha
  | a :: as, b :: bs, h, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨b, by simp, h.1⟩
    · obtain ⟨y, hy, hR⟩ := rel2_mem_left as bs h.2 x hx
      exact ⟨y, List.mem_cons_of_mem _ hy, hR⟩

theorem rel2_mem_right {α β : Type} {R : α → β → Prop} :
    ∀ (l : List α) (r : List β), Rel2 R l r → ∀ b ∈ r, ∃ a ∈ l, R a b
  | [], [], _, b, hb => by simp at hb
  | a :: as, b :: bs, h, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨a, by simp, h.1⟩
    · obtain ⟨y, hy, hR⟩ := rel2_mem_right as bs h.2 x hx
      exact ⟨y, List.mem_cons_of_mem _ hy, hR⟩

/-- A `foldl` that pushes `f e` onto `out` for the entries `P` holds of. -/
theorem arr_foldl_cond {α β : Type} (es : Array α) (P : α → Bool) (f : α → β) (out : Array β) :
    (es.foldl (init := out) fun out e => if P e = true then out.push (f e) else out).toList =
      out.toList ++ (es.toList.filter P).map f := by
  rw [← Array.foldl_toList]
  generalize es.toList = l
  induction l generalizing out with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.filter_cons]
    by_cases h : P a = true
    · simp [h, ih]
    · simp [h, ih]

theorem new_eq_requiredExtension (g : Glob) (ext : String) (h : MatchStrategy.new g = .requiredExtension ext) :
    g.requiredExt = some ext := by
  unfold MatchStrategy.new at h
  repeat' split at h
  all_goals first | (simp at h; done) | (injection h with h; subst h; assumption)

theorem requiredExt_ne_empty (g : Glob) (ext : String) (h : g.requiredExt = some ext) : ext ≠ "" := by
  obtain ⟨-, pre, rest, -, -, -, he⟩ := requiredExt_tokens g ext h
  intro h0
  rw [he] at h0
  have := congrArg String.length h0
  simp at this

theorem regex_hits (rs : Array (Nat × Meta.Regex)) (c : Candidate) :
    (Strategy.regex rs).hits c = (rs.toList.filter fun e => Strategy.isMatchRe e.2 c).map (·.1) := by
  simp only [Strategy.hits, Strategy.matchesInto]
  exact (arr_foldl_cond rs (fun e => Strategy.isMatchRe e.2 c) (·.1) #[]).trans (by simp)

theorem Strategy.matchesInto_append_regex (rs : Array (Nat × Meta.Regex)) (c : Candidate) (out : Array Nat) :
    (Strategy.regex rs).matchesInto c out = out ++ (Strategy.regex rs).matchesInto c #[] := by
  apply Array.toList_inj.mp
  simp only [Strategy.matchesInto]
  rw [arr_foldl_cond rs (fun e => Strategy.isMatchRe e.2 c) (·.1) out, Array.toList_append,
    arr_foldl_cond rs (fun e => Strategy.isMatchRe e.2 c) (·.1) #[]]
  simp

theorem regex_hits_iff (globs : Array Glob) (rs : Array (Nat × Meta.Regex))
    (hrs : Rel2 CompOK rs.toList (fileAll globs).2.2.2.2.2.2.2.2.2.toList)
    (hag : ∀ j, j < globs.size → MatchStrategy.new globs[j]! = .regex → RegexAgrees globs[j]!)
    (p : ByteArray) (j : Nat) :
    j ∈ (Strategy.regex rs).hits (Candidate.fromBytes p) ↔
      j < globs.size ∧ MatchStrategy.new globs[j]! = .regex ∧ GlobMatches globs[j]! p := by
  rw [regex_hits, List.mem_map]
  simp only [List.mem_filter]
  rw [fileAll_regexes] at hrs
  constructor
  · rintro ⟨e, ⟨he, hm⟩, rfl⟩
    obtain ⟨b, hb, hb1, hb2⟩ := rel2_mem_left _ _ hrs e he
    simp only [List.mem_filterMap, List.mem_range] at hb
    obtain ⟨i, hi, hb⟩ := hb
    cases hn : MatchStrategy.new globs[i]! with
    | regex =>
      simp only [hn, Option.some.injEq] at hb
      subst hb
      simp only at hb1 hb2
      subst hb1
      exact ⟨hi, hn, (hag e.1 hi hn _ hb2 p).mp hm⟩
    | _ => simp [hn] at hb
  · rintro ⟨hj, hn, hm⟩
    obtain ⟨e, he, hc1, hc2⟩ := rel2_mem_right _ _ hrs (j, globs[j]!.regex)
      (by simp only [List.mem_filterMap, List.mem_range]; exact ⟨j, hj, by simp [hn]⟩)
    refine ⟨e, ⟨he, ?_⟩, hc1⟩
    exact (hag j hj hn _ hc2 p).mpr hm

/-- info: 'Leangrep.Globset.regex_hits_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms regex_hits_iff

/-- info: 'Leangrep.Globset.Strategy.matchesInto_append_regex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strategy.matchesInto_append_regex

theorem requiredExtension_hits (m : Std.HashMap ByteArray (Array (Nat × Meta.Regex))) (c : Candidate) :
    (Strategy.requiredExtension m).hits c =
      if c.ext.isEmpty = true then []
      else ((m.getD c.ext #[]).toList.filter fun e => Strategy.isMatchRe e.2 c).map (·.1) := by
  simp only [Strategy.hits, Strategy.matchesInto]
  split
  · simp
  · exact (arr_foldl_cond (m.getD c.ext #[]) (fun (e : Nat × Meta.Regex) => Strategy.isMatchRe e.2 c) (·.1) #[]).trans (by simp)

theorem Strategy.matchesInto_append_requiredExtension (m : Std.HashMap ByteArray (Array (Nat × Meta.Regex)))
    (c : Candidate) (out : Array Nat) :
    (Strategy.requiredExtension m).matchesInto c out =
      out ++ (Strategy.requiredExtension m).matchesInto c #[] := by
  apply Array.toList_inj.mp
  simp only [Strategy.matchesInto]
  split
  · simp
  · rw [arr_foldl_cond (m.getD c.ext #[]) (fun (e : Nat × Meta.Regex) => Strategy.isMatchRe e.2 c) (·.1) out, Array.toList_append,
      arr_foldl_cond (m.getD c.ext #[]) (fun (e : Nat × Meta.Regex) => Strategy.isMatchRe e.2 c) (·.1) #[]]
    simp

/-- info: 'Leangrep.Globset.Strategy.matchesInto_append_requiredExtension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Strategy.matchesInto_append_requiredExtension

theorem requiredExtension_hits_iff (globs : Array Glob)
    (m : Std.HashMap ByteArray (Array (Nat × Meta.Regex)))
    (hm : ReqOK (fileAll globs).2.2.2.2.2.1 m)
    (hag : ∀ j, j < globs.size → (∃ ext, MatchStrategy.new globs[j]! = .requiredExtension ext) →
      RegexAgrees globs[j]!)
    (p : ByteArray) (hp : HasName p) (j : Nat) :
    j ∈ (Strategy.requiredExtension m).hits (Candidate.fromBytes p) ↔
      j < globs.size ∧ (∃ ext, MatchStrategy.new globs[j]! = .requiredExtension ext) ∧
        GlobMatches globs[j]! p := by
  rw [requiredExtension_hits]
  generalize hB : (Candidate.fromBytes p).ext = B
  have hmatchB : ∀ ext, MatchStrategy.new globs[j]! = .requiredExtension ext →
      GlobMatches globs[j]! p → ext.toUTF8 = B := by
    intro ext hn hmatch
    rw [← hB]
    exact (requiredExt_spec _ ext (new_eq_requiredExtension _ _ hn) p hp hmatch).symm
  by_cases hE : B.isEmpty = true
  · simp only [hE, ↓reduceIte, List.not_mem_nil, false_iff]
    rintro ⟨-, ⟨ext, hn⟩, hmatch⟩
    have := hmatchB ext hn hmatch
    have hne := toUTF8_isEmpty_false _ (requiredExt_ne_empty _ _ (new_eq_requiredExtension _ _ hn))
    rw [this] at hne
    rw [hne] at hE
    exact absurd hE (by decide)
  · simp only [hE, Bool.false_eq_true, ↓reduceIte, List.mem_map, List.mem_filter]
    have hmB := hm B
    constructor
    · rintro ⟨e, ⟨he, hmt⟩, rfl⟩
      obtain ⟨b, hb, hb1, hb2⟩ := rel2_mem_left _ _ hmB e he
      rw [fileAll_requiredExts] at hb
      simp only [List.mem_map, List.mem_filter, List.mem_range] at hb
      obtain ⟨i, ⟨hi, hf⟩, rfl⟩ := hb
      cases hn : MatchStrategy.new globs[i]! with
      | requiredExtension ext =>
        simp only [hn] at hf
        simp only at hb1 hb2
        subst hb1
        exact ⟨hi, ⟨ext, hn⟩, (hag e.1 hi ⟨ext, hn⟩ _ hb2 p).mp hmt⟩
      | _ => simp [hn] at hf
    · rintro ⟨hj, ⟨ext, hn⟩, hmatch⟩
      have hB' := hmatchB ext hn hmatch
      have hmem : (j, globs[j]!.regex) ∈ ((fileAll globs).2.2.2.2.2.1.getD B #[]).toList := by
        rw [fileAll_requiredExts]
        simp only [List.mem_map, List.mem_filter, List.mem_range]
        exact ⟨j, ⟨hj, by simp only [hn, decide_eq_true_eq]; exact hB'⟩, rfl⟩
      obtain ⟨e, he, hc1, hc2⟩ := rel2_mem_right _ _ hmB _ hmem
      exact ⟨e, ⟨he, (hag j hj ⟨ext, hn⟩ _ hc2 p).mpr hmatch⟩, hc1⟩

/-- info: 'Leangrep.Globset.requiredExtension_hits_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms requiredExtension_hits_iff

/-- The indices the component scan pushes for the component start `s`: the literals that begin there
(`prefixIds`), those whose glob's regex matches, as glob indices. -/
def compAt (lits : Array (ByteArray × Nat × Meta.Regex)) (rk : RabinKarp) (c : Candidate) (s : Nat) :
    List Nat :=
  ((rk.prefixIds (c.path.extract s c.path.size)).toList.filter fun id =>
    Strategy.isMatchRe lits[id]!.2.2 c).map fun id => lits[id]!.2.1

/-- All of them: the start of the path, then the byte after each `/`. -/
def compAll (lits : Array (ByteArray × Nat × Meta.Regex)) (rk : RabinKarp) (c : Candidate) : List Nat :=
  compAt lits rk c 0 ++
    ((List.range c.path.size).filter fun j => c.path[j]! == '/'.toUInt8).flatMap fun j =>
      compAt lits rk c (j + 1)

theorem fold_range_at (p : ByteArray) (at_ : Nat → Array Nat → Array Nat) (F : Nat → List Nat)
    (hat : ∀ s o, (at_ s o).toList = o.toList ++ F s) (n : Nat) (init : Array Nat) :
    ((List.range n).foldl (fun out j => if p[j]! == '/'.toUInt8 then at_ (j + 1) out else out) init).toList =
      init.toList ++ ((List.range n).filter fun j => p[j]! == '/'.toUInt8).flatMap fun j => F (j + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.filter_append, List.flatMap_append]
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases h : (p[n]! == '/'.toUInt8) = true
    · simp only [h, ↓reduceIte]
      rw [hat, ih]
      simp [h, List.append_assoc]
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      simp [h]

theorem componentInto_toList (lits : Array (ByteArray × Nat × Meta.Regex)) (rk : RabinKarp)
    (c : Candidate) (out : Array Nat) :
    (Strategy.componentInto lits rk c out).toList = out.toList ++ compAll lits rk c := by
  unfold Strategy.componentInto compAll
  dsimp only
  have hat : ∀ (s : Nat) (o : Array Nat), ((rk.prefixIds (c.path.extract s c.path.size)).foldl (init := o)
      fun (out : Array Nat) (id : Nat) =>
        if Strategy.isMatchRe lits[id]!.2.2 c then out.push lits[id]!.2.1 else out).toList =
        o.toList ++ compAt lits rk c s := fun s o =>
    arr_foldl_cond (rk.prefixIds (c.path.extract s c.path.size))
      (fun id => Strategy.isMatchRe lits[id]!.2.2 c) (fun id => lits[id]!.2.1) o
  rw [fold_range_at c.path _ (compAt lits rk c) hat, hat 0 out, List.append_assoc]

theorem Strategy.matchesInto_append_component (lits : Array (ByteArray × Nat × Meta.Regex))
    (rk : RabinKarp) (c : Candidate) (out : Array Nat) :
    (Strategy.component lits rk).matchesInto c out =
      out ++ (Strategy.component lits rk).matchesInto c #[] := by
  apply Array.toList_inj.mp
  simp only [Strategy.matchesInto]
  rw [componentInto_toList, Array.toList_append, componentInto_toList]
  simp

/-- info: 'Leangrep.Globset.Strategy.matchesInto_append_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strategy.matchesInto_append_component

theorem map_fst3_getElem! (lits : Array (ByteArray × Nat × Meta.Regex)) (id : Nat) (h : id < lits.size) :
    (lits.map (·.1))[id]! = lits[id]!.1 := by
  simp [h]

theorem compAt_mem (lits : Array (ByteArray × Nat × Meta.Regex)) (rk : RabinKarp)
    (hrk : RabinKarp.new (lits.map (·.1)) = some rk) (c : Candidate) (s j : Nat) :
    j ∈ compAt lits rk c s ↔
      ∃ id, id < lits.size ∧ Strategy.startsWith lits[id]!.1 (c.path.extract s c.path.size) = true ∧
        Strategy.isMatchRe lits[id]!.2.2 c = true ∧ lits[id]!.2.1 = j := by
  unfold compAt
  rw [prefixIds_spec _ rk hrk]
  simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq,
    Array.size_map]
  constructor
  · rintro ⟨id, ⟨⟨h1, h2⟩, h3⟩, h4⟩
    rw [map_fst3_getElem! _ _ h1] at h2
    exact ⟨id, h1, (occurs_prefix_iff _ _).mp h2, h3, h4⟩
  · rintro ⟨id, h1, h2, h3, h4⟩
    refine ⟨id, ⟨⟨h1, ?_⟩, h3⟩, h4⟩
    rw [map_fst3_getElem! _ _ h1]
    exact (occurs_prefix_iff _ _).mpr h2

theorem component_hits (lits : Array (ByteArray × Nat × Meta.Regex)) (rk : RabinKarp)
    (hrk : RabinKarp.new (lits.map (·.1)) = some rk) (c : Candidate) (i : Nat) :
    i ∈ (Strategy.component lits rk).hits c ↔
      ∃ id, id < lits.size ∧ lits[id]!.2.1 = i ∧ lits[id]!.2.2.isMatch (.new c.path) = true ∧
        ∃ s, s ≤ c.path.size ∧ (s = 0 ∨ c.path[s - 1]! = 47) ∧
          Strategy.startsWith lits[id]!.1 (c.path.extract s c.path.size) = true := by
  have hh : (Strategy.component lits rk).hits c = compAll lits rk c := by
    simp [Strategy.hits, Strategy.matchesInto, componentInto_toList]
  rw [hh]
  unfold compAll
  rw [List.mem_append, List.mem_flatMap]
  simp only [List.mem_filter, List.mem_range, compAt_mem lits rk hrk, beq_iff_eq, slash_toUInt8]
  constructor
  · rintro (⟨id, h1, h2, h3, h4⟩ | ⟨k, ⟨hk, hb⟩, id, h1, h2, h3, h4⟩)
    · exact ⟨id, h1, h4, h3, 0, Nat.zero_le _, Or.inl rfl, h2⟩
    · exact ⟨id, h1, h4, h3, k + 1, hk, Or.inr (by simpa using hb), h2⟩
  · rintro ⟨id, h1, h4, h3, s, hs, hs0, h2⟩
    rcases s with _ | k
    · exact Or.inl ⟨id, h1, h2, h3, h4⟩
    · rcases hs0 with h | h
      · omega
      · exact Or.inr ⟨k, ⟨hs, by simpa using h⟩, id, h1, h2, h3, h4⟩

/-- info: 'Leangrep.Globset.component_hits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms component_hits

theorem component_hits_iff (globs : Array Glob) (cs : Array (ByteArray × Nat × Meta.Regex)) (rk : RabinKarp)
    (hcs : Rel2 CompOKc cs.toList (fileAll globs).2.2.2.2.2.2.2.2.1.toList)
    (hrk : RabinKarp.new (cs.map (·.1)) = some rk)
    (hag : ∀ j, j < globs.size → (∃ lit, MatchStrategy.new globs[j]! = .component lit) →
      RegexAgrees globs[j]!)
    (p : ByteArray) (j : Nat) :
    j ∈ (Strategy.component cs rk).hits (Candidate.fromBytes p) ↔
      j < globs.size ∧ (∃ lit, MatchStrategy.new globs[j]! = .component lit) ∧ GlobMatches globs[j]! p := by
  rw [component_hits cs rk hrk]
  have hT := fileAll_components globs
  constructor
  · rintro ⟨id, hid, hj, hm, -⟩
    have hmem : cs[id]! ∈ cs.toList := by simp [getElem!_pos, hid]
    obtain ⟨b, hb, hb1, hb2, hb3⟩ := rel2_mem_left _ _ hcs _ hmem
    rw [hT] at hb
    simp only [List.mem_filterMap, List.mem_range] at hb
    obtain ⟨i, hi, hb⟩ := hb
    cases hn : MatchStrategy.new globs[i]! with
    | component lit =>
      simp only [hn, Option.some.injEq] at hb
      subst hb
      simp only at hb2 hb3
      have hji : j = i := hj.symm.trans hb2
      subst hji
      exact ⟨hi, ⟨lit, hn⟩, (hag j hi ⟨lit, hn⟩ _ hb3 p).mp hm⟩
    | _ => simp [hn] at hb
  · rintro ⟨hj, ⟨lit, hn⟩, hmatch⟩
    obtain ⟨s, hs1, hs2, hs3⟩ := componentLiteral_spec _ lit (new_eq_component _ _ hn) p hmatch
    have hmem : (lit.toUTF8, j, globs[j]!.regex) ∈ (fileAll globs).2.2.2.2.2.2.2.2.1.toList := by
      rw [hT]
      simp only [List.mem_filterMap, List.mem_range]
      exact ⟨j, hj, by simp [hn]⟩
    obtain ⟨e, he, hc1, hc2, hc3⟩ := rel2_mem_right _ _ hcs _ hmem
    obtain ⟨id, hid, he'⟩ := List.mem_iff_getElem.mp he
    have hid' : id < cs.size := by simpa using hid
    have e' : cs.toList[id] = cs[id]! := by simp [hid']
    rw [← he', e'] at hc1 hc2 hc3
    simp only at hc1 hc2 hc3
    refine ⟨id, hid', hc2, (hag j hj ⟨lit, hn⟩ _ hc3 p).mpr hmatch, s, hs1, hs2, ?_⟩
    rw [hc1]
    exact hs3

/-- info: 'Leangrep.Globset.component_hits_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms component_hits_iff

theorem Strategy.matchesInto_append (s : Strategy) (c : Candidate) (out : Array Nat) :
    s.matchesInto c out = out ++ s.matchesInto c #[] := by
  cases s with
  | literal m => exact Strategy.matchesInto_append_literal m c out
  | basenameLiteral m => exact Strategy.matchesInto_append_basenameLiteral m c out
  | extension m => exact Strategy.matchesInto_append_extension m c out
  | «prefix» lits rk => exact Strategy.matchesInto_append_prefix lits rk c out
  | suffix lits rk => exact Strategy.matchesInto_append_suffix lits rk c out
  | requiredExtension m => exact Strategy.matchesInto_append_requiredExtension m c out
  | basenamePrefix lits rk => exact Strategy.matchesInto_append_basenamePrefix lits rk c out
  | basenameSuffix lits rk => exact Strategy.matchesInto_append_basenameSuffix lits rk c out
  | component lits rk => exact Strategy.matchesInto_append_component lits rk c out
  | regex rs => exact Strategy.matchesInto_append_regex rs c out

/-- info: 'Leangrep.Globset.Strategy.matchesInto_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strategy.matchesInto_append

/-- The fold of `matchesInto` over a list of strategies appends the concatenation of their `hits`
(P13.55; `Strategy.matchesInto_append`). -/
theorem foldl_matchesInto (c : Candidate) (l : List Strategy) (out : Array Nat) :
    (l.foldl (fun out s => s.matchesInto c out) out).toList = out.toList ++ l.flatMap (·.hits c) := by
  induction l generalizing out with
  | nil => simp
  | cons s l ih =>
    rw [List.foldl_cons, ih, Strategy.matchesInto_append s c out]
    simp [Strategy.hits, List.append_assoc]

/-- The dedup fold of `GlobSet.matchesCandidate` on a list that is `Pairwise (· ≤ ·)`: the result is
`Pairwise (· < ·)` and has the members of `out` and of the list (P13.55). -/
theorem dedup_aux (l : List Nat) : ∀ (out : Array Nat),
    (out.toList ++ l).Pairwise (· ≤ ·) → out.toList.Pairwise (· < ·) →
    ((l.foldl (fun out i => if out.back? == some i then out else out.push i) out).toList.Pairwise (· < ·) ∧
     ∀ x, x ∈ (l.foldl (fun out i => if out.back? == some i then out else out.push i) out).toList ↔
       x ∈ out.toList ∨ x ∈ l) := by
  induction l with
  | nil => intro out _ h; simpa using h
  | cons i l ih =>
    intro out hl hout
    rw [List.foldl_cons]
    have hl' : (out.toList ++ l).Pairwise (· ≤ ·) := by
      refine hl.sublist ?_
      exact List.Sublist.append_left (List.sublist_cons_self i l) _
    have hxi : ∀ x ∈ out.toList, x ≤ i := by
      intro x hx
      have := List.pairwise_append.mp hl
      exact this.2.2 x hx i (by simp)
    have hcase : out.back? = none ∨ ∃ b, out.back? = some b := by cases out.back? <;> simp
    rcases hcase with hb | ⟨b, hb⟩
    · have h0 : out = #[] := Array.back?_eq_none_iff.mp hb
      have e : (if out.back? == some i then out else out.push i) = out.push i := by simp [hb]
      simp only [e]
      have := ih (out.push i) (by subst h0; simpa using hl) (by subst h0; simp)
      refine ⟨this.1, fun x => ?_⟩
      rw [this.2 x]
      subst h0
      simp
    · obtain ⟨ys, rfl⟩ := Array.back?_eq_some_iff.mp hb
      by_cases hbi : b = i
      · subst hbi
        have e : (if (ys.push b).back? == some b then ys.push b else (ys.push b).push b) = ys.push b := by
          simp
        simp only [e]
        have := ih _ hl' hout
        refine ⟨this.1, fun x => ?_⟩
        rw [this.2 x]
        simp only [Array.toList_push, List.mem_append, List.mem_cons]
        grind
      · have e : (if (ys.push b).back? == some i then ys.push b else (ys.push b).push i) =
            (ys.push b).push i := by simp [hbi]
        simp only [e]
        have hlt : ∀ x ∈ (ys.push b).toList, x < i := by
          intro x hx
          have hbx : x ≤ b := by
            simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · rw [Array.toList_push] at hout
              have := List.pairwise_append.mp hout
              exact Nat.le_of_lt (this.2.2 x hx b (by simp))
            · exact Nat.le_refl _
          have hbi' : b ≤ i := hxi b (by simp)
          exact Nat.lt_of_le_of_lt hbx (Nat.lt_of_le_of_ne hbi' hbi)
        have hout' : (ys.push b |>.push i).toList.Pairwise (· < ·) := by
          rw [Array.toList_push]
          exact List.pairwise_append.mpr ⟨hout, by simp, by simpa using hlt⟩
        have := ih _ (by simpa [List.append_assoc] using hl) hout'
        refine ⟨this.1, fun x => ?_⟩
        rw [this.2 x]
        simp only [Array.toList_push, List.mem_append, List.mem_cons]
        grind

/-- What `GlobSet.matchesCandidate` returns for a non-empty set, both helper theorems at once (P13.55). -/
theorem matchesCandidate_facts (set : GlobSet) (c : Candidate) (hne : set.isEmpty = false) :
    (set.matchesCandidate c).toList.Pairwise (· < ·) ∧
    ∀ i, i ∈ (set.matchesCandidate c).toList ↔ ∃ s ∈ set.strats.toList, i ∈ s.hits c := by
  have hall := foldl_matchesInto c set.strats.toList #[]
  rw [Array.foldl_toList] at hall
  generalize hA : set.strats.foldl (init := #[]) (fun out s => s.matchesInto c out) = A at hall
  have hsorted : (A.mergeSort (· ≤ ·)).toList.Pairwise (· ≤ ·) := by
    have := Array.pairwise_mergeSort (xs := A) (le := fun a b : Nat => decide (a ≤ b))
      (fun a b c h1 h2 => by simpa using Nat.le_trans (by simpa using h1) (by simpa using h2))
      (fun a b => by simpa using Nat.le_total a b)
    simpa using this
  have hmem : ∀ x, x ∈ (A.mergeSort (· ≤ ·)).toList ↔ x ∈ A.toList := by
    intro x; simp
  have hd := dedup_aux (A.mergeSort (· ≤ ·)).toList #[] (by simpa using hsorted) (by simp)
  have hmc : set.matchesCandidate c =
      (A.mergeSort (· ≤ ·)).toList.foldl (fun out i => if out.back? == some i then out else out.push i) #[] := by
    unfold GlobSet.matchesCandidate
    rw [hne]
    simp only [Bool.false_eq_true, ↓reduceIte, hA, Array.foldl_toList]
  rw [hmc]
  refine ⟨hd.1, fun i => ?_⟩
  rw [hd.2 i, hmem i, hall]
  simp


theorem GlobSet.matchesCandidate_mem (set : GlobSet) (c : Candidate) (hne : set.isEmpty = false) (i : Nat) :
    i ∈ (set.matchesCandidate c).toList ↔ ∃ s ∈ set.strats.toList, i ∈ s.hits c :=
  (matchesCandidate_facts set c hne).2 i

/-- info: 'Leangrep.Globset.GlobSet.matchesCandidate_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GlobSet.matchesCandidate_mem

theorem GlobSet.matchesCandidate_sorted (set : GlobSet) (c : Candidate) :
    (set.matchesCandidate c).toList.Pairwise (· < ·) := by
  cases hne : set.isEmpty
  · exact (matchesCandidate_facts set c hne).1
  · simp [GlobSet.matchesCandidate, hne]

/-- info: 'Leangrep.Globset.GlobSet.matchesCandidate_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GlobSet.matchesCandidate_sorted


/-! ### P13.56: `GlobSet.matchesCandidate_spec` -/

/-- A table (a map to arrays) with an entry under some key is not empty. -/
theorem map_isEmpty_false {α : Type} (m : Std.HashMap ByteArray (Array α)) (k : ByteArray) (x : α)
    (hx : x ∈ (m.getD k #[]).toList) : m.isEmpty = false := by
  cases h : m.isEmpty
  · rfl
  · have hc := Std.HashMap.contains_of_isEmpty (a := k) h
    rw [Std.HashMap.getD_eq_fallback_of_contains_eq_false hc] at hx
    simp at hx

theorem arr_isEmpty_false {α : Type} (a : Array α) (x : α) (hx : x ∈ a.toList) : a.isEmpty = false := by
  cases a with
  | mk l => cases l <;> simp_all [Array.isEmpty]

/-- `→`: every index a strategy of the set returns is a glob that matches. -/
theorem strat_sound (globs : Array Glob) (set : GlobSet) (h : GlobSet.new globs = .ok set)
    (hne : globs.isEmpty = false)
    (hre : ∀ i, i < globs.size → UsesRegex (MatchStrategy.new globs[i]!) → RegexAgrees globs[i]!)
    (p : ByteArray) (hp : HasName p) (s : Strategy) (hs : s ∈ set.strats.toList) (i : Nat)
    (hi : i ∈ s.hits (Candidate.fromBytes p)) : i < globs.size ∧ GlobMatches globs[i]! p := by
  cases s with
  | literal m =>
    have hm := (GlobSet.new_strats_literal globs set h hne).1 m hs
    subst hm
    obtain ⟨hj, ⟨lit, hl, hm⟩ | ⟨suf, hl, hp'⟩⟩ := (literal_hits_iff globs p i).mp hi
    · exact ⟨hj, hm⟩
    · exact ⟨hj, (suffix_spec _ suf true hl p).mpr (Or.inr ⟨rfl, hp'⟩)⟩
  | basenameLiteral m =>
    have hm := (GlobSet.new_strats_basenameLiteral globs set h hne).1 m hs
    subst hm
    obtain ⟨hj, -, hm⟩ := (basenameLiteral_hits_iff globs p hp i).mp hi
    exact ⟨hj, hm⟩
  | extension m =>
    have hm := (GlobSet.new_strats_extension globs set h hne).1 m hs
    subst hm
    obtain ⟨hj, -, hm⟩ := (extension_hits_iff globs p hp i).mp hi
    exact ⟨hj, hm⟩
  | «prefix» lits rk =>
    obtain ⟨hl, hrk⟩ := (GlobSet.new_strats_prefix globs set h hne).1 lits rk hs
    subst hl
    obtain ⟨hj, -, hm⟩ := (prefix_hits_iff globs rk hrk p i).mp hi
    exact ⟨hj, hm⟩
  | suffix lits rk =>
    obtain ⟨hl, hrk⟩ := (GlobSet.new_strats_suffix globs set h hne).1 lits rk hs
    subst hl
    obtain ⟨hj, suf, comp, hl, hend⟩ := (suffix_hits_iff globs rk hrk p i).mp hi
    exact ⟨hj, (suffix_spec _ suf comp hl p).mpr (Or.inl hend)⟩
  | requiredExtension m =>
    have hm := (GlobSet.new_strats_requiredExtension globs set h hne).1 m hs
    obtain ⟨hj, -, hm⟩ := (requiredExtension_hits_iff globs m hm
      (fun j hj ⟨ext, hn⟩ => hre j hj (by simp [UsesRegex, hn])) p hp i).mp hi
    exact ⟨hj, hm⟩
  | basenamePrefix lits rk =>
    obtain ⟨hl, hrk⟩ := (GlobSet.new_strats_basenamePrefix globs set h hne).1 lits rk hs
    subst hl
    obtain ⟨hj, -, hm⟩ := (basenamePrefix_hits_iff globs rk hrk p i).mp hi
    exact ⟨hj, hm⟩
  | basenameSuffix lits rk =>
    obtain ⟨hl, hrk⟩ := (GlobSet.new_strats_basenameSuffix globs set h hne).1 lits rk hs
    subst hl
    obtain ⟨hj, -, hm⟩ := (basenameSuffix_hits_iff globs rk hrk p i).mp hi
    exact ⟨hj, hm⟩
  | component cs rk =>
    obtain ⟨hcs, hrk⟩ := (GlobSet.new_strats_component globs set h hne).1 cs rk hs
    obtain ⟨hj, -, hm⟩ := (component_hits_iff globs cs rk hcs hrk
      (fun j hj ⟨lit, hn⟩ => hre j hj (by simp [UsesRegex, hn])) p i).mp hi
    exact ⟨hj, hm⟩
  | regex rs =>
    have hrs := (GlobSet.new_strats_regex globs set h hne).1 rs hs
    obtain ⟨hj, -, hm⟩ := (regex_hits_iff globs rs hrs
      (fun j hj hn => hre j hj (by simp [UsesRegex, hn])) p i).mp hi
    exact ⟨hj, hm⟩

/-- `←`: a glob that matches is returned by the strategy of its kind, which the set holds. -/
theorem strat_complete (globs : Array Glob) (set : GlobSet) (h : GlobSet.new globs = .ok set)
    (hne : globs.isEmpty = false)
    (hre : ∀ i, i < globs.size → UsesRegex (MatchStrategy.new globs[i]!) → RegexAgrees globs[i]!)
    (p : ByteArray) (hp : HasName p) (i : Nat) (hi : i < globs.size) (hm : GlobMatches globs[i]! p) :
    ∃ s ∈ set.strats.toList, i ∈ s.hits (Candidate.fromBytes p) := by
  cases hn : MatchStrategy.new globs[i]! with
  | literal lit =>
    have hT : (fileAll globs).1.isEmpty = false := by
      refine map_isEmpty_false _ p i ?_
      rw [fileAll_lits]; exact (filedLiteral_literal globs i hi lit hn p).mpr hm
    exact ⟨_, (GlobSet.new_strats_literal globs set h hne).2 hT,
      (literal_hits_iff globs p i).mpr ⟨hi, Or.inl ⟨lit, hn, hm⟩⟩⟩
  | basenameLiteral lit =>
    have hT : (fileAll globs).2.1.isEmpty = false := by
      refine map_isEmpty_false _ lit.toUTF8 i ?_
      rw [fileAll_baseLits]; exact List.mem_filter.2 ⟨List.mem_range.2 hi, by simp only [hn]; simp⟩
    exact ⟨_, (GlobSet.new_strats_basenameLiteral globs set h hne).2 hT,
      (basenameLiteral_hits_iff globs p hp i).mpr ⟨hi, ⟨lit, hn⟩, hm⟩⟩
  | extension ext =>
    have hT : (fileAll globs).2.2.1.isEmpty = false := by
      refine map_isEmpty_false _ ext.toUTF8 i ?_
      rw [fileAll_exts]; exact List.mem_filter.2 ⟨List.mem_range.2 hi, by simp only [hn]; simp⟩
    exact ⟨_, (GlobSet.new_strats_extension globs set h hne).2 hT,
      (extension_hits_iff globs p hp i).mpr ⟨hi, ⟨ext, hn⟩, hm⟩⟩
  | «prefix» pre =>
    have hT : (fileAll globs).2.2.2.1.isEmpty = false := by
      refine arr_isEmpty_false _ (pre.toUTF8, i) ?_
      rw [fileAll_prefixes]; exact List.mem_filterMap.2 ⟨i, List.mem_range.2 hi, by simp only [hn]⟩
    obtain ⟨rk, hrk⟩ := fileAll_prefixes_rk globs hT
    exact ⟨_, (GlobSet.new_strats_prefix globs set h hne).2 rk hrk,
      (prefix_hits_iff globs rk hrk p i).mpr ⟨hi, ⟨pre, hn⟩, hm⟩⟩
  | suffix suf comp =>
    have hT : (fileAll globs).2.2.2.2.1.isEmpty = false := by
      refine arr_isEmpty_false _ (suf.toUTF8, i) ?_
      rw [fileAll_suffixes]; exact List.mem_filterMap.2 ⟨i, List.mem_range.2 hi, by simp only [hn]⟩
    obtain ⟨rk, hrk⟩ := fileAll_suffixes_rk globs hT
    rcases (suffix_spec _ suf comp hn p).mp hm with h1 | ⟨hc, hp'⟩
    · exact ⟨_, (GlobSet.new_strats_suffix globs set h hne).2 rk hrk,
        (suffix_hits_iff globs rk hrk p i).mpr ⟨hi, suf, comp, hn, h1⟩⟩
    · subst hc
      have hT' : (fileAll globs).1.isEmpty = false := by
        refine map_isEmpty_false _ p i ?_
        rw [fileAll_lits]; exact (filedLiteral_suffix globs i hi suf hn p).mpr hp'
      exact ⟨_, (GlobSet.new_strats_literal globs set h hne).2 hT',
        (literal_hits_iff globs p i).mpr ⟨hi, Or.inr ⟨suf, hn, hp'⟩⟩⟩
  | requiredExtension ext =>
    have hT : (fileAll globs).2.2.2.2.2.1.isEmpty = false := by
      refine map_isEmpty_false _ ext.toUTF8 (i, globs[i]!.regex) ?_
      rw [fileAll_requiredExts]; exact List.mem_map.2 ⟨i, List.mem_filter.2 ⟨List.mem_range.2 hi, by simp only [hn]; simp⟩, rfl⟩
    obtain ⟨m, hmem⟩ := (GlobSet.new_strats_requiredExtension globs set h hne).2 hT
    exact ⟨_, hmem, (requiredExtension_hits_iff globs m
      ((GlobSet.new_strats_requiredExtension globs set h hne).1 m hmem)
      (fun j hj ⟨ext, hn⟩ => hre j hj (by simp [UsesRegex, hn])) p hp i).mpr ⟨hi, ⟨ext, hn⟩, hm⟩⟩
  | basenamePrefix lit =>
    have hT : (fileAll globs).2.2.2.2.2.2.1.isEmpty = false := by
      refine arr_isEmpty_false _ (lit.toUTF8, i) ?_
      rw [fileAll_basePrefixes]; exact List.mem_filterMap.2 ⟨i, List.mem_range.2 hi, by simp only [hn]⟩
    obtain ⟨rk, hrk⟩ := fileAll_basePrefixes_rk globs hT
    exact ⟨_, (GlobSet.new_strats_basenamePrefix globs set h hne).2 rk hrk,
      (basenamePrefix_hits_iff globs rk hrk p i).mpr ⟨hi, ⟨lit, hn⟩, hm⟩⟩
  | basenameSuffix lit =>
    have hT : (fileAll globs).2.2.2.2.2.2.2.1.isEmpty = false := by
      refine arr_isEmpty_false _ (lit.toUTF8, i) ?_
      rw [fileAll_baseSuffixes]; exact List.mem_filterMap.2 ⟨i, List.mem_range.2 hi, by simp only [hn]⟩
    obtain ⟨rk, hrk⟩ := fileAll_baseSuffixes_rk globs hT
    exact ⟨_, (GlobSet.new_strats_basenameSuffix globs set h hne).2 rk hrk,
      (basenameSuffix_hits_iff globs rk hrk p i).mpr ⟨hi, ⟨lit, hn⟩, hm⟩⟩
  | component lit =>
    have hT : (fileAll globs).2.2.2.2.2.2.2.2.1.isEmpty = false := by
      refine arr_isEmpty_false _ (lit.toUTF8, i, globs[i]!.regex) ?_
      rw [fileAll_components]; exact List.mem_filterMap.2 ⟨i, List.mem_range.2 hi, by simp only [hn]⟩
    obtain ⟨rk, hrk⟩ := fileAll_components_rk globs hT
    obtain ⟨cs, hcs⟩ := (GlobSet.new_strats_component globs set h hne).2 rk hrk
    obtain ⟨hr, hrk'⟩ := (GlobSet.new_strats_component globs set h hne).1 cs rk hcs
    exact ⟨_, hcs, (component_hits_iff globs cs rk hr hrk'
      (fun j hj ⟨lit, hn⟩ => hre j hj (by simp [UsesRegex, hn])) p i).mpr ⟨hi, ⟨lit, hn⟩, hm⟩⟩
  | regex =>
    have hT : (fileAll globs).2.2.2.2.2.2.2.2.2.isEmpty = false := by
      refine arr_isEmpty_false _ (i, globs[i]!.regex) ?_
      rw [fileAll_regexes]; exact List.mem_filterMap.2 ⟨i, List.mem_range.2 hi, by simp only [hn]⟩
    obtain ⟨rs, hrs⟩ := (GlobSet.new_strats_regex globs set h hne).2 hT
    exact ⟨_, hrs, (regex_hits_iff globs rs ((GlobSet.new_strats_regex globs set h hne).1 rs hrs)
      (fun j hj hn => hre j hj (by simp [UsesRegex, hn])) p i).mpr ⟨hi, hn, hm⟩⟩

/-- **Primary.** A glob set returns exactly the indices of the globs that match, ascending, each
once: given that the regex agrees for the globs a regex decides. -/
theorem GlobSet.matchesCandidate_spec (globs : Array Glob) (set : GlobSet) (h : GlobSet.new globs = .ok set)
    (hre : ∀ i, i < globs.size → UsesRegex (MatchStrategy.new globs[i]!) → RegexAgrees globs[i]!)
    (p : ByteArray) (hp : HasName p) :
    (∀ i, i ∈ (set.matchesCandidate (Candidate.fromBytes p)).toList ↔ i < globs.size ∧ GlobMatches globs[i]! p) ∧
    (set.matchesCandidate (Candidate.fromBytes p)).toList.Pairwise (· < ·) := by
  refine ⟨fun i => ?_, GlobSet.matchesCandidate_sorted _ _⟩
  have hlen := GlobSet.new_len globs set h
  cases hne : globs.isEmpty
  · have hsz : globs.size ≠ 0 := by simpa [Array.isEmpty] using hne
    have hse : set.isEmpty = false := by simp [GlobSet.isEmpty, hlen, hsz]
    rw [GlobSet.matchesCandidate_mem _ _ hse]
    constructor
    · rintro ⟨s, hs, hi⟩
      exact strat_sound globs set h hne hre p hp s hs i hi
    · rintro ⟨hi, hm⟩
      exact strat_complete globs set h hne hre p hp i hi hm
  · have hsz : globs.size = 0 := by simpa [Array.isEmpty] using hne
    have hse : set.isEmpty = true := by simp [GlobSet.isEmpty, hlen, hsz]
    simp [GlobSet.matchesCandidate, hse, hsz]

/-- info: 'Leangrep.Globset.GlobSet.matchesCandidate_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GlobSet.matchesCandidate_spec

end Leangrep.Globset
