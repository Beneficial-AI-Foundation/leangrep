import CODE.Leangrep.Searcher.Core
import PROOF.LeangrepProofs.Searcher.Lines
import PROOF.LeangrepProofs.Searcher.Sink

/-!
# The batched round: `Core.matchByLineFast` is `Core.matchByLineFastLoop`

Proofs about `Leangrep/Searcher/Core.lean` (`searcher/src/searcher/core.rs`; the round is not in Rust:
PLAN.md Phase 21, step 2; line numbers, step 4, P21.13).

Main theorems:
* `Core.matchByLineFast_eq`: on a buffer whose size fits a `USize`, for a matcher whose
  `scanCandidateLines` is the default body on the round's `step`, and a sink that keeps the laws of
  its `mayQuit` (`Sink.TakesRuns`, with an invariant that holds of the core's sink when `mayQuit`
  answers `false`), `matchByLineFast` is the loop `matchByLineFastLoop`, in any lawful monad.
* `Core.matchByLineFast_eq_io`: the same for `IO`.

How the proof goes. Where `roundKind` answers `none` the two are the same code. Elsewhere the core is
in the round's shape (no context, no `--max-count`, a terminator that is not NUL, a search that begins
at the start of a line), and:
* `locate_spec`: the round's line arithmetic (`lineStartFrom`, `lineEndAt`) is `Lines.locate`.
* The `CoreM` actions are evaluated at a state (`bind_apply` and the lemmas after it), so that the
  loop becomes a recursion on its fuel: `findByLineFast` is `findRec` (`findByLineFast_apply`), and
  the loop without `--invert-match` is `stepRec`, one `Sink.matched` call a line (`loop_eq_stepRec`).
* `scan_eq`: one scan of `round` gathers a run of lines that follow one another (`RunN`, with the
  line number and last line counted it leaves); the run goes to the sink through `sinkRun`, which on a
  sink that takes runs is the `Sink.matched` calls of `runByLine` (`RunN.runSink`, `sinkRun_eq`), so
  the scan and what `round` does after it are `stepRec` from the scan's start. `round_eq_stepRec`
  follows by induction on the two fuels. (`Run` and its lemmas, the same without line numbers, are
  P21.7's route; they stand, unused by the main theorem since P21.13.)
* Line numbers: the loop numbers each line by `countLines`, which is `countTo` (`countLines_bind_apply`);
  a run carries the line number and last line counted (`RunN`), and `sinkRun` on a sink that takes runs
  is `runByLine`, the run's lines one by one (`sinkRun_eq`): one `Sink.matchedRun` event numbers its
  lines one after another from the first's, as `countTo` does (`runByLine_run`).
* With `--invert-match`: `firstLine` is `findRec` (`firstLine_eq`); the loop over the lines before the
  next matching line makes `runByLine`'s calls and counts `linesIn` lines
  (`forIn_matches_apply_ln`, `linesIn_step`); so `matchByLineFastInvert` is `invOut`
  (`matchByLineFastInvert_apply`) and the loop is `roundInvert` (`loop_eq_roundInvert`).

The invariants the recursions carry: the sink's `P`, a position that is the buffer's end or the start
of a line (`LineStart`), and rounds left that are at most `buf.size + 1`.
-/

set_option linter.unusedSectionVars false

namespace Leangrep.Searcher
open Leangrep.Matcher (Match LineMatchKind)

namespace Core

/-- A byte read beyond the buffer is 0. -/
theorem getElem!_beyond (buf : ByteArray) (i : Nat) (h : buf.size ≤ i) : buf[i]! = 0 := by
  rw [getElem!_neg buf i (by omega)]; rfl

/-- A terminator that is not 0 is read inside the buffer. -/
theorem lt_size_of_getElem! (buf : ByteArray) (lt : UInt8) (i : Nat) (hlt : lt ≠ 0) (h : buf[i]! = lt) :
    i < buf.size := by
  apply Classical.byContradiction
  intro hn
  exact hlt (by rw [← h, getElem!_beyond buf i (by omega)])

private theorem map_getD (o : Option Nat) (d : Nat) :
    (Option.map (fun x => x + 1) o).getD d = (match o with | some j => j + 1 | none => d) := by
  cases o <;> rfl

/-- `p` begins a line of `buf`: its first byte, or the byte after a terminator. -/
def LineStart (buf : ByteArray) (lt : UInt8) (p : Nat) : Prop := p = 0 ∨ buf[p - 1]! = lt

theorem LineStart.le_size {buf : ByteArray} {lt : UInt8} {p : Nat} (h : LineStart buf lt p) (hlt : lt ≠ 0) :
    p ≤ buf.size := by
  rcases h with h | h
  · omega
  · have := lt_size_of_getElem! buf lt _ hlt h
    omega

/-- The start `Lines.locate` answers: at most `i`, inside the buffer, the start of a line, and no
terminator from it to `i`. -/
theorem lineStartFrom_zero_spec (buf : ByteArray) (lt : UInt8) (i : Nat) (hsz : buf.size < USize.size) :
    lineStartFrom buf lt 0 i ≤ i ∧ lineStartFrom buf lt 0 i ≤ buf.size ∧
      LineStart buf lt (lineStartFrom buf lt 0 i) ∧
      ∀ j, lineStartFrom buf lt 0 i ≤ j → j < i → j < buf.size → buf[j]! ≠ lt := by
  unfold lineStartFrom
  simp only [Nat.zero_le, ite_true]
  cases hr : Memchr.memrchr lt buf 0 i with
  | some k =>
    rw [Memchr.memrchr_eq_some_iff _ _ _ _ _ hsz] at hr
    obtain ⟨_, h2, h3, h4⟩ := hr
    dsimp only
    refine ⟨by omega, by omega, Or.inr (by simpa using h3), ?_⟩
    intro j hj1 hj2 hj3
    have := h4 j (by omega) (by omega)
    simpa using this
  | none =>
    rw [Memchr.memrchr_eq_none_iff _ _ _ _ hsz] at hr
    dsimp only
    exact ⟨by omega, by omega, Or.inl rfl, fun j _ hj2 hj3 => hr j (by omega) (by omega)⟩

/-- The scan back from the start of a line at or before `i` finds the start `Lines.locate` finds. -/
theorem lineStartFrom_eq (buf : ByteArray) (lt : UInt8) (ws i : Nat) (hsz : buf.size < USize.size)
    (hlt : lt ≠ 0) (hws : LineStart buf lt ws) : lineStartFrom buf lt ws i = lineStartFrom buf lt 0 i := by
  have hwsz := hws.le_size hlt
  by_cases h : ws ≤ i
  · obtain ⟨a1, a2, a3, a4⟩ := lineStartFrom_zero_spec buf lt i hsz
    obtain ⟨a, ha⟩ : ∃ a, lineStartFrom buf lt 0 i = a := ⟨_, rfl⟩
    rw [ha] at a1 a2 a3 a4 ⊢
    unfold lineStartFrom
    simp only [h, ite_true]
    cases hr : Memchr.memrchr lt buf ws i with
    | some k =>
      rw [Memchr.memrchr_eq_some_iff _ _ _ _ _ hsz] at hr
      obtain ⟨h1, h2, h3, h4⟩ := hr
      have h3' : buf[k]! = lt := by simpa using h3
      show k + 1 = a
      apply Classical.byContradiction
      intro hne
      by_cases hlt' : a < k + 1
      · exact a4 k (by omega) (by omega) (by omega) h3'
      · rcases a3 with a3 | a3
        · omega
        · have := h4 (a - 1) (by omega) (by omega)
          simp [a3] at this
    | none =>
      rw [Memchr.memrchr_eq_none_iff _ _ _ _ hsz] at hr
      show ws = a
      apply Classical.byContradiction
      intro hne
      by_cases hlt' : a < ws
      · rcases hws with hws | hws
        · omega
        · exact a4 (ws - 1) (by omega) (by omega) (lt_size_of_getElem! buf lt _ hlt hws) hws
      · rcases a3 with a3 | a3
        · omega
        · exact hr (a - 1) (by omega) (by omega) a3
  · unfold lineStartFrom
    simp only [h, ite_false, Nat.zero_le, ite_true]

/-- The line `Lines.locate` answers for the offset `i`, with a terminator that is not 0: its start and
end are the round's, it lies in the buffer, it starts a line, it is a line unless it starts at the
buffer's end, and its end is the buffer's or starts a line. -/
theorem locate_spec (buf : ByteArray) (lt : UInt8) (i : Nat) (hsz : buf.size < USize.size) (hlt : lt ≠ 0) :
    Lines.locate buf lt (Match.zero i) =
        ⟨lineStartFrom buf lt 0 i, lineEndAt buf lt (lineStartFrom buf lt 0 i) i⟩ ∧
      lineStartFrom buf lt 0 i ≤ lineEndAt buf lt (lineStartFrom buf lt 0 i) i ∧
      lineEndAt buf lt (lineStartFrom buf lt 0 i) i ≤ buf.size ∧
      LineStart buf lt (lineStartFrom buf lt 0 i) ∧
      (lineStartFrom buf lt 0 i ≠ buf.size →
        IsLine lt buf buf.size (lineStartFrom buf lt 0 i) (lineEndAt buf lt (lineStartFrom buf lt 0 i) i)) ∧
      (lineEndAt buf lt (lineStartFrom buf lt 0 i) i = buf.size ∨
        LineStart buf lt (lineEndAt buf lt (lineStartFrom buf lt 0 i) i)) := by
  obtain ⟨a1, a2, a3, a4⟩ := lineStartFrom_zero_spec buf lt i hsz
  have hloc : Lines.locate buf lt (Match.zero i) =
      Match.new (lineStartFrom buf lt 0 i) (lineEndAt buf lt (lineStartFrom buf lt 0 i) i) := by
    unfold Lines.locate lineStartFrom lineEndAt
    simp only [Match.zero, Nat.zero_le, ite_true, map_getD]
    rfl
  rw [hloc]
  generalize lineStartFrom buf lt 0 i = a at a1 a2 a3 a4
  have hc : ¬ ((decide (i > a) && buf[i - 1]! == lt) = true) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, not_and]
    intro h1 h2
    exact a4 (i - 1) (by omega) (by omega) (lt_size_of_getElem! buf lt _ hlt h2) h2
  have hmin : min buf.size buf.size = buf.size := Nat.min_self _
  obtain ⟨e, he, e1, e2, e3, e4, e5⟩ : ∃ e, lineEndAt buf lt a i = e ∧ e ≤ buf.size ∧ (i < buf.size → i < e) ∧
      (buf.size ≤ i → e = buf.size) ∧ (∀ j, i ≤ j → j + 1 < e → buf[j]! ≠ lt) ∧
      (buf[e - 1]! = lt ∨ e = buf.size) := by
    unfold lineEndAt
    simp only [hc, Bool.false_eq_true, ite_false]
    cases hr : Memchr.memchr lt buf i with
    | some k =>
      rw [Memchr.memchr_eq_some_iff _ _ _ _ _ hsz, hmin] at hr
      obtain ⟨h1, h2, h3, h4⟩ := hr
      refine ⟨k + 1, rfl, by omega, by omega, by omega, ?_, Or.inl (by simpa using h3)⟩
      intro j hj1 hj2
      have := h4 j hj1 (by omega)
      simpa using this
    | none =>
      rw [Memchr.memchr_eq_none_iff _ _ _ _ hsz, hmin] at hr
      exact ⟨buf.size, rfl, Nat.le_refl _, fun h => h, fun _ => rfl, fun j hj1 hj2 => hr j hj1 (by omega),
        Or.inr rfl⟩
  rw [he]
  have hae : a ≤ e := by
    by_cases hi : i < buf.size
    · have := e2 hi; omega
    · have := e3 (by omega); omega
  refine ⟨by simp only [Match.new, hae, ite_true], hae, e1, a3, ?_, ?_⟩
  · intro hne
    refine ⟨?_, e1, ?_, e5⟩
    · by_cases hi : i < buf.size
      · have := e2 hi; omega
      · have := e3 (by omega); omega
    · intro j hj1 hj2
      by_cases hji : j < i
      · exact a4 j hj1 hji (by omega)
      · exact e4 j (by omega) hj2
  · rcases e5 with e5 | e5
    · exact Or.inr (Or.inr e5)
    · exact Or.inl e5

/-- primary-spec (grep-searcher): `Lines.locate` on the zero-width range at an offset returns the line that holds the
offset: the union of `Core.locate_spec` and `locate_zero_spec`; wider ranges are not covered. -/
theorem locate_zeroWidth_spec (buf : ByteArray) (lt : UInt8) (i : Nat) (hsz : buf.size < USize.size) :
    (lt ≠ 0 →
      Lines.locate buf lt (Match.zero i) =
          ⟨lineStartFrom buf lt 0 i, lineEndAt buf lt (lineStartFrom buf lt 0 i) i⟩ ∧
        lineStartFrom buf lt 0 i ≤ lineEndAt buf lt (lineStartFrom buf lt 0 i) i ∧
        lineEndAt buf lt (lineStartFrom buf lt 0 i) i ≤ buf.size ∧
        LineStart buf lt (lineStartFrom buf lt 0 i) ∧
        (lineStartFrom buf lt 0 i ≠ buf.size →
          IsLine lt buf buf.size (lineStartFrom buf lt 0 i) (lineEndAt buf lt (lineStartFrom buf lt 0 i) i)) ∧
        (lineEndAt buf lt (lineStartFrom buf lt 0 i) i = buf.size ∨
          LineStart buf lt (lineEndAt buf lt (lineStartFrom buf lt 0 i) i))) ∧
    (i < buf.size →
      let l := Lines.locate buf lt (Match.zero i)
      l.start ≤ i ∧ i < l.end ∧ IsLine lt buf buf.size l.start l.end ∧
        (l.start = 0 ∨ buf[l.start - 1]! = lt)) :=
  ⟨locate_spec buf lt i hsz, fun hi => locate_zero_spec buf lt i hi hsz⟩

/-- info: 'Leangrep.Searcher.Core.locate_zeroWidth_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms locate_zeroWidth_spec

variable {M Caps MErr Cache S : Type} {m : Type → Type} [Monad m] [LawfulMonad m] [Matcher M Caps MErr Cache]
  [ToString MErr] [Sink S m]

/-- What a bind of `CoreM` does with the result of its first action, in `m`. -/
def kont {α β : Type} (f : α → CoreM M Cache S m β) :
    Except SinkError (α × Core M Cache S) → m (Except SinkError (β × Core M Cache S))
  | .ok (a, c) => f a c
  | .error e => pure (.error e)

theorem bind_apply {α β : Type} (x : CoreM M Cache S m α) (f : α → CoreM M Cache S m β) (c : Core M Cache S) :
    (x >>= f) c = bind (m := m) (x c) (kont f) := by
  show bind (m := m) (x c) (ExceptT.bindCont _) = _
  congr 1
  funext r
  rcases r with e | ⟨a, c'⟩ <;> rfl

theorem get_bind_apply {β : Type} (f : Core M Cache S → CoreM M Cache S m β) (c : Core M Cache S) :
    (get >>= f) c = f c c := by
  rw [bind_apply]
  exact pure_bind (m := m) _ _

theorem pure_bind_apply {α β : Type} (a : α) (f : α → CoreM M Cache S m β) (c : Core M Cache S) :
    (pure a >>= f) c = f a c := by
  rw [pure_bind]

theorem modify_bind_apply {β : Type} (g : Core M Cache S → Core M Cache S) (f : PUnit → CoreM M Cache S m β)
    (c : Core M Cache S) : (modify g >>= f) c = f PUnit.unit (g c) := by
  rw [bind_apply]
  exact pure_bind (m := m) _ _

theorem callMatcher_bind_apply {α β : Type} (g : M → Cache → Cache × Except MErr α)
    (f : α → CoreM M Cache S m β) (c : Core M Cache S) :
    (callMatcher g >>= f) c =
      (match g c.matcher c.cache with
      | (cache, .ok a) => f a { c with cache := cache }
      | (_, .error e) => pure (.error (toString e)) : m (Except SinkError (β × Core M Cache S))) := by
  obtain ⟨se, ma, cache, sink, bin, pos, abs, bbo, ln, llc, llv, acl, hs, hm, count⟩ := c
  rw [bind_apply]
  simp only [callMatcher]
  rcases g ma cache with ⟨cache', e | a⟩
  · exact pure_bind (m := m) _ _
  · exact pure_bind (m := m) _ _

/-- What `callSink` does with the sink's answer. -/
def sinkKont {α β : Type} (f : α → CoreM M Cache S m β) (c : Core M Cache S) :
    Except SinkError (α × S) → m (Except SinkError (β × Core M Cache S))
  | .ok (a, sink) => f a { c with sink := sink }
  | .error e => pure (.error e)

theorem callSink_bind_apply {α β : Type} (g : S → Searcher → m (Except SinkError (α × S)))
    (f : α → CoreM M Cache S m β) (c : Core M Cache S) :
    (callSink g >>= f) c = bind (m := m) (g c.sink c.searcher) (sinkKont f c) := by
  obtain ⟨se, ma, cache, sink, bin, pos, abs, bbo, ln, llc, llv, acl, hs, hm, count⟩ := c
  rw [bind_apply]
  simp only [callSink]
  show bind (m := m) (bind (m := m) (g sink se) _) _ = _
  rw [bind_assoc]
  congr 1
  funext r
  rcases r with e | ⟨a, s⟩
  · exact pure_bind (m := m) _ _
  · exact pure_bind (m := m) _ _

theorem pure_apply {α : Type} (a : α) (c : Core M Cache S) :
    (pure a : CoreM M Cache S m α) c = (pure (.ok (a, c)) : m (Except SinkError (α × Core M Cache S))) := rfl

/-- `findByLineFast`'s loop as a recursion on its fuel: the first matching line from `pos`. -/
def findRec (searcher : Searcher) (matcher : M) (buf : ByteArray) (lt : UInt8) :
    Nat → Nat → Cache → Except SinkError (Option Match × Cache)
  | 0, _, cache => .ok (none, cache)
  | inner + 1, pos, cache =>
    if pos ≥ buf.size then .ok (none, cache) else
    match Matcher.findCandidateLineWindow matcher buf pos cache with
    | (_, .error e) => .error (toString e)
    | (cache, .ok none) => .ok (none, cache)
    | (cache, .ok (some (.confirmed i))) =>
      if (Lines.locate buf lt (Match.zero i)).start == buf.size then .ok (none, cache)
      else .ok (some (Lines.locate buf lt (Match.zero i)), cache)
    | (cache, .ok (some (.candidate i))) =>
      match Matcher.isMatch matcher
          (Lines.withoutTerminator
            (buf.extract (Lines.locate buf lt (Match.zero i)).start (Lines.locate buf lt (Match.zero i)).end)
            searcher.config.lineTerm) cache with
      | (_, .error e) => .error (toString e)
      | (cache, .ok true) => .ok (some (Lines.locate buf lt (Match.zero i)), cache)
      | (cache, .ok false) => findRec searcher matcher buf lt inner (Lines.locate buf lt (Match.zero i)).end cache

theorem findRec_of_size_le (searcher : Searcher) (matcher : M) (buf : ByteArray) (lt : UInt8) (n pos : Nat)
    (cache : Cache) (h : pos ≥ buf.size) : findRec searcher matcher buf lt n pos cache = .ok (none, cache) := by
  cases n <;> simp [findRec, h]

theorem isMatch_bind_apply {β : Type} (line : ByteArray) (f : Bool → CoreM M Cache S m β) (c : Core M Cache S) :
    (isMatch line >>= f) c =
      (match Matcher.isMatch c.matcher (Lines.withoutTerminator line c.searcher.config.lineTerm) c.cache with
      | (cache, .ok a) => f a { c with cache := cache }
      | (_, .error e) => pure (.error (toString e)) : m (Except SinkError (β × Core M Cache S))) := by
  simp only [isMatch, bind_assoc, get_bind_apply, callMatcher_bind_apply, config]
  rcases Matcher.isMatch c.matcher (Lines.withoutTerminator line c.searcher.config.lineTerm) c.cache with
    ⟨cache', e | a⟩ <;> rfl

/-- What `findByLineFast` answers, from `findRec`'s result. -/
def findOut (c : Core M Cache S) :
    Except SinkError (Option Match × Cache) → m (Except SinkError (Option Match × Core M Cache S))
  | .ok (r, cache) => pure (.ok (r, { c with cache := cache }))
  | .error e => pure (.error e)

theorem findByLineFast_apply (buf : ByteArray) (c : Core M Cache S) (hmax : c.searcher.config.maxMatches = none) :
    findByLineFast (m := m) buf c =
      findOut c (findRec c.searcher c.matcher buf c.searcher.config.lineTerm.asByte (buf.size + 1) c.pos c.cache) := by
  unfold findByLineFast
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, get_bind_apply, hasExceededMatchLimit,
    config, hmax, Option.any_none, Bool.false_eq_true, ite_false]
  generalize hl : List.range' 0 ((buf.size + 1 - 0 + 1 - 1) / 1) = l
  have hlen : buf.size + 1 = l.length := by rw [← hl]; simp
  rw [hlen]
  clear hl hlen
  generalize c.pos = p
  show ((_ : CoreM M Cache S m (Option Match))
    (Core.mk c.searcher c.matcher c.cache c.sink c.binary c.pos c.absoluteByteOffset c.binaryByteOffset
      c.lineNumber c.lastLineCounted c.lastLineVisited c.afterContextLeft c.hasSunk c.hasMatched c.count)) = _
  generalize c.cache = cache
  induction l generalizing p cache with
  | nil =>
    simp only [List.forIn_nil, pure_bind, List.length_nil, findRec, findOut]
    rfl
  | cons x xs ih =>
    simp only [List.forIn_cons, List.length_cons, bind_assoc]
    by_cases hp : p ≥ buf.size
    · simp only [hp, ↓reduceIte, pure_bind, findRec, findOut]
      rfl
    · simp only [hp, ↓reduceIte, bind_assoc, callMatcher_bind_apply, findRec]
      rcases hf : Matcher.findCandidateLineWindow c.matcher buf p cache with ⟨cache', e | _ | i | i⟩
      · simp only [findOut]
      · simp only [pure_bind, findOut]
        rfl
      · by_cases hs : ((Lines.locate buf c.searcher.config.lineTerm.asByte (Match.zero i)).start == buf.size) = true
        · simp only [hs, ↓reduceIte, pure_bind, ih, findRec_of_size_le _ _ _ _ _ _ _ (Nat.le_refl _)]
        · simp only [hs, Bool.false_eq_true, ↓reduceIte, pure_bind, findOut]
          rfl
      · simp only [bind_assoc, isMatch_bind_apply]
        rcases hm : Matcher.isMatch c.matcher
            (Lines.withoutTerminator
              (buf.extract (Lines.locate buf c.searcher.config.lineTerm.asByte (Match.zero i)).start
                (Lines.locate buf c.searcher.config.lineTerm.asByte (Match.zero i)).end)
              c.searcher.config.lineTerm) cache' with ⟨cache'', e | b⟩
        · simp only [findOut]
        · cases b
          · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, ih]
          · simp only [↓reduceIte, pure_bind, findOut]
            rfl

theorem afterContextByLine_bind_apply {β : Type} (buf : ByteArray) (upto : Nat) (f : Bool → CoreM M Cache S m β)
    (c : Core M Cache S) (h : c.afterContextLeft = 0) : (afterContextByLine buf upto >>= f) c = f true c := by
  simp only [afterContextByLine, bind_assoc, get_bind_apply, h, beq_self_eq_true, ↓reduceIte, pure_bind]

theorem beforeContextByLine_bind_apply {β : Type} (buf : ByteArray) (upto : Nat) (f : Bool → CoreM M Cache S m β)
    (c : Core M Cache S) (h : c.searcher.config.beforeContext = 0) :
    (beforeContextByLine buf upto >>= f) c = f true c := by
  simp only [beforeContextByLine, bind_assoc, get_bind_apply, config, h, beq_self_eq_true, ↓reduceIte, pure_bind]

/-- `sinkMatched` in the round's shape, on a sink that goes on: one `Sink.matched` call. -/
theorem sinkMatched_bind_apply {β : Type} (buf : ByteArray) (range : Match) (f : Bool → CoreM M Cache S m β)
    {se : Searcher} {ma : M} {cache : Cache} {sink : S} {pos abs : Nat} {bbo : Option Nat}
    {llc llv acl : Nat} {hs hm : Bool} {count : Nat}
    (hb : se.config.beforeContext = 0) (ha : se.config.afterContext = 0) (s' : S)
    (hs' : (Sink.matched sink se (runMatch se buf abs range.start range.end) :
      m (Except SinkError (Bool × S))) = pure (.ok (true, s'))) :
    (sinkMatched buf range >>= f) (Core.mk se ma cache sink false pos abs bbo none llc llv acl hs hm count) =
      f true (Core.mk se ma cache s' false pos abs bbo none llc range.end 0 true hm count) := by
  have hmat : (⟨se.config.lineTerm, abs + range.start, none, buf, range⟩ : SinkMatch) =
      runMatch se buf abs range.start range.end := rfl
  simp only [sinkMatched, binaryStop, sinkBreakContext, countLines, bind_assoc, get_bind_apply, pure_bind,
    modify_bind_apply, callSink_bind_apply, config, hb, ha, Bool.false_eq_true, ↓reduceIte, hmat, hs',
    gt_iff_lt, Nat.lt_irrefl, decide_false, Bool.or_false, Bool.not_false, Bool.true_or, sinkKont,
    Bool.not_true]

/-- `countLines` is `countTo` on the core's line number and last line counted. -/
theorem countLines_bind_apply {β : Type} (buf : ByteArray) (upto : Nat) (f : PUnit → CoreM M Cache S m β)
    (se : Searcher) (ma : M) (cache : Cache) (sink : S) (bin : Bool) (pos abs : Nat) (bbo : Option Nat)
    (ln : Option Nat) (llc llv acl : Nat) (hs hm : Bool) (count : Nat) :
    (countLines buf upto >>= f) (Core.mk se ma cache sink bin pos abs bbo ln llc llv acl hs hm count) =
      f PUnit.unit (Core.mk se ma cache sink bin pos abs bbo
        (countTo buf se.config.lineTerm.asByte ln llc upto).1 (countTo buf se.config.lineTerm.asByte ln llc upto).2
        llv acl hs hm count) := by
  rw [countLines, modify_bind_apply]
  cases ln with
  | none => rfl
  | some n =>
    by_cases h : llc ≥ upto
    · simp only [countTo, h, ↓reduceIte]
    · simp only [countTo, h, ↓reduceIte, config]

/-- `sinkMatched` in the round's shape, on a sink that goes on, with any line number: one `Sink.matched`
call, the line numbered as `countLines` numbers it. -/
theorem sinkMatched_bind_apply_ln {β : Type} (buf : ByteArray) (range : Match) (f : Bool → CoreM M Cache S m β)
    {se : Searcher} {ma : M} {cache : Cache} {sink : S} {pos abs : Nat} {bbo : Option Nat}
    {ln : Option Nat} {llc llv acl : Nat} {hs hm : Bool} {count : Nat}
    (hb : se.config.beforeContext = 0) (ha : se.config.afterContext = 0) (s' : S)
    (hs' : (Sink.matched sink se (runMatch se buf abs range.start range.end
      (countTo buf se.config.lineTerm.asByte ln llc range.start).1) :
      m (Except SinkError (Bool × S))) = pure (.ok (true, s'))) :
    (sinkMatched buf range >>= f) (Core.mk se ma cache sink false pos abs bbo ln llc llv acl hs hm count) =
      f true (Core.mk se ma cache s' false pos abs bbo (countTo buf se.config.lineTerm.asByte ln llc range.start).1
        (countTo buf se.config.lineTerm.asByte ln llc range.start).2 range.end 0 true hm count) := by
  have hmat : (⟨se.config.lineTerm, abs + range.start, (countTo buf se.config.lineTerm.asByte ln llc range.start).1,
      buf, range⟩ : SinkMatch) =
      runMatch se buf abs range.start range.end (countTo buf se.config.lineTerm.asByte ln llc range.start).1 := rfl
  simp only [sinkMatched, binaryStop, sinkBreakContext, bind_assoc, get_bind_apply, pure_bind,
    modify_bind_apply, countLines_bind_apply, callSink_bind_apply, config, hb, ha, Bool.false_eq_true, ↓reduceIte,
    hmat, hs', gt_iff_lt, Nat.lt_irrefl, decide_false, Bool.or_false, Bool.not_false, Bool.true_or, sinkKont,
    Bool.not_true]

/-- The loop without `--invert-match`, a line a round, as a recursion on the rounds left. `inner` is
the searches the first round's `findByLineFast` has left; every later round has `buf.size + 1`. Each line
is numbered as `countLines` numbers it, from the line number and last line counted `ln`, `llc`. -/
def stepRec (searcher : Searcher) (matcher : M) (buf : ByteArray) (lt : UInt8) (abs : Nat) :
    Nat → Nat → Nat → Cache → S → Nat → Nat → Bool → Bool → Option Nat → Nat →
      m (Except SinkError (RoundOut Cache S))
  | 0, _, _, cache, sink, count, llv, hasSunk, hasMatched, ln, llc =>
    pure (.ok { keep := true, pos := buf.size, cache, sink, count, lastLineVisited := llv, hasSunk, hasMatched,
                lineNumber := ln, lastLineCounted := llc })
  | fuel + 1, inner, pos, cache, sink, count, llv, hasSunk, hasMatched, ln, llc =>
    match findRec searcher matcher buf lt inner pos cache with
    | .error e => pure (.error e)
    | .ok (none, cache) =>
      pure (.ok { keep := true, pos := buf.size, cache, sink, count, lastLineVisited := llv, hasSunk, hasMatched,
                  lineNumber := ln, lastLineCounted := llc })
    | .ok (some line, cache) =>
      let (ln, llc) := countTo buf lt ln llc line.start
      Sink.matched sink searcher (runMatch searcher buf abs line.start line.end ln) >>= fun
      | .error e => pure (.error e)
      | .ok (false, sink) =>
        pure (.ok { keep := false, pos := line.end, cache, sink, count := count + 1, lastLineVisited := llv,
                    hasSunk, hasMatched := true, lineNumber := ln, lastLineCounted := llc })
      | .ok (true, sink) =>
        stepRec searcher matcher buf lt abs fuel (buf.size + 1) line.end cache sink (count + 1) line.end true true
          ln llc

/-- What `runRound` makes of a round's result, for a core in the round's shape. -/
def finishRound (se : Searcher) (ma : M) (abs : Nat) (bbo : Option Nat) :
    Except SinkError (RoundOut Cache S) → m (Except SinkError (FastMatchResult × Core M Cache S))
  | .error e => pure (.error e)
  | .ok o => pure (.ok (if o.keep then .continue else .stop,
      { searcher := se, matcher := ma, cache := o.cache, sink := o.sink, binary := false, pos := o.pos,
        absoluteByteOffset := abs, binaryByteOffset := bbo, lineNumber := o.lineNumber,
        lastLineCounted := o.lastLineCounted, lastLineVisited := o.lastLineVisited, afterContextLeft := 0,
        hasSunk := o.hasSunk, hasMatched := o.hasMatched, count := o.count }))

/-- The loop without `--invert-match`, in the round's shape and on a sink that takes runs, is `stepRec`. -/
theorem loop_eq_stepRec (buf : ByteArray) (se : Searcher) (ma : M) (abs : Nat) (bbo : Option Nat)
    (P : S → Prop) (hsink : Sink.TakesRuns S m se P)
    (hb : se.config.beforeContext = 0) (ha : se.config.afterContext = 0) (hmax : se.config.maxMatches = none)
    (hstop : se.config.stopOnNonmatch = false) (hinv : se.config.invertMatch = false)
    (n : Nat) (hn : n = buf.size + 1)
    (pos : Nat) (cache : Cache) (sink : S) (count llv : Nat) (hs hm : Bool) (ln : Option Nat) (llc : Nat)
    (hP : P sink) :
    matchByLineFastLoop (m := m) buf (Core.mk se ma cache sink false pos abs bbo ln llc llv 0 hs hm count) =
      bind (m := m)
        (stepRec se ma buf se.config.lineTerm.asByte abs n (buf.size + 1) pos cache sink count llv hs hm ln llc)
        (finishRound se ma abs bbo) := by
  unfold matchByLineFastLoop
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  obtain ⟨l, hl, hlen⟩ : ∃ l, List.range' 0 ((buf.size + 1 - 0 + 1 - 1) / 1) = l ∧ n = l.length :=
    ⟨_, rfl, by simp [hn]⟩
  rw [hl, hlen]
  clear hl hlen hn
  induction l generalizing pos cache sink count llv hs hm ln llc with
  | nil =>
    simp only [List.forIn_nil, pure_bind, List.length_nil, stepRec, finishRound,
      afterContextByLine_bind_apply, Bool.not_true, Bool.false_eq_true, ↓reduceIte, get_bind_apply,
      hasExceededMatchLimit, config, hmax, Option.any_none, Bool.false_and, setPos, modify_bind_apply, pure_apply]
  | cons x xs ih =>
    simp only [config] at ih
    simp only [List.forIn_cons, List.length_cons, bind_assoc, get_bind_apply]
    by_cases hp : pos ≥ buf.size
    · simp only [hp, ↓reduceIte, pure_bind, stepRec, findRec_of_size_le _ _ _ _ _ _ _ hp, finishRound,
        afterContextByLine_bind_apply, Bool.not_true, Bool.false_eq_true, get_bind_apply,
        hasExceededMatchLimit, config, hmax, Option.any_none, Bool.false_and, setPos, modify_bind_apply, pure_apply]
    · simp only [hp, ↓reduceIte, config, hstop, Bool.false_and, Bool.false_eq_true, hinv, bind_assoc]
      rw [bind_apply, findByLineFast_apply buf _ hmax]
      simp only [stepRec]
      rcases hfr : findRec se ma buf se.config.lineTerm.asByte (buf.size + 1) pos cache with e | ⟨_ | line, cache'⟩
      · simp only [findOut, pure_bind, kont, finishRound]
      · simp only [findOut, pure_bind, kont, finishRound,
          afterContextByLine_bind_apply, Bool.not_true, Bool.false_eq_true, ↓reduceIte, get_bind_apply,
          hasExceededMatchLimit, config, hmax, Option.any_none, Bool.false_and, setPos, modify_bind_apply, pure_apply]
      · obtain ⟨ln', llc', hct⟩ : ∃ x y, countTo buf se.config.lineTerm.asByte ln llc line.start = (x, y) :=
          ⟨_, _, rfl⟩
        obtain ⟨s', hs', hP'⟩ := hsink.matched sink (runMatch se buf abs line.start line.end ln') hP
        simp only [findOut, pure_bind, kont, bind_assoc, modify_bind_apply, incrementCount, setPos,
          Config.maxContext, hb, ha, Nat.max_self, gt_iff_lt, Nat.lt_irrefl, ↓reduceIte,
          sinkMatched_bind_apply_ln buf line _ hb ha s' (by rw [hct]; exact hs'), hct, Bool.not_true,
          Bool.false_eq_true, hs']
        exact ih _ _ _ _ _ _ _ _ _ hP'

theorem round_zero (se : Searcher) (ma : M) (buf : ByteArray) (lt : UInt8) (abs inner pos : Nat) (cache : Cache)
    (sink : S) (count llv : Nat) (hs hm : Bool) (ln : Option Nat) (llc : Nat) :
    round (m := m) se ma buf lt abs 0 inner pos cache sink count llv hs hm ln llc =
      pure (.ok { keep := true, pos := buf.size, cache, sink, count, lastLineVisited := llv, hasSunk := hs,
                  hasMatched := hm, lineNumber := ln, lastLineCounted := llc }) := by
  rw [round]

theorem round_succ_zero (se : Searcher) (ma : M) (buf : ByteArray) (lt : UInt8) (abs fuel pos : Nat) (cache : Cache)
    (sink : S) (count llv : Nat) (hs hm : Bool) (ln : Option Nat) (llc : Nat) :
    round (m := m) se ma buf lt abs (fuel + 1) 0 pos cache sink count llv hs hm ln llc =
      pure (.ok { keep := true, pos := buf.size, cache, sink, count, lastLineVisited := llv, hasSunk := hs,
                  hasMatched := hm, lineNumber := ln, lastLineCounted := llc }) := by
  rw [round]

/-- How `round` hands the run `[a, e)` of `k` lines to the sink: an empty one as `Sink.matchedRun`, else by
`sinkRun`. -/
def runSink (searcher : Searcher) (buf : ByteArray) (lt : UInt8) (abs : Nat) (sink : S) (a e k : Nat)
    (ln : Option Nat) (llc : Nat) : m (Except SinkError (Bool × Nat × S × Option Nat × Nat)) :=
  if k == 0 then
    (fun x => x.map fun (more, stop, sink) => (more, stop, sink, ln, llc)) <$>
      Sink.matchedRun sink searcher (runMatch searcher buf abs a e ln)
  else sinkRun searcher sink buf lt abs a e k ln llc

/-- What `round` does with the answer of its scan: the run to the sink, then what ended the scan. -/
def roundAfter (searcher : Searcher) (matcher : M) (buf : ByteArray) (lt : UInt8) (abs : Nat)
    (fuel inner : Nat) (sink : S) (count llv : Nat) (hasSunk hasMatched : Bool) (ln : Option Nat) (llc : Nat) :
    Cache × Except MErr (RunScan × Option Nat) → m (Except SinkError (RoundOut Cache S)) := fun sr =>
    match sr with
    | (_, .error e) => pure (.error (toString e))
    | (cache, .ok (r, cand)) =>
      runSink searcher buf lt abs sink r.start r.end r.lines ln llc >>= fun
      | .error e => pure (.error e)
      | .ok (false, e, sink, ln, llc) =>
        pure (.ok { keep := false, pos := e, cache, sink, count, lastLineVisited := llv, hasSunk, hasMatched,
                    lineNumber := ln, lastLineCounted := llc })
      | .ok (true, _, sink, ln, llc) =>
        -- After the run: the rounds and the searches the two loops have left, and the core's fields.
        let fuel' := if r.lines == 0 then fuel + 1 else min r.left fuel
        let inner' := if r.lines == 0 then inner else buf.size
        let count := count + r.lines
        let llv := if r.lines == 0 then llv else r.end
        let hasSunk := hasSunk || r.lines != 0
        let hasMatched := hasMatched || r.lines != 0
        if r.atEnd then
          pure (.ok { keep := true, pos := buf.size, cache, sink, count, lastLineVisited := llv, hasSunk, hasMatched,
                      lineNumber := ln, lastLineCounted := llc })
        else if r.hasNext then
          let (ln, llc) := countTo buf lt ln llc r.nextStart
          Sink.matched sink searcher (runMatch searcher buf abs r.nextStart r.nextEnd ln) >>= fun
          | .error e => pure (.error e)
          | .ok (false, sink) =>
            pure (.ok { keep := false, pos := r.nextEnd, cache, sink, count := count + 1, lastLineVisited := llv,
                        hasSunk, hasMatched := true, lineNumber := ln, lastLineCounted := llc })
          | .ok (true, sink) =>
            round searcher matcher buf lt abs (fuel' - 1) (buf.size + 1) r.nextEnd cache sink (count + 1)
              r.nextEnd true true ln llc
        else match cand with
          | none =>
            pure (.ok { keep := true, pos := buf.size, cache, sink, count, lastLineVisited := llv, hasSunk, hasMatched,
                        lineNumber := ln, lastLineCounted := llc })
          | some i =>
            let ls := lineStartFrom buf lt r.end i
            let le := lineEndAt buf lt ls i
            match Matcher.isMatch matcher (Lines.withoutTerminator (buf.extract ls le) searcher.config.lineTerm)
                cache with
            | (_, .error e) => pure (.error (toString e))
            | (cache, .ok false) =>
              round searcher matcher buf lt abs fuel' inner' le cache sink count llv hasSunk hasMatched ln llc
            | (cache, .ok true) =>
              let (ln, llc) := countTo buf lt ln llc ls
              Sink.matched sink searcher (runMatch searcher buf abs ls le ln) >>= fun
              | .error e => pure (.error e)
              | .ok (false, sink) =>
                pure (.ok { keep := false, pos := le, cache, sink, count := count + 1, lastLineVisited := llv,
                            hasSunk, hasMatched := true, lineNumber := ln, lastLineCounted := llc })
              | .ok (true, sink) =>
                round searcher matcher buf lt abs (fuel' - 1) (buf.size + 1) le cache sink (count + 1) le true true
                  ln llc

theorem round_succ_succ (se : Searcher) (ma : M) (buf : ByteArray) (lt : UInt8) (abs fuel inner pos : Nat)
    (cache : Cache) (sink : S) (count llv : Nat) (hs hm : Bool) (ln : Option Nat) (llc : Nat) :
    round (m := m) se ma buf lt abs (fuel + 1) (inner + 1) pos cache sink count llv hs hm ln llc =
      if pos ≥ buf.size then
        pure (.ok { keep := true, pos := buf.size, cache, sink, count, lastLineVisited := llv, hasSunk := hs,
                    hasMatched := hm, lineNumber := ln, lastLineCounted := llc })
      else
        roundAfter se ma buf lt abs fuel inner sink count llv hs hm ln llc
          (Matcher.scanCandidateLines ma buf pos cache
            ({ start := pos, «end» := pos, lines := 0, left := fuel + 1 } : RunScan) (runStep buf lt)) := by
  rw [round]
  rfl

/-- What `memchr` finds from a line's start, up to any end at or after the line's: the line's terminator, or
nothing when the line is the buffer's last and has none. -/
theorem memchr_line (buf : ByteArray) (lt : UInt8) (p le E : Nat) (hsz : buf.size < USize.size)
    (h : IsLine lt buf buf.size p le) (h1 : le ≤ E) (h2 : E ≤ buf.size) :
    Memchr.memchr lt buf p E = some (le - 1) ∨ (Memchr.memchr lt buf p E = none ∧ E = le) := by
  obtain ⟨l1, l2, l3, l4⟩ := h
  have hmin : min E buf.size = E := Nat.min_eq_left h2
  by_cases ht : buf[le - 1]! = lt
  · left
    rw [Memchr.memchr_eq_some_iff _ _ _ _ _ hsz, hmin]
    refine ⟨by omega, by omega, by simpa using ht, ?_⟩
    intro j hj1 hj2
    have := l3 j hj1 (by omega)
    simpa using this
  · right
    have hle : le = buf.size := by
      rcases l4 with l4 | l4
      · exact absurd l4 ht
      · exact l4
    refine ⟨?_, by omega⟩
    rw [Memchr.memchr_eq_none_iff _ _ _ _ hsz, hmin]
    intro j hj1 hj2
    by_cases hj : j + 1 < le
    · exact l3 j hj1 hj
    · have : j = le - 1 := by omega
      rw [this]; exact ht

/-- `k` lines that follow one another from `s0` to `p`, each handed to a sink that goes on: `s` before
the first, `s'` after the last. -/
inductive Run (m : Type → Type) [Monad m] [Sink S m] (se : Searcher) (buf : ByteArray) (lt : UInt8) (abs : Nat) :
    Nat → Nat → Nat → S → S → Prop where
  | nil (p : Nat) (s : S) : Run m se buf lt abs p p 0 s s
  | snoc {s0 p le k : Nat} {s s' s'' : S} : Run m se buf lt abs s0 p k s s' → IsLine lt buf buf.size p le →
      (Sink.matched s' se (runMatch se buf abs p le) : m (Except SinkError (Bool × S))) = pure (.ok (true, s'')) →
      Run m se buf lt abs s0 le (k + 1) s s''

theorem Run.le {se : Searcher} {buf : ByteArray} {lt : UInt8} {abs s0 p k : Nat} {s s' : S}
    (h : Run m se buf lt abs s0 p k s s') : s0 + k ≤ p := by
  induction h with
  | nil => omega
  | snoc _ hl _ ih => have := hl.1; omega

/-- The default body of `Sink.matchedRun`, over a range that begins with a run, after the run's lines. -/
theorem Run.lines {se : Searcher} {buf : ByteArray} {abs s0 p k : Nat} {s s' : S} (hsz : buf.size < USize.size)
    (h : Run m se buf se.config.lineTerm.asByte abs s0 p k s s') (E n : Nat) (h1 : p ≤ E) (h2 : E ≤ buf.size) :
    Sink.matchedRunLines (m := m) Sink.matched se (runMatch se buf abs s0 E) (n + k) s0 none s =
      Sink.matchedRunLines Sink.matched se (runMatch se buf abs s0 E) n p none s' := by
  induction h generalizing n with
  | nil => rfl
  | @snoc p le k s s' s'' hrun hl hm ih =>
    have hle := hrun.le
    have hpl := hl.1
    rw [show n + (k + 1) = (n + 1) + k by omega, ih (n + 1) (by omega)]
    have hpE : ¬ p ≥ E := by omega
    have h4 : abs + s0 + (p - s0) = abs + p := by omega
    simp only [runMatch] at hm
    rcases memchr_line buf _ p le E hsz hl h1 h2 with hc | ⟨hc, hE⟩
    · have h3 : le - 1 + 1 = le := by omega
      simp only [Sink.matchedRunLines, runMatch, hc, hpE, ↓reduceIte, h3, h4, hm, pure_bind, Option.map_none]
    · subst hE
      simp only [Sink.matchedRunLines, runMatch, hc, hpE, ↓reduceIte, h4, hm, pure_bind, Option.map_none]

/-- A run inside the buffer goes to a sink that takes runs as its lines: the sink after the last. -/
theorem Run.matchedRun {se : Searcher} {buf : ByteArray} {abs s0 p k : Nat} {s s' : S} {P : S → Prop}
    (hsz : buf.size < USize.size) (hsink : Sink.TakesRuns S m se P)
    (h : Run m se buf se.config.lineTerm.asByte abs s0 p k s s') (hP : P s) (hp : p ≤ buf.size) :
    (Sink.matchedRun s se (runMatch se buf abs s0 p) : m (Except SinkError (Bool × Nat × S))) =
      pure (.ok (true, p, s')) := by
  have hle := h.le
  rw [hsink.matchedRun s (runMatch se buf abs s0 p) hP (show s0 ≤ p by omega) hp hsz]
  have hlen : (runMatch se buf abs s0 p).bytesRangeInBuffer.len + 1 = (p - s0 - k) + 1 + k := by
    show p - s0 + 1 = _
    omega
  rw [hlen]
  show Sink.matchedRunLines Sink.matched se (runMatch se buf abs s0 p) (p - s0 - k + 1 + k) s0 none s = _
  rw [h.lines hsz p _ (Nat.le_refl _) hp]
  simp only [Sink.matchedRunLines, runMatch, Nat.le_refl, ge_iff_le, ↓reduceIte]

theorem Run.zero {se : Searcher} {buf : ByteArray} {lt : UInt8} {abs s0 p : Nat} {s s' : S}
    (h : Run m se buf lt abs s0 p 0 s s') : s0 = p ∧ s = s' := by
  cases h
  exact ⟨rfl, rfl⟩

/-- The terminators of `[a, b)` are those of `[a, j)` and those of `[j, b)`. -/
theorem countRange_split (buf : ByteArray) (t : UInt8) (a j b : Nat) (hsz : buf.size < USize.size) (h1 : a ≤ j)
    (h2 : j ≤ b) (h3 : b ≤ buf.size) :
    Lines.countRange buf t a b = Lines.countRange buf t a j + Lines.countRange buf t j b := by
  rw [countRange_eq _ _ _ _ hsz, countRange_eq _ _ _ _ hsz, countRange_eq _ _ _ _ hsz, Nat.min_eq_left h3,
    Nat.min_eq_left (show j ≤ buf.size by omega), show b - a = (j - a) + (b - j) by omega, List.range_add]
  simp only [← List.countP_eq_length_filter, List.countP_append, List.countP_map]
  congr 2
  funext d
  simp only [Function.comp_apply, show a + (j - a + d) = j + d by omega]

theorem countRange_none (buf : ByteArray) (t : UInt8) (a b : Nat) (hsz : buf.size < USize.size) (h3 : b ≤ buf.size)
    (h : ∀ j, a ≤ j → j < b → buf[j]! ≠ t) : Lines.countRange buf t a b = 0 := by
  rw [countRange_eq _ _ _ _ hsz, Nat.min_eq_left h3, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro d hd
  have hd' := List.mem_range.mp hd
  simpa using h (a + d) (by omega) (by omega)

theorem countRange_one (buf : ByteArray) (t : UInt8) (a : Nat) (hsz : buf.size < USize.size) (h : a < buf.size)
    (ht : buf[a]! = t) : Lines.countRange buf t a (a + 1) = 1 := by
  rw [countRange_eq _ _ _ _ hsz, Nat.min_eq_left (show a + 1 ≤ buf.size by omega), show a + 1 - a = 1 by omega]
  simp [List.range_succ, ht]

/-- The end of the line that starts at `p`, in `[p, e)`: what `LineStep.next` and `Sink.matchedRunLines` take. -/
def lineEndIn (buf : ByteArray) (lt : UInt8) (p e : Nat) : Nat :=
  match Memchr.memchr lt buf p e with
  | some i => i + 1
  | none => e

/-- A range that is not empty holds its first line, and one line more than the rest. -/
theorem linesIn_step (buf : ByteArray) (lt : UInt8) (p e : Nat) (hsz : buf.size < USize.size) (hp : p < e)
    (he : e ≤ buf.size) :
    p < lineEndIn buf lt p e ∧ lineEndIn buf lt p e ≤ e ∧
      linesIn buf lt p e = 1 + linesIn buf lt (lineEndIn buf lt p e) e := by
  have hmin : min e buf.size = e := Nat.min_eq_left he
  unfold lineEndIn
  rcases hc : Memchr.memchr lt buf p e with _ | i
  · rw [Memchr.memchr_eq_none_iff _ _ _ _ hsz, hmin] at hc
    refine ⟨hp, Nat.le_refl _, ?_⟩
    have hlast : buf[e - 1]! ≠ lt := hc (e - 1) (by omega) (by omega)
    simp only [linesIn]
    rw [countRange_none buf lt p e hsz he hc, countRange_none buf lt e e hsz he (fun j h1 h2 => absurd h2 (by omega))]
    simp [hp, hlast]
  · rw [Memchr.memchr_eq_some_iff _ _ _ _ _ hsz, hmin] at hc
    obtain ⟨h1, h2, h3, h4⟩ := hc
    replace h3 : buf[i]! = lt := by simpa using h3
    replace h4 : ∀ j, p ≤ j → j < i → buf[j]! ≠ lt := fun j a b => by simpa using h4 j a b
    refine ⟨by dsimp only; omega, by dsimp only; omega, ?_⟩
    simp only [linesIn]
    rw [countRange_split buf lt p i e hsz h1 (by omega) he, countRange_none buf lt p i hsz (by omega) h4,
      countRange_split buf lt i (i + 1) e hsz (by omega) (by omega) he, countRange_one buf lt i hsz (by omega) h3]
    by_cases hie : i + 1 = e
    · subst hie
      simp [h3]
    · have h5 : e > i + 1 := by omega
      simp only [hp, h5, decide_true, Bool.true_and]
      omega

theorem linesIn_self (buf : ByteArray) (lt : UInt8) (e : Nat) (hsz : buf.size < USize.size) (he : e ≤ buf.size) :
    linesIn buf lt e e = 0 := by
  simp only [linesIn]
  rw [countRange_none buf lt e e hsz he (fun j h1 h2 => absurd h2 (by omega))]
  simp

theorem nextMatch_of_lt (buf : ByteArray) (lt : UInt8) (p e : Nat) (hp : p < e) :
    (LineStep.mk lt p e).nextMatch buf =
      some (Match.new p (lineEndIn buf lt p e), LineStep.mk lt (lineEndIn buf lt p e) e) := by
  unfold LineStep.nextMatch LineStep.next lineEndIn
  rcases Memchr.memchr lt buf p e with _ | i <;> simp [hp]

theorem nextMatch_of_ge (buf : ByteArray) (lt : UInt8) (p e : Nat) (hsz : buf.size < USize.size) (hp : e ≤ p) :
    (LineStep.mk lt p e).nextMatch buf = none := by
  have hc : Memchr.memchr lt buf p e = none := by
    rw [Memchr.memchr_eq_none_iff _ _ _ _ hsz]
    intro j h1 h2
    omega
  unfold LineStep.nextMatch LineStep.next
  simp [hc, Nat.not_lt.mpr hp]

/-- One step of `Sink.matchedRunLines` on a sink that goes on. -/
theorem matchedRunLines_step (se : Searcher) (buf : ByteArray) (abs p0 e k p : Nat) (s s1 : S) (h0 : p0 ≤ p)
    (hp : p < e)
    (hm : (Sink.matched s se (runMatch se buf abs p (lineEndIn buf se.config.lineTerm.asByte p e)) :
      m (Except SinkError (Bool × S))) = pure (.ok (true, s1))) :
    Sink.matchedRunLines (m := m) Sink.matched se (runMatch se buf abs p0 e) (k + 1) p none s =
      Sink.matchedRunLines Sink.matched se (runMatch se buf abs p0 e) k
        (lineEndIn buf se.config.lineTerm.asByte p e) none s1 := by
  have hpE : ¬ p ≥ e := by omega
  have h4 : abs + p0 + (p - p0) = abs + p := by omega
  unfold lineEndIn at hm ⊢
  simp only [runMatch] at hm
  rcases hc : Memchr.memchr se.config.lineTerm.asByte buf p e with _ | i <;> rw [hc] at hm <;>
    simp only [Sink.matchedRunLines, runMatch, hc, hpE, ↓reduceIte, h4, hm, pure_bind, Option.map_none]

/-- One step of `Sink.matchedRunLines` on a sink that goes on, at any line number. -/
theorem matchedRunLines_step_ln (se : Searcher) (buf : ByteArray) (abs p0 e k p : Nat) (L X : Option Nat)
    (s s1 : S) (h0 : p0 ≤ p) (hp : p < e)
    (hm : (Sink.matched s se (runMatch se buf abs p (lineEndIn buf se.config.lineTerm.asByte p e) L) :
      m (Except SinkError (Bool × S))) = pure (.ok (true, s1))) :
    Sink.matchedRunLines (m := m) Sink.matched se (runMatch se buf abs p0 e X) (k + 1) p L s =
      Sink.matchedRunLines Sink.matched se (runMatch se buf abs p0 e X) k
        (lineEndIn buf se.config.lineTerm.asByte p e) (L.map (· + 1)) s1 := by
  have hpE : ¬ p ≥ e := by omega
  have h4 : abs + p0 + (p - p0) = abs + p := by omega
  unfold lineEndIn at hm ⊢
  simp only [runMatch] at hm
  rcases hc : Memchr.memchr se.config.lineTerm.asByte buf p e with _ | i <;> rw [hc] at hm <;>
    simp only [Sink.matchedRunLines, runMatch, hc, hpE, ↓reduceIte, h4, hm, pure_bind]

/-- The line that starts at `p < e`: it ends after `p`, at or before `e`, holds no terminator before its last
byte, and ends with one unless it ends at `e`. -/
theorem lineEndIn_spec (buf : ByteArray) (lt : UInt8) (p e : Nat) (hsz : buf.size < USize.size) (hp : p < e)
    (he : e ≤ buf.size) :
    p < lineEndIn buf lt p e ∧ lineEndIn buf lt p e ≤ e ∧
      (∀ j, p ≤ j → j + 1 < lineEndIn buf lt p e → buf[j]! ≠ lt) ∧
      (lineEndIn buf lt p e < e → buf[lineEndIn buf lt p e - 1]! = lt) := by
  have hmin : min e buf.size = e := Nat.min_eq_left he
  unfold lineEndIn
  rcases hc : Memchr.memchr lt buf p e with _ | i
  · rw [Memchr.memchr_eq_none_iff _ _ _ _ hsz, hmin] at hc
    dsimp only
    exact ⟨hp, Nat.le_refl _, fun j h1 h2 => hc j h1 (by omega), fun h => absurd h (Nat.lt_irrefl _)⟩
  · rw [Memchr.memchr_eq_some_iff _ _ _ _ _ hsz, hmin] at hc
    obtain ⟨h1, h2, h3, h4⟩ := hc
    dsimp only
    refine ⟨by omega, by omega, fun j hj1 hj2 => ?_, fun _ => ?_⟩
    · have := h4 j hj1 (by omega)
      simpa using this
    · simpa using h3

/-- A line `[p, le)` that ends with its terminator holds one. -/
theorem countRange_line (buf : ByteArray) (lt : UInt8) (p le : Nat) (hsz : buf.size < USize.size) (hp : p < le)
    (hle : le ≤ buf.size) (ht : buf[le - 1]! = lt) (hno : ∀ j, p ≤ j → j + 1 < le → buf[j]! ≠ lt) :
    Lines.countRange buf lt p le = 1 := by
  have h1 := countRange_one buf lt (le - 1) hsz (by omega) ht
  rw [show le - 1 + 1 = le by omega] at h1
  rw [countRange_split buf lt p (le - 1) le hsz (by omega) (by omega) hle,
    countRange_none buf lt p (le - 1) hsz (by omega) (fun j h1 h2 => hno j h1 (by omega)), h1]

theorem countTo_some (buf : ByteArray) (lt : UInt8) (n llc a : Nat) (hsz : buf.size < USize.size) (h : llc ≤ a)
    (ha : a ≤ buf.size) : countTo buf lt (some n) llc a = (some (n + Lines.countRange buf lt llc a), a) := by
  unfold countTo
  by_cases h' : llc ≥ a
  · have : llc = a := by omega
    subst this
    simp [countRange_none buf lt llc llc hsz ha (fun j h1 h2 => absurd h2 (by omega))]
  · simp only [h', ↓reduceIte]

/-- Where `sinkRun` leaves the last line counted after a numbered run `[p, e)`: the start of its last line. -/
def lastStartIn (buf : ByteArray) (lt : UInt8) (p e : Nat) : Nat :=
  match Memchr.memrchr lt buf p (e - 1) with
  | some j => j + 1
  | none => p

theorem lastStartIn_one (buf : ByteArray) (lt : UInt8) (p e : Nat) (hsz : buf.size < USize.size)
    (hno : ∀ j, p ≤ j → j + 1 < e → buf[j]! ≠ lt) : lastStartIn buf lt p e = p := by
  unfold lastStartIn
  have : Memchr.memrchr lt buf p (e - 1) = none := by
    rw [Memchr.memrchr_eq_none_iff _ _ _ _ hsz]
    intro j h1 h2
    have := Nat.min_le_left (e - 1) buf.size
    exact hno j h1 (by omega)
  rw [this]

theorem lastStartIn_split (buf : ByteArray) (lt : UInt8) (p le e : Nat) (hsz : buf.size < USize.size)
    (hp : p < le) (hle : le < e) (he : e ≤ buf.size) (ht : buf[le - 1]! = lt) :
    lastStartIn buf lt p e = lastStartIn buf lt le e := by
  have hmin : min (e - 1) buf.size = e - 1 := Nat.min_eq_left (by omega)
  unfold lastStartIn
  rcases hc : Memchr.memrchr lt buf le (e - 1) with _ | j
  · rw [Memchr.memrchr_eq_none_iff _ _ _ _ hsz, hmin] at hc
    have : Memchr.memrchr lt buf p (e - 1) = some (le - 1) := by
      rw [Memchr.memrchr_eq_some_iff _ _ _ _ _ hsz, hmin]
      refine ⟨by omega, by omega, by simpa using ht, fun j h1 h2 => ?_⟩
      have := hc j (by omega) h2
      simpa using this
    rw [this]
    dsimp only
    omega
  · rw [Memchr.memrchr_eq_some_iff _ _ _ _ _ hsz, hmin] at hc
    obtain ⟨h1, h2, h3, h4⟩ := hc
    have : Memchr.memrchr lt buf p (e - 1) = some j := by
      rw [Memchr.memrchr_eq_some_iff _ _ _ _ _ hsz, hmin]
      exact ⟨by omega, h2, h3, h4⟩
    rw [this]

theorem runByLine_done (se : Searcher) (buf : ByteArray) (lt : UInt8) (abs E fuel p : Nat) (ln : Option Nat)
    (llc : Nat) (s : S) (h : E ≤ p) :
    runByLine (m := m) se buf lt abs E fuel p ln llc s = pure (.ok (true, p, s, ln, llc)) := by
  cases fuel with
  | zero => rw [runByLine]
  | succ fuel => rw [runByLine]; simp only [ge_iff_le, h, ↓reduceIte]

/-- One line of `runByLine`, on a sink that goes on. -/
theorem runByLine_step (se : Searcher) (buf : ByteArray) (lt : UInt8) (abs e k p : Nat) (ln : Option Nat)
    (llc : Nat) (s s1 : S) (hp : p < e)
    (hm : (Sink.matched s se (runMatch se buf abs p (lineEndIn buf lt p e) (countTo buf lt ln llc p).1) :
      m (Except SinkError (Bool × S))) = pure (.ok (true, s1))) :
    runByLine (m := m) se buf lt abs e (k + 1) p ln llc s =
      runByLine se buf lt abs e k (lineEndIn buf lt p e) (countTo buf lt ln llc p).1 (countTo buf lt ln llc p).2
        s1 := by
  have hpe : ¬ p ≥ e := by omega
  obtain ⟨ln', llc', hct⟩ : ∃ x y, countTo buf lt ln llc p = (x, y) := ⟨_, _, rfl⟩
  rw [hct] at hm ⊢
  unfold lineEndIn at hm ⊢
  rw [runByLine]
  rcases hc : Memchr.memchr lt buf p e with _ | i <;> rw [hc] at hm <;>
    simp only [hpe, ↓reduceIte, hct, hm, pure_bind]

/-- On a sink that takes runs, `runByLine` goes on to the end of its range. -/
theorem runByLine_pure (buf : ByteArray) (se : Searcher) (abs E : Nat) (hsz : buf.size < USize.size)
    (hE : E ≤ buf.size) (P : S → Prop) (hsink : Sink.TakesRuns S m se P) :
    ∀ (fuel p : Nat) (ln : Option Nat) (llc : Nat) (s : S), P s → p ≤ E → E < p + fuel →
      ∃ s' ln' llc', P s' ∧
        runByLine (m := m) se buf se.config.lineTerm.asByte abs E fuel p ln llc s = pure (.ok (true, E, s', ln', llc')) := by
  intro fuel
  induction fuel with
  | zero => intro p ln llc s _ h1 h2; omega
  | succ f ih =>
    intro p ln llc s hP hpE hf
    by_cases hp : p < E
    · obtain ⟨e1, e2, _, _⟩ := lineEndIn_spec buf se.config.lineTerm.asByte p E hsz hp hE
      obtain ⟨s1, hm1, hP1⟩ := hsink.matched s (runMatch se buf abs p (lineEndIn buf se.config.lineTerm.asByte p E)
        (countTo buf se.config.lineTerm.asByte ln llc p).1) hP
      rw [runByLine_step se buf _ abs E f p ln llc s s1 hp hm1]
      exact ih _ _ _ s1 hP1 e2 (by omega)
    · have : p = E := by omega
      subst this
      exact ⟨s, ln, llc, hP, runByLine_done se buf _ abs p _ p ln llc s (Nat.le_refl _)⟩

/-- On a sink that takes runs, from a line number counted at or before `p` (or none), `runByLine` and
`Sink.matchedRunLines` from the first line's number make the same calls; the line number and last line
counted `runByLine` leaves are the last line's number and start. -/
theorem runByLine_run (buf : ByteArray) (se : Searcher) (abs a E : Nat) (X : Option Nat) (hsz : buf.size < USize.size)
    (hE : E ≤ buf.size) (P : S → Prop) (hsink : Sink.TakesRuns S m se P) :
    ∀ (fuel p : Nat) (ln : Option Nat) (llc : Nat) (s : S), P s → a ≤ p → p < E → E < p + fuel →
      (ln.isSome → llc ≤ p) →
      ∃ s', P s' ∧
        runByLine (m := m) se buf se.config.lineTerm.asByte abs E fuel p ln llc s =
          pure (.ok (true, E, s', (countTo buf se.config.lineTerm.asByte ln llc p).1.map
            (· + (linesIn buf se.config.lineTerm.asByte p E - 1)),
            if ln.isSome then lastStartIn buf se.config.lineTerm.asByte p E else llc)) ∧
        Sink.matchedRunLines (m := m) Sink.matched se (runMatch se buf abs a E X) fuel p
          (countTo buf se.config.lineTerm.asByte ln llc p).1 s = pure (.ok (true, E, s')) := by
  intro fuel
  induction fuel with
  | zero => intro p ln llc s _ _ h1 h2; omega
  | succ f ih =>
    intro p ln llc s hP hap hpE hf hll
    obtain ⟨e1, e2, e3, e4⟩ := lineEndIn_spec buf se.config.lineTerm.asByte p E hsz hpE hE
    obtain ⟨_, _, hli⟩ := linesIn_step buf se.config.lineTerm.asByte p E hsz hpE hE
    obtain ⟨s1, hm1, hP1⟩ := hsink.matched s (runMatch se buf abs p (lineEndIn buf se.config.lineTerm.asByte p E)
      (countTo buf se.config.lineTerm.asByte ln llc p).1) hP
    rw [runByLine_step se buf _ abs E f p ln llc s s1 hpE hm1,
      matchedRunLines_step_ln se buf abs a E f p _ X s s1 hap hpE hm1]
    generalize hle : lineEndIn buf se.config.lineTerm.asByte p E = le at e1 e2 e3 e4 hli
    -- The state after the line at `p`.
    obtain ⟨L, C, hct, hLs, hC, hnext, hCle⟩ : ∃ L C, countTo buf se.config.lineTerm.asByte ln llc p = (L, C) ∧
        L.isSome = ln.isSome ∧ (C = if ln.isSome then p else llc) ∧
        (le < E → (countTo buf se.config.lineTerm.asByte L C le).1 = L.map (· + 1)) ∧ (L.isSome → C ≤ le) := by
      cases ln with
      | none => exact ⟨none, llc, rfl, rfl, rfl, fun _ => rfl, fun h => absurd h (by simp)⟩
      | some n =>
        refine ⟨_, _, countTo_some buf _ n llc p hsz (hll rfl) (by omega), rfl, rfl, fun h => ?_,
          fun _ => by omega⟩
        rw [countTo_some buf _ _ p le hsz (by omega) (by omega),
          countRange_line buf _ p le hsz e1 (by omega) (e4 h) e3]
        rfl
    rw [hct]
    dsimp only
    by_cases hlE : le = E
    · subst hlE
      have h1 : linesIn buf se.config.lineTerm.asByte p le = 1 := by
        rw [hli, linesIn_self buf _ le hsz hE]
      refine ⟨s1, hP1, ?_, ?_⟩
      · rw [runByLine_done se buf _ abs le f le L C s1 (Nat.le_refl _), h1, hC,
          lastStartIn_one buf _ p le hsz e3]
        cases L <;> cases ln <;> simp
      · cases f <;> simp [Sink.matchedRunLines, runMatch]
    · have hlt' : le < E := by omega
      obtain ⟨_, _, hli'⟩ := linesIn_step buf se.config.lineTerm.asByte le E hsz hlt' hE
      obtain ⟨s', hP', h1, h2⟩ := ih le L C s1 hP1 (by omega) hlt' (by omega) hCle
      refine ⟨s', hP', ?_, ?_⟩
      · rw [h1, hnext hlt', Option.map_map, hLs]
        have hmap : ((· + (linesIn buf se.config.lineTerm.asByte le E - 1)) ∘ (· + 1)) =
            (· + (linesIn buf se.config.lineTerm.asByte p E - 1)) := by
          funext x; simp only [Function.comp_apply]; omega
        rw [hmap]
        cases hs : ln.isSome
        · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hC ⊢
          rw [hC]
        · simp only [↓reduceIte]
          rw [lastStartIn_split buf _ p le E hsz e1 hlt' hE (e4 hlt')]
      · rw [hnext hlt'] at h2
        exact h2

/-- The run `[a, e)` to the sink by `sinkRun`, on a sink that takes runs, is its lines one by one. -/
theorem sinkRun_eq (buf : ByteArray) (se : Searcher) (abs a e : Nat) (hsz : buf.size < USize.size) (hae : a < e)
    (he : e ≤ buf.size) (P : S → Prop) (hsink : Sink.TakesRuns S m se P) (ln : Option Nat) (llc : Nat) (s : S)
    (hP : P s) :
    sinkRun (m := m) se s buf se.config.lineTerm.asByte abs a e (linesIn buf se.config.lineTerm.asByte a e) ln llc =
      runByLine se buf se.config.lineTerm.asByte abs e (e - a + 1) a ln llc s := by
  unfold sinkRun
  by_cases hA : (ln.isSome && decide (a < llc)) = true
  · simp only [hA, ↓reduceIte]
  · simp only [hA, Bool.false_eq_true, ↓reduceIte]
    have hll : ln.isSome → llc ≤ a := by
      intro h
      simp only [h, Bool.true_and, decide_eq_true_eq] at hA
      omega
    obtain ⟨s', hP', hr, hm⟩ := runByLine_run buf se abs a e (countTo buf se.config.lineTerm.asByte ln llc a).1 hsz he
      P hsink (e - a + 1) a ln llc s hP (Nat.le_refl _) hae (by omega) hll
    have hmr := hsink.matchedRun s (runMatch se buf abs a e (countTo buf se.config.lineTerm.asByte ln llc a).1) hP
      (show a ≤ e by omega) he hsz
    have hmr' : (Sink.matchedRun s se (runMatch se buf abs a e (countTo buf se.config.lineTerm.asByte ln llc a).1) :
        m (Except SinkError (Bool × Nat × S))) = pure (.ok (true, e, s')) := by
      rw [hmr]; exact hm
    rw [hr]
    obtain ⟨lnA, llcA, hct⟩ : ∃ x y, countTo buf se.config.lineTerm.asByte ln llc a = (x, y) := ⟨_, _, rfl⟩
    rw [hct] at hmr' ⊢
    simp only [hmr', pure_bind]
    cases ln with
    | none =>
      simp only [countTo, Prod.mk.injEq] at hct
      obtain ⟨rfl, rfl⟩ := hct
      simp
    | some n =>
      have := countTo_some buf se.config.lineTerm.asByte n llc a hsz (hll rfl) (by omega)
      rw [hct] at this
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      rfl

/-- `k` lines that follow one another from `s0` to `p`, each numbered as `countLines` numbers it and handed to a
sink that goes on: the line number, last line counted and sink before the first are `ln0`, `llc0`, `sink0`; after
the last, `ln`, `llc`, `s`. -/
inductive RunN (m : Type → Type) [Monad m] [Sink S m] (se : Searcher) (buf : ByteArray) (lt : UInt8) (abs : Nat)
    (s0 : Nat) (ln0 : Option Nat) (llc0 : Nat) (sink0 : S) : Nat → Nat → Option Nat → Nat → S → Prop where
  | nil : RunN m se buf lt abs s0 ln0 llc0 sink0 s0 0 ln0 llc0 sink0
  | snoc {p le k : Nat} {ln ln' : Option Nat} {llc llc' : Nat} {s s' : S} :
      RunN m se buf lt abs s0 ln0 llc0 sink0 p k ln llc s → IsLine lt buf buf.size p le →
      countTo buf lt ln llc p = (ln', llc') →
      (Sink.matched s se (runMatch se buf abs p le ln') : m (Except SinkError (Bool × S))) = pure (.ok (true, s')) →
      RunN m se buf lt abs s0 ln0 llc0 sink0 le (k + 1) ln' llc' s'

theorem RunN.le {se : Searcher} {buf : ByteArray} {lt : UInt8} {abs s0 : Nat} {ln0 : Option Nat} {llc0 : Nat}
    {sink0 : S} {p k : Nat} {ln : Option Nat} {llc : Nat} {s : S}
    (h : RunN m se buf lt abs s0 ln0 llc0 sink0 p k ln llc s) : s0 + k ≤ p := by
  induction h with
  | nil => omega
  | snoc _ hl _ _ ih => have := hl.1; omega

theorem RunN.zero {se : Searcher} {buf : ByteArray} {lt : UInt8} {abs s0 : Nat} {ln0 : Option Nat} {llc0 : Nat}
    {sink0 : S} {p : Nat} {ln : Option Nat} {llc : Nat} {s : S}
    (h : RunN m se buf lt abs s0 ln0 llc0 sink0 p 0 ln llc s) : p = s0 ∧ ln = ln0 ∧ llc = llc0 ∧ s = sink0 := by
  cases h
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The lines of a run are `linesIn`'s, and a run that is not empty ends after its start, at a terminator or the
buffer's end. -/
theorem RunN.linesIn_eq {se : Searcher} {buf : ByteArray} {lt : UInt8} {abs s0 : Nat} {ln0 : Option Nat}
    {llc0 : Nat} {sink0 : S} {p k : Nat} {ln : Option Nat} {llc : Nat} {s : S} (hsz : buf.size < USize.size)
    (hs0 : s0 ≤ buf.size) (h : RunN m se buf lt abs s0 ln0 llc0 sink0 p k ln llc s) :
    linesIn buf lt s0 p = k ∧ (k = 0 → p = s0) ∧ (k ≠ 0 → s0 < p ∧ (buf[p - 1]! = lt ∨ p = buf.size)) := by
  induction h with
  | nil => exact ⟨linesIn_self buf lt s0 hsz hs0, fun _ => rfl, fun h => absurd rfl h⟩
  | @snoc p le k ln ln' llc llc' s s' hrun hl hct hm ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    obtain ⟨l1, l2, l3, l4⟩ := hl
    have hs0p : s0 ≤ p := by
      by_cases hk : k = 0
      · exact Nat.le_of_eq (ih2 hk).symm
      · exact Nat.le_of_lt (ih3 hk).1
    have hadj : (if (decide (p > s0) && buf[p - 1]! != lt) = true then 1 else 0) = 0 := by
      by_cases hk : k = 0
      · simp [ih2 hk]
      · obtain ⟨h1, h2⟩ := ih3 hk
        have : buf[p - 1]! = lt := by
          rcases h2 with h2 | h2
          · exact h2
          · omega
        simp [this]
    refine ⟨?_, fun h => absurd h (Nat.succ_ne_zero _), fun _ => ⟨by omega, l4⟩⟩
    simp only [Core.linesIn] at ih1 ⊢
    rw [hadj] at ih1
    rw [countRange_split buf lt s0 p le hsz hs0p (by omega) l2]
    by_cases ht : buf[le - 1]! = lt
    · rw [countRange_line buf lt p le hsz l1 l2 ht l3]
      have : (if (decide (le > s0) && buf[le - 1]! != lt) = true then 1 else 0) = 0 := by simp [ht]
      rw [this]
      omega
    · rw [countRange_none buf lt p le hsz l2 (fun j h1 h2 => by
        by_cases hj : j + 1 < le
        · exact l3 j h1 hj
        · have : j = le - 1 := by omega
          rw [this]; exact ht)]
      have : (if (decide (le > s0) && buf[le - 1]! != lt) = true then 1 else 0) = 1 := by
        simp [ht, show s0 < le by omega]
      rw [this]
      omega

/-- The lines of a run, from its start up to any end at or after its end, are `runByLine`'s first calls. -/
theorem RunN.byLine {se : Searcher} {buf : ByteArray} {abs s0 : Nat} {ln0 : Option Nat} {llc0 : Nat} {sink0 : S}
    {p k : Nat} {ln : Option Nat} {llc : Nat} {s : S} (hsz : buf.size < USize.size)
    (h : RunN m se buf se.config.lineTerm.asByte abs s0 ln0 llc0 sink0 p k ln llc s) (E fuel : Nat) (h1 : p ≤ E)
    (h2 : E ≤ buf.size) :
    runByLine (m := m) se buf se.config.lineTerm.asByte abs E (fuel + k) s0 ln0 llc0 sink0 =
      runByLine se buf se.config.lineTerm.asByte abs E fuel p ln llc s := by
  induction h generalizing fuel with
  | nil => rfl
  | @snoc p le k ln ln' llc llc' s s' hrun hl hct hm ih =>
    have hpl := hl.1
    rw [show fuel + (k + 1) = (fuel + 1) + k by omega, ih (fuel + 1) (by omega)]
    have hle : lineEndIn buf se.config.lineTerm.asByte p E = le := by
      unfold lineEndIn
      rcases memchr_line buf _ p le E hsz hl h1 h2 with hc | ⟨hc, hE⟩
      · rw [hc]; dsimp only; omega
      · rw [hc]; dsimp only; exact hE
    rw [runByLine_step se buf _ abs E fuel p ln llc s s' (by omega) (by rw [hle, hct]; exact hm), hle, hct]

/-- A run inside the buffer, as `round` hands it to a sink that takes runs: the sink, line number and last line
counted after its last line. -/
theorem RunN.runSink {se : Searcher} {buf : ByteArray} {abs s0 : Nat} {ln0 : Option Nat} {llc0 : Nat} {sink0 : S}
    {p k : Nat} {ln : Option Nat} {llc : Nat} {s : S} {P : S → Prop} (hsz : buf.size < USize.size)
    (hsink : Sink.TakesRuns S m se P) (h : RunN m se buf se.config.lineTerm.asByte abs s0 ln0 llc0 sink0 p k ln llc s)
    (hP : P sink0) (hp : p ≤ buf.size) :
    runSink (m := m) se buf se.config.lineTerm.asByte abs sink0 s0 p k ln0 llc0 = pure (.ok (true, p, s, ln, llc)) := by
  have hle := h.le
  by_cases hk : k = 0
  · subst hk
    obtain ⟨h1, h2, h3, h4⟩ := h.zero
    subst p ln llc s
    have hmr := hsink.matchedRun sink0 (runMatch se buf abs s0 s0 ln0) hP (Nat.le_refl _) hp hsz
    simp only [Core.runSink, beq_self_eq_true, ↓reduceIte, hmr]
    simp [Sink.matchedRunLines, runMatch]
    rfl
  · obtain ⟨hli, _, _⟩ := h.linesIn_eq hsz (by omega)
    have hk' : (k == 0) = false := by simpa using hk
    simp only [Core.runSink, hk', Bool.false_eq_true, ↓reduceIte]
    rw [← hli, sinkRun_eq buf se abs s0 p hsz (by omega) hp P hsink ln0 llc0 sink0 hP,
      show p - s0 + 1 = (p - s0 + 1 - k) + k by omega, h.byLine hsz p _ (Nat.le_refl _) hp,
      runByLine_done se buf _ abs p _ p ln llc s (Nat.le_refl _)]

theorem stepRec_congr (se : Searcher) (ma : M) (buf : ByteArray) (lt : UInt8) (abs L i1 p1 : Nat) (c1 : Cache)
    (i2 p2 : Nat) (c2 : Cache) (s : S) (count llv : Nat) (hs hm : Bool) (ln : Option Nat) (llc : Nat)
    (h : findRec se ma buf lt i1 p1 c1 = findRec se ma buf lt i2 p2 c2) :
    stepRec (m := m) se ma buf lt abs (L + 1) i1 p1 c1 s count llv hs hm ln llc =
      stepRec se ma buf lt abs (L + 1) i2 p2 c2 s count llv hs hm ln llc := by
  simp only [stepRec, h]

/-- The scan of a round, from the middle of a run, with what `round` does after it, is the loop from there. -/
theorem scan_eq (buf : ByteArray) (se : Searcher) (ma : M) (lt : UInt8) (abs : Nat) (hsz : buf.size < USize.size)
    (hse : se.config.lineTerm.asByte = lt) (hlt : lt ≠ 0) (P : S → Prop) (hsink : Sink.TakesRuns S m se P)
    (fuel inner : Nat) (sink : S) (count llv : Nat) (hs hm : Bool) (ln0 : Option Nat) (llc0 : Nat) (hPs : P sink)
    (hround : ∀ (f i pos : Nat) (cache : Cache) (sink : S) (count llv : Nat) (hs hm : Bool) (ln : Option Nat)
      (llc : Nat), (f < fuel + 1 ∨ (f = fuel + 1 ∧ i = inner)) → P sink → (buf.size ≤ pos ∨ LineStart buf lt pos) →
      round (m := m) se ma buf lt abs f i pos cache sink count llv hs hm ln llc =
        stepRec se ma buf lt abs f i pos cache sink count llv hs hm ln llc) :
    ∀ (n p : Nat) (cache : Cache) (s0 k L : Nat) (s' : S) (ln' : Option Nat) (llc' : Nat),
      RunN m se buf lt abs s0 ln0 llc0 sink p k ln' llc' s' → P s' → L + k = fuel + 1 → 1 ≤ L → L ≤ n →
      (buf.size ≤ p ∨ LineStart buf lt p) → p ≤ buf.size →
      roundAfter (m := m) se ma buf lt abs fuel inner sink count llv hs hm ln0 llc0
        (Matcher.scanLines (Matcher.findCandidateLineWindow ma buf) buf.size (runStep buf lt) n p cache
          ({ start := s0, «end» := p, lines := k, left := L } : RunScan)) =
      stepRec se ma buf lt abs L ((if k == 0 then inner else buf.size) + 1) p cache s'
        (count + k) (if k == 0 then llv else p) (hs || k != 0) (hm || k != 0) ln' llc' := by
  subst hse
  intro n
  induction n with
  | zero => intro p cache s0 k L s' ln' llc' _ _ _ h1 h2; omega
  | succ n ih =>
    intro p cache s0 k L s' ln' llc' hrun hPs' hLk hL1 hLn hok hpsz
    obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    have hrunsink := hrun.runSink hsz hsink hPs hpsz
    have hfuel' : (if (k == 0) = true then fuel + 1 else min (L' + 1) fuel) = L' + 1 := by
      by_cases hk : k = 0 <;> simp [hk] <;> omega
    have hnone : ∀ cache', roundAfter (m := m) se ma buf se.config.lineTerm.asByte abs fuel inner sink count llv hs hm
        ln0 llc0 (cache', .ok (({ start := s0, «end» := p, lines := k, left := L' + 1 } : RunScan), none)) =
        pure (.ok {
          keep := true, pos := buf.size, cache := cache', sink := s', count := count + k,
          lastLineVisited := if k == 0 then llv else p, hasSunk := hs || k != 0, hasMatched := hm || k != 0,
          lineNumber := ln', lastLineCounted := llc' }) := by
      intro cache'
      simp only [roundAfter, hrunsink, pure_bind, Bool.false_eq_true, ↓reduceIte]
    simp only [Matcher.scanLines]
    by_cases hp : p ≥ buf.size
    · simp only [hp, ↓reduceIte, hnone, stepRec, findRec]
    · have hstart : LineStart buf se.config.lineTerm.asByte p := by
        rcases hok with h | h
        · exact absurd h (by omega)
        · exact h
      simp only [hp, ↓reduceIte]
      rcases hf : Matcher.findCandidateLineWindow ma buf p cache with ⟨cache', e | _ | i | i⟩
      · simp only [roundAfter, stepRec, findRec, hp, ↓reduceIte, hf]
      · simp only [hnone, stepRec, findRec, hp, ↓reduceIte, hf]
      · obtain ⟨hloc, hae, hesz, hastart, hline, heok⟩ := locate_spec buf se.config.lineTerm.asByte i hsz hlt
        have hls := lineStartFrom_eq buf se.config.lineTerm.asByte p i hsz hlt hstart
        generalize lineStartFrom buf se.config.lineTerm.asByte 0 i = a at hloc hae hesz hastart hline heok hls
        generalize he : lineEndAt buf se.config.lineTerm.asByte a i = e at hloc hae hesz hline heok
        by_cases hasz : a = buf.size
        · have hasz' : (a == buf.size) = true := by simpa using hasz
          simp only [runStep, RunScan.setAtEnd, hls, hasz', ↓reduceIte, roundAfter, hrunsink, pure_bind, stepRec,
            findRec, hp, hf, hloc]
        · have hasz' : (a == buf.size) = false := by simpa using hasz
          obtain ⟨ln'', llc'', hct⟩ : ∃ x y, countTo buf se.config.lineTerm.asByte ln' llc' a = (x, y) :=
            ⟨_, _, rfl⟩
          obtain ⟨s'', hmat, hP''⟩ := hsink.matched s' (runMatch se buf abs a e ln'') hPs'
          have hline' := hline hasz
          have heok' : buf.size ≤ e ∨ LineStart buf se.config.lineTerm.asByte e := by
            rcases heok with h | h
            · left; omega
            · right; exact h
          have hrhs : stepRec (m := m) se ma buf se.config.lineTerm.asByte abs (L' + 1)
              ((if k == 0 then inner else buf.size) + 1) p cache s' (count + k) (if k == 0 then llv else p)
              (hs || k != 0) (hm || k != 0) ln' llc' =
              stepRec se ma buf se.config.lineTerm.asByte abs L' (buf.size + 1) e cache' s'' (count + k + 1) e true
                true ln'' llc'' := by
            simp only [stepRec, findRec, hp, ↓reduceIte, hf, hloc, hasz', Bool.false_eq_true, hct, hmat, pure_bind]
          rw [hrhs]
          by_cases hj : k = 0 ∨ a = p
          · obtain ⟨s0', hrun', hstep⟩ : ∃ s0', RunN m se buf se.config.lineTerm.asByte abs s0' ln0 llc0 sink e (k + 1)
                  ln'' llc'' s'' ∧
                runStep buf se.config.lineTerm.asByte ({ start := s0, «end» := p, lines := k, left := L' + 1 } : RunScan) i =
                  (({ start := s0', «end» := e, lines := k + 1, left := L' } : RunScan),
                    if L' + 1 > 1 then some e else none) := by
              by_cases hk : k = 0
              · subst hk
                obtain ⟨rfl, rfl, rfl, rfl⟩ := hrun.zero
                exact ⟨a, RunN.snoc RunN.nil hline' hct hmat, by simp [runStep, RunScan.first, hls, he, hasz']⟩
              · have hap : a = p := by
                  rcases hj with h | h
                  · exact absurd h hk
                  · exact h
                subst hap
                exact ⟨s0, RunN.snoc hrun hline' hct hmat, by simp [runStep, RunScan.extend, hls, he, hasz', hk]⟩
            dsimp only
            rw [hstep]
            cases L' with
            | zero =>
              have hrs := hrun'.runSink hsz hsink hPs hesz
              simp only [Nat.zero_add, gt_iff_lt, Nat.lt_irrefl, ↓reduceIte, roundAfter, hrs, pure_bind, stepRec,
                Bool.false_eq_true]
              simp [Nat.add_assoc]
            | succ L'' =>
              have hgt : L'' + 1 + 1 > 1 := by omega
              simp only [hgt, ↓reduceIte]
              rw [ih e cache' s0' (k + 1) (L'' + 1) s'' ln'' llc'' hrun' hP'' (by omega) (by omega) (by omega) heok'
                hesz]
              simp [Nat.add_assoc]
          · have hk : (k == 0) = false := by
              simp only [beq_eq_false_iff_ne, ne_eq]; exact fun h => hj (Or.inl h)
            have hap : (a == p) = false := by
              simp only [beq_eq_false_iff_ne, ne_eq]; exact fun h => hj (Or.inr h)
            have hmin : min (L' + 1) fuel = L' + 1 := by
              have : k ≠ 0 := fun h => hj (Or.inl h)
              omega
            simp only [runStep, RunScan.setNext, hls, he, hasz', hk, hap, Bool.false_eq_true, ↓reduceIte, roundAfter,
              hrunsink, pure_bind, hct, hmat, hmin, Nat.add_sub_cancel]
            exact hround _ _ _ _ _ _ _ _ _ _ _ (Or.inl (by omega)) hP'' heok'
      · obtain ⟨hloc, hae, hesz, hastart, hline, heok⟩ := locate_spec buf se.config.lineTerm.asByte i hsz hlt
        have hls := lineStartFrom_eq buf se.config.lineTerm.asByte p i hsz hlt hstart
        generalize lineStartFrom buf se.config.lineTerm.asByte 0 i = a at hloc hae hesz hastart hline heok hls
        generalize he : lineEndAt buf se.config.lineTerm.asByte a i = e at hloc hae hesz hline heok
        simp only [roundAfter, hrunsink, pure_bind, hls, he, Bool.false_eq_true, ↓reduceIte, hfuel']
        rcases hm' : Matcher.isMatch ma (Lines.withoutTerminator (buf.extract a e) se.config.lineTerm) cache' with
          ⟨cache'', err | b⟩
        · simp only [stepRec, findRec, hp, ↓reduceIte, hf, hloc, hm']
        · cases b
          · have hfr : findRec se ma buf se.config.lineTerm.asByte ((if k == 0 then inner else buf.size) + 1) p cache =
                findRec se ma buf se.config.lineTerm.asByte (if k == 0 then inner else buf.size) e cache'' := by
              simp only [findRec, hp, ↓reduceIte, hf, hloc, hm']
            rw [stepRec_congr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hfr]
            refine hround _ _ _ _ _ _ _ _ _ _ _ ?_ hPs' ?_
            · by_cases hk : k = 0
              · right; subst hk; exact ⟨by omega, rfl⟩
              · left; omega
            · rcases heok with h | h
              · left; omega
              · right; exact h
          · obtain ⟨ln'', llc'', hct⟩ : ∃ x y, countTo buf se.config.lineTerm.asByte ln' llc' a = (x, y) :=
              ⟨_, _, rfl⟩
            obtain ⟨s'', hmat, hP''⟩ := hsink.matched s' (runMatch se buf abs a e ln'') hPs'
            simp only [hct, hmat, pure_bind, stepRec, findRec, hp, ↓reduceIte, hf, hloc, hm', Nat.add_sub_cancel]
            refine hround _ _ _ _ _ _ _ _ _ _ _ (Or.inl (by omega)) hP'' ?_
            rcases heok with h | h
            · left; omega
            · right; exact h

/-- The round without `--invert-match` is the loop: `stepRec`, for a matcher whose scan is the default one. -/
theorem round_eq_stepRec (buf : ByteArray) (se : Searcher) (ma : M) (abs : Nat) (hsz : buf.size < USize.size)
    (hlt : se.config.lineTerm.asByte ≠ 0) (P : S → Prop) (hsink : Sink.TakesRuns S m se P)
    (hscan : ∀ (pos : Nat) (cache : Cache) (r : RunScan),
      Matcher.scanCandidateLines ma buf pos cache r (runStep buf se.config.lineTerm.asByte) =
        Matcher.scanLines (Matcher.findCandidateLineWindow ma buf) buf.size
          (runStep buf se.config.lineTerm.asByte) (buf.size + 1) pos cache r) :
    ∀ (fuel inner pos : Nat) (cache : Cache) (sink : S) (count llv : Nat) (hs hm : Bool) (ln : Option Nat)
      (llc : Nat), fuel ≤ buf.size + 1 → P sink → (buf.size ≤ pos ∨ LineStart buf se.config.lineTerm.asByte pos) →
      round (m := m) se ma buf se.config.lineTerm.asByte abs fuel inner pos cache sink count llv hs hm ln llc =
        stepRec se ma buf se.config.lineTerm.asByte abs fuel inner pos cache sink count llv hs hm ln llc := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | _ fuel ihf =>
    intro inner
    induction inner with
    | zero =>
      intro pos cache sink count llv hs hm ln llc hfu hP hok
      cases fuel with
      | zero => simp only [round_zero, stepRec]
      | succ fuel => simp only [round_succ_zero, stepRec, findRec]
    | succ inner ihi =>
      intro pos cache sink count llv hs hm ln llc hfu hP hok
      cases fuel with
      | zero => simp only [round_zero, stepRec]
      | succ fuel =>
        rw [round_succ_succ]
        by_cases hp : pos ≥ buf.size
        · simp only [hp, ↓reduceIte, stepRec, findRec]
        · simp only [hp, ↓reduceIte, hscan]
          have := scan_eq buf se ma _ abs hsz rfl hlt P hsink fuel inner sink count llv hs hm ln llc hP
            (fun f i pos cache sink count llv hs hm ln llc hfi hP' hok' => by
              rcases hfi with h | ⟨h1, h2⟩
              · exact ihf f h i pos cache sink count llv hs hm ln llc (by omega) hP' hok'
              · subst h1; subst h2
                exact ihi pos cache sink count llv hs hm ln llc hfu hP' hok')
            (buf.size + 1) pos cache pos 0 (fuel + 1) sink ln llc RunN.nil hP (by omega) (by omega) (by omega)
            hok (by omega)
          simpa using this

/-- `firstLine`'s answer, from `findRec`'s. -/
def lineOut : Except SinkError (Option Match × Cache) → Except String (Option (Nat × Nat) × Cache)
  | .error e => .error e
  | .ok (none, cache) => .ok (none, cache)
  | .ok (some l, cache) => .ok (some (l.start, l.end), cache)

/-- `firstLine` is `findRec`, from the start of a line and for a matcher whose scan is the default one. -/
theorem firstLine_eq (buf : ByteArray) (se : Searcher) (ma : M) (hsz : buf.size < USize.size)
    (hlt : se.config.lineTerm.asByte ≠ 0)
    (hscan : ∀ (pos : Nat) (cache : Cache) (r : RunScan),
      Matcher.scanCandidateLines ma buf pos cache r (runStep buf se.config.lineTerm.asByte) =
        Matcher.scanLines (Matcher.findCandidateLineWindow ma buf) buf.size
          (runStep buf se.config.lineTerm.asByte) (buf.size + 1) pos cache r) :
    ∀ (n pos : Nat) (cache : Cache), (buf.size ≤ pos ∨ LineStart buf se.config.lineTerm.asByte pos) →
      firstLine se ma buf se.config.lineTerm.asByte n pos cache =
        lineOut (findRec se ma buf se.config.lineTerm.asByte n pos cache) := by
  intro n
  induction n with
  | zero => intro pos cache _; simp only [firstLine, findRec, lineOut]
  | succ n ih =>
    intro pos cache hok
    by_cases hp : pos ≥ buf.size
    · simp only [firstLine, findRec, hp, ↓reduceIte, lineOut]
    · have hstart : LineStart buf se.config.lineTerm.asByte pos := by
        rcases hok with h | h
        · exact absurd h (by omega)
        · exact h
      simp only [firstLine, findRec, hp, ↓reduceIte, hscan, Matcher.scanLines]
      rcases hf : Matcher.findCandidateLineWindow ma buf pos cache with ⟨cache', e | _ | i | i⟩
      · simp only [lineOut]
      · simp [lineOut]
      · obtain ⟨hloc, hae, hesz, hastart, hline, heok⟩ := locate_spec buf se.config.lineTerm.asByte i hsz hlt
        have hls := lineStartFrom_eq buf se.config.lineTerm.asByte pos i hsz hlt hstart
        generalize lineStartFrom buf se.config.lineTerm.asByte 0 i = a at hloc hae hesz hastart hline heok hls
        generalize he : lineEndAt buf se.config.lineTerm.asByte a i = e at hloc hae hesz hline heok
        by_cases hasz : a = buf.size
        · simp [runStep, RunScan.setAtEnd, hls, hasz, hloc, lineOut]
        · simp [runStep, RunScan.first, hls, he, hasz, hloc, lineOut]
      · obtain ⟨hloc, hae, hesz, hastart, hline, heok⟩ := locate_spec buf se.config.lineTerm.asByte i hsz hlt
        have hls := lineStartFrom_eq buf se.config.lineTerm.asByte pos i hsz hlt hstart
        generalize lineStartFrom buf se.config.lineTerm.asByte 0 i = a at hloc hae hesz hastart hline heok hls
        generalize he : lineEndAt buf se.config.lineTerm.asByte a i = e at hloc hae hesz hline heok
        simp only [hls, he, hloc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        rcases hm' : Matcher.isMatch ma (Lines.withoutTerminator (buf.extract a e) se.config.lineTerm) cache' with
          ⟨cache'', err | b⟩
        · simp only [lineOut]
        · cases b
          · simp only []
            exact ih e cache'' (by rcases heok with h | h; left; omega; right; exact h)
          · simp only [lineOut]

/-- On a sink that takes runs, `Sink.matchedRunLines` goes on to the end of its range. -/
theorem matchedRunLines_pure (buf : ByteArray) (se : Searcher) (abs p0 e : Nat) (hsz : buf.size < USize.size)
    (he : e ≤ buf.size) (P : S → Prop) (hsink : Sink.TakesRuns S m se P) :
    ∀ (k p : Nat) (s : S), P s → p0 ≤ p → p ≤ e → e < p + k →
      ∃ s', P s' ∧ Sink.matchedRunLines (m := m) Sink.matched se (runMatch se buf abs p0 e) k p none s =
        pure (.ok (true, e, s')) := by
  intro k
  induction k with
  | zero => intro p s _ _ h1 h2; omega
  | succ k ih =>
    intro p s hP h0 hpe hk
    by_cases hpe' : p < e
    · obtain ⟨h1, h2, _⟩ := linesIn_step buf se.config.lineTerm.asByte p e hsz hpe' he
      obtain ⟨s1, hm1, hP1⟩ :=
        hsink.matched s (runMatch se buf abs p (lineEndIn buf se.config.lineTerm.asByte p e)) hP
      obtain ⟨s', hP', hr⟩ := ih (lineEndIn buf se.config.lineTerm.asByte p e) s1 hP1 (by omega) h2 (by omega)
      exact ⟨s', hP', by rw [matchedRunLines_step se buf abs p0 e k p s s1 h0 hpe' hm1, hr]⟩
    · have hpe2 : p = e := by omega
      subst hpe2
      exact ⟨s, hP, by simp [Sink.matchedRunLines, runMatch]⟩

/-- A run inside the buffer, on a sink that takes runs: the sink goes on, to the run's end. -/
theorem matchedRun_pure (buf : ByteArray) (se : Searcher) (abs p e : Nat) (hsz : buf.size < USize.size)
    (hpe : p ≤ e) (he : e ≤ buf.size) (P : S → Prop) (hsink : Sink.TakesRuns S m se P) (s : S) (hP : P s) :
    ∃ s', P s' ∧
      (Sink.matchedRun s se (runMatch se buf abs p e) : m (Except SinkError (Bool × Nat × S))) =
        pure (.ok (true, e, s')) ∧
      Sink.matchedRunLines (m := m) Sink.matched se (runMatch se buf abs p e) (e - p + 1) p none s =
        pure (.ok (true, e, s')) := by
  obtain ⟨s', hP', hr⟩ :=
    matchedRunLines_pure buf se abs p e hsz he P hsink (e - p + 1) p s hP (Nat.le_refl _) hpe (by omega)
  refine ⟨s', hP', ?_, hr⟩
  rw [hsink.matchedRun s (runMatch se buf abs p e) hP hpe he hsz]
  exact hr

/-- What follows a run: the sink it leaves, or its error. -/
def runKont {γ : Type} (k : S → m (Except SinkError (γ × Core M Cache S))) :
    Except SinkError (Bool × Nat × S) → m (Except SinkError (γ × Core M Cache S))
  | .ok (_, _, s') => k s'
  | .error e => pure (.error e)

/-- A loop over the lines of `[p, e)` whose body, in the round's shape, counts the line and hands it to a sink
that takes runs: the sink's calls are `Sink.matchedRunLines`'s, and the count grows by `linesIn`. -/
theorem forIn_matches_apply {β γ : Type} (buf : ByteArray) (se : Searcher) (ma : M) (cache : Cache)
    (pos abs : Nat) (bbo : Option Nat) (llc : Nat) (hm : Bool) (p0 e : Nat)
    (hsz : buf.size < USize.size) (he : e ≤ buf.size) (P : S → Prop) (hsink : Sink.TakesRuns S m se P)
    (f : Match → β → CoreM M Cache S m (ForInStep β)) (init : β)
    (hf : ∀ (p le : Nat) (s s' : S) (count llv : Nat) (hs : Bool) (g : ForInStep β → CoreM M Cache S m γ),
      p < le →
      (Sink.matched s se (runMatch se buf abs p le) : m (Except SinkError (Bool × S))) = pure (.ok (true, s')) →
      (f (Match.new p le) init >>= g) (Core.mk se ma cache s false pos abs bbo none llc llv 0 hs hm count) =
        g (.yield init) (Core.mk se ma cache s' false pos abs bbo none llc le 0 true hm (count + 1)))
    (g : β → CoreM M Cache S m γ) (k p : Nat) (s : S) (count llv : Nat) (hs : Bool) (hP : P s) (h0 : p0 ≤ p)
    (hpe : p ≤ e) (hk : e < p + k) :
    (forIn (LineStep.matches (LineStep.new se.config.lineTerm.asByte p e) buf) init f >>= g)
        (Core.mk se ma cache s false pos abs bbo none llc llv 0 hs hm count) =
      bind (m := m) (Sink.matchedRunLines Sink.matched se (runMatch se buf abs p0 e) k p none s)
        (runKont fun s' => g init (Core.mk se ma cache s' false pos abs bbo none llc (if p < e then e else llv) 0
          (hs || decide (p < e)) hm (count + linesIn buf se.config.lineTerm.asByte p e))) := by
  delta LineStep.instForInMatchesMatchOfMonad
  simp only [LineStep.matches, LineStep.new, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    bind_assoc]
  obtain ⟨l, hl, hn⟩ : ∃ l, List.range' 0 ((buf.size + 1 - 0 + 1 - 1) / 1) = l ∧ e < p + l.length :=
    ⟨_, rfl, by simp; omega⟩
  rw [hl]
  clear hl
  induction l generalizing k p s count llv hs with
  | nil => simp only [List.length_nil] at hn; omega
  | cons x xs ih =>
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    by_cases hpe' : p < e
    · obtain ⟨h1, h2, h3⟩ := linesIn_step buf se.config.lineTerm.asByte p e hsz hpe' he
      obtain ⟨s1, hm1, hP1⟩ :=
        hsink.matched s (runMatch se buf abs p (lineEndIn buf se.config.lineTerm.asByte p e)) hP
      have e1 : count + 1 + linesIn buf se.config.lineTerm.asByte (lineEndIn buf se.config.lineTerm.asByte p e) e =
          count + linesIn buf se.config.lineTerm.asByte p e := by omega
      have e2 : (if lineEndIn buf se.config.lineTerm.asByte p e < e then e
          else lineEndIn buf se.config.lineTerm.asByte p e) = e := by split <;> omega
      simp only [List.forIn_cons, nextMatch_of_lt buf _ p e hpe', bind_assoc, hf _ _ _ _ _ _ _ _ h1 hm1, pure_bind]
      rw [ih k' (lineEndIn buf se.config.lineTerm.asByte p e) s1 (count + 1)
        (lineEndIn buf se.config.lineTerm.asByte p e) true hP1 (by omega) h2 (by omega)
        (by simp only [List.length_cons] at hn; omega),
        matchedRunLines_step se buf abs p0 e k' p s s1 h0 hpe' hm1]
      simp only [e1, e2, hpe', ↓reduceIte, decide_true, Bool.true_or, Bool.or_true]
    · have hpe2 : p = e := by omega
      subst hpe2
      have hr : Sink.matchedRunLines (m := m) Sink.matched se (runMatch se buf abs p0 p) (k' + 1) p none s =
          pure (.ok (true, p, s)) := by simp [Sink.matchedRunLines, runMatch]
      simp only [List.forIn_cons, nextMatch_of_ge buf _ p p hsz (Nat.le_refl _), pure_bind,
        linesIn_self buf _ p hsz he, hr, runKont]
      simp

/-- What follows `runByLine`: the sink, line number and last line counted it leaves, or its error. -/
def runKontN {γ : Type} (k : S → Option Nat → Nat → m (Except SinkError (γ × Core M Cache S))) :
    Except SinkError (Bool × Nat × S × Option Nat × Nat) → m (Except SinkError (γ × Core M Cache S))
  | .ok (_, _, s', ln', llc') => k s' ln' llc'
  | .error e => pure (.error e)

/-- A loop over the lines of `[p, e)` whose body, in the round's shape, counts the line and hands it, numbered as
`countLines` numbers it, to a sink that takes runs: the sink's calls are `runByLine`'s, and the count grows by
`linesIn`. -/
theorem forIn_matches_apply_ln {β γ : Type} (buf : ByteArray) (se : Searcher) (ma : M) (cache : Cache)
    (pos abs : Nat) (bbo : Option Nat) (hm : Bool) (e : Nat)
    (hsz : buf.size < USize.size) (he : e ≤ buf.size) (P : S → Prop) (hsink : Sink.TakesRuns S m se P)
    (f : Match → β → CoreM M Cache S m (ForInStep β)) (init : β)
    (hf : ∀ (p le : Nat) (s s' : S) (count llv : Nat) (hs : Bool) (ln : Option Nat) (llc : Nat)
      (g : ForInStep β → CoreM M Cache S m γ), p < le →
      (Sink.matched s se (runMatch se buf abs p le (countTo buf se.config.lineTerm.asByte ln llc p).1) :
        m (Except SinkError (Bool × S))) = pure (.ok (true, s')) →
      (f (Match.new p le) init >>= g) (Core.mk se ma cache s false pos abs bbo ln llc llv 0 hs hm count) =
        g (.yield init) (Core.mk se ma cache s' false pos abs bbo (countTo buf se.config.lineTerm.asByte ln llc p).1
          (countTo buf se.config.lineTerm.asByte ln llc p).2 le 0 true hm (count + 1)))
    (g : β → CoreM M Cache S m γ) (k p : Nat) (s : S) (count llv : Nat) (hs : Bool) (ln : Option Nat) (llc : Nat)
    (hP : P s) (hpe : p ≤ e) (hk : e < p + k) :
    (forIn (LineStep.matches (LineStep.new se.config.lineTerm.asByte p e) buf) init f >>= g)
        (Core.mk se ma cache s false pos abs bbo ln llc llv 0 hs hm count) =
      bind (m := m) (runByLine se buf se.config.lineTerm.asByte abs e k p ln llc s)
        (runKontN fun s' ln' llc' => g init (Core.mk se ma cache s' false pos abs bbo ln' llc'
          (if p < e then e else llv) 0 (hs || decide (p < e)) hm (count + linesIn buf se.config.lineTerm.asByte p e))) := by
  delta LineStep.instForInMatchesMatchOfMonad
  simp only [LineStep.matches, LineStep.new, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    bind_assoc]
  obtain ⟨l, hl, hn⟩ : ∃ l, List.range' 0 ((buf.size + 1 - 0 + 1 - 1) / 1) = l ∧ e < p + l.length :=
    ⟨_, rfl, by simp; omega⟩
  rw [hl]
  clear hl
  induction l generalizing k p s count llv hs ln llc with
  | nil => simp only [List.length_nil] at hn; omega
  | cons x xs ih =>
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    by_cases hpe' : p < e
    · obtain ⟨h1, h2, h3⟩ := linesIn_step buf se.config.lineTerm.asByte p e hsz hpe' he
      obtain ⟨s1, hm1, hP1⟩ := hsink.matched s (runMatch se buf abs p (lineEndIn buf se.config.lineTerm.asByte p e)
        (countTo buf se.config.lineTerm.asByte ln llc p).1) hP
      have e1 : count + 1 + linesIn buf se.config.lineTerm.asByte (lineEndIn buf se.config.lineTerm.asByte p e) e =
          count + linesIn buf se.config.lineTerm.asByte p e := by omega
      have e2 : (if lineEndIn buf se.config.lineTerm.asByte p e < e then e
          else lineEndIn buf se.config.lineTerm.asByte p e) = e := by split <;> omega
      simp only [List.forIn_cons, nextMatch_of_lt buf _ p e hpe', bind_assoc, hf _ _ _ _ _ _ _ _ _ _ h1 hm1,
        pure_bind]
      rw [ih k' (lineEndIn buf se.config.lineTerm.asByte p e) s1 (count + 1)
        (lineEndIn buf se.config.lineTerm.asByte p e) true _ _ hP1 h2 (by omega)
        (by simp only [List.length_cons] at hn; omega),
        runByLine_step se buf _ abs e k' p ln llc s s1 hpe' hm1]
      simp only [e1, e2, hpe', ↓reduceIte, decide_true, Bool.true_or, Bool.or_true]
    · have hpe2 : p = e := by omega
      subst hpe2
      simp only [List.forIn_cons, nextMatch_of_ge buf _ p p hsz (Nat.le_refl _), pure_bind,
        linesIn_self buf _ p hsz he, runByLine_done se buf _ abs p (k' + 1) p ln llc s (Nat.le_refl _), runKontN]
      simp

theorem locate_ok (buf : ByteArray) (lt : UInt8) (i : Nat) (hsz : buf.size < USize.size) (hlt : lt ≠ 0) :
    (Lines.locate buf lt (Match.zero i)).start ≤ (Lines.locate buf lt (Match.zero i)).end ∧
      (Lines.locate buf lt (Match.zero i)).end ≤ buf.size ∧
      (buf.size ≤ (Lines.locate buf lt (Match.zero i)).end ∨
        LineStart buf lt (Lines.locate buf lt (Match.zero i)).end) := by
  obtain ⟨hloc, hae, hesz, _, _, heok⟩ := locate_spec buf lt i hsz hlt
  rw [hloc]
  refine ⟨hae, hesz, ?_⟩
  rcases heok with h | h
  · left; exact Nat.le_of_eq h.symm
  · right; exact h

/-- The line `findRec` finds lies in the buffer, and the search may go on from its end. -/
theorem findRec_spec (buf : ByteArray) (se : Searcher) (ma : M) (lt : UInt8) (hsz : buf.size < USize.size)
    (hlt : lt ≠ 0) : ∀ (n pos : Nat) (cache : Cache) (l : Match) (cache' : Cache),
    findRec se ma buf lt n pos cache = .ok (some l, cache') →
      l.start ≤ l.end ∧ l.end ≤ buf.size ∧ (buf.size ≤ l.end ∨ LineStart buf lt l.end) := by
  intro n
  induction n with
  | zero => intro pos cache l cache' h; simp [findRec] at h
  | succ n ih =>
    intro pos cache l cache' h
    simp only [findRec] at h
    split at h
    · simp at h
    · split at h
      · simp at h
      · simp at h
      · split at h
        · simp at h
        · simp only [Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
          rw [← h.1]
          exact locate_ok buf lt _ hsz hlt
      · split at h
        · simp at h
        · simp only [Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
          rw [← h.1]
          exact locate_ok buf lt _ hsz hlt
        · exact ih _ _ _ _ h

theorem isEmpty_new_of_le (p e : Nat) (h : e ≤ p) : (Match.new p e).isEmpty = true := by
  unfold Match.new
  split
  · have hpe : p = e := by omega
    subst hpe
    simp [Match.isEmpty, Match.len]
  · rfl

/-- What `matchByLineFastInvert` does with the lines before `e`, the search going on from `next`. -/
def invRun {β : Type} (f : Bool → CoreM M Cache S m β) (se : Searcher) (ma : M) (buf : ByteArray) (abs : Nat)
    (bbo : Option Nat) (pos : Nat) (sink : S) (count llv : Nat) (hs hm : Bool) (ln : Option Nat) (llc : Nat)
    (cache : Cache) (e next : Nat) : m (Except SinkError (β × Core M Cache S)) :=
  if e ≤ pos then f true (Core.mk se ma cache sink false next abs bbo ln llc llv 0 hs hm count)
  else bind (m := m) (runByLine se buf se.config.lineTerm.asByte abs e (e - pos + 1) pos ln llc sink)
    (runKontN fun s' ln' llc' => f true (Core.mk se ma cache s' false next abs bbo ln' llc' e 0 true true
      (count + linesIn buf se.config.lineTerm.asByte pos e)))

/-- What `matchByLineFastInvert` does, from `findRec`'s result. -/
def invOut {β : Type} (f : Bool → CoreM M Cache S m β) (se : Searcher) (ma : M) (buf : ByteArray) (abs : Nat)
    (bbo : Option Nat) (pos : Nat) (sink : S) (count llv : Nat) (hs hm : Bool) (ln : Option Nat) (llc : Nat) :
    Except SinkError (Option Match × Cache) → m (Except SinkError (β × Core M Cache S))
  | .error err => pure (.error err)
  | .ok (none, cache) => invRun f se ma buf abs bbo pos sink count llv hs hm ln llc cache buf.size buf.size
  | .ok (some l, cache) => invRun f se ma buf abs bbo pos sink count llv hs hm ln llc cache l.start l.end

/-- `matchByLineFastInvert` after its search: the lines of `invertMatch` go to the sink. -/
def invTail (buf : ByteArray) (invertMatch : Match) : CoreM M Cache S m Bool := do
  if invertMatch.isEmpty then return true
  modify ({ · with hasMatched := true })
  if !(← afterContextByLine buf invertMatch.start) then return false
  if !(← beforeContextByLine buf invertMatch.start) then return false
  let stepper :=
    LineStep.new (← get).config.lineTerm.asByte invertMatch.start invertMatch.end
  for line in stepper.matches buf do
    incrementCount
    if !(← sinkMatched buf line) then return false
    if (← get).hasExceededMatchLimit then return false
  return true

theorem matchByLineFastInvert_eq (buf : ByteArray) :
    matchByLineFastInvert (M := M) (Cache := Cache) (S := S) (m := m) buf = (do
      let pos := (← get).pos
      let invertMatch ← match ← findByLineFast buf with
        | none => do setPos buf.size; pure (Match.new pos buf.size)
        | some line => do setPos line.end; pure (Match.new pos line.start)
      invTail buf invertMatch) := rfl

theorem invTail_apply {β : Type} (buf : ByteArray) (se : Searcher) (ma : M) (abs : Nat)
    (bbo : Option Nat) (hsz : buf.size < USize.size)
    (P : S → Prop) (hsink : Sink.TakesRuns S m se P)
    (hb : se.config.beforeContext = 0) (ha : se.config.afterContext = 0) (hmax : se.config.maxMatches = none)
    (f : Bool → CoreM M Cache S m β) (pos : Nat) (cache : Cache) (sink : S) (count llv : Nat) (hs hm : Bool)
    (ln : Option Nat) (llc : Nat) (hP : P sink) (E next : Nat) (hE : E ≤ buf.size) :
    (invTail buf (Match.new pos E) >>= f) (Core.mk se ma cache sink false next abs bbo ln llc llv 0 hs hm count) =
      invRun f se ma buf abs bbo pos sink count llv hs hm ln llc cache E next := by
  unfold invTail invRun
  by_cases hEp : E ≤ pos
  · simp only [isEmpty_new_of_le pos E hEp, ↓reduceIte, hEp, pure_bind]
  · have hnew : Match.new pos E = ⟨pos, E⟩ := by
      simp only [Match.new, ite_eq_left_iff]; omega
    have hne : (⟨pos, E⟩ : Match).isEmpty = false := by
      simp only [Match.isEmpty, Match.len, beq_eq_false_iff_ne, ne_eq]; omega
    have hpE : pos < E := by omega
    simp only [hnew, hne, Bool.false_eq_true, hEp, ↓reduceIte, bind_assoc, modify_bind_apply,
      afterContextByLine_bind_apply, Bool.not_true, beforeContextByLine_bind_apply, hb, get_bind_apply, config]
    rw [forIn_matches_apply_ln buf se ma cache next abs bbo true E hsz hE P hsink _ _ ?_ _ (E - pos + 1) pos sink
      count llv hs ln llc hP (by omega) (by omega)]
    · simp only [pure_bind, hpE, ↓reduceIte, decide_true, Bool.or_true]
    · intro p le s s' count llv hs ln llc g hple hmat
      have hnew' : Match.new p le = ⟨p, le⟩ := by
        simp only [Match.new, ite_eq_left_iff]; omega
      simp only [hnew', bind_assoc, incrementCount, modify_bind_apply,
        sinkMatched_bind_apply_ln buf ⟨p, le⟩ _ hb ha s' hmat, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        get_bind_apply, hasExceededMatchLimit, config, hmax, Option.any_none, pure_bind]

/-- `matchByLineFastInvert` in the round's shape, on a sink that takes runs. -/
theorem matchByLineFastInvert_apply {β : Type} (buf : ByteArray) (se : Searcher) (ma : M) (abs : Nat)
    (bbo : Option Nat) (hsz : buf.size < USize.size) (hlt : se.config.lineTerm.asByte ≠ 0)
    (P : S → Prop) (hsink : Sink.TakesRuns S m se P)
    (hb : se.config.beforeContext = 0) (ha : se.config.afterContext = 0) (hmax : se.config.maxMatches = none)
    (f : Bool → CoreM M Cache S m β) (pos : Nat) (cache : Cache) (sink : S) (count llv : Nat) (hs hm : Bool)
    (ln : Option Nat) (llc : Nat) (hP : P sink) :
    (matchByLineFastInvert buf >>= f) (Core.mk se ma cache sink false pos abs bbo ln llc llv 0 hs hm count) =
      invOut f se ma buf abs bbo pos sink count llv hs hm ln llc
        (findRec se ma buf se.config.lineTerm.asByte (buf.size + 1) pos cache) := by
  rw [matchByLineFastInvert_eq]
  simp only [bind_assoc, get_bind_apply]
  rw [bind_apply, findByLineFast_apply buf _ hmax]
  rcases hfr : findRec se ma buf se.config.lineTerm.asByte (buf.size + 1) pos cache with err | ⟨_ | l, cache'⟩
  · simp only [findOut, pure_bind, kont, invOut]
  · simp only [findOut, pure_bind, kont, invOut, bind_assoc, setPos, modify_bind_apply]
    exact invTail_apply buf se ma abs bbo hsz P hsink hb ha hmax f pos cache' sink count llv hs hm ln llc hP buf.size
      buf.size (Nat.le_refl _)
  · have hl := findRec_spec buf se ma _ hsz hlt _ _ _ _ _ hfr
    simp only [findOut, pure_bind, kont, invOut, bind_assoc, setPos, modify_bind_apply]
    exact invTail_apply buf se ma abs bbo hsz P hsink hb ha hmax f pos cache' sink count llv hs hm ln llc hP l.start
      l.end (by omega)

/-- The loop with `--invert-match`, in the round's shape and on a sink that takes runs, is `roundInvert`, for a
matcher whose scan is the default one. -/
theorem loop_eq_roundInvert (buf : ByteArray) (se : Searcher) (ma : M) (abs : Nat) (bbo : Option Nat)
    (hsz : buf.size < USize.size) (hlt : se.config.lineTerm.asByte ≠ 0)
    (P : S → Prop) (hsink : Sink.TakesRuns S m se P)
    (hscan : ∀ (pos : Nat) (cache : Cache) (r : RunScan),
      Matcher.scanCandidateLines ma buf pos cache r (runStep buf se.config.lineTerm.asByte) =
        Matcher.scanLines (Matcher.findCandidateLineWindow ma buf) buf.size
          (runStep buf se.config.lineTerm.asByte) (buf.size + 1) pos cache r)
    (hb : se.config.beforeContext = 0) (ha : se.config.afterContext = 0) (hmax : se.config.maxMatches = none)
    (hstop : se.config.stopOnNonmatch = false) (hinv : se.config.invertMatch = true)
    (n : Nat) (hn : n = buf.size + 1)
    (pos : Nat) (cache : Cache) (sink : S) (count llv : Nat) (hs hm : Bool) (ln : Option Nat) (llc : Nat)
    (hP : P sink) (hok : buf.size ≤ pos ∨ LineStart buf se.config.lineTerm.asByte pos) :
    matchByLineFastLoop (m := m) buf (Core.mk se ma cache sink false pos abs bbo ln llc llv 0 hs hm count) =
      bind (m := m)
        (roundInvert se ma buf se.config.lineTerm.asByte abs n pos cache sink count llv hs hm ln llc)
        (finishRound se ma abs bbo) := by
  unfold matchByLineFastLoop
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  obtain ⟨l, hl, hlen⟩ : ∃ l, List.range' 0 ((buf.size + 1 - 0 + 1 - 1) / 1) = l ∧ n = l.length :=
    ⟨_, rfl, by simp [hn]⟩
  rw [hl, hlen]
  clear hl hlen hn
  induction l generalizing pos cache sink count llv hs hm ln llc with
  | nil =>
    simp only [List.forIn_nil, pure_bind, List.length_nil, roundInvert, finishRound,
      afterContextByLine_bind_apply, Bool.not_true, Bool.false_eq_true, ↓reduceIte, get_bind_apply,
      hasExceededMatchLimit, config, hmax, Option.any_none, Bool.false_and, setPos, modify_bind_apply, pure_apply]
  | cons x xs ih =>
    simp only [config] at ih
    simp only [List.forIn_cons, List.length_cons, bind_assoc, get_bind_apply]
    by_cases hp : pos ≥ buf.size
    · simp only [hp, ↓reduceIte, pure_bind, roundInvert, finishRound,
        afterContextByLine_bind_apply, Bool.not_true, Bool.false_eq_true, get_bind_apply,
        hasExceededMatchLimit, config, hmax, Option.any_none, Bool.false_and, setPos, modify_bind_apply, pure_apply]
    · simp only [hp, ↓reduceIte, config, hstop, Bool.false_and, Bool.false_eq_true, hinv, bind_assoc]
      rw [matchByLineFastInvert_apply buf se ma abs bbo hsz hlt P hsink hb ha hmax _ pos cache sink count llv hs
        hm ln llc hP]
      simp only [roundInvert, hp, ↓reduceIte, firstLine_eq buf se ma hsz hlt hscan (buf.size + 1) pos cache hok]
      rcases hfr : findRec se ma buf se.config.lineTerm.asByte (buf.size + 1) pos cache with err | ⟨_ | line, cache'⟩
      · simp only [invOut, lineOut, pure_bind, finishRound]
      · have hnle : ¬ buf.size ≤ pos := by omega
        have hsr := sinkRun_eq buf se abs pos buf.size hsz (by omega) (Nat.le_refl _) P hsink ln llc sink hP
        obtain ⟨s', ln', llc', hP', hrb⟩ :=
          runByLine_pure buf se abs buf.size hsz (Nat.le_refl _) P hsink (buf.size - pos + 1) pos ln llc sink hP
            (by omega) (by omega)
        simp only [invOut, invRun, lineOut, hnle, ↓reduceIte, hsr, hrb, pure_bind, runKontN, Bool.not_true,
          Bool.false_eq_true]
        exact ih _ _ _ _ _ _ _ _ _ hP' (Or.inl (Nat.le_refl _))
      · obtain ⟨h1, h2, h3⟩ := findRec_spec buf se ma _ hsz hlt _ _ _ _ _ hfr
        by_cases hle : line.start ≤ pos
        · simp only [invOut, invRun, lineOut, hle, ↓reduceIte, pure_bind, Bool.not_true, Bool.false_eq_true]
          exact ih _ _ _ _ _ _ _ _ _ hP h3
        · have hsr := sinkRun_eq buf se abs pos line.start hsz (by omega) (by omega) P hsink ln llc sink hP
          obtain ⟨s', ln', llc', hP', hrb⟩ :=
            runByLine_pure buf se abs line.start hsz (by omega) P hsink (line.start - pos + 1) pos ln llc sink hP
              (by omega) (by omega)
          simp only [invOut, invRun, lineOut, hle, ↓reduceIte, hsr, hrb, pure_bind, runKontN, Bool.not_true,
            Bool.false_eq_true]
          exact ih _ _ _ _ _ _ _ _ _ hP' h3

theorem modifyGet_bind_apply {α β : Type} (g : Core M Cache S → α × Core M Cache S)
    (f : α → CoreM M Cache S m β) (c : Core M Cache S) : (modifyGet g >>= f) c = f (g c).1 (g c).2 := by
  rw [bind_apply]
  exact pure_bind (m := m) _ _

private theorem of_ite_eq_some {α : Type} {c : Prop} [Decidable c] {a b : α}
    (h : (if c then some a else none) = some b) : c ∧ a = b := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h
    exact ⟨hc, Option.some.inj h⟩
  · simp only [hc, ↓reduceIte] at h
    cases h

end Core

/-- The batched round is the loop: on a buffer whose size fits a `USize`, for a matcher whose
`scanCandidateLines` is the default body on the round's `step` and a sink that takes runs (`P` holds of
the core's sink when its `mayQuit` answers `false`), `matchByLineFast` is `matchByLineFastLoop`. -/
theorem Core.matchByLineFast_eq {M Caps MErr Cache S : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    [Matcher M Caps MErr Cache] [ToString MErr] [Sink S m] (buf : ByteArray) (c : Core M Cache S)
    (hsz : buf.size < USize.size)
    (hscan : ∀ (pos : Nat) (cache : Cache) (r : Core.RunScan),
      Matcher.scanCandidateLines c.matcher buf pos cache r (Core.runStep buf c.searcher.config.lineTerm.asByte) =
        Matcher.scanLines (Matcher.findCandidateLineWindow c.matcher buf) buf.size
          (Core.runStep buf c.searcher.config.lineTerm.asByte) (buf.size + 1) pos cache r)
    (P : S → Prop) (hsink : Sink.TakesRuns S m c.searcher P)
    (hP : Sink.mayQuit (m := m) c.sink c.searcher = false → P c.sink) :
    Core.matchByLineFast (m := m) buf c = Core.matchByLineFastLoop buf c := by
  unfold Core.matchByLineFast
  rw [Core.modifyGet_bind_apply]
  dsimp only
  rcases hk : Core.roundKind (m := m) c buf with _ | b
  · rfl
  · obtain ⟨se, ma, cache, sink, binary, pos, abs, bbo, ln, llc, llv, acl, hs, hm, count⟩ := c
    dsimp only at hscan hsink hP
    obtain ⟨hc, hinv⟩ := Core.of_ite_eq_some hk
    simp only [Core.config, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, bne_iff_ne, ne_eq,
      Option.isNone_iff_eq_none, Bool.or_eq_true, decide_eq_true_eq] at hc hinv
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hmc, hmax⟩, hstop⟩, hbin⟩, _⟩, hacl⟩, hlt⟩, hmq⟩, hpos⟩ := hc
    subst hbin hacl
    have hb : se.config.beforeContext = 0 := by
      simp only [Config.maxContext] at hmc; omega
    have ha : se.config.afterContext = 0 := by
      simp only [Config.maxContext] at hmc; omega
    have hPs : P sink := hP hmq
    have hok : buf.size ≤ pos ∨ Core.LineStart buf se.config.lineTerm.asByte pos := by
      rcases hpos with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h.2)
    cases b
    · refine Eq.trans (?_ : _ = bind (m := m)
        (Core.round se ma buf se.config.lineTerm.asByte abs (buf.size + 1) (buf.size + 1) pos cache sink count llv
          hs hm ln llc) (Core.finishRound se ma abs bbo)) ?_
      · show bind (m := m) _ _ = bind (m := m) _ _
        congr 1
      · rw [Core.round_eq_stepRec buf se ma abs hsz hlt P hsink hscan _ _ _ _ _ _ _ _ _ _ _ (Nat.le_refl _) hPs
          hok]
        exact (Core.loop_eq_stepRec buf se ma abs bbo P hsink hb ha hmax hstop hinv (buf.size + 1) rfl pos
          cache sink count llv hs hm ln llc hPs).symm
    · refine Eq.trans (?_ : _ = bind (m := m)
        (Core.roundInvert se ma buf se.config.lineTerm.asByte abs (buf.size + 1) pos cache sink count llv hs hm
          ln llc) (Core.finishRound se ma abs bbo)) ?_
      · show bind (m := m) _ _ = bind (m := m) _ _
        congr 1
      · exact (Core.loop_eq_roundInvert buf se ma abs bbo hsz hlt P hsink hscan hb ha hmax hstop hinv
          (buf.size + 1) rfl pos cache sink count llv hs hm ln llc hPs hok).symm

/-- info: 'Leangrep.Searcher.Core.matchByLineFast_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Core.matchByLineFast_eq

/-- `Core.matchByLineFast_eq` for `IO`, the monad the search worker's sinks run in. -/
theorem Core.matchByLineFast_eq_io {M Caps MErr Cache S : Type}
    [Matcher M Caps MErr Cache] [ToString MErr] [Sink S IO] (buf : ByteArray) (c : Core M Cache S)
    (hsz : buf.size < USize.size)
    (hscan : ∀ (pos : Nat) (cache : Cache) (r : Core.RunScan),
      Matcher.scanCandidateLines c.matcher buf pos cache r (Core.runStep buf c.searcher.config.lineTerm.asByte) =
        Matcher.scanLines (Matcher.findCandidateLineWindow c.matcher buf) buf.size
          (Core.runStep buf c.searcher.config.lineTerm.asByte) (buf.size + 1) pos cache r)
    (P : S → Prop) (hsink : Sink.TakesRuns S IO c.searcher P)
    (hP : Sink.mayQuit (m := IO) c.sink c.searcher = false → P c.sink) :
    Core.matchByLineFast (m := IO) buf c = Core.matchByLineFastLoop buf c :=
  Core.matchByLineFast_eq buf c hsz hscan P hsink hP

/-- info: 'Leangrep.Searcher.Core.matchByLineFast_eq_io' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Core.matchByLineFast_eq_io

end Leangrep.Searcher
