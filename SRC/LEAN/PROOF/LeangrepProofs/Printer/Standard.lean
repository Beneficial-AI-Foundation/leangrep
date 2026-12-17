import CODE.Leangrep.Printer.Standard
import PROOF.LeangrepProofs.Searcher.Sink
import PROOF.LeangrepProofs.Printer.Summary

/-!
# Proofs about `Leangrep/Printer/Standard.lean` (PLAN.md Phase 21, step 4: P21.13, P21.14)

A plain standard sink (`StandardSink.plainRun`: no colour, no replacement, no stats, no byte
offset, no column limit, no trimming, no match granularity, not multi-line) writes one matched line
as fixed bytes (`StandardSink.plainBytes`: the search prelude on the first write, the path and line
number prelude, the line with its terminator) and only goes on.

A plain sink's `matchedRun`, which writes a run at once (`StandardSink.writeRun`), is the default:
the run's lines one by one through `matched` (`StandardSink.matchedRun_eq`). `writeRun` prints each
line as `StandardSink.runLines` does (`StandardSink.writeRun_eq`), `runLines` prints each line as
`matched` does (`runLines_succ_plain`, `StandardSink.matchedRunLines_plain`), and the one-copy branch
of `writeRun` is `runLines` with nothing before a line (`runLines_fast`).

Main theorems: `StandardSink.matched_plain`, `StandardSink.matchedRun_eq`, `StandardSink.takesRuns`.
-/

namespace Leangrep.Printer

open Leangrep.Searcher

theorem except_ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) : (Except.ok a >>= f) = f a := rfl

theorem except_pure_bind {ε α β : Type} (a : α) (f : α → Except ε β) : (Except.pure a >>= f) = f a := rfl

/-- Two writes are one write of both. -/
theorem CounterWriter.write_write (w : CounterWriter) (a b : ByteArray) :
    (w.write a).write b = w.write (a ++ b) := by
  obtain ⟨⟨bytes, ansi⟩, count, prior⟩ := w
  simp only [CounterWriter.write, Termcolor.WriteColor.write, ByteArray.append_assoc, ByteArray.size_append, Nat.add_assoc]

theorem CounterWriter.write_empty (w : CounterWriter) : w.write .empty = w := by
  obtain ⟨⟨bytes, ansi⟩, count, prior⟩ := w
  simp only [CounterWriter.write, Termcolor.WriteColor.write, ByteArray.append_empty, ByteArray.size_empty, Nat.add_zero]

theorem CounterWriter.write_ansi (w : CounterWriter) (a : ByteArray) : (w.write a).wtr.ansi = w.wtr.ansi := rfl

theorem CounterWriter.write_count (w : CounterWriter) (a : ByteArray) : (w.write a).count = w.count + a.size := rfl

/-- Without colour, a coloured write is a write. -/
theorem StandardImpl.writeSpec_run (w : CounterWriter) (h : w.wtr.ansi = false) (spec : Termcolor.ColorSpec)
    (buf : ByteArray) : (StandardImpl.writeSpec spec buf).run w = .ok ((), w.write buf) := by
  obtain ⟨⟨bytes, ansi⟩, count, prior⟩ := w
  simp at h
  subst h
  rfl

theorem StandardImpl.write_run (w : CounterWriter) (buf : ByteArray) :
    (StandardImpl.write buf).run w = .ok ((), w.write buf) := rfl

/-- What `writeSearchPrelude` writes on a writer that has written nothing in this search. -/
def searchPreludeBytes (cfg : StandardConfig) (path : Option PrinterPath) (lt : Matcher.LineTerminator)
    (total : Nat) : ByteArray :=
  (match cfg.separatorSearch with
    | some sep => if total > 0 then sep ++ lt.asBytes else .empty
    | none => .empty) ++
  (if cfg.heading then
    (match path with
      | some p => p.asBytes ++ (match cfg.pathTerminator with
          | some t => ByteArray.mk #[t]
          | none => lt.asBytes)
      | none => .empty)
   else .empty)

/-- What a plain sink writes before a line's number: the path and its separator, as `writeRun` builds
it. -/
def plainPathPrefix (cfg : StandardConfig) (path : Option PrinterPath) : ByteArray :=
  match path with
  | some p => if cfg.heading then ByteArray.empty else
      p.asBytes ++ (match cfg.pathTerminator with
        | some t => ByteArray.empty.push t
        | none => cfg.separatorFieldMatch)
  | none => ByteArray.empty

/-- What a plain sink writes before a line: the path and its separator, the line number and its. -/
def plainPrelude (cfg : StandardConfig) (path : Option PrinterPath) (ln : Option Nat) : ByteArray :=
  plainPathPrefix cfg path ++ (match ln with
    | some n => DecimalFormatter.new n ++ cfg.separatorFieldMatch
    | none => ByteArray.empty)

theorem push_empty_eq_mk (t : UInt8) : ByteArray.empty.push t = ByteArray.mk #[t] := rfl

section
variable {M Caps MErr Cache : Type} [Matcher M Caps MErr Cache]

theorem StandardImpl.writePrelude_run (impl : StandardImpl M Cache) (w : CounterWriter)
    (h : w.wtr.ansi = false) (hb : impl.config.byteOffset = false) (hctx : impl.sunk.contextKind = none)
    (abs : Nat) (ln : Option Nat) :
    (impl.writePrelude abs ln none).run w = .ok ((), w.write (plainPrelude impl.config impl.path ln)) := by
  unfold StandardImpl.writePrelude PreludeWriter.new PreludeWriter.writePath PreludeWriter.writeLineNumber
    PreludeWriter.writeColumnNumber PreludeWriter.writeByteOffset PreludeWriter.end PreludeWriter.writeSeparator
    PreludeWriter.config StandardImpl.separatorField StandardImpl.isContext StandardImpl.writePath
  rcases hp : impl.path with _ | p <;> rcases ht : impl.config.pathTerminator with _ | t <;>
    by_cases hh : impl.config.heading = true <;> rcases ln with _ | n <;>
    simp [plainPrelude, plainPathPrefix, hctx, hb, hp, ht, hh, StateT.run_bind, StandardImpl.write_run,
      StandardImpl.writeSpec_run, ByteArray.append_assoc, CounterWriter.write_write, CounterWriter.write_ansi, h,
      CounterWriter.write_empty, except_ok_bind, push_empty_eq_mk] <;> rfl

theorem StandardImpl.writeSearchPrelude_run (impl : StandardImpl M Cache) (w : CounterWriter)
    (h : w.wtr.ansi = false) :
    impl.writeSearchPrelude.run w = .ok ((), w.write (if w.count = 0 then
      searchPreludeBytes impl.config impl.path impl.searcher.lineTerminator w.totalCount else .empty)) := by
  unfold StandardImpl.writeSearchPrelude
  by_cases hc : w.count = 0
  · simp only [hc, ite_true]
    unfold StandardImpl.writePathLine StandardImpl.writeLineTerm StandardImpl.writePath
    rcases hs : impl.config.separatorSearch with _ | sep <;> rcases hp : impl.path with _ | p <;>
      rcases ht : impl.config.pathTerminator with _ | t <;> by_cases hh : impl.config.heading = true <;>
      by_cases hz : w.totalCount > 0 <;>
      simp [searchPreludeBytes, hc, hs, hp, ht, hh, hz, StateT.run_bind, StandardImpl.write_run,
        StandardImpl.writeSpec_run, ByteArray.append_assoc, CounterWriter.write_write, CounterWriter.write_ansi, h,
        CounterWriter.write_empty, except_ok_bind] <;> rfl
  · simp only [hc, ite_false, CounterWriter.write_empty]
    simp [StateT.run_bind, StateT.run_get, Nat.pos_of_ne_zero hc]
    rfl
/-- What a plain sink writes after a line's prelude: the line, and the terminator if it has none. -/
def plainLine (lt : Matcher.LineTerminator) (line : ByteArray) : ByteArray :=
  line ++ (if lt.isSuffix line then ByteArray.empty else lt.asBytes)

theorem StandardImpl.writeLine_run (impl : StandardImpl M Cache) (w : CounterWriter)
    (htrim : impl.config.trimAscii = false) (hmax : impl.config.maxColumns = none) (line : ByteArray) :
    (impl.writeLine line).run w = .ok ((), w.write (plainLine impl.searcher.lineTerminator line)) := by
  unfold StandardImpl.writeLine StandardImpl.exceedsMaxColumns StandardImpl.hasLineTerminator
    StandardImpl.writeLineTerm
  by_cases hs : impl.searcher.lineTerminator.isSuffix line = true <;>
    simp [plainLine, htrim, hmax, hs, StateT.run_bind, StandardImpl.write_run, CounterWriter.write_write,
      CounterWriter.write_empty, except_ok_bind] <;> rfl

/-- A plain line of a plain sink: the search's prelude if nothing is written yet in this search,
the line's prelude, the line and a terminator if it has none. -/
theorem StandardImpl.sink_run (impl : StandardImpl M Cache) (w : CounterWriter) (h : w.wtr.ansi = false)
    (hb : impl.config.byteOffset = false) (htrim : impl.config.trimAscii = false)
    (hmax : impl.config.maxColumns = none) (hctx : impl.sunk.contextKind = none)
    (hm : impl.sunk.matches = #[]) (hml : impl.multiLine = false) :
    impl.sink.run w = .ok ((), w.write ((if w.count = 0 then
      searchPreludeBytes impl.config impl.path impl.searcher.lineTerminator w.totalCount else .empty) ++
      plainPrelude impl.config impl.path impl.sunk.lineNumber ++
      plainLine impl.searcher.lineTerminator impl.sunk.bytes)) := by
  unfold StandardImpl.sink StandardImpl.sinkFast
  simp [StateT.run_bind, impl.writeSearchPrelude_run w h, except_ok_bind, hm, hml,
    StandardImpl.writePrelude_run, hb, hctx, h, CounterWriter.write_ansi,
    impl.writeLine_run _ htrim hmax, CounterWriter.write_write, ByteArray.append_assoc]


/-- What `matched` of a plain sink writes for the line `mat`. -/
def StandardSink.plainBytes (s : StandardSink M Cache) (se : Searcher) (mat : SinkMatch) : ByteArray :=
  (if s.standard.wtr.count = 0 then
    searchPreludeBytes s.standard.config s.path se.lineTerminator s.standard.wtr.totalCount else .empty) ++
  plainPrelude s.standard.config s.path mat.lineNumber ++ plainLine se.lineTerminator mat.bytes

/-- `matched` of a plain sink (`plainRun`): it goes on, one more match, no match positions, the
replacer cleared, and the line's bytes written. No matcher call, so no hypothesis on the matcher. -/
theorem StandardSink.matched_plain [Matcher.Captures Caps] [ToString MErr] (s : StandardSink M Cache) (se : Searcher) (mat : SinkMatch)
    (h : s.plainRun se = true) :
    s.matched se mat = .ok (true, { s with
      matchCount := s.matchCount + 1, replacer := s.replacer.clear,
      standard := { s.standard with «matches» := #[], wtr := s.standard.wtr.write (s.plainBytes se mat) } }) := by
  obtain ⟨matcher, cache, ⟨config, wtr, ms⟩, path, mc, bbo, nmg, replacer, st, stats⟩ := s
  simp only [StandardSink.plainRun, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hnmg, hrep⟩, hstats⟩, hbin⟩, htrim⟩, hmax⟩, hbo⟩, hcol⟩, hml⟩ := h
  subst hnmg hstats
  unfold StandardSink.matched StandardSink.recordMatches StandardSink.replace StandardSink.withWriter
  simp only [hrep, hbin, Bool.not_false, ite_true, Bool.false_eq_true, ite_false, pure,
    except_pure_bind]
  have hansi : wtr.wtr.ansi = false := hcol
  simp [StandardImpl.sink_run, hansi, hbo, htrim, hmax, hml, StandardImpl.config, StandardImpl.fromMatch,
    StandardImpl.multiLine, Sunk.fromSinkMatch, Replacer.clear, Replacer.replacement, except_pure_bind]
  rfl


/-- The first law of a sink that takes runs, for a plain sink in any monad with a clock: `matched`
only goes on, and the sink stays plain. -/
theorem StandardSink.matched_goesOn [Matcher.Captures Caps] [ToString MErr] {m : Type → Type}
    [inst : Monad m] [MonadClock m] (se : Searcher) (s : StandardSink M Cache) (mat : SinkMatch)
    (hP : s.plainRun se = true) :
    ∃ s', @Sink.matched (StandardSink M Cache) m inst _ s se mat = pure (.ok (true, s')) ∧
      s'.plainRun se = true :=
by
  refine ⟨{ s with
      matchCount := s.matchCount + 1, replacer := s.replacer.clear,
      standard := { s.standard with «matches» := #[], wtr := s.standard.wtr.write (s.plainBytes se mat) } },
    ?_, ?_⟩
  · show pure (s.matched se mat) = _
    rw [StandardSink.matched_plain s se mat hP]
  · exact hP

end


/-- A digit's decimal bytes. -/
theorem pushDec_digit (n : Nat) (h : n < 10) :
    DecimalFormatter.new n = ByteArray.empty.push (48 + n.toUInt8) := by
  match n, h with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => decide

/-- `pushDec` appends `DecimalFormatter.new n`. -/
theorem StandardSink.pushDec_eq (out : ByteArray) (n : Nat) : StandardSink.pushDec out n = out ++ DecimalFormatter.new n := by
  induction n using Nat.strongRecOn generalizing out with
  | _ n ih =>
    rw [StandardSink.pushDec]
    split
    · rename_i h
      rw [pushDec_digit n h]; apply ByteArray.ext; simp
    · rename_i h
      rw [ih (n / 10) (by omega)]
      have : DecimalFormatter.new n = DecimalFormatter.new (n / 10) ++ DecimalFormatter.new (n % 10) := by
        simp only [DecimalFormatter.new, toString, Nat.repr_eq_repr_append_repr (by omega : 10 ≤ n)]
        rfl
      rw [this, pushDec_digit (n % 10) (by omega)]; apply ByteArray.ext; simp

theorem copySlice_end (src dest : ByteArray) (off len : Nat) :
    src.copySlice off dest dest.size len = dest ++ src.extract off (off + len) := by
  rw [ByteArray.copySlice_eq_append]
  have h1 : dest.extract 0 dest.size = dest := by ext1; simp
  have h2 : dest.extract (dest.size + min len (src.data.size - off)) dest.data.size = .empty := by
    simp
  rw [h1, h2, ByteArray.append_empty]

/-- `runLines` appends to its output and adds to its count. -/
theorem runLines_acc (buf : ByteArray) (lt : UInt8) (term pre sep : ByteArray) (e : Nat) :
    ∀ (fuel pos : Nat) (ln : Option Nat) (k : Nat) (out : ByteArray),
      StandardSink.runLines buf lt term pre sep e fuel pos ln k out =
        (k + (StandardSink.runLines buf lt term pre sep e fuel pos ln 0 .empty).1,
         out ++ (StandardSink.runLines buf lt term pre sep e fuel pos ln 0 .empty).2)
  | 0, pos, ln, k, out => by simp [StandardSink.runLines]
  | fuel + 1, pos, ln, k, out => by
    simp only [StandardSink.runLines]
    split
    · simp
    · rw [runLines_acc buf lt term pre sep e fuel _ _ (k + 1),
        runLines_acc buf lt term pre sep e fuel _ _ (0 + 1)]
      rcases ln with _ | n <;> simp only [copySlice_end, StandardSink.pushDec_eq] <;>
        refine Prod.ext ?_ ?_ <;> simp only [] <;> (try omega) <;> split <;> simp only [ByteArray.append_assoc] <;> split <;> simp [ByteArray.append_assoc]

theorem lineEnd_spec (b : UInt8) (buf : ByteArray) (pos e : Nat) (hpos : pos < e) (he : e ≤ buf.size)
    (hsz : buf.size < USize.size) :
    pos < (match Memchr.memchr b buf pos e with | some i => i + 1 | none => e) ∧
      (match Memchr.memchr b buf pos e with | some i => i + 1 | none => e) ≤ e := by
  cases h : Memchr.memchr b buf pos e with
  | none => exact ⟨hpos, Nat.le_refl _⟩
  | some i =>
    have := (Memchr.memchr_eq_some_iff b buf pos e i hsz).1 h
    obtain ⟨h1, h2, -, -⟩ := this
    simp only
    omega

theorem isSuffix_extract (lt : Matcher.LineTerminator) (buf : ByteArray) (pos le : Nat)
    (h1 : pos < le) (h2 : le ≤ buf.size) :
    lt.isSuffix (buf.extract pos le) = (buf[le - 1]! == lt.asByte) := by
  have hs : (buf.extract pos le).size = le - pos := by simp; omega
  have hg : (buf.extract pos le)[le - pos - 1]! = buf[le - 1]! := by
    rw [getElem!_pos (buf.extract pos le) (le - pos - 1) (by omega), getElem!_pos buf (le - 1) (by omega),
      ByteArray.getElem_extract]
    congr 1; omega
  simp only [Matcher.LineTerminator.isSuffix, hs, hg]
  simp; omega

theorem runLines_succ_plain (lt : Matcher.LineTerminator) (cfg : StandardConfig) (path : Option PrinterPath)
    (buf : ByteArray) (e fuel pos le : Nat) (ln : Option Nat) (hpos : pos < le) (hle : le ≤ e)
    (he : e ≤ buf.size) (hpe : pos < e)
    (hdef : (match Memchr.memchr lt.asByte buf pos e with | some i => i + 1 | none => e) = le) :
    StandardSink.runLines buf lt.asByte lt.asBytes (plainPathPrefix cfg path) cfg.separatorFieldMatch e
        (fuel + 1) pos ln 0 .empty =
      (1 + (StandardSink.runLines buf lt.asByte lt.asBytes (plainPathPrefix cfg path) cfg.separatorFieldMatch e
          fuel le (ln.map (· + 1)) 0 .empty).1,
       plainPrelude cfg path ln ++ plainLine lt (buf.extract pos le) ++
        (StandardSink.runLines buf lt.asByte lt.asBytes (plainPathPrefix cfg path) cfg.separatorFieldMatch e
          fuel le (ln.map (· + 1)) 0 .empty).2) := by
  conv => lhs; unfold StandardSink.runLines
  simp only [show ¬ pos ≥ e by omega, ite_false]
  have hs := isSuffix_extract lt buf pos le hpos (by omega)
  cases hm : Memchr.memchr lt.asByte buf pos e <;> simp only [hm] at hdef <;> subst hdef <;>
    simp only [] <;> rw [runLines_acc] <;> refine Prod.ext (by simp) ?_ <;>
    simp only [plainLine, plainPrelude, hs] <;>
    rcases ln with _ | n <;> simp only [copySlice_end, StandardSink.pushDec_eq] <;>
    split <;> simp [ByteArray.append_assoc] <;> (rw [Nat.add_sub_cancel' (Nat.le_of_lt hpos)])

section
variable {M Caps MErr Cache : Type} [Matcher M Caps MErr Cache] [Matcher.Captures Caps] [ToString MErr]

theorem StandardSink.matchedRunLines_plain {m : Type → Type} [inst : Monad m] [LawfulMonad m] [MonadClock m]
    (se : Searcher) (mat : SinkMatch) (hlt : mat.lineTerm = se.lineTerminator)
    (he : mat.bytesRangeInBuffer.end ≤ mat.buffer.size) (hsz : mat.buffer.size < USize.size) :
    ∀ (fuel pos : Nat) (ln : Option Nat) (s : StandardSink M Cache),
      s.plainRun se = true → s.replacer = {} → s.standard.matches = #[] → s.standard.wtr.count ≠ 0 →
      pos ≤ mat.bytesRangeInBuffer.end → mat.bytesRangeInBuffer.end - pos < fuel →
      Sink.matchedRunLines (@Sink.matched (StandardSink M Cache) m inst _) se mat fuel pos ln s =
        pure (.ok (true, mat.bytesRangeInBuffer.end, { s with
          matchCount := s.matchCount + (StandardSink.runLines mat.buffer se.lineTerminator.asByte
            se.lineTerminator.asBytes (plainPathPrefix s.standard.config s.path) s.standard.config.separatorFieldMatch
            mat.bytesRangeInBuffer.end fuel pos ln 0 .empty).1,
          standard := { s.standard with wtr := s.standard.wtr.write (StandardSink.runLines mat.buffer
            se.lineTerminator.asByte se.lineTerminator.asBytes (plainPathPrefix s.standard.config s.path)
            s.standard.config.separatorFieldMatch mat.bytesRangeInBuffer.end fuel pos ln 0 .empty).2 } })) := by
  intro fuel
  induction fuel with
  | zero => intro pos ln s _ _ _ _ _ hf; omega
  | succ fuel ih =>
    intro pos ln s hP hr hm hc hpe hf
    by_cases hpos : pos < mat.bytesRangeInBuffer.end
    · have hspec := lineEnd_spec se.lineTerminator.asByte mat.buffer pos _ hpos he hsz
      generalize hle : (match Memchr.memchr se.lineTerminator.asByte mat.buffer pos mat.bytesRangeInBuffer.end with
        | some i => i + 1 | none => mat.bytesRangeInBuffer.end) = le at hspec
      rw [Sink.matchedRunLines_succ _ se mat fuel pos le ln s _ hpos (by rw [hlt]; exact hle)
        (by show pure (s.matched se _) = _; rw [StandardSink.matched_plain s se _ hP])]
      refine (ih le _ _ ?_ rfl rfl ?_ (by omega) (by omega)).trans ?_
      · exact hP
      · simp only [CounterWriter.write_count]; omega
      rw [runLines_succ_plain se.lineTerminator _ _ mat.buffer _ fuel pos le ln hspec.1 hspec.2 he hpos hle]
      obtain ⟨matcher, cache, ⟨config, wtr, ms⟩, path, mc, bbo, nmg, replacer, st, stats⟩ := s
      simp only at hr hm hc ⊢
      subst hr hm
      simp [StandardSink.plainBytes, hc, SinkMatch.bytes, CounterWriter.write_write, Replacer.clear, Nat.add_assoc,
        ByteArray.append_assoc]
    · have hpe' : pos = mat.bytesRangeInBuffer.end := by omega
      subst hpe'
      simp [Sink.matchedRunLines, StandardSink.runLines, CounterWriter.write_empty]

end

/-- The terminator bytes of `buf[pos, e)`, as `countRange_eq` counts them. -/
def termCount (buf : ByteArray) (b : UInt8) (pos e : Nat) : Nat :=
  ((List.range (e - pos)).filter fun d => buf[pos + d]! == b).length

theorem termCount_succ (buf : ByteArray) (b : UInt8) (pos e : Nat) (h : pos < e) :
    termCount buf b pos e = (if buf[pos]! == b then 1 else 0) + termCount buf b (pos + 1) e := by
  unfold termCount
  rw [show e - pos = (e - (pos + 1)) + 1 by omega, List.range_succ_eq_map, List.filter_cons, List.filter_map]
  have hf : ((fun d => buf[pos + d]! == b) ∘ Nat.succ) = fun d => buf[pos + 1 + d]! == b := by
    funext d; simp only [Function.comp, Nat.succ_eq_add_one]; congr 2; omega
  rw [hf]
  split <;> simp_all <;> omega

theorem termCount_gap (buf : ByteArray) (b : UInt8) (e : Nat) :
    ∀ (n pos : Nat), pos + n ≤ e → (∀ j, pos ≤ j → j < pos + n → buf[j]! ≠ b) →
      termCount buf b pos e = termCount buf b (pos + n) e
  | 0, pos, _, _ => rfl
  | n + 1, pos, h, hj => by
    rw [termCount_succ buf b pos e (by omega), termCount_gap buf b e n (pos + 1) (by omega)
      (fun j h1 h2 => hj j (by omega) (by omega))]
    have : buf[pos]! ≠ b := hj pos (Nat.le_refl _) (by omega)
    simp [this, show pos + 1 + n = pos + (n + 1) by omega]

theorem termCount_self (buf : ByteArray) (b : UInt8) (e : Nat) : termCount buf b e e = 0 := by
  simp [termCount]

theorem copySlice_empty (src : ByteArray) (off len : Nat) :
    src.copySlice off .empty 0 len = src.extract off (off + len) := by
  simpa using copySlice_end src .empty off len

/-- With nothing before a line and no line numbers, `runLines` copies the range and closes it. -/
theorem runLines_fast (lt : Matcher.LineTerminator) (sep buf : ByteArray) (e : Nat) (he : e ≤ buf.size)
    (hsz : buf.size < USize.size) :
    ∀ (fuel pos : Nat), pos ≤ e → e - pos < fuel →
      StandardSink.runLines buf lt.asByte lt.asBytes .empty sep e fuel pos none 0 .empty =
        (termCount buf lt.asByte pos e + (if (e > pos && buf[e - 1]! != lt.asByte) = true then 1 else 0),
         buf.extract pos e ++ (if (e > pos && buf[e - 1]! != lt.asByte) = true then lt.asBytes else .empty))
  | 0, pos, _, hf => by omega
  | fuel + 1, pos, hpe, hf => by
    by_cases hpos : pos < e
    · conv => lhs; unfold StandardSink.runLines
      simp only [show ¬ pos ≥ e by omega, ite_false]
      cases hm : Memchr.memchr lt.asByte buf pos e with
      | none =>
        have hno := (Memchr.memchr_eq_none_iff lt.asByte buf pos e hsz).1 hm
        have hne : buf[e - 1]! ≠ lt.asByte := hno (e - 1) (by omega) (by omega)
        have hgap := termCount_gap buf lt.asByte e (e - pos) pos (by omega)
          (fun j h1 h2 => hno j h1 (by omega))
        rw [show pos + (e - pos) = e by omega, termCount_self] at hgap
        simp only []
        rw [runLines_acc]
        cases fuel with
        | zero => simp [StandardSink.runLines, copySlice_empty, hne, hgap, hpos, show pos + (e - pos) = e by omega]
        | succ f =>
          simp [StandardSink.runLines, copySlice_empty, hne, hgap, hpos, show pos + (e - pos) = e by omega]
      | some i =>
        obtain ⟨h1, h2, h3, h4⟩ := (Memchr.memchr_eq_some_iff lt.asByte buf pos e i hsz).1 hm
        have hi : buf[i]! = lt.asByte := by simpa using h3
        have hgap := termCount_gap buf lt.asByte e (i - pos) pos (by omega)
          (fun j hj1 hj2 => by have := h4 j hj1 (by omega); simpa using this)
        rw [show pos + (i - pos) = i by omega, termCount_succ buf lt.asByte i e (by omega)] at hgap
        simp only [Option.map_none]
        rw [runLines_acc, runLines_fast lt sep buf e he hsz fuel (i + 1) (by omega) (by omega)]
        have hopen : (e > i + 1 && buf[e - 1]! != lt.asByte) = (e > pos && buf[e - 1]! != lt.asByte) := by
          by_cases hie : i + 1 < e
          · simp [hie, show e > pos by omega]
          · have : e - 1 = i := by omega
            simp [hie, show e > pos by omega, this, hi]
        rw [hopen]
        refine Prod.ext ?_ ?_
        · simp only [hgap, hi]; simp; omega
        · have hb : (buf[i + 1 - 1]! == lt.asByte) = true := by simp [hi]
          simp only [hb, ite_true]
          rw [copySlice_end, Nat.add_sub_cancel' (by omega : pos ≤ i + 1),
            ByteArray.extract_eq_extract_append_extract (a := buf) (i := pos) (k := e) (i + 1) (by omega) (by omega)]
          simp only [ByteArray.append_assoc, ByteArray.empty_append]
    · have : pos = e := by omega
      subst this
      simp [StandardSink.runLines, termCount_self]

theorem countRange_termCount (buf : ByteArray) (b : UInt8) (pos e : Nat) (he : e ≤ buf.size)
    (hsz : buf.size < USize.size) : Lines.countRange buf b pos e = termCount buf b pos e := by
  rw [countRange_eq buf b pos e hsz, Nat.min_eq_left he]; rfl

theorem CounterWriter.write_eq (w : CounterWriter) (x : ByteArray) :
    w.write x = { w with wtr := { w.wtr with bytes := w.wtr.bytes ++ x }, count := w.count + x.size } := rfl

theorem plainPathPrefix_isEmpty (cfg : StandardConfig) (path : Option PrinterPath)
    (h : (plainPathPrefix cfg path).isEmpty = true) : plainPathPrefix cfg path = .empty := by
  simpa [ByteArray.isEmpty] using h

section
variable {M Caps MErr Cache : Type} [Matcher M Caps MErr Cache] [Matcher.Captures Caps] [ToString MErr]

omit [Matcher.Captures Caps] [ToString MErr] in
theorem StandardSink.writeRun_eq (se : Searcher) (s : StandardSink M Cache) (mat : SinkMatch)
    (hP : s.plainRun se = true) (h1 : mat.bytesRangeInBuffer.start ≤ mat.bytesRangeInBuffer.end)
    (h2 : mat.bytesRangeInBuffer.end ≤ mat.buffer.size)
    (h3 : mat.buffer.size < USize.size) :
    s.writeRun se mat = .ok { s with
      matchCount := s.matchCount + (StandardSink.runLines mat.buffer se.lineTerminator.asByte
        se.lineTerminator.asBytes (plainPathPrefix s.standard.config s.path) s.standard.config.separatorFieldMatch
        mat.bytesRangeInBuffer.end (mat.bytesRangeInBuffer.len + 1) mat.bytesRangeInBuffer.start mat.lineNumber 0
        .empty).1,
      replacer := s.replacer.clear,
      standard := { s.standard with «matches» := #[], wtr := s.standard.wtr.write (
        (if s.standard.wtr.count = 0 then
          searchPreludeBytes s.standard.config s.path se.lineTerminator s.standard.wtr.totalCount else .empty) ++
        (StandardSink.runLines mat.buffer se.lineTerminator.asByte
        se.lineTerminator.asBytes (plainPathPrefix s.standard.config s.path) s.standard.config.separatorFieldMatch
        mat.bytesRangeInBuffer.end (mat.bytesRangeInBuffer.len + 1) mat.bytesRangeInBuffer.start mat.lineNumber 0
        .empty).2) } } := by
  obtain ⟨matcher, cache, ⟨config, wtr, ms⟩, path, mc, bbo, nmg, replacer, st, stats⟩ := s
  simp only [StandardSink.plainRun, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at hP
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hnmg, hrep⟩, hstats⟩, hbin⟩, htrim⟩, hmax⟩, hbo⟩, hcol⟩, hml⟩ := hP
  have hansi : wtr.wtr.ansi = false := hcol
  have hprel := StandardImpl.writeSearchPrelude_run (StandardImpl.new se
    { matcher := matcher, cache := cache, standard := { config := config, wtr := default, «matches» := ms },
      path := path, matchCount := mc, binaryByteOffset := bbo, needsMatchGranularity := nmg,
      replacer := replacer, startTime := st, stats := stats }) wtr hansi
  simp only [StateT.run] at hprel
  unfold StandardSink.writeRun
  have hfast := runLines_fast se.lineTerminator config.separatorFieldMatch mat.buffer _ h2 h3
    (mat.bytesRangeInBuffer.len + 1) mat.bytesRangeInBuffer.start h1 (by simp only [Matcher.Match.len]; omega)
  have hcnt := countRange_termCount mat.buffer se.lineTerminator.asByte mat.bytesRangeInBuffer.start _ h2 h3
  by_cases hc : wtr.count = 0
  · simp only [hc, beq_self_eq_true, ite_true, StandardSink.withWriter, bind, Except.bind, StateT.run, hprel]
    simp only [pure, Except.pure, StandardImpl.new, StandardImpl.config, StandardImpl.path]
    all_goals
      by_cases hh : config.heading = true <;> cases ht : config.pathTerminator <;> rcases path with _ | p <;>
      simp only [plainPathPrefix, hh, ht, ite_true, ite_false, Bool.false_eq_true, Bool.not_eq_true]
    all_goals
      split
      · rename_i h
        simp only [ByteArray.isEmpty, Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at h
        obtain ⟨hpe, hln⟩ := h
        have hpe' := ByteArray.size_eq_zero_iff.1 hpe
        (try simp only [hpe'])
        rw [hln, hfast, hcnt]
        simp only [copySlice_end, CounterWriter.write_eq]
        split <;> simp [ByteArray.append_assoc, Nat.add_sub_cancel' h1] <;> omega
      · rw [runLines_acc]
        simp [CounterWriter.write_eq, ByteArray.append_assoc] <;> omega
  · simp only [hc, beq_iff_eq, ite_false, bind, Except.bind, pure, Except.pure]
    all_goals
      by_cases hh : config.heading = true <;> cases ht : config.pathTerminator <;> rcases path with _ | p <;>
      simp only [plainPathPrefix, hh, ht, ite_true, ite_false, Bool.false_eq_true, Bool.not_eq_true]
    all_goals
      split
      · rename_i h
        simp only [ByteArray.isEmpty, Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at h
        obtain ⟨hpe, hln⟩ := h
        have hpe' := ByteArray.size_eq_zero_iff.1 hpe
        (try simp only [hpe'])
        rw [hln, hfast, hcnt]
        simp only [copySlice_end, CounterWriter.write_eq]
        split <;> simp [ByteArray.append_assoc, Nat.add_sub_cancel' h1] <;> omega
      · rw [runLines_acc]
        simp [CounterWriter.write_eq, ByteArray.append_assoc] <;> omega
end

section
variable {M Caps MErr Cache : Type} [Matcher M Caps MErr Cache] [Matcher.Captures Caps] [ToString MErr]

/-- The run law of a plain sink: `matchedRun` is the default, the lines one by one. -/
theorem StandardSink.matchedRun_eq {m : Type → Type} [inst : Monad m] [LawfulMonad m] [MonadClock m]
    (se : Searcher) (s : StandardSink M Cache) (mat : SinkMatch) (hP : s.plainRun se = true)
    (h1 : mat.bytesRangeInBuffer.start ≤ mat.bytesRangeInBuffer.end)
    (h2 : mat.bytesRangeInBuffer.end ≤ mat.buffer.size) (h3 : mat.buffer.size < USize.size) :
    @Sink.matchedRun (StandardSink M Cache) m inst _ s se mat =
      Sink.matchedRunLines (@Sink.matched (StandardSink M Cache) m inst _) se mat
        (mat.bytesRangeInBuffer.len + 1) mat.bytesRangeInBuffer.start mat.lineNumber s := by
  show (if s.plainRun se && decide (mat.lineTerm = se.lineTerminator) then _ else _) = _
  by_cases hlt : mat.lineTerm = se.lineTerminator
  case neg => rw [ite_eq_right (by simp [hlt])]; rfl
  rw [ite_eq_left (by simp [hP, hlt])]
  by_cases hemp : mat.bytesRangeInBuffer.end ≤ mat.bytesRangeInBuffer.start
  · rw [ite_eq_left hemp, Sink.matchedRunLines, ite_eq_left hemp]
  rw [ite_eq_right hemp, StandardSink.writeRun_eq se s mat hP h1 h2 h3]
  have hpos : mat.bytesRangeInBuffer.start < mat.bytesRangeInBuffer.end := by omega
  have hspec := lineEnd_spec se.lineTerminator.asByte mat.buffer _ _ hpos h2 h3
  generalize hle : (match Memchr.memchr se.lineTerminator.asByte mat.buffer mat.bytesRangeInBuffer.start
    mat.bytesRangeInBuffer.end with | some i => i + 1 | none => mat.bytesRangeInBuffer.end) = le at hspec
  rw [runLines_succ_plain se.lineTerminator _ _ mat.buffer _ _ _ le _ hspec.1 hspec.2 h2 hpos hle]
  rw [Sink.matchedRunLines_succ _ se mat _ _ le _ s _ hpos (by rw [hlt]; exact hle)
    (by show pure (s.matched se _) = _; rw [StandardSink.matched_plain s se _ hP])]
  refine Eq.trans ?_ (StandardSink.matchedRunLines_plain se mat hlt h2 h3 _ le _ _ ?_ rfl rfl ?_ hspec.2 ?_).symm
  · obtain ⟨matcher, cache, ⟨config, wtr, ms⟩, path, mc, bbo, nmg, replacer, st, stats⟩ := s
    simp [StandardSink.plainBytes, SinkMatch.bytes, CounterWriter.write_write, Replacer.clear, Nat.add_assoc,
      ByteArray.append_assoc, Functor.map, Except.map]
  · exact hP
  · rw [CounterWriter.write_count]
    refine Nat.ne_of_gt (Nat.lt_of_lt_of_le ?_ (Nat.le_add_left _ _))
    simp only [StandardSink.plainBytes, plainLine, SinkMatch.bytes, ByteArray.size_append, ByteArray.size_extract]
    omega
  · simp only [Matcher.Match.len]; omega

/-- A plain standard sink takes runs (PLAN.md Phase 21, step 4, P21.14): `matched` only goes on, and
`matchedRun`, which writes a run at once, is the lines one by one. -/
theorem StandardSink.takesRuns {m : Type → Type} [Monad m] [LawfulMonad m] [MonadClock m] (se : Searcher) :
    Sink.TakesRuns (StandardSink M Cache) m se (fun s => s.plainRun se = true) :=
  ⟨fun s mat hP => StandardSink.matched_goesOn se s mat hP,
   fun s mat hP h1 h2 h3 => StandardSink.matchedRun_eq se s mat hP h1 h2 h3⟩

end

end Leangrep.Printer

/-- info: 'Leangrep.Printer.StandardImpl.sink_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Leangrep.Printer.StandardImpl.sink_run

/-- info: 'Leangrep.Printer.StandardSink.matched_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Leangrep.Printer.StandardSink.matched_plain

/-- info: 'Leangrep.Printer.StandardSink.matched_goesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Leangrep.Printer.StandardSink.matched_goesOn

/-- info: 'Leangrep.Printer.StandardSink.pushDec_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Leangrep.Printer.StandardSink.pushDec_eq

/-- info: 'Leangrep.Printer.StandardSink.matchedRun_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Leangrep.Printer.StandardSink.matchedRun_eq

/-- info: 'Leangrep.Printer.StandardSink.takesRuns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Leangrep.Printer.StandardSink.takesRuns
