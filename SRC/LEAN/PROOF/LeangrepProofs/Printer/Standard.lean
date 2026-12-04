import CODE.Leangrep.Printer.Standard
import PROOF.LeangrepProofs.Searcher.Sink
import PROOF.LeangrepProofs.Printer.Summary

/-!
# Proofs about `Leangrep/Printer/Standard.lean` (PLAN.md Phase 21, step 4, P21.13)

A plain standard sink (`StandardSink.plainRun`) writes one matched line as fixed bytes and only
goes on; with the class's default `matchedRun` (the P21.13 tree, before P21.14's override) it keeps
the laws of a sink that takes runs.

Main theorems: `StandardSink.matched_plain`, `StandardSink.takesRuns`.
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

end Leangrep.Printer

namespace Leangrep.Printer

open Leangrep.Searcher

/-- The standard sink takes runs while it is plain (`plainRun`, so `Sink.mayQuit` answers `false`):
`matched` only goes on and keeps it plain, and `matchedRun` is the class's default, the `matched`
calls, one a line (PLAN.md Phase 21, step 4, P21.13). -/
theorem StandardSink.takesRuns {M Caps MErr Cache : Type} [Matcher M Caps MErr Cache] [Matcher.Captures Caps]
    [ToString MErr] {m : Type → Type} [Monad m] [LawfulMonad m] [MonadClock m] (se : Searcher) :
    Sink.TakesRuns (StandardSink M Cache) m se (fun s => s.plainRun se = true) := by
  refine ⟨?_, ?_⟩
  · intro s mat hP
    exact StandardSink.matched_goesOn se s mat hP
  · intro s mat _ _ _ _
    rfl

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

/-- info: 'Leangrep.Printer.StandardSink.takesRuns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Leangrep.Printer.StandardSink.takesRuns
