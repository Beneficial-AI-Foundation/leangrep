import Leangrep.Printer.Standard
import Leangrep.Printer.Summary

/-!
The crate root of the grep-printer port (`ripgrep/crates/printer/src/lib.rs`): `api`, the
crate's contract (`Printer/Api.lean`) built from the standard and summary printers.
`MAX_LOOK_AHEAD` stays in `Printer/Util.lean`, its only user, which this module imports.
-/
namespace Leangrep.Printer

/-- The grep-printer contract. -/
def api : Api Standard Summary StandardSink SummarySink where
  standard := {
    build := StandardConfig.build
    sink := fun p m => p.sink m
    sinkWithPath := fun p m path => p.sinkWithPath m path
    sinkImpl := inferInstance
    hasMatch := StandardSink.hasMatch
    ofSink := (·.standard)
    hasWritten := Standard.hasWritten
    takeOutput := Standard.takeOutput }
  summary := {
    build := SummaryConfig.build
    sink := fun p m => p.sink m
    sinkWithPath := fun p m path => p.sinkWithPath m path
    sinkImpl := inferInstance
    hasMatch := SummarySink.hasMatch
    ofSink := (·.summary)
    hasWritten := Summary.hasWritten
    takeOutput := Summary.takeOutput }

end Leangrep.Printer
