import CODE.Leangrep.Printer.Standard
import CODE.Leangrep.Printer.Summary
import CODE.Leangrep.Printer.Json
import CODE.Leangrep.Printer.Stats

/-!
The crate root of the grep-printer port (`ripgrep/crates/printer/src/lib.rs`): `api`, the
crate's contract (`Printer/Api.lean`) built from the standard, summary and JSON printers.
`MAX_LOOK_AHEAD` stays in `Printer/Util.lean`, its only user, which this module imports.
-/
namespace Leangrep.Printer

/-- The grep-printer contract. -/
def api : Api Standard Summary JSON StandardSink SummarySink JSONSink where
  standard := {
    build := StandardConfig.build
    sink := fun p m cache => p.sink m cache
    sinkWithPath := fun p m cache path => p.sinkWithPath m cache path
    sinkImpl := inferInstance
    hasMatch := StandardSink.hasMatch
    stats := (·.stats)
    ofSink := (·.standard)
    cache := (·.cache)
    hasWritten := Standard.hasWritten
    takeOutput := Standard.takeOutput }
  summary := {
    build := SummaryConfig.build
    sink := fun p m cache => p.sink m cache
    sinkWithPath := fun p m cache path => p.sinkWithPath m cache path
    sinkImpl := inferInstance
    hasMatch := SummarySink.hasMatch
    stats := (·.stats)
    ofSink := (·.summary)
    cache := (·.cache)
    hasWritten := Summary.hasWritten
    takeOutput := Summary.takeOutput }
  json := {
    build := JSONConfig.build
    sink := fun p m cache => p.sink m cache
    sinkWithPath := fun p m cache path => p.sinkWithPath m cache path
    sinkImpl := inferInstance
    hasMatch := JSONSink.hasMatch
    stats := (some ·.stats)
    ofSink := (·.json)
    cache := (·.cache)
    hasWritten := JSON.hasWritten
    takeOutput := JSON.takeOutput }

end Leangrep.Printer
