import PROOF.LeangrepProofs.Core.Search
import PROOF.LeangrepProofs.GrepRegex.ScanLines
import PROOF.LeangrepProofs.Printer.Summary
import PROOF.LeangrepProofs.Printer.Util
import PROOF.LeangrepProofs.Searcher.Core
import PROOF.LeangrepProofs.Searcher.Lines
import SPEC.LeangrepSpec

/-! The proofs of the specs of `Lines`: each is the theorem of the proof library that the spec
states, under the spec's name. -/

namespace LeangrepProofs

theorem line_stepper_correct : LeangrepSpec.line_stepper_correct :=
  @Leangrep.Searcher.LineStep.next_spec

theorem locate_line_correct : LeangrepSpec.locate_line_correct :=
  @Leangrep.Searcher.locate_zero_spec

theorem fast_line_search_same : LeangrepSpec.fast_line_search_same :=
  @Leangrep.Searcher.Core.matchByLineFast_eq

theorem fast_line_search_same_io : LeangrepSpec.fast_line_search_same_io :=
  @Leangrep.Searcher.Core.matchByLineFast_eq_io

theorem search_path_same : LeangrepSpec.search_path_same :=
  @Leangrep.Core.SearchWorker.searchPathOn_eq

theorem search_stdin_same : LeangrepSpec.search_stdin_same :=
  @Leangrep.Core.SearchWorker.searchStdinOn_eq

theorem scan_candidate_lines_same : LeangrepSpec.scan_candidate_lines_same :=
  @Leangrep.GrepRegex.RegexMatcher.scanCandidateLines_eq

theorem drain_sink_takes_runs : LeangrepSpec.drain_sink_takes_runs :=
  @Leangrep.Core.SearchWorker.DrainSink.takesRuns

theorem summary_take_empty : LeangrepSpec.summary_take_empty :=
  @Leangrep.Core.SearchWorker.summaryTake_empty

theorem fast_line_search_same_summary : LeangrepSpec.fast_line_search_same_summary :=
  @Leangrep.Core.SearchWorker.matchByLineFast_summary

theorem fast_line_search_same_drain : LeangrepSpec.fast_line_search_same_drain :=
  @Leangrep.Core.SearchWorker.matchByLineFast_drain

theorem summary_sink_takes_runs : LeangrepSpec.summary_sink_takes_runs :=
  @Leangrep.Printer.SummarySink.takesRuns

theorem suffix_range_check_same : LeangrepSpec.suffix_range_check_same :=
  @Leangrep.Printer.isSuffixRange_eq

theorem trim_line_terminator_same : LeangrepSpec.trim_line_terminator_same :=
  @Leangrep.Printer.trimLineTerminator_eq

end LeangrepProofs
