import CODE.Leangrep.Searcher.Sink
import CODE.Leangrep.Printer.Color
import CODE.Leangrep.Printer.Stats

/-!
The contract of the grep-printer port (PLAN.md Phase 1): the configurations of the standard,
summary and JSON printers with Rust's defaults, `SummaryKind`, the output buffer, and `Api`.
Tasks P6.2 to P6.4 define `Printer.api`.

`StandardConfig`, `SummaryConfig` and `JSONConfig` are the crate-private `Config` structs of
`ripgrep/crates/printer/src/standard.rs`, `summary.rs` and `json.rs`, set through their
builders' setters. ripgrep's command-line defaults are applied by the CLI (P9).

Output (DECISIONS.md D-005): a printer owns an `Output`, the bytes written so far (Rust's
writer `W`: termcolor's `NoColor<Vec<u8>>`, or `Ansi<Vec<u8>>` when `ansi` is set). Its sinks
append to it, and after each search the I/O layer takes the bytes (`takeOutput`) and writes
them to stdout.

Added by their tasks, without changing anything else here: `colors` in both configurations
and `ansi` in `Output` (P11.2). Changed by proposal: `sinkImpl` asks for
`[Matcher.Captures Caps]` (P11.3, DECISIONS.md PR-2), the bound Rust's `Matcher` trait carries
on its `Captures` type; the standard sink reads capture groups for `--replace`; and
`[MonadClock m]` (P11.8a, PR-4, A-15), since the sinks read the time in `begin` and `finish`.
`PrinterApi` gains the `stats` getter of a sink (P11.8a). `Api` gains `json` (P11.8b, PR-4),
and with it the type parameters `JSON` and `JSONSink`; `JSONConfig` has no `pretty`, since rg
always passes `false` (D-025). `hyperlink` is skipped (SCOPE.md).

`Api` takes the types later tasks define as parameters (D-021): the printers (`Standard`,
`Summary`, `JSON`) and their sinks, which hold the matcher's type.

P17.6b (PR-12, A-22): a sink holds the matcher's cache beside the matcher, for its own searches
(`find_iter_at_in_context`, the replacer), so `PrinterSink` takes the cache type too, `sink` and
`sinkWithPath` take the cache after the matcher, and `cache` reads it back from a sink after the
search, as `ofSink` reads the printer. It is the sink's own, not the searcher's (the `Sink`
class has no way to pass one along). Lean-specific (`Matcher.lean` header).

P17.6a (PR-12, A-22): `Matcher` has a fourth parameter, its cache type, so `sink`, `sinkWithPath`
and `sinkImpl` bind `Cache` beside `M Caps MErr`.
-/
namespace Leangrep.Printer

open Leangrep.Termcolor (WriteColor Ansi)

/-- What the summary printer prints. -/
inductive SummaryKind where
  /-- The number of matching lines, after the path if `path` is set. -/
  | count
  /-- The number of matches, counting each match on a line. -/
  | countMatches
  /-- The path of a file with a match. -/
  | pathWithMatch
  /-- The path of a file without a match. -/
  | pathWithoutMatch
  /-- Nothing; the search stops at the first match unless `stats` is set. -/
  | quietWithMatch
  /-- Nothing; the search stops at the first file without a match unless `stats` is set. -/
  | quietWithoutMatch
  deriving BEq, Repr, Inhabited

namespace SummaryKind

/-- Does this mode need a file path? Without one, every search reports an error. -/
def requiresPath : SummaryKind → Bool
  | .pathWithMatch | .pathWithoutMatch => true
  | .count | .countMatches | .quietWithMatch | .quietWithoutMatch => false

/-- Does this mode compute statistics whether or not they were asked for? -/
def requiresStats : SummaryKind → Bool
  | .countMatches => true
  | .count | .pathWithMatch | .pathWithoutMatch | .quietWithMatch | .quietWithoutMatch => false

/-- Can a printer in this mode stop after the first match? -/
def quitEarly : SummaryKind → Bool
  | .pathWithMatch | .quietWithMatch => true
  | .count | .countMatches | .pathWithoutMatch | .quietWithoutMatch => false

end SummaryKind

/-- The options of `StandardBuilder`, with Rust's defaults. -/
structure StandardConfig where
  /-- How each part of the output is coloured, if the output takes colour. -/
  colors : ColorSpecs := {}
  stats : Bool := false
  /-- Print the path once above its matches instead of on every line. -/
  heading : Bool := false
  /-- Print the path, when the sink has one. -/
  path : Bool := true
  onlyMatching : Bool := false
  /-- One line per match (`--vimgrep`). -/
  perMatch : Bool := false
  /-- With `perMatch`, print only the first line of a multi-line match. -/
  perMatchOneLine : Bool := false
  /-- Replace each match with this, after capture-group interpolation. -/
  replacement : Option ByteArray := none
  /-- Lines longer than this many bytes are elided. -/
  maxColumns : Option Nat := none
  maxColumnsPreview : Bool := false
  column : Bool := false
  byteOffset : Bool := false
  trimAscii : Bool := false
  /-- Printed between the outputs of two searches. -/
  separatorSearch : Option ByteArray := none
  /-- Printed between groups of context lines that are not contiguous. -/
  separatorContext : Option ByteArray := some "--".toUTF8
  separatorFieldMatch : ByteArray := ":".toUTF8
  separatorFieldContext : ByteArray := "-".toUTF8
  /-- Replaces the path separator in printed paths. -/
  separatorPath : Option UInt8 := none
  /-- Printed after a path instead of the field separator (`-0`). -/
  pathTerminator : Option UInt8 := none
  deriving BEq, Inhabited

/-- The options of `SummaryBuilder`, with Rust's defaults. -/
structure SummaryConfig where
  kind : SummaryKind := .count
  /-- How the path is coloured, if the output takes colour. -/
  colors : ColorSpecs := {}
  stats : Bool := false
  /-- Print the path before a count, when the sink has one. -/
  path : Bool := true
  /-- Print no count for a search with no match. -/
  excludeZero : Bool := true
  separatorField : ByteArray := ":".toUTF8
  separatorPath : Option UInt8 := none
  pathTerminator : Option UInt8 := none
  deriving BEq, Inhabited

/-- The options of `JSONBuilder`, with Rust's defaults. -/
structure JSONConfig where
  /-- Write the `begin` and `end` messages even when nothing matched. -/
  alwaysBeginEnd : Bool := false
  /-- Replace each match with this, after capture-group interpolation; the replacement goes
  into each submatch. -/
  replacement : Option ByteArray := none
  deriving BEq, Inhabited

-- The I/O layer (`Core/Search.lean`, `DrainSink`) takes and writes the output after every
-- event, as Rust's printer writes into stdout.
/-- A printer's output: the bytes written so far, which the I/O layer takes and writes out. -/
structure Output where
  bytes : ByteArray := .empty
  /-- Colour settings are written as ANSI escape sequences (termcolor's `Ansi`); when not
  set, they are dropped (`NoColor`). -/
  ansi : Bool := false
  deriving Inhabited

/-- The two writers a termcolor stream on Unix chooses between (`WriterInner`). -/
instance : WriteColor Output where
  write out buf := { out with bytes := out.bytes ++ buf }
  supportsColor out := out.ansi
  setColor out spec :=
    if out.ansi then { out with bytes := ((Ansi.new out.bytes).setColor spec).wtr } else out
  reset out := if out.ansi then { out with bytes := (Ansi.new out.bytes).reset.wtr } else out

/-- What each printer provides; Rust's `Standard` and `Summary` have the same shape.
`Printer` is the printer, `PrinterSink M Cache` its sink for a matcher of type `M` whose cache is
`Cache`. -/
structure PrinterApi (Config Printer : Type) (PrinterSink : Type → Type → Type) where
  /-- `build`: a printer writing to `out`. -/
  build : Config → Output → Printer
  /-- `sink`: a sink that prints no path. -/
  sink : {M Caps MErr Cache : Type} → [Matcher M Caps MErr Cache] → Printer → M → Cache →
    PrinterSink M Cache
  /-- `sink_with_path`: a sink for the search of this path. -/
  sinkWithPath : {M Caps MErr Cache : Type} → [Matcher M Caps MErr Cache] → Printer → M → Cache →
    String → PrinterSink M Cache
  /-- `impl Sink for ...Sink`, in any monad. -/
  sinkImpl : {M Caps MErr Cache : Type} → {m : Type → Type} → [Matcher M Caps MErr Cache] →
    [Matcher.Captures Caps] → [ToString MErr] → [Monad m] → [MonadClock m] →
    Searcher.Sink (PrinterSink M Cache) m
  /-- `has_match`: did the last search on this sink match? -/
  hasMatch : {M Cache : Type} → PrinterSink M Cache → Bool
  /-- `stats`: the statistics of the searches on this sink, if the configuration asked for
  them (or the summary kind needs them). -/
  stats : {M Cache : Type} → PrinterSink M Cache → Option Stats
  /-- The printer back from a sink after its search (the end of Rust's `&mut` borrow). -/
  ofSink : {M Cache : Type} → PrinterSink M Cache → Printer
  /-- The sink's cache, back from the sink after its search; the caller keeps it for the next
  sink. `none` only if a search lost it, and the caller makes a new one. -/
  cache : {M Cache : Type} → PrinterSink M Cache → Option Cache
  /-- `has_written`: has any search written output? -/
  hasWritten : Printer → Bool
  /-- The output written so far, leaving it empty (Rust writes it to the writer directly). -/
  takeOutput : Printer → ByteArray × Printer

/-- The printers of grep-printer that ripgrep uses. -/
structure Api (Standard Summary JSON : Type) (StandardSink SummarySink JSONSink : Type → Type → Type)
    where
  standard : PrinterApi StandardConfig Standard StandardSink
  summary : PrinterApi SummaryConfig Summary SummarySink
  json : PrinterApi JSONConfig JSON JSONSink

end Leangrep.Printer
