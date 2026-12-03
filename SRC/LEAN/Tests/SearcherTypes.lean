import CODE.Leangrep.Searcher.Api
import CODE.Leangrep.Printer.Api
import CODE.Leangrep.Memchr
import Tests.Harness

/-!
Suite `searcher-types` (PLAN.md P1.6): the defaults of the searcher, standard printer and
summary printer configurations against Rust's `Default` impls; `BinaryDetection` accessors;
the `Searcher` query methods; `SummaryKind`'s methods; and a toy `Sink` that records events
in a pure state monad, driven by a fake search with the semantics of DECISIONS.md D-005.
-/
namespace Tests.SearcherTypes
open Leangrep
open Leangrep.Searcher (BinaryDetection Config ConfigError Sink SinkMatch SinkContext
  SinkContextKind SinkFinish SinkError)
open Leangrep.Printer (StandardConfig SummaryConfig SummaryKind)

def searcherConfigDefaults : TestM Unit := do
  -- searcher/mod.rs `impl Default for Config`
  let c : Config := {}
  checkEq "line_term" c.lineTerm (.byte '\n'.toUInt8)
  checkEq "invert_match" c.invertMatch false
  checkEq "after_context" c.afterContext 0
  checkEq "before_context" c.beforeContext 0
  checkEq "passthru" c.passthru false
  checkEq "line_number" c.lineNumber true
  checkEq "heap_limit" c.heapLimit none
  checkEq "binary" c.binary BinaryDetection.none
  checkEq "multi_line" c.multiLine false
  checkEq "bom_sniffing" c.bomSniffing true
  checkEq "stop_on_nonmatch" c.stopOnNonmatch false
  checkEq "max_matches" c.maxMatches none
  checkEq "BinaryDetection default" (default : BinaryDetection) .none
  checkEq "Searcher::new" Searcher.new.config c

def binaryDetectionChecks : TestM Unit := do
  checkEq "none quit_byte" BinaryDetection.none.quitByte none
  checkEq "none convert_byte" BinaryDetection.none.convertByte none
  checkEq "quit quit_byte" (BinaryDetection.quit 0).quitByte (some 0)
  checkEq "quit convert_byte" (BinaryDetection.quit 0).convertByte none
  checkEq "convert quit_byte" (BinaryDetection.convert 7).quitByte none
  checkEq "convert convert_byte" (BinaryDetection.convert 7).convertByte (some 7)

/-- A matcher for one literal, with a configurable line terminator and non-matching bytes. -/
structure Lit where
  needle : ByteArray
  lineTerm : Option Matcher.LineTerminator := none
  nonMatching : Option Matcher.ByteSet := none

instance : Matcher Lit Matcher.NoCaptures Matcher.NoError Unit where
  newCache _ := ()
  findAt m hay pos c := (c, .ok ((Memchr.memmem.find hay m.needle pos).map fun i =>
    Matcher.Match.new i (i + m.needle.size)))
  newCaptures _ := .ok .new
  lineTerminator m := m.lineTerm
  nonMatchingBytes m := m.nonMatching

def searcherChecks : TestM Unit := do
  let s := Config.build {
    invertMatch := true, afterContext := 2, beforeContext := 3,
    maxMatches := some 5, lineNumber := false, stopOnNonmatch := true }
  checkEq "invert_match" s.invertMatch true
  checkEq "after_context" s.afterContext 2
  checkEq "before_context" s.beforeContext 3
  checkEq "max_context" s.config.maxContext 3
  checkEq "max_matches" s.maxMatches (some 5)
  checkEq "line_number" s.lineNumber false
  checkEq "stop_on_nonmatch" s.stopOnNonmatch true
  -- `build` zeroes the context counts under passthru.
  let p := Config.build { passthru := true, afterContext := 2, beforeContext := 3 }
  checkEq "passthru" p.passthru true
  checkEq "passthru after_context" p.afterContext 0
  checkEq "passthru before_context" p.beforeContext 0
  let b := Searcher.new.setBinaryDetection (.quit 0)
  checkEq "set_binary_detection" b.binaryDetection (.quit 0)
  checkEq "line_terminator" (Config.build { lineTerm := .crlf }).lineTerminator .crlf
  -- multi_line_with_matcher
  let lit : Lit := { needle := "a".toUTF8 }
  let ml := Config.build { multiLine := true }
  checkEq "multi_line off" (Searcher.new.multiLineWithMatcher lit) false
  checkEq "multi_line plain matcher" (ml.multiLineWithMatcher lit) true
  checkEq "multi_line same line terminator"
    (ml.multiLineWithMatcher { lit with lineTerm := some (.byte '\n'.toUInt8) }) false
  checkEq "multi_line other line terminator"
    (ml.multiLineWithMatcher { lit with lineTerm := some (.byte 0) }) true
  let noNl := Matcher.ByteSet.empty.add '\n'.toUInt8
  checkEq "multi_line \\n never matches"
    (ml.multiLineWithMatcher { lit with nonMatching := some noNl }) false
  checkEq "multi_line crlf, \\n never matches"
    ((Config.build { multiLine := true, lineTerm := .crlf }).multiLineWithMatcher
      { lit with nonMatching := some noNl }) false
  checkEq "multi_line \\r never matches"
    (ml.multiLineWithMatcher { lit with nonMatching := some (Matcher.ByteSet.empty.add 13) })
    true
  checkEq "ConfigError search_unavailable" (toString ConfigError.searchUnavailable)
    "grep config error: no available searchers"
  check "ConfigError mismatched"
    ("grep config error: mismatched line terminators".isPrefixOf
      (toString (ConfigError.mismatchedLineTerminators .crlf (.byte 10))))

def standardConfigDefaults : TestM Unit := do
  -- standard.rs `impl Default for Config` (colors and hyperlink are left out)
  let c : StandardConfig := {}
  checkEq "stats" c.stats false
  checkEq "heading" c.heading false
  checkEq "path" c.path true
  checkEq "only_matching" c.onlyMatching false
  checkEq "per_match" c.perMatch false
  checkEq "per_match_one_line" c.perMatchOneLine false
  checkEq "replacement" (c.replacement.map (·.toList)) none
  checkEq "max_columns" c.maxColumns none
  checkEq "max_columns_preview" c.maxColumnsPreview false
  checkEq "column" c.column false
  checkEq "byte_offset" c.byteOffset false
  checkEq "trim_ascii" c.trimAscii false
  checkEq "separator_search" (c.separatorSearch.map (·.toList)) none
  checkEq "separator_context" (c.separatorContext.map (·.toList)) (some "--".toUTF8.toList)
  checkEq "separator_field_match" c.separatorFieldMatch.toList ":".toUTF8.toList
  checkEq "separator_field_context" c.separatorFieldContext.toList "-".toUTF8.toList
  checkEq "separator_path" c.separatorPath none
  checkEq "path_terminator" c.pathTerminator none

def summaryConfigDefaults : TestM Unit := do
  -- summary.rs `impl Default for Config` (colors and hyperlink are left out)
  let c : SummaryConfig := {}
  checkEq "kind" c.kind .count
  checkEq "stats" c.stats false
  checkEq "path" c.path true
  checkEq "exclude_zero" c.excludeZero true
  checkEq "separator_field" c.separatorField.toList ":".toUTF8.toList
  checkEq "separator_path" c.separatorPath none
  checkEq "path_terminator" c.pathTerminator none
  checkEq "Output default" (default : Printer.Output).bytes.size 0

def summaryKindChecks : TestM Unit := do
  -- summary.rs `requires_path`, `requires_stats`, `quit_early`
  let kinds := [SummaryKind.count, .countMatches, .pathWithMatch, .pathWithoutMatch,
    .quietWithMatch, .quietWithoutMatch]
  checkEq "requires_path" (kinds.map (·.requiresPath)) [false, false, true, true, false, false]
  checkEq "requires_stats" (kinds.map (·.requiresStats)) [false, true, false, false, false, false]
  checkEq "quit_early" (kinds.map (·.quitEarly)) [false, false, true, false, true, false]

/-- The toy sink: it records each match in the state of a pure state monad. -/
instance : Sink Unit (StateM (Array String)) where
  matched s _ mat := do modify (·.push s!"match {mat.lineNumber}"); pure (.ok (true, s))

/-- A sink that counts matches in its own value, stops after `limit` of them, and fails on a
match containing `!`. It records every event in the monad's state. -/
structure Limit where
  limit : Nat
  seen : Nat := 0

instance : Sink Limit (StateM (Array String)) where
  matched s _ mat := do
    if mat.bytes.toList.contains '!'.toUInt8 then return .error "bang"
    modify (·.push s!"match {mat.absoluteByteOffset}")
    let s := { s with seen := s.seen + 1 }
    pure (.ok (s.seen < s.limit, s))
  context s _ ctx := do modify (·.push s!"context {ctx.bytes.size}"); pure (.ok (true, s))
  finish s _ fin := do modify (·.push s!"finish {fin.byteCount}"); pure (.ok s)

/-- A fake search with the semantics of D-005: `begin`, then the events in order. `false`
stops the events and `finish` is still called; an error stops everything. -/
def fakeSearch [Monad m] [Sink S m] (searcher : Searcher) (events : List (Sum SinkMatch SinkContext))
    (sink : S) : m (Except SinkError S) := do
  let step (s : S) : Sum SinkMatch SinkContext → m (Except SinkError (Bool × S))
    | .inl mat => Sink.matched s searcher mat
    | .inr ctx => Sink.context s searcher ctx
  let rec go (s : S) : List (Sum SinkMatch SinkContext) → m (Except SinkError S)
    | [] => pure (.ok s)
    | e :: es => do
      match ← step s e with
      | .error err => pure (.error err)
      | .ok (true, s) => go s es
      | .ok (false, s) => pure (.ok s)
  match ← Sink.begin sink searcher with
  | .error err => pure (.error err)
  | .ok (keepGoing, s) =>
    let s ← if keepGoing then go s events else pure (.ok s)
    match s with
    | .error err => pure (.error err)
    | .ok s => Sink.finish s searcher { byteCount := 42, binaryByteOffset := none }

def mkMatch (buf : String) (start stop : Nat) (line : Nat) : SinkMatch :=
  { lineTerm := default, absoluteByteOffset := 100 + start, lineNumber := some line,
    buffer := buf.toUTF8, bytesRangeInBuffer := Matcher.Match.new start stop }

def ctxLine (kind : SinkContextKind) : SinkContext :=
  { bytes := "ctx\n".toUTF8, kind, absoluteByteOffset := 0, lineNumber := none }

def sinkChecks : TestM Unit := do
  let mat := mkMatch "ab\ncd\nef\n" 3 6 2
  checkEq "SinkMatch bytes" mat.bytes.toList "cd\n".toUTF8.toList
  -- The toy sink receives the events, and its defaults continue.
  let events := [.inl (mkMatch "a\n" 0 2 1), .inr (ctxLine .after), .inl (mkMatch "b\n" 0 2 3)]
  let (r, log) := (fakeSearch Searcher.new events () : StateM _ _).run #[]
  check "toy sink ok" (r matches .ok ())
  checkEq "toy sink events" log #["match (some 1)", "match (some 3)"]
  let s := Searcher.new
  let ok (r : Except SinkError (Bool × Unit)) : Bool := r matches .ok (true, ())
  check "default context" (ok ((Sink.context () s (ctxLine .before) : StateM (Array String) _)
    |>.run' #[]))
  check "default context_break" (ok ((Sink.contextBreak () s : StateM (Array String) _)
    |>.run' #[]))
  check "default binary_data" (ok ((Sink.binaryData () s 7 : StateM (Array String) _)
    |>.run' #[]))
  check "default begin" (ok ((Sink.begin () s : StateM (Array String) _).run' #[]))
  -- A sink value threaded through the search: `false` stops, `finish` still runs.
  let m3 := [.inl (mkMatch "x\n" 0 2 1), .inr (ctxLine .other), .inl (mkMatch "yy\n" 1 3 2),
    .inl (mkMatch "z\n" 0 2 3)]
  let (r, log) := (fakeSearch s m3 ({ limit := 2 } : Limit) : StateM _ _).run #[]
  checkEq "stop after limit: seen" (r.toOption.map (·.seen)) (some 2)
  checkEq "stop after limit: events" log
    #["match 100", "context 4", "match 101", "finish 42"]
  -- An error stops the search and skips `finish`.
  let (r, log) := (fakeSearch s [.inl (mkMatch "a\n" 0 2 1), .inl (mkMatch "!\n" 0 2 2)]
    ({ limit := 9 } : Limit) : StateM _ _).run #[]
  check "error returned" (match r with | .error e => e == "bang" | .ok _ => false)
  checkEq "error skips finish" log #["match 100"]

def run : TestM Unit := do
  searcherConfigDefaults
  binaryDetectionChecks
  searcherChecks
  standardConfigDefaults
  summaryConfigDefaults
  summaryKindChecks
  sinkChecks

end Tests.SearcherTypes
