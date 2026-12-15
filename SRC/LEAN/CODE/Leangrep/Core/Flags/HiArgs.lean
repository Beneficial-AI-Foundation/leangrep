import CODE.Leangrep.Core.Flags.LowArgs
import CODE.Leangrep.Core.Search
import CODE.Leangrep.Printer.Path
import CODE.Leangrep.Cli
import CODE.Leangrep.Cli.Wtr
import CODE.Leangrep.Cli.Pattern
import CODE.Leangrep.Searcher
import CODE.Leangrep.Ignore.IO.Walk
import CODE.Leangrep.Os
import CODE.Leangrep.Os.IO

/-!
Port of `ripgrep/crates/core/flags/hiargs.rs`: `HiArgs`, built from `LowArgs` once parsing is
done, with the derived defaults (which depend on the paths and on whether stdout is a
terminal) and the builders of the matcher, searcher, printers and walker.

Deliberate differences from the Rust:

- The positional arguments are OS strings (`Leangrep.Os`: D-008 as amended by A-18). The first
  one, when it is the pattern, goes through `Os.toStr?` as Rust's `into_string` does
  (`hiargs.rs:1002`, "pattern given is not valid UTF-8"); the paths stay OS strings, which the
  walker, the searcher and `Os.IO` open and stat by bytes (P11.15c and P11.15d). The working
  directory is an OS string too (`Os.IO.currentDirOs`), and `pathCmp` compares the bytes of a
  component (`Os.cmp`).
- `State` also holds `readableStdin`, the `is_readable_stdin` probe that `Paths` runs when no
  path is given. `State.new` sets it to `Cli.isReadableStdin`; tests build a `State` by hand to
  choose the terminal and stdin conditions, which a test process cannot set up for real.
- `fromLowArgs` is in `ExceptT String IO` (it reads pattern files and probes paths); errors are
  their messages (D-015).
- `threads` is always 1: the port is single-threaded (D-009), so `-j` is accepted and ignored,
  and Rust's `threads == 1` branches (the search separator) always apply.
- Left out with the skip-tier flags (SCOPE.md): `encoding`, `engine` (and `matcher_pcre2`,
  `suggest_pcre2`, which is `None` without the `pcre2` feature), `hyperlink_config`, `hostname`,
  `wsl_prefix`, `mmap_choice` (D-009), `one_file_system`, `pre`, `pre_globs`, `search_zip`.
- `search_worker` takes the `StandardStream` the worker writes to (Rust's printer owns it).
  `buffer_writer` is not ported (it is for the parallel searcher).
- `stdout` is in `IO`: the stream's constructors read the environment to decide on colour,
  as termcolor's do. A printer is built on an `Output` with the stream's `ansi`
  (`Core/Main.lean`), where Rust hands the stream itself to the printer.
- `walk_builder` returns the walk's options; `WalkConfig.build` takes `globs` and `types` and
  returns the `add_ignore` errors for the caller to print (`ignore_message!`).
- `sort` is `sortHaystacks` (a structure field has the name `sort`). It takes and returns an
  `Array Haystack`, not an iterator, and `sortCollects` says whether the caller must collect the
  walk first (Rust's `sort` decides that by returning its argument untouched): Lean's walk is a
  value threaded through `IO`, with no lazy iterator to wrap.
  `Path::cmp` is `pathCmp`, a pure function so that it can be tested.
-/
namespace Leangrep.Core.Flags

open Leangrep.Ignore (Override OverrideBuilder Types TypesBuilder WalkConfig)

/-- `State`: what `fromLowArgs` needs from the environment. -/
structure State where
  isTerminalStdout : Bool
  stdinConsumed : Bool := false
  cwd : String
  /-- `grep::cli::is_readable_stdin`, asked only when no path is given. -/
  readableStdin : IO Bool := Cli.isReadableStdin

/-- `current_dir`: the working directory, else `$PWD`. -/
def currentDir : ExceptT String IO String := do
  match ← Os.IO.currentDirOs.toBaseIO with
  | .ok cwd => return cwd
  | .error err =>
    if let some cwd ← Os.IO.getEnvOs "PWD" then
      if !cwd.isEmpty then return cwd
    throw s!"failed to get current working directory: {err}\ndid your CWD get deleted?"

/-- `State::new`. -/
def State.new : ExceptT String IO State := do
  let cwd ← currentDir
  Logger.debug "Leangrep.Core.Flags.HiArgs" "SRC/LEAN/CODE/Leangrep/Core/Flags/HiArgs.lean" 72
    s!"read CWD from environment: {cwd}"
  return { isTerminalStdout := ← (← IO.getStdout).isTty, cwd }

/-- `Patterns`. -/
structure Patterns where
  patterns : Array String
  deriving Repr, Inhabited

/-- `Patterns::from_low_args`: the patterns from `-e` and `-f`, deduplicated in order, or
else the first positional argument, which it removes. Returns the updated state (`-f -` uses
up stdin) and `LowArgs` (Rust's `&mut`). -/
def Patterns.fromLowArgs (state : State) (low : LowArgs) :
    ExceptT String IO (Patterns × State × LowArgs) := do
  -- The only way to get patterns is in search mode; otherwise this would steal a path.
  unless low.mode matches .search _ do return (⟨#[]⟩, state, low)
  if low.patterns.isEmpty then
    let some ospat := low.positional[0]?
      | throw "leangrep requires at least one pattern to execute a search"
    -- `into_string`: the text, which is not the OS string when it holds U+10FF80 to U+10FFFF.
    let some pat := Os.toStr? ospat
      | throw "pattern given is not valid UTF-8"
    return (⟨#[pat]⟩, state, { low with positional := low.positional.extract 1 })
  let mut state := state
  let mut seen : Std.HashSet String := {}
  let mut patterns := #[]
  for source in low.patterns do
    let sourced ← match source with
      | .regexp pat => pure #[pat]
      | .file "-" =>
        if state.stdinConsumed then
          throw "error reading -f/--file from stdin: stdin has already been consumed"
        let pats ← ExceptT.mk Cli.patternsFromStdin
        state := { state with stdinConsumed := true }
        pure pats
      | .file path => ExceptT.mk (Cli.patternsFromPath path)
    for pat in sourced do
      unless seen.contains pat do
        seen := seen.insert pat
        patterns := patterns.push pat
  return (⟨patterns⟩, state, { low with patterns := #[] })

/-- `Paths`. -/
structure Paths where
  paths : Array String
  /-- No path was given, so rg chose `./` or `-`. -/
  hasImplicitPath : Bool
  /-- One path that is stdin or not a directory. -/
  isOneFile : Bool
  deriving Repr, BEq, Inhabited

/-- Rust's `{:?}` of a `Mode`, for the log line of `Paths.fromLowArgs`: `Search(Standard)`,
`Files`, `Types`, `Generate(Man)`. -/
private def debugMode : Mode → String
  | .search m => "Search(" ++ (match m with
    | .standard => "Standard" | .filesWithMatches => "FilesWithMatches"
    | .filesWithoutMatch => "FilesWithoutMatch" | .count => "Count"
    | .countMatches => "CountMatches" | .json => "Json") ++ ")"
  | .files => "Files"
  | .types => "Types"
  | .generate g => "Generate(" ++ (match g with
    | .man => "Man" | .completeBash => "CompleteBash" | .completeZsh => "CompleteZsh"
    | .completeFish => "CompleteFish" | .completePowerShell => "CompletePowerShell") ++ ")"

/-- `Paths::from_low_args`: the remaining positional arguments, or else `./` or `-` by the
stdin heuristic. -/
def Paths.fromLowArgs (state : State) (_ : Patterns) (low : LowArgs) :
    ExceptT String IO (Paths × LowArgs) := do
  let mut paths := #[]
  for path in low.positional do
    if state.stdinConsumed && path == "-" then
      throw "error: attempted to read patterns from stdin while also searching stdin"
    paths := paths.push path
  let low := { low with positional := #[] }
  Logger.debug "Leangrep.Core.Flags.HiArgs" "SRC/LEAN/CODE/Leangrep/Core/Flags/HiArgs.lean" 146
    s!"number of paths given to search: {paths.size}"
  if !paths.isEmpty then
    let isOneFile := paths.size == 1 && (paths[0]! == "-" || !(← Os.IO.isDir paths[0]!))
    Logger.debug "Leangrep.Core.Flags.HiArgs" "SRC/LEAN/CODE/Leangrep/Core/Flags/HiArgs.lean" 150
      s!"is_one_file? {isOneFile}"
    return ({ paths, hasImplicitPath := false, isOneFile }, low)
  let isReadableStdin ← state.readableStdin
  let useCwd := !isReadableStdin || state.stdinConsumed || !(low.mode matches .search _)
  Logger.debug "Leangrep.Core.Flags.HiArgs" "SRC/LEAN/CODE/Leangrep/Core/Flags/HiArgs.lean" 155
    s!"using heuristics to determine whether to read from stdin or search ./ \
       (is_readable_stdin={isReadableStdin}, stdin_consumed={state.stdinConsumed}, \
       mode={debugMode low.mode})"
  let (path, isOneFile) ← if useCwd then do
      Logger.debug "Leangrep.Core.Flags.HiArgs" "SRC/LEAN/CODE/Leangrep/Core/Flags/HiArgs.lean" 160
        "heuristic chose to search ./"
      pure ("./", false)
    else do
      Logger.debug "Leangrep.Core.Flags.HiArgs" "SRC/LEAN/CODE/Leangrep/Core/Flags/HiArgs.lean" 164
        "heuristic chose to search stdin"
      pure ("-", true)
  return ({ paths := #[path], hasImplicitPath := true, isOneFile }, low)

/-- `is_only_stdin`. -/
def Paths.isOnlyStdin (self : Paths) : Bool := self.paths.size == 1 && self.paths[0]! == "-"

/-- `BinaryDetection`: for files given explicitly, and for files found by walking. -/
structure BinaryDetection where
  «explicit» : Searcher.BinaryDetection
  «implicit» : Searcher.BinaryDetection
  deriving BEq, Repr, Inhabited

/-- `BinaryDetection::from_low_args`. -/
def BinaryDetection.fromLowArgs (_ : State) (low : LowArgs) : BinaryDetection :=
  let none_ := low.binary == .asText || low.nullData
  let convert := low.binary == .searchAndSuppress
  let «explicit» := if none_ then .none else .convert 0
  let «implicit» := if none_ then .none else if convert then .convert 0 else .quit 0
  { «explicit», «implicit» }

/-- `is_none`. -/
def BinaryDetection.isNone (self : BinaryDetection) : Bool :=
  self.explicit == .none && self.implicit == .none

/-- `types`: the default file types with `--type-*` applied in order. -/
def types (low : LowArgs) : Except String Types := do
  let mut builder := TypesBuilder.new.addDefaults
  for tychange in low.typeChanges do
    match tychange with
    | .clear name => builder := builder.clear name
    | .add d => builder ← (builder.addDef d).mapError (·.toString)
    | .select name => builder := builder.select name
    | .negate name => builder := builder.negate name
  (builder.build).mapError (·.toString)

/-- `globs`: `-g` globs, then `--iglob` globs case-insensitively. -/
def globs (state : State) (low : LowArgs) : Except String Override := do
  if low.globs.isEmpty && low.iglobs.isEmpty then return Override.empty
  let mut builder := OverrideBuilder.new state.cwd
  -- Make all globs case insensitive with `--glob-case-insensitive`.
  if low.globCaseInsensitive then builder := builder.caseInsensitive true
  for glob in low.globs do
    builder ← (builder.add glob).mapError (·.toString)
  -- This only enables case insensitivity for subsequent globs.
  builder := builder.caseInsensitive true
  for glob in low.iglobs do
    builder ← (builder.add glob).mapError (·.toString)
  builder.build.mapError (·.toString)

/-- `stats`: a `Stats` to sum the statistics of every search into, if they are computed. -/
def stats (low : LowArgs) : Option Leangrep.Printer.Stats :=
  match low.mode with
  | .search m => if low.stats || m == .json then some Leangrep.Printer.Stats.new else none
  | _ => none

/-- `take_color_specs`: the default colour specifications, then the user's. -/
def takeColorSpecs (low : LowArgs) : Leangrep.Printer.ColorSpecs :=
  .new (Leangrep.Printer.defaultColorSpecs ++ low.colors)

/-- `HiArgs`: Rust's fields, less those listed in the module header. -/
structure HiArgs where
  binary : BinaryDetection
  boundary : Option BoundaryMode
  buffer : BufferMode
  byteOffset : Bool
  case : CaseMode
  color : ColorChoice
  colors : Leangrep.Printer.ColorSpecs
  column : Bool
  context : ContextMode
  contextSeparator : ContextSeparator
  crlf : Bool
  cwd : String
  dfaSizeLimit : Option Nat
  fieldContextSeparator : FieldContextSeparator
  fieldMatchSeparator : FieldMatchSeparator
  fileSeparator : Option ByteArray
  fixedStrings : Bool
  follow : Bool
  globs : Override
  heading : Bool
  hidden : Bool
  ignoreFileCaseInsensitive : Bool
  ignoreFile : Array String
  includeZero : Bool
  invertMatch : Bool
  isTerminalStdout : Bool
  lineNumber : Bool
  maxColumns : Option Nat
  maxColumnsPreview : Bool
  maxCount : Option Nat
  maxDepth : Option Nat
  maxFilesize : Option Nat
  mode : Mode
  multiline : Bool
  multilineDotall : Bool
  noIgnoreDot : Bool
  noIgnoreExclude : Bool
  noIgnoreFiles : Bool
  noIgnoreGlobal : Bool
  noIgnoreParent : Bool
  noIgnoreVcs : Bool
  noRequireGit : Bool
  noUnicode : Bool
  nullData : Bool
  onlyMatching : Bool
  pathSeparator : Option UInt8
  paths : Paths
  pathTerminator : Option UInt8
  patterns : Patterns
  quiet : Bool
  quitAfterMatch : Bool
  regexSizeLimit : Option Nat
  replace : Option ByteArray
  sort : Option SortMode
  stats : Option Leangrep.Printer.Stats
  stopOnNonmatch : Bool
  threads : Nat
  trim : Bool
  types : Types
  vimgrep : Bool
  withFilename : Bool

namespace HiArgs

/-- `from_low_args`. -/
def fromLowArgs (state : State) (low0 : LowArgs) : ExceptT String IO HiArgs := do
  -- Callers must not convert low-level arguments when a special mode is present.
  if low0.special.isSome then throw "special mode demands short-circuiting"
  -- If the sorting mode isn't supported, bail loudly, before anything else.
  if let some sort := low0.sort then
    match ← ExceptT.lift sort.supported with
    | .error err => throw err
    | .ok () => pure ()
  let low := match low0.mode with
    -- treat `-v --count-matches` as `-v --count`
    | .search .countMatches => if low0.invertMatch then { low0 with mode := .search .count } else low0
    -- treat `-o --count` as `--count-matches`
    | .search .count => if low0.onlyMatching then { low0 with mode := .search .countMatches } else low0
    | _ => low0
  let (patterns, state, low) ← Patterns.fromLowArgs state low
  let (paths, low) ← Paths.fromLowArgs state patterns low

  let binary := BinaryDetection.fromLowArgs state low
  let colors := takeColorSpecs low
  let stats := Flags.stats low
  let types ← liftExcept (Flags.types low)
  let globs ← liftExcept (Flags.globs state low)

  let color := match low.color with
    | .auto => if state.isTerminalStdout then low.color else .never
    | c => c
  let column := low.column.getD low.vimgrep
  let heading := match low.heading with
    | none => !low.vimgrep && state.isTerminalStdout
    | some false => false
    | some true => !low.vimgrep
  let pathTerminator : Option UInt8 := if low.null then some 0 else none
  let quitAfterMatch := stats.isNone && low.quiet
  -- D-009: the port is single-threaded, whatever `-j` says.
  let threads := 1
  Logger.debug "Leangrep.Core.Flags.HiArgs" "SRC/LEAN/CODE/Leangrep/Core/Flags/HiArgs.lean" 327 s!"using {threads} thread(s)"
  let withFilename := low.withFilename.getD (low.vimgrep || !paths.isOneFile)

  let fileSeparator := match low.mode with
    | .search .standard =>
      if heading then some ByteArray.empty
      else match low.context with
        | .limited limited =>
          let (before, after) := limited.get
          if before > 0 || after > 0 then low.contextSeparator.intoBytes else none
        | .passthru => none
    | _ => none

  let lineNumber := low.lineNumber.getD <|
    if low.quiet then false
    else match low.mode with
      | .search .filesWithMatches | .search .filesWithoutMatch
      | .search .count | .search .countMatches => false
      | .search .json => true
      -- Line numbers by default when printing to a terminal for humans, except when only
      -- stdin is searched, so that pipelines work as expected.
      | .search .standard =>
        (state.isTerminalStdout && !paths.isOnlyStdin) || column || low.vimgrep
      | _ => false

  return {
    mode := low.mode, patterns, paths, binary, boundary := low.boundary, buffer := low.buffer,
    byteOffset := low.byteOffset, case := low.case, color, colors, column,
    context := low.context,
    contextSeparator := low.contextSeparator, crlf := low.crlf, cwd := state.cwd,
    dfaSizeLimit := low.dfaSizeLimit, fieldContextSeparator := low.fieldContextSeparator,
    fieldMatchSeparator := low.fieldMatchSeparator, fileSeparator,
    fixedStrings := low.fixedStrings, follow := low.follow, heading, hidden := low.hidden,
    ignoreFile := low.ignoreFile, ignoreFileCaseInsensitive := low.ignoreFileCaseInsensitive,
    includeZero := low.includeZero, invertMatch := low.invertMatch,
    isTerminalStdout := state.isTerminalStdout, lineNumber, maxColumns := low.maxColumns,
    maxColumnsPreview := low.maxColumnsPreview, maxCount := low.maxCount,
    maxDepth := low.maxDepth, maxFilesize := low.maxFilesize, multiline := low.multiline,
    multilineDotall := low.multilineDotall, noIgnoreDot := low.noIgnoreDot,
    noIgnoreExclude := low.noIgnoreExclude, noIgnoreFiles := low.noIgnoreFiles,
    noIgnoreGlobal := low.noIgnoreGlobal, noIgnoreParent := low.noIgnoreParent,
    noIgnoreVcs := low.noIgnoreVcs, noRequireGit := low.noRequireGit,
    noUnicode := low.noUnicode, nullData := low.nullData, onlyMatching := low.onlyMatching,
    globs, pathSeparator := low.pathSeparator, pathTerminator, quiet := low.quiet,
    quitAfterMatch, regexSizeLimit := low.regexSizeLimit, replace := low.replace,
    sort := low.sort, stats, stopOnNonmatch := low.stopOnNonmatch, threads, trim := low.trim,
    types, vimgrep := low.vimgrep, withFilename }
where
  liftExcept {α} (e : Except String α) : ExceptT String IO α := ExceptT.mk (pure e)

/-- `has_implicit_path`: no path was given, so rg chose one. -/
def hasImplicitPath (self : HiArgs) : Bool := self.paths.hasImplicitPath

/-- `suggest_multiline`. -/
def suggestMultiline (msg : String) : String :=
  if (msg.splitOn "the literal").length > 1 && (msg.splitOn "not allowed").length > 1 then
    s!"{msg}

Consider enabling multiline mode with the --multiline flag (or -U for short).
When multiline mode is enabled, new line characters can be matched."
  else msg

/-- `suggest_text`. -/
def suggestText (msg : String) : String :=
  if (msg.splitOn "pattern contains \"\\0\"").length > 1 then
    s!"{msg}

Consider enabling text mode with the --text flag (or -a for short). Otherwise,
binary detection is enabled and matching a NUL byte is impossible."
  else msg

/-- `haystack_builder`. -/
def haystackBuilder (self : HiArgs) : HaystackBuilder :=
  { stripDotPrefix := self.paths.hasImplicitPath }

/-- `matcher_rust`'s builder, before `build_many` (separate so tests can inspect it). -/
def matcherBuilder (self : HiArgs) : GrepRegex.RegexMatcherBuilder := Id.run do
  let mut b := GrepRegex.RegexMatcherBuilder.new
  b := { b with config.multiLine := true, config.unicode := !self.noUnicode,
                config.octal := false, config.fixedStrings := self.fixedStrings }
  b := match self.case with
    | .sensitive => { b with config.caseInsensitive := false }
    | .insensitive => { b with config.caseInsensitive := true }
    | .smart => { b with config.caseSmart := true }
  match self.boundary with
  | some .line => b := { b with config.wholeLine := true }
  | some .word => b := { b with config.word := true }
  | none => pure ()
  if self.multiline then
    b := { b with config.dotMatchesNewLine := self.multilineDotall }
    if self.crlf then b := (b.crlf true).lineTerminator none
  else
    b := { b.lineTerminator (some '\n'.toUInt8) with config.dotMatchesNewLine := false }
    if self.crlf then b := b.crlf true
    if self.nullData then b := b.lineTerminator (some 0)
  if let some limit := self.regexSizeLimit then b := { b with config.sizeLimit := limit }
  if let some limit := self.dfaSizeLimit then b := { b with config.dfaSizeLimit := limit }
  if !self.binary.isNone then b := { b with config.ban := some 0 }
  return b

/-- `matcher` with the default engine (`matcher_rust`; `suggest_other_engine` adds nothing
without PCRE2). -/
def matcher (self : HiArgs) : Except String PatternMatcher :=
  (self.matcherBuilder.buildMany self.patterns.patterns).mapError fun err =>
    suggestText (suggestMultiline (toString err))

/-- `matches_possible`: false when nothing can match, so no search is needed. -/
def matchesPossible (self : HiArgs) : Bool :=
  !(self.patterns.patterns.isEmpty && !self.invertMatch) && self.maxCount != some 0

/-- `path_printer_builder`. -/
def pathPrinterBuilder (self : HiArgs) : Leangrep.Printer.PathPrinterConfig :=
  { colors := self.colors, separator := self.pathSeparator,
    terminator := self.pathTerminator.getD '\n'.toUInt8 }

/-- `printer_standard`'s builder. -/
def printerStandardConfig (self : HiArgs) : Leangrep.Printer.StandardConfig :=
  { byteOffset := self.byteOffset, colors := self.colors, column := self.column,
    heading := self.heading,
    maxColumnsPreview := self.maxColumnsPreview, maxColumns := self.maxColumns,
    onlyMatching := self.onlyMatching, path := self.withFilename,
    pathTerminator := self.pathTerminator, perMatchOneLine := true, perMatch := self.vimgrep,
    replacement := self.replace, separatorContext := self.contextSeparator.intoBytes,
    separatorFieldContext := self.fieldContextSeparator.sep,
    separatorFieldMatch := self.fieldMatchSeparator.sep, separatorPath := self.pathSeparator,
    stats := self.stats.isSome, trimAscii := self.trim,
    separatorSearch := if self.threads == 1 then self.fileSeparator else none }

/-- `printer_summary`'s builder. -/
def printerSummaryConfig (self : HiArgs) (kind : Leangrep.Printer.SummaryKind) : Leangrep.Printer.SummaryConfig :=
  { colors := self.colors, excludeZero := !self.includeZero, kind, path := self.withFilename,
    pathTerminator := self.pathTerminator, separatorField := ":".toUTF8,
    separatorPath := self.pathSeparator, stats := self.stats.isSome }

/-- `printer_json`'s builder (`pretty` and `always_begin_end` are rg's constants). -/
def printerJsonConfig (self : HiArgs) : Leangrep.Printer.JSONConfig :=
  { replacement := self.replace }

/-- `printer`: the printer for a search mode. -/
def printer (self : HiArgs) (searchMode : SearchMode) (wtr : Leangrep.Printer.Output) :
    Except String Core.Printer :=
  let summary (kind : Leangrep.Printer.SummaryKind) :=
    Except.ok (Core.Printer.summary ((self.printerSummaryConfig kind).build wtr))
  if self.quiet then
    match searchMode with
    | .filesWithoutMatch => summary .quietWithoutMatch
    | _ => summary .quietWithMatch
  else match searchMode with
    | .filesWithMatches => summary .pathWithMatch
    | .filesWithoutMatch => summary .pathWithoutMatch
    | .count => summary .count
    | .countMatches => summary .countMatches
    | .json => .ok (.json (self.printerJsonConfig.build wtr))
    | .standard => .ok (.standard (self.printerStandardConfig.build wtr))

/-- `searcher`'s builder (binary detection is set per haystack by the search worker). -/
def searcherConfig (self : HiArgs) : Searcher.Config :=
  let lineTerm : Matcher.LineTerminator :=
    if self.crlf then .crlf else if self.nullData then .byte 0 else .byte '\n'.toUInt8
  let (passthru, before, after) := match self.context with
    | .passthru => (true, 0, 0)
    | .limited limited => let (b, a) := limited.get; (false, b, a)
  { maxMatches := self.maxCount, lineTerm, invertMatch := self.invertMatch,
    lineNumber := self.lineNumber, multiLine := self.multiline,
    stopOnNonmatch := self.stopOnNonmatch, passthru, beforeContext := before,
    afterContext := after }

/-- `searcher`. -/
def searcher (self : HiArgs) : Searcher := self.searcherConfig.build

/-- `search_worker` (the preprocessor and decompression are skip tier). -/
def searchWorker (self : HiArgs) (matcher : PatternMatcher) (searcher : Searcher)
    (printer : Core.Printer) (wtr : Cli.StandardStream) : SearchWorker :=
  ({ config.binaryExplicit := self.binary.explicit,
     config.binaryImplicit := self.binary.implicit } : SearchWorkerBuilder).build matcher searcher printer wtr

/-- `stdout`: a writer for stdout that takes colour or not, buffered by line on a terminal
and by block otherwise, unless a flag says. -/
def stdout (self : HiArgs) : IO Cli.StandardStream :=
  let color := self.color.toTermcolor
  match self.buffer with
  | .auto =>
    if self.isTerminalStdout then Cli.stdoutBufferedLine color
    else Cli.stdoutBufferedBlock color
  | .line => Cli.stdoutBufferedLine color
  | .block => Cli.stdoutBufferedBlock color

/-- `walk_builder`: the walk's options; build it with `globs` and `types`. -/
def walkBuilder (self : HiArgs) : WalkConfig := Id.run do
  let mut b : WalkConfig := { paths := self.paths.paths }
  if !self.noIgnoreFiles then b := { b with ignoreFiles := self.ignoreFile }
  b := b.setMaxDepth self.maxDepth
  b := { b with
    followLinks := self.follow, maxFilesize := self.maxFilesize,
    skipStdout := self.mode matches .search _,
    ignore := {
      hidden := !self.hidden, parents := !self.noIgnoreParent, ignore := !self.noIgnoreDot,
      gitGlobal := !self.noIgnoreVcs && !self.noIgnoreGlobal, gitIgnore := !self.noIgnoreVcs,
      gitExclude := !self.noIgnoreVcs && !self.noIgnoreExclude,
      requireGit := !self.noRequireGit,
      ignoreCaseInsensitive := self.ignoreFileCaseInsensitive },
    currentDir := some self.cwd }
  if !self.noIgnoreDot then
    b := { b with customIgnoreFilenames := b.customIgnoreFilenames.push ".rgignore" }
  if let some sort := self.sort then
    -- Sorting implies one thread, which always holds here (D-009).
    if !sort.reverse && sort.kind == .path then b := { b with sortByFileName := true }
  return b

end HiArgs

/-- A component of a path, as `std::path::Component` has them on Unix. The constructors are in
the order `Component`'s derived `Ord` gives. -/
inductive PathComponent where
  | rootDir | curDir | parentDir | normal (name : String)
  deriving BEq, Repr

/-- `Path::components` on Unix: a leading `/` is `RootDir` (repeated ones count once); empty
components and every `.` are dropped, except a `.` at the very start of a path with no root,
which is `CurDir`; `..` is `ParentDir`. On Windows `\` separates components too. -/
def pathComponents (p : String) : List PathComponent :=
  let p := Os.IO.slashed p
  let parts := p.splitOn "/"
  let lead : List PathComponent :=
    if p.startsWith "/" then [.rootDir] else if parts.head? == some "." then [.curDir] else []
  lead ++ parts.filterMap fun
    | "" | "." => none
    | ".." => some .parentDir
    | name => some (.normal name)

/-- `Path::cmp`: the sequences of components compared one by one, `RootDir < CurDir <
ParentDir < Normal`, `Normal` by bytes (`Os.cmp`: the OS string's, not `String`'s order), a
sequence before every longer one it begins. Not the order of the path's bytes: `a/b` comes
before `a+`. -/
def pathCmp (a b : String) : Ordering :=
  go (pathComponents a) (pathComponents b)
where
  rank : PathComponent → Nat
    | .rootDir => 0 | .curDir => 1 | .parentDir => 2 | .normal _ => 3
  go : List PathComponent → List PathComponent → Ordering
    | [], [] => .eq
    | [], _ :: _ => .lt
    | _ :: _, [] => .gt
    | x :: xs, y :: ys =>
      let o := match x, y with
        | .normal m, .normal n => Os.cmp m n
        | _, _ => compare (rank x) (rank y)
      if o == .eq then go xs ys else o

namespace HiArgs

/-- Whether `sort` reorders the haystacks, so that the walk must be collected first (and every
walk error printed before the first search). Not for no sort, nor `path` ascending, which the
walker already does directory by directory. -/
def sortCollects (self : HiArgs) : Bool :=
  match self.sort with
  | none => false
  | some sort => sort.reverse || sort.kind != .path

/-- `sort` (named `sortHaystacks`: `sort` is the field): the haystacks in the order asked for. `path` descending compares with `pathCmp`;
a time is read from the metadata of `haystack.path` (following links), and a haystack
without one (stdin) comes last ascending and first descending. The sort is stable, so equal
keys keep the walk's order in both directions. `created` never gets here (`supported`
rejected it). -/
def sortHaystacks (self : HiArgs) (haystacks : Array Haystack) : IO (Array Haystack) := do
  let some sort := self.sort | return haystacks
  let attach (get : IO.FS.Metadata → IO.FS.SystemTime) :
      IO (List (Haystack × Option IO.FS.SystemTime)) :=
    haystacks.toList.mapM fun h => do
      let time ← try pure (some (get (← Os.IO.metadata h.path))) catch _ => pure none
      return (h, time)
  -- `List.mergeSort` is stable; the comparison is reversed as a whole, as Rust reverses its.
  let byOrdering {α} (cmp : α → α → Ordering) (xs : List α) : List α :=
    xs.mergeSort fun x y => (if sort.reverse then cmp y x else cmp x y) != .gt
  let timed (get : IO.FS.Metadata → IO.FS.SystemTime) : IO (Array Haystack) := do
    let cmp : Haystack × Option IO.FS.SystemTime → Haystack × Option IO.FS.SystemTime → Ordering
      | (_, some t1), (_, some t2) => compare t1 t2
      | (_, some _), (_, none) => .lt
      | (_, none), (_, some _) => .gt
      | (_, none), (_, none) => .eq
    return ((byOrdering cmp (← attach get)).map (·.1)).toArray
  match sort.kind with
  | .path =>
    if sort.reverse then
      return (byOrdering (fun h1 h2 => pathCmp h1.path h2.path) haystacks.toList).toArray
    else return haystacks
  | .lastModified => timed (·.modified)
  | .lastAccessed => timed (·.accessed)
  -- Not reached: `supported` always rejects `created` (D-027).
  | .created => throw (IO.userError "sorting by creation time isn't supported")

end HiArgs

end Leangrep.Core.Flags
