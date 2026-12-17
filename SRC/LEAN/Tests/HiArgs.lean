import CODE.Leangrep.Core.Flags.Parse
import CODE.Leangrep.Core.Flags.HiArgs
import Tests.Harness
import Tests.Os

/-!
Suite `flags-hiargs` (PLAN.md P9.4): values `HiArgs` derives from combinations of arguments,
path count and terminal state. Each check names the rule of `ripgrep/crates/core/flags/hiargs.rs`
it follows. Rust has no unit tests for `hiargs.rs`; these stand in for them.

Paths: `/` is a directory; `nofile-a`, `nofile-b` do not exist, which `Paths` counts as files
(`!is_dir()`).
-/
namespace Tests.HiArgs
open Leangrep Leangrep.Core.Flags

/-- Parse `args`, then build `HiArgs` with stdout a terminal or not and stdin readable or not. -/
def hi (args : List String) (tty := false) (readable := false) (set : LowArgs → LowArgs := id) :
    IO (Except String HiArgs) := do
  match parseLowRaw args with
  | .error e => return .error s!"parse: {e}"
  | .ok low =>
    let low := set low
    let state : State := { isTerminalStdout := tty, cwd := "/tmp", readableStdin := pure readable }
    (HiArgs.fromLowArgs state low).run

/-- Check one derived value. -/
def derives [BEq α] [Repr α] (rule : String) (args : List String) (field : HiArgs → α)
    (expected : α) (tty := false) (readable := false) (set : LowArgs → LowArgs := id) :
    TestM Unit := do
  let name := s!"{rule} {args} tty={tty} readable={readable}"
  match ← hi args tty readable set with
  | .ok h => checkEq name (field h) expected
  | .error e => fail name s!"unexpected error: {e}"

/-- `derives` for a value made in `IO`. -/
def derivesIO [BEq α] [Repr α] (rule : String) (args : List String) (field : HiArgs → IO α)
    (expected : α) (tty := false) (set : LowArgs → LowArgs := id) : TestM Unit := do
  let name := s!"{rule} {args} tty={tty}"
  match ← hi args tty (set := set) with
  | .ok h => checkEq name (← field h) expected
  | .error e => fail name s!"unexpected error: {e}"

def errors (rule : String) (args : List String) (readable := false) : TestM Unit := do
  match ← hi args (readable := readable) with
  | .ok _ => fail s!"{rule} {args}" "expected an error"
  | .error _ => pass

-- Later-tier flags parse but their `update` waits for Phase 11, so these set fields directly.
def vimgrep (l : LowArgs) : LowArgs := { l with vimgrep := true }
def nullData (l : LowArgs) : LowArgs := { l with nullData := true }
def crlf (l : LowArgs) : LowArgs := { l with crlf := true }

def bytes? (b : Option ByteArray) : Option (List UInt8) := b.map (·.toList)

/-! P11.9a: `Path::cmp`, `SortMode::supported` and `HiArgs::sort`. -/

open Leangrep.Core (Haystack)

def hay (path : String) : Haystack :=
  { dent := { path, fileType := some .file, depth := 1 }, stripDotPrefix := false }

def stdinHay : Haystack := { dent := .stdin, stripDotPrefix := false }

/-- `HiArgs` for `--sort`/`--sortr` `kind`, over `/` (a directory, so nothing is read from stdin). -/
def hiSorted (flag kind : String) : IO HiArgs := do
  match ← hi [flag, kind, "a", "/"] with
  | .ok h => return h
  | .error e => throw (IO.userError s!"hiSorted {flag} {kind}: {e}")

def touch (path : String) (flag : String) (secs : Nat) : IO Unit := do
  discard <| IO.Process.run { cmd := "touch", args := #[flag, "-d", s!"@{secs}", path] }

def sortedPaths (h : HiArgs) (hs : List Haystack) : IO (List String) :=
  return (← h.sortHaystacks hs.toArray).toList.map (·.path)

def runSort : TestM Unit := do
  -- `pathCmp` is `Path::cmp`: the order of components, not of bytes.
  let cmp (a b : String) (expected : Ordering) : TestM Unit :=
    checkEq s!"pathCmp {repr a} {repr b}" (pathCmp a b) expected
  cmp "a+" "a/b" .gt  -- the bytes would say `lt`: `+` is 0x2B and `/` is 0x2F
  cmp "a/b" "a+" .lt
  cmp "a" "a+" .lt
  cmp "a" "a/b" .lt
  cmp "a/b" "a" .gt
  cmp "Z" "a" .lt
  cmp "./b" "a" .lt  -- `CurDir` is before every `Normal`
  cmp "./a" "a" .lt
  cmp "a//b" "a/b" .eq
  cmp "a/./b" "a/b" .eq
  cmp "a/b/" "a/b" .eq
  cmp "a/b/." "a/b" .eq
  cmp "/a" "//a" .eq
  cmp "/./a" "/a" .eq
  cmp "/a" "a" .lt  -- `RootDir` first
  cmp "/a" "./a" .lt
  cmp "./a" "../a" .lt
  cmp "../a" "a" .lt
  cmp ".." "..." .lt  -- `...` is an ordinary name
  cmp "" "" .eq
  cmp "" "a" .lt
  -- P11.15d: a `Normal` component is compared by its bytes, which are not those of the escaped
  -- string: the byte 0x80 (U+10FF80) is below `é` (C3 A9) as a byte and above it as a character.
  let e (l : List UInt8) := Leangrep.Os.decode ⟨l.toArray⟩
  cmp (e [0x78, 0x80]) "xé" .lt
  cmp "xé" (e [0x78, 0x80]) .gt
  cmp (e [0x78, 0x80] ++ "/n") "xé/n" .lt
  cmp (e [0x78, 0xF4, 0x8F, 0xBF, 0xBF]) (e [0x78, 0xFF]) .lt  -- U+10FFFF is below the byte 0xFF
  cmp (e [0x78, 0xF0]) "x😀" .lt  -- 0xF0 alone is a prefix of F0 9F 98 80
  cmp (e [0x78, 0x80] ++ "/z") (e [0x78, 0x80, 0x61] ++ "/a") .lt  -- a component, not a prefix
  cmp "a/b" (e [0x61, 0x80] ++ "/a") .lt
  cmp "." "" .gt
  cmp "." "./" .eq
  cmp "./." "." .eq
  cmp "é" "z" .gt  -- a byte above 0x7F
  cmp "é" "\u00FF" .lt
  cmp "\u00FF" "\u0100" .lt
  cmp "\u0100" "\u00FF" .gt
  cmp "<stdin>" "a" .lt
  checkEq "pathComponents" (pathComponents "/a//./b/../c/") [.rootDir, .normal "a", .normal "b",
    .parentDir, .normal "c"]
  checkEq "pathComponents ./" (pathComponents "./a/.") [.curDir, .normal "a"]
  checkEq "pathComponents a/./b" (pathComponents "a/./b") [.normal "a", .normal "b"]
  checkEq "pathComponents empty" (pathComponents "") []

  -- `SortMode::supported`: `created` is never available (D-027).
  for kind in [SortModeKind.path, .lastModified, .lastAccessed] do
    checkEq s!"supported {repr kind}" (← ({ reverse := false, kind } : SortMode).supported).toBool true
  -- P11.15d: the executable's metadata is read by bytes, so one at a path that is not UTF-8 is fine
  -- (`foo\xffbar` of `Tests.Os`'s fixture stands for it), and one that is missing is the error.
  Tests.Os.withFixture fun dir => do
    for kind in [SortModeKind.lastModified, .lastAccessed] do
      checkEq s!"supported {repr kind}, the executable at a path that is not UTF-8"
        (← ({ reverse := false, kind } : SortMode).supported (Tests.Os.at_ dir Tests.Os.nameFoo)).toBool true
      match ← ({ reverse := false, kind } : SortMode).supported (Tests.Os.at_ dir Tests.Os.nameMissing) with
      | .ok () => fail s!"supported {repr kind}, a missing executable" "expected an error"
      | .error e => check s!"supported {repr kind}, a missing executable" (e.startsWith "sorting by ") e
  match ← ({ reverse := false, kind := .created } : SortMode).supported with
  | .ok () => fail "supported created" "expected an error"
  | .error e =>
    checkEq "supported created" e "sorting by creation time isn't supported: leangrep does not read creation times"
  -- `from_low_args` checks it before anything else; `--sort path` and the times pass.
  errors "supported" ["--sort", "created", "a", "/"]
  errors "supported" ["--sortr", "created", "a", "/"]
  errors "supported" ["--sort-files", "--sort", "created", "a", "/"]
  for flag in ["--sort", "--sortr"] do
    for kind in ["path", "modified", "accessed", "none"] do
      match ← hi [flag, kind, "a", "/"] with
      | .ok _ => pass
      | .error e => fail s!"{flag} {kind}" s!"unexpected error: {e}"
  match ← hi ["--sort", "created", "a", "/"] with
  | .error e => check "supported text" (e.startsWith "sorting by creation time isn't supported") e
  | .ok _ => fail "supported text" "expected an error"

  -- `sortCollects`: only a sort that reorders the walk collects it.
  for (args, expected) in [(["a", "/"], false), (["--sort", "none", "a", "/"], false),
      (["--sort", "path", "a", "/"], false), (["--sort-files", "a", "/"], false),
      (["--sortr", "path", "a", "/"], true), (["--sort", "modified", "a", "/"], true),
      (["--sortr", "modified", "a", "/"], true), (["--sort", "accessed", "a", "/"], true),
      (["--sortr", "accessed", "a", "/"], true)] do
    derives "sortCollects" args (·.sortCollects) expected

  -- `sortHaystacks`.
  let names := ["Z", "a/b", "a+", "b/c"]
  checkEq "sort none" (← sortedPaths (← hiSorted "--sort" "none") (names.map hay)) names
  checkEq "sort path ascending leaves the walk's order"
    (← sortedPaths (← hiSorted "--sort" "path") (names.map hay)) names
  checkEq "sortr path" (← sortedPaths (← hiSorted "--sortr" "path") (names.map hay))
    ["b/c", "a+", "a/b", "Z"]
  -- Equal under `Path::cmp`, so stable: the walk's order stays.
  checkEq "sortr path ties" (← sortedPaths (← hiSorted "--sortr" "path")
    (["a//b", "a/b", "b", "a/./b"].map hay)) ["b", "a//b", "a/b", "a/./b"]
  let td ← IO.FS.createTempDir
  try
    let f (n : String) : String := (td / n).toString
    for n in ["a", "b", "c", "d", "e"] do IO.FS.writeFile (f n) "x\n"
    let times := [("a", 300), ("b", 100), ("c", 200), ("d", 100), ("e", 200)]
    for (n, t) in times do
      touch (f n) "-m" t
      touch (f n) "-a" (1000 - t)
    let walk := ["a", "b", "c", "d", "e"].map (hay <| f ·)
    let back (ps : List String) : List String := ps.map fun p => (p.drop (td.toString.length + 1)).toString
    let order (flag kind : String) (hs : List Haystack) : IO (List String) := do
      return back (← sortedPaths (← hiSorted flag kind) hs)
    -- Ascending: by time, ties in the walk's order, what has no metadata last.
    checkEq "sort modified"
      ((← order "--sort" "modified" (walk ++ [stdinHay, hay (f "none")])).take 5)
      ["b", "d", "c", "e", "a"]
    checkEq "sort modified, no metadata last"
      ((← sortedPaths (← hiSorted "--sort" "modified") (walk ++ [stdinHay, hay (f "none")])).drop 5)
      ["<stdin>", f "none"]
    -- Descending reverses the whole ordering, but not the order of ties.
    checkEq "sortr modified, no metadata first"
      ((← sortedPaths (← hiSorted "--sortr" "modified") (walk ++ [stdinHay, hay (f "none")])).take 2)
      ["<stdin>", f "none"]
    checkEq "sortr modified"
      (← order "--sortr" "modified" walk) ["a", "c", "e", "b", "d"]
    -- `accessed` was set to `1000 - t`: the reverse of the modification order.
    checkEq "sort accessed" (← order "--sort" "accessed" walk) ["a", "c", "e", "b", "d"]
    checkEq "sortr accessed" (← order "--sortr" "accessed" walk) ["b", "d", "c", "e", "a"]
    checkEq "sort accessed, stdin" (← sortedPaths (← hiSorted "--sort" "accessed") [stdinHay, hay (f "a")])
      [f "a", "<stdin>"]
    checkEq "sortr accessed, stdin" (← sortedPaths (← hiSorted "--sortr" "accessed") [hay (f "a"), stdinHay])
      ["<stdin>", f "a"]
    -- A link is followed, as `Path::metadata` does.
    let _ ← IO.Process.run { cmd := "ln", args := #["-s", f "b", f "link"] }
    checkEq "sort modified follows links" (← order "--sort" "modified" [hay (f "a"), hay (f "link")])
      ["link", "a"]
    -- An empty walk.
    checkEq "sort modified of nothing" (← order "--sort" "modified" []) []
  finally IO.FS.removeDirAll td

def run : TestM Unit := do
  -- `heading`: default is "stdout is a terminal and not --vimgrep".
  derives "heading" ["a", "/"] (·.heading) true (tty := true)
  derives "heading" ["a", "/"] (·.heading) false
  derives "heading" ["--heading", "a", "/"] (·.heading) true
  derives "heading" ["--no-heading", "a", "/"] (·.heading) false (tty := true)
  derives "heading" ["--heading", "a", "/"] (·.heading) false (tty := true) (set := vimgrep)

  -- `color`: `auto` becomes `never` when stdout is not a terminal.
  derives "color" ["a"] (·.color) .never
  derives "color" ["a"] (·.color) .auto (tty := true)
  derives "color" ["a"] (·.color) .always (set := ({ · with color := .always }))
  derives "color" ["--color=always", "a"] (·.color) .always
  derives "color" ["--color=ansi", "a"] (·.color) .ansi
  derives "color" ["--color=never", "a"] (·.color) .never (tty := true)
  -- `-p` is `--color=always --heading --line-number`.
  derives "pretty" ["-p", "a"] (fun h => (h.color, h.heading, h.lineNumber)) (.always, true, true)

  -- `colors` (`take_color_specs`): the default specifications, then the user's, and every
  -- printer gets them.
  derives "colors" ["a"] (·.colors) Printer.ColorSpecs.defaultWithColor
  let userColors := ["--colors", "match:none", "--colors", "path:fg:blue", "--colors",
    "column:style:bold", "a"]
  let merged : Printer.ColorSpecs := {
    path := { fg := some .blue }, line := { fg := some .green }, column := { bold := true } }
  derives "colors" userColors (·.colors) merged
  derives "printer_standard colors" userColors (·.printerStandardConfig.colors) merged
  derives "printer_summary colors" userColors (·.printerSummaryConfig .count |>.colors) merged
  derives "path_printer_builder colors" userColors (·.pathPrinterBuilder.colors) merged

  -- `column`: `low.column.unwrap_or(low.vimgrep)`.
  derives "column" ["a"] (·.column) false
  derives "column" ["a"] (·.column) true (set := vimgrep)
  derives "column" ["--no-column", "a"] (·.column) false (set := vimgrep)

  -- `line_number`: on a terminal for standard search, except when only stdin is searched;
  -- also with `--column`/`--vimgrep`; never for -q, -l, -L, -c, --count-matches.
  derives "line_number" ["a", "/"] (·.lineNumber) true (tty := true)
  derives "line_number" ["a", "/"] (·.lineNumber) false
  derives "line_number" ["a"] (·.lineNumber) false (tty := true) (readable := true)
  derives "line_number" ["a"] (·.lineNumber) true (tty := true)
  derives "line_number" ["a", "-"] (·.lineNumber) false (tty := true)
  derives "line_number" ["--column", "a", "/"] (·.lineNumber) true
  derives "line_number" ["a", "/"] (·.lineNumber) true (set := vimgrep)
  derives "line_number" ["-c", "a", "/"] (·.lineNumber) false (tty := true)
  derives "line_number" ["-l", "a", "/"] (·.lineNumber) false (tty := true)
  derives "line_number" ["-q", "a", "/"] (·.lineNumber) false (tty := true)
  derives "line_number" ["-N", "a", "/"] (·.lineNumber) false (tty := true)
  derives "line_number" ["-n", "a", "/"] (·.lineNumber) true
  derives "line_number" ["--json", "a", "/"] (·.lineNumber) true

  -- `Paths::from_low_args`: explicit paths; otherwise stdin if readable in search mode, else ./
  derives "paths" ["a", "nofile-a", "/"] (·.paths)
    { paths := #["nofile-a", "/"], hasImplicitPath := false, isOneFile := false }
  derives "paths" ["a", "nofile-a"] (·.paths)
    { paths := #["nofile-a"], hasImplicitPath := false, isOneFile := true }
  derives "paths" ["a", "/"] (·.paths) { paths := #["/"], hasImplicitPath := false, isOneFile := false }
  derives "paths" ["a", "-"] (·.paths) { paths := #["-"], hasImplicitPath := false, isOneFile := true }
  derives "paths" ["a"] (·.paths) { paths := #["./"], hasImplicitPath := true, isOneFile := false }
  derives "paths" ["a"] (·.paths) { paths := #["-"], hasImplicitPath := true, isOneFile := true }
    (readable := true)
  derives "paths" ["--files"] (·.paths) { paths := #["./"], hasImplicitPath := true, isOneFile := false }
    (readable := true)
  derives "paths" ["--files", "a"] (·.paths.paths) #["a"]
  derives "is_only_stdin" ["a"] (·.paths.isOnlyStdin) true (readable := true)

  -- `Patterns::from_low_args`: the first positional unless -e; -e patterns deduplicated.
  derives "patterns" ["a", "b"] (·.patterns.patterns) #["a"]
  derives "patterns" ["-e", "x", "-e", "y", "-e", "x", "a"] (·.patterns.patterns) #["x", "y"]
  derives "patterns" ["-e", "x", "a"] (·.paths.paths) #["a"]
  derives "patterns" ["--files", "a"] (·.patterns.patterns) #[]
  errors "patterns" []
  errors "patterns" ["-n"] (readable := true)

  -- `with_filename`: `low.with_filename.unwrap_or(vimgrep || !is_one_file)`.
  derives "with_filename" ["a", "nofile-a"] (·.withFilename) false
  derives "with_filename" ["a", "nofile-a", "nofile-b"] (·.withFilename) true
  derives "with_filename" ["a", "/"] (·.withFilename) true
  derives "with_filename" ["a"] (·.withFilename) true
  derives "with_filename" ["a"] (·.withFilename) false (readable := true)
  derives "with_filename" ["-H", "a", "nofile-a"] (·.withFilename) true
  derives "with_filename" ["a", "nofile-a"] (·.withFilename) true (set := vimgrep)
  derives "with_filename" ["-I", "a", "/"] (·.withFilename) false

  -- Mode rewrites: `-v --count-matches` is `--count`; `-o --count` is `--count-matches`.
  derives "mode" ["-v", "--count-matches", "a"] (·.mode) (.search .count)
  derives "mode" ["-o", "-c", "a"] (·.mode) (.search .countMatches)
  derives "mode" ["-c", "a"] (·.mode) (.search .count)

  -- `file_separator`: empty with headings; the context separator with context; else none.
  derives "file_separator" ["a", "/"] (bytes? ·.fileSeparator) (some []) (tty := true)
  derives "file_separator" ["a", "/"] (bytes? ·.fileSeparator) none
  derives "file_separator" ["-A1", "a", "/"] (bytes? ·.fileSeparator) (some "--".toUTF8.toList)
  derives "file_separator" ["-C0", "a", "/"] (bytes? ·.fileSeparator) none
  derives "file_separator" ["-A1", "a", "/"] (bytes? ·.fileSeparator) none
    (set := ({ · with contextSeparator := .disabled }))
  derives "file_separator" ["--passthru", "a", "/"] (bytes? ·.fileSeparator) none
  derives "file_separator" ["-l", "a", "/"] (bytes? ·.fileSeparator) none (tty := true)
  derives "file_separator" ["-A1", "a", "/"] (bytes? ·.printerStandardConfig.separatorSearch)
    (some "--".toUTF8.toList)

  -- `path_terminator`, `quit_after_match`, `matches_possible`.
  derives "path_terminator" ["a"] (·.pathTerminator) (some 0) (set := ({ · with null := true }))
  derives "path_terminator" ["a"] (·.pathTerminator) none
  derives "path_printer" ["a"] (·.pathPrinterBuilder.terminator) 0 (set := ({ · with null := true }))
  derives "quit_after_match" ["-q", "a"] (·.quitAfterMatch) true
  derives "quit_after_match" ["-q", "a"] (·.quitAfterMatch) false (set := ({ · with stats := true }))
  derives "matches_possible" ["-m0", "a"] (·.matchesPossible) false
  derives "matches_possible" ["a"] (·.matchesPossible) true

  -- `BinaryDetection::from_low_args`.
  derives "binary" ["a"] (·.binary) { «explicit» := .convert 0, «implicit» := .quit 0 }
  derives "binary" ["--binary", "a"] (·.binary) { «explicit» := .convert 0, «implicit» := .convert 0 }
  derives "binary" ["-a", "a"] (·.binary) { «explicit» := .none, «implicit» := .none }
  derives "binary" ["a"] (set := nullData) (·.binary) { «explicit» := .none, «implicit» := .none }

  -- `matcher_rust`: NUL banned unless binary detection is off; case and boundary modes.
  derives "matcher_rust" ["a"] (·.matcherBuilder.config.ban) (some 0)
  derives "matcher_rust" ["-a", "a"] (·.matcherBuilder.config.ban) none
  derives "matcher_rust" ["-S", "a"] (·.matcherBuilder.config.caseSmart) true
  derives "matcher_rust" ["-i", "a"] (·.matcherBuilder.config.caseInsensitive) true
  derives "matcher_rust" ["-x", "a"] (·.matcherBuilder.config.wholeLine) true
  derives "matcher_rust" ["-w", "a"] (·.matcherBuilder.config.word) true
  derives "matcher_rust" ["a"] (·.matcherBuilder.config.lineTerminator) (some (.byte 10))
  derives "matcher_rust" ["a"] (·.matcherBuilder.config.lineTerminator) (some (.byte 0)) (set := nullData)
  derives "matcher_rust" ["a"] (·.matcherBuilder.config.lineTerminator) (some .crlf) (set := crlf)
  derives "matcher_rust" ["a"] (·.matcher.isOk) true
  derives "suggest_multiline" ["\\n"]
    (fun h => match h.matcher with
      | .error e => (e.splitOn "--multiline").length > 1
      | .ok _ => false) true
  derives "suggest_text" ["\\x00"]
    (fun h => match h.matcher with
      | .error e => (e.splitOn "--text").length > 1
      | .ok _ => false) true

  -- `searcher`: context, passthru, line terminator.
  derives "searcher" ["-A2", "-B1", "a"] (fun h => (h.searcherConfig.beforeContext,
    h.searcherConfig.afterContext)) (1, 2)
  derives "searcher" ["--passthru", "a"] (·.searcherConfig.passthru) true
  derives "searcher" ["a"] (·.searcherConfig.lineTerm) (.byte 0) (set := nullData)
  derives "searcher" ["a"] (·.searcherConfig.lineTerm) .crlf (set := crlf)
  derives "searcher" ["-m3", "a"] (·.searcherConfig.maxMatches) (some 3)

  -- `printer`: summary kinds by mode, and quiet.
  let kind (mode : SearchMode) (h : HiArgs) : String :=
    match h.printer mode {} with
    | .ok (.summary s) => reprStr s.config.kind
    | .ok (.standard _) => "standard"
    | .ok (.json _) => "json"
    | .error _ => "error"
  derives "printer" ["-l", "a"] (fun h => kind .filesWithMatches h) (reprStr Printer.SummaryKind.pathWithMatch)
  derives "printer" ["-q", "--files-without-match", "a"] (fun h => kind .filesWithoutMatch h)
    (reprStr Printer.SummaryKind.quietWithoutMatch)
  derives "printer" ["-q", "a"] (fun h => kind .standard h) (reprStr Printer.SummaryKind.quietWithMatch)
  derives "printer" ["a"] (fun h => kind .standard h) "standard"
  derives "printer" ["--json", "a"] (fun h => kind .json h) "json"
  derives "printer" ["--json", "-q", "a"] (fun h => kind .json h) (reprStr Printer.SummaryKind.quietWithMatch)
  derives "printer_json" ["--json", "-r", "x", "a"] (·.printerJsonConfig.replacement.map (·.toList)) (some "x".toUTF8.toList)
  derives "printer_json" ["--json", "a"] (·.printerJsonConfig.replacement.isNone) true
  derives "printer_json" ["--json", "a"] (·.printerJsonConfig.alwaysBeginEnd) false
  -- `--json` always computes statistics, and so never quits after the first match.
  derives "stats" ["--json", "a"] (·.stats.isSome) true
  derives "quit_after_match" ["--json", "-q", "a"] (·.quitAfterMatch) false
  derives "printer_summary" ["-c", "a"] (set := ({ · with includeZero := true })) (·.printerSummaryConfig .count |>.excludeZero) false

  -- `stdout`: line buffered on a terminal, block buffered otherwise, unless asked.
  let lineBuffered (h : HiArgs) : IO Bool := (·.lineBuffered) <$> h.stdout
  derivesIO "stdout" ["a"] lineBuffered true (tty := true)
  derivesIO "stdout" ["a"] lineBuffered false
  derivesIO "stdout" ["a"] lineBuffered true (set := ({ · with buffer := .line }))
  -- It takes colour as `--color` says. (`auto` on a terminal asks the environment, which
  -- suite `printer-color` covers: `should_attempt_color`.)
  let ansi (h : HiArgs) : IO Bool := (·.ansi) <$> h.stdout
  derivesIO "stdout colour" ["a"] ansi false
  derivesIO "stdout colour" ["--color=never", "a"] ansi false (tty := true)
  derivesIO "stdout colour" ["--color=always", "a"] ansi true
  derivesIO "stdout colour" ["--color=ansi", "a"] ansi true
  derivesIO "stdout colour" ["-p", "a"] ansi true

  -- `walk_builder`.
  derives "walk_builder" ["--hidden", "a"] (·.walkBuilder.ignore.hidden) false
  derives "walk_builder" ["--no-ignore-vcs", "a"] (fun h =>
    (h.walkBuilder.ignore.gitIgnore, h.walkBuilder.ignore.gitGlobal, h.walkBuilder.ignore.gitExclude))
    (false, false, false)
  derives "walk_builder" ["a"] (·.walkBuilder.customIgnoreFilenames) #[".rgignore"]
  derives "walk_builder" ["--no-ignore-dot", "a"] (·.walkBuilder.customIgnoreFilenames) #[]
  derives "walk_builder" ["a"] (·.walkBuilder.skipStdout) true
  derives "walk_builder" ["--files"] (·.walkBuilder.skipStdout) false
  derives "walk_builder" ["-uu", "a"] (·.walkBuilder.ignore.hidden) false
  derives "walk_builder" ["--max-depth", "2", "a"] (·.walkBuilder.maxDepth) (some 2)
  derives "walk_builder" ["a"] (·.walkBuilder.sortByFileName) true
    (set := ({ · with sort := some { reverse := false, kind := .path } }))
  derives "walk_builder" ["a"] (·.walkBuilder.sortByFileName) false
    (set := ({ · with sort := some { reverse := true, kind := .path } }))

  -- `types` and `globs`: errors surface, selections apply.
  derives "types" ["-trust", "a"] (·.types.len) 1
  errors "types" ["-tnosuchtype", "a"]
  derives "globs" ["-g", "*.rs", "a"] (·.globs.numWhitelists) 1
  errors "globs" ["-g", "a[", "a"]

  -- `Cli.closeOnExec` (P10R.6) on `/proc/self/fdinfo/0` as measured for each kind of stdin.
  -- Only the first, a descriptor the runtime opened because stdin was closed, has the flag.
  for (kind, flags, expected) in [("closed (libuv's epoll)", "02000002", true),
      ("pipe", "00", false), ("socket", "02", false), ("file or /dev/null", "0100000", false),
      ("file, append", "0502001", false)] do
    checkEq s!"closeOnExec {kind}"
      (Cli.closeOnExec s!"pos:\t0\nflags:\t{flags}\nmnt_id:\t19\nino:\t1087\n") expected
  checkEq "closeOnExec no flags line" (Cli.closeOnExec "pos:\t0\n") false
  -- The test driver's own stdin is inherited, whatever it is.
  checkEq "closedAtStart 0" (← Cli.closedAtStart 0) false

  -- P11.9a.
  runSort

end Tests.HiArgs
