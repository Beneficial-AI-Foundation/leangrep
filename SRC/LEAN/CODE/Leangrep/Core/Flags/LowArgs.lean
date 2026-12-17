import CODE.Leangrep.Printer.Color
import CODE.Leangrep.Cli.Escape
import CODE.Leangrep.Os
import CODE.Leangrep.Os.IO

/-!
Port of `ripgrep/crates/core/flags/lowargs.rs`: the low-level arguments, one field per flag,
filled in by each flag's `update` (`Defs.lean`) as the parser (`Parse.lean`) meets it.

Deliberate differences from the Rust:

- Fields of skip-tier flags (SCOPE.md) are left out, since nothing can set them: `encoding`,
  `engine`, `hostname_bin`, `hyperlink_format`, `one_file_system`, `pre`, `pre_glob`,
  `search_zip`. So are `EncodingMode` and `EngineChoice`. `--hyperlink-format`'s two accepted
  values (A-20) are both Rust's empty format, the default, so its field is not needed either.
- Positional arguments, flag values and the separators' input are OS strings (`Leangrep.Os`:
  D-008 as amended by A-18), as Rust's are `OsStr`s. The separators' `new` fails as Rust's does,
  with "separator must be valid UTF-8 (use escape sequences to provide a separator that is not
  valid UTF-8)", for a value `Os.toStr?` rejects.
- `SortMode::supported` is in `IO` and returns its error as an `Except` value. It reads the
  metadata of `/proc/self/exe` (Linux only, D-014; by bytes, through `Os.IO`, so an executable at
  a path that is not UTF-8 works: `IO.appPath` is lossy) where Rust reads `current_exe()`'s, which
  is that link's target (a deleted executable is the one case that differs). Lean's `IO.FS.Metadata` has no
  creation time, so `created` is always refused (D-027). The reason is leangrep's own: Rust's
  ("creation time is not available on this platform currently") would blame the system, which may well
  keep creation times (rg sorts by them on macOS, on Windows, and on Linux where it can read a birth
  time: D-027).
-/
namespace Leangrep.Core.Flags

inductive SpecialMode where
  | helpShort | helpLong | versionShort | versionLong | versionPCRE2
  deriving Repr, BEq, Inhabited

inductive SearchMode where
  | standard | filesWithMatches | filesWithoutMatch | count | countMatches | json
  deriving Repr, BEq, Inhabited

inductive GenerateMode where
  | man | completeBash | completeZsh | completeFish | completePowerShell
  deriving Repr, BEq, Inhabited

inductive Mode where
  | search (mode : SearchMode)
  | files
  | types
  | generate (mode : GenerateMode)
  deriving Repr, BEq

instance : Inhabited Mode := ⟨.search .standard⟩

/-- `Mode::update`. Rust's comment says a search mode cannot override a non-search mode, but
both of its branches assign, so the new mode always wins; ported as written. -/
def Mode.update (_self new : Mode) : Mode := new

inductive BinaryMode where
  | auto | searchAndSuppress | asText
  deriving Repr, BEq, Inhabited

inductive BoundaryMode where
  | line | word
  deriving Repr, BEq, Inhabited

inductive BufferMode where
  | auto | line | block
  deriving Repr, BEq, Inhabited

inductive CaseMode where
  | sensitive | insensitive | smart
  deriving Repr, BEq, Inhabited

inductive ColorChoice where
  | never | auto | always | ansi
  deriving Repr, BEq

instance : Inhabited ColorChoice := ⟨.auto⟩

/-- `to_termcolor`. -/
def ColorChoice.toTermcolor : ColorChoice → Termcolor.ColorChoice
  | .never => .never
  | .auto => .auto
  | .always => .always
  | .ansi => .alwaysAnsi

structure ContextModeLimited where
  before : Option Nat := none
  after : Option Nat := none
  both : Option Nat := none
  deriving Repr, BEq, Inhabited

/-- `ContextModeLimited::get`: `--before` and `--after` always override `--context`,
wherever they appear. -/
def ContextModeLimited.get (c : ContextModeLimited) : Nat × Nat :=
  let (b, a) := (c.both.map fun n => (n, n)).getD (0, 0)
  (c.before.getD b, c.after.getD a)

inductive ContextMode where
  | passthru
  | limited (limited : ContextModeLimited)
  deriving Repr, BEq

instance : Inhabited ContextMode := ⟨.limited {}⟩

namespace ContextMode

def setBefore (self : ContextMode) (lines : Nat) : ContextMode :=
  match self with
  | .passthru => .limited { before := some lines }
  | .limited l => .limited { l with before := some lines }

def setAfter (self : ContextMode) (lines : Nat) : ContextMode :=
  match self with
  | .passthru => .limited { after := some lines }
  | .limited l => .limited { l with after := some lines }

def setBoth (self : ContextMode) (lines : Nat) : ContextMode :=
  match self with
  | .passthru => .limited { both := some lines }
  | .limited l => .limited { l with both := some lines }

/-- Rust's test-only `get_limited`; `none` for passthru, where Rust panics. -/
def getLimited? : ContextMode → Option (Nat × Nat)
  | .passthru => none
  | .limited l => some l.get

end ContextMode

/-- `none` when disabled (`--no-context-separator`). -/
structure ContextSeparator where
  sep : Option ByteArray := some "--".toUTF8
  deriving Inhabited

/-- The message of the three separators' `new` for a value that is not UTF-8. -/
def separatorNotUtf8 : String :=
  "separator must be valid UTF-8 (use escape sequences to provide a separator that is not \
   valid UTF-8)"

/-- The separator `os`, with its escape sequences unescaped. -/
def ContextSeparator.new (os : String) : Except String ContextSeparator :=
  match Os.toStr? os with
  | some s => .ok { sep := some (Cli.unescape s) }
  | none => .error separatorNotUtf8
def ContextSeparator.disabled : ContextSeparator := { sep := none }
def ContextSeparator.intoBytes (s : ContextSeparator) : Option ByteArray := s.sep

structure FieldContextSeparator where
  sep : ByteArray := "-".toUTF8
  deriving Inhabited

structure FieldMatchSeparator where
  sep : ByteArray := ":".toUTF8
  deriving Inhabited

def FieldContextSeparator.new (os : String) : Except String FieldContextSeparator :=
  match Os.toStr? os with
  | some s => .ok { sep := Cli.unescape s }
  | none => .error separatorNotUtf8

def FieldMatchSeparator.new (os : String) : Except String FieldMatchSeparator :=
  match Os.toStr? os with
  | some s => .ok { sep := Cli.unescape s }
  | none => .error separatorNotUtf8

inductive LoggingMode where
  | debug | trace
  deriving Repr, BEq, Inhabited

inductive MmapMode where
  | auto | alwaysTryMmap | never
  deriving Repr, BEq, Inhabited

inductive PatternSource where
  | regexp (pattern : String)
  | file (path : String)
  deriving Repr, BEq, Inhabited

inductive SortModeKind where
  | path | lastModified | lastAccessed | created
  deriving Repr, BEq, Inhabited

structure SortMode where
  reverse : Bool
  kind : SortModeKind
  deriving Repr, BEq, Inhabited

/-- `SortMode::supported`: whether this system can sort by the chosen criterion; if not, the
error says why. The times are read from the metadata of the running executable, as a check
that the file system keeps them. -/
def SortMode.supported (self : SortMode) (exe : String := Os.IO.selfExe) :
    IO (Except String Unit) := do
  let probe (what : String) : IO (Except String Unit) := do
    match ← (do let _ ← Os.IO.metadata exe : IO Unit).toBaseIO with
    | .ok () => return .ok ()
    | .error err => return .error s!"sorting by {what} isn't supported: {err}"
  match self.kind with
  | .path => return .ok ()
  | .lastModified => probe "last modified"
  | .lastAccessed => probe "last accessed"
  -- ponytail: `IO.FS.Metadata` has no creation time, so this never succeeds; `statx` through
  -- FFI would give one (D-027, a TESTING.md "Known divergences" row).
  | .created =>
    return .error "sorting by creation time isn't supported: leangrep does not read creation times"

inductive TypeChange where
  | clear (name : String)
  | add (def_ : String)
  | select (name : String)
  | negate (name : String)
  deriving Repr, BEq, Inhabited

/-- `LowArgs`: Rust's fields in Rust's order (essential ones first, the rest sorted). -/
structure LowArgs where
  -- Essential arguments.
  special : Option SpecialMode := none
  mode : Mode := default
  positional : Array String := #[]
  patterns : Array PatternSource := #[]
  -- Everything else, sorted lexicographically.
  binary : BinaryMode := .auto
  boundary : Option BoundaryMode := none
  buffer : BufferMode := .auto
  byteOffset : Bool := false
  case : CaseMode := .sensitive
  color : ColorChoice := .auto
  colors : Array Printer.UserColorSpec := #[]
  column : Option Bool := none
  context : ContextMode := default
  contextSeparator : ContextSeparator := {}
  crlf : Bool := false
  dfaSizeLimit : Option Nat := none
  fieldContextSeparator : FieldContextSeparator := {}
  fieldMatchSeparator : FieldMatchSeparator := {}
  fixedStrings : Bool := false
  follow : Bool := false
  globCaseInsensitive : Bool := false
  globs : Array String := #[]
  heading : Option Bool := none
  hidden : Bool := false
  iglobs : Array String := #[]
  ignoreFile : Array String := #[]
  ignoreFileCaseInsensitive : Bool := false
  includeZero : Bool := false
  invertMatch : Bool := false
  lineNumber : Option Bool := none
  logging : Option LoggingMode := none
  maxColumns : Option Nat := none
  maxColumnsPreview : Bool := false
  maxCount : Option Nat := none
  maxDepth : Option Nat := none
  maxFilesize : Option Nat := none
  mmap : MmapMode := .auto
  multiline : Bool := false
  multilineDotall : Bool := false
  noConfig : Bool := false
  noIgnoreDot : Bool := false
  noIgnoreExclude : Bool := false
  noIgnoreFiles : Bool := false
  noIgnoreGlobal : Bool := false
  noIgnoreMessages : Bool := false
  noIgnoreParent : Bool := false
  noIgnoreVcs : Bool := false
  noMessages : Bool := false
  noRequireGit : Bool := false
  noUnicode : Bool := false
  null : Bool := false
  nullData : Bool := false
  onlyMatching : Bool := false
  pathSeparator : Option UInt8 := none
  quiet : Bool := false
  regexSizeLimit : Option Nat := none
  replace : Option ByteArray := none
  sort : Option SortMode := none
  stats : Bool := false
  stopOnNonmatch : Bool := false
  threads : Option Nat := none
  trim : Bool := false
  typeChanges : Array TypeChange := #[]
  unrestricted : Nat := 0
  vimgrep : Bool := false
  withFilename : Option Bool := none
  /-- Not in Rust: each skip-tier flag given, as written (`--pre`, `-z`), in
  order. `checkSupported` (Parse.lean) rejects a non-empty list. -/
  unsupported : Array String := #[]
  deriving Inhabited

end Leangrep.Core.Flags
