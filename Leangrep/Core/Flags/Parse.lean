import Std.Data.HashMap
import Leangrep.Lexopt
import Leangrep.Core.Flags.Defs
import Leangrep.Core.Flags.HiArgs
import Leangrep.Core.Flags.Config
import Leangrep.Core.Messages

/-!
Port of `ripgrep/crates/core/flags/parse.rs`: command-line arguments to `LowArgs`.

Deliberate differences from the Rust:

- Errors are `String`. anyhow's `context` is written as `"<context>: <cause>"`, its `{:#}`
  form (D-015 compares no error text).
- The parser is a top-level constant, built once like Rust's `OnceLock`.
- `checkSupported` is not in Rust: see its doc comment.
- `parse` and `parse_low` take the arguments (Rust reads them from the process) and run in
  `IO`. `parse_low` ends with `checkSupported`. `set_log_levels` only sets the message flags
  (logging is P11.12).
- Not yet ported: `suggest`, `find_similar_names`, `jaccard_index`, `ngrams` (the "similar
  flags" hint after an unrecognised long flag, P11.12).
-/
namespace Leangrep.Core.Flags

inductive ParseResult (α : Type) where
  | special (mode : SpecialMode)
  | ok (t : α)
  | err (e : String)
  deriving Inhabited

def ParseResult.andThen (r : ParseResult α) (then_ : α → ParseResult β) : ParseResult β :=
  match r with
  | .special mode => .special mode
  | .ok t => then_ t
  | .err e => .err e

inductive FlagInfoKind where
  | standard | negated | alias
  deriving Repr, BEq, Inhabited

/-- One name the parser recognises: long (`.ok`) or short (`.error`), as in Rust. -/
structure FlagInfo where
  flag : Flag
  name : Except Char String
  kind : FlagInfoKind
  deriving Inhabited

/-- `Display for FlagInfo`. -/
def FlagInfo.toString (i : FlagInfo) : String :=
  match i.name with
  | .ok long => s!"--{long}"
  | .error short => s!"-{short}"

instance : ToString FlagInfo := ⟨FlagInfo.toString⟩

/-- Keyed by the name: a short flag is its one-character string (Rust: its one byte). -/
structure FlagMap where
  map : Std.HashMap String Nat

def FlagMap.new (infos : Array FlagInfo) : FlagMap := Id.run do
  let mut map : Std.HashMap String Nat := {}
  for h : i in [0:infos.size] do
    let key := match infos[i].name with
      | .ok name => name
      | .error ch => ch.toString
    -- Rust asserts no duplicates; the `flags` suite checks it over `FLAGS`.
    map := map.insert key i
  return { map }

def FlagMap.find (m : FlagMap) (name : String) : Option Nat := m.map.get? name

inductive FlagLookup where
  | «match» (info : FlagInfo)
  | unrecognizedShort (ch : Char)
  | unrecognizedLong (name : String)

structure Parser where
  map : FlagMap
  info : Array FlagInfo

namespace Parser

/-- `Parser::new`: every long name, alias, short name and negation of every flag. -/
def new : Parser := Id.run do
  let mut infos : Array FlagInfo := #[]
  for flag in Defs.FLAGS do
    infos := infos.push { flag, name := .ok flag.nameLong, kind := .standard }
    for alias in flag.aliases do
      infos := infos.push { flag, name := .ok alias, kind := .alias }
    if let some ch := flag.nameShort then
      infos := infos.push { flag, name := .error ch, kind := .standard }
    if let some name := flag.nameNegated then
      infos := infos.push { flag, name := .ok name, kind := .negated }
  return { map := FlagMap.new infos, info := infos }

def findShort (self : Parser) (ch : Char) : FlagLookup :=
  if ch.toNat ≥ 0x80 then .unrecognizedShort ch else
  match self.map.find ch.toString with
  | some i => .match self.info[i]!
  | none => .unrecognizedShort ch

def findLong (self : Parser) (name : String) : FlagLookup :=
  match self.map.find name with
  | some i => .match self.info[i]!
  | none => .unrecognizedLong name

/-- `Parser::parse`: lex the arguments and apply each flag's `update` in order. -/
partial def parse (self : Parser) (rawargs : List String) (args : LowArgs) :
    Except String LowArgs :=
  go (Lexopt.Parser.fromArgs rawargs) args
where
  go (p : Lexopt.Parser) (args : LowArgs) : Except String LowArgs := do
    let (next, p) := p.next
    let arg ← match next with
      | .ok a => pure a
      | .error e => throw s!"invalid CLI arguments: {e}"
    let some arg := arg | return args
    let lookup ← match arg with
      | .value value => return ← go p { args with positional := args.positional.push value }
      -- Special case -h/--help and -V/--version: what they print depends on which name
      -- was given.
      | .short 'h' => return ← go p { args with special := some .helpShort }
      | .short 'V' => return ← go p { args with special := some .versionShort }
      | .short ch => pure (self.findShort ch)
      | .long "help" => return ← go p { args with special := some .helpLong }
      | .long "version" => return ← go p { args with special := some .versionLong }
      | .long name => pure (self.findLong name)
    let mat ← match lookup with
      | .match mat => pure mat
      | .unrecognizedShort name => throw s!"unrecognized flag -{name}"
      | .unrecognizedLong name => throw s!"unrecognized flag --{name}"
    let (value, p) ←
      -- Negated flags are always switches, even if the flag itself takes a value.
      if mat.kind == .negated then pure (FlagValue.switch false, p)
      else if mat.flag.isSwitch then pure (FlagValue.switch true, p)
      else
        match p.value with
        | (.ok v, p) => pure (FlagValue.value v, p)
        | (.error e, _) => throw s!"missing value for flag {mat}: {e}"
    match mat.flag.update value args with
    | .ok args =>
      go p (if mat.flag.supported then args
            else { args with unsupported := args.unsupported.push mat.toString })
    | .error e => throw s!"error parsing flag {mat}: {e}"

end Parser

/-- The one parser, built once. -/
def parser : Parser := Parser.new

/-- `parse_low_raw` (test-only in Rust): parse arguments with no config file. -/
def parseLowRaw (rawargs : List String) : Except String LowArgs :=
  parser.parse rawargs {}

/-- Not in Rust: rejects the later- and skip-tier flags the parser recorded (PLAN.md P9.3).
`parse_low` (P9.5) calls it after parsing; an error there exits with code 2. Run after
parsing rather than in each `update`, so the core-flag tests of `defs.rs` that combine a core
flag with one of these (`-f`, `--passthru`, `--json`, `--count-matches`) still parse. -/
def checkSupported (low : LowArgs) : Except String Unit :=
  match low.unsupported[0]? with
  | some name => throw s!"{name}: flag is not supported"
  | none => pure ()

/-- `set_log_levels`: only the message flags (logging is P11.12). -/
def setLogLevels (low : LowArgs) : IO Unit := do
  Messages.setMessages !low.noMessages
  Messages.setIgnoreMessages !low.noIgnoreMessages

/-- `parse_low`: parse the arguments, then the configuration file's arguments followed by them.
A special mode (help, version) short-circuits before the file is read. `checkSupported` is run
on the final arguments (not in Rust). -/
def parseLow (rawargs : List String) : IO (ParseResult LowArgs) := do
  let finish (low : LowArgs) : ParseResult LowArgs :=
    match checkSupported low with
    | .ok () => .ok low
    | .error e => .err e
  let low ← match parser.parse rawargs {} with
    | .ok low => pure low
    | .error e => return .err e
  -- Even though the configuration is not parsed yet, the command line sets the message flags
  -- (and, in Rust, the log level), so `--no-messages` hides what reading the file reports.
  setLogLevels low
  -- Before the configuration is taken into account, bail early if a special mode was
  -- enabled: version and help output are not changed by it.
  if let some special := low.special then return .special special
  -- If the end user says no config, then respect it.
  if low.noConfig then return finish low
  -- If the file gave nothing (it is empty, or `RIPGREP_CONFIG_PATH` is not set), there is no
  -- need to parse again.
  let configArgs ← Config.args
  if configArgs.isEmpty then return finish low
  -- The final arguments are the command line's, after the configuration's.
  let low ← match parser.parse (configArgs.toList ++ rawargs) {} with
    | .ok low => pure low
    | .error e => return .err e
  -- Reset the message flags, since the configuration could have changed them.
  setLogLevels low
  return finish low

/-- `parse`: the arguments to `HiArgs`. -/
def parse (rawargs : List String) : IO (ParseResult HiArgs) := do
  match ← parseLow rawargs with
  | .special mode => return .special mode
  | .err e => return .err e
  | .ok low =>
    let state ← match ← State.new.run with
      | .ok s => pure s
      | .error e => return .err e
    match ← (HiArgs.fromLowArgs state low).run with
    | .ok hi => return .ok hi
    | .error e => return .err e

/-- `lookup`: the flag with this long name, alias or negation. -/
def lookup (name : String) : Option Flag :=
  match parser.findLong name with
  | .match info => some info.flag
  | _ => none

end Leangrep.Core.Flags
