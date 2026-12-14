import Std.Data.HashMap
import CODE.Leangrep.Lexopt
import CODE.Leangrep.Core.Flags.Defs
import CODE.Leangrep.Core.Flags.HiArgs
import CODE.Leangrep.Core.Flags.Config
import CODE.Leangrep.Core.Messages
import CODE.Leangrep.Core.Logger

/-!
Port of `ripgrep/crates/core/flags/parse.rs`: command-line arguments to `LowArgs`.

Deliberate differences from the Rust:

- Errors are `String`. anyhow's `context` is written as `"<context>: <cause>"`, its `{:#}`
  form (D-015 compares no error text).
- The parser is a top-level constant, built once like Rust's `OnceLock`.
- `checkSupported` is not in Rust: see its doc comment.
- `parse` and `parse_low` take the arguments (Rust reads them from the process) and run in
  `IO`. `parse_low` ends with `checkSupported`.
- `suggest`, `find_similar_names`, `jaccard_index` and `ngrams` come before `Parser`, where
  Rust has them after it: Lean needs a definition before its use, and `Parser.parse` calls
  `suggest`. `jaccard_index` returns the two counts of the quotient, and the threshold is
  compared on them in `Nat` (see `similarEnough`).
- `set_log_levels` sets the level of `Core/Logger.lean`, the port's `log::set_max_level`. The
  `log::debug!` lines are `Logger.debug` calls with Rust's target, file and line.
- `Parser.parse`'s loop takes fuel, one more than the arguments' characters and arguments
  (PLAN.md P19.8): each round uses up at least one, so it never runs out; it only makes the
  recursion total.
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

/-- `BagOfWords`: a set of 3-grams. A 3-gram is its three bytes read as one number (Rust's
`BTreeSet` of byte slices; only the sizes of the sets matter, so the order does not). -/
abbrev BagOfWords := Std.HashSet Nat

/-- `ngrams`: all 3-grams of the name's bytes. A name of fewer than three bytes has one 3-gram,
made by padding it with `!`, a byte that never appears in a flag name. -/
def ngrams (flagName : String) : BagOfWords :=
  let bytes := flagName.toUTF8
  let gram (a b c : UInt8) : Nat := a.toNat * 65536 + b.toNat * 256 + c.toNat
  let pad : UInt8 := '!'.toNat.toUInt8
  Std.HashSet.ofList <|
    match bytes.size with
    | 0 => [gram pad pad pad]
    | 1 => [gram bytes[0]! pad pad]
    | 2 => [gram bytes[0]! bytes[1]! pad]
    | n => (List.range (n - 2)).map fun i => gram bytes[i]! bytes[i + 1]! bytes[i + 2]!

/-- `jaccard_index`: the size of the intersection and of the union of two bags. Rust divides
them as `f64`s; `similarEnough` compares them instead. Neither bag is empty (`ngrams` always
gives at least one 3-gram), so the union is not 0. -/
def jaccardIndex (ngrams1 ngrams2 : BagOfWords) : Nat × Nat :=
  let intersection := ngrams1.fold (fun n g => if ngrams2.contains g then n + 1 else n) 0
  (intersection, ngrams1.size + ngrams2.size - intersection)

/-- `jaccard_index(..) >= THRESHOLD`, where Rust's `THRESHOLD` is `0.4` and the index an `f64`
quotient of two small counts. This compares `5 * intersection ≥ 2 * union` in `Nat` instead,
which decides the same: `0.4` is 2/5, and a quotient of two counts that is not 2/5 is at least
`1 / (5 * union)` away from it, far more than `f64` rounding. -/
def similarEnough (index : Nat × Nat) : Bool := 2 * index.2 ≤ 5 * index.1

/-- `find_similar_names`: every long name, negation and alias of every flag, in `FLAGS` order
(the flag's long name, then its negation, then its aliases), that is similar to the one given. -/
def findSimilarNames (unrecognized : String) : Array String := Id.run do
  let bowGiven := ngrams unrecognized
  let similar (name : String) : Bool := similarEnough (jaccardIndex bowGiven (ngrams name))
  let mut out := #[]
  for flag in Defs.FLAGS do
    if similar flag.nameLong then out := out.push flag.nameLong
    if let some name := flag.nameNegated then
      if similar name then out := out.push name
    for name in flag.aliases do
      if similar name then out := out.push name
  return out

/-- `suggest`: a message listing the flags similar in name to the unrecognised one given
(without its leading dashes), if there are any. -/
def suggest (unrecognized : String) : Option String :=
  let similars := findSimilarNames unrecognized
  if similars.isEmpty then none
  else some s!"similar flags that are available: {", ".intercalate (similars.toList.map (s!"--{·}"))}"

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
def parse (self : Parser) (rawargs : List String) (args : LowArgs) :
    Except String LowArgs :=
  -- ponytail: fuel in place of a measure on the lexer's state. Each round takes at least one
  -- character, or the `--` or the end, of `rawargs` (Lexopt's `next` and `value` only move
  -- forward), so this many rounds always suffice; the upgrade is a weight on
  -- `Lexopt.Parser` proved to fall with each `next` that gives an argument.
  go (rawargs.foldl (fun n a => n + a.length + 1) 1) (Lexopt.Parser.fromArgs rawargs) args
where
  go (fuel : Nat) (p : Lexopt.Parser) (args : LowArgs) : Except String LowArgs := do
    let fuel + 1 := fuel | throw "invalid CLI arguments: too many rounds" -- never: see `parse`
    let (next, p) := p.next
    let arg ← match next with
      | .ok a => pure a
      | .error e => throw s!"invalid CLI arguments: {e}"
    let some arg := arg | return args
    let lookup ← match arg with
      | .value value => return ← go fuel p { args with positional := args.positional.push value }
      -- Special case -h/--help and -V/--version: what they print depends on which name
      -- was given.
      | .short 'h' => return ← go fuel p { args with special := some .helpShort }
      | .short 'V' => return ← go fuel p { args with special := some .versionShort }
      | .short ch => pure (self.findShort ch)
      | .long "help" => return ← go fuel p { args with special := some .helpLong }
      | .long "version" => return ← go fuel p { args with special := some .versionLong }
      | .long name => pure (self.findLong name)
    let mat ← match lookup with
      | .match mat => pure mat
      | .unrecognizedShort name => throw s!"unrecognized flag -{name}"
      | .unrecognizedLong name =>
        let msg := s!"unrecognized flag --{name}"
        match suggest name with
        | some suggestMsg => throw s!"{msg}\n\n{suggestMsg}"
        | none => throw msg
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
      go fuel p (if mat.flag.supported then args
            else { args with unsupported := args.unsupported.push mat.toString })
    | .error e => throw s!"error parsing flag {mat}: {e}"

end Parser

/-- The one parser, built once. -/
def parser : Parser := Parser.new

/-- `parse_low_raw` (test-only in Rust): parse arguments with no config file. -/
def parseLowRaw (rawargs : List String) : Except String LowArgs :=
  parser.parse rawargs {}

/-- Not in Rust: rejects the skip-tier flags the parser recorded (PLAN.md P9.3; every later-tier
flag has been supported since P11.12). `parse_low` (P9.5) calls it after parsing; an error there
exits with code 2. Run after parsing rather than in each `update`, so the tests of `defs.rs` that
mix a skip-tier flag with others (`--no-pcre2-unicode --unicode`) still parse. -/
def checkSupported (low : LowArgs) : Except String Unit :=
  match low.unsupported[0]? with
  | some name => throw s!"{name}: flag is not supported"
  | none => pure ()

/-- `set_log_levels`: the message flags and the log level. -/
def setLogLevels (low : LowArgs) : IO Unit := do
  Messages.setMessages !low.noMessages
  Messages.setIgnoreMessages !low.noIgnoreMessages
  match low.logging with
  | some .trace => Logger.setMaxLevel .trace
  | some .debug => Logger.setMaxLevel .debug
  | none => Logger.setMaxLevel .warn

/-- `parse_low`: parse the arguments, then the configuration file's arguments followed by them.
A special mode (help, version) short-circuits before the file is read. `checkSupported` is run
on the final arguments (not in Rust). -/
def parseLow (rawargs : List String) : IO (ParseResult LowArgs) := do
  let finish (low : LowArgs) : ParseResult LowArgs :=
    match checkSupported low with
    | .ok () => .ok low
    | .error e => .err e
  Logger.init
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
  if low.noConfig then
    Logger.debug "Leangrep.Core.Flags.Parse" "SRC/LEAN/CODE/Leangrep/Core/Flags/Parse.lean" 260
      "not reading config files because --no-config is present"
    return finish low
  -- If the file gave nothing (it is empty, or `RIPGREP_CONFIG_PATH` is not set), there is no
  -- need to parse again.
  let configArgs ← Config.args
  if configArgs.isEmpty then
    Logger.debug "Leangrep.Core.Flags.Parse" "SRC/LEAN/CODE/Leangrep/Core/Flags/Parse.lean" 267
      "no extra arguments found from configuration file"
    return finish low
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
