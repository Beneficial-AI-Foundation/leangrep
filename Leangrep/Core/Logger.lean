import Leangrep.Core.Messages

/-!
Port of `ripgrep/crates/core/logger.rs`: the logger behind `--debug` and `--trace`, and the
level `log::set_max_level` keeps.

Deliberate differences from the Rust:

- Rust's `log` crate is a global facade that every crate in the process calls. Here the level
  is an `IO.Ref`, and only the `core` crate's own lines are logged (D-027): the pure core cannot
  write to stderr (D-005), so the log lines of the other crates (the walker, the gitignore
  reader, globset, the searcher, the printers, grep-regex, regex-automata, `is_readable_stdin`)
  are not ported. A facade below `core` that would carry them is PR-5 (Q-15).
- `log::debug!` and `log::trace!` are `debug` and `trace`: the caller gives what the macro
  reads from its call site, the module path (`target`), the file and the line, as constants
  (the Rust file's, and the line of the macro call in `reference/ripgrep/crates/`). Rust's
  `log::Record` always has a file and a line here, so only the first of `Logger::log`'s three
  shapes is written.
- A line is printed with `Messages.eprintlnLocked`, as `eprintln_locked!` does, so `rg: ` comes
  first. It does not look at `--no-messages`: `rg --debug --no-messages` still logs.
- `Logger::init` is not ported: there is no global logger to install.
- Rust's levels are `Error`, `Warn`, `Info`, `Debug` and `Trace`. `set_log_levels` only ever
  sets `Warn`, `Debug` or `Trace`, and nothing in the port logs at `Warn` or above, so those are
  the three levels.
-/
namespace Leangrep.Core.Logger

/-- `log::Level` (the three `set_log_levels` uses): `warn` is the default, `trace` the most. -/
inductive Level where
  | warn | debug | trace
  deriving Repr, BEq, Inhabited

/-- `log::Level`'s `Display`. -/
def Level.toString : Level → String
  | .warn => "WARN"
  | .debug => "DEBUG"
  | .trace => "TRACE"

instance : ToString Level := ⟨Level.toString⟩

/-- How much a level shows: a record is logged when its level is at most the maximum's. -/
def Level.rank : Level → Nat
  | .warn => 0
  | .debug => 1
  | .trace => 2

/-- `log::max_level`: `warn` until `--debug` or `--trace` says otherwise. -/
initialize maxLevelRef : IO.Ref Level ← IO.mkRef .warn

/-- `log::set_max_level`. -/
def setMaxLevel (level : Level) : IO Unit := maxLevelRef.set level

/-- `log::max_level`. -/
def maxLevel : IO Level := maxLevelRef.get

/-- `log_enabled!`: whether a record of this level is logged. A caller that builds an expensive
message checks it first, since `debug` and `trace` take the message built. -/
def enabled (level : Level) : IO Bool := do
  return level.rank ≤ (← maxLevel).rank

/-- `Logger::log`: `"{LEVEL}|{target}|{file}:{line}: {msg}"`, without the `rg: ` that printing
adds. -/
def format (level : Level) (target file : String) (line : Nat) (msg : String) : String :=
  s!"{level}|{target}|{file}:{line}: {msg}"

/-- `Logger::log` behind the level filter that `log`'s macros apply. -/
def log (level : Level) (target file : String) (line : Nat) (msg : String) : IO Unit := do
  if ← enabled level then Messages.eprintlnLocked (format level target file line msg)

/-- `log::debug!`. -/
def debug (target file : String) (line : Nat) (msg : String) : IO Unit :=
  log .debug target file line msg

/-- `log::trace!`. -/
def trace (target file : String) (line : Nat) (msg : String) : IO Unit :=
  log .trace target file line msg

/-- Rust's `{:?}` of a `str`: in double quotes, with `\"`, `\\`, `\n`, `\r`, `\t` and `\0`
escaped and any other control character as `\u{..}`. -/
def debugStr (s : String) : String := Id.run do
  let mut out := "\""
  for c in s.toList do
    out := out ++ match c with
      | '"' => "\\\""
      | '\\' => "\\\\"
      | '\n' => "\\n"
      | '\r' => "\\r"
      | '\t' => "\\t"
      | '\x00' => "\\0"
      | c =>
        -- ponytail: only ASCII control characters are escaped; Rust also escapes other
        -- non-printable and combining characters. Port `char::escape_debug` if a log line's
        -- exact text ever matters (D-015 compares none).
        if c.toNat < 0x20 || c.toNat == 0x7F then s!"\\u\{{String.ofList (Nat.toDigits 16 c.toNat)}}"
        else c.toString
  return out ++ "\""

/-- Rust's `{:?}` of a `Vec<String>`: `["a", "b"]`. -/
def debugStrs (xs : Array String) : String :=
  "[" ++ ", ".intercalate (xs.toList.map debugStr) ++ "]"

end Leangrep.Core.Logger
