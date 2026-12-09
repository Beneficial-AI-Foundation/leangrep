/-!
The `log` crate's facade (PLAN.md P11.18, PR-5 option A, A-20): the maximum level, the installed
logger, and `log::debug!` and `log::trace!`. It sits below every crate, so the IO modules of
the walker, the gitignore reader, the searcher and grep-cli log through it as Rust's do. The
pure core logs nothing (D-005): where Rust logs from code the port keeps pure, the IO caller
logs instead, and its module header says so.

Deliberate differences from the `log` crate:

- The level and the logger are `IO.Ref`s. `set_logger` installs a function, not a `&dyn Log`;
  until `Core/Logger.lean`'s `init` installs rg's, a record goes nowhere, as in Rust.
- A record is `(level, target, file, line, message)`: the caller gives what the macro reads
  from its call site, the module path (`target`), the file and the line, as constants (the
  Rust file's, and the line of the macro call in `reference/ripgrep/crates/`).
- The message is built by the caller before the level is checked. A call site that builds an
  expensive message, or runs once per entry, checks `enabled` first.
- Only `Warn`, `Debug` and `Trace` exist: rg only ever sets those, and nothing in the port logs
  at `Warn` or above.
-/
namespace Leangrep.Log

/-- `log::Level` (the three rg uses): `warn` is the default, `trace` the most. -/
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

/- What `initialize` declares, written out (an `@[init]` opaque and its init action): the Lean
Comparator of the VeriApps certificate parses every command and does not classify `initialize`
(Core/Messages.lean). -/
private def mkMaxLevelRef : IO (IO.Ref Level) := IO.mkRef .warn

/-- `log::max_level`: `warn` until `--debug` or `--trace` says otherwise. -/
@[init mkMaxLevelRef] opaque maxLevelRef : IO.Ref Level

private def mkLoggerRef : IO (IO.Ref (Level → String → String → Nat → String → IO Unit)) :=
  IO.mkRef fun _ _ _ _ _ => pure ()

/-- The installed logger (`log::set_logger`): level, target, file, line, message. -/
@[init mkLoggerRef] opaque loggerRef : IO.Ref (Level → String → String → Nat → String → IO Unit)

/-- `log::set_max_level`. -/
def setMaxLevel (level : Level) : IO Unit := maxLevelRef.set level

/-- `log::max_level`. -/
def maxLevel : IO Level := maxLevelRef.get

/-- `log::set_logger`. -/
def setLogger (f : Level → String → String → Nat → String → IO Unit) : IO Unit := loggerRef.set f

/-- `log_enabled!`: whether a record of this level is logged. -/
def enabled (level : Level) : IO Bool := do
  return level.rank ≤ (← maxLevel).rank

/-- A record behind the level filter that `log`'s macros apply. -/
def log (level : Level) (target file : String) (line : Nat) (msg : String) : IO Unit := do
  if ← enabled level then (← loggerRef.get) level target file line msg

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
        -- non-printable and combining characters, and prints a path's bytes that are not UTF-8
        -- as `\xNN` (here the escape characters of D-008). Port `char::escape_debug` if a log
        -- line's exact text ever matters (D-015 compares none).
        if c.toNat < 0x20 || c.toNat == 0x7F then s!"\\u\{{String.ofList (Nat.toDigits 16 c.toNat)}}"
        else c.toString
  return out ++ "\""

/-- Rust's `{:?}` of a `Vec<String>`: `["a", "b"]`. -/
def debugStrs (xs : Array String) : String :=
  "[" ++ ", ".intercalate (xs.toList.map debugStr) ++ "]"

end Leangrep.Log
