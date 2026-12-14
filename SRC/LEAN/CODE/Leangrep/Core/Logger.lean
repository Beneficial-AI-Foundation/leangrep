import CODE.Leangrep.Core.Messages
import CODE.Leangrep.Log.IO

/-!
Port of `ripgrep/crates/core/logger.rs`: the logger behind `--debug` and `--trace`.

Deliberate differences from the Rust:

- The `log` crate's facade is `Leangrep/Log/IO.lean` (P11.18, PR-5 option A): the level and the
  installed logger live there, so the IO modules of the other crates log through it too. The
  names below (`Level`, `setMaxLevel`, `debug`, `trace`, `debugStr`, ...) are the facade's,
  kept here so the `core` modules call `Logger.debug` as before.
- `Logger::init` is `init`: it installs `log` with `Log.setLogger`. `parse_low` calls it first,
  as in Rust; it cannot fail.
- A line is printed with `Messages.eprintlnLocked`, as `eprintln_locked!` does, so `leangrep: ` comes
  first. It does not look at `--no-messages`: `rg --debug --no-messages` still logs. Rust's
  `log::Record` always has a file and a line here, so only the first of `Logger::log`'s three
  shapes is written.
- A record names the Lean code that logs, not the Rust it ports (A-94): the target is the Lean
  module (`Leangrep.Core.Flags.Parse`, where Rust has `rg::flags::parse`) and the file and line are
  the call's own (`SRC/LEAN/CODE/Leangrep/Core/Flags/Parse.lean:260`). Every call writes them as
  literals, and `scripts/lint.sh` checks that they are the call's own module, file and line.
-/
namespace Leangrep.Core.Logger

abbrev Level := Log.Level

/-- `Logger::log`: `"{LEVEL}|{target}|{file}:{line}: {msg}"`, without the `leangrep: ` that printing
adds. -/
def format (level : Level) (target file : String) (line : Nat) (msg : String) : String :=
  s!"{level}|{target}|{file}:{line}: {msg}"

/-- `Logger::log`. -/
def log (level : Level) (target file : String) (line : Nat) (msg : String) : IO Unit :=
  Messages.eprintlnLocked (format level target file line msg)

/-- `Logger::init`: install `log` as the facade's logger. -/
def init : IO Unit := Log.setLogger log

def setMaxLevel : Level → IO Unit := Log.setMaxLevel
def maxLevel : IO Level := Log.maxLevel
def enabled : Level → IO Bool := Log.enabled
def debug : String → String → Nat → String → IO Unit := Log.debug
def trace : String → String → Nat → String → IO Unit := Log.trace
def debugStr : String → String := Log.debugStr
def debugStrs : Array String → String := Log.debugStrs

end Leangrep.Core.Logger
