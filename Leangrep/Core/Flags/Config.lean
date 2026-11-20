import Leangrep.Bstr.ByteSlice
import Leangrep.Bstr.Utf8
import Leangrep.Core.Messages
import Leangrep.Core.Logger

/-!
Port of `ripgrep/crates/core/flags/config.rs`: reading ripgrep's configuration ("rc") file, the
one `RIPGREP_CONFIG_PATH` names, into a list of arguments.

Deliberate differences from the Rust:

- `parse_reader` is a pure function over the bytes of the file (`parseReader`); `parse` reads
  the whole file first, then calls it. A read error gives no argument in either.
- A line that is not UTF-8 cannot be a `String` argument (D-008), so it is the error
  `"{line_number}: {err}"` and is left out. This is the branch Rust has for systems whose
  arguments must be Unicode (`config.rs:164`, the non-Unix `error` test), and it is a known
  divergence on Unix, where rg keeps the line as an `OsString` (D-027; TESTING.md "Known
  divergences"). It belongs with P11.15 (arguments that are not UTF-8).
- `RIPGREP_CONFIG_PATH` is read with `IO.getEnv`, which gives a `String`.
- The two `log::debug!` lines of `args` (`config.rs:19` and `:47`) are `Logger.debug` calls with
  Rust's target, file, line and text (P11.12). The arguments are written as `{:?}` writes a
  `Vec<OsString>`, by `Logger.debugStrs`.
-/
namespace Leangrep.Core.Flags.Config

/-- `parse_reader`: the arguments, in order, and one error per line that could not be one. Each
line is trimmed (so an indented line and a CRLF line work); an empty line and a line that starts
with `#` are skipped. -/
def parseReader (bytes : ByteArray) : Array String × Array String := Id.run do
  let mut args := #[]
  let mut errs := #[]
  let mut lineNumber := 0
  for line in Bstr.ByteSlice.linesWithTerminator bytes do
    lineNumber := lineNumber + 1
    let line := Bstr.ByteSlice.trim line
    if line.isEmpty || line[0]! == '#'.toUInt8 then continue
    match Bstr.Utf8.validate line with
    | .ok () => args := args.push (Bstr.ByteSlice.toStrLossy line)
    | .error err =>
      errs := errs.push s!"{lineNumber}: invalid UTF-8 found at byte offset {err.validUpTo}"
  return (args, errs)

/-- `parse`: read the file and `parseReader` it. Rust's errors: `"{path}: {err}"` when the file
cannot be opened, the bare error when it cannot be read (a directory opens, then fails to read). -/
def parse (path : String) : IO (Except String (Array String × Array String)) := do
  let handle ← match ← (IO.FS.Handle.mk path .read).toBaseIO with
    | .ok h => pure h
    | .error err => return .error s!"{path}: {err}"
  match ← handle.readBinToEnd.toBaseIO with
  | .ok bytes => return .ok (parseReader bytes)
  | .error err => return .error (toString err)

/-- `args`: the arguments of the configuration file `RIPGREP_CONFIG_PATH` names. None when the
variable is unset or empty; a file that cannot be read is a message and none. -/
def args : IO (Array String) := do
  let path ← match ← IO.getEnv "RIPGREP_CONFIG_PATH" with
    | none =>
      Logger.debug "rg::flags::config" "crates/core/flags/config.rs" 19
        "RIPGREP_CONFIG_PATH environment variable is not set, \
         therefore not reading any config file"
      return #[]
    | some path => pure path
  if path.isEmpty then return #[]
  match ← parse path with
  | .error err =>
    Messages.message s!"failed to read the file specified in RIPGREP_CONFIG_PATH: {err}"
    return #[]
  | .ok (args, errs) =>
    for err in errs do Messages.message s!"{path}:{err}"
    Logger.debug "rg::flags::config" "crates/core/flags/config.rs" 47
      s!"{path}: arguments loaded from config file: {Logger.debugStrs args}"
    return args

end Leangrep.Core.Flags.Config
