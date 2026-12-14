import CODE.Leangrep.Bstr.ByteSlice
import CODE.Leangrep.Os
import CODE.Leangrep.Os.IO
import CODE.Leangrep.Core.Messages
import CODE.Leangrep.Core.Logger

/-!
Port of `ripgrep/crates/core/flags/config.rs`: reading ripgrep's configuration ("rc") file, the
one `RIPGREP_CONFIG_PATH` names, into a list of arguments.

Deliberate differences from the Rust:

- `parse_reader` is a pure function over the bytes of the file (`parseReader`); `parse` reads
  the whole file first, then calls it. A read error gives no argument in either.
- Arguments are OS strings (`Leangrep.Os`: D-008 as amended by A-18). A line that is not UTF-8
  is `decode`d and kept, as Rust's Unix branch keeps it as an `OsString` (`line.to_os_str()`
  never fails there), so `parseReader` returns no error. It still returns the array of errors,
  which is Rust's type and the one `args` reports; Rust's non-Unix branch (`config.rs:164`,
  `"{line_number}: {err}"`) is not built. Every line is `decode`d, not only a bad one: a line
  that holds U+10FF80 to U+10FFFF would otherwise be taken for escapes.
- `RIPGREP_CONFIG_PATH` is read with `Os.IO.getEnvOs` (`var_os`: `/proc/self/environ`, an OS
  string, so a path that is not UTF-8 survives) and the file is opened with `Os.IO.openRead`
  (P11.15c).
- The two `log::debug!` lines of `args` (`config.rs:19` and `:47`) are `Logger.debug` calls with
  Rust's target, file, line and text (P11.12). The arguments are written as `{:?}` writes a
  `Vec<OsString>`, by `Logger.debugStrs`.
-/
namespace Leangrep.Core.Flags.Config

/-- `parse_reader`: the arguments, in order, and the errors (none on Unix, see the header). Each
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
    args := args.push (Os.decode line)
  return (args, errs)

/-- `parse`: read the file and `parseReader` it. Rust's errors: `"{path}: {err}"` when the file
cannot be opened, the bare error when it cannot be read (a directory opens, then fails to read). -/
def parse (path : String) : IO (Except String (Array String × Array String)) := do
  let handle ← match ← (Os.IO.openRead path).toBaseIO with
    | .ok h => pure h
    | .error err => return .error s!"{path}: {err}"
  match ← handle.readBinToEnd.toBaseIO with
  | .ok bytes => return .ok (parseReader bytes)
  | .error err => return .error (toString err)

/-- `args`: the arguments of the configuration file `RIPGREP_CONFIG_PATH` names. None when the
variable is unset or empty; a file that cannot be read is a message and none. -/
def args : IO (Array String) := do
  let path ← match ← Os.IO.getEnvOs "RIPGREP_CONFIG_PATH" with
    | none =>
      Logger.debug "Leangrep.Core.Flags.Config" "SRC/LEAN/CODE/Leangrep/Core/Flags/Config.lean" 59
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
    Logger.debug "Leangrep.Core.Flags.Config" "SRC/LEAN/CODE/Leangrep/Core/Flags/Config.lean" 71
      s!"{path}: arguments loaded from config file: {Logger.debugStrs args}"
    return args

end Leangrep.Core.Flags.Config
