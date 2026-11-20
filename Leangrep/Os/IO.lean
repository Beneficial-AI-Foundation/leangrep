import Leangrep.Os

/-!
`Leangrep.Os.IO`: the operating system's side of `Leangrep.Os` (DECISIONS.md A-18). It ports no
Rust file; Rust's `std::env::args_os()` is `argsOs`.

P11.15a has `argsOs` only. P11.15b adds listing and opening by bytes (`readDir`, `openRead`,
`metadata`, `symlinkMetadata`, `realPath`), through the C shim of option A.
-/
namespace Leangrep.Os.IO

/-- `std::env::args_os()` without the program name: the OS strings of the arguments.

Lean's `main` decodes its arguments lossily (a byte that is not UTF-8 becomes U+FFFD, D-028),
so they come from `/proc/self/cmdline` instead (Linux only, D-014): the arguments, each
followed by a NUL, `argv[0]` first, split with no piece dropped (an empty argument is two
NULs in a row). `argv`, the list `main` got, is the fallback when that file cannot be read or
holds a different number of arguments; then each element is `decode`d from its UTF-8, so the
result is an OS string in both cases.

Not called from `Core.main`: `Tests/Flags.lean` and `Tests/FlagsParse.lean` call that with
their own lists, and it would read the test driver's command line instead. The root
`Main.lean` calls it. -/
def argsOs (argv : List String) : IO (List String) := do
  let fallback := argv.map fun s => Os.decode s.toUTF8
  let raw ← match ← (IO.FS.readBinFile "/proc/self/cmdline").toBaseIO with
    | .ok raw => pure raw
    | .error _ => return fallback
  let mut pieces : Array ByteArray := #[]
  let mut cur := ByteArray.empty
  for b in raw do
    if b == 0 then
      pieces := pieces.push cur
      cur := ByteArray.empty
    else
      cur := cur.push b
  -- The data ends with a NUL, so `cur` is empty here; one that is not has no terminator.
  if !cur.isEmpty then pieces := pieces.push cur
  let args := pieces.toList.drop 1
  if args.length != argv.length then return fallback
  return args.map Os.decode

end Leangrep.Os.IO
