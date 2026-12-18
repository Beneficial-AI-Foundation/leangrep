import CODE.Leangrep.Os

/-!
`Leangrep.Os.IO`: the operating system's side of `Leangrep.Os` (DECISIONS.md A-18). It ports no
Rust file. Rust's `std::env::args_os()` is `argsOs`, `std::env::var_os` is `getEnvOs` and
`std::env::current_dir` is `currentDirOs`; the
functions Rust gets from `std::fs` and `walkdir` on an `OsStr` path (`read_dir`, `File::open`,
`metadata`, `symlink_metadata`, `canonicalize`, `Path::is_dir`) are `readDir`, `openRead`,
`metadata`, `symlinkMetadata`, `realPath` and `isDir`.

Every path here is an OS string (`Os.decode` of its bytes), and every result that carries a name
or a path is one too. Lean v4.35.0 cannot list or open a file whose name is not UTF-8 (D-028),
so the file functions are the C shim `c/leangrep_os.c` (option A, the only C in the port, and
`@[extern]` is allowed in this module only: scripts/lint.sh), which takes the path as bytes
(`Os.encode`). The shim returns flat bytes and this module builds the Lean values, so no Lean
object layout is written in C.

Deliberate differences from Rust and from the standard library:
- `readDir` and `readDirEntries` always go through the shim, so that `d_type` gives the file type
  without a `stat` per entry (walkdir's own source of it); Lean's `readDir` has no type. A
  `DT_UNKNOWN` entry is `lstat`ed here, in Lean, and its failure is the error of that entry
  (`readDirEntries`), as walkdir's `DirEntry::from_entry` has it; `readDir` fails on the first.
- `metadata`, `symlinkMetadata` and `realPath` go through the shim too, for one code path that
  the tests compare with the standard library's (`Tests/Os.lean`). `openRead` is the exception:
  a path without escape characters is opened by `IO.FS.Handle.mk`, so ordinary files do not pay
  an extra `open`, `close` and `/proc` lookup (and do not need `/proc`); a path with one is
  opened by the shim.
- A path with a NUL byte in it is an `invalid argument` error from every function, never a
  truncated path (Rust: `InvalidInput`).
- `readStdin` is `read(2)` on descriptor 0 (the one shim function that takes no path), for
  Rust's `Stdin` (`Searcher/IO.lean`): Lean's stream waits for a full read. `withReadFd` is the
  same `read(2)` on a file it opened, for `-f` (`Cli/Pattern.lean`, P12R.2d).
- An `IO.Error` prints as Rust's `io::Error` does (`displayError`, A-94): `No such file or
  directory (os error 2)` on one line, where Lean's own text is `no such file or directory (error
  code: 2)` with the file name on a second line. Every module that shows an `IO.Error` imports this
  one, so the instance below is the one `toString` and `s!"{e}"` use throughout the port.

Windows has a shim of its own, `c/leangrep_os_windows.c` (the same functions over the Win32 API;
its header says how a path is represented). What differs there is here and nowhere below the I/O
layer: paths are Windows' own, as rg's are (a path argument as typed, `\` where the walker joins a
name: `join`), and the matchers (globs, ignore rules, file names) take a copy with `/` (`slashed`); the
arguments, the environment and the current directory come from the shim instead of `/proc`. `System.Platform.isWindows` guards each of them, so
Linux and macOS do what they did.
-/
namespace Leangrep.Os.IO

open System.Platform (isWindows)

/-- Rust's `Display` of an `io::Error`: an OS error is its `strerror` text and code,
`"{strerror} (os error {code})"`. Lean's `details` is libuv's text (`lean_decode_io_error` calls
`uv_strerror` in v4.35), which starts with a small letter and is otherwise the `strerror` text for the
common errors, so `capitalize` gives that. Not for `EISDIR` (21 on Linux and macOS: `-f` with a
folder), which libuv calls "illegal operation on a directory"; the text of `strerror` is written
out here. A few rarer texts still differ (a link to itself: "Too many symbolic links encountered").
A Lean user error is its message. -/
def displayError : IO.Error → String
  | .alreadyExists _ c d | .otherError c d | .resourceBusy c d | .resourceVanished c d
  | .unsupportedOperation c d | .hardwareFault c d | .unsatisfiedConstraints c d
  | .illegalOperation c d | .protocolError c d | .timeExpired c d | .interrupted _ c d
  | .noFileOrDirectory _ c d | .invalidArgument _ c d | .permissionDenied _ c d
  | .resourceExhausted _ c d | .inappropriateType _ c d | .noSuchThing _ c d =>
    let d := if c == 21 && !isWindows then "is a directory" else d
    s!"{d.capitalize} (os error {c})"
  | .unexpectedEof => "unexpected end of file"
  | .userError msg => msg

/-- Above the standard library's instance, so every `IO.Error` the port shows is in Rust's form. -/
instance (priority := high) instToStringIOError : ToString IO.Error := ⟨displayError⟩

/-! ### Windows only (`c/leangrep_os_windows.c`) -/

@[extern "leangrep_os_reopen"] private opaque sysReopen (h : @& IO.FS.Handle) (path : @& ByteArray) : IO Unit
@[extern "leangrep_os_process_text"] private opaque sysProcessText (environment : Bool) : IO ByteArray
@[extern "leangrep_os_enable_ansi"] private opaque sysEnableAnsi : IO Unit

/-- The path as the matchers (globs, ignore rules, file names) take it: on Windows each `\` made
`/`, since they split paths on `/` only (as on Unix); elsewhere the path itself. Rust's globset does
the same on Windows (`normalize_path`), and its `Path` methods take either separator there. The
walker's own paths keep their `\`, which is how rg prints them. -/
def slashed (path : String) : String :=
  if isWindows then path.map fun c => if c == '\\' then '/' else c else path

/-- The variable that names the home directory. -/
def homeVar : String := if isWindows then "USERPROFILE" else "HOME"

/-- Any file that surely exists, with the times the file system keeps (`SortMode.supported`). -/
def selfExe : String := if isWindows then "." else "/proc/self/exe"

/-- Let the Windows console obey colour escape sequences. -/
def enableAnsi : IO Unit := if isWindows then sysEnableAnsi else pure ()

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
  let cmdline := if isWindows then sysProcessText false else IO.FS.readBinFile "/proc/self/cmdline"
  let raw ← match ← cmdline.toBaseIO with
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
  if args.length != argv.length && !isWindows then return fallback
  return args.map Os.decode

/-- `std::env::var_os(name)`: the value of an environment variable as an OS string. `main`'s
`IO.getEnv` decodes the value lossily like the arguments (a byte that is not UTF-8 becomes
U+FFFD, D-028), so it comes from `/proc/self/environ` instead (Linux only, D-014), the
environment the process started with, which is all Lean can have (it has no `setenv`).
`IO.getEnv` is the fallback when that file cannot be read; its UTF-8 is then `decode`d, so the
result is an OS string in both cases. -/
def getEnvOs (name : String) : IO (Option String) := do
  let environ := if isWindows then sysProcessText true else IO.FS.readBinFile "/proc/self/environ"
  match ← environ.toBaseIO with
  | .ok environ => return Os.environLookup environ name
  | .error _ => return (← IO.getEnv name).map fun s => Os.decode s.toUTF8

/-! ### The shim (`c/leangrep_os.c`)

Paths go in as bytes. The results that hold several values are flat bytes, laid out as the C
file's header says. -/

@[extern "leangrep_os_open"] private opaque sysOpen (path : @& ByteArray) : IO UInt32
@[extern "leangrep_os_close"] private opaque sysClose (fd : UInt32) : IO Unit
@[extern "leangrep_os_stat"] private opaque sysStat (path : @& ByteArray) (follow : Bool) : IO ByteArray
@[extern "leangrep_os_fd_stat"] private opaque sysFdStat (fd : UInt32) : IO ByteArray
@[extern "leangrep_os_realpath"] private opaque sysRealPath (path : @& ByteArray) : IO ByteArray
@[extern "leangrep_os_read_dir"] private opaque sysReadDir (path : @& ByteArray) : IO ByteArray
@[extern "leangrep_os_read"] private opaque sysRead (fd : UInt32) (n : USize) : IO ByteArray
@[extern "leangrep_os_fd_kind"] private opaque sysFdKind (fd : UInt32) : IO UInt32
@[extern "leangrep_os_fd_cloexec"] private opaque sysFdCloexec (fd : UInt32) : IO Bool

/-- What `fstat` says a descriptor is (Rust's `FileType::is_file`, `is_fifo`, `is_socket`). -/
inductive FdKind where
  | file | fifo | socket | other
  deriving BEq, Repr

/-- `fstat` of standard input (descriptor 0) by its file type, which Lean's `IO.FS.Metadata`
cannot tell (P12R.2b). Only for the real descriptor 0: the caller handles a closed stdin. -/
def stdinKind : IO FdKind := do
  match ← sysFdKind 0 with
  | 1 => return .file
  | 5 => return .fifo
  | 6 => return .socket
  | _ => return .other

/-- Whether standard descriptor `fd` was closed when the program started (`Cli.closedAtStart`).
On Unix: nothing is open there, or what is there is close-on-exec (`fcntl(F_GETFD)`), which an
inherited descriptor never is and what the runtime (libuv) opens in its place always is. The
`flags:` line of `/proc/self/fdinfo` cannot tell: it shows the flags the file was opened with, and
a terminal's descriptor made by `TIOCGPTPEER` with `O_CLOEXEC` (GNOME Terminal, VTE) keeps that bit
there when inherited (A-102). On Windows the runtime puts nothing there, so nothing open is all. -/
def isClosedFd (fd : Nat) : IO Bool := do
  if isWindows then return (← (sysFdKind fd.toUInt32).toBaseIO) matches .error _
  match ← (sysFdCloexec fd.toUInt32).toBaseIO with
  | .ok cloexec => return cloexec
  | .error _ => return true

def nullDevice : System.FilePath := if isWindows then "NUL" else "/dev/null"

/-- Whether `readStdin` reads descriptor 0 itself. Off until `Cli.sanitizeStandardFds` finds that
descriptor 0 was inherited: when it was closed at start, the runtime owns what is there now and
only the stream `IO.getStdin` returns was replaced (`Cli.lean`'s header). -/
initialize stdinRaw : IO.Ref Bool ← IO.mkRef false

/-- `read` on stdin's descriptor: at most `n` bytes, as many as are there now (fewer than `n`
while a pipe's writer is still open), none at the end of the input. Lean's `Handle.read` waits
for all `n` bytes (`fread`), so a search of a pipe that is held open would never end (P12R.2a).
Through the stream `IO.getStdin` returns when `stdinRaw` is off. -/
def readStdin (n : Nat) : IO ByteArray := do
  if ← stdinRaw.get then sysRead 0 n.toUSize else (← IO.getStdin).read n.toUSize

/-- `File::open(path)` and `Read::read` on it, as `body` sees them: `read n` is one `read(2)` of
at most `n` bytes, so a named FIFO's reader gets what its writer has written so far instead of
waiting for `n` bytes as `Handle.read` does (P12R.2d). The descriptor is closed afterwards. -/
def withReadFd (path : String) (body : (USize → IO ByteArray) → IO α) : IO α := do
  let fd ← sysOpen (Os.encode path)
  try body (sysRead fd) finally sysClose fd

/-- The kind byte of the shim (0 directory, 1 file, 2 symlink, 4 unknown, anything else other).
An unknown one never gets here: `resolveEntries` `lstat`s it first. -/
private def fileType (kind : Nat) : IO.FS.FileType :=
  match kind with
  | 0 => .dir
  | 1 => .file
  | 2 => .symlink
  | _ => .other

/-- The 8-byte little-endian word of `b` at byte `i`. -/
private def word (b : ByteArray) (i : Nat) : UInt64 :=
  (List.range 8).foldl (fun acc k => acc ||| (b[i + k]!.toUInt64 <<< (8 * k).toUInt64)) 0

/-- A word holding a signed 64-bit number. -/
private def signed (w : UInt64) : Int :=
  if w >>> 63 == 1 then (w.toNat : Int) - 2 ^ 64 else w.toNat

/-- `IO.FS.Metadata` from the first seven words of the shim's `stat`. -/
private def parseMetadata (b : ByteArray) : IO.FS.Metadata where
  accessed := ⟨signed (word b 0), (word b 8).toUInt32⟩
  modified := ⟨signed (word b 16), (word b 24).toUInt32⟩
  byteSize := word b 32
  numLinks := word b 40
  type := fileType (word b 48).toNat

/-- A file's identity, its device and inode number (Rust's `same_file::Handle`, P12R.4). -/
structure FileId where
  dev : UInt64
  ino : UInt64
  deriving BEq, Repr

private def parseFileId (b : ByteArray) : FileId := ⟨word b 56, word b 64⟩

/-- The identity of the file `path` names: `stat`, or `lstat` (the link itself) when `follow` is
false. -/
def fileId (path : String) (follow : Bool := true) : IO FileId :=
  return parseFileId (← sysStat (Os.encode path) follow)

/-- Windows' hidden attribute, which `is_hidden` (`pathutil.rs`) counts too: the tenth word of that
shim's `lstat`. `false` elsewhere, and when the file cannot be asked. -/
def hiddenAttribute (path : String) : IO Bool := do
  if !isWindows then return false
  match ← (sysStat (Os.encode path) false).toBaseIO with
  | .ok b => return word b 72 != 0
  | .error _ => return false

/-- `fstat` of descriptor 1: its type and identity. -/
def stdoutStat : IO (IO.FS.FileType × FileId) := do
  let b ← sysFdStat 1
  return ((parseMetadata b).type, parseFileId b)

/-- `File::open(path)` read-only, always through the shim: `open` in C, then the standard
library opens `/proc/self/fd/<n>` (Linux only, D-014) and the descriptor is closed. Lean has
no handle of a descriptor, and this gives a handle that `Handle.read` and `getLine` use as
for any file. `openRead` is the one to call; this is its second half, public for the tests. -/
def openReadShim (path : String) : IO IO.FS.Handle := do
  if isWindows then
    let h ← IO.FS.Handle.mk "NUL" .read
    sysReopen h (Os.encode path)
    return h
  let fd ← sysOpen (Os.encode path)
  try IO.FS.Handle.mk s!"/proc/self/fd/{fd}" .read
  finally sysClose fd

/-- `File::open(path)`, read-only. A path with no escape character is a valid UTF-8 path, which
the standard library opens as it did before this module existed; one with a NUL goes to the
shim, which refuses it (the standard library would cut the path at the NUL). -/
def openRead (path : String) : IO IO.FS.Handle :=
  if isWindows || path.any fun c => Os.isEscape c || c == '\x00' then openReadShim path
  else IO.FS.Handle.mk path .read

/-- `std::fs::metadata`: the metadata of the file `path` names, following links, so the type is
never `.symlink`. -/
def metadata (path : String) : IO IO.FS.Metadata :=
  return parseMetadata (← sysStat (Os.encode path) true)

/-- `Path::is_dir`: does `path` name a directory, following links? Any error is `false`. -/
def isDir (path : String) : IO Bool := do
  match ← (metadata path).toBaseIO with
  | .ok md => return md.type == .dir
  | .error _ => return false

/-- `std::fs::symlink_metadata`: as `metadata`, without following a link in the last
component. -/
def symlinkMetadata (path : String) : IO IO.FS.Metadata :=
  return parseMetadata (← sysStat (Os.encode path) false)

/-- The entries of the shim's `read_dir` bytes: each name and its kind byte, in the order the
shim wrote them (each entry is a kind byte, the name, a NUL; a name has no NUL in it). Public
for the tests. -/
def parseDirEntries (raw : ByteArray) : Array (String × Nat) := Id.run do
  let mut out := #[]
  let mut i := 0
  while i < raw.size do
    let start := i + 1
    let mut j := start
    while j < raw.size && raw[j]! != 0 do j := j + 1
    out := out.push (Os.decode (raw.extract start j), raw[i]!.toNat)
    i := j + 1
  return out

/-- `Path::join` of a directory and an entry name, as walkdir builds `ent.path()`. On Windows the
separator is `\` (`MAIN_SEPARATOR`), none is added after `/` or `\`, and none after a bare drive
(`C:` and `c.txt` make `C:c.txt`, a name in that drive's current directory). -/
def join (dir name : String) : String :=
  if isWindows then
    let bareDrive := match dir.toList with | [d, ':'] => d.isAlpha | _ => false
    if bareDrive || dir.endsWith "/" || dir.endsWith "\\" then dir ++ name else dir ++ "\\" ++ name
  else if dir.endsWith "/" then dir ++ name else dir ++ "/" ++ name

/-- The file type of each entry: the shim's `d_type`, or, for kind 4 (the file system leaves
`d_type` unknown), `lstat` of the entry, whose failure is the error of that entry alone. Public
for the tests. -/
def resolveEntries (dir : String) (entries : Array (String × Nat)) :
    IO (Array (String × Except IO.Error IO.FS.FileType)) :=
  entries.mapM fun (name, kind) => do
    if kind != 4 then return (name, .ok (fileType kind))
    match ← (symlinkMetadata (join dir name)).toBaseIO with
    | .ok md => return (name, .ok md.type)
    | .error e => return (name, .error e)

/-- `std::fs::read_dir` as walkdir uses it: the entries of the directory `path`, in the order
the operating system gives them (`.` and `..` left out), each with its name and its file type
without following a link (walkdir's `DirEntry::file_type`), or the error that finding the type
gave. Not sorted. Failing to open or read the directory is an error of the whole call. -/
def readDirEntries (path : String) : IO (Array (String × Except IO.Error IO.FS.FileType)) := do
  resolveEntries path (parseDirEntries (← sysReadDir (Os.encode path)))

/-- `readDirEntries`, failing on the first entry whose type cannot be found. -/
def readDir (path : String) : IO (Array (String × IO.FS.FileType)) := do
  (← readDirEntries path).mapM fun (name, ty) => do
    match ty with
    | .ok ty => return (name, ty)
    | .error e => throw e

/-- `std::fs::canonicalize`: the absolute path with every link resolved, as an OS string. -/
def realPath (path : String) : IO String :=
  return Os.decode (← sysRealPath (Os.encode path))

/-- `std::env::current_dir()` as an OS string. `IO.currentDir` decodes the name lossily (a byte
that is not UTF-8 becomes U+FFFD, and a valid U+10FFFF is one character, not the four escapes
of an OS string), so a path built from it never equals the same directory's path from an
argument. `/proc/self/cwd` resolved by the shim is the directory `getcwd` names, with its
bytes (Linux only, D-014); `IO.currentDir` is the fallback when it cannot be resolved (a
deleted directory, where `getcwd` fails too), and its failure is this one's. -/
def currentDirOs : IO String := do
  match ← (realPath (if isWindows then "." else "/proc/self/cwd")).toBaseIO with
  | .ok cwd => return cwd
  | .error _ => return Os.decode (← IO.currentDir).toString.toUTF8

end Leangrep.Os.IO
