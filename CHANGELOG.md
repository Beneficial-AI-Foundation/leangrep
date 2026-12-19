# Changelog

## 0.1.0-poc.2.3 (not released yet)

- In GNOME Terminal and other terminals built on VTE, leangrep printed nothing and exited 0 (A-102, PR #18).
  It took the terminal's descriptors for ones closed at start, because it read the open flags in
  `/proc/self/fdinfo` instead of the descriptor's close-on-exec bit. It now asks `fcntl(fd, F_GETFD)`.
  macOS gets the same check; before, it assumed every descriptor was inherited.
- `leangrep --version` prints 0.1.0-poc.2.3.

## 0.1.0-poc.2.2 (2026-12-18)

Small fixes after the VeriApps review of 15–16 Dec 2026, and the Windows changes made after 0.1.0-poc.2.1:

- `leangrep --version` prints 0.1.0-poc.2.2.
- `--sort created` and `--sortr created`, which leangrep refuses, say that leangrep does not read creation times,
  not that the platform has none.
- On Linux and macOS, reading a folder as a file (`-f`, `RIPGREP_CONFIG_PATH`, `--ignore-file`) says
  "Is a directory (os error 21)", as rg does.
- The download's README gives the speed as measured: about 2.2 times rg's time on average over the benchmark
  cases, and up to about 10 times on some searches.
- On Windows, results show paths as rg does: separators as they were typed, and `\` where leangrep adds a name.
  0.1.0-poc.2.1 printed `\` throughout. `--path-separator` replaces `\` too.
- On Windows, searching `NUL` is an error (exit code 2), and a file name that is not valid Unicode is printed with
  U+FFFD, both as in rg.
- `SRC/TOOLS/specs_csv.py`: the VeriApps Guide's name for `SRC/scripts/gen-specs-csv.py`. CI runs its `--check`,
  and checks that `--version` prints the version in `lakefile.lean`.

## 0.1.0-poc.2.1 (2026-12-15)

Changes after the VeriApps review of 13–14 Dec 2026 (DECISIONS.md A-93 to A-95), and Windows (A-97):

- Windows download for x86-64 (`leangrep-windows-x86_64.zip`; Windows 10 version 1903 or later), built by VeriLib
  next to the other two. Its `WINDOWS.md` says what is particular to Windows.
- The download's README.md is a short guide for users, not the repository's README.
- `leangrep --version` prints 0.1.0-poc.2. It should have printed 0.1.0-poc.2.1; fixed in 0.1.0-poc.2.2.
- Messages start with `leangrep:`; none calls the program rg or ripgrep.
- Regex errors show the pattern with `^` under the problem; file errors read as rg's
  ("No such file or directory (os error 2)").
- `--help` lists the flags leangrep refuses.
- `line_match_check_correct` now also states that the match ends inside the text, and the description of each of
  the 7 claims lists what it holds for, what it assumes and what is not proved.

## 0.1.0-poc.2 (2026-12-14)

- LICENSE (MIT), with the notices of ripgrep, the regex crates and the other upstream projects, in the
  repository and in every download.
- The certificate's claims are the 7 PRIMARY specs of the VeriApps Challenge, in place of 0.1.0-poc.1's 30.
- macOS download for Apple silicon (`leangrep-macos-arm64.zip`), built by VeriLib next to the Linux one, signed
  with the Beneficial AI Foundation Apple Developer ID and notarized by Apple. A command-line program: the
  notarization is checked online by macOS (no ticket is stapled to a bare binary).

## 0.1.0-poc.1

- The first release VeriApps listed.
