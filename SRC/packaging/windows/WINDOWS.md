# leangrep on Windows

For Windows 10 (version 1903) or later, and Windows Server 2022, on x86-64. The program is
`bin\leangrep.exe`; it needs no installer and no other file.

    bin\leangrep.exe -n "unsafe\s+fn" src

What is particular to Windows:

- Paths may be given with `\` or `/`. As in rg, a path is printed as it was given, with `\` where
  leangrep adds a name to it (`src/` gives `src/main.rs`, `src` gives `src\main.rs`), in results,
  `--json` and error messages alike; `--path-separator /` prints `/` throughout.
- In `-g` globs and in ignore files the separator is `/`, as in git and rg: `\` is the escape
  character there.
- A file or folder is hidden if its name starts with `.` or it has the hidden attribute.
- Symbolic links and junctions are not followed, unless `-L` is given.
- Lines may end in CRLF. As in rg, `$` matches before the `\r` only with `--crlf`.
- Names may be longer than 260 characters and need not be valid Unicode; as in rg, a name that is
  not (a lone surrogate) is printed with U+FFFD in its place.
- `*.txt` is not expanded by the command prompt, and not by leangrep either: use `-g "*.txt"`.
- Error messages use the C library's texts, for example `Permission denied (os error 13)`.
- git's global ignore file is looked for through `%USERPROFILE%\.gitconfig`.
