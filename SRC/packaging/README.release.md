# leangrep

leangrep is a port of ripgrep 15.2.0 from Rust to Lean 4. It searches files and directories for
lines that match a regular expression, the way `rg` does: it honours `.gitignore` and `.ignore`
files, skips hidden and binary files by default, and takes ripgrep's flags for globs, file types,
context lines, counts, replacement, multiline search, JSON output and UTF-16 files.

Store page, proofs and checksums: https://veriapps.org/apps/leangrep

## Use

The program is `bin/leangrep`. Put it on your `PATH`, or run it from this folder:

    bin/leangrep -n 'unsafe\s+fn' src/      search src/ and show line numbers
    bin/leangrep -i todo                    search the current directory, ignoring case
    bin/leangrep --help                     list the supported flags

On a Mac: leangrep is a Terminal program, not an app. Double-clicking it in Finder does not work:
macOS says it cannot be opened or is "not an app", even though it is signed with an Apple Developer
ID and notarized by Apple. Open Terminal and run it by its path, for example

    /Volumes/leangrep/leangrep/bin/leangrep -n 'word' folder/

from the opened disk image, or copy the folder to your home folder first
(`ditto /Volumes/leangrep/leangrep ~/leangrep`). The disk image has a `READ ME FIRST.txt` with
these steps.

The exit code is 0 when something matched, 1 when nothing did and 2 on an error.

## What to expect

- For every supported flag, leangrep prints what `rg -j1 --no-mmap` 15.2.0 prints. Its tests
  check this on 2,903 command lines.
- It is single-threaded and slower than rg: on its 54 benchmark cases about 2.2 times rg's time on
  average and up to about 7.5 times, and up to about 10 times on some searches of one large file (measured
  on a Mac).
- These flags are recognised and refused with an error (`--help` lists them too): PCRE2 (`-P`,
  `--pcre2` and the other PCRE2 flags), `-E`/`--encoding`, `-z`/`--search-zip`, `--pre`,
  `--pre-glob`, `--one-file-system`, `--hostname-bin`, `--generate`, `--hyperlink-format` (except
  an empty value or `none`), and `--sort created` / `--sortr created`.
- What is proved about it, what is only tested, and what is trusted is listed on the store page.

## License

MIT, see `LICENSE`, which also carries the notices of ripgrep, the regex crates and the other
projects leangrep is ported from.
