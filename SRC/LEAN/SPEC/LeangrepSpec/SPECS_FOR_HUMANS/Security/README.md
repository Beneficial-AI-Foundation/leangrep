# Security

**Proved here:** nothing yet. This folder has no spec.

**Wanted, not proved (open obligations):**
- *leangrep never opens a network connection and never sends or receives anything beyond the
  computer.* The port has no network code (it only reads files, directories and standard input, and
  writes to standard output and standard error), but no theorem says so: the proofs are about pure
  functions, and the IO layer (`CODE/Leangrep/Core`, `Cli`, `Walkdir`, `*/IO`) is not modelled.
- *Untrusted input (patterns, file contents, file names, configuration files) cannot make leangrep
  do anything but search and print.* Not proved. The pattern parser and translator are not proved
  (their output is checked against Rust's by the golden test corpora, and its well-formedness,
  `TranslatesWFOn`, is tested: it fails for a few patterns, A-88), the three C files in `SRC/LEAN/c/` (the OS shim `leangrep_os.c`, `leangrep_memchr.c` and `leangrep_teddy.c`) are C and
  not verified, and the size limits (`--regex-size-limit`, `--dfa-size-limit`) are not proved to be
  enforced.
