# Privacy

**Proved here:** nothing yet. This folder has no spec.

**Wanted, not proved (open obligations):**
- *leangrep writes no file and saves no information anywhere.* It is a read-only search tool: it
  reads files and standard input and writes its results to standard output and its messages to
  standard error. No theorem says so, because the IO layer is not modelled in the proofs.
- *leangrep reads only the files it is asked to search, the ignore files (`.gitignore`, `.ignore`,
  `.rgignore`) and the configuration file named by `RIPGREP_CONFIG_PATH`.* Not proved.
