# Changelog

## 0.1.0-poc.2 (2026-12-14)

Changes after the VeriApps review of 13–14 Dec 2026 (DECISIONS.md A-93 to A-95):

- LICENSE (MIT), with the notices of ripgrep, the regex crates and the other upstream projects, in the
  repository and in every download.
- The download's README.md is a short guide for users, not the repository's README.
- `leangrep --version` prints 0.1.0-poc.2.
- Messages start with `leangrep:`; none calls the program rg or ripgrep.
- Regex errors show the pattern with `^` under the problem; file errors read as rg's
  ("No such file or directory (os error 2)").
- `--help` lists the flags leangrep refuses.
- The certificate's claims are the 7 PRIMARY specs of the VeriApps Challenge, in place of 0.1.0-poc.1's 30;
  `line_match_check_correct` now also states that the match ends inside the text.
- macOS download for Apple silicon (`leangrep-macos-arm64.zip`), built by VeriLib next to the Linux one, signed
  with the Beneficial AI Foundation Apple Developer ID and notarized by Apple. A command-line program: the
  notarization is checked online by macOS (no ticket is stapled to a bare binary).

## 0.1.0-poc.1

- The first release VeriApps listed.
