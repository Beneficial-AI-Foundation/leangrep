# SCOPE

**Status: accepted by the user on 2026-11-17 as the scope for the starting build**
(DECISIONS.md A-6). Moving anything between tiers is still the user's call: propose it in
DECISIONS.md part 3.

Every flag of ripgrep 15.2.0 (104 logical flags in `crates/core/flags/defs.rs`) is in exactly
one tier:

- **core**: needed for a useful first version. Phases 1 to 10 of PLAN.md deliver these.
- **later**: wanted, but after the first version. Phase 11.
- **skip**: not planned. Either excluded by DECISIONS.md or not worth the cost.

Negated forms (`--no-heading`, `--ignore`, ...) belong to the same tier as their flag.

## Notes on some placements

1. **`--color` is later, not core.** The first version prints like rg does when piped (no
   colour). On a terminal that is a visible gap. It is deferred because highlighting touches
   every code path of the standard printer.
2. **`-r/--replace`, `-U/--multiline`, `--json` are later.** Each is a large, separable
   feature.
3. **`-L/--follow` is later.** It needs symlink-loop detection, which Lean's standard library
   cannot do the way walkdir does (DECISIONS.md D-014).
4. **`--one-file-system`, `--sort created`, `--pre`, hyperlinks are skip.** The first two need
   file metadata Lean does not expose.
5. **`--help` is core but prints our own text**, not rg's (DECISIONS.md D-015).
6. **`-j` and `--mmap` are core only as accepted-and-ignored flags** (DECISIONS.md D-009).

## Behaviour that is not a flag

| Behaviour | Tier | Reason |
|---|---|---|
| Positional `PATTERN` and `PATH...`; search `./` when no path is given | core | The basic command line. |
| Search stdin when it is a pipe or file and no path is given; `-` as a path | core | Piping into rg is everyday use. Uses the heuristic in D-014. |
| `.gitignore`, `.ignore`, `.rgignore`, `.git/info/exclude`, global gitignore, parent directories, "only inside a git repository" | core | These are on by default, so default output depends on them. |
| Skipping hidden files and binary files by default | core | Default behaviour. |
| Binary detection (NUL byte), "binary file matches" message | core | Default behaviour, and output differs without it. |
| Defaults that depend on a terminal (heading, line numbers) | core | Default behaviour; colour excepted, see above. |
| Stripping a UTF-8 BOM | core | Small; affects `^` and offsets on the first line. |
| Exit codes 0 / 1 / 2 | core | Scripts depend on them. |
| Transcoding files that start with a UTF-16 BOM | later | UTF-8 only for the first version; the user wanted this added later (D-017, PLAN.md P11.14). Done in P11.14a (encoding_rs's decoder) and P11.14b (encoding_rs_io's reader and the search), from encoding_rs and encoding_rs_io (D-028, D-029); `--encoding` stays skip tier. |
| `RIPGREP_CONFIG_PATH` configuration file | later | Listed under `--no-config`. Done in P11.11b. |
| File names or arguments that are not valid UTF-8 | later | Lean's standard library cannot list or open such names; arguments can be read raw from `/proc/self/cmdline` (D-028). The user wants it added after the first executable (D-008, PLAN.md P11.15). The user chose a C shim and an escape inside `String` paths (A-18, PR-6). Done in P11.15a to P11.15d (sessions 113 to 116): arguments, the shim, paths given on the command line and names read from directories; no tier moved. |
| Skipping a file that is rg's own stdout | core | Ported early with the walker (P8.5) and live; moved to core by A-10 so its bug is fixed now (PLAN.md P10R.2). Uses the `realPath` heuristic (D-014). |
| Windows behaviour (path separators, console colours, drive letters) | skip | Linux only (D-014). |
| Graceful exit on a closed pipe (`rg ... \| head`) | core | Moved to core by A-10: without it a closed pipe prints an uncaught exception, and a full disk gives the wrong exit code (PLAN.md P10R.4). |

## Core

| Flag | Reason |
|---|---|
| `-e, --regexp` | Needed for patterns that start with `-` and for several patterns at once. |
| `-i, --ignore-case` | Among the most used search options. |
| `-s, --case-sensitive` | The default; needed to override `-i` and `-S`. |
| `-S, --smart-case` | Very common in configs and editor integrations; small once `-i` works. |
| `-F, --fixed-strings` | Literal search is everyday use. |
| `-w, --word-regexp` | Everyday use; a wrapper around the pattern. |
| `-x, --line-regexp` | Same mechanism as `-w`. |
| `-v, --invert-match` | Standard grep behaviour. |
| `-m, --max-count` | Common, and part of the basic search loop. |
| `-a, --text` | Needed to control binary detection, which is on by default. |
| `--binary` | Third level of `-u`; a small variation of binary detection. |
| `-j, --threads` | Accepted and ignored: the port is single-threaded and the test harness passes `-j1`. |
| `--mmap` | Accepted and ignored: no mmap, and the test harness passes `--no-mmap`. |
| `-n, --line-number` | Basic output. |
| `-N, --no-line-number` | Basic output. |
| `-H, --with-filename` | Basic output. |
| `-I, --no-filename` | Basic output. |
| `--heading` | The default layout on a terminal; `--no-heading` is the default when piped. |
| `--column` | Used by editor integrations; small once match offsets exist. |
| `-o, --only-matching` | Everyday use. |
| `-A, --after-context` | Context is everyday use. |
| `-B, --before-context` | Context is everyday use. |
| `-C, --context` | Context is everyday use. |
| `-q, --quiet` | Used by scripts for the exit code. |
| `-c, --count` | Standard output mode. |
| `-l, --files-with-matches` | Standard output mode. |
| `--files-without-match` | Same printer as `-l`. |
| `-g, --glob` | The main way to narrow a search. |
| `-t, --type` | Everyday use. |
| `-T, --type-not` | Same mechanism as `-t`. |
| `-., --hidden` | Controls default filtering. |
| `--no-ignore` | Controls default filtering. |
| `--no-ignore-vcs` | A switch on the ignore matcher; needed to express `-u` precisely. |
| `--no-ignore-dot` | A switch on the ignore matcher. |
| `--no-ignore-parent` | A switch on the ignore matcher. |
| `-u, --unrestricted` | Shorthand for `--no-ignore`, `--hidden`, `--binary`. |
| `-d, --max-depth` | A simple limit in the walker. |
| `--files` | Lists what would be searched; the main way to test the walker and ignore rules. |
| `-h, --help` | Any command-line tool needs it. Own text, listing supported flags. |
| `-V, --version` | Any command-line tool needs it. Own text. |

## Later

All 51 flags below are ported (Phase 11, P11.1 to P11.13). No tier moved in session 109. Where
the port differs from rg, TESTING.md "Known divergences" lists the command. The two later-tier
behaviours that are not flags are done too: UTF-16 BOM transcoding (P11.14a, P11.14b) and file
names and arguments that are not valid UTF-8 (P11.15a to P11.15d, sessions 113 to 116, with the C
shim the user chose in A-18). Session 110 planned both and moved no tier; neither did the work.

| Flag | Reason |
|---|---|
| `--color` | Useful on a terminal, but touches the whole standard printer. First item of Phase 11. |
| `--colors` | Custom colour specs; follows `--color`. |
| `-p, --pretty` | Alias for `--color always --heading --line-number`; follows `--color`. |
| `-r, --replace` | Needs capture-group interpolation in the printer. |
| `-U, --multiline` | A separate search strategy in the searcher and the printer. |
| `--multiline-dotall` | Only meaningful with `-U`. |
| `--json` | A separate printer (PLAN.md P11.8b); done. Its elapsed times are compared after normalisation (D-025). Inherits D-022's match bounds in `submatches`. |
| `--stats` | Needs counters across the search and a clock in the printer (DECISIONS.md PR-4, A-15); done in P11.8a. Its times are compared after normalisation (D-025). |
| `-f, --file` | Patterns from a file; needs pattern-file reading from grep-cli. Done in P11.11a (`Cli/Pattern.lean`). |
| `--count-matches` | Same printer as `-c`, but counts individual matches. Inherits D-022's match bounds (D-025). |
| `--include-zero` | A variation of `-c`. |
| `-b, --byte-offset` | A prefix field in the printer. |
| `--vimgrep` | One line per match; a printer mode on top of `--column`. |
| `-M, --max-columns` | Line elision in the printer. |
| `--max-columns-preview` | Follows `-M`. Needs bstr's grapheme clusters, which run on a precompiled DFA (PLAN.md P15.5, then P11.4b). |
| `--trim` | Small printer option. |
| `--passthru` | A context mode in the searcher. |
| `--context-separator` | Printer option; needs grep-cli's unescaping. |
| `--field-context-separator` | Printer option. |
| `--field-match-separator` | Printer option. |
| `--path-separator` | Printer option; default is right on Linux. |
| `-0, --null` | NUL after file names. |
| `--null-data` | NUL as the line terminator. |
| `--crlf` | CRLF as the line terminator. |
| `--no-unicode` | ASCII-only classes and case folding; a translator switch that needs its own tests. |
| `--stop-on-nonmatch` | Small searcher option. |
| `--regex-size-limit` | Limit on the compiled NFA size; only matters for huge patterns. rg never checks it for a pattern of exact literals; the port does (D-026). |
| `--dfa-size-limit` | Sizes the lazy DFA's cache, as in rg (`hybrid_cache_capacity`, `crates/regex/src/config.rs:255`): **the capacity is per lazy DFA cache** (P17.5, D-031). Each cache a worker keeps (the searcher's and the printer sink's, for the main regex and for the inner-literal regex when it has a lazy DFA) holds a forward and a reverse cache, and each of the two is held to the capacity; the process holds up to four times that in the main regex's caches (more with the candidate regex's), and Lean's own storage beside it, so peak memory is not the limit. A value below the larger of the forward and reverse NFA's minimum capacity (a few KB for a simple pattern: 2,816 bytes for `(?:[ab]+a[ab]{6}\|[cd]+c[cd]{4})\s+Error`) builds no lazy DFA, and `meta` goes on without it, as in rg (`wrappers.rs:588-596`). A cache that has been cleared three times and then gets fewer than 10 bytes of search per state, or a Unicode word boundary and a byte from 0x80, make the search fall back to the PikeVM on the original input (`strategy.rs:706-861`). No output depends on the value (D-025). rg's own minimum and its dense DFA differ from the port's (D-031), so the limit at which each stops using a lazy DFA differs; only the output is the same. Case file: `testdata/diff/later-dfa.sh`. |
| `-L, --follow` | Needs symlink-loop detection through a heuristic (D-014). |
| `--max-filesize` | Walker filter; needs size parsing from grep-cli. |
| `--sort` | `path`, `modified`, `accessed` are possible. `created` is not: Lean has no creation time, so `--sort created` exits 2 where rg sorts (D-027). |
| `--sortr` | Same as `--sort`. |
| `--sort-files` | Deprecated alias for `--sort path`. |
| `--iglob` | Case-insensitive globs. |
| `--glob-case-insensitive` | Case-insensitive globs. |
| `--type-add` | User-defined file types. |
| `--type-clear` | User-defined file types. |
| `--type-list` | Prints the type table. |
| `--ignore-file` | Extra ignore files. |
| `--ignore-file-case-insensitive` | Case-insensitive ignore files. |
| `--no-ignore-files` | Only meaningful with `--ignore-file`. |
| `--no-ignore-global` | Switch for the global gitignore. |
| `--no-ignore-exclude` | Switch for `.git/info/exclude`. |
| `--no-require-git` | Apply `.gitignore` outside git repositories. |
| `--no-config` | Only meaningful once the configuration file is read; done in P11.11b. |
| `--no-messages` | Suppresses file-open errors on stderr. |
| `--no-ignore-messages` | Suppresses ignore-file parse errors on stderr. |
| `--debug` | Diagnostic output. Done in P11.12 for the `core` crate's log lines, with rg's text, target and line numbers; P11.18 added the lines of the walker (`walk.rs:1998`, `:2011`, `:2014`), the gitignore reader (`gitignore.rs:409`), `is_readable_stdin` (`cli/src/lib.rs:209`) and the searcher's file path (`searcher/mod.rs:697`, `:702`, `:711`) through the facade `Log/IO.lean` (D-027; PR-5 accepted as A-20). Lines logged from pure code in Rust (globset, grep-regex, the searcher's strategies) are not ported. stderr text is not compared (D-015). |
| `--trace` | Diagnostic output; the same as `--debug` (P11.12, D-027). |
| `--line-buffered` | No effect on content; accept and flush per line. |
| `--block-buffered` | No effect on content; accept. |

## Skip

| Flag | Reason |
|---|---|
| `-P, --pcre2` | PCRE2 is out of scope (user decision). |
| `--pcre2-version` | PCRE2 is out of scope. |
| `--engine` | Chooses between the default engine and PCRE2. |
| `--auto-hybrid-regex` | Deprecated; PCRE2. |
| `--no-pcre2-unicode` | Deprecated; PCRE2. |
| `-E, --encoding` | Non-UTF-8 encodings are out of scope (user decision). |
| `-z, --search-zip` | Compressed files are out of scope (user decision). |
| `--pre` | Runs a preprocessor command per file; rarely used. |
| `--pre-glob` | Only meaningful with `--pre`. |
| `--one-file-system` | Needs device numbers, which Lean's standard library does not expose (D-014). |
| `--hyperlink-format` | Terminal hyperlinks; niche, and about 650 lines of printer code. An empty value and `none` (both turn hyperlinks off) are accepted (DECISIONS.md A-20, PLAN.md P11.17). |
| `--hostname-bin` | Only used by hyperlinks. |
| `--generate` | Man page and shell completions for rg itself. |
