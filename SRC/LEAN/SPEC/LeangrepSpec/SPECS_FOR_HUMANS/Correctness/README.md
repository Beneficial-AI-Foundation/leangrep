# Correctness

**Proved here** (one file per topic; `specs.csv` has the plain-language list, and
`SRC/LEAN/SPEC/DEPENDENCIES.md` shows which specs the others are built on):

- **Line matching** (`LineMatching.lean`, 3 specs): the matcher built from your patterns finds exactly the lines they match (the closing theorems of PLAN.md Phase 20).
- **Regex engine** (`RegexEngine.lean`, 5 specs): the yes/no regex check, the PikeVM, and the fast engine's fallback; the half search, the NFA compiler and the lazy DFA are SECONDARY specs they rest on. A search's text is the haystack up to its end (`Input.haystackEnd`, the haystack's size unless a caller sets it: A-80); the definitions in `SPEC/LeangrepSpec/Defs/` read that text (`Input.logical`).
- **Regex meaning** (`RegexMeaning.lean`, 6 specs): the executable definition of what a pattern matches agrees with the mathematical one; class negation; UTF-8 byte ranges of character ranges.
- **Literal shortcuts** (`LiteralShortcuts.lean`, 2 specs): no match contains the line terminator; the search of a pattern that is a long list of fixed texts.
- **Globs** (`Globs.lean`, 2 specs): the set of globs reports exactly the globs that match a path; the executable glob definition agrees with the mathematical one.
- **Ignore rules** (`IgnoreRules.lean`, 2 specs): the last matching .gitignore rule decides; how overrides, ignore files and file types combine.
- **Lines** (`Lines.lean`, 8 specs): cutting text into lines, and the sped-up search loops and output helpers computing what the plain ones compute.
- **Byte search** (`ByteSearch.lean`, 2 specs): backward search for two or three bytes (the other byte and multi-text searches are SECONDARY specs).

There are 30 PRIMARY specs here and 39 SECONDARY specs in `SPEC/LeangrepSpec/SECONDARY_SPECS/`. The specs are the headline theorems of the proof library (PLAN.md Phases 13, 18, 20 and 21): the
theorems PLAN.md Phase 20 marks `primary-spec`, and the "Main theorems" each proof module names in its
header. The proof library has about 3,600 more theorems; they are helpers of these and stay in
`PROOF/` without a spec of their own.

**Assumptions that are tested, not proved.** Some specs carry one of these as an explicit
hypothesis, and their English says so:
- `TranslatesWF`: the translator turns every parsed pattern into a well-formed HIR (suite
  `regex-spec`).
- `TwoWayAgrees` (and the local `hTW`): memchr's Two-Way substring search agrees with the naive search
  on the finders it builds (suites `memchr`, `automata-prefilter`).
- `RegexAgrees`: a glob's regular expression, run by the regex engine, decides what the glob matches
  (suite `glob`, `SRC/scripts/difftest.sh`).
- `Hyp.agrees` and its variants: when the lazy DFA answers, it answers as the PikeVM does (suites
  `automata-hybrid*`, `hybrid-fwd-ro`).

**Wanted, not proved (open obligations).** From PLAN.md Phase 20 "What the phase does not prove" and
the scope of the other phases:
- *leangrep prints exactly the lines rg prints.* The closing theorems stop at the matcher: no theorem
  says that the searcher (`Searcher/Core.lean`) and the printer turn the matcher's answers into exactly
  those lines, counts or file names. Agreement with ripgrep 15.2.0 is tested
  (`SRC/scripts/difftest.sh`, 300 of ripgrep's own integration tests), not proved.
- *The reported match is the one Rust reports* (leftmost-first end), capture groups, the whole search
  with the reverse lazy DFA (used by `-o`, colours, `--column`, `-r`, `--json`, multi-line mode) and
  the iteration over matches: PLAN.md NP-7 ("tier B").
- *The pattern parser and translator are correct.* Not proved; the HIR is the specification, and the
  golden corpora compare the parser and translator with Rust's.
- Anchored searches and the "earliest" half search are outside the closing theorems (ripgrep's line
  path uses neither); so are the configuration `utf8Empty = true` and match kinds other than
  leftmost-first.
- *Look-around (`^`, `$`, `\b`) reads the same in a buffer window as in a line searched alone.* Not
  proved (NP-7).
- Directory walking, `.gitignore` parsing, glob parsing, encoding detection and transcoding (UTF-16),
  the command-line flags and the output formats are tested, not proved.
