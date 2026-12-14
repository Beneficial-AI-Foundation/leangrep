#!/usr/bin/env bash
# Mechanical checks for the CLAUDE.md rules that grep can enforce.
# usage: scripts/lint.sh        exit: 0 clean, 1 violations
set -uo pipefail
cd "$(dirname "$0")/../LEAN"   # the Lake project, SRC/LEAN: every path below is relative to it
status=0

# Every .lean file of the project (tracked or not; .lake and reference are gitignored).
files() { git ls-files -co --exclude-standard -- '*.lean' | grep -E "${1:-.}" || true; }

check() { # MESSAGE PATTERN FILE-FILTER [EXCLUDE-LINE-PATTERN]
  local hits
  hits=$(files "$3" | xargs -r grep -nE -e "$2" /dev/null | grep -vE -e "${4:-^$}" || true)
  [ -z "$hits" ] && return
  echo "lint: $1"
  echo "$hits" | sed 's/^/  /'
  status=1
}

# Modules that may use IO: the CLI layers, the directory walker, tests, and any
# module named IO.lean or placed under an IO/ directory. Everything else under
# Leangrep/ is the pure core. The library root Leangrep.lean only imports every
# module, IO ones included, so it is exempt too.
io_ok='^(CODE/Main\.lean|CODE/Leangrep\.lean|Tests/|CODE/Leangrep/(Core|Cli|Walkdir)(/|\.lean)|.*/IO(/|\.lean))'
pure() { files '^CODE/Leangrep(/|\.lean)' | grep -vE "$io_ok" | tr '\n' '|' | sed 's/|$//'; }
pure_filter="^($(pure))\$"

# SPEC/Challenge is the certificate's Challenge (A-91): its claims are stated `:= sorry` by format.
check "'sorry' is not allowed" '\bsorry\b' . '^SPEC/Challenge(\.lean|/)'
check "panic!/unreachable! needs a trailing '-- unreachable: <why>' comment (no placeholder panics)" \
  '\b(panic|unreachable)!' . '-- unreachable: '
# Leangrep/Os/IO.lean is the one module with a C shim and no Lean body for its `@[extern]`
# declarations, so it may use both `@[extern]` and `opaque` (DECISIONS.md A-18, P11.15b).
check "'opaque' is not allowed (no opaque FFI)" '^\s*(private |protected )?opaque\b' '^CODE/Leangrep(/|\.lean)' \
  '^CODE/Leangrep/Os/IO\.lean:'
check "@[extern] is only allowed in Leangrep/Memchr, Leangrep/Os/IO and Leangrep/AhoCorasick/Packed/Teddy" \
  '@\[[^]]*\bextern\b' . '^CODE/Leangrep/(Memchr(/|\.lean)|Os/IO\.lean:|AhoCorasick/Packed/Teddy\.lean:)'
if [ "$pure_filter" != '^()$' ]; then
  check "IO in a pure-core module (move it to an IO.lean / IO/ module, Leangrep/Core or Leangrep/Cli)" \
    '\bIO\b' "$pure_filter" ':[0-9]+:\s*(--|/-)'
  check "implemented_by/unsafe in a pure-core module" '\b(implemented_by|unsafe)\b' "$pure_filter"
fi

# The proof library (PLAN.md Phase 13 rule 4): nothing unfinished, nothing imports it.
check "SPEC/PROOF: no admit, axiom, native_decide, partial, opaque, unsafe or implemented_by" \
  '\b(admit|native_decide|implemented_by|unsafe)\b|^\s*(private |protected )?(axiom|partial|opaque)\b' \
  '^(PROOF|SPEC)/'
# `bv_decide` gives each lemma an axiom of its own (PLAN.md Phase 13 rule 5, DECISIONS.md A-25), so
# it is an error anywhere in the proof library (P13.21, session 194, removed the one exemption).
check "SPEC/PROOF: bv_decide is not allowed (it adds an axiom per lemma; prove by hand)" '\bbv_decide\b' \
  '^(PROOF|SPEC)/'
# The layers (AGENTS.md): CODE imports neither SPEC nor PROOF, SPEC imports CODE only, and only
# PROOF imports PROOF.
check "PROOF may be imported only by PROOF" '^import PROOF' '^(CODE|SPEC|Tests|tools)/'
check "SPEC may be imported only by SPEC and PROOF" '^import SPEC' '^(CODE|Tests|tools)/'

# leangrep never presents itself as rg or ripgrep (DECISIONS.md A-94): no string in CODE names
# them, apart from the attribution "port of ripgrep 15.2.0" (`--version`; `--help` says it too).
check "a string in CODE names rg or ripgrep (leangrep never presents itself as rg, A-94)" \
  '"[^"]*\b(rg|ripgrep)\b' '^CODE/' ':[0-9]+:\s*(--|/-)|-- [^"]*\b(rg|ripgrep)\b[^"]*$|port of ripgrep 15\.2\.0'
# A log record names the Lean code that logs (A-94): every `Log.`/`Logger.` warn, debug or trace
# call in CODE gives literally its module, its path from the repository root and its own line.
check "a log call's target, file and line must be literals (see the next check)" \
  '\b(Log|Logger)\.(warn|debug|trace) ' '^CODE/' '\b(Log|Logger)\.(warn|debug|trace) "[^"]*" "[^"]*" [0-9]+'
logs=$(files '^CODE/' | xargs -r awk '
  match($0, /(Log|Logger)\.(warn|debug|trace) "[^"]*" "[^"]*" [0-9]+/) {
    mod = FILENAME; sub(/^CODE\//, "", mod); sub(/\.lean$/, "", mod); gsub(/\//, ".", mod)
    want = "\"" mod "\" \"SRC/LEAN/" FILENAME "\" " FNR
    got = substr($0, RSTART, RLENGTH); sub(/^[^ ]+ /, "", got)
    if (got != want) print FILENAME ":" FNR ": " got "  should be  " want
  }' /dev/null)
if [ -n "$logs" ]; then
  echo "lint: a log call does not name its own module, file and line (A-94):"
  echo "$logs" | sed 's/^/  /'
  status=1
fi

# The files that hold the two runnable semantics (the specs are stated with them).
GLOB_SEM=SPEC/LeangrepSpec/Defs/Globset/Glob.lean
HIR_SEM=SPEC/LeangrepSpec/Defs/RegexSyntax/Hir.lean
PRINTED_SEM=SPEC/LeangrepSpec/Defs/Searcher/Printed.lean

# The runnable glob semantics is one text in two places (PLAN.md P13.17): the proof library
# proves things about it, suite `glob` runs it, and neither imports the other.
block() { sed -n '/^-- BEGIN matchesB/,/^-- END matchesB/p' "$1" 2>/dev/null; }
if [ -e "$GLOB_SEM" ]; then
  if [ -z "$(block Tests/Glob.lean)" ] || [ "$(block Tests/Glob.lean)" != "$(block "$GLOB_SEM")" ]; then
    echo "lint: the matchesB block differs between Tests/Glob.lean and $GLOB_SEM"
    status=1
  fi
fi
# The same for the runnable HIR semantics (PLAN.md P20.1): suite `regex-spec` runs it.
hblock() { sed -n '/^-- BEGIN matchEndsB/,/^-- END matchEndsB/p' "$1" 2>/dev/null; }
if [ -e "$HIR_SEM" ]; then
  if [ -z "$(hblock Tests/RegexSpec.lean)" ] || [ "$(hblock Tests/RegexSpec.lean)" != "$(hblock "$HIR_SEM")" ]; then
    echo "lint: the matchEndsB block differs between Tests/RegexSpec.lean and $HIR_SEM"
    status=1
  fi
fi
# The same for the runnable statement of the printed lines (PLAN.md P22.1): suite `printed-lines` runs it.
pblock() { sed -n '/^-- BEGIN printedLinesB/,/^-- END printedLinesB/p' "$1" 2>/dev/null; }
if [ -e "$PRINTED_SEM" ]; then
  if [ -z "$(pblock Tests/PrintedLines.lean)" ] || [ "$(pblock Tests/PrintedLines.lean)" != "$(pblock "$PRINTED_SEM")" ]; then
    echo "lint: the printedLinesB block differs between Tests/PrintedLines.lean and $PRINTED_SEM"
    status=1
  fi
fi

# PLAN.md Phase 19 (A-41): a `partial def` in the port only where scripts/partial-allowed.txt names it
# (its file and name), and every line there names one that exists.
partial_have=$(files '^(CODE/Leangrep(/|\.lean)|CODE/Main\.lean)' \
  | xargs -r grep -nE '^\s*(@\[[^]]*\]\s*)?(private |protected )*partial def ' /dev/null \
  | sed -E 's/^([^:]+):[0-9]+:.*partial def ([^ ({:]+).*/\1 \2/' | LC_ALL=C sort)
partial_want=$(grep -vE '^\s*(#|$)' ../scripts/partial-allowed.txt 2>/dev/null | LC_ALL=C sort)
partial_extra=$(LC_ALL=C comm -23 <(echo "$partial_have") <(echo "$partial_want") | grep -v '^$' || true)
partial_stale=$(LC_ALL=C comm -13 <(echo "$partial_have") <(echo "$partial_want") | grep -v '^$' || true)
if [ -n "$partial_extra" ]; then
  echo "lint: a partial def that scripts/partial-allowed.txt does not list (make it total; PLAN.md Phase 19):"
  echo "$partial_extra" | sed 's/^/  /'
  status=1
fi
if [ -n "$partial_stale" ]; then
  echo "lint: scripts/partial-allowed.txt lists a partial def that does not exist (delete the line):"
  echo "$partial_stale" | sed 's/^/  /'
  status=1
fi

stubs=$(files . | xargs -r grep -nE '\b(STUB|SCAFFOLD)\b' /dev/null || true)
if [ -n "$stubs" ]; then
  echo "lint: stubs in the tree (each must be listed in PROGRESS.md):"
  echo "$stubs" | sed 's/^/  /'
fi
[ "$status" -eq 0 ] && echo "lint: ok"
exit "$status"
