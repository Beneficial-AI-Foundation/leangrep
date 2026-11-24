#!/usr/bin/env bash
# Mechanical checks for the CLAUDE.md rules that grep can enforce.
# usage: scripts/lint.sh        exit: 0 clean, 1 violations
set -uo pipefail
cd "$(dirname "$0")/.."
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
io_ok='^(Main\.lean|Leangrep\.lean|Tests/|Leangrep/(Core|Cli|Walkdir)(/|\.lean)|.*/IO(/|\.lean))'
pure() { files '^Leangrep(/|\.lean)' | grep -vE "$io_ok" | tr '\n' '|' | sed 's/|$//'; }
pure_filter="^($(pure))\$"

check "'sorry' is not allowed" '\bsorry\b' .
check "panic!/unreachable! needs a trailing '-- unreachable: <why>' comment (no placeholder panics)" \
  '\b(panic|unreachable)!' . '-- unreachable: '
# Leangrep/Os/IO.lean is the one module with a C shim and no Lean body for its `@[extern]`
# declarations, so it may use both `@[extern]` and `opaque` (DECISIONS.md A-18, P11.15b).
check "'opaque' is not allowed (no opaque FFI)" '^\s*(private |protected )?opaque\b' '^Leangrep(/|\.lean)' \
  '^Leangrep/Os/IO\.lean:'
check "@[extern] is only allowed in Leangrep/Memchr and Leangrep/Os/IO" '@\[[^]]*\bextern\b' . \
  '^Leangrep/(Memchr(/|\.lean)|Os/IO\.lean:)'
if [ "$pure_filter" != '^()$' ]; then
  check "IO in a pure-core module (move it to an IO.lean / IO/ module, Leangrep/Core or Leangrep/Cli)" \
    '\bIO\b' "$pure_filter" ':[0-9]+:\s*(--|/-)'
  check "implemented_by/unsafe in a pure-core module" '\b(implemented_by|unsafe)\b' "$pure_filter"
fi

# The proof library (PLAN.md Phase 13 rule 4): nothing unfinished, nothing imports it.
check "LeangrepProofs: no admit, axiom, native_decide, partial, opaque, unsafe or implemented_by" \
  '\b(admit|native_decide|implemented_by|unsafe)\b|^\s*(private |protected )?(axiom|partial|opaque)\b' \
  '^LeangrepProofs(/|\.lean)'
# `bv_decide` gives each lemma an axiom of its own (PLAN.md Phase 13 rule 5, DECISIONS.md A-25), so
# it is an error anywhere in the proof library (P13.21, session 194, removed the one exemption).
check "LeangrepProofs: bv_decide is not allowed (it adds an axiom per lemma; prove by hand)" '\bbv_decide\b' \
  '^LeangrepProofs(/|\.lean)'
check "LeangrepProofs may be imported only by LeangrepProofs" '^import LeangrepProofs' \
  '^(Leangrep|Tests|tools)(/|\.lean)|^Main\.lean'

# The runnable glob semantics is one text in two places (PLAN.md P13.17): the proof library
# proves things about it, suite `glob` runs it, and neither imports the other.
block() { sed -n '/^-- BEGIN matchesB/,/^-- END matchesB/p' "$1" 2>/dev/null; }
if [ -e LeangrepProofs/Globset/Glob.lean ]; then
  if [ -z "$(block Tests/Glob.lean)" ] || [ "$(block Tests/Glob.lean)" != "$(block LeangrepProofs/Globset/Glob.lean)" ]; then
    echo "lint: the matchesB block differs between Tests/Glob.lean and LeangrepProofs/Globset/Glob.lean"
    status=1
  fi
fi

stubs=$(files . | xargs -r grep -nE '\b(STUB|SCAFFOLD)\b' /dev/null || true)
if [ -n "$stubs" ]; then
  echo "lint: stubs in the tree (each must be listed in PROGRESS.md):"
  echo "$stubs" | sed 's/^/  /'
fi
[ "$status" -eq 0 ] && echo "lint: ok"
exit "$status"
