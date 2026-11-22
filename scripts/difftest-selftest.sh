#!/usr/bin/env bash
# Harness regressions for scripts/difftest.sh (PLAN.md P12R.1a): runs difftest.sh on small
# case files and checks its exit code and summary. difftest.sh runs this first when it is
# given no case files.
#
# usage: scripts/difftest-selftest.sh
# env:   RG, LEANGREP as for difftest.sh (resolved here, then passed on as relative links)
# exit:  0 every check passed, 1 some check failed, 2 cannot run
set -uo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)
rg=$(command -v "${RG:-rg}") || { echo "selftest: oracle rg not found (set RG)" >&2; exit 2; }
[[ $rg == /* ]] || rg=$PWD/$rg
lg=${LEANGREP:-$root/.lake/build/bin/leangrep}
[[ $lg == /* ]] || lg=$PWD/$lg

t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
cd "$t" || exit 2
# The documented relative oracle path, and a relative link for the port, each a relative
# symlink to a link that names the real binary.
mkdir -p real bin reference/target/release cases
ln -s "$rg" real/rg
ln -s "$lg" real/leangrep
ln -s ../../../real/rg reference/target/release/rg
ln -s ../real/leangrep bin/leangrep
printf '#!/nonexistent/interpreter\n' >bin/nointerp
# Passes the version check, then cannot start its search (exit 127 from the shell).
printf '#!/bin/sh\n[ "$1" = --version ] && exec %q --version\nexec /nonexistent/rg "$@"\n' \
  "$rg" >bin/halfrg
chmod +x bin/nointerp bin/halfrg

# A positive search, run in the work directory and in a subdirectory, that checks the
# match was really printed by both; and rg's own error status 2, which compares normally.
cat >cases/positive.sh <<'EOF'
saw_needle() {
  [ "$(<"$work/rg.stdout")" = "$1" ] && [ "$(<"$work/lg.stdout")" = "$1" ] ||
    { echo "selftest: the search did not print '$1'" >&2; exit 3; }
}
scratch
file a 'needle
'
file d/b 'needle
'
t needle a
saw_needle needle
t_in d needle b
saw_needle needle
t_head 1 needle a
saw_needle needle
t_stdin a needle
saw_needle needle
t_full needle a
t needle missing
EOF
# The pipe mode, whose exit code is read from PIPESTATUS, alone.
cat >cases/head.sh <<'EOF'
scratch
file a 'needle
'
t_head 1 needle a
EOF

pass=0 fail=0
check() { # NAME WANT-EXIT WANT-TEXT RG LEANGREP [CASEFILE]: the output must hold WANT-TEXT,
  # and an exit 2 must print no summary (so nothing counted as a pass)
  local out code
  out=$(RG=$4 LEANGREP=$5 "$root/scripts/difftest.sh" "${6:-cases/positive.sh}" 2>&1)
  code=$?
  if [ "$code" = "$2" ] && grep -qF "$3" <<<"$out" &&
    { [ "$2" != 2 ] || ! grep -q '^difftest: .* passed' <<<"$out"; }; then
    pass=$((pass + 1))
  else
    fail=$((fail + 1))
    echo "selftest FAIL $1: exit $code (want $2 and '$3')"
    sed 's/^/    /' <<<"$out" | head -n 8
  fi
}

nf='not found or not executable' nl='could not be launched'
check relative-links 0 'difftest: 6 passed, 0 failed' reference/target/release/rg bin/leangrep
check missing-leangrep 2 "$nf" reference/target/release/rg bin/missing
check missing-rg 2 "$nf" bin/missing bin/leangrep
check nointerp-leangrep 2 "lg $nl (exit 127)" reference/target/release/rg bin/nointerp
check nointerp-rg 2 'is not ripgrep' bin/nointerp bin/leangrep
check both-fail-alike 2 "rg $nl (exit 127)" bin/halfrg bin/halfrg
check both-fail-alike-head 2 "rg $nl (exit 127)" bin/halfrg bin/halfrg cases/head.sh

echo "difftest-selftest: $pass passed, $fail failed"
[ "$fail" -eq 0 ]
