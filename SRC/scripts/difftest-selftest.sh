#!/usr/bin/env bash
# Harness regressions for scripts/difftest.sh (PLAN.md P12R.1a, P12R.1b, P12R.2a): runs difftest.sh on small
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
lg=${LEANGREP:-$root/LEAN/.lake/build/bin/leangrep}
[[ $lg == /* ]] || lg=$PWD/$lg

t=$(mktemp -d) || { echo "selftest: cannot create a temporary directory" >&2; exit 2; }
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
# Writes a marker on every search (not on the version check), so a check can tell that no
# search ran.
printf '#!/bin/sh\n[ "$1" = --version ] || : >%q\nexec %q "$@"\n' "$t/searched" "$rg" >bin/markrg
# Starts, and prints something rg does not: a real mismatch.
printf '#!/bin/sh\necho wrong\n' >bin/wrong
# Reads all of stdin before it searches: never done while a pipe is held open (P12R.2a).
printf '#!/bin/sh\n[ "$1" = --version ] && exec %q --version\ncat >%q\nexec %q "$@" <%q\n' \
  "$lg" "$t/drained" "$lg" "$t/drained" >bin/drainlg
printf '#!/bin/sh\n[ "$1" = --version ] && exec %q --version\ncat >%q\nexec %q "$@" <%q\n' \
  "$rg" "$t/drained" "$rg" "$t/drained" >bin/drainrg
# Passes the version check, then never reads stdin or exits: killed by the live timeout.
printf '#!/bin/sh\n[ "$1" = --version ] && exec %q --version\nexec sleep 30\n' "$rg" >bin/hang
# Searches properly but holds all its output back until it exits: no output while stdin is
# open (P12R.2c).
printf '#!/bin/sh\n[ "$1" = --version ] && exec %q --version\n%q "$@" >%q; r=$?\ncat %q; exit $r\n' \
  "$lg" "$lg" "$t/held" "$t/held" >bin/holdlg
printf '#!/bin/sh\n[ "$1" = --version ] && exec %q --version\n%q "$@" >%q; r=$?\ncat %q; exit $r\n' \
  "$rg" "$rg" "$t/held" "$t/held" >bin/holdrg
chmod +x bin/nointerp bin/halfrg bin/markrg bin/wrong bin/drainlg bin/drainrg bin/hang bin/holdlg bin/holdrg

# A second root for fixture set-up (P12R.1b): difftest.sh finds its fixtures from its own
# path, so a symlink to it in fake/scripts/ reads fake/LEAN/testdata/fixtures/. Each set-up failure
# is a file where a directory must go, so it fails whatever the user's permissions.
mkdir -p fake/scripts fake/LEAN/testdata/fixtures/{good/sub,badrename/.gitignore/x,hasgit}
ln -s "$root/scripts/difftest.sh" fake/scripts/difftest.sh
printf 'ignored\n' >fake/LEAN/testdata/fixtures/good/_gitignore
printf 'deep\n' >fake/LEAN/testdata/fixtures/good/sub/_gitignore
printf 'needle\n' >fake/LEAN/testdata/fixtures/good/ignored
printf 'needle\n' >fake/LEAN/testdata/fixtures/good/sub/deep
printf 'needle\n' >fake/LEAN/testdata/fixtures/good/kept
printf 'x\n' >fake/LEAN/testdata/fixtures/badrename/_gitignore
: >fake/LEAN/testdata/fixtures/badrename/.gitignore/x/y
: >fake/LEAN/testdata/fixtures/hasgit/.git
fake=fake/scripts/difftest.sh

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

# Live pipes (P12R.2a): a search that ends while stdin is held open, and one whose input
# comes in two writes and must reach both binaries whole.
cat >cases/live.sh <<'EOF'
scratch
t_live open 'needle\n' -- -q needle -
t_live close 'nee' 'dle\n' -- needle -
[ "$(<"$work/rg.stdout")" = needle ] && [ "$(<"$work/lg.stdout")" = needle ] ||
  { echo "selftest: the live search did not print 'needle'" >&2; exit 3; }
EOF
cat >cases/live-early.sh <<'EOF'
scratch
t_live early 'needle\n' -- --line-buffered needle -
EOF
cat >cases/live-close.sh <<'EOF'
scratch
t_live close 'needle\n' -- needle -
EOF

# Stdin of each kind (P12R.2b): a FIFO and a socket hold the line that must be searched, a
# terminal makes both search the directory instead.
cat >cases/stdin-kinds.sh <<'EOF'
want() { # TEXT: both binaries printed it
  [ "$(<"$work/rg.stdout")" = "$1" ] && [ "$(<"$work/lg.stdout")" = "$1" ] ||
    { echo "selftest: the search did not print '$1'" >&2; exit 3; }
}
scratch
file d 'dir needle
'
t_fifo 'stdin needle\n' needle
want 'stdin needle'
t_socket 'stdin needle\n' needle
want 'stdin needle'
t_tty needle
want 'd:dir needle'
EOF

# Set-up that fails (P12R.1b). Each must stop the run before the search: the marker line
# after the failure must not print, and bin/markrg must not be asked to search.
setup_case() { # NAME LINES...: cases/NAME.sh, the lines, then a search that must not run
  local n=$1
  shift
  printf '%s\n' "$@" 'echo selftest-marker: still running' 't needle a/b' >"cases/$n.sh"
}
setup_case file-under-file scratch 'file a plain' 'file a/b child'
setup_case filef-under-file scratch 'filef a plain' 'filef a/b child'
setup_case file-first 'file a plain'
setup_case scratch-taken ': >"$work/s$((sections + 1))"' scratch
setup_case copy-taken ': >"$work/s$((sections + 1))"' 'fixture good'
setup_case bad-rename 'fixture badrename'
setup_case has-git 'fixture hasgit'
# A valid fixture: passes only if both _gitignore files became .gitignore and .git/ exists.
cat >cases/good.sh <<'EOF'
fixture good
[ -f "$dir/.gitignore" ] && [ -f "$dir/sub/.gitignore" ] && [ -d "$dir/.git" ] &&
  [ ! -e "$dir/_gitignore" ] || { echo "selftest: the fixture was not set up" >&2; exit 3; }
t needle
[ "$(<"$work/rg.stdout")" = kept:needle ] && [ "$(<"$work/lg.stdout")" = kept:needle ] ||
  { echo "selftest: the ignore rules were not applied" >&2; exit 3; }
EOF

pass=0 fail=0
check() { # NAME WANT-EXIT WANT-TEXT RG LEANGREP [CASEFILE [SCRIPT [VAR=VALUE...]]]: the
  # output must hold WANT-TEXT; an exit 2 must print no summary (so nothing counted as a
  # pass), never reach a set-up case's marker line, and never search; any other exit with
  # bin/markrg as RG must have searched (so the marker is known to work)
  local out code
  rm -f "$t/searched"
  out=$(env RG="$4" LEANGREP="$5" "${@:8}" "${7:-$root/scripts/difftest.sh}" \
    "${6:-cases/positive.sh}" 2>&1)
  code=$?
  if [ "$code" = "$2" ] && grep -qF "$3" <<<"$out" &&
    { [ "$2" != 2 ] || { ! grep -q '^difftest: .* passed' <<<"$out" &&
      ! grep -q selftest-marker <<<"$out" && [ ! -e "$t/searched" ]; }; } &&
    { [ "$2" = 2 ] || [ "$4" != bin/markrg ] || [ -e "$t/searched" ]; }; then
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
check mismatch 1 'difftest: 0 passed, 1 failed' bin/markrg bin/wrong cases/head.sh
sf='set-up failed:' m=bin/markrg l=bin/leangrep
check tmpdir 2 'cannot create a temporary directory' $m $l cases/head.sh '' TMPDIR="$t/none"
check file-under-file 2 "cases/file-under-file.sh:3: $sf file a/b" $m $l cases/file-under-file.sh
check filef-under-file 2 "cases/filef-under-file.sh:3: $sf filef a/b" $m $l cases/filef-under-file.sh
check file-first 2 "cases/file-first.sh:1: $sf file a: call" $m $l cases/file-first.sh
check scratch-taken 2 "cases/scratch-taken.sh:2: $sf scratch: cannot create" $m $l cases/scratch-taken.sh
check copy-taken 2 "cases/copy-taken.sh:2: $sf fixture good: cannot copy" $m $l cases/copy-taken.sh "$fake"
check bad-rename 2 "cases/bad-rename.sh:1: $sf fixture badrename: cannot rename" $m $l cases/bad-rename.sh "$fake"
check has-git 2 "cases/has-git.sh:1: $sf fixture hasgit: cannot create" $m $l cases/has-git.sh "$fake"
check good-fixture 0 'difftest: 1 passed, 0 failed' $m $l cases/good.sh "$fake"
check stdin-kinds 0 'difftest: 3 passed, 0 failed' $m $l cases/stdin-kinds.sh
check live 0 'difftest: 2 passed, 0 failed' $m $l cases/live.sh
check live-drain-leangrep 1 'leangrep did not exit while stdin was held open' $m bin/drainlg cases/live.sh
check live-drain-rg 2 'rg did not exit while stdin was held open' bin/drainrg $l cases/live.sh
check live-early 0 'difftest: 1 passed, 0 failed' $m $l cases/live-early.sh
check live-early-hold-leangrep 1 "first line while stdin was held open differs" $m bin/holdlg cases/live-early.sh
check live-early-hold-rg 2 'rg printed nothing while stdin was held open' bin/holdrg $l cases/live-early.sh
lt=DIFFTEST_LIVE_TIMEOUT=1
check live-hang-both 2 'rg timed out on a live pipe' bin/hang bin/hang cases/live-close.sh '' $lt
check live-hang-leangrep 1 'leangrep timed out (exit 124)' $m bin/hang cases/live-close.sh '' $lt

echo "difftest-selftest: $pass passed, $fail failed"
[ "$fail" -eq 0 ]
