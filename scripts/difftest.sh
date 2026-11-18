#!/usr/bin/env bash
# Differential test: run the real rg and our binary with the same arguments in
# the same directory, and compare stdout (byte for byte), the exit code, and
# whether anything was written to stderr (the stderr text itself is not compared).
#
# usage: scripts/difftest.sh [-v] [CASEFILE...]     default: testdata/diff/*.sh
#   -v   for each failing case, also show a diff of the two stdouts
# env:  RG        oracle binary       (default: rg on PATH; must be $RG_VERSION)
#       LEANGREP  binary under test   (default: .lake/build/bin/leangrep)
# exit: 0 all cases pass, 1 some case fails, 2 the harness itself cannot run, or a
#       case could not be set up (a case passes only if both binaries really ran)
#
# A case file is bash, sourced by this script. It may call:
#   fixture NAME        work in a fresh copy of testdata/fixtures/NAME. Every file
#                       named `_gitignore` becomes `.gitignore`, and an empty
#                       `.git/` is added so rg treats the copy as a repository.
#   scratch             work in a fresh empty directory (no `.git/`)
#   file PATH TEXT      create PATH there with TEXT, verbatim
#   filef PATH FORMAT   same, but FORMAT goes through printf %b (\0, \xHH, \n ...)
#   t ARGS...           run both binaries with ARGS and compare
#   t_stdin FILE ARGS.. same, with stdin read from FILE
#   t_in SUBDIR ARGS... same as t, but run inside SUBDIR of the work directory
#   t_env K=V ARGS...   same as t, with one more variable in the (empty) environment
#   t_full ARGS...      same as t, with stdout to /dev/full, where every write fails.
#                       Only the exit code and stderr are compared.
#   t_head N ARGS...    same as t, with stdout piped to `head -n N`, which closes the
#                       pipe after N lines. head's output is the stdout compared.
#   t_closed ARGS...    same as t, with stdin closed instead of /dev/null
# See TESTING.md for conventions.
set -uo pipefail

RG_VERSION=15.2.0 # must match DECISIONS.md D-001
# Prepended to every command line, for both binaries (DECISIONS.md D-009):
#   -j1        one thread, so results come out in a deterministic order
#   --no-mmap  the port never mmaps, and rg's mmap path detects binary files differently
INJECT=(-j1 --no-mmap)

root=$(cd "$(dirname "$0")/.." && pwd)
verbose=0
while getopts v opt; do
  case $opt in
    v) verbose=1 ;;
    *) echo "usage: $0 [-v] [CASEFILE...]" >&2; exit 2 ;;
  esac
done
shift $((OPTIND - 1))

RG=$(command -v "${RG:-rg}") || { echo "difftest: oracle rg not found (set RG)" >&2; exit 2; }
LEANGREP=${LEANGREP:-$root/.lake/build/bin/leangrep}
[ -x "$LEANGREP" ] || { echo "difftest: $LEANGREP not found; run 'lake build'" >&2; exit 2; }
if [ "$("$RG" --version | head -n1 | cut -d' ' -f1-2)" != "ripgrep $RG_VERSION" ]; then
  echo "difftest: $RG is not ripgrep $RG_VERSION, the version this port follows." >&2
  echo "  Build the pinned oracle and point RG at it (see TESTING.md):" >&2
  echo "  cargo build --release --locked --manifest-path reference/ripgrep/Cargo.toml --target-dir reference/target" >&2
  exit 2
fi

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir "$work/home"
dir='' sections=0 pass=0 fail=0

fixture() {
  [ -d "$root/testdata/fixtures/$1" ] || { echo "difftest: no fixture '$1'" >&2; exit 2; }
  sections=$((sections + 1)) dir=$work/s$sections
  cp -a "$root/testdata/fixtures/$1" "$dir"
  find "$dir" -name _gitignore -execdir mv {} .gitignore \;
  mkdir "$dir/.git"
}

scratch() {
  sections=$((sections + 1)) dir=$work/s$sections
  mkdir "$dir"
}

file() {
  mkdir -p "$(dirname "$dir/$1")" && printf '%s' "$2" >"$dir/$1"
}

filef() {
  mkdir -p "$(dirname "$dir/$1")" && printf '%b' "$2" >"$dir/$1"
}

# run_one BIN OUT STDIN ARGS...: empty environment, so no RIPGREP_CONFIG_PATH and
# no user-level git config or global gitignore can leak into either run.
# STDIN is a file, or the word `closed`. The caller's `sink` says where stdout goes:
# unset (a file), `full` or `head:N`.
# OUT.code is written only after the binary has run, and the last run's files are
# removed first. So if the directory or stdin cannot be set up, nothing stale is
# left to compare, and run_one fails.
run_one() {
  local bin=$1 out=$2 stdin=$3
  shift 3
  rm -f "$out.stdout" "$out.stderr" "$out.code"
  (
    cd "$dir/${cwd:-}" || exit
    if [ "$stdin" = closed ]; then exec <&-; else exec <"$stdin" || exit; fi
    cmd=(env -i HOME="$work/home" PATH=/usr/bin:/bin ${extra_env:+"$extra_env"}
      "$bin" "${INJECT[@]}" "$@")
    case ${sink:-file} in
      file) "${cmd[@]}" >"$out.stdout" 2>"$out.stderr"; echo $? >"$out.code" ;;
      full) : >"$out.stdout"; "${cmd[@]}" >/dev/full 2>"$out.stderr"; echo $? >"$out.code" ;;
      head:*)
        "${cmd[@]}" 2>"$out.stderr" | head -n "${sink#head:}" >"$out.stdout"
        echo "${PIPESTATUS[0]}" >"$out.code" ;;
    esac
  )
  [ -e "$out.code" ]
}

compare() { # STDIN ARGS...
  [ -n "$dir" ] || { echo "difftest: call 'fixture' or 'scratch' before 't'" >&2; exit 2; }
  local stdin=$1 where="${BASH_SOURCE[2]#"$root"/}:${BASH_LINENO[1]}" why=''
  shift
  run_one "$RG" "$work/rg" "$stdin" "$@" && run_one "$LEANGREP" "$work/lg" "$stdin" "$@" || {
    echo "difftest: $where: the case did not run: cannot enter '${cwd:-.}' or read stdin from '$stdin'" >&2
    exit 2
  }
  local rc lc
  rc=$(<"$work/rg.code") lc=$(<"$work/lg.code")
  [ "$rc" = "$lc" ] || why+=" [exit: rg=$rc leangrep=$lc]"
  cmp -s "$work/rg.stdout" "$work/lg.stdout" || why+=" [stdout differs]"
  if [ -s "$work/rg.stderr" ] && [ ! -s "$work/lg.stderr" ]; then
    why+=" [rg wrote to stderr, leangrep did not]"
  elif [ ! -s "$work/rg.stderr" ] && [ -s "$work/lg.stderr" ]; then
    why+=" [leangrep wrote to stderr, rg did not]"
  fi
  if [ -z "$why" ]; then
    pass=$((pass + 1))
    return
  fi
  fail=$((fail + 1))
  echo "FAIL $where: rg ${*@Q}$why"
  if [ "$verbose" = 1 ]; then
    diff -u --label rg --label leangrep \
      <(cat -v "$work/rg.stdout") <(cat -v "$work/lg.stdout") | head -n 40 | sed 's/^/    /'
    [ -s "$work/lg.stderr" ] && head -n 5 "$work/lg.stderr" | sed 's/^/    leangrep stderr: /'
  fi
}

t() { compare /dev/null "$@"; }
t_in() {
  local cwd=$1
  shift
  compare /dev/null "$@"
}
t_env() { # NAME=VALUE ARGS...: like t, with one more environment variable
  local extra_env=$1
  shift
  compare /dev/null "$@"
}
t_stdin() {
  local stdin=$dir/$1
  shift
  compare "$stdin" "$@"
}
t_full() { # ARGS...: stdout is /dev/full
  local sink=full
  compare /dev/null "$@"
}
t_head() { # N ARGS...: stdout is a pipe to `head -n N`
  local sink=head:$1
  shift
  compare /dev/null "$@"
}
t_closed() { compare closed "$@"; } # ARGS...: stdin is closed

if [ $# -eq 0 ]; then
  set -- "$root"/testdata/diff/*.sh
fi
for casefile in "$@"; do
  [ -f "$casefile" ] || { echo "difftest: no such case file: $casefile" >&2; exit 2; }
  dir=''
  # shellcheck disable=SC1090
  source "$casefile"
done

echo "difftest: $pass passed, $fail failed"
[ "$fail" -eq 0 ]
