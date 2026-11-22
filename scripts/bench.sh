#!/usr/bin/env bash
# Benchmark: wall time of rg and leangrep on a fixed corpus (PLAN.md P12.1), and an
# optional CPU profile of leangrep. The cases follow ripgrep's own benchsuite
# (reference/ripgrep/benchsuite/benchsuite): a tree of many files in place of its
# Linux checkout, one big text file in place of its subtitles.
#
# usage: scripts/bench.sh [-n RUNS] [-t SECONDS] [-p] [CASE-PREFIX...]
#   -n RUNS     runs per binary and case, the fastest is reported (default 3)
#   -t SECONDS  timeout of one leangrep run (default 120); a run that hits it prints "> N"
#   -p          also profile one leangrep run of each case with gperftools' libprofiler.so
#               and print its top functions; the profile is kept in .lake/bench/prof/
#   CASE-PREFIX only the cases whose name starts with one of these (default: all)
# env:  RG        oracle binary       (default: rg on PATH; must be $RG_VERSION)
#       LEANGREP  binary under test   (default: .lake/build/bin/leangrep)
#       PPROF     profile reader      (default: the first of pprof, google-pprof, jeprof)
#
# Both binaries run as in scripts/difftest.sh: `-j1 --no-mmap` first (D-009), an empty
# environment (no config file, no global gitignore), stdout to a file. A case says "ok"
# when the two stdouts and exit codes are the same, "DIFF" when not: a number for a
# wrong answer is not a measurement.
#
# The corpus is made once, in .lake/bench/, from reference/ (scripts/fetch-reference.sh
# pins it): tree/ is reference/ without any `target/` directory (cargo's output, not
# part of what the fetch script makes); one.txt is every file rg searches in tree/ that
# holds no NUL byte, concatenated in path order. Delete .lake/bench/ to rebuild it.
# The header prints rg's file and byte counts of both, so runs on another corpus show.
set -uo pipefail

RG_VERSION=15.2.0 # must match DECISIONS.md D-001
INJECT=(-j1 --no-mmap)

root=$(cd "$(dirname "$0")/.." && pwd)
runs=3 timeout=120 profile=0
while getopts n:t:p opt; do
  case $opt in
    n) runs=$OPTARG ;;
    t) timeout=$OPTARG ;;
    p) profile=1 ;;
    *) echo "usage: $0 [-n RUNS] [-t SECONDS] [-p] [CASE-PREFIX...]" >&2; exit 2 ;;
  esac
done
shift $((OPTIND - 1))
prefixes=("$@")

RG=$(command -v "${RG:-rg}") || { echo "bench: oracle rg not found (set RG)" >&2; exit 2; }
LEANGREP=${LEANGREP:-$root/.lake/build/bin/leangrep}
[ -x "$LEANGREP" ] || { echo "bench: $LEANGREP not found; run 'lake build'" >&2; exit 2; }
[ "$("$RG" --version | head -n1 | cut -d' ' -f1-2)" = "ripgrep $RG_VERSION" ] ||
  { echo "bench: $RG is not ripgrep $RG_VERSION (see scripts/difftest.sh)" >&2; exit 2; }
[ -d "$root/reference/ripgrep" ] || { echo "bench: no reference/; run scripts/fetch-reference.sh" >&2; exit 2; }
if [ $profile = 1 ]; then
  lib=$(ls /usr/lib/libprofiler.so /usr/lib64/libprofiler.so /usr/lib/x86_64-linux-gnu/libprofiler.so 2>/dev/null | head -n1)
  PPROF=${PPROF:-$(command -v pprof google-pprof jeprof | head -n1)}
  [ -n "$lib" ] && [ -n "$PPROF" ] || { echo "bench: -p needs gperftools (libprofiler.so) and pprof or jeprof" >&2; exit 2; }
fi

bench=$root/.lake/bench
tree=$bench/tree one=$bench/one.txt
if [ ! -d "$tree" ]; then
  echo "bench: making the corpus in $bench" >&2
  rm -rf "$bench" && mkdir -p "$tree" || exit 2
  tar -C "$root/reference" --exclude=./target --exclude='./*/target' -cf - . | tar -C "$tree" -xf - || exit 2
  (cd "$tree" || exit 2
    "$RG" -j1 --files </dev/null | LC_ALL=C sort > "$bench/files"
    "$RG" -j1 -a -l '\x00' </dev/null | LC_ALL=C sort > "$bench/binary"
    LC_ALL=C comm -23 "$bench/files" "$bench/binary" | tr '\n' '\0' | xargs -0 cat > "$one") || exit 2
  [ "$("$RG" -a -c '\x00' "$one")" = "" ] || { echo "bench: one.txt holds a NUL" >&2; exit 2; }
fi
: > "$bench/empty.txt"
mkdir -p "$bench/home" "$bench/out" "$bench/prof"

stats() { # DIR PATH...: rg's "files searched" and "bytes searched" for a search of PATH...
  (cd "$1" && shift && env -i PATH=/usr/bin:/bin "$RG" "${INJECT[@]}" --stats -c zzzzqqqq "$@" </dev/null) |
    awk '/files searched|bytes searched/ { printf "%s %s %s  ", $1, $2, $3 }'
}
echo "rg: $RG"
echo "leangrep: $LEANGREP ($(git -C "$root" rev-parse --short HEAD 2>/dev/null))"
echo "tree: $(stats "$tree")"
echo "one:  $(stats "$bench" one.txt)"
echo "runs: $runs, fastest shown; times in seconds"
printf '%-28s %10s %10s %8s  %s\n' case rg leangrep ratio output

# time_one WHERE BIN OUT ARGS...: run BIN once; print "MILLISECONDS EXITCODE". WHERE is
# tree (inside tree/, no path: as the benchsuite runs in the Linux checkout), pipe (the
# same, stdout through a pipe instead of a file), one (one.txt) or empty (an empty file).
time_one() {
  local where=$1 bin=$2 out=$3; shift 3
  local dir=$tree paths=()
  case $where in
    one) dir=$bench paths=(one.txt) ;;
    empty) dir=$bench paths=(empty.txt) ;;
  esac
  (
    cd "$dir" || exit 2
    cmd=(timeout "$timeout" env -i HOME="$bench/home" PATH=/usr/bin:/bin "${pass_env[@]}" "${extra_env[@]}"
      "$bin" "${INJECT[@]}" "$@" "${paths[@]}")
    t0=$(date +%s%N)
    if [ "$where" = pipe ]; then "${cmd[@]}" 2>/dev/null </dev/null | cat > "$out"; code=${PIPESTATUS[0]}
    else "${cmd[@]}" > "$out" 2>/dev/null </dev/null; code=$?; fi
    t1=$(date +%s%N)
    echo "$(( (t1 - t0) / 1000000 )) $code"
  )
}

# fastest WHERE BIN OUT ARGS...: the fastest of $runs runs, as "MILLISECONDS EXITCODE".
fastest() {
  local best='' r ms code
  for ((r = 0; r < runs; r++)); do
    read -r ms code < <(time_one "$@")
    [ "$code" = 124 ] && { echo "timeout 124"; return; }
    { [ -z "$best" ] || [ "$ms" -lt "$best" ]; } && best=$ms
  done
  echo "$best $code"
}

secs() { printf '%d.%03d' $(($1 / 1000)) $(($1 % 1000)); }

failures=0 extra_env=()
# Kept through the empty environment: leangrep's switch for its inner literals (TESTING.md 6).
pass_env=(${LEANGREP_NO_INNER_LITERALS+LEANGREP_NO_INNER_LITERALS=1})
bench() { # NAME WHERE ARGS...
  local name=$1 where=$2; shift 2
  if [ ${#prefixes[@]} -gt 0 ]; then
    local p hit=0
    for p in "${prefixes[@]}"; do [[ $name == "$p"* ]] && hit=1; done
    [ $hit = 1 ] || return 0
  fi
  local rg_ms rg_code lg_ms lg_code verdict ratio lg_shown
  read -r rg_ms rg_code < <(fastest "$where" "$RG" "$bench/out/rg" "$@")
  read -r lg_ms lg_code < <(fastest "$where" "$LEANGREP" "$bench/out/lg" "$@")
  if [ "$lg_ms" = timeout ]; then
    verdict=timeout lg_shown="> $timeout" ratio=-
  else
    lg_shown=$(secs "$lg_ms")
    ratio=$(( lg_ms / (rg_ms > 0 ? rg_ms : 1) ))x
    if [ "$rg_code" = "$lg_code" ] && cmp -s "$bench/out/rg" "$bench/out/lg"; then verdict=ok
    else verdict="DIFF (exit $rg_code/$lg_code)"; failures=$((failures + 1)); fi
  fi
  printf '%-28s %10s %10s %8s  %s\n' "$name" "$(secs "$rg_ms")" "$lg_shown" "$ratio" "$verdict"
  if [ $profile = 1 ]; then
    extra_env=(LD_PRELOAD="$lib" CPUPROFILE="$bench/prof/$name.prof" CPUPROFILE_FREQUENCY=1000)
    time_one "$where" "$LEANGREP" "$bench/out/lg" "$@" > /dev/null
    extra_env=()
    "$PPROF" --text "$LEANGREP" "$bench/prof/$name.prof" 2>/dev/null | sed -n '1,26p' | sed 's/^/    /'
  fi
}

# Patterns: Utf8Sequences is a rare literal (as PM_RESUME in the Linux tree), and the
# others are the benchsuite's shapes with words of this corpus.
lit=Utf8Sequences
alt='Utf8Sequences|LookMatcher|ByteClasses|SparseSet'
nolit='\w{5}\s+\w{5}\s+\w{5}\s+\w{5}\s+\w{5}'

bench tree_files              tree --files
bench tree_files_pipe         pipe --files
bench tree_literal            tree -n "$lit"
bench tree_literal_pipe       pipe -n "$lit"
bench tree_literal_casei      tree -n -i "$lit"
bench tree_re_literal_suffix  tree -n '[A-Z]+Error'
bench tree_word               tree -n -w "$lit"
bench tree_unicode_greek      tree -n '\p{Greek}'
bench tree_unicode_word       tree -n '\wAh'
bench tree_no_literal         tree -n "$nolit"
bench tree_alternates         tree -n "$alt"
bench tree_alternates_casei   tree -n -i "$alt"
bench tree_type               tree -n -t rust "$lit"
bench one_literal             one "$lit"
bench one_literal_casei       one -i "$lit"
bench one_literal_word        one -n -w "$lit"
bench one_alternate           one -n "$alt"
bench one_surrounding_words   one -n '\w+\s+Error\s+\w+'
bench one_no_literal          one -n "$nolit"
bench one_dense               one -n fn
bench one_invert              one -n -v zzzzqqqq
bench one_every_line          one -c ''
bench one_only_matching       one -o -r '[$1]' '(\w+)Error'
bench one_multiline           one -U -c 'Error\n\s*\}'
bench start_literal           empty "$lit"
bench start_unicode           empty "$nolit"
bench start_unicode_casei     empty -i "$nolit"

[ $failures = 0 ] || { echo "bench: $failures case(s) differ from rg" >&2; exit 1; }
