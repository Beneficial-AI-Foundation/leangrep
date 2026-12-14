#!/usr/bin/env bash
# Benchmark: wall time of rg and leangrep on a fixed corpus (PLAN.md P12.1, P12.8a), and
# an optional CPU profile of leangrep. The cases follow ripgrep's own benchsuite
# (reference/ripgrep/benchsuite/benchsuite): a tree of many files in place of its
# Linux checkout, one big text file in place of its subtitles; then the controls of P12.8a.
#
# usage: scripts/bench.sh [--controls] [-n RUNS] [-t SECONDS] [-g] [-p | -P N] [CASE-PREFIX...]
#   --controls  run only the three supplementary rows of P18.1 (ctl_*), never the 54 cases;
#               without it those rows never run
#   -n RUNS     runs per binary and case, the fastest is reported (default 3)
#   -t SECONDS  timeout of one run of either binary (default 120)
#   -g          also time GNU grep (see "GNU grep" below); the extra columns come last, so the
#               rows without -g are unchanged
#   -p          also profile one leangrep run of each case with gperftools' libprofiler.so
#               and print its top functions; the profiles are kept in this invocation's own
#               directory, whose path the header and every report print (see "Private paths")
#   -P N        the same with N profiled runs, summed (short cases need several)
#   CASE-PREFIX only the cases whose name starts with one of these (default: all)
# env:  RG        oracle binary       (default: rg on PATH; must be $RG_VERSION)
#       LEANGREP  binary under test   (default: .lake/build/bin/leangrep)
#       GREP      GNU grep for -g     (default: /usr/bin/grep; must say "GNU grep", not ugrep or a wrapper)
#       PPROF     profile reader      (default: the first of pprof, google-pprof, jeprof)
#       BENCH_DIR the corpus directory (default: .lake/bench; made if absent, see "The corpus")
#       BENCH_RUNS the directory of the runs' output (default: /dev/shm/leangrep-bench-UID; made if
#                 absent; must be on tmpfs, else exit 2; see "Private paths")
#
# Both binaries run as in scripts/difftest.sh: `-j1 --no-mmap` first (D-009), an empty
# environment (no config file, no global gitignore), stdout to a file. Every run of both
# binaries, the profiled ones included, is checked against the first rg run: same exit code
# and same stdout (the json_* cases after difftest.sh's `normalise` of elapsed times). A case
# says "ok" when all agree, "DIFF" when one does not (a number for a wrong answer is not a
# measurement), "TIMEOUT" or "PROFILE FAILED" when a run did not complete. Any of the last
# three makes the script exit 1 once every case has run.
#
# The corpus. It is made once, in $BENCH_DIR (default .lake/bench/), from reference/
# (scripts/fetch-reference.sh pins it): tree/ is reference/ without any `target/` directory
# (cargo's output, not part of what the fetch script makes); one.txt is every file rg searches
# in tree/ that holds no NUL byte, concatenated in path order; gen/ holds the controls made from
# one.txt. Delete $BENCH_DIR (or gen/) to rebuild. The header prints rg's file and byte counts
# and content hashes of the corpus, and the hashes of both binaries, so runs on another corpus
# or binary show. Making it is serialised by flock on $BENCH_DIR.lock (outside the directory)
# and published by a rename of a completed sibling, so that two invocations at once (one
# waits) never see a half-built corpus. The supplementary files of --controls live in
# $BENCH_DIR/controls/, outside gen/, so the gen: hash of the 54 cases does not change.
#
# Private paths (A-35, P18.1b). Every invocation makes its own directory, $BENCH_RUNS/run.XXXXXX,
# for the output of each run, rg's reference output and the peak-RSS files. $BENCH_RUNS is on a RAM
# disk (tmpfs, default /dev/shm/leangrep-bench-UID): a timed run's stdout then costs no disk I/O,
# and the script refuses (exit 2) a directory on another file system. The header prints the
# directory and its file system type. Nothing of it is in a tree that is regenerated, two
# invocations can run at once, and it is removed on exit. The profiles (-p, -P N) are on the
# disk, in $BENCH_DIR.runs/prof.XXXXXX, which is kept and whose path the header prints.
#
# Times. Each run is timed with the nanosecond clock (`date +%s%N`) and its raw time is kept
# whole: the run lists (the "ms:" and "grep:" lines) are milliseconds with six decimals, which
# is exactly nanoseconds. The cell of a row is the fastest run truncated to a millisecond.
#
# GNU grep (-g). grep has other flags, so each case has its own arguments (grep_case below),
# chosen so that grep does the same job as rg and gives the same bytes:
#   - No -j1/--no-mmap (grep is single-threaded and does not map files). Same empty environment,
#     except LC_ALL, which is set explicitly: grep's behaviour depends on the locale and rg's does not.
#   - Two locales, two columns. grep-U runs in C.UTF-8: rg is always Unicode (\w, \s, \b, -i,
#     \p{..}), so only a UTF-8 locale is like for like, and every comparison should use this
#     column. grep-C runs in LC_ALL=C: bytes and ASCII-only classes, much faster on the
#     Unicode-heavy cases, and NOT equivalent to rg there (shown only because the output
#     check happens to pass where the corpus has no non-ASCII word characters).
#   - Recursion: a tree case is `grep -r -I --exclude-dir='.*' --exclude='.*'` (rg skips hidden
#     files and binary files; grep's globs match base names only, so it cannot also express rg's
#     .gitignore/.ignore rules). The header prints the files and bytes that differ.
#     -I abandons a file at its first matching line that is not valid UTF-8 (12 corpus files
#     are not), where rg searches the bytes: where that changes the output the cell says DIFF.
#   - One file (one, empty, gen:...): -a, because rg searches a file with no NUL as text, while
#     grep in a UTF-8 locale stops at a line that is not valid UTF-8.
#   - A cell holds a time only if grep's output and exit code are exactly rg's (a number for a
#     wrong answer is not a measurement). The one equivalence allowed: `rg -c` prints nothing
#     for a file with no match, `grep -c` prints 0 (both exit 1). Otherwise DIFF; n/a where grep
#     has no such feature (--files, --json, -r replacement, -U); TIMEOUT.
#   - grep's cells never change the exit status: they are informational.
set -uo pipefail

RG_VERSION=15.2.0 # must match DECISIONS.md D-001
INJECT=(-j1 --no-mmap)

root=$(cd "$(dirname "$0")/.." && pwd)
runs=3 timeout=120 profile=0 grep_on=0 controls_on=0
args=()
for a in "$@"; do # getopts has no long options
  if [ "$a" = --controls ]; then controls_on=1; else args+=("$a"); fi
done
set -- "${args[@]+"${args[@]}"}"
while getopts n:t:gpP: opt; do
  case $opt in
    n) runs=$OPTARG ;;
    t) timeout=$OPTARG ;;
    g) grep_on=1 ;;
    p) profile=1 ;;
    P) profile=$OPTARG ;;
    *) echo "usage: $0 [--controls] [-n RUNS] [-t SECONDS] [-g] [-p | -P N] [CASE-PREFIX...]" >&2; exit 2 ;;
  esac
done
shift $((OPTIND - 1))
prefixes=("$@")

RG=$(command -v "${RG:-rg}") || { echo "bench: oracle rg not found (set RG)" >&2; exit 2; }
LEANGREP=${LEANGREP:-$root/LEAN/.lake/build/bin/leangrep}
[ -x "$LEANGREP" ] || { echo "bench: $LEANGREP not found; run 'lake build'" >&2; exit 2; }
LEANGREP=$(realpath -s "$LEANGREP") # the runs change directory
[ -x /usr/bin/time ] || { echo "bench: needs GNU time at /usr/bin/time (peak RSS)" >&2; exit 2; }
[ "$("$RG" --version | head -n1 | cut -d' ' -f1-2)" = "ripgrep $RG_VERSION" ] ||
  { echo "bench: $RG is not ripgrep $RG_VERSION (see scripts/difftest.sh)" >&2; exit 2; }
[ -d "$root/reference/ripgrep" ] || { echo "bench: no reference/; run scripts/fetch-reference.sh" >&2; exit 2; }
GREP_UTF8=C.UTF-8 # the locale of the grep-U column (codepoint ranges, unlike en_US.UTF-8's collation)
GREP_TREE=(-r -I --exclude-dir='.*' --exclude='.*') # grep's walk of tree/ (see "GNU grep" above)
if [ "$grep_on" = 1 ]; then
  GREP=$(command -v "${GREP:-/usr/bin/grep}") || { echo "bench: GNU grep not found (set GREP)" >&2; exit 2; }
  case $("$GREP" --version 2>&1 | head -n1) in
    "grep (GNU grep)"*) ;;
    *) echo "bench: $GREP is not GNU grep (a ugrep wrapper? set GREP=/usr/bin/grep)" >&2; exit 2 ;;
  esac
  # One two-byte character is one character only in a UTF-8 locale.
  [ "$(printf '\xc3\xa9\n' | LC_ALL=$GREP_UTF8 "$GREP" -c '^.$')" = 1 ] ||
    { echo "bench: $GREP_UTF8 is not a UTF-8 locale here (see locale -a)" >&2; exit 2; }
  GREP=$(realpath -s "$GREP")
fi
if [ "$profile" != 0 ]; then
  lib=$(ls /usr/lib/libprofiler.so /usr/lib64/libprofiler.so /usr/lib/x86_64-linux-gnu/libprofiler.so 2>/dev/null | head -n1)
  PPROF=${PPROF:-$(command -v pprof google-pprof jeprof | head -n1)}
  [ -n "$lib" ] && [ -n "$PPROF" ] || { echo "bench: -p needs gperftools (libprofiler.so) and pprof or jeprof" >&2; exit 2; }
fi

bench=$(realpath -m "${BENCH_DIR:-$root/LEAN/.lake/bench}")
tree=$bench/tree one=$bench/one.txt gen=$bench/gen controls=$bench/controls
runs_dir=${BENCH_RUNS:-/dev/shm/leangrep-bench-$(id -u)}
mkdir -p "$(dirname "$bench")" "$runs_dir" || exit 2
runs_dir=$(realpath -m "$runs_dir")
runs_fs=$(stat -f -c %T "$runs_dir") # one invocation's files are never on the disk (A-35)
[ "$runs_fs" = tmpfs ] ||
  { echo "bench: $runs_dir is on $runs_fs, not tmpfs: set BENCH_RUNS to a directory on a RAM disk (A-35)" >&2; exit 2; }

# make_gen GENDIR TREE ONE: the controls of P12.8a, all made from one.txt or by count.
make_gen() {
  local g=$1 t=$2 o=$3
  mkdir -p "$g" || return 1
  (cd "$g" || exit 2
    yes aaaaaaaaaaaaaax | head -n 65536 > ml1.txt   # 1 MiB of 16-byte lines
    yes aaaaaaaaaaaaaax | head -n 262144 > ml4.txt  # 4 MiB
    head -c 2000000 "$o" > slice2.txt
    head -c 8000000 "$o" > slice8.txt
    "$RG" -o -N -w '[A-Za-z_][A-Za-z0-9_]{5,}' "$o" </dev/null | LC_ALL=C sort -u > words
    awk 'NR % 181 == 1' words > words100.txt
    awk 'NR % 18 == 1' words > words1k.txt
    head -n 10000 words > words10k.txt
    # 1,000 ignore rules of five shapes globset sorts into different strategies: a literal
    # name, an extension, a prefix, a suffix, and a general glob.
    awk 'NR % 18 == 2 && n < 200 { n++; print $0; print "*." $0; print $0 "*"; print "*" $0; print "**/" $0 "/*.[ch]" }' \
      words > ignore.txt
    # the 400 of them that globset matches without a regex under gitignore's
    # literal_separator (a name, an extension)
    awk 'NR % 5 == 1 || NR % 5 == 2' ignore.txt > ignore_strategies.txt
    # every directory two levels under tree/, the roots of the many-root walk
    (cd "$t" && find . -mindepth 2 -maxdepth 2 -type d | LC_ALL=C sort) > roots.txt
    # 400 ignore rules globset sorts into its suffix strategy (`**/w/x`, `**/w/y/z`; P12.10b). The
    # prefix strategy has none: gitignore turns `w/**` into `w/**/*`, which is a regex glob.
    awk 'NR % 18 == 2 && n < 200 { n++; print "**/" $0 "/x"; print "**/" $0 "/y/z" }' words > ignore_suffix.txt
    touch done) || return 1
}

# make_controls DIR: the two synthetic files of --controls (P18.1 step 6), 1,048,576 bytes each,
# every line a match of `.`: 65,536 lines of 15 letters, and 256 lines of 4,095 letters.
make_controls() {
  mkdir -p "$1" || return 1
  (cd "$1" || exit 2
    yes aaaaaaaaaaaaaax | head -n 65536 > short_lines.txt
    long=$(head -c 4094 /dev/zero | tr '\0' a)x
    yes "$long" | head -n 256 > long_lines.txt
    # (`yes` dies of SIGPIPE: pipefail would make that the subshell's status)
    [ "$(stat -c %s short_lines.txt long_lines.txt | sort -u)" = 1048576 ]) || return 1
}

# ensure_corpus: run under the lock. A corpus is complete when tree/ and gen/done exist (what
# every corpus made by this script has had). A missing corpus is built in a sibling directory
# and published by a rename; a directory that is neither missing nor complete is refused, not
# deleted.
ensure_corpus() {
  if [ ! -d "$tree" ]; then
    if [ -n "$(ls -A "$bench" 2>/dev/null)" ]; then
      echo "bench: $bench exists but has no tree/ (a cut short build of an older script?): remove it and run again" >&2
      return 2
    fi
    echo "bench: making the corpus in $bench" >&2
    rm -rf "$bench".tmp.* # a build that was cut short: the lock says nobody is making one now
    local tmp; tmp=$(mktemp -d "$bench.tmp.XXXXXX") || return 2
    mkdir -p "$tmp/tree" "$tmp/home" && : > "$tmp/empty.txt" || return 2
    tar -C "$root/reference" --exclude=./target --exclude='./*/target' -cf - . | tar -C "$tmp/tree" -xf - || return 2
    (cd "$tmp/tree" || exit 2
      "$RG" -j1 --files </dev/null | LC_ALL=C sort > "$tmp/files"
      "$RG" -j1 -a -l '\x00' </dev/null | LC_ALL=C sort > "$tmp/binary"
      LC_ALL=C comm -23 "$tmp/files" "$tmp/binary" | tr '\n' '\0' | xargs -0 cat > "$tmp/one.txt") || return 2
    [ "$("$RG" -a -c '\x00' "$tmp/one.txt")" = "" ] || { echo "bench: one.txt holds a NUL" >&2; return 2; }
    echo "bench: making the controls in $gen" >&2
    make_gen "$tmp/gen" "$tmp/tree" "$tmp/one.txt" || return 2
    chmod 750 "$tmp" && mv -T "$tmp" "$bench" || return 2
  elif [ ! -e "$gen/done" ]; then # `delete gen/ to remake only those`
    echo "bench: making the controls in $gen" >&2
    rm -rf "$gen".tmp.* "$gen"
    make_gen "$gen.tmp.$$" "$tree" "$one" && mv -T "$gen.tmp.$$" "$gen" || return 2
  fi
  [ -e "$gen/ignore_suffix.txt" ] || awk 'NR % 18 == 2 && n < 200 { n++; print "**/" $0 "/x"; print "**/" $0 "/y/z" }' \
    "$gen/words" > "$gen/ignore_suffix.txt" || return 2
  mkdir -p "$bench/home" && { [ -e "$bench/empty.txt" ] || : > "$bench/empty.txt"; } || return 2
  if [ "$controls_on" = 1 ] && [ ! -d "$controls" ]; then
    echo "bench: making the supplementary files in $controls" >&2
    rm -rf "$controls".tmp.*
    make_controls "$controls.tmp.$$" && mv -T "$controls.tmp.$$" "$controls" || return 2
  fi
}
exec 9> "$bench.lock" || exit 2
if ! flock -n 9; then echo "bench: waiting for the corpus lock ($bench.lock)" >&2; flock 9; fi
ensure_corpus || exit 2
flock -u 9; exec 9>&- # no timed run holds the lock

work=$(mktemp -d "$runs_dir/run.XXXXXX") || exit 2 # this invocation's own paths, on tmpfs
trap 'rm -rf "$work"' EXIT
prof_dir=''
if [ "$profile" != 0 ]; then # kept, on the disk
  mkdir -p "$bench.runs" && prof_dir=$(mktemp -d "$bench.runs/prof.XXXXXX") || exit 2
fi

stats() { # DIR PATH...: rg's "files searched" and "bytes searched" for a search of PATH...
  (cd "$1" && shift && env -i PATH=/usr/bin:/bin "$RG" "${INJECT[@]}" --stats -c zzzzqqqq "$@" </dev/null) |
    awk '/files searched|bytes searched/ { printf "%s %s %s  ", $1, $2, $3 }'
}
hash() { sha256sum | cut -c1-16; } # stdin
treehash() { # DIR: a hash of every file's path and contents under DIR
  (cd "$1" && find . -type f -print0 | LC_ALL=C sort -z | xargs -0 sha256sum | hash)
}
dirty=$(git -C "$root" status --porcelain -- LEAN/CODE LEAN/c LEAN/lakefile.lean 2>/dev/null | head -c1)
echo "rg: $RG (sha256 $(hash < "$RG"))"
echo "leangrep: $LEANGREP (sha256 $(hash < "$LEANGREP"); tree HEAD $(git -C "$root" rev-parse --short HEAD 2>/dev/null)${dirty:++changes})"
echo "tree: $(stats "$tree")sha256 $(treehash "$tree")"
echo "one:  $(stats "$bench" one.txt)sha256 $(hash < "$one")"
echo "gen:  sha256 $(treehash "$gen")"
[ "$controls_on" = 1 ] && echo "controls: sha256 $(treehash "$controls") ($(cd "$controls" && ls | tr '\n' ' ' | sed 's/ $//'))"
echo "runs dir: $work ($runs_fs)"
[ "$profile" != 0 ] && echo "profiles: $prof_dir (kept)"
if [ "$grep_on" = 1 ]; then
  echo "grep: $GREP (sha256 $(hash < "$GREP"); $("$GREP" --version 2>&1 | head -n1)); grep-U runs in LC_ALL=$GREP_UTF8, grep-C in LC_ALL=C"
  # The files grep visits with the tree flags (-c prints a line for every file it opens, a binary file
  # skipped by -I included) against the files rg searches (`--files`), in files and bytes.
  fileset_delta() {
    local d rgl=$work/rg.files grl=$work/grep.files
    (cd "$tree" || exit 2
      env -i HOME="$bench/home" PATH=/usr/bin:/bin "$RG" "${INJECT[@]}" --files </dev/null | LC_ALL=C sort > "$rgl"
      env -i HOME="$bench/home" PATH=/usr/bin:/bin LC_ALL=$GREP_UTF8 "$GREP" "${GREP_TREE[@]}" -c '' </dev/null 2>/dev/null |
        sed 's/:[0-9]*$//' | LC_ALL=C sort > "$grl"
      for d in "rg only:$(LC_ALL=C comm -23 "$rgl" "$grl")" "grep only:$(LC_ALL=C comm -13 "$rgl" "$grl")"; do
        local n=0 b=0 f
        while IFS= read -r f; do [ -n "$f" ] || continue; n=$((n + 1)); b=$((b + $(stat -c %s "$f"))); done <<< "${d#*:}"
        printf '%s %d files %d bytes; ' "${d%%:*}" "$n" "$b"
      done
      echo "of $(wc -l < "$rgl") files rg searches")
  }
  echo "grep tree file set: $(fileset_delta)"
fi
echo "runs: $runs, fastest shown, all listed below each case (milliseconds, six decimals); times in seconds; peak RSS in MB"
printf '%-28s %8s %9s %7s %6s %6s  %s' case rg leangrep ratio rg-MB lg-MB output
[ "$grep_on" = 1 ] && printf ' %8s %8s' grep-U grep-C
echo

# normalise: stdin to stdout with every elapsed time of --json replaced by <T>, as in
# scripts/difftest.sh (the two orders of the duration object).
normalise() {
  LC_ALL=C sed -E \
    -e 's/"secs":[0-9]+,"nanos":[0-9]{1,9},"human":"[0-9]+\.[0-9]{6}s"/"secs":<T>,"nanos":<T>,"human":"<T>"/g' \
    -e 's/"human":"[0-9]+\.[0-9]{6}s","nanos":[0-9]{1,9},"secs":[0-9]+/"human":"<T>","nanos":<T>,"secs":<T>/g'
}

# time_one WHERE BIN OUT ARGS...: run BIN once; print "NANOSECONDS EXITCODE PEAK-RSS-KB".
# WHERE is tree (inside tree/, no path: as the benchsuite runs in the Linux checkout), pipe
# (the same, stdout through a pipe instead of a file), one (one.txt), empty (an empty file),
# gen:FILE (a file of gen/) or ctl:FILE (a file of controls/). The time includes GNU time's and
# env's own start (under 1 ms).
time_one() {
  local where=$1 bin=$2 out=$3; shift 3
  local dir=$tree paths=()
  case $where in
    one) dir=$bench paths=(one.txt) ;;
    empty) dir=$bench paths=(empty.txt) ;;
    gen:*) dir=$gen paths=("${where#gen:}") ;;
    ctl:*) dir=$controls paths=("${where#ctl:}") ;;
  esac
  (
    cd "$dir" || exit 2
    rm -f "$out.rss"
    cmd=(timeout "$timeout" /usr/bin/time -o "$out.rss" -f %M "${wrap[@]}"
      env -i HOME="$bench/home" PATH=/usr/bin:/bin "${pass_env[@]}" "${extra_env[@]}"
      "$bin" "${inject[@]}" "$@" "${paths[@]}")
    t0=$(date +%s%N)
    if [ "$where" = pipe ]; then "${cmd[@]}" 2>/dev/null </dev/null | cat > "$out"; code=${PIPESTATUS[0]}
    else "${cmd[@]}" > "$out" 2>/dev/null </dev/null; code=$?; fi
    t1=$(date +%s%N)
    echo "$((t1 - t0)) $code $(tail -n1 "$out.rss" 2>/dev/null || echo 0)"
  )
}

# check OUT CODE: is this run's output the reference's? The first call of a case (rg's first
# run) makes the reference.
check() {
  local ref=$work/ref
  [ -n "$norm" ] && { normalise < "$1" > "$1.n" && mv "$1.n" "$1"; }
  if [ ! -e "$ref.code" ]; then cp "$1" "$ref" && echo "$2" > "$ref.code"; return; fi
  [ "$2" = "$(<"$ref.code")" ] && cmp -s "$1" "$ref"
}

# reps WHERE BIN OUT ARGS...: $runs checked runs; prints "BEST-NS VERDICT PEAK-KB MS,MS,...
# LAST-EXIT" (the run list in milliseconds with six decimals, exact nanoseconds), VERDICT ok,
# diff or timeout (a timeout ends the runs).
reps() {
  local best='' all='' kb=0 verdict=ok r ms code k
  for ((r = 0; r < runs; r++)); do
    read -r ms code k < <(time_one "$@")
    all+=${all:+,}$(fms "$ms")
    [ "$code" = 124 ] && { verdict=timeout; break; }
    $checker "$3" "$code" || verdict=diff
    { [ -z "$best" ] || [ "$ms" -lt "$best" ]; } && best=$ms
    [ "$k" -gt "$kb" ] && kb=$k
  done
  echo "${best:-0} $verdict $kb $all $code"
}

secs() { printf '%d.%03d' $(($1 / 1000000000)) $(($1 / 1000000 % 1000)); } # nanoseconds: seconds, truncated to a ms
fms() { printf '%d.%06d' $(($1 / 1000000)) $(($1 % 1000000)); }             # nanoseconds: milliseconds, exact
mb() { printf '%d.%d' $(($1 / 1024)) $(($1 % 1024 * 10 / 1024)); }

failures=0 incomplete=0 extra_env=() wrap=() norm='' inject=("${INJECT[@]}") checker=check gargs=() gna='' gna_c=''

# grep_case NAME: set gargs to the arguments of GNU grep (before the file paths) that do rg's job
# for the case, or gna to the reason grep cannot (gna_c: only the C locale cannot). -E where the
# pattern has \w, \s, \b, an alternation or an interval; -P only where grep has no other way
# (\p{..}: PCRE2, another engine than the -E cases, and its \p{Greek} is Script_Extensions, so
# \p{sc:Greek} is rg's Script); a literal is left to grep's own choice of searcher.
# Returns 1 when there are no arguments.
grep_case() {
  gargs=() gna='' gna_c=''
  local t=("${GREP_TREE[@]}")
  case $1 in
    tree_literal|tree_literal_pipe) gargs=("${t[@]}" -n "$lit") ;;
    tree_literal_casei)     gargs=("${t[@]}" -n -i "$lit") ;;
    tree_re_literal_suffix) gargs=("${t[@]}" -n -E '[A-Z]+Error') ;;
    tree_word)              gargs=("${t[@]}" -n -w "$lit") ;;
    tree_unicode_greek)     gargs=("${t[@]}" -n -P '\p{sc:Greek}'); gna_c='needs a UTF-8 locale (-P \p{..})' ;;
    tree_unicode_word)      gargs=("${t[@]}" -n -E '\wAh') ;;
    tree_no_literal)        gargs=("${t[@]}" -n -E "$nolit") ;;
    tree_alternates)        gargs=("${t[@]}" -n -E "$alt") ;;
    tree_alternates_casei)  gargs=("${t[@]}" -n -i -E "$alt") ;;
    tree_type)              gargs=("${t[@]}" --include='*.rs' -n "$lit") ;;
    one_literal)            gargs=(-a "$lit") ;;
    one_literal_casei)      gargs=(-a -i "$lit") ;;
    one_literal_word)       gargs=(-a -n -w "$lit") ;;
    one_alternate)          gargs=(-a -n -E "$alt") ;;
    one_surrounding_words)  gargs=(-a -n -E '\w+\s+Error\s+\w+') ;;
    one_no_literal)         gargs=(-a -n -E "$nolit") ;;
    one_dense)              gargs=(-a -n fn) ;;
    one_invert)             gargs=(-a -n -v zzzzqqqq) ;;
    one_every_line)         gargs=(-a -c '') ;;
    one_miss)               gargs=(-a -c zzzzqqqq) ;;
    one_only_matching_count) gargs=(-a -c -E '(\w+)Error') ;;
    one_alternate_casei)    gargs=(-a -n -i -E "$alt") ;;
    one_unicode_boundary)   gargs=(-a -c -E '\b\w{12}\b') ;;
    out_invert_2m|out_invert_8m) gargs=(-a -n -v zzzzqqqq) ;;
    start_literal)          gargs=(-a "$lit") ;;
    start_unicode)          gargs=(-a -E "$nolit") ;;
    start_unicode_casei)    gargs=(-a -i -E "$nolit") ;;
    compile_words_*)        gargs=(-a -F -f "$gen/words${1#compile_words_}.txt") ;;
    one_count_dense)        gargs=(-a -c e) ;;
    one_count_invert_dense) gargs=(-a -c -v e) ;;
    one_words_*)            gargs=(-a -c -F -f "$gen/words${1#one_words_}.txt") ;;
    one_count_matches_dense|one_only_matching_dense) gna='grep cannot count matches (-c counts lines)' ;;
    ctl_short_lines|ctl_long_lines) gargs=(-a -c .) ;;
    ctl_words_100_w)        gargs=(-a -c -w -F -f "$gen/words100.txt") ;;
    tree_files*|walk_*)     gna='grep cannot list files (no --files)' ;;
    json_*)                 gna='grep has no JSON output' ;;
    one_only_matching|one_dense_captures) gna='grep has no replacement (rg -r)' ;;
    one_multiline|ml_dense_*) gna='grep has no multi-line search (-z is another model)' ;;
    *)                      gna='no grep arguments for this case' ;;
  esac
  [ -z "$gna" ]
}

# gcheck OUT CODE: is a grep run's output and exit code rg's? Read-only: the reference is rg's
# first run of the case, made by check. One difference is allowed: `rg -c` prints nothing for a
# file with no match and `grep -c` prints 0.
gcheck() {
  local ref=$work/ref
  [ -e "$ref.code" ] && [ "$2" = "$(<"$ref.code")" ] || return 1
  cmp -s "$1" "$ref" && return 0
  [[ " ${gargs[*]} " == *" -c "* ]] && [ ! -s "$ref" ] && [ "$(<"$1")" = 0 ]
}

# grep_cell LOCALE WHERE: GNU grep with $gargs in that locale, $runs checked runs:
# "CELL PEAK-KB MS,MS,... LAST-EXIT"; CELL is the best time in seconds, or DIFF or TIMEOUT.
grep_cell() {
  local loc=$1 where=$2 ms v kb all code
  inject=() extra_env=(LC_ALL="$loc") checker=gcheck # (a subshell: the caller is not changed)
  read -r ms v kb all code < <(reps "$where" "$GREP" "$work/gr" "${gargs[@]}")
  case $v in
    ok) echo "$(secs "$ms") $kb $all $code" ;;
    diff) echo "DIFF $kb $all $code" ;;
    *) echo "TIMEOUT $kb $all $code" ;;
  esac
}

# Kept through the empty environment: leangrep's switch for its inner literals (TESTING.md 6).
pass_env=(${LEANGREP_NO_INNER_LITERALS+LEANGREP_NO_INNER_LITERALS=1})
bench() { # NAME WHERE ARGS...; json_* cases compare after `normalise`
  local name=$1 where=$2; shift 2
  if [ ${#prefixes[@]} -gt 0 ]; then
    local p hit=0
    for p in "${prefixes[@]}"; do [[ $name == "$p"* ]] && hit=1; done
    [ $hit = 1 ] || return 0
  fi
  norm=''; [[ $name == json_* ]] && norm=1
  rm -f "$work/ref" "$work/ref.code"
  local rg_ms rg_v rg_kb rg_all rg_code lg_ms lg_v lg_kb lg_all lg_code verdict ratio
  read -r rg_ms rg_v rg_kb rg_all rg_code < <(reps "$where" "$RG" "$work/rg" "$@")
  if [ "$rg_v" = ok ]; then
    read -r lg_ms lg_v lg_kb lg_all lg_code < <(reps "$where" "$LEANGREP" "$work/lg" "$@")
  else lg_ms=0 lg_v=skipped lg_kb=0 lg_all=- lg_code=-; fi
  ratio=$(( (lg_ms / 1000000) / (rg_ms >= 1000000 ? rg_ms / 1000000 : 1) ))x
  [ "$lg_v" = ok ] || ratio=-
  case $rg_v/$lg_v in
    ok/ok) verdict=ok ;;
    timeout/*) verdict="TIMEOUT (rg > $timeout s)"; incomplete=$((incomplete + 1)) ;;
    */timeout) verdict="TIMEOUT (leangrep > $timeout s)"; incomplete=$((incomplete + 1)) ;;
    diff/*) verdict="DIFF (rg's own runs differ)"; failures=$((failures + 1)) ;;
    *) verdict="DIFF (exit $rg_code/$lg_code)"; failures=$((failures + 1)) ;;
  esac
  # GNU grep, informational: its cells never change the exit status.
  local gu_cell='' gc_cell='' gu_kb=0 gu_all='' gu_code='' gc_all='' gc_code=''
  gna='' gna_c=''
  if [ "$grep_on" = 1 ]; then
    if [ "$rg_v" != ok ]; then gu_cell=- gc_cell=-
    elif ! grep_case "$name"; then gu_cell=n/a gc_cell=n/a
    else
      read -r gu_cell gu_kb gu_all gu_code < <(grep_cell "$GREP_UTF8" "$where")
      if [ -n "$gna_c" ]; then gc_cell=n/a
      else read -r gc_cell _ gc_all gc_code < <(grep_cell C "$where"); fi
    fi
  fi
  printf '%-28s %8s %9s %7s %6s %6s  %s' "$name" "$(secs "$rg_ms")" "$(secs "$lg_ms")" "$ratio" \
    "$(mb "$rg_kb")" "$(mb "$lg_kb")" "$verdict"
  [ "$grep_on" = 1 ] && printf ' %8s %8s' "$gu_cell" "$gc_cell"
  echo
  echo "    ms: rg $rg_all; leangrep $lg_all"
  if [ "$grep_on" = 1 ]; then
    if [ -n "$gna" ]; then echo "    grep: n/a ($gna)"
    elif [ -n "$gu_all" ]; then
      echo "    grep: U ms $gu_all (exit $gu_code, $(mb "$gu_kb") MB); C ms ${gc_all:-n/a}${gc_code:+ (exit $gc_code)}${gna_c:+ ($gna_c)}"
    fi
  fi
  [ "$profile" != 0 ] && [ "$verdict" = ok ] && prof "$name" "$where" "$@"
}

# prof NAME WHERE ARGS...: $profile profiled runs of leangrep, each checked like the timed
# ones, summed by the reader. Old profiles of the case are removed first. Address-space
# randomisation is off for these runs (setarch -R), so that the reader can put the samples
# of several runs under the same symbols.
prof() {
  local name=$1 where=$2; shift 2
  local i ms code k files=() report=$prof_dir/$name.txt why=''
  rm -f "$prof_dir/$name".*prof "$report"
  for ((i = 1; i <= profile; i++)); do
    files+=("$prof_dir/$name.$i.prof")
    extra_env=(LD_PRELOAD="$lib" CPUPROFILE="${files[-1]}" CPUPROFILE_FREQUENCY=1000)
    wrap=(setarch "$(uname -m)" -R)
    read -r ms code k < <(time_one "$where" "$LEANGREP" "$work/lg" "$@")
    extra_env=() wrap=()
    [ "$code" = 124 ] && { why="run $i timed out"; break; }
    check "$work/lg" "$code" || { why="run $i: output or exit code differs"; break; }
    [ -s "${files[-1]}" ] || { why="run $i wrote no profile"; break; }
  done
  [ -z "$why" ] && { "$PPROF" --text "$LEANGREP" "${files[@]}" > "$report" 2>/dev/null &&
    grep -q '^Total: [0-9]* samples' "$report" || why="the reader failed"; }
  if [ -z "$why" ]; then sed -n '1,26p' "$report" | sed 's/^/    /'; echo "    profile: $prof_dir/$name.*.prof; report $report"
  else echo "    PROFILE FAILED ($why)"; incomplete=$((incomplete + 1)); fi
}

# Patterns: Utf8Sequences is a rare literal (as PM_RESUME in the Linux tree), and the
# others are the benchsuite's shapes with words of this corpus.
lit=Utf8Sequences
alt='Utf8Sequences|LookMatcher|ByteClasses|SparseSet'
nolit='\w{5}\s+\w{5}\s+\w{5}\s+\w{5}\s+\w{5}'

if [ "$controls_on" = 1 ]; then
# The supplementary suite of P18.1 (--controls; PLAN.md Phase 18 step 6), outside the 54 cases and
# their geometric means. Two files of 1,048,576 bytes in which every line matches `.`: 65,536
# lines of 15 letters, and 256 lines of 4,095 letters (what a line costs, against what a byte
# costs); then a word list searched whole-word in the mixed text of one.txt.
bench ctl_short_lines         ctl:short_lines.txt -c .
bench ctl_long_lines          ctl:long_lines.txt -c .
bench ctl_words_100_w         one -c -w -F -f "$gen/words100.txt"
else # the 54 cases of every Phase 18 table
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

# The controls of P12.8a (PLAN.md), by question.
# Dense multiline count: does the work grow with the square of the input?
bench ml_dense_1m             gen:ml1.txt -U -c 'x\n'
bench ml_dense_4m             gen:ml4.txt -U -c 'x\n'
# Skipping alone: a miss, nothing printed. Output: two sizes each of Standard and JSON.
bench one_miss                one -c zzzzqqqq
bench out_invert_2m           gen:slice2.txt -n -v zzzzqqqq
bench out_invert_8m           gen:slice8.txt -n -v zzzzqqqq
bench json_invert_2m          gen:slice2.txt --json -v zzzzqqqq
bench json_invert_8m          gen:slice8.txt --json -v zzzzqqqq
# Captures: the same pattern counted; and dense explicit captures.
bench one_only_matching_count one -c '(\w+)Error'
bench one_dense_captures      one -o -r '$1' '(f)n\b'
# Alternations and case-insensitive literals.
bench one_alternate_casei     one -n -i "$alt"
bench one_needles_dense       one -c -i -e fn -e fo -e fi
bench one_needles_long        one -c -e "$(printf 'e%.0s' {1..60})" -e "$(printf ' %.0s' {1..60})"
# Unicode word boundaries with no selective literal.
bench one_unicode_boundary    one -c '\b\w{12}\b'
# Walk and compile: many roots, many ignore rules, and -F -f word lists on an empty file.
bench walk_many_roots         tree --files $(cat "$gen/roots.txt")
bench walk_ignore_rules       tree --files --ignore-file "$gen/ignore.txt"
bench walk_ignore_strategies  tree --files --ignore-file "$gen/ignore_strategies.txt"
bench walk_ignore_suffix      tree --files --ignore-file "$gen/ignore_suffix.txt"
bench compile_words_100       empty -F -f "$gen/words100.txt"
bench compile_words_1k        empty -F -f "$gen/words1k.txt"
bench compile_words_10k       empty -F -f "$gen/words10k.txt"
# The dense controls of P18.1 (PLAN.md Phase 18): what a matching line and a match cost when
# there are many (one engine entry per matching line; match iteration inside a line; the invert
# path without printing), and -F -f word lists searched, not only compiled.
bench one_count_dense         one -c e
bench one_count_matches_dense one --count-matches e
bench one_only_matching_dense one -c -o '[A-Z]\w+'
bench one_count_invert_dense  one -c -v e
bench one_words_100           one -c -F -f "$gen/words100.txt"
bench one_words_1k            one -c -F -f "$gen/words1k.txt"
bench one_words_10k           one -c -F -f "$gen/words10k.txt"
fi

[ $failures = 0 ] || echo "bench: $failures case(s) differ from rg" >&2
[ $incomplete = 0 ] || echo "bench: $incomplete case(s) did not complete (timeout or profiler)" >&2
[ $failures = 0 ] && [ $incomplete = 0 ]
