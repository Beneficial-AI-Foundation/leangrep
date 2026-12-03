#!/usr/bin/env bash
# Peak RSS and wall time of the real binary searching many short files with the lazy DFA's cache
# at several --dfa-size-limit values (PLAN.md P17.5, "profile a real worker"; TESTING.md
# section 6). Not a test: it prints a table. The occupancy of each cache, file by file, is what
# the `search-worker` suite prints (Tests/SearchWorkerLazy.lean); this measures the process.
#
# usage: scripts/rss-growth.sh [-n FILES] [-b BINARY] [LIMIT...]
#   -n FILES   number of files (default 3000; each holds a few short lines)
#   -b BINARY  binary under test (default .lake/build/bin/leangrep)
#   LIMIT      --dfa-size-limit values (default: 0 2816 3520 8448 20K 1M 1000M); 0 builds no
#              lazy DFA, so it is the PikeVM-only run every other run's output must equal.
# The pattern is the growth workload's (a lazy DFA of up to 128 states, an inner literal), the
# printer is --column (its sink does match searches), the options are -j1 --no-mmap as in
# scripts/bench.sh. Every run's stdout is hashed and must equal the first run's.
set -uo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
files=3000
bin=$root/LEAN/.lake/build/bin/leangrep
while getopts n:b: opt; do
  case $opt in
    n) files=$OPTARG ;;
    b) bin=$OPTARG ;;
    *) echo "usage: $0 [-n FILES] [-b BINARY] [LIMIT...]" >&2; exit 2 ;;
  esac
done
shift $((OPTIND - 1))
limits=("$@")
[ ${#limits[@]} -eq 0 ] && limits=(0 2816 3520 8448 20K 1M 1000M)
[ -x "$bin" ] || { echo "rss-growth: no binary at $bin (run lake build)" >&2; exit 2; }
[ -x /usr/bin/time ] || { echo "rss-growth: needs /usr/bin/time" >&2; exit 2; }

dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
python3 -I - "$dir" "$files" <<'EOF'
import random, sys
d, n = sys.argv[1], int(sys.argv[2])
r = random.Random(20261123)
for i in range(n):
    out = []
    for _ in range(r.randrange(2, 5)):
        alpha = "cd" if r.randrange(4) == 3 else "ab"
        s = "".join(r.choice(alpha) for _ in range(r.randrange(6, 20)))
        s += [" Error x", "  Error  yy zz", " no here"][r.randrange(3)]
        out.append(s)
    open(f"{d}/f{i:05d}.txt", "w").write("\n".join(out) + "\n")
EOF
pat='(?:[ab]+a[ab]{6}|[cd]+c[cd]{4})\s+Error'
bytes=$(cat "$dir"/*.txt | wc -c)
echo "files: $files, $bytes bytes; binary sha256 $(sha256sum "$bin" | cut -c1-16); pattern $pat"
printf '%-8s %9s %10s  %s\n' limit wall_s peak_kb output
first=
for lim in "${limits[@]}"; do
  tm=$(mktemp)
  out=$( { /usr/bin/time -f '%e %M' -o "$tm" env -i "$bin" -j1 --no-mmap --column --dfa-size-limit "$lim" "$pat" "$dir"/*.txt 2>/dev/null | sha256sum | cut -c1-16; } )
  read -r wall kb < "$tm"; rm -f "$tm"
  [ -z "$first" ] && first=$out
  printf '%-8s %9s %10s  %s %s\n' "$lim" "$wall" "$kb" "$out" "$([ "$out" = "$first" ] && echo same || echo DIFFERENT)"
done
