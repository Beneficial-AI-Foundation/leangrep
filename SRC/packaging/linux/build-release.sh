#!/bin/sh
# Builds, checks and packs the Linux release of leangrep, offline and reproducibly.
#   SRC/packaging/linux/build-release.sh LEAN_PREFIX OUT_ARCHIVE
# leangrep has no Lake dependencies, so there is no DEPS_DIR. The C shims (SRC/LEAN/c) are
# compiled by the lakefile with the system `cc` (Debian 12: gcc).
set -eu
[ $# -eq 2 ] || { echo "usage: $0 LEAN_PREFIX OUT_ARCHIVE" >&2; exit 2; }
lean=$1 out=$2
: "${SOURCE_DATE_EPOCH:?SOURCE_DATE_EPOCH must be set}"
export PATH="$lean/bin:$PATH" TZ=UTC LC_ALL=C.UTF-8
root=$(cd "$(dirname "$0")/../../.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

# 1. Build the libraries (CODE, SPEC, PROOF: every proof is checked) and the executable. Lean
#    reports every sorry as "declaration uses 'sorry'"; fail on it (comments that mention sorry
#    are fine).
cd "$root/SRC/LEAN"
lake build > "$work/build.log" 2>&1 || { cat "$work/build.log"; exit 1; }
cat "$work/build.log"
lake build leangrep
if grep -q "declaration uses 'sorry'" "$work/build.log"; then echo "sorry in the build" >&2; exit 1; fi

# 2. Checks: the axiom audit of specs.csv. The Lean test suites (`lake test`, 63 suites) are not
#    run here: they take about an hour on a shared builder, and VeriLib allows two hours per run,
#    build included. CI runs them, with the house-rule lint (SRC/scripts/lint.sh), on every push.
python3 "$root/SRC/packaging/check_axioms.py" "$root/specs.csv" LeangrepProofs PROOF.LeangrepProofs

# 3. Stage.
dist="$work/dist/leangrep"
mkdir -p "$dist/bin"
cp .lake/build/bin/leangrep "$dist/bin/"
# The license (with the upstream notices) and a short README for users (A-94), not the repository's.
cp "$root/LICENSE" "$dist/"
cp "$root/SRC/packaging/README.release.md" "$dist/README.md"
strip "$dist/bin/leangrep"

# 4. Pack deterministically.
(cd "$work/dist" && tar --sort=name --mtime="@$SOURCE_DATE_EPOCH" --owner=0 --group=0 --numeric-owner \
  --mode=a+rX,u+w,go-w --pax-option=exthdr.name=%d/PaxHeaders/%f,delete=atime,delete=ctime \
  -cf - leangrep) | gzip -n -9 > "$out"
echo "wrote $out"; sha256sum "$out"
