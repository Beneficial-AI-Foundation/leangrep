#!/bin/bash
# leangrep release for macOS on Apple silicon, offline and reproducible.
#   bash SRC/packaging/macos/release.sh <deps_dir> <out_dir>
# leangrep has no Lake dependencies, so <deps_dir> is not read (VeriLib passes it anyway).
set -euo pipefail
[ $# -eq 2 ] || { echo "usage: $0 <deps_dir> <out_dir>" >&2; exit 2; }
ROOT=$(cd "$(dirname "$0")/../../.." && pwd -P)
mkdir -p "$2"; OUT=$(cd "$2" && pwd -P)
LEAN_VERSION=$(sed -e 's/.*:v//' "$ROOT/SRC/LEAN/lean-toolchain" | tr -d '[:space:]')
TOOLCHAIN=${LEAN_TOOLCHAIN:-$HOME/.elan/toolchains/leanprover--lean4---v$LEAN_VERSION}
OUTPUT=leangrep-macos-arm64.zip
fail() { echo "release.sh: $*" >&2; exit 1; }

[ "$(uname -s)/$(uname -m)" = Darwin/arm64 ] || fail "macOS on Apple silicon required"
"$TOOLCHAIN/bin/lean" --version | grep -q "version $LEAN_VERSION," || fail "$TOOLCHAIN is not Lean $LEAN_VERSION"
: "${SOURCE_DATE_EPOCH:=$(git -C "$ROOT" log -1 --format=%ct)}"; export SOURCE_DATE_EPOCH

# A fixed environment: nothing from the user, the locale or Homebrew leaks in.
export TZ=UTC LC_ALL=C LANG=C PYTHONDONTWRITEBYTECODE=1
export PATH="$TOOLCHAIN/bin:/usr/bin:/bin:/usr/sbin:/sbin"
export MACOSX_DEPLOYMENT_TARGET=14.0 ZERO_AR_DATE=1
unset CFLAGS CPPFLAGS LDFLAGS CC CXX
WORK=$(mktemp -d); WORK=$(cd "$WORK" && pwd -P); trap 'rm -rf "$WORK"' EXIT

# Build CODE, SPEC and PROOF (every proof is checked) and the executable; fail on a sorry.
cd "$ROOT/SRC/LEAN"
lake build > "$WORK/build.log" 2>&1 || { cat "$WORK/build.log"; exit 1; }
cat "$WORK/build.log"
lake build leangrep
if grep -q "declaration uses 'sorry'" "$WORK/build.log"; then echo "sorry in the build" >&2; exit 1; fi
python3 "$ROOT/SRC/packaging/check_axioms.py" "$ROOT/specs.csv" LeangrepProofs PROOF.LeangrepProofs
# The Lean test suites are not run here: they take about an hour (CI runs them on Linux), and on
# macOS eight suites that create files whose names are not UTF-8 cannot run (APFS refuses those
# names; DECISIONS.md A-40).

# Stage, sign ad hoc (VeriLib adds its own signature to the release), pack.
STAGE="$WORK/dist/leangrep"; mkdir -p "$STAGE/bin"
cp .lake/build/bin/leangrep "$STAGE/bin/"
# The license (with the upstream notices) and a short README for users (A-94), not the repository's.
cp "$ROOT/LICENSE" "$STAGE/"
cp "$ROOT/SRC/packaging/README.release.md" "$STAGE/README.md"
strip -S "$STAGE/bin/leangrep"
codesign --force --sign - "$STAGE/bin/leangrep"
otool -l "$STAGE/bin/leangrep" | grep -A3 LC_BUILD_VERSION | grep -q 'minos 14.0' || fail "does not target macOS 14.0"
python3 "$ROOT/SRC/packaging/pack_zip.py" "$STAGE" "$OUT/$OUTPUT"
shasum -a 256 "$OUT/$OUTPUT"
