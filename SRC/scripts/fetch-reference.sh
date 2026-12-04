#!/usr/bin/env bash
# Recreate ./reference (gitignored): the ripgrep source at the pinned tag plus
# the dependency crates at the versions in ripgrep's Cargo.lock.
# Idempotent. Crate tarballs are verified against the Cargo.lock sha256.
# The pins here must match DECISIONS.md (D-001, D-002).
set -euo pipefail

RIPGREP_TAG=15.2.0
RIPGREP_COMMIT=e89fff89ac9af12e8d4ce9d5fd07beb408ca730f
# Crates whose version + checksum come from ripgrep's Cargo.lock.
LOCKED_CRATES=(regex regex-syntax regex-automata memchr aho-corasick bstr walkdir same-file termcolor lexopt
  encoding_rs encoding_rs_io cfg-if)
# Not in ripgrep's Cargo.lock (it is a dev-dependency of the regex crates):
# name version sha256. Documents the TOML test-data format.
EXTRA_CRATES=("regex-test 0.1.1 da40f0939bc4c598b4326abdbb363a8987aa43d0526e5624aefcf3ed90344e62")

root=$(cd "$(dirname "$0")/.." && pwd)
ref=$root/reference
mkdir -p "$ref"

if [ ! -d "$ref/ripgrep/.git" ]; then
  git clone --quiet https://github.com/BurntSushi/ripgrep.git "$ref/ripgrep"
fi
if [ "$(git -C "$ref/ripgrep" rev-parse HEAD)" != "$RIPGREP_COMMIT" ]; then
  git -C "$ref/ripgrep" checkout --quiet --detach "$RIPGREP_TAG"
fi
[ "$(git -C "$ref/ripgrep" rev-parse HEAD)" = "$RIPGREP_COMMIT" ] ||
  { echo "ripgrep checkout is not $RIPGREP_COMMIT" >&2; exit 1; }

fetch_crate() { # name version sha256
  local name=$1 version=$2 sha=$3 dir="$ref/$1-$2" tmp
  if [ -d "$dir" ]; then echo "ok       $name-$version"; return; fi
  tmp=$(mktemp -d)
  curl -fsSL -A leangrep-fetch-reference -o "$tmp/c.crate" \
    "https://static.crates.io/crates/$name/$name-$version.crate"
  echo "$sha  $tmp/c.crate" | sha256sum --check --quiet
  mkdir "$tmp/x"
  tar -xzf "$tmp/c.crate" -C "$tmp/x"
  [ "$(ls -A "$tmp/x")" = "$name-$version" ] ||
    { echo "unexpected layout in $name-$version.crate" >&2; exit 1; }
  mv "$tmp/x/$name-$version" "$dir"
  rm -rf "$tmp"
  echo "fetched  $name-$version"
}

lock=$ref/ripgrep/Cargo.lock
for name in "${LOCKED_CRATES[@]}"; do
  read -r version sha < <(awk -v n="$name" '
    $0 == "name = \"" n "\"" { hit = 1; next }
    hit && /^version = /  { gsub(/"/, "", $3); v = $3 }
    hit && /^checksum = / { gsub(/"/, "", $3); print v, $3; exit }
    hit && /^$/           { exit }' "$lock")
  [ -n "${sha:-}" ] || { echo "$name not found in Cargo.lock" >&2; exit 1; }
  fetch_crate "$name" "$version" "$sha"
done
for spec in "${EXTRA_CRATES[@]}"; do
  # shellcheck disable=SC2086
  fetch_crate $spec
done

# The regex crate tarball ships testdata/*.toml but leaves out testdata/fowler/,
# which regex-automata's suite also loads. Take those from the regex git repo at
# the tag matching the locked regex version.
regex_version=$(basename "$ref"/regex-[0-9]*) && regex_version=${regex_version#regex-}
fowler=$ref/regex-fowler-$regex_version
if [ -d "$fowler" ]; then
  echo "ok       regex-fowler-$regex_version"
else
  tmp=$(mktemp -d)
  for f in basic nullsubexpr repetition; do
    curl -fsSL -A leangrep-fetch-reference -o "$tmp/$f.toml" \
      "https://raw.githubusercontent.com/rust-lang/regex/$regex_version/testdata/fowler/$f.toml"
  done
  (cd "$tmp" && sha256sum --check --quiet <<'EOF'
a82c7e233451cd7cfe0c3d817f3a1ab44478bb81ae62432efdd515fa8370275e  basic.toml
cd812e7e8fa0469253b34f0db93b5883c9d8b9740fc4f7825a38e7df880a4eed  nullsubexpr.toml
8c09164f064b3db81309c53483863bdcec493781644de162416e9f485e772615  repetition.toml
EOF
  )
  mv "$tmp" "$fowler"
  echo "fetched  regex-fowler-$regex_version"
fi

# lean-regex (PLAN.md Phase 20): a verified Lean regex engine whose proofs Phase 20 follows for
# structure. Read only; nothing builds it (it needs Mathlib, D-020). Pinned by commit.
LEAN_REGEX_COMMIT=b268c97d00d171eef2989c27af9687f93af24f80
if [ ! -d "$ref/lean-regex/.git" ]; then
  git clone --quiet https://github.com/pandaman64/lean-regex.git "$ref/lean-regex"
fi
if [ "$(git -C "$ref/lean-regex" rev-parse HEAD)" != "$LEAN_REGEX_COMMIT" ]; then
  git -C "$ref/lean-regex" fetch --quiet origin "$LEAN_REGEX_COMMIT" 2>/dev/null || true
  git -C "$ref/lean-regex" checkout --quiet --detach "$LEAN_REGEX_COMMIT"
fi
[ "$(git -C "$ref/lean-regex" rev-parse HEAD)" = "$LEAN_REGEX_COMMIT" ] ||
  { echo "lean-regex checkout is not $LEAN_REGEX_COMMIT" >&2; exit 1; }
echo "ok       lean-regex $LEAN_REGEX_COMMIT"
