#!/usr/bin/env bash
# Copy the serialised DFAs of bstr into testdata/dfa/ (PLAN.md P15.3, DECISIONS.md D-003).
# Needs ./reference. The copies are committed; run this only when the reference changes.
set -euo pipefail
cd "$(dirname "$0")/.."

src=reference/bstr-1.13.0/src/unicode/fsm
files=(
  grapheme_break_fwd.littleendian.dfa  # sparse: read (P15.3), searched (P15.4)
  grapheme_break_fwd.bigendian.dfa     # sparse: must fail the endianness check
  grapheme_break_rev.littleendian.dfa  # sparse
  simple_word_fwd.littleendian.dfa     # sparse
  whitespace_anchored_fwd.littleendian.dfa  # dense: rebuilt byte for byte by P16.4
  whitespace_anchored_rev.littleendian.dfa  # dense
  regional_indicator_rev.littleendian.dfa   # dense
)
mkdir -p LEAN/testdata/dfa
for f in "${files[@]}"; do
  cp "$src/$f" "LEAN/testdata/dfa/$f"
done
echo "LEAN/testdata/dfa: ${#files[@]} files"
