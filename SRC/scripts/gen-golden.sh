#!/usr/bin/env bash
# Regenerate golden data with tools/oracle (TESTING.md section 3). Needs ./reference and cargo.
# Usage: scripts/gen-golden.sh [NAME...]   (default: all; names: syntax, unicode-class, nfa, glob,
#        dfa, hybrid, hybrid-walk, hybrid-search, hybrid-regex, stack, sparse-dfa, dfa-search, graphemes, utf16, rank, literal)
set -euo pipefail
cd "$(dirname "$0")/.."

cargo build --quiet --offline --locked --release --manifest-path TOOLS/oracle/Cargo.toml
oracle=TOOLS/oracle/target/release/oracle

names=("$@")
[ $# -gt 0 ] || names=(syntax unicode-class nfa glob dfa hybrid hybrid-walk hybrid-search hybrid-regex stack sparse-dfa dfa-search graphemes utf16 rank literal)
for name in "${names[@]}"; do
  case $name in
    syntax) python3 -I scripts/syntax-corpus.py | "$oracle" syntax > LEAN/testdata/golden/syntax.jsonl ;;
    unicode-class) python3 -I scripts/unicode-class-corpus.py | "$oracle" unicode-class \
      > LEAN/testdata/golden/unicode-class.jsonl ;;
    nfa) "$oracle" nfa < scripts/nfa-corpus.txt > LEAN/testdata/golden/nfa.jsonl ;;
    glob) python3 -I scripts/glob-corpus.py | "$oracle" glob > LEAN/testdata/golden/glob.jsonl ;;
    dfa) "$oracle" dfa < LEAN/testdata/dfa-corpus.txt > LEAN/testdata/golden/dfa.jsonl ;;
    hybrid) "$oracle" hybrid < scripts/hybrid-corpus.txt > LEAN/testdata/golden/hybrid.jsonl ;;
    hybrid-walk) python3 -I scripts/hybrid-walk-corpus.py | "$oracle" hybrid \
      > LEAN/testdata/golden/hybrid-walk.jsonl ;;
    hybrid-search) python3 -I scripts/hybrid-search-corpus.py | "$oracle" hybrid \
      > LEAN/testdata/golden/hybrid-search.jsonl ;;
    hybrid-regex) python3 -I scripts/hybrid-regex-corpus.py | "$oracle" hybrid \
      > LEAN/testdata/golden/hybrid-regex.jsonl ;;
    stack) python3 -I scripts/stack-corpus.py | "$oracle" stack > LEAN/testdata/golden/stack.jsonl ;;
    sparse-dfa) python3 -I scripts/sparse-dfa-corpus.py | "$oracle" sparse-dfa \
      > LEAN/testdata/golden/sparse-dfa.jsonl ;;
    dfa-search) python3 -I scripts/dfa-search-corpus.py | "$oracle" dfa-search \
      > LEAN/testdata/golden/dfa-search.jsonl ;;
    graphemes) python3 -I scripts/grapheme-corpus.py | "$oracle" graphemes \
      > LEAN/testdata/golden/graphemes.jsonl ;;
    utf16) python3 -I scripts/utf16-corpus.py | "$oracle" utf16 > LEAN/testdata/golden/utf16.jsonl ;;
    rank) "$oracle" rank > LEAN/testdata/golden/rank.jsonl ;;
    literal) python3 -I scripts/syntax-corpus.py | "$oracle" literal > LEAN/testdata/golden/literal.jsonl ;;
    *) echo "gen-golden: unknown name: $name" >&2; exit 2 ;;
  esac
  echo "LEAN/LEAN/testdata/golden/$name.jsonl: $(wc -l < "LEAN/LEAN/testdata/golden/$name.jsonl") records"
done
