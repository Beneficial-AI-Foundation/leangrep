#!/usr/bin/env bash
# Regenerate golden data with tools/oracle (TESTING.md section 3). Needs ./reference and cargo.
# Usage: scripts/gen-golden.sh [NAME...]   (default: all; names: syntax, unicode-class, nfa, glob,
#        dfa, hybrid, hybrid-walk, hybrid-search, hybrid-regex, stack, sparse-dfa, dfa-search, graphemes, utf16, rank, literal)
set -euo pipefail
cd "$(dirname "$0")/.."

cargo build --quiet --offline --locked --release --manifest-path tools/oracle/Cargo.toml
oracle=tools/oracle/target/release/oracle

names=("$@")
[ $# -gt 0 ] || names=(syntax unicode-class nfa glob dfa hybrid hybrid-walk hybrid-search hybrid-regex stack sparse-dfa dfa-search graphemes utf16 rank literal)
for name in "${names[@]}"; do
  case $name in
    syntax) python3 -I scripts/syntax-corpus.py | "$oracle" syntax > testdata/golden/syntax.jsonl ;;
    unicode-class) python3 -I scripts/unicode-class-corpus.py | "$oracle" unicode-class \
      > testdata/golden/unicode-class.jsonl ;;
    nfa) "$oracle" nfa < scripts/nfa-corpus.txt > testdata/golden/nfa.jsonl ;;
    glob) python3 -I scripts/glob-corpus.py | "$oracle" glob > testdata/golden/glob.jsonl ;;
    dfa) "$oracle" dfa < scripts/dfa-corpus.txt > testdata/golden/dfa.jsonl ;;
    hybrid) "$oracle" hybrid < scripts/hybrid-corpus.txt > testdata/golden/hybrid.jsonl ;;
    hybrid-walk) python3 -I scripts/hybrid-walk-corpus.py | "$oracle" hybrid \
      > testdata/golden/hybrid-walk.jsonl ;;
    hybrid-search) python3 -I scripts/hybrid-search-corpus.py | "$oracle" hybrid \
      > testdata/golden/hybrid-search.jsonl ;;
    hybrid-regex) python3 -I scripts/hybrid-regex-corpus.py | "$oracle" hybrid \
      > testdata/golden/hybrid-regex.jsonl ;;
    stack) python3 -I scripts/stack-corpus.py | "$oracle" stack > testdata/golden/stack.jsonl ;;
    sparse-dfa) python3 -I scripts/sparse-dfa-corpus.py | "$oracle" sparse-dfa \
      > testdata/golden/sparse-dfa.jsonl ;;
    dfa-search) python3 -I scripts/dfa-search-corpus.py | "$oracle" dfa-search \
      > testdata/golden/dfa-search.jsonl ;;
    graphemes) python3 -I scripts/grapheme-corpus.py | "$oracle" graphemes \
      > testdata/golden/graphemes.jsonl ;;
    utf16) python3 -I scripts/utf16-corpus.py | "$oracle" utf16 > testdata/golden/utf16.jsonl ;;
    rank) "$oracle" rank > testdata/golden/rank.jsonl ;;
    literal) python3 -I scripts/syntax-corpus.py | "$oracle" literal > testdata/golden/literal.jsonl ;;
    *) echo "gen-golden: unknown name: $name" >&2; exit 2 ;;
  esac
  echo "testdata/golden/$name.jsonl: $(wc -l < "testdata/golden/$name.jsonl") records"
done
