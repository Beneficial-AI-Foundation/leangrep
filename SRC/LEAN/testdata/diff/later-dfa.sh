# Later tier (P17.5): the lazy DFA in `meta`'s `Core`. --dfa-size-limit sizes its cache (SCOPE.md:
# one cache for each of the forward and the reverse DFA, in each cache a worker keeps), and a lazy
# DFA that cannot be built, is cleared too often or meets a byte it cannot read (a Unicode word
# boundary and a non-ASCII byte) leaves the search to the PikeVM, so no limit changes what is
# printed. The numbers below are derived, not guessed (`search-worker` in Tests/SearchWorkerLazy.lean
# derives them from HiArgs' own matcher and checks these lines):
#   - the pattern's lazy DFA needs 2,816 bytes of cache at least (the larger of the forward and the
#     reverse NFA's minimum), so 2,815 builds none and 2,816 builds one;
#   - 3,520 (a quarter above) builds one, and on ab.txt (400 lines) it is cleared, in the searcher's
#     cache and the sink's.
# No pattern here has rg's ReverseSuffix bounds (D-022). rg's own limits differ; only its output counts.
fixture dfa

# Below the minimum capacity: no lazy DFA is built (rg: the same, and goes on without).
t --dfa-size-limit 2815 -c '(?:[ab]+a[ab]{6}|[cd]+c[cd]{4})\s+Error' ab.txt
t --dfa-size-limit 2815 -n '(?:[ab]+a[ab]{6}|[cd]+c[cd]{4})\s+Error' ab.txt
t --dfa-size-limit 2815 -o '(?:[ab]+a[ab]{6}|[cd]+c[cd]{4})\s+Error' ab.txt
t --dfa-size-limit 0 -n '(?:[ab]+a[ab]{6}|[cd]+c[cd]{4})\s+Error' ab.txt
t --dfa-size-limit 1 -c '(?:[ab]+a[ab]{6}|[cd]+c[cd]{4})\s+Error' ab.txt

# At the minimum: built, and given up after its third clear.
t --dfa-size-limit 2816 -c '(?:[ab]+a[ab]{6}|[cd]+c[cd]{4})\s+Error' ab.txt
t --dfa-size-limit 2816 -n '(?:[ab]+a[ab]{6}|[cd]+c[cd]{4})\s+Error' ab.txt

# A little above it, on a haystack that makes the caches clear.
t --dfa-size-limit 3520 -c '(?:[ab]+a[ab]{6}|[cd]+c[cd]{4})\s+Error' ab.txt
t --dfa-size-limit 3520 -n '(?:[ab]+a[ab]{6}|[cd]+c[cd]{4})\s+Error' ab.txt
t --dfa-size-limit 3520 -o '(?:[ab]+a[ab]{6}|[cd]+c[cd]{4})\s+Error' ab.txt
t --dfa-size-limit 3520 --column '(?:[ab]+a[ab]{6}|[cd]+c[cd]{4})\s+Error' ab.txt
t --dfa-size-limit 3520 -r '<$0>' '(?:[ab]+a[ab]{6}|[cd]+c[cd]{4})\s+Error' ab.txt
t --dfa-size-limit 3520 -v -c '(?:[ab]+a[ab]{6}|[cd]+c[cd]{4})\s+Error' ab.txt
t --dfa-size-limit 3520 -C1 -n '(?:[ab]+a[ab]{6}|[cd]+c[cd]{4})\s+Error' ab.txt
t --dfa-size-limit 3520 -w -c 'ab+' ab.txt
t --dfa-size-limit 3520 -x -c '[ab]+ Error x' ab.txt

# Other limits, for the same pattern: more room, and none of it needed.
t --dfa-size-limit 20K -c '(?:[ab]+a[ab]{6}|[cd]+c[cd]{4})\s+Error' ab.txt
t --dfa-size-limit 1M -n '(?:[ab]+a[ab]{6}|[cd]+c[cd]{4})\s+Error' ab.txt
t -c '(?:[ab]+a[ab]{6}|[cd]+c[cd]{4})\s+Error' ab.txt

# -w on a file that is not ASCII: the Unicode word boundary makes the lazy DFA quit at the first
# byte from 0x80, and the PikeVM answers. (A word with a non-ASCII letter next to it is not a word
# for \b, which is Unicode-aware; `-w` with --no-unicode is ASCII and reads the same bytes.)
t -w foo uni.txt
t -w -o foo uni.txt
t -w -n foo uni.txt
t -w -c foo uni.txt
t -w -o '\w+' uni.txt
t -w -i FOO uni.txt
t -w -r '<$0>' foo uni.txt
t -w --dfa-size-limit 2815 foo uni.txt
t -w --dfa-size-limit 3520 foo uni.txt
t -w --no-unicode -o foo uni.txt
t --no-unicode -w -c foo uni.txt
t -w -v -c foo uni.txt
t -w -e foo -e 'ünï' uni.txt
