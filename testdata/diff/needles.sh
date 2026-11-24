# Phase 13 (P13.1): needle sets for the multi-needle prefilter (the packed Rabin-Karp and, from
# P13.8, the skip scan). Long needles: from 65 bytes the hash window is longer than a UInt64 has
# bits, where `hash2pow` was wrong until P13.1. Then needles that are prefixes of each other,
# short hash windows, and matches at the first and last byte and across the 64 KiB buffer.
scratch

# Two needles of 71 bytes with different first bytes; at 64 bytes; and of 128 bytes (-F -f).
A=a$(printf '0123456789%.0s' 1 2 3 4 5 6 7)
B=b$(printf '9876543210%.0s' 1 2 3 4 5 6 7)
file long.txt "first line with nothing
xx $A tail
plain
$B
zz${B}zz
$A
"
for flags in -n -c -o --column; do
  t $flags -e "$A" -e "$B" long.txt
  t $flags -e "${A:0:65}" -e "${B:0:65}" long.txt
  t $flags -e "${A:0:64}" -e "${B:0:64}" long.txt
done
t -n -F -e "$A" -e "$B" long.txt
t -n -i -e "$A" -e "$B" long.txt
H1=$(printf '1f40fc92da241694%.0s' 1 2 3 4 5 6 7 8)
H2=$(printf '5267768822ee624d%.0s' 1 2 3 4 5 6 7 8)
file hashes.txt "$H1
$H2
"
file sums.txt "first line
sum $H1  file1
nothing here
$H2
"
t -n -F -f hashes.txt sums.txt
t -c -F -f hashes.txt sums.txt
t -o -F -f hashes.txt sums.txt

# One needle a prefix of another, in both orders: leftmost-first takes the first that matches.
file pre.txt "foobar foo
barfoo foobarbaz
"
t -o -e foo -e foobar pre.txt
t -o -e foobar -e foo pre.txt
t -o --column -e foobar -e foo -e bar pre.txt
t -c -e foo -e foobar pre.txt

# Hash windows of 1, 2 and 3 bytes (the shortest needle), and -i literals.
t -o -e f -e oba pre.txt
t -o -e fo -e bar pre.txt
t -o -e foo -e baz pre.txt
t -n -i -e FOO -e BaZ pre.txt
t -o -i -e fn -e fo -e fi pre.txt

# A match at the first byte, at the last byte without a newline, and across the 64 KiB buffer.
file edge.txt "needle1 middle needle2"
t -o -e needle1 -e needle2 edge.txt
t -o --column -e needle1 -e needle2 edge.txt
{ head -c 65530 /dev/zero | tr '\0' 'x'; printf 'needle1 and needle2\n'; printf 'tail\n'; } > "$dir/big.txt"
t -n -o -e needle1 -e needle2 big.txt
t -c -e needle1 -e needle2 big.txt
t --column -o -e needle2 -e needle1 big.txt
