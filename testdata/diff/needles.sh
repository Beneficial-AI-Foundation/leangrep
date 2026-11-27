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

# P18.4a: more than 64 needles that are the whole pattern. The skip table stops at 64 needles
# (`Skip.new`), so such a set is searched by the rolling scan (`findAt`), as `meta`'s `Pre`; rg
# searches it with Aho-Corasick (its Teddy stops at 64 too). No case above has more than 64
# needles. The needles share no first byte: with a common prefix the literal optimizer keeps one
# byte of it and the set is not the whole pattern. 70 needles a0x to g9x; the same with a needle
# that is a prefix of others, first and then last (leftmost-first takes the first that matches);
# 130 needles of four bytes; a match at the first and at the last byte, and across the 64 KiB
# buffer.
for l in a b c d e f g; do for d in 0 1 2 3 4 5 6 7 8 9; do printf '%s%sx\n' $l $d; done; done > "$dir/n70.txt"
{ printf 'c4\n'; cat "$dir/n70.txt"; } > "$dir/n71first.txt"
{ cat "$dir/n70.txt"; printf 'c4\n'; } > "$dir/n71last.txt"
for l in a b c d e f g h i j k l m; do for d in 0 1 2 3 4 5 6 7 8 9; do printf '%s%syz\n' $l $d; done; done > "$dir/n130.txt"
file many.txt "a0x at the start
nothing here: a0, 0x, h0x
-b7x- and g9x, then g9 and c4
c4 alone, c4x and c4xd5x
a0yz m9yz n0yz a0y B3YZ
the end e5x"
for flags in -n -c -o --column --count-matches; do
  t $flags -F -f n70.txt many.txt
  t $flags -F -f n71first.txt many.txt
  t $flags -F -f n71last.txt many.txt
  t $flags -F -f n130.txt many.txt
done
t -n -w -F -f n70.txt many.txt
t -n -v -F -f n70.txt many.txt
t -n -i -F -f n130.txt many.txt
t -o -f n70.txt many.txt
{ head -c 65530 /dev/zero | tr '\0' 'x'; printf 'd3x and k7yz\n'; printf 'tail a9x\n'; } > "$dir/manybig.txt"
t -n -o -F -f n70.txt manybig.txt
t -c -F -f n130.txt manybig.txt
t --regex-size-limit 0 -c -F -f n70.txt many.txt

# P18.6: Aho-Corasick. The sets above 64 needles above are now searched by its DFA (rg: the same;
# the port ran the rolling scan). The cases below are for the other entry: a plain alternation of
# 3,000 literals or more is searched by Aho-Corasick alone (`Pre::from_alternation_literals`:
# no NFA is built, so `--regex-size-limit` does not apply, D-026), and one of 2,999 is not.
# 3,000 needles w0000q to w2999q; the same 2,999 first; and with a needle that is a prefix of
# another in front, in both orders (leftmost-first takes the first that matches). `-w`, `-x` and
# `-i` take the pattern out of that strategy (look-around, or classes), and `-v`, `-U` and `-r`
# go through it.
for i in $(seq 0 2999); do printf 'w%04dq\n' $i; done > "$dir/n3000.txt"
head -n 2999 "$dir/n3000.txt" > "$dir/n2999.txt"
{ printf 'w15\nw1500q\n'; cat "$dir/n3000.txt"; } > "$dir/n3002short.txt"
{ printf 'w1500qw\nw15\n'; cat "$dir/n3000.txt"; } > "$dir/n3002long.txt"
file lits.txt "w0000q at the start
nothing here: w0000, 0000q, w3000q, W0001Q
-w2999q- and w1500qw1501q, then w15 and w1500
xw0042qx w0042q w0042
w2998qw2999q
the end w2999q"
for flags in -n -c -o --column --count-matches; do
  t $flags -F -f n3000.txt lits.txt
  t $flags -F -f n2999.txt lits.txt
  t $flags -F -f n3002short.txt lits.txt
  t $flags -F -f n3002long.txt lits.txt
done
t -n -w -F -f n3000.txt lits.txt
t -n -x -F -f n3000.txt lits.txt
t -n -i -F -f n3000.txt lits.txt
t -n -v -F -f n3000.txt lits.txt
t -n -U -F -f n3000.txt lits.txt
t -o -f n3000.txt lits.txt
t -o -r '<$0>' -F -f n3000.txt lits.txt
{ head -c 65530 /dev/zero | tr '\0' 'x'; printf 'w0007q and w2999q\n'; printf 'tail w1234q\n'; } > "$dir/litsbig.txt"
t -n -o -F -f n3000.txt litsbig.txt
t -c -F -f n3002long.txt litsbig.txt
t --regex-size-limit 0 -c -F -f n3000.txt lits.txt
t --regex-size-limit 0 -c -F -f n2999.txt lits.txt
t --regex-size-limit 0 -c -w -F -f n3000.txt lits.txt
t --regex-size-limit 0 -c -F -f n130.txt many.txt
# P18.6i2 (A-39): the byte budget of the Aho-Corasick builder is 1 MiB. 30,000 needles of 12 bytes
# (360,000 bytes) are under it: Aho-Corasick alone, no NFA, so `--regex-size-limit 0` searches. 90,000
# (1,080,000 bytes) are over it: the regex engine, as before P18.6i (so `--regex-size-limit 0` exits 2
# there, where rg searches: TESTING.md "Known divergences", D-026; not a case).
seq -f 'wd%09.0fq' 0 89999 > "$dir/n90000.txt"
head -n 30000 "$dir/n90000.txt" > "$dir/n30000.txt"
file lits2.txt "wd000000000q at the start
nothing here: wd000090000q, d000000001q, WD000000002Q
-wd000029999q- and wd000030000qwd000089999q
xwd000000042qx wd000000042
the end wd000089999q"
t -c -F -f n30000.txt lits2.txt
t -n -o -F -f n30000.txt lits2.txt
t --regex-size-limit 0 -c -F -f n30000.txt lits2.txt
t -c -F -f n90000.txt lits2.txt
t -n -o -F -f n90000.txt lits2.txt
