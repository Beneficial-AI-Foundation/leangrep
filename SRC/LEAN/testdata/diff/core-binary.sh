# Core tier. Binary detection: a NUL byte before or after the first match, in files found by
# the directory walk (skipped or cut short) versus files named on the command line.
fixture tree

t needle binary.bin
t needle binary-after-match.dat
t -c needle binary.bin
t -a needle binary.bin
t -a needle binary-after-match.dat
t --binary needle binary.bin
t -l needle -g '*.bin' -g '*.dat'
t --binary needle -g '*.bin' -g '*.dat'
t -a needle -g '*.bin' -g '*.dat'

# The line buffer is kept between searches (P10R.3). After a line longer than its 64 KiB the
# buffer stays bigger, a later file is read in bigger pieces, and binary detection looks at
# what one read brought in: `b` after `l` is binary from its first read, `b` alone is not.
scratch
long=$(printf '%070000d' 0)
yes y | head -n 40000 >"$dir/ys"
{ echo needle; cat "$dir/ys"; printf '\0\n'; } >"$dir/b"
printf '%s\n' "${long//0/x}" >"$dir/l"
rm "$dir/ys"
t needle l b
t needle b l
# Nothing of one search is left in the buffer for the next.
t -c y l b b
# Found by the walk, where binary data ends the search of a file: after `l`, nothing of `b`
# is searched. Which of the two comes first is up to the file system.
mkdir "$dir/d"
cp "$dir/b" "$dir/l" "$dir/d"
t needle d
# The same whichever comes first: each of these has a match, then a long line, then a NUL.
# The first one searched reports its match, the second is binary from its first read.
mkdir "$dir/e"
printf 'needle\n%s\n\0\n' "${long//0/x}" >"$dir/e/f1"
cp "$dir/e/f1" "$dir/e/f2"
t needle e

# Stdin is read as Rust's `Stdin` reads it, through a buffer of 8 KiB (P10R.3): the match
# at byte 8000 is reported when the NUL comes after byte 8192, and not when it comes before.
yes y | head -n 4000 >"$dir/ys"
{ cat "$dir/ys"; echo needle; head -n 150 "$dir/ys"; printf '\0\n'; } >"$dir/s4"
{ cat "$dir/ys"; echo needle; head -n 40 "$dir/ys"; printf '\0\n'; } >"$dir/s4b"
rm "$dir/ys"
t_stdin s4 needle
t_stdin s4b needle
# That buffer belongs to the process: what one search of stdin leaves in it, the next reads.
file aba 'a
b
a
'
t_stdin aba -m1 a - -
