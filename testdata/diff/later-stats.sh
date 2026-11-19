# Later tier (P11.8a): --stats, with the options that change what it counts. Every case goes
# through t_timed: the two time lines of the statistics differ from run to run, and the harness
# replaces only those numbers (TESTING.md section 4). Byte counts, match counts and the shape of
# every line are compared exactly, so `bytes printed` and `bytes searched` are checked too.
# Two things to know when reading a result. In the summary modes (-c, -l, ...) `bytes printed`
# does not include what the sink prints in `finish`, which runs after the count is taken: rg
# prints `0 bytes printed` with -c, and the port does the same. And a statistic is the sum of
# the searches of every file, taken once the walk is over, so it comes after all the output.

SHERLOCK='For the Doctor Watsons of this world, as opposed to the Sherlock
Holmeses, success in the province of detective work must always
be, to a very large extent, the result of luck. Sherlock Holmes
can extract a clew from a wisp of straw or a flake of cigar ash;
but Doctor Watson has to have it taken out for him and dusted,
and exhibited clearly, with a label attached.
'

scratch
file sherlock "$SHERLOCK"
file sub/other 'Sherlock again
nothing here
Sherlock Sherlock
'
file empty ''
file plain 'no match in this one
'

# One file, a directory, and the printing options.
t_timed --stats Sherlock sherlock
t_timed --stats Sherlock
t_timed --stats Sherlock sub
t_timed --stats -n Sherlock
t_timed --stats --heading Sherlock
t_timed --stats -H Sherlock sherlock
t_timed --stats --no-filename Sherlock
t_timed --stats -A2 Sherlock sherlock
t_timed --stats -C1 -n Sherlock sherlock
t_timed --stats -B1 Sherlock
t_timed --stats --color always Sherlock sherlock
t_timed --stats --color always -n --heading Sherlock
t_timed --stats -o Sherlock
t_timed --stats -o -b Sherlock sherlock
t_timed --stats -r X Sherlock sherlock
t_timed --stats --column Sherlock sherlock
t_timed --stats --vimgrep Sherlock sherlock
t_timed --stats --trim Sherlock sherlock
t_timed --stats -M 20 Sherlock sherlock
t_timed --stats --max-columns-preview -M 20 Sherlock sherlock

# Several matches on a line: `matches` counts them, `matched lines` does not.
t_timed --stats Sherlock sub/other
t_timed --stats -w Sherlock
t_timed --stats -i sherlock
t_timed --stats 'o' sherlock
t_timed --stats -e Sherlock -e Watson sherlock

# The summary modes. `bytes printed` leaves out what `finish` prints.
t_timed --stats -c Sherlock
t_timed --stats -c Sherlock sherlock
t_timed --stats --count-matches Sherlock
t_timed --stats --count-matches Sherlock sub/other
t_timed --stats -c --include-zero Sherlock
t_timed --stats -c Sherlock empty
t_timed --stats -l Sherlock
t_timed --stats --files-with-matches Sherlock sherlock
t_timed --stats --files-without-match Sherlock
t_timed --stats -l -0 Sherlock

# --quiet: every file is searched, because the statistics are asked for.
t_timed --stats -q Sherlock
t_timed --stats -q Sherlock sherlock
t_timed --stats -q nomatchanywhere
t_timed -q Sherlock
t_timed --stats -q -c Sherlock
t_timed --stats -q -l Sherlock

# Match limits and inversion.
t_timed --stats -m1 Sherlock
t_timed --stats -m1 Sherlock sherlock
t_timed --stats -m2 -c Sherlock
t_timed --stats -v Sherlock sherlock
t_timed --stats -v -c Sherlock
t_timed --stats -v -n 'o' sherlock
t_timed --stats -x 'Sherlock again' sub/other
t_timed --stats --passthru Sherlock sherlock
t_timed --stats --stop-on-nonmatch Sherlock sherlock

# No match, and nothing searched.
t_timed --stats nomatchanywhere
t_timed --stats nomatchanywhere sherlock
t_timed --stats -c nomatchanywhere
t_timed --stats Sherlock empty
t_timed --stats -v nomatchanywhere empty

# The flag, and its negation.
t_timed --no-stats Sherlock sherlock
t_timed --stats --no-stats Sherlock sherlock
t_timed --no-stats --stats Sherlock sherlock
t_timed --stats --stats Sherlock sherlock

# Modes without a search: no statistics.
t_timed --files --stats
t_timed --files --stats sherlock
t_timed --stats --files -0

# Several files with one match each, in sorted names.
scratch
file a.txt 'foo
bar
foo foo
'
file b.txt 'bar
'
file c.txt 'foo
'
t_timed --stats foo
t_timed --stats -c foo
t_timed --stats -n foo a.txt c.txt
t_timed --stats --count-matches foo
t_timed --stats -m1 foo
t_timed --stats -m1 -o foo a.txt
t_timed --stats -v foo
t_timed --stats -g '*.txt' foo
t_timed --stats -g '!a.txt' foo
t_timed --stats -t txt foo
t_timed --stats --max-depth 0 foo a.txt b.txt

# Binary files: the bytes searched stop at the NUL byte when the file is found, not named.
scratch
filef bin 'foo\nbar\0foo\nfoo\n'
filef nul-first '\0foo\nfoo\n'
file text 'foo
foo
'
t_timed --stats foo
t_timed --stats foo bin
t_timed --stats -c foo bin
t_timed --stats -a foo bin
t_timed --stats --binary foo
t_timed --stats foo nul-first
t_timed --stats -a foo nul-first
t_timed --stats -l foo
t_timed --stats -q foo

# Nothing searched: every file is ignored, so rg says so on stderr after the statistics' search.
scratch
file .gitignore '*
'
file ignored.txt 'foo
'
t_timed --stats foo
t_timed --stats -c foo
t_timed --stats --no-ignore foo
t_timed --stats -uuu foo

# stdin, with and without a path.
scratch
file input 'foo
bar
foo foo
'
t_stdin_timed input --stats foo
t_stdin_timed input --stats -c foo
t_stdin_timed input --stats -n foo -
t_stdin_timed input --stats -q foo
t_stdin_timed input --stats -v foo
t_stdin_timed input --stats --null-data foo
t_stdin_timed input --stats --crlf foo

# --null-data and --crlf with files.
scratch
filef n 'foo\0bar\0foo foo\0'
filef crlf 'foo\r\nbar\r\nfoo\r\n'
t_timed --stats --null-data foo n
t_timed --stats --null-data -c foo n
t_timed --stats --crlf 'foo$' crlf
t_timed --stats --crlf -c 'foo$' crlf

# Multi-line search: `matched lines` counts every line of every match, `matches` the matches.
scratch
file m 'one
two
three
four
five
six
'
t_timed --stats -U 'one\ntwo' m
t_timed --stats -U 'two\nthree\nfour' m
t_timed --stats -U 'e\n' m
t_timed --stats -U -c 'e\n' m
t_timed --stats -U --count-matches 'e\n' m
t_timed --stats -U -o 'e\n' m
t_timed --stats -U -n 'o\n.' m
t_timed --stats -U -v 'two\nthree' m
t_timed --stats -U -q 'two\nthree' m
t_timed --stats -U nomatch\\nanywhere m

# Context lines, and a long output.
scratch
for i in $(seq 1 200); do
  if [ $((i % 7)) = 0 ]; then printf 'line %d needle\n' "$i"; else printf 'line %d\n' "$i"; fi
done >"$dir/long"
t_timed --stats needle long
t_timed --stats -n -C2 needle long
t_timed --stats -c needle long
t_timed --stats -m3 -A1 needle long
t_timed --stats -v 'needle|line 1' long
