# Later tier (P11.7): -U/--multiline and --multiline-dotall, with the options that print
# matches over several lines. Every pattern that is to run the searcher's multi-line
# strategy can match `\n`: with a pattern that cannot, rg searches line by line even with -U
# (`multi_line_with_matcher`, DECISIONS.md D-025); a few cases below do that on purpose.
# No pattern has rg's ReverseSuffix bounds (D-022), except in the last block, where they
# do not change the output.

scratch
file m 'one
two
three
four
five
six
'

# Matches over two and three lines; one match per block.
t -U 'one\ntwo' m
t -U 'two\nthree\nfour' m
t -U -n 'two\nthree' m
t -U -n 'one\ntwo|four\nfive' m
t -U -n 'e\n.' m
t -U -n --column 'e\n.' m
t -U -b 'e\n.' m
t -U -n -b --column 'e\n.' m
t -U -H 'two\nthree' m
t -U --heading -n 'two\nthree' m

# --only-matching: each line of a match on its own line, with the line's position.
t -U -o 'two\nthree' m
t -U -on 'two\nthree' m
t -U -o --column 'e\n.' m
t -U -o -b 'e\n.' m
t -U -o 'e\n' m

# --vimgrep: the first line of each match only (rg #1866), with -n and --column implied.
t -U --vimgrep 'e\n.' m
t -U --vimgrep 'two\nthree\nfour' m
t -U --vimgrep 'e\n' m

# --replace: `$0` holds the `\n`, and the line terminator is added when the text lacks it.
t -U -r '[$0]' 'two\nthree' m
t -U -r 'X' 'e\n' m
t -U -n -r 'X' 'e\n.' m
t -U -o -r 'X' 'e\n.' m
t -U -r '' 'two\n' m
t -U -r '<$1>' '(t)\n' m

# --invert-match and context.
t -U -v 'two\nthree' m
t -U -n -v 'e\n.' m
t -U -v -A1 'two\nthree' m
t -U -A1 'two\nthree' m
t -U -B1 'two\nthree' m
t -U -C1 'two\nthree' m
t -U -n -C1 'two\nthree' m
t -U -n -A1 'one\ntwo|five\nsix' m
t -U -n -C1 'two\nthree|five\nsix' m
t -U --passthru -n 'two\nthree' m
t -U --passthru -o 'two\nthree' m

# --max-count, counts, file lists, --quiet.
t -U -m1 'e\n.' m
t -U -m2 -n 'e\n.' m
t -U -m1 -A1 -n 'e\n.' m
t -U -c 'e\n.' m
t -U --count-matches 'e\n.' m
t -U -c -v 'e\n.' m
t -U -l 'e\n.' m
t -U --files-without-match 'e\n.' m
t -U -q 'e\n.' m
t -U -q 'zzz\n' m

# Colour on matches over lines: each line has its own escape sequences.
t -U --color always 'two\nthree' m
t -U --color always -n 'two\nthree' m
t -U --color always -n -H 'e\n.' m
t -U --color always -o 'two\nthree' m
t -U --color always -r 'X' 'two\nthree' m
t -U --color always --vimgrep 'e\n.' m
t -U --color always -n -C1 'two\nthree' m
t -U --color always --heading -n 'two\nthree' m

# --max-columns, with and without the preview, and --trim.
scratch
file w 'abcdefghij
klmnopqrst
uvwxyz
'
t -U -M5 'abc\nklm' w
t -U -M5 -o 'abc\nklm' w
t -U -M5 --max-columns-preview 'abc\nklm' w
t -U -M5 --max-columns-preview -o 'abc\nklm' w
t -U -M5 --max-columns-preview --vimgrep 'abc\nklm' w
t -U -M5 --color always --max-columns-preview 'abc\nklm' w
t -U -M12 'j\nk' w
t -U -M5 -v 'abc\nklm' w

# P12R.6b: the column check measures a byte count. Lines of exactly -M bytes, one byte over,
# and a multibyte line (six bytes, five characters), in the three multi-line paths
# (only-matching, per-match with --vimgrep, standard), with and without the preview and --trim.
scratch
filef x 'abcde\nabcdef\nh\xc3\xa9llo\n abcd\nend\n'
for M in 5 6 7; do
  t -U -M$M 'e\nabc|o\n |d\nend' x
  t -U -M$M -o 'e\nabc|o\n |d\nend' x
  t -U -M$M --vimgrep 'e\nabc|o\n |d\nend' x
  t -U -M$M --max-columns-preview 'e\nabc|o\n |d\nend' x
  t -U -M$M --max-columns-preview -o 'e\nabc|o\n |d\nend' x
  t -U -M$M --max-columns-preview --vimgrep 'e\nabc|o\n |d\nend' x
  t -U -M$M --trim 'e\nabc|o\n |d\nend' x
  t -U -M$M --trim --max-columns-preview -n 'e\nabc|o\n |d\nend' x
done
t -U 'e\nabc|o\n |d\nend' x
t -U -o 'e\nabc|o\n |d\nend' x
t -U --vimgrep 'e\nabc|o\n |d\nend' x
scratch
file t '   alpha
	beta
     gamma
'
t -U --trim 'alpha\n\s+beta' t
t -U --trim -o 'alpha\n\s+beta' t
t -U --trim --vimgrep 'alpha\n\s+beta' t
t -U --trim -r '$0' 'alpha\n\s+beta' t
t -U --trim -n 'beta\n\s+gamma' t

# Several matches in one line: the lines they share are printed once.
scratch
file adj 'xxx
abc
defxxxabc
defxxx
xxx'
t -U -n 'abc\ndef' adj
t -U 'abc\ndef' adj
t -U -o 'abc\ndef' adj
t -U -on --column 'abc\ndef' adj
t -U --vimgrep 'abc\ndef' adj
t -U -c 'abc\ndef' adj
t -U --count-matches 'abc\ndef' adj
t -U -r 'Y' 'abc\ndef' adj
t -U --color always 'abc\ndef' adj
t -U -m1 -n 'abc\ndef' adj
scratch
file adj2 'xxx
abc
defabc
defxxx
xxx'
t -U -n 'abc\ndef' adj2
t -U -on 'abc\ndef' adj2

# --crlf and --null-data: the matcher has no line terminator, so `\n` can match.
scratch
filef crlf 'one\r\ntwo\r\nthree\r\nfour\r\n'
t -U --crlf 'one$' crlf
t -U --crlf -n 'one\r\ntwo' crlf
t -U --crlf -n 'one$\n^two' crlf
t -U --crlf -o 'one\r?\ntwo' crlf
t -U --crlf -c 'e\r?\n.' crlf
t -U --crlf -r 'X' 'one\r?\n' crlf
t -U --crlf --no-crlf 'one\ntwo' crlf
filef z 'foo\nbar\0baz\0\0a\nb\0quux foo\0last'
t -U --null-data 'foo\nbar' z
t -U --null-data -o 'foo\nbar' z
t -U --null-data -c 'a\nb' z
t -U --null-data -n 'baz\0' z
t -U --null-data 'a.b' z
t -U --null-data --multiline-dotall 'a.b' z

# --multiline-dotall, its negation, and (?s).
scratch
file m 'one
two
three
'
t -U 'one.two' m
t -U --multiline-dotall 'one.two' m
t -U --multiline-dotall -n 'one.+three' m
t -U --multiline-dotall --no-multiline-dotall 'one.two' m
t -U --no-multiline-dotall --multiline-dotall 'one.two' m
t -U '(?s)one.two' m
t -U -n '(?s:one.two)' m
t -U --multiline-dotall '(?-s)one.two' m
t --multiline-dotall 'one.two' m
t -U --multiline-dotall -o 'o.e' m
t -U --multiline-dotall -c '.' m
t -U --multiline-dotall --vimgrep 'one.+three' m

# -U with a pattern that cannot match `\n`: the line strategy runs, whatever -U says.
t -U two m
t -U -n 'tw.' m
t -U -o 'tw.' m
t -U -c e m
t -U -v e m
t -U -r X two m
t -U -A1 one m
t -U --vimgrep 'o' m
t -U --no-multiline 'one\ntwo' m
t -U --no-multiline one m
t --no-multiline -U 'one\ntwo' m

# Look-around after a previous match, in the middle of a line: the rest of the file is
# searched as a new haystack (D-025), so `^`, `\A` and `\b` can match right after it.
scratch
filef sub 'a\nb\n'
t -U -n 'a\n|\Ab' sub
t -U -n -o 'a\n|\Ab' sub
t -U -n 'a\n|^b' sub
t -U -n 'a\n|\bb' sub
filef sub2 'foo\nfoo bar\nbar\n'
t -U -n -o 'foo\n|\bfoo' sub2
t -U -n -o 'o\n|\bbar' sub2
t -U -n -o 'ar\n|\Abar' sub2

# A last line without a terminator; empty matches, also at the end of the file.
scratch
filef nonl 'one\ntwo\nthree'
t -U 'two\nthree' nonl
t -U -n 'three\n?' nonl
t -U -o 'e$' nonl
t -U -n 'x*' nonl
t -U -o 'x*' nonl
t -U -c 'x*' nonl
t -U -n '\n?$' nonl
t -U -c '$' nonl
t -U -n 'e\n|$' nonl
t -U -n --column '$' nonl
filef nl 'one\ntwo\n'
t -U -n -o '\n?$' nl
t -U -n 'x*' nl
t -U -c 'x*' nl
t -U -o -n '^' nl
t -U -v 'x*' nl

# Standard input.
scratch
file m 'one
two
three
four
'
t_stdin m -U -n 'two\nthree'
t_stdin m -U -n 'two\nthree' -
t_stdin m -U -c 'e\n.'
t_stdin m -U -o 'e\n.'
t_stdin m -U --vimgrep 'e\n.'
t_stdin m -U -H -n 'two\nthree'

# --stop-on-nonmatch: -U overrides it, and the last one wins.
t --stop-on-nonmatch -U 'e\n.' m
t -U --stop-on-nonmatch 'e\n.' m
t -U --stop-on-nonmatch -n 'two\nthree' m
t --stop-on-nonmatch -U -n 'two\nthree' m

# A NUL byte after the first 64 KiB is never seen when it is outside every match, and
# is when it is inside one (D-025). `hay` has it at offset 77041, in `abcdef\0\n`.
hay() { # a fresh directory holding HAY as `hay`
  scratch
  cp "$root/LEAN/testdata/rgtest-data/sherlock-nul.txt" "$dir/hay"
}
hay
t -U -n 'But here we\nare, and' hay
t -U -n 'But here we\nare, and' -g hay
t -U -n 'Project Gutenberg EBook of A Study In Scarlet, by Arthur Conan Doyle\n\nThis' hay
t -U -n 'a\nb' -g hay
t -U -c 'But here we\nare, and' hay
t -U -n 'abcdef\x00\n' hay
t -U -n -a 'abcdef\x00\n' hay
t -U -n --binary 'abcdef\x00\n' hay
t -U -n 'But here we\nare, and' --binary hay
t -U -n -a 'But here we\nare, and' hay
t -U -l 'But here we\nare, and' hay
t -U -n 'e\x00\n' hay
t -U --no-multiline -n 'But here we' hay

# Patterns near rg's ReverseSuffix bounds (D-022) that still agree with rg. The ones that do
# not agree are in TESTING.md "Known divergences", not here: with -U they change the lines
# printed too, not only the bounds (`(?:\w+\.\n\w+\n)?\.` on `foo.`, `bar`, `.`).
scratch
filef rs 'foo.\nbar.\n\nbaz..\n'
t -U -n '(?:\w+\.)?\.\n' rs
t -U -n -o '(?:\w+\.\n)?\.' rs
t -U -c '(?:\w+\.)?\.\n' rs
