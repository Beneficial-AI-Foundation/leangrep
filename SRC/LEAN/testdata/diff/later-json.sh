# Later tier (P11.8b): --json. Every case goes through t_timed: each `end` message and the
# final `summary` carry elapsed times, which differ from run to run, and the harness replaces
# only those numbers (TESTING.md section 4). Everything else is compared exactly: the order and
# spelling of every key, the escapes, the base64, the offsets, and the `bytes_printed` of each
# `end` message, which counts the output of that search before the message itself.
# The `-U` cases keep to patterns on which a search with and without `-U` find the same
# lines (D-022).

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

# One file, several files, a directory, stdin.
t_timed --json Sherlock sherlock
t_timed --json Sherlock
t_timed --json Sherlock sub
t_timed --json Sherlock sherlock sub/other
t_timed --json -i sherlock
t_timed --json 'o' sherlock
t_timed --json -e Sherlock -e Watson sherlock
t_stdin_timed sherlock --json Sherlock
t_stdin_timed sherlock --json -B1 Holmes -
t_stdin_timed sherlock --json NOMATCH

# Nothing to print: there is a summary and no other message. Nothing searched.
t_timed --json NOMATCH sherlock
t_timed --json Sherlock plain
t_timed --json Sherlock empty
t_timed --json -g '!*' Sherlock

# Line numbers, context, inversion, passthru, limits.
t_timed --json -N Sherlock sherlock
t_timed --json -n Sherlock sherlock
t_timed --json -A1 Doctor sherlock
t_timed --json -C1 Holmes sherlock
t_timed --json -B2 'success' sherlock
t_timed --json -v -C1 Holmes sherlock
t_timed --json -v Holmes sherlock
t_timed --json -v -A1 Sherlock sherlock
t_timed --json --passthru Holmes sherlock
t_timed --json --passthru -v Holmes sherlock
t_timed --json -m1 -A2 Sherlock sherlock
t_timed --json -m2 Sherlock sherlock sub/other
t_timed --json -m1 -v -A1 Sherlock sherlock
t_timed --json -m0 Sherlock sherlock
t_timed --json -A1 -B1 -m1 Watson sherlock

# Replacements go into each submatch; none when there is no -r.
t_timed --json -r X Sherlock sherlock
t_timed --json -r '[$0]' Sherlock sherlock
t_timed --json -r '$2 $1' '(\w+) (\w+)' sherlock
t_timed --json -r '' Sherlock sherlock
t_timed --json -r X -v -C1 Holmes sherlock
t_timed --json -r X -A1 Doctor sherlock
t_timed --json -r 'a$' 'o+' sherlock

# Line terminators.
filef crlf 'one\r\ntwo\r\nthree\r\n'
t_timed --json o crlf
t_timed --json --crlf o crlf
t_timed --json --crlf 'e$' crlf
t_timed --json -C1 --crlf two crlf
filef nul 'one\0two\0three\0'
t_timed --json --null-data o nul
t_timed --json --null-data -C1 two nul
t_timed --json -a o nul
t_timed --json o nul

# Multi-line matches: several lines in one message; adjacent matches in one message.
file ml 'xx
abc
defxxabc
defxx
xx
'
t_timed --json -U 'abc\ndef' ml
t_timed --json -U -n 'xx\nabc' ml
t_timed --json -U -A1 'abc\ndef' ml
t_timed --json -U -r X 'abc\ndef' ml
t_timed --json -U 'Doctor.*\n.*Holmes' sherlock
t_timed --json -U --multiline-dotall 'Watsons.*Holmeses' sherlock
filef nl 'a\n\nb\n'
t_timed --json -U '\n' nl
t_timed --json -U 'a\n' nl

# Empty matches, and a match at the end of the line.
t_timed --json 'a*' plain
t_timed --json 'o*' sherlock
t_timed --json '^' plain
t_timed --json '$' plain
t_timed --json 'x*$' plain
t_timed --json -r X 'x*' plain
t_timed --json -v 'x*' plain
filef noeol 'abc'
t_timed --json 'c*$' noeol
t_timed --json '' noeol

# Text and bytes: escapes, UTF-8, and base64 with 0, 1 and 2 bytes left over.
filef esc 'a\tb\001\037"\\\177 \xc3\xa9 / \xe2\x82\xac \xf0\x9f\x98\x80\n'
t_timed --json a esc
t_timed --json -o 'b.' esc
t_timed --json -r '"\\' 'b' esc
filef bad 'q\xffb\nplain\nr\xff\xfe\xfdz\nr\xff\xfez\n'
t_timed --json '(?-u)\xff' bad
t_timed --json '(?-u)\xff\xfe\xfd' bad
t_timed --json '(?-u)[\xfe\xfd]+' bad
t_timed --json -r '(?-u)<\xff>' 'plain' bad
t_timed --json -a plain bad
filef sur 'a\xed\xa0\x80b\nc\xc0\x80d\ne\xf4\x90\x80\x80f\ng\xf4\x8f\xbf\xbfh\n'
t_timed --json '(?-u)[a-h]' sur
file 'sp ace "q"' 'x
'
t_timed --json x 'sp ace "q"'

# Binary data: the offset in the end message, after the matches; -a turns it off.
filef bin 'foo\nbar\0baz\nfoo\n'
t_timed --json foo bin
t_timed --json -a foo bin
t_timed --json --binary foo bin
t_timed --json foo
t_timed --json baz bin
t_timed --json -U 'a.*\n' bin
t_timed --json -c foo bin

# Other flags: the last mode wins, and the options of the standard printer are ignored.
t_timed --json -q Sherlock sherlock
t_timed --json -q NOMATCH sherlock
t_timed --json -q --stats Sherlock sherlock
t_timed --json --stats Sherlock sherlock
t_timed --json -c Sherlock sherlock
t_timed -c --json Sherlock sherlock
t_timed --json -l Sherlock sherlock
t_timed -l --json Sherlock sherlock
t_timed --json --no-json Sherlock sherlock
t_timed --json --files-without-match Sherlock plain
t_timed --json --color always Sherlock sherlock
t_timed --json -o Sherlock sherlock
t_timed --json --heading Sherlock sherlock
t_timed --json --column -b --trim Sherlock sherlock
t_timed --json --vimgrep Sherlock sherlock
t_timed --json -M 10 Sherlock sherlock
t_timed --json -0 Sherlock sherlock
t_timed --json --no-filename Sherlock sherlock
t_timed --json -H Sherlock sherlock
t_timed --json --path-separator : Sherlock sub/other
t_timed --json --files
t_timed --json --files-with-matches --files
