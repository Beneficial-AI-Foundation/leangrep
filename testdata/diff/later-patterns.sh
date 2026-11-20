# Later tier (P11.11a): -f/--file, patterns from files and from stdin (`pattern.rs`,
# `Patterns::from_low_args`), alone and with the options that touch patterns. Every `-f`
# case of PLAN.md P11.11a: the three spellings, several files, `-e` in both orders, repeated
# patterns (deduplicated), the empty file (no pattern, exit 1) and the empty line (the empty
# pattern), CRLF lines, a last line without a newline, `-f -` with and without a path, the
# stdin used up, and the errors (missing file, directory, a line that is not UTF-8, a
# pattern that does not compile; each exit 2).

HAY='foo one
bar two
Baz three
foobar four
foo
bar
a.b
axb

qux
'

# The spellings, one file, then several files and -e in both orders.
scratch
file hay "$HAY"
file p1 'foo
bar
'
file p2 'bar
qux
'
t -f p1 hay
t -fp1 hay
t --file=p1 hay
t --file p1 hay
t -f p1 -f p2 hay
t -f p2 -f p1 hay
t -f p1 -e qux hay
t -e qux -f p1 hay
t -e foo -f p1 hay
t -f p1 -e foo hay
t -f p1 -f p1 hay
t -e '(?i)BAZ' -f p1 hay

# A pattern repeated inside a file and across files is kept once; the output cannot tell,
# but -r and --count-matches would show a doubled alternative.
file repeat 'foo
foo
bar
foo
'
t -f repeat hay
t -o -f repeat hay
t -r '<$0>' -f repeat hay
t --count-matches -f repeat -f p1 hay

# The empty file is no pattern: nothing can match (exit 1), and -v prints every line.
# An empty line is the empty pattern, which matches every line.
file empty ''
file blank '
'
t -f empty hay
t -v -f empty hay
t -c -f empty hay
t -c -v -f empty hay
t -l -f empty hay
t -f empty -f p1 hay
t -f blank hay
t -v -f blank hay
t -c -f blank hay
t -f blank -f p1 hay
t -f empty -e foo hay

# CRLF lines lose the \r; a last line without a newline is a pattern.
filef crlf 'foo\r\nbar\r\n'
file nonl 'foo
qux'
filef crlfnonl 'foo\r\nqux\r'
t -f crlf hay
t -o -f crlf hay
t -f nonl hay
t -f crlfnonl hay

# Metacharacters and the options that change how a pattern is read.
file meta 'a.b
'
file upper 'BAZ
FOO
'
t -F -f meta hay
t -f meta hay
t -x -f p1 hay
t -w -f p1 hay
t -i -f upper hay
t -f upper hay
t -F -i -f upper hay
t -F -x -f p1 hay
t -F -w -f p1 hay

# What is printed.
t -o -f p1 hay
t -c -f p1 hay
t -l -f p1 hay
t --count-matches -f p1 hay
t -n -f p1 hay
t --column -n -f p1 hay
t -v -f p1 hay
t -r X -f p1 -f p2 hay
t -r '<$0>' -f p1 hay
t --passthru -f p1 hay
t -C1 -f p2 hay
t --files -f missing

# Pattern files and a search of a directory.
scratch
file a/one 'needle one
other
'
file a/two 'other
needle two
'
file b/three 'thing
'
file pats 'needle
thing
'
t -f pats
t -f pats a b
t -f pats -l
t -f pats -c
t -r X -f pats

# -f - with a path: stdin holds the patterns (the file `pats` is the stdin).
scratch
file hay "$HAY"
file pats 'foo
qux
'
file p1 'foo
bar
'
file empty ''
t_stdin pats -f - hay
t_stdin pats -f - -e bar hay
t_stdin pats -e bar -f - hay
t_stdin pats -f - -f p1 hay
t_stdin pats -f p1 -f - hay
t_stdin pats -f - -v hay
t_stdin pats -F -f - hay
t_stdin pats -f - -c hay
t_stdin empty -f - hay
filef crlfpats 'foo\r\nqux\r\n'
t_stdin crlfpats -f - hay

# -f - with no path: stdin is used up, so ./ is searched (the stdin file has a hidden name).
scratch
file hay "$HAY"
file other 'foo in other
'
file .stdin 'foo
'
t_stdin .stdin -f -
t_stdin .stdin -f - -c
t_stdin .stdin -f - -l
t_stdin .stdin -f - -e other
t_stdin .stdin -f - -f other

# The stdin used up twice is an error (exit 2), however it is asked for.
t_stdin .stdin -f - -
t_stdin .stdin -f - -f -
t_stdin .stdin -f - hay -
t_stdin .stdin -f - -f - hay

# Errors: a missing file, a directory, a line that is not UTF-8 (in a file and on stdin),
# and a pattern that does not compile (each exit 2).
scratch
file hay "$HAY"
file p1 'foo
bar
'
mkdir "$dir/d"
filef bad 'foo\nba\xffd\n'
filef badfirst '\xff\n'
filef badlast 'foo\nbar\xe2\x82'
file badre 'foo
(
'
file badre2 '[z-a]
'
filef .badstdin 'foo\n\xc0\x80\n'
t -f missing hay
t -f d hay
t -f bad hay
t -f badfirst hay
t -f badlast hay
t -F -f bad hay
t -f badre hay
t -F -f badre hay
t -f badre2 hay
t -f p1 -f missing hay
t -f p1 -f bad hay
t -e foo -f bad hay
t -c -f bad hay
t_stdin .badstdin -f - hay
t_stdin .badstdin -f - -F hay
