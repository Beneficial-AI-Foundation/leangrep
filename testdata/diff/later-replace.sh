# Later tier (P11.3): -r/--replace with capture interpolation, alone, with -o, with context
# and with the other output modes. Patterns avoid shared-suffix alternations: a replacement
# shows the bounds of each match, which can differ from rg's for the patterns of
# DECISIONS.md D-022.
SHERLOCK='For the Doctor Watsons of this world, as opposed to the Sherlock
Holmeses, success in the province of detective work must always
be, to a very large extent, the result of luck. Sherlock Holmes
can extract a clew from a wisp of straw or a flake of cigar ash;
but Doctor Watson has to have it taken out for him and dusted,
and exhibited clearly, with a label attached.
'
scratch
file sherlock "$SHERLOCK"
file other 'Sherlock again
nothing here
Doctor Who
'

# Interpolation: numbers, braces, names, $$, missing groups, a bare $.
t -r 'doctah $1 MD' 'Sherlock|Doctor (\w+)' sherlock
t -r '${1}x' '(Doctor) (\w+)' sherlock
t -r '$1x' '(Doctor) (\w+)' sherlock
t -r '<$0>' 'Watson' sherlock
t -r '${first}-${2}' '(?P<first>\w+) (Holmes)' sherlock
t -r '$9' 'Sherlock' sherlock
t -r '$nope' 'Sherlock' sherlock
t -r '$$1' 'Sherlock' sherlock
t -r 'a$' 'Sherlock' sherlock
t -r '${1' '(Sherlock)' sherlock
t -r '' 'Sherlock' sherlock
t --replace=X 'o' sherlock
t -r '[$1]' '(\w+)?,' sherlock

# Empty matches.
t -r '|' '' other
t -r '_' 'x*' other
t -r '^' '^' other

# With -o, -n, --column, -i, -w, -x, -F, several patterns.
t -o -r '$1' 'of (\w+)' sherlock
t -o -n --column -r 'Z' 'the' sherlock
t -i -r 'S' 'sherlock' sherlock
t -w -r 'W' 'Watson' sherlock
t -x -r 'line' 'nothing here' other
t -F -r 'P' '.' sherlock
t -e 'Doctor' -e 'Holmes' -r 'X' sherlock
t -m1 -r 'X' 'the' sherlock

# Context and inversion: context lines are not replaced, inverted lines are.
t -C1 -r 'S' 'Sherlock' sherlock
t -n -A1 -B2 -r 'W' 'Watson' sherlock
t -v -r 'X' 'Sherlock' sherlock
t -v -n -C1 -r 'X' 'e' other

# Modes where the replacement prints nothing different.
t -c -r 'X' 'Sherlock' sherlock
t -l -r 'X' 'Sherlock' sherlock other
t -q -r 'X' 'Sherlock' sherlock

# Several files, headings, stdin, colour.
t -r 'X' 'Sherlock' sherlock other
t --heading -n -r 'X' 'Sherlock' sherlock other
t_stdin sherlock -r 'X' 'Sherlock'
t --color always -r 'X' 'Sherlock' sherlock
t --color always -o -n -r '$1' 'of (\w+)' sherlock

# CRLF line ends are kept; the replacement does not see the terminator.
filef crlf 'one\r\ntwo\r\n'
t -r 'X' 'o' crlf
t -r '[$0]' '.*' crlf
t -r 'X' 'e$' crlf
