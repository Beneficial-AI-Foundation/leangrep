# Later tier (P11.5): --crlf, --null-data, --passthru/--passthrough, --stop-on-nonmatch,
# --count-matches, --include-zero, --no-unicode, --regex-size-limit, --dfa-size-limit,
# alone and with the options they touch. No pattern here has rg's ReverseSuffix bounds
# (D-022). The --regex-size-limit cases with a pattern rg searches without an NFA (D-026) are
# those `meta`'s `Pre` strategy answers with memchr, memmem or a byte set (P12.5).

# Moved from later.sh.
fixture tree
t --crlf 'needle$' crlf.txt
t --no-unicode -o '\w+' unicode.txt

# --crlf: `$` before \r\n and before a lone \n, `^` after \r\n, never between \r and \n,
# a lone \r inside a line (`$` matches before it), a last line without a terminator, and
# a pattern with \r (an error).
scratch
filef c 'foo bar\r\nbar\r\nbaz bar\nqux\rbar\r\n\r\nlast bar'
t --crlf 'bar$' c
t --crlf '^bar' c
t --crlf -n '^$' c
t --crlf -c '\r$' c
t --crlf -o '.$' c
t --crlf -o '^.' c
t --crlf -o 'bar$' c
t --crlf -n 'bar' c
t --crlf -c 'bar$' c
t --crlf -v 'bar$' c
t --crlf -x 'bar' c
t --crlf -w 'bar' c
t --crlf -r '<$0>' 'bar$' c
t --crlf -C1 '^bar$' c
t --crlf --color always 'bar$' c
t --crlf 'qux.bar' c
t --crlf --null-data 'bar$' c
t --null-data --crlf 'bar$' c
t --crlf --no-crlf 'bar$' c
t --crlf -o 'x?' c
t --crlf --color always 'x?' c

# --null-data: NUL-separated records; NUL is not binary then; \n inside a record.
scratch
filef z 'foo\nbar\0baz\0\0a\nb\0quux foo\0last'
filef nonul 'one foo\ntwo\nthree foo\n'
t --null-data foo z
t --null-data -n 'ba' z
t --null-data -c 'ba' z
t --null-data -o 'ba.' z
t --null-data -v foo z
t --null-data -x baz z
t --null-data -C1 baz z
t --null-data 'a.b' z
t --null-data '^bar' z
t --null-data 'foo$' z
t --null-data foo nonul
t --null-data -c foo
t foo z

# --passthru and --passthrough: every line printed, matches marked; the order against context.
scratch
file p 'alpha
beta one
gamma
beta two
delta
'
t --passthru beta p
t --passthrough beta p
t --passthru -n beta p
t --passthru -o beta p
t --passthru -c beta p
t --passthru -r BETA beta p
t --passthru -v beta p
t --passthru -m1 beta p
t --passthru --color always beta p
t --passthru -n -A1 beta p
t -n -B1 --passthru beta p
t --passthru nomatch p

# --stop-on-nonmatch: the search stops at the first non-matching line after a match.
scratch
file s1 'x1
a2
a3
x4
a5
'
file s2 'a1
x2
a3
'
t --stop-on-nonmatch a s1
t --stop-on-nonmatch -c a s1
t --stop-on-nonmatch -v x s1
t --stop-on-nonmatch -A1 a s1
t --stop-on-nonmatch -n a
t --stop-on-nonmatch -m1 a s1

# --count-matches: matches, not lines; with -v it counts lines.
scratch
file m1 'foo foo foo
bar
foo bar foo
'
file m2 'nothing
'
t --count-matches foo m1
t --count-matches foo
t --count-matches -v foo m1
t --count-matches -o foo m1
t -o -c foo m1
t --count-matches -m1 foo m1
t --count-matches --include-zero foo
t --count-matches -H foo m1
t --count-matches --no-filename foo
t --count-matches '' m1
t --count-matches 'fo*'  m1
t --count-matches -c foo m1
t -c --count-matches foo m1

# --include-zero: files with no match get a count of 0.
t -c --include-zero foo
t --include-zero --no-include-zero -c foo
t -l --include-zero foo
t -c --include-zero nomatch
t --count-matches --include-zero nomatch m1

# --no-unicode: ASCII-only classes and case folding.
scratch
filef u 'caf\xc3\xa9 x\n\xce\x94 delta\n\xce\xb4 small\nbad \xff\xfe bytes\n12\xd9\xa3 digits\nnb\xc2\xa0sp\n'
t --no-unicode -o '\w+' u
t -o '\w+' u
t --no-unicode -o '\d+' u
t --no-unicode -c '\s' u
t --no-unicode -o 'b.d' u
t --no-unicode -o 'caf.' u
t --no-unicode -i 'δ' u
t -i 'δ' u
t --no-unicode -w x u
t --no-unicode '\pL' u
t --no-unicode --unicode -o '\w+' u
t --no-unicode -o '(?u:\w)+' u

# --regex-size-limit: the NFA's size against the limit.
scratch
file r 'abc 123 x9y
'
t --regex-size-limit 10K '[0-9]\w+' r
t --regex-size-limit 1M '[0-9]\w+' r
t --regex-size-limit 1G '[0-9]\w+' r
# Boundaries found by bisection on rg (session 97): the smallest limit at which rg builds
# the pattern, and that limit less one.
t --regex-size-limit 50156 '[0-9]\w+' r
t --regex-size-limit 50155 '[0-9]\w+' r
t --regex-size-limit 448 'a(b|c)+d' r
t --regex-size-limit 447 'a(b|c)+d' r
t --regex-size-limit 416 --no-unicode '[0-9]\w+' r
t --regex-size-limit 415 --no-unicode '[0-9]\w+' r
t --regex-size-limit 368 -w foo r
t --regex-size-limit 367 -w foo r
t --regex-size-limit 512 -x 'a(b|c)+d' r
t --regex-size-limit 511 -x 'a(b|c)+d' r
t --regex-size-limit 10T 'x' r
t --regex-size-limit abc 'x' r
t --regex-size-limit '' 'x' r
t --regex-size-limit 99999999999999999999 'x' r
t --regex-size-limit 9999999999999999G 'x' r

# --dfa-size-limit: accepted; the output does not depend on it.
t --dfa-size-limit 10 'For\s|x\d' r
t --dfa-size-limit 0 '[0-9]\w+' r
t --dfa-size-limit 9G '[0-9]\w+' r
t --dfa-size-limit 10T 'x' r
t --dfa-size-limit abc 'x' r
t --dfa-size-limit '' 'x' r
t --dfa-size-limit 99999999999999999999 'x' r
t --dfa-size-limit 9999999999999999G 'x' r

# D-026 (P12.5): a pattern whose prefix literals are the whole regex, one needle or single
# bytes, is searched by `meta`'s `Pre` strategy and builds no NFA, so no limit applies.
# Look-around, anchoring and explicit captures need the NFA, and fail.
file d 'foo bar
123abc
foobar
'
t --regex-size-limit 0 foo d
t --regex-size-limit 0 -F 'f.o' d
t --regex-size-limit 0 'a|b|c' d
t --regex-size-limit 0 '[abcd]' d
t --regex-size-limit 0 'foo(?:bar)' d
# P12.11: several needles, one longer than a byte (rg: Teddy; the port: Rabin-Karp).
t --regex-size-limit 0 -e foo -e bar d
t --regex-size-limit 0 -i foo d
t --regex-size-limit 0 -i bar d
t --regex-size-limit 0 '[abc][123]' d
t --regex-size-limit 0 'foo|bar|abc' d
t --regex-size-limit 0 -c -e foo -e 'bar' -e abc d
t --regex-size-limit 0 -o -e fo -e foobar d
t --regex-size-limit 0 -F -e foo -e abc d
t --regex-size-limit 0 '^foo' d
t --regex-size-limit 0 'foo(bar)' d
t --regex-size-limit 0 'foo\b' d
t --regex-size-limit 0 -w foo d
t --regex-size-limit 0 'fo+' d
