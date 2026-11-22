# P12.6: grep-regex's inner literals. Each pattern here has an inner-literal regex in the
# port (`Tests/GrepRegex.lean`'s `inner ...` checks say which shapes do), so the searcher finds
# candidate lines by the literal and confirms each with the whole pattern: false candidates,
# several candidates on a line, a lone CR, CRLF, an unterminated last line, invalid UTF-8,
# inversion, context, counting, -o, -w and -m.

scratch
filef a 'x Error y\nfoo Error\n  Error  \nError bar baz\nnone here\nError\nErrors are\na\tError\tb Error c\nfooError\nBAR Error, baz\n'
t -n '\w+\s+Error\s+\w+' a
t -n '[A-Z]+Error' a
t -o '(\w+)Error' a
t -n -w Error a
t -n -i 'error' a
t -n -v '\w+\s+Error\s+\w+' a
t -n -C1 '\w+\s+Error\s+\w+' a
t -c '\w+\s+Error\s+\w+' a
t --count-matches '\w\s+Error' a
t -o '\w+\s+Error\s+\w+' a
t -m1 -n '\w+\s+Error\s+\w+' a
t -n --passthru '\w+\s+Error\s+\w+' a
t -b '\w+\s+Error\s+\w+' a

# False candidates (the literal without the rest), several candidates on one line, and an
# unterminated last line that is a false candidate or a match.
scratch
filef f 'afoo\nfoo \n foo\nxfoo \nfoofoo\nafoo b\nfoo foo afoo afoo x\nzzz\nafoo'
filef g 'afoo\nafoo b'
t -n '\wfoo\s' f
t -n -v '\wfoo\s' f
t -o '\wfoo\s' f
t -c '\wfoo\s' f
t -n '\wfoo\s' g
t -n '\wfoo\s|zzz' f

# A lone CR inside a line, and CRLF lines with and without --crlf.
scratch
filef c 'a\rbfoo \rc\nfoo\r\nbfoo x\r\nafoo\rx\r\nafoo\r\n'
t -n '\wfoo\s' c
t -n --crlf '\wfoo\s' c
t -n --crlf -v '\wfoo\s' c
t -c --crlf '\wfoo\s' c

# Invalid UTF-8 around and inside candidate lines.
scratch
filef u '\xffafoo \n\xc3foo \nbfoo\xfe\n\xe9foo x\n'
t -n -a '\wfoo\s' u
t -c -a '\wfoo\s' u
t -n -a --no-unicode '\wfoo\s' u

# -U: no line terminator in the matcher, so no inner-literal regex; matches span lines.
scratch
filef m 'afoo\nb\nxfoo y\nzfoo\n\n\nw\n'
t -U '\wfoo\s+\w' m
t -U -c '\wfoo\s+\w' m
t -U -o '\wfoo\s+\w' m
