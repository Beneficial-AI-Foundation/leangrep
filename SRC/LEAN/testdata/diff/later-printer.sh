# Later tier (P11.4a, P11.4b): -b, --vimgrep, --trim, -M, --max-columns-preview,
# -0/--null, --path-separator and the separator flags, alone and with the other output modes.
SHERLOCK='For the Doctor Watsons of this world, as opposed to the Sherlock
Holmeses, success in the province of detective work must always
be, to a very large extent, the result of luck. Sherlock Holmes
can extract a clew from a wisp of straw or a flake of cigar ash;
but Doctor Watson has to have it taken out for him and dusted,
and exhibited clearly, with a label attached.
'

# Moved from later.sh.
fixture tree
t -o -b 'needle' unicode.txt
t -M 100 needle long-line.txt
t -M 100 --max-columns-preview needle long-line.txt

scratch
file sherlock "$SHERLOCK"
file books/other 'Sherlock again
	  indented Watson
nothing here
'
filef crlf 'Watson one\r\n  Watson two\r\nlast Watson'

# -b: byte offsets of lines, of matches with -o, with context and a missing final newline.
t -b Watson sherlock
t -b -o 'Watson|Sherlock' sherlock
t -b -C1 Holmeses sherlock
t -b -n --column Watson
t -b Watson crlf
t -b --no-byte-offset Watson sherlock

# --vimgrep: one line per match, path forced, with -o, -r, context, --heading, --no-filename.
t --vimgrep 'Sherlock|Watson'
t --vimgrep -o 'Sherlock|Watson' sherlock
t --vimgrep -r X 'Sherlock|Watson' sherlock
t --vimgrep -C1 Holmeses sherlock
t --vimgrep --heading Watson
t --vimgrep -I Watson sherlock
t --vimgrep -b Watson sherlock
t --vimgrep -c Watson

# --trim: spaces and tabs before a line, with context, -o, -r and colour.
t --trim Watson books/other
t --trim -n -C1 Watson books/other
t --trim -o 'indented \w+' books/other
t --trim -r '<$0>' Watson
t --trim --no-trim Watson books/other
t --trim --color always Watson books/other
t --trim Watson crlf

# -M: lines over the limit, with count of matches, context, -o, -r, colour, 0 and errors.
t -M 30 Watson
t -M 30 -C1 Holmes sherlock
t -M 10 -o 'Doctor Watsons|Sherlock' sherlock
t -M 30 -r X 'Sherlock|Holmes' sherlock
t -M 30 --color always 'Sherlock|Holmes' sherlock
t -M 0 Watson sherlock
t -M 30 -M 0 Watson sherlock
t -M 64 Sherlock sherlock
t -M 65 Sherlock sherlock
t -M 12 Watson crlf
t -M -1 Watson sherlock
t -M x Watson sherlock
t -M 30 -c Watson

# -0 / --null: after paths in every mode that prints one.
t -0 Watson
t --null -l Watson
t -0 --files
t -0 --heading Watson
t -0 -c Watson
t -0 --files-without-match Doctor
t -0 --vimgrep Watson

# --path-separator: one byte, escapes, empty, too long, with --files and -l.
t --path-separator Z Watson
t --path-separator '\x00' Watson
t --path-separator '\t' -l Watson
t --path-separator '' Watson
t --path-separator ZZ Watson
t --path-separator Z --files
t --path-separator Z --heading Watson
t --path-separator Z --color always Watson

# --context-separator: escapes, empty, disabled and re-enabled.
t -A1 --context-separator '\x7F' 'Doctor|label' sherlock
t -A1 --context-separator '==\t==' 'Doctor|label' sherlock
t -A1 --no-context-separator 'Doctor|label' sherlock
t -A1 --no-context-separator --context-separator X --heading 'Doctor|label'
t -A1 --context-separator X --color always 'Doctor|label' sherlock

# --field-context-separator and --field-match-separator, alone and together.
t -n -C1 --field-context-separator '\x00' Holmeses sherlock
t -n --column --field-match-separator ' | ' Watson
t -n -b -C1 --field-match-separator '=' --field-context-separator '~' Holmeses
t --vimgrep --field-match-separator '\t' Watson sherlock
t -c --field-match-separator '!' Watson
t -n --field-match-separator '!' --color always Watson sherlock

# --max-columns-preview (P11.4b): match counts, -o, context, colour, -r, the negation, no -M,
# and cuts that fall inside a combining sequence, an emoji ZWJ sequence, or after invalid UTF-8.
scratch
file sherlock "$SHERLOCK"
filef combining 'abcde\xcc\x81fgh needle tail\nshort\n'
filef zwj 'ab\xf0\x9f\x91\xa8\xe2\x80\x8d\xf0\x9f\x91\xa9\xe2\x80\x8d\xf0\x9f\x91\xa7cd needle\n'
filef invalid 'a\xffb\xfe\xc3c needle tail\n'
t -M 10 --max-columns-preview Watson sherlock
t -M 46 --max-columns-preview 'exhibited|dusted|has to have it' sherlock
t -M 20 --max-columns-preview 'Doctor|Sherlock|Watson' sherlock
t -M 10 --max-columns-preview -o 'Doctor Watsons|Sherlock' sherlock
t -M 10 --max-columns-preview --column -n 'Doctor Watsons|Sherlock' sherlock
t -M 30 --max-columns-preview -C1 dusted sherlock
t -M 30 --max-columns-preview --color always 'Watson|Sherlock' sherlock
t -M 30 --max-columns-preview -r X 'Watson|Sherlock' sherlock
t -M 30 --max-columns-preview --vimgrep Watson sherlock
t -M 30 --max-columns-preview --no-max-columns-preview Watson sherlock
t --max-columns-preview Watson sherlock
t -M 5 --max-columns-preview needle combining
t -M 6 --max-columns-preview needle combining
t -M 5 --max-columns-preview --color always needle combining
t -M 3 --max-columns-preview needle zwj
t -M 4 --max-columns-preview needle zwj
t -M 3 --max-columns-preview needle invalid
t -M 5 --max-columns-preview -a needle invalid
