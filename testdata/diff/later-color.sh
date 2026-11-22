# Later tier (P11.2): --color, --colors and -p/--pretty. stdout is never a terminal here, so
# colour needs `--color always` (or `ansi`, or `-p`); `auto` is tested as "no colour".
# Patterns are kept simple on purpose: colour shows the bounds of a match, which can differ
# from rg's for the patterns of DECISIONS.md D-022.
fixture tree

# One file: the match, line numbers, columns, context, the other output modes.
t --color always needle README.md
t --color always -n needle README.md
t --color always -i needle README.md
t --color always -o -i needle README.md
t --color always -v needle README.md
t --color always -w Needle README.md
t --color always -x 'needle' README.md
t --color always -F 'needle.' README.md
t --color always -m1 needle README.md
t --color always --column needle README.md
t --color always -n --column -o -i needle README.md
t --color always -C1 needle README.md
t --color always -n -A1 -B2 Needle README.md
t --color always -c needle README.md
t --color always -H -c needle README.md
t --color always -H needle README.md
t --color always -q needle README.md
t --color always nomatchxyz README.md
t --color always 'e*' README.md
t --color always -n '' README.md
t_stdin README.md --color always -n needle
t_stdin README.md --color always -c needle

# A tree: paths, headings, separators, the summary modes, --files.
t --color always needle
t --color always -n needle src
t --color always -I needle src
t --color always -l needle
t --color always -c needle
t --color always --files-without-match needle
t --color always --files
t --color always --files src
t --color always --heading -n needle src
t --color always --heading -C1 needle README.md src/main.rs
t --color always -C1 needle README.md src/main.rs
t --color always -e needle -e haystack src
t --color always --no-heading -n needle 'dir with space'
t --color always -n needle 'ünï-näme.txt' README.md

# Awkward input.
t --color always needle no-trailing-newline.txt
t --color always -o needle no-trailing-newline.txt
t --color always needle crlf.txt
t --color always 'needle$' crlf.txt
t --color always -o '\w+' unicode.txt
t --color always -i 'δελτα' unicode.txt
t --color always -o --column '☃' unicode.txt
t --color always needle invalid-utf8.txt
t --color always needle long-line.txt
t --color always '' blank-lines.txt
t --color always -n '^$' blank-lines.txt
t --color always needle empty.txt
t --color always needle binary.bin
t --color always -a needle binary.bin
t --color always needle binary-after-match.dat
t --color always --binary needle

# --colors: each output type, styles, numbers, `none`, later values over earlier ones.
t --color always --colors 'match:fg:blue' --colors 'match:style:nobold' needle README.md
t --color always --colors 'path:none' --colors 'line:none' -n needle src
t --color always --colors 'match:none' -n needle src
t --color always --colors 'match:none' --colors 'path:none' --colors 'line:none' -n needle src
t --color always --colors 'column:fg:yellow' --column -n needle README.md
t --color always --colors 'match:bg:0x10,0x20,0x30' --colors 'line:fg:208' --colors 'path:style:intense' -n needle src
t --color always --colors 'match:style:underline' --colors 'match:style:italic' --colors 'match:style:intense' needle README.md
t --color always --colors 'match:fg:blue' --colors 'match:none' --colors 'match:bg:white' needle README.md
t --color always --colors 'PATH:FG:Cyan' --colors 'Line:Style:Bold' -n needle src
t --color always --colors 'path:bg:7' -l needle
t --color always --colors 'path:fg:green' -c needle
t --color always --colors 'path:style:underline' --files src
# The whole matching line highlighted; context lines and inverted matches are not.
t --color always --colors 'highlight:bg:yellow' needle README.md
t --color always --colors 'highlight:bg:yellow' -i needle README.md
t --color always --colors 'highlight:bg:yellow' -C1 needle README.md
t --color always --colors 'highlight:fg:black' --colors 'highlight:bg:yellow' -o needle README.md
t --color always --colors 'highlight:bg:blue' --column -n needle README.md
t --color always --colors 'highlight:bg:blue' -v needle README.md
t --color always --colors 'highlight:bg:blue' --colors 'match:none' needle README.md
t --color always --colors 'highlight:style:bold' needle no-trailing-newline.txt
t --color always --colors 'highlight:bg:blue' needle crlf.txt
# Without --color the specifications are read and not used.
t --colors 'match:fg:blue' -n needle README.md

# --color: the four choices; the last one wins.
t --color ansi -n needle README.md
t --color never -n needle README.md
t --color auto -n needle README.md
t --color=always -n needle README.md
t --color always --color never needle README.md
t --color never --color always needle README.md
t --color ansi --files src
# `always` does not ask the environment.
t_env NO_COLOR=1 --color always needle README.md
t_env TERM=dumb --color always needle README.md
t_env TERM=xterm --color auto needle README.md

# -p/--pretty: --color always --heading --line-number.
t -p needle README.md
t -p needle
t --pretty needle src
t -p --no-heading needle src
t -p -N needle src
t -p --color never needle src
t --no-heading -N --color never -p needle src
t -p -c needle
t -p --files src

# Errors: exit code 2.
t --color foofoo needle README.md
t --color Always needle README.md
t --color '' needle README.md
t --colors 'match:fg:brown' needle README.md
t --colors 'match:fg:256' needle README.md
t --colors 'foo:fg:red' needle README.md
t --colors 'match:nonee' needle README.md
t --colors 'match:style:bolder' needle README.md
t --colors 'match' needle README.md
t --colors '' needle README.md
t --colors 'match:fg' needle README.md
t needle README.md --colors
t needle README.md --color

# rgtest!(r428_color_context_path) without its `--hyperlink-format=` (P11.2); the test as
# written is in rgtest-regression.sh since P11.17.
scratch
file sherlock 'foo
bar'
t -A1 -H --no-heading -N --colors=match:none --color=always foo
# --hyperlink-format: the empty value and `none`, joined or separate, with colour and --vimgrep,
# the last occurrence winning, and in a configuration file. `None` is rg's parse error and the
# port's rejection (exit 2 both). Other aliases (`default`) stay rejected: TESTING.md's known
# divergences.
t --hyperlink-format= foo
t --hyperlink-format=none foo
t --hyperlink-format none foo
t --hyperlink-format '' foo
t --hyperlink-format=none --color always foo
t --hyperlink-format= --vimgrep foo
t --hyperlink-format=default --hyperlink-format=none foo
t --hyperlink-format=None foo
file .rc-hl '--hyperlink-format=none
'
file .rc-hl-empty '--hyperlink-format=
'
t_env RIPGREP_CONFIG_PATH=.rc-hl foo
t_env RIPGREP_CONFIG_PATH=.rc-hl-empty -H foo
