# Core tier. Awkward inputs: empty files, a missing trailing newline, CRLF, Unicode,
# invalid UTF-8, long lines, odd file names, stdin; stdout that cannot be written or
# is closed early, and a closed stdin.
fixture tree

t needle empty.txt
t -c needle empty.txt
t '' empty.txt
t -c '' blank-lines.txt
t -n '^$' blank-lines.txt

t needle no-trailing-newline.txt
t -c needle no-trailing-newline.txt
t -o needle no-trailing-newline.txt
t -v first no-trailing-newline.txt
t -A1 first no-trailing-newline.txt

t needle crlf.txt
t 'needle$' crlf.txt
t -c 'line$' crlf.txt

t needle unicode.txt
t -i 'δελτα' unicode.txt
t -o 'caf.' unicode.txt
t -o '\w+' unicode.txt
t -o '\p{Greek}+' unicode.txt
t -i 'strasse' unicode.txt
t -i 'k is' unicode.txt
t -o --column '☃' unicode.txt

t needle invalid-utf8.txt
t -o 'bad .* bytes' invalid-utf8.txt
t -o 'caf.' invalid-utf8.txt
t -o '(?-u:caf.)' invalid-utf8.txt


t needle 'dir with space'
t needle 'ünï-näme.txt'

t_stdin README.md needle
t_stdin README.md -n needle -
t_stdin empty.txt needle

# Repetition counts too big to compile (P10R.5). The compiler stops at the size limit
# (100 MiB, about 3.3 million states) instead of making every copy first. The last two
# are the largest count that fits and the first that does not.
t 'a{4294967295}' README.md
t 'a{4294967295,}' README.md
t 'a{4294967294,4294967295}' README.md
t 'a{1,4294967295}' README.md
t 'a{3276793}' README.md
t 'a{3276794}' README.md

# One case per run mode added by P10R.1.
t_full nomatch-zzz README.md
t_head 2 -n -i needle README.md
t_closed needle README.md

# A closed stdin (P10R.6). Rust's runtime opens /dev/null on a standard descriptor that is
# closed at startup, so rg searches ./ when given no path, and `-` is an empty input.
t_closed needle
t_closed -c needle
t_closed needle -
t_closed needle - README.md
t_closed -c needle - -
t_closed --files

# A terminal whose descriptor was made by TIOCGPTPEER with O_CLOEXEC, as GNOME Terminal makes it
# (A-102): /proc/self/fdinfo shows that flag on the inherited descriptors, and leangrep used to take
# them as closed at startup and write everything to /dev/null.
t_pty -n needle README.md
t_pty needle
t_pty --files
t_pty nomatch-zzz README.md

# Write errors on stdout (P10R.4). Stdout is buffered by 8 KiB blocks, so output that
# fits is written only at exit, where errors are ignored (exit 0); output that does not
# fit fails at the first write past the buffer: a broken pipe ends the run quietly, any
# other error is reported. big.txt and the 1500 small files make more than 8 KiB of
# output for every mode below; a.txt makes less. --help and --version go through a
# line-buffered stdout and fail at once. Their text is our own (D-015), so they are cut
# at 0 lines, not 1, where only the exit code and stderr are compared.
scratch
file big.txt "$(seq -f 'line %.0f' 200000)"
for i in $(seq 1500); do printf 'line %s\n' "$i" >"$dir/f$i.txt"; done
file a.txt 'needle
'
t_full line big.txt
t_head 1 line big.txt
t_full -c line big.txt
t_head 1 -c line big.txt
t_full -c line
t_head 1 -c line
t_full -l line
t_head 1 -l line
t_full --files
t_head 1 --files
t_full needle a.txt
t_head 1 needle a.txt
t_full -l needle
t_full --help
t_head 0 --help
t_full -h
t_full --version
t_head 0 --version
t_full -V

# The reverse NFA counts toward the size limit (P14.2): rg rejects \pL{2448} to \pL{5663}.
t -e '\pL{2447}' no-trailing-newline.txt
t -e '\pL{2448}' no-trailing-newline.txt
