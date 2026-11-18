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

# One case per run mode added by P10R.1. The cases for write errors on stdout come
# with P10R.4, those for a closed stdin with P10R.6.
t_full nomatch-zzz README.md
t_head 2 -n -i needle README.md
t_closed needle README.md
