# The P6.5 thin slice: `[-n] [-c] [-i] PATTERN FILE...` over the text files of `tree`.
# Temporary: P9.5 keeps it as part of its "done when" line.
fixture tree

# One file.
t needle README.md
t -n needle README.md
t -i needle README.md
t -c needle README.md
t -n -i needle README.md
t -ni NEEDLE README.md
t -c -i needle README.md
t needle crlf.txt
t -n 'needle$' crlf.txt
t -n needle no-trailing-newline.txt
t -c '^$' blank-lines.txt
t -n 'line$' no-trailing-newline.txt
t -i 'strasse' unicode.txt
t -i 'σ' unicode.txt
t -n '\w+ needle' unicode.txt
t 'K' unicode.txt
t -c . long-line.txt
t needle 'dir with space/file name.txt'
t needle ünï-näme.txt
t -c x empty.txt

# Several files.
t needle README.md src/main.rs src/lib.rs
t -n needle README.md src/main.rs keep.log
t -c needle README.md src/main.rs empty.txt
t -c -n needle README.md crlf.txt unicode.txt
t -i -n 'NEEDLE' README.md 'dir with space/file name.txt' ünï-näme.txt
t 'fn \w+' src/main.rs src/lib.rs

# No match.
t nomatchxyz README.md
t nomatchxyz README.md src/lib.rs
t -c nomatchxyz README.md src/lib.rs

# Bad pattern.
t 'needle(' README.md
t -c '[a' README.md
t 'a{2,1}' README.md

# Missing file.
t needle does-not-exist.txt
t needle README.md does-not-exist.txt
t -c needle does-not-exist.txt README.md
t nomatchxyz does-not-exist.txt README.md
