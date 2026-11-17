# Core tier. Basic searching: one file, a directory tree, and the exit codes (0 match, 1 none, 2 error).
fixture tree

t needle README.md
t -n needle README.md
t -i needle README.md
t -c needle README.md
t -o -i needle README.md
t -v needle README.md
t -w Needle README.md
t -F 'needle.' README.md
t nomatchxyz README.md
t 'needle(' README.md
t needle does-not-exist.txt

t needle
t -n needle src
t -l needle
t -c needle
t --files-without-match needle
t needle README.md src/main.rs
t -e needle -e haystack src
