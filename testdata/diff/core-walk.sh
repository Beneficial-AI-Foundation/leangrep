# Core tier. Which files get searched: nested .gitignore files (anchored patterns, negation,
# directory-only patterns), .ignore, hidden files, symlinks.
fixture tree

t --files
t --files --hidden
t --files --no-ignore
t --files --no-ignore-vcs
t --files --no-ignore-dot
t --files -u
t --files -uu
t --files src
t --files src/deep/nested
t --files -g '*.rs'
t --files -g '!*.rs'
t --files -t rust
t --files --max-depth 1

t needle src/deep/nested
t needle debug.log
t -l needle --hidden
t -l needle --no-ignore

# P10R.2: dangling and self-referential symlinks, with stdout a file (as every case here).
scratch
file a.txt 'needle
'
ln -s nonexistent "$dir/broken"
ln -s self "$dir/self"
mkdir "$dir/sub" && ln -s ../gone "$dir/sub/broken2" && printf 'needle\n' >"$dir/sub/b.txt"
t needle
t needle ./
t needle broken
t needle self
t needle sub/broken2 a.txt
t --files
