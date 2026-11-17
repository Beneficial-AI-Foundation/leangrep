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
