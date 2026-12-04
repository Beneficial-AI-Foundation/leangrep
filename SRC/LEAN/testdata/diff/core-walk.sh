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

# The global gitignore (`build_global`, P10R.8): each place rg looks for it. The harness
# runs with an empty HOME, so each case points HOME or XDG_CONFIG_HOME at a directory of
# its own; they are hidden, so the search does not list them.
scratch
file .git ''
file foo/kept ''
file foo/by-home-config ''
file foo/by-xdg-config ''
file foo/by-xdg-ignore ''
file foo/by-default ''
# Nothing configured: all five files.
t --files foo
# `core.excludesFile` in ~/.gitconfig, with `~/` expanded.
filef .home1/.gitconfig '[core]\n\texcludesFile = ~/.excludes\n'
file .home1/.excludes 'by-home-config'
t_env "HOME=$dir/.home1" --files foo
# `core.excludesFile` in $XDG_CONFIG_HOME/git/config.
filef .xdg1/git/config "[core]\n\texcludesFile = $dir/.xdg1/excludes\n"
file .xdg1/excludes 'by-xdg-config'
t_env "XDG_CONFIG_HOME=$dir/.xdg1" --files foo
# No `core.excludesFile` anywhere: $XDG_CONFIG_HOME/git/ignore.
file .xdg2/git/ignore 'by-xdg-ignore'
t_env "XDG_CONFIG_HOME=$dir/.xdg2" --files foo
# The same default without XDG_CONFIG_HOME: $HOME/.config/git/ignore.
file .home2/.config/git/ignore 'by-default'
t_env "HOME=$dir/.home2" --files foo
# ~/.gitconfig comes before the XDG configuration, and a `core.excludesFile` replaces the
# default file instead of adding to it.
filef .home3/.gitconfig '[core]\n\texcludesFile = ~/.excludes\n'
file .home3/.excludes 'by-home-config'
filef .home3/.config/git/config "[core]\n\texcludesFile = $dir/.xdg1/excludes\n"
file .home3/.config/git/ignore 'by-default'
t_env "HOME=$dir/.home3" --files foo
# An excludes file that does not exist: no global gitignore.
filef .home4/.gitconfig '[core]\n\texcludesFile = ~/missing\n'
file .home4/.config/git/ignore 'by-default'
t_env "HOME=$dir/.home4" --files foo

# P12R.4: stdout is the file `out`, which has a hard link `alias`: both are skipped, so `-l hit .`
# finds nothing (exit 1) and `out` still holds exactly `hit\n`. A distinct match is listed.
# A symbolic link to `out` is not skipped (its inode is its own) unless -L follows it.
scratch
t_append -l hit .
t_append -l hit
t_append -l hit ./
t_append --files .
file other 'hit
'
t_append -l hit .
t_append -c hit .
ln -s out "$dir/soft"
t_append -l hit .
t_append -L -l hit .
t_append -l hit out alias
t_append -l hit soft

# P12R.6a: a hidden directory and an ignored one are skipped before they are listed; the visible
# siblings, -L, --hidden and sorted output still agree with rg.
scratch
mkdir "$dir/.hid" "$dir/ign" "$dir/vis" "$dir/lnk"
for n in 1 2 3 4 5 6 7 8; do : >"$dir/.hid/$n"; : >"$dir/ign/$n"; done
printf 'needle\n' >"$dir/.hid/h.txt"
printf 'needle\n' >"$dir/ign/i.txt"
printf 'needle\n' >"$dir/vis/v.txt"
printf 'needle\n' >"$dir/top.txt"
ln -s ../vis "$dir/lnk/to-vis"
ln -s ../.hid "$dir/lnk/to-hid"
printf 'ign/\n' >"$dir/.ignore"
t --files .
t --files
t --files --hidden .
t --files -L .
t --files -L --hidden .
t --files --sort path .
t --files --sort path -L .
t --files --no-ignore .
t --files --max-depth 1 .
t needle .
t needle -L .
t needle --hidden --sort path .

# P12.10b: globset's suffix strategy (`**/a/b`, a rule with a recursive prefix and a component),
# which also matches `a/b` itself; shared and nested suffixes, a prefix-only rule, a directory
# rule, and a negation.
scratch
mkdir -p "$dir/a/b" "$dir/x/a/b" "$dir/x/ya/b" "$dir/q/a" "$dir/a/q"
for f in a/b/f.txt x/a/b/f.txt x/ya/b/f.txt q/a/b x/ya/b/g.txt a/q/b top.txt; do
  printf 'needle\n' >"$dir/$f"
done
printf '**/a/b\n' >"$dir/.ignore"
t --files --sort path
printf '**/a/b\n**/a/q/b\n**/b\n' >"$dir/.ignore"
t --files --sort path
printf '**/a/b\n!**/ya/b/g.txt\n' >"$dir/.ignore"
t --files --sort path
printf '**/a/b/\n**/ya/b/g.txt\n**/q/a\n' >"$dir/.ignore"
t --files --sort path
printf 'a/b/**\n**/b/f.txt\n' >"$dir/.ignore"
t --files --sort path
t needle --sort path -g '**/a/b' -g '**/x/a/b/f.txt'
t needle --sort path -g '!**/a/b' -g '!**/a/q/b'
