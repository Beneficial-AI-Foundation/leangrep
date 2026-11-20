# Later tier (P11.10): the filter flags --iglob, --glob-case-insensitive, --type-add,
# --type-clear, --type-list, --ignore-file, --ignore-file-case-insensitive, --no-ignore-files,
# --no-ignore-global, --no-ignore-exclude and --no-require-git, each with its negation.
# The oracle is rg: no expected output is written here (TESTING.md).

# --iglob: the paths differ in case, and `Dir` and `dir` are two directories.
scratch
file a.html 'needle'
file B.HTML 'needle'
file c.txt 'needle'
file sub/D.Html 'needle'
file sub/e.txt 'needle'
file Dir/f.txt 'needle'
file dir/g.txt 'needle'
t --iglob '*.html' needle
t --iglob '!*.HTML' needle
t -g '*.html' --iglob '*.txt' needle
t --iglob '*.txt' -g '!e.txt' needle
t --iglob 'DIR/' needle
t --iglob 'dir' needle
t --iglob 'DIR/**' needle
t --iglob 'SUB/**' --iglob '!*.TXT' needle
t --files --iglob '*.HTML'
t --files --iglob '!*.html'
t --iglob '*.html' -g '*.HTML' needle

# --glob-case-insensitive: every -g glob, wherever the flag is, and its negation.
t --glob-case-insensitive -g '*.html' needle
t -g '*.html' --glob-case-insensitive needle
t -g '*.html' --glob-case-insensitive --no-glob-case-insensitive needle
t --no-glob-case-insensitive --glob-case-insensitive -g '*.html' needle
t --glob-case-insensitive -g '!*.html' needle
t --glob-case-insensitive --files -g 'DIR/**'
t --files -g 'DIR/**'

# --type-add and -t / -T: a new type, two globs for one type, `include:`, a default type.
scratch
file file.py 'needle'
file file.rs 'needle'
file file.wat 'needle'
file file.WAT 'needle'
file sub/x.wat 'needle'
file notes.zz 'needle'
file notes.aa 'needle'
t --type-add 'wat:*.wat' -t wat needle
t --type-add 'wat:*.wat' -T wat needle
t --type-add 'wat:*.wat' --type-add 'wat:*.zz' -t wat needle
t --type-add 'wat:*.wat' --type-add 'combo:include:wat,py' -t combo needle
t --type-add 'wat:*.wat' --type-add 'combo:include:wat,py' -T combo needle
t --type-add 'rust:*.zz' -t rust needle
t -t wat --type-add 'wat:*.wat' needle
t -T wat --type-add 'wat:*.wat' needle
t --files --type-add 'wat:*.wat' --type-add 'src:include:wat,rust' -t src
# The four invalid definitions, and a selection that names no type: exit 2.
t --type-add foo needle
t --type-add ':*.x' needle
t --type-add 'a b:*.x' needle
t --type-add 'foo:include:nope' needle
t -t foo needle
t --type-add 'combo:include:wat,py' -t combo needle

# --type-clear: a default type then selected (exit 2), cleared and added again, an unknown name.
t --type-clear md -t md needle
t --type-clear rust --type-add 'rust:*.wat' -t rust needle
t --type-add 'rust:*.wat' --type-clear rust -t rust needle
t --type-clear nope needle
t --type-clear rust -T rust needle
t -t py --type-clear py needle
t --type-clear py --type-clear rust --type-add 'py:*.zz' -t py needle

# --type-list: sorted by name, each type's globs sorted.
t --type-list
t --type-add 'zz:*.zz' --type-add 'zz:*.aa' --type-add 'zz:*.bb' --type-list
t --type-clear rust --type-list
t --type-clear rust --type-add 'rust:*.wat' --type-list
t --type-add 'wat:*.wat' --type-add 'combo:include:wat,py' --type-list
t --type-list needle .
t --type-list -t rust
t --files --type-list
t --type-list --files

# --ignore-file: the later of two files wins, a path is relative to the working directory.
scratch
file ig '*.log'
file ig1 '*.log'
file ig2 '!imp.log'
file imp.log 'needle'
file wat.log 'needle'
file keep.txt 'needle'
file sub/inner.log 'needle'
file sub/inner.txt 'needle'
file .ignore '!imp.log'
mkdir "$dir/adir"
t --ignore-file ig needle
t --ignore-file ig -c needle
t --files --ignore-file ig
t --ignore-file ig1 --ignore-file ig2 needle
t --ignore-file ig2 --ignore-file ig1 needle
t_in sub --ignore-file ../ig needle
t_in sub --ignore-file ../ig --files
t --ignore-file missing needle
t --ignore-file missing --files
t --ignore-file adir needle
t --ignore-file ig --no-ignore needle
t --ignore-file ig --no-ignore-dot needle
t --ignore-file ig --no-ignore-files needle
t --no-ignore-files --ignore-file ig needle
t --ignore-file ig --no-ignore-files --ignore-files needle
t --no-ignore-files --ignore-files --ignore-file ig needle
t --ignore-file ig -u needle

# --ignore-file-case-insensitive: .gitignore, .ignore, .rgignore, the global gitignore; an
# --ignore-file is not affected (walk.rs `add_ignore` builds a plain matcher).
scratch
mkdir "$dir/.git"
file .gitignore 'myfile'
file MYFILE 'needle'
file other 'needle'
t --ignore-file-case-insensitive needle
t --ignore-file-case-insensitive needle --no-ignore-file-case-insensitive
t --ignore-file-case-insensitive --no-ignore-file-case-insensitive needle
t --no-ignore-file-case-insensitive --ignore-file-case-insensitive needle
t --ignore-file-case-insensitive --files
t --ignore-file-case-insensitive --no-ignore-vcs needle
scratch
file .ignore 'myfile'
file MYFILE 'needle'
file other 'needle'
t --ignore-file-case-insensitive needle
t needle
t --ignore-file-case-insensitive --no-ignore-dot needle
scratch
file .rgignore 'myfile'
file MYFILE 'needle'
file other 'needle'
t --ignore-file-case-insensitive needle
t needle
scratch
file .git ''
file foo/MYFILE 'needle'
file foo/other 'needle'
file .xdg/git/ignore 'myfile'
t_env "XDG_CONFIG_HOME=$dir/.xdg" --ignore-file-case-insensitive --files foo
t_env "XDG_CONFIG_HOME=$dir/.xdg" --files foo
t_env "XDG_CONFIG_HOME=$dir/.xdg" --ignore-file-case-insensitive --no-ignore-global --files foo
file .home/.config/git/ignore 'myfile'
t_env "HOME=$dir/.home" --ignore-file-case-insensitive --files foo
t_env "HOME=$dir/.home" --files foo
scratch
file ig 'SUB'
file sub/d.txt 'needle'
file other.txt 'needle'
t --ignore-file ig --ignore-file-case-insensitive needle
t --ignore-file ig needle
file .gitignore 'sub'
t --ignore-file ig --ignore-file-case-insensitive --no-ignore-vcs needle

# --no-ignore-global: the global gitignore through XDG_CONFIG_HOME and through HOME.
scratch
mkdir "$dir/.git"
file foo/by-xdg 'needle'
file foo/by-home 'needle'
file foo/kept 'needle'
file .xdg/git/ignore 'by-xdg'
file .home/.config/git/ignore 'by-home'
t_env "XDG_CONFIG_HOME=$dir/.xdg" needle foo
t_env "XDG_CONFIG_HOME=$dir/.xdg" --no-ignore-global needle foo
t_env "XDG_CONFIG_HOME=$dir/.xdg" --no-ignore-global --ignore-global needle foo
t_env "XDG_CONFIG_HOME=$dir/.xdg" --ignore-global --no-ignore-global needle foo
t_env "XDG_CONFIG_HOME=$dir/.xdg" --no-ignore-global --files foo
t_env "HOME=$dir/.home" needle foo
t_env "HOME=$dir/.home" --no-ignore-global needle foo
t_env "HOME=$dir/.home" --no-ignore-global --ignore-global needle foo
t_env "HOME=$dir/.home" --no-ignore-vcs needle foo
t_env "HOME=$dir/.home" --no-ignore-global --no-ignore-vcs needle foo

# --no-ignore-exclude: `.git/info/exclude`.
scratch
mkdir -p "$dir/.git/info"
file .git/info/exclude 'excluded'
file .gitignore 'ignored'
file excluded 'needle'
file ignored 'needle'
file kept 'needle'
file sub/excluded 'needle'
t needle
t --no-ignore-exclude needle
t --no-ignore-exclude --ignore-exclude needle
t --ignore-exclude --no-ignore-exclude needle
t --no-ignore-exclude --files
t --no-ignore-vcs needle
t --no-ignore-vcs --no-ignore-exclude needle
t --no-ignore-exclude --no-ignore-vcs needle
t --no-ignore needle
t --no-ignore --ignore-exclude needle

# --no-require-git: a .gitignore outside a repository, in nested directories.
scratch
file .gitignore 'ignored'
file ignored 'needle'
file kept 'needle'
file a/.gitignore 'inner'
file a/inner 'needle'
file a/ignored 'needle'
file a/b/inner 'needle'
file a/b/kept 'needle'
t needle
t --no-require-git needle
t --no-require-git --require-git needle
t --require-git --no-require-git needle
t --no-require-git --files
t --no-require-git needle a
t_in a --no-require-git needle
t_in a/b --no-require-git needle
t --no-require-git --no-ignore-vcs needle
t --no-require-git --no-ignore needle
