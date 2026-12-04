# Later tier (P11.13): the flags of different Phase 11 tasks used together. Each task's own case
# file (`later-walk.sh`, `later-filter.sh`, `later-patterns.sh`, `later-config.sh`,
# `later-diagnostics.sh`) uses only that task's flags, because the tasks ran in separate
# worktrees; this file holds what needs two or more of them: `--sort`, `--sortr`, `-L`,
# `--max-filesize` (P11.9a), `--iglob`, `--ignore-file`, `--no-require-git`, `--type-add`,
# `--type-list` (P11.10), `-f` (P11.11a), the configuration file, `--no-messages` and
# `--no-ignore-messages` (P11.11b), `--debug` and `--trace` (P11.12).
#
# Every configuration file here has a hidden name, so a search of `./` does not list it, and so
# do the ignore file `.ig` and the pattern file `.pats`. Only stdout, the exit code and whether
# stderr is empty are compared (D-015), so a `--debug` case shows that the flag changes nothing
# else, and an `--no-messages` case shows that stderr stays empty.
#
# Left out because the two binaries differ on purpose (TESTING.md "Known divergences"):
# `--sort created` and `--sortr created`.

# The tree used by most groups. `b/alink` is a link to the directory `a`; `b/big.txt` is over
# 1 KiB; `c/` is what `.ig` ignores.
sweep_tree() {
  scratch
  file a/one.txt 'needle one'
  file a/two.html '<p>needle two</p>'
  file b/three.txt 'needle three'
  file c/skip.log 'needle log'
  file top.txt 'needle top'
  yes 'needle big' | head -n 200 >"$dir/b/big.txt"
  ln -s ../a "$dir/b/alink"
  file .ig 'c/'
  file .pats 'needle'
}

# ---------------------------------------------------------------------------------------
# A configuration file holding --sort path, --type-add, -L, --max-filesize, --ignore-file,
# -f and --debug. The paths in the file are relative to the working directory.
# ---------------------------------------------------------------------------------------
sweep_tree
file .rc '--sort=path
--type-add=web:*.html
-L
--max-filesize=1K
--ignore-file=.ig
-f
.pats
--debug
'
file .rc-nodebug '--sort=path
--type-add=web:*.html
-L
--max-filesize=1K
--ignore-file=.ig
-f
.pats
'
file .rc-sortr '--sortr=path
--max-filesize=1K
-f
.pats
'
file .rc-web '--type-add=web:*.html
--type-add=web:*.css
-t
web
--sort=path
'
t_env RIPGREP_CONFIG_PATH=.rc
t_env RIPGREP_CONFIG_PATH=.rc-nodebug
t_env RIPGREP_CONFIG_PATH=.rc -t web
t_env RIPGREP_CONFIG_PATH=.rc -c
t_env RIPGREP_CONFIG_PATH=.rc -l
t_env RIPGREP_CONFIG_PATH=.rc -n
t_env RIPGREP_CONFIG_PATH=.rc --files
t_env RIPGREP_CONFIG_PATH=.rc-nodebug --files
t_env RIPGREP_CONFIG_PATH=.rc --no-config
t_env RIPGREP_CONFIG_PATH=.rc --no-config needle
t_env RIPGREP_CONFIG_PATH=.rc-nodebug --no-config needle
t_env RIPGREP_CONFIG_PATH=.rc-nodebug --type-list
# The command line comes after the file, so it overrides the file's options.
t_env RIPGREP_CONFIG_PATH=.rc-nodebug --sortr path
t_env RIPGREP_CONFIG_PATH=.rc-nodebug --sort none
t_env RIPGREP_CONFIG_PATH=.rc-nodebug --max-filesize 1M
t_env RIPGREP_CONFIG_PATH=.rc-nodebug --max-filesize 1M --files
t_env RIPGREP_CONFIG_PATH=.rc-nodebug --no-ignore-files
t_env RIPGREP_CONFIG_PATH=.rc-nodebug --no-ignore
t_env RIPGREP_CONFIG_PATH=.rc-nodebug --ignore-file .nonexistent
t_env RIPGREP_CONFIG_PATH=.rc-nodebug -e top
t_env RIPGREP_CONFIG_PATH=.rc-nodebug -f .ig
t_env RIPGREP_CONFIG_PATH=.rc-nodebug --iglob '*.txt'
t_env RIPGREP_CONFIG_PATH=.rc-nodebug -T web
t_env RIPGREP_CONFIG_PATH=.rc-nodebug --type-clear web -t web
t_env RIPGREP_CONFIG_PATH=.rc-sortr
t_env RIPGREP_CONFIG_PATH=.rc-sortr --sort path
t_env RIPGREP_CONFIG_PATH=.rc-sortr -L
t_env RIPGREP_CONFIG_PATH=.rc-web
t_env RIPGREP_CONFIG_PATH=.rc-web needle
t_env RIPGREP_CONFIG_PATH=.rc-web -t txt needle
t_env RIPGREP_CONFIG_PATH=.rc-web --files
# Paths inside the file are relative to the working directory, not to the file: `.ig` and `.pats`
# are found here though the file is in `.cfg/`. (If `.ig` were looked for next to the file, `c/`
# would not be ignored.)
mkdir -p "$dir/.cfg"
file .cfg/rc '--ignore-file=.ig
--sort=path
-f
.pats
'
t_env RIPGREP_CONFIG_PATH=.cfg/rc
t_env RIPGREP_CONFIG_PATH=.cfg/rc --files

# --type-list with a configuration file: the file's --type-add and --type-clear show up.
scratch
file .rc-add '--type-add=web:*.html
--type-add=web:*.css
'
file .rc-clear '--type-clear=rust
--type-clear=py
--type-add=mine:*.mine
'
file .rc-list '--type-list'
file .rc-all '--type-clear=txt
--type-add=txt:*.text
--type-list
'
t_env RIPGREP_CONFIG_PATH=.rc-add --type-list
t_env RIPGREP_CONFIG_PATH=.rc-clear --type-list
t_env RIPGREP_CONFIG_PATH=.rc-list
t_env RIPGREP_CONFIG_PATH=.rc-all
t_env RIPGREP_CONFIG_PATH=.rc-all --type-add 'txt:*.more'
t_env RIPGREP_CONFIG_PATH=.rc-add --no-config --type-list
t_env RIPGREP_CONFIG_PATH=.rc-add --debug --type-list
t_env RIPGREP_CONFIG_PATH=.rc-clear --type-add 'mine:*.other' --type-list

# ---------------------------------------------------------------------------------------
# -f with --iglob, -t and --sort path
# ---------------------------------------------------------------------------------------
sweep_tree
t -f .pats --iglob '*.TXT' --sort path
t -f .pats --iglob '*.TXT' --sortr path
t -f .pats --iglob '!*.txt' --sort path
t -f .pats --iglob 'A/*' --sort path
t -f .pats --iglob '*.TXT' --glob-case-insensitive --sort path
t -f .pats -t txt --sort path
t -f .pats -t txt --sortr path
t -f .pats -t txt -T web --sort path
t -f .pats --type-add 'web:*.html' -t web --sort path
t -f .pats --type-add 'web:*.html' -t web -L --sort path
t -f .pats --type-add 'web:*.html' -t web --iglob '*.TWO.*' -L --sort path
t -f .pats --type-add 'web:*.html' -t web --files --sort path
t -f .pats --type-add 'web:*.html' -t web -c --sort path
t -f .pats -L --max-filesize 1K --sort path
t -f .pats -L --max-filesize 1K --files --sort path
t -f .pats -L --sort path -c
t -f .pats --ignore-file .ig --sort path
t -f .pats --ignore-file .ig --sortr path -l
t -f .pats --ignore-file .ig --iglob '*.log' --sort path
t -f .pats a b --sort path
t -f .pats b a --sortr path

# ---------------------------------------------------------------------------------------
# --sort path --files with --ignore-file and --no-require-git. `.gitignore` counts only
# inside a git repository, unless --no-require-git; the --ignore-file is always read.
# ---------------------------------------------------------------------------------------
scratch
file .gitignore 'b/'
file .ig 'c/'
file a/one.txt 'needle one'
file b/two.txt 'needle two'
file c/three.txt 'needle three'
file top.txt 'needle top'
t --sort path --files
t --sort path --files --ignore-file .ig
t --sort path --files --ignore-file .ig --no-require-git
t --sort path --files --ignore-file .ig --no-require-git --require-git
t --sort path --files --no-require-git
t --sortr path --files --ignore-file .ig --no-require-git
t --sort path --files --ignore-file .ig --no-require-git --no-ignore-files
t --sort path --files --ignore-file .ig --no-require-git --no-ignore-vcs
t --sort path --files --ignore-file .ig --no-require-git --no-ignore
t --sort path --files --ignore-file .ig --no-require-git -u
t --sort path --ignore-file .ig --no-require-git needle
t --sort path --ignore-file .ig --no-require-git -c needle
t --sort path --ignore-file .ig needle
mkdir "$dir/.git"
t --sort path --files --ignore-file .ig
t --sort path --files --ignore-file .ig --no-require-git
t --sort path --files --ignore-file .ig --no-ignore-files
t --sortr path --files --ignore-file .ig --no-ignore-vcs

# ---------------------------------------------------------------------------------------
# --sortr modified (and --sort modified) with -f -. Standard input holds the patterns, so
# the files come from the paths given or from ./.
# ---------------------------------------------------------------------------------------
scratch
file .pats 'needle
other'
file m1 'needle m1'
file m2 'needle m2'
file m3 'other m3'
file d/m4 'needle m4'
touch -m -d 2020-01-03 "$dir/m1"
touch -m -d 2020-01-01 "$dir/m2"
touch -m -d 2020-01-02 "$dir/m3"
touch -m -d 2020-01-05 "$dir/d/m4"
t_stdin .pats --sortr modified -f -
t_stdin .pats --sort modified -f -
t_stdin .pats -f - --sortr modified m1 m2 m3
t_stdin .pats -f - --sort modified m1 m2 m3
t_stdin .pats --sortr modified -f - -c
t_stdin .pats --sortr modified -f - --files
t_stdin .pats --sortr modified -f - -l
t_stdin .pats --sortr modified -f - d m1
t_stdin .pats --sortr modified -f - -e zzz
t_stdin .pats --sortr modified -f - -f .pats
t_stdin .pats --sortr modified -f - --iglob 'm*'
t_stdin .pats --sortr modified -f - --max-filesize 9
t_stdin .pats --sortr modified -f - --ignore-file .pats

# ---------------------------------------------------------------------------------------
# -L --no-messages over a loop: the walk reports the loop and exits 2, and the message is
# the only thing --no-messages hides. `d/loop` points to `..`.
# ---------------------------------------------------------------------------------------
scratch
file d/f 'needle'
file e 'needle e'
ln -s .. "$dir/d/loop"
file .rc-nomsg '-L
--no-messages
'
file .rc-loop '-L
'
t -L needle d
t -L --no-messages needle d
t -L --no-messages --messages needle d
t -L --messages --no-messages needle d
t -L --no-messages --files d
t -L --files d
t -L --no-messages -c needle d
t -L --no-messages -l needle d
t -L --no-messages -q needle d
t -L --no-messages --sort path needle d
t -L --no-messages --sortr path --files d
t -L --no-messages --sort path --files d
t -L --no-messages --max-filesize 1K needle d
t_env RIPGREP_CONFIG_PATH=.rc-nomsg needle d
t_env RIPGREP_CONFIG_PATH=.rc-nomsg --files d
t_env RIPGREP_CONFIG_PATH=.rc-loop --no-messages needle d
t_env RIPGREP_CONFIG_PATH=.rc-loop needle d
t_env RIPGREP_CONFIG_PATH=.rc-nomsg --messages needle d
t_env RIPGREP_CONFIG_PATH=.rc-nomsg --no-config needle d
t_full -L --no-messages needle d
t_full -L needle d

# ---------------------------------------------------------------------------------------
# --no-ignore-messages with a missing --ignore-file, and --no-messages beside it.
# ---------------------------------------------------------------------------------------
sweep_tree
file .rc-missing '--ignore-file=.nonexistent
--sort=path
'
file .rc-missing-quiet '--ignore-file=.nonexistent
--no-ignore-messages
--sort=path
'
t --ignore-file .nonexistent needle a
t --ignore-file .nonexistent --no-ignore-messages needle a
t --ignore-file .nonexistent --no-ignore-messages --ignore-messages needle a
t --ignore-file .nonexistent --ignore-messages --no-ignore-messages needle a
t --ignore-file .nonexistent --no-messages needle a
t --ignore-file .nonexistent --no-messages --no-ignore-messages needle a
t --ignore-file .nonexistent --no-ignore-messages --files --sort path
t --ignore-file .nonexistent --files --sort path
t --ignore-file .nonexistent --no-ignore-messages -f .pats --sort path
t --ignore-file .nonexistent --no-ignore-messages -L --sort path -c needle
t --ignore-file .ig --ignore-file .nonexistent --no-ignore-messages --sort path needle
t --ignore-file .nonexistent --ignore-file .ig --no-ignore-messages --sort path needle
t --ignore-file .ig --ignore-file .nonexistent --sort path needle
t --ignore-file a --no-ignore-messages --sort path needle
t_env RIPGREP_CONFIG_PATH=.rc-missing needle
t_env RIPGREP_CONFIG_PATH=.rc-missing --no-ignore-messages needle
t_env RIPGREP_CONFIG_PATH=.rc-missing-quiet needle
t_env RIPGREP_CONFIG_PATH=.rc-missing-quiet --ignore-messages needle
t_env RIPGREP_CONFIG_PATH=.rc-missing-quiet --files

# ---------------------------------------------------------------------------------------
# --debug and --trace with --sort, --type-list and -L. The log lines go to stderr only, so
# stdout and the exit code are what the other flags give alone.
# ---------------------------------------------------------------------------------------
sweep_tree
t --debug --sort path needle
t --debug --sortr path needle
t --debug --sort path --files
t --debug --sortr path --files
t --sort path --debug -c needle
t --debug --sort modified needle
t --debug --sort accessed --files
t --debug --sort path -f .pats
t --debug --type-list
t --debug --type-add 'web:*.html' --type-list
t --debug --type-clear html --type-list
t --debug -L needle
t --debug -L --sort path needle
t --debug -L --files --sort path
t --debug -L --max-filesize 1K --sort path needle
t --debug --max-filesize 1K --sort path needle
t --debug --ignore-file .ig --sort path needle
t --debug --ignore-file .nonexistent --sort path needle
t --trace --sort path needle
t --trace --type-list
t --trace -L --sort path --files
t --trace --debug -L --sort path -f .pats
t --debug --no-messages -L --sort path -f .pats
t --debug --sort bogus needle
t --debug --max-filesize bogus needle
t --debug -f missing-file needle
t --debug --sort path --type-list

# --debug and -L over a loop, where the walk reports an error and exits 2.
scratch
file d/f 'needle'
ln -s .. "$dir/d/loop"
t --debug -L needle d
t --debug -L --no-messages needle d
t --debug -L --files d
t --trace -L --sort path needle d
