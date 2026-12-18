# Walker options (P11.9a): -L/--follow, --max-filesize, --sort, --sortr, --sort-files.
# Every case is run on real rg 15.2.0 too (DECISIONS.md D-027 says what was seen there).
#
# Not here: `--sort created` (rg sorts by birth time on Linux, the port cannot: TESTING.md
# "Known divergences"), and `-L --no-messages` (the flag is P11.11b's; PLAN.md P11.13's
# later-sweep.sh has it over a loop: exit 2, nothing on stderr).
#
# Access times: both binaries run in the same directory one after the other, and on a
# `relatime` mount the first one's reads could move the atimes the second sorts by. So every
# case that sorts by access time gives each file a distinct atime in the year 2099, which no
# read moves (TESTING.md section 4).

# ---------------------------------------------------------------------------------------
# -L / --follow
# ---------------------------------------------------------------------------------------

# The fixture tree: `link-to-readme`, `link-to-src`, and the loop `src/deep/loop` -> `..`.
fixture tree
t --files -L
t -L needle
t -L -c needle
t -L --no-follow --files
t --no-follow -L --files
t -L --no-follow needle
t --no-follow -L -c needle

# A link to an ancestor.
scratch
file d/f hit
ln -s .. "$dir/d/up"
t -L hit
t -L --files
t hit
t --files

# A link to itself: `Too many levels of symbolic links`.
scratch
file f hit
ln -s self "$dir/self"
t -L hit
t -L --files

# A dangling link.
scratch
file f hit
ln -s nowhere "$dir/dangling"
t -L hit
t -L --files
t hit

# The two-level loop of D-027: `alink -> a/b` and `a/b/c/loop -> ../..`. rg prints
# `alink/c/loop/b/c/f` before it reports the loop at `alink/c/loop/b/c/loop`, because only
# symbolic links are checked against the directories that are open.
scratch
file a/b/c/f hit
ln -s a/b "$dir/alink"
ln -s ../.. "$dir/a/b/c/loop"
t -L hit
t -L --files
t -L -c hit
t -L --sort path hit
t -L --sort path --files
t -L --sortr path --files

# A link to a file is read as the file.
scratch
file real hit
ln -s real "$dir/lnk"
t -L hit
t -L --files
t hit
t --files

# An explicit path that is a link to a directory, with and without -L.
scratch
file real/f hit
ln -s real "$dir/lnk"
t hit lnk
t -L hit lnk
t --files lnk
t -L --files lnk
t -L -c hit lnk real

# -L with other flags: -q stops at the first match (errors may come after it), and the size
# limit applies to what a link leads to.
scratch
file a/b/c/f hit
file a/small 'hit hit hit'
ln -s a/b "$dir/alink"
ln -s ../.. "$dir/a/b/c/loop"
t -L -q hit
t -L --max-filesize 3 --files
t -L --max-filesize 11 --files
t -L --max-filesize 10 hit

# ---------------------------------------------------------------------------------------
# --max-filesize
# ---------------------------------------------------------------------------------------

# A file of SIZE bytes of `hit` lines (the last line may be cut short).
sized() { mkdir -p "$(dirname "$dir/$1")" && yes hit | head -c "$2" >"$dir/$1"; }

scratch
sized zero 0
sized ten 10
sized eleven 11
sized k 1024
sized k1 1025
sized sub/two 2048
sized sub/m 1000000
sized big 1048577
t --max-filesize 0 --files
t --max-filesize 0 hit
t --max-filesize 9 --files
t --max-filesize 10 --files
t --max-filesize 11 --files
t --max-filesize 10 hit
t --max-filesize 1K --files
t --max-filesize 1K -c hit
t --max-filesize 2K --files
t --max-filesize 2K hit
t --max-filesize 1M --files
t --max-filesize 1M -c hit
t --max-filesize 1G --files
t --max-filesize 1048576 --files
t --max-filesize 1048577 --files
# An explicit file is searched whatever its size; a directory given explicitly is walked.
t --max-filesize 5 hit big
t --max-filesize 5 -c hit big ten
t --max-filesize 5 --files big ten
t --max-filesize 5 --files sub
t --max-filesize 5 -c hit sub zero
# The last value wins.
t --max-filesize 1 --max-filesize 100 --files
t --max-filesize 100 --max-filesize=1 --files
t --max-filesize=1K --max-filesize 0 --files
# With the filters that already skip files.
t --max-filesize 1K --sort path --files
t --max-filesize 1K -g '!sub' --files
t --max-filesize 1K --hidden --files

# Sizes that are not sizes (exit 2).
scratch
file f hit
t --max-filesize 45k hit
t --max-filesize '' hit
t --max-filesize 1T hit
t --max-filesize 44444444444444444444 hit
t --max-filesize 34359738368G hit
t --max-filesize -1 hit
t --max-filesize '1 K' hit
t --max-filesize K hit

# ---------------------------------------------------------------------------------------
# --sort path and --sortr path
# ---------------------------------------------------------------------------------------

# `a+` beside `a/`: ascending, the walker sorts the names of each directory, so `a/b` comes
# before `a+` (`a` is listed before `a+`); descending compares paths component by component
# (`Path::cmp`), so `a+` comes before `a/b`, where the bytes of `a+` and `a/` would say
# the opposite. Upper case before lower case; a name above 0x7F.
scratch
file Z hit
file a/b hit
file a/B hit
file a/b2/x hit
file a+ hit
file b/c hit
file b/d/e hit
file A.txt hit
file é.txt hit
file dot hit
t --sort path hit
t --sortr path hit
t --sort path --files
t --sortr path --files
t --sort path -l hit
t --sortr path -l hit
t --sort path -c hit
t --sortr path -c hit
t --sort path --count-matches hit
t --sortr path --count-matches hit
t --sort path -n hit
t --sortr path -n hit
t --sort path --heading hit
t --sortr path --heading hit
t --sort path -L hit
t --sortr path -L hit
t --sort path --files-without-match hit
t --sortr path --files-without-match hit
t --sortr path -o hit
t --sort path -q hit
t --sortr path -q hit
t_head 3 --sort path hit
t_head 3 --sortr path hit
t_head 3 --sortr path --files
# Several explicit roots. Ascending keeps them in the order given; descending sorts them.
t --sort path hit b a
t --sort path hit a b
t --sort path hit Z a+ a b
t --sortr path hit b a
t --sortr path hit a b
t --sortr path hit Z a+ a b
t --sort path --files b a Z
t --sortr path --files a b Z
t --sort path hit a/b a+ a
t --sortr path hit a/b a+ a
# One file, a file and a directory.
t --sort path hit Z
t --sortr path hit Z a
t --sortr path hit ./a ./b
# The deprecated flag and the ways to turn a sort off or override it.
t --sort-files hit
t --sort-files --files
t --sort-files --no-sort-files hit
t --sort-files --no-sort-files --files
t --sort none hit
t --sortr none hit
t --sortr none --sort path hit
t --sort path --sortr none --files
t --sort path --sort none --files
t --sortr path --sort path --files
t --sort path --sortr path --files
t --sort created --sort-files --files
t --sortr created --sort-files --files
t --sort-files --sortr path --files
t --sort-files --sort path --files
t --sort path --no-sort-files --files
t --sortr path --no-sort-files --files
t --sort=path --files
t --sortr=path --files
# Not a choice (exit 2).
t --sort bogus hit
t --sortr bogus hit
t --sort Path hit
t --sort '' hit
t --sort path,modified hit

# ---------------------------------------------------------------------------------------
# --sort modified and --sortr modified
# ---------------------------------------------------------------------------------------

# Distinct times, and `m2` and `m4` with the same one: ties keep the walk's order, in both
# directions. The directory is walked in the order the system lists it, the same for both.
timetree() {
  scratch
  file m1 hit
  file m2 hit
  file m3 hit
  file m4 hit
  file d/m5 hit
  file Z hit
  file in.txt hit
  touch -m -d 2020-01-03 "$dir/m1"
  touch -m -d 2020-01-01 "$dir/m2"
  touch -m -d 2020-01-02 "$dir/m3"
  touch -m -d 2020-01-01 "$dir/m4"
  touch -m -d 2020-01-05 "$dir/d/m5"
  touch -m -d 2019-12-31 "$dir/Z"
  touch -m -d 2020-02-01 "$dir/in.txt"
  timetree_atimes
}

# The access times, distinct dates in the future, set again before each binary runs
# (`before_each`): on a `strictatime` mount every read moves an atime to now, so rg's reads
# would reorder what leangrep sorts by.
timetree_atimes() {
  touch -a -d 2099-01-03 "$dir/m1"
  touch -a -d 2099-01-01 "$dir/m2"
  touch -a -d 2099-01-02 "$dir/m3"
  touch -a -d 2099-01-01 "$dir/m4"
  touch -a -d 2099-01-05 "$dir/d/m5"
  touch -a -d 2099-01-04 "$dir/Z"
  touch -a -d 2099-01-06 "$dir/in.txt"
}

timetree
t --sort modified hit
t --sortr modified hit
t --sort modified --files
t --sortr modified --files
t --sort modified -l hit
t --sortr modified -c hit
t --sort modified -n hit
t --sort modified -q hit
t --sort modified hit m1 m2 m3 m4
t --sortr modified hit m1 m2 m3 m4
t --sort modified hit m2 m4
t --sortr modified hit m2 m4
t --sort modified hit m4 m2
t --sortr modified hit m4 m2
t --sort modified --files m3 m1 d
t --sortr modified --files m3 m1 d
t --sort modified -L hit
t_head 2 --sort modified hit
# stdin among the paths: it has no metadata, so it comes after every file when ascending
# and before every file when descending (rg reverses the whole ordering).
t_stdin in.txt --sort modified hit - Z
t_stdin in.txt --sortr modified hit - Z
t_stdin in.txt --sort modified hit Z -
t_stdin in.txt --sortr modified hit Z -
t_stdin in.txt --sort modified hit - m1 m2
t_stdin in.txt --sortr modified -c hit - m1 m2
t_stdin in.txt --sort modified hit -
t_stdin in.txt --sortr modified hit -
# A path that does not exist has no metadata either.
t --sort modified hit nowhere Z m1
t --sortr modified hit nowhere Z m1

# ---------------------------------------------------------------------------------------
# --sort accessed and --sortr accessed
# ---------------------------------------------------------------------------------------

timetree
before_each=timetree_atimes
t --sort accessed hit
t --sortr accessed hit
t --sort accessed --files
t --sortr accessed --files
t --sort accessed -l hit
t --sortr accessed -c hit
t --sort accessed -n hit
t --sort accessed hit m1 m2 m3 m4
t --sortr accessed hit m1 m2 m3 m4
t --sort accessed hit m2 m4
t --sortr accessed hit m2 m4
t --sort accessed --files m3 m1 d
t --sortr accessed --files m3 m1 d
t_stdin in.txt --sort accessed hit - Z
t_stdin in.txt --sortr accessed hit - Z
t_stdin in.txt --sort accessed hit Z -
t_stdin in.txt --sortr accessed hit Z -
# The last of several sort flags wins, whatever its kind.
t --sort modified --sortr accessed hit
t --sortr accessed --sort modified hit
t --sort accessed --sort-files hit
t --sort-files --sortr accessed hit
before_each=
