# Later tier (P11.15a): arguments that are not valid UTF-8 (PLAN.md P11.15a, DECISIONS.md A-18).
# `main`'s arguments arrive with U+FFFD in place of such a byte, so the port reads them from
# `/proc/self/cmdline` (`Os.IO.argsOs`) and carries them as OS strings (`Leangrep.Os`). Every
# argument below was run on rg 15.2.0 before it was written here; each `$'...\377'` is an
# argument holding the byte 0xFF, which is not UTF-8.
#
# What rg does with one: a pattern (`hiargs.rs:1002`) and the values `convert::str` and
# `convert::string` take (`defs.rs:7580-7592`) fail with "not valid UTF-8", exit 2; the three
# separators fail with their own message (`lowargs.rs`); the paths of `-f` and `--ignore-file`
# and the positional paths are not converted. A configuration line that is not UTF-8 is kept as
# an argument (`config.rs`, the Unix branch). A valid argument with U+10FFFF in it (the bytes
# F4 8F BF BF, which the escape of `Os.decode` treats as four escaped bytes) must still be the
# one character it is.
#
# The cases down to the section "P11.15c" below use paths that do not exist, so both binaries
# fail on them whatever they are called. The section P11.15c adds files that exist under a name
# that is not UTF-8, given as a path; every one of them gives its path to rg and the port, and
# none lets the walker find such a name in a directory (the section P11.15d does: it ends the
# file).

HAY='hello
world
'

scratch
file h "$HAY"
file h2 'x
hello
y
hello
'
# One line holding `a`, U+10FFFF and `b`, and a line without it; a line with U+10FF7F (just
# below the escaped range) and one with an accent.
filef astral 'a\xf4\x8f\xbf\xbfb here\nplain\n'
filef u7f 'a\xf4\x8f\xbd\xbfb\n'
filef cafe 'caf\xc3\xa9\n'

# A pattern that is not UTF-8: given first, with -e, after `--`, among several, and not first.
t $'a\377' h
t -- $'a\377' h
t -e $'a\377' h
t -e hello -e $'a\377' h
t -e $'a\377' -e hello h
t -n -i -w $'a\377' h
t -e '' -e $'a\377' h
t -ie$'a\377' h
t --regexp=$'a\377' h
# An empty argument is an argument: the split of the command line must keep it.
t '' h
t -e '' h
t -e '' -e hello h

# Flags whose value `convert::str` or `convert::string` takes.
t --files -g $'*\377*' h
t --files --glob=$'*\377*' h
t --files --iglob $'*\377*' h
t -r $'\377' hello h
t -r$'\377' hello h
t -t $'\377' hello h
t -T $'\377' hello h
t --type-add 'x:*.txt' -t $'x\377' h
t --type-add $'x:*.\377' hello h
t --type-clear $'\377' hello h
t --colors $'match:fg:\377' hello h
t --color $'always\377' hello h
t --sort $'path\377' hello h
t --sortr $'path\377' hello h
t --path-separator $'\377' hello h

# The numbers and sizes call `convert::str` first.
t -m $'1\377' hello h
t -A $'1\377' hello h
t -B $'1\377' hello h
t -C $'1\377' hello h
t -M $'1\377' hello h
t -d $'1\377' hello h
t -j $'1\377' hello h
t --max-filesize $'1\377' hello h
t --dfa-size-limit $'1\377' hello h
t --regex-size-limit $'1\377' hello h

# The three separators have their own message.
t --context-separator $'\377' -A1 hello h2
t --context-separator=$'\377' -A1 hello h2
t --field-match-separator $'\377' -n hello h2
t --field-context-separator $'\377' -n -A1 hello h2
# ... and a separator with escapes for such a byte is fine, as the message says.
t --context-separator '\xff' -A0 hello h2
t --field-match-separator '\xff' -n hello h2

# A configuration line that is not UTF-8 is kept: here it is the pattern, or the value of -e.
filef u 'ab\xffc'
filef ue '-e\nab\xffc\n'
filef um '--max-count\n1\xff\n'
filef ug '--files\n--glob\n*\xff*\n'
filef ugood 'hello\n'
t_env RIPGREP_CONFIG_PATH=u hello h
t_env RIPGREP_CONFIG_PATH=u hello h2
t_env RIPGREP_CONFIG_PATH=u -e hello h
t_env RIPGREP_CONFIG_PATH=ue hello h
t_env RIPGREP_CONFIG_PATH=um hello h
t_env RIPGREP_CONFIG_PATH=ug h
t_env RIPGREP_CONFIG_PATH=u --no-config hello h
t_env RIPGREP_CONFIG_PATH=ugood h

# Paths are not converted: these do not exist, and both binaries say so (exit 2), or, for an
# ignore file, go on after saying so.
t hello -- $'nofile\377'
t hello h $'nofile\377'
t -f $'nofile\377' h
t --ignore-file $'nofile\377' hello h
t --files $'\377'

# A valid argument with U+10FFFF in it is that one character, and a pattern, a glob, a
# replacement or a separator made of it works: a file holds it and the output has its bytes.
t $'a\364\217\277\277b' astral
t -e $'a\364\217\277\277b' astral
t -F $'a\364\217\277\277b' astral
t -w $'a\364\217\277\277b' astral
t -i $'A\364\217\277\277B' astral
t -v -e $'a\364\217\277\277b' astral
t -c -e $'\364\217\277\277' astral
t -o -e $'\364\217\277\277' astral
t -o -r $'<\364\217\277\277>' a astral
t -n --field-match-separator $'\364\217\277\277' a astral
t -n -A1 --field-context-separator $'\364\217\277\277' a astral
t --context-separator $'\364\217\277\277' -A0 -e a -e plain astral
t --files -g $'*\364\217\277\277*' astral
t --files --iglob $'*\364\217\277\277*' astral
t --files -g $'!*\364\217\277\277*' astral
# U+10FF7F is a valid character just below the escaped range: it is itself.
t $'a\364\217\275\277b' u7f
t -o $'\364\217\275\277' u7f
# Other valid arguments of more than one byte.
t -o $'\303\251' cafe
t -o $'caf\303\251' cafe
t -i $'CAF\303\211' cafe
# Where U+10FFFF is not what the flag wants, the error is the flag's own.
t -A $'1\364\217\277\277' hello h
t --path-separator $'\364\217\277\277' hello h
t -t $'x\364\217\277\277' hello h
t --sort $'path\364\217\277\277' hello h
# In the configuration file.
filef uastral 'a\xf4\x8f\xbf\xbfb\n'
filef uastral2 '-e\na\xf4\x8f\xbf\xbfb\n'
t_env RIPGREP_CONFIG_PATH=uastral astral
t_env RIPGREP_CONFIG_PATH=uastral2 astral

# ---- P11.15c: paths given on the command line (PLAN.md P11.15c, DECISIONS.md A-18, D-030) ----
# A file whose name is not UTF-8, given as an argument. Every command below was run on rg 15.2.0
# before it was written here, and printed what is compared (exit 0 or 1 and, except for the
# failures kept on purpose, real output). The names:
#   foo\377bar        one byte that is not UTF-8 (rgtest `r210`)
#   a<U+10FFFF>b.txt  a valid name with U+10FFFF in it (four escape characters in an OS string)
# No case of this section lets the walker find such a name in a directory (the section P11.15d
# does): explicit paths only, and directories that are themselves given as roots.
BAD=$'foo\377bar'
AST=$'a\364\217\277\277b.txt'
scratch
file "$BAD" 'hello bad
world
'
file "$AST" 'hello astral
world
'
file ok 'hello ok
'
t hello "$BAD"
t -H hello "$BAD"
t -n hello "$BAD"
t -l hello "$BAD"
t -c hello "$BAD"
t -H -c hello "$BAD"
t --count --with-filename hello "$BAD"
t_timed --json hello "$BAD"
t --vimgrep hello "$BAD"
t --color always -H hello "$BAD"
t --color always -H -n --heading hello "$BAD"
t -H --heading hello "$BAD"
t --null -H hello "$BAD"
t --null -l hello "$BAD"
t -H -b -o hello "$BAD"
t --files "$BAD"
t --files --null "$BAD"
t -H -r X hello "$BAD"
t -H -g '*bar' hello "$BAD"
t_timed --stats -H hello "$BAD"
t -H hello "$BAD" ok
t -H hello ok "$BAD" ok "$BAD"
t -c hello "$BAD" ok
t -L -H hello "$BAD"
t --no-ignore -H hello "$BAD"
t --hidden -H hello "$BAD"
t -H nomatch "$BAD"
t_timed -H --json nomatch "$BAD"
t_timed --json -A1 hello "$BAD" ok
t --sort path -H hello "$BAD" ok

# The same with U+10FFFF in the name: valid UTF-8, so the JSON path is `text`, and the printed
# bytes are the four bytes of the character.
t hello "$AST"
t -H hello "$AST"
t -l hello "$AST"
t_timed --json hello "$AST"
t --vimgrep hello "$AST"
t --files "$AST"
t --null -H hello "$AST" "$BAD"
t_timed --json hello "$AST" "$BAD"
t -c hello "$AST" ok
t --color always -H hello "$AST"
t -L -H hello "$AST"

# Times come from the metadata of the path: the file with the bad name is the older of the two,
# so `--sort modified` lists it first and `--sortr modified` last.
scratch
file "$BAD" 'hello bad
'
file ok 'hello ok
'
touch -d @1000000000 "$dir/$BAD"
touch -d @2000000000 "$dir/ok"
t --sort modified -H hello "$BAD" ok
t --sortr modified -H hello "$BAD" ok
t --sort accessed -H hello "$BAD" ok
t --sortr accessed -H hello "$BAD" ok
t_timed --sort modified --json hello "$BAD" ok

# A directory with such a name given as a root. Its children are listed (by `Os.IO.readDir`,
# because Lean's `readDir` cannot open the directory) and found by their own UTF-8 names.
DIR=$'d\200'
ASTDIR=$'d\364\217\277\277'
scratch
mkdir "$dir/$DIR" "$dir/$DIR/sub" "$dir/$ASTDIR"
file "$DIR/a.txt" 'hello a
'
file "$DIR/b.txt" 'nothing
'
file "$DIR/sub/c.txt" 'hello c
'
file "$ASTDIR/x.txt" 'hello x
'
t hello "$DIR"
t -H hello "$DIR"
t -c hello "$DIR"
t -l hello "$DIR"
t -L hello "$DIR"
t --files "$DIR"
t_timed --json hello "$DIR"
t --path-separator '#' hello "$DIR"
t -n --heading hello "$DIR"
t --color always hello "$DIR"
t --null -l hello "$DIR"
t -g '*.txt' hello "$DIR"
t -t all hello "$DIR"
t --max-depth 1 hello "$DIR"
t --hidden --no-ignore hello "$DIR"
t hello "$DIR/sub"
t hello "$DIR/a.txt"
t hello "$ASTDIR"
t --files "$ASTDIR"
t_timed --json hello "$ASTDIR"
t hello "$DIR" "$ASTDIR" "$DIR/a.txt"

# A link with such a name, to a file and to a directory, as a root: roots are followed.
scratch
mkdir "$dir/$DIR"
file "$DIR/a.txt" 'hello a
'
file ok 'hello ok
'
ln -s ok "$dir/"$'lf\200'
ln -s "$DIR" "$dir/"$'ld\200'
t hello $'lf\200'
t -H hello $'lf\200'
t_timed --json hello $'lf\200'
t hello $'ld\200'
t --files $'ld\200'
t hello $'ld\200' ok

# `-f` and `--ignore-file` with a path of that kind, and the configuration file. The ignore
# files apply to the walk of `src`, whose name is UTF-8 (explicit file paths are never ignored).
scratch
file h 'hello
world
world
'
file src/a.txt 'hello a
'
file src/b.log 'hello b
'
filef $'pat\377' 'hello\n'
filef $'pat\364\217\277\277' 'world\n'
filef $'ign\377' '*.txt\n'
filef $'ign\364\217\277\277' '*.log\n'
filef $'rc\377' '--count\n'
filef $'rc\364\217\277\277' '-n\n--no-heading\n'
t -f $'pat\377' h
t -f $'pat\364\217\277\277' h
t -f $'pat\377' -f $'pat\364\217\277\277' h
t -f $'pat\377' -c h
t --file=$'pat\377' h
t --ignore-file $'ign\377' hello src
t --ignore-file $'ign\377' --files src
t --ignore-file $'ign\364\217\277\277' hello src
t --ignore-file $'ign\377' --ignore-file $'ign\364\217\277\277' --files src
t_env $'RIPGREP_CONFIG_PATH=rc\377' hello h
t_env $'RIPGREP_CONFIG_PATH=rc\377' hello h src/a.txt
t_env $'RIPGREP_CONFIG_PATH=rc\377' --no-config hello h
t_env $'RIPGREP_CONFIG_PATH=rc\364\217\277\277' hello h
t_env $'RIPGREP_CONFIG_PATH=rc\364\217\277\277' hello h src/a.txt
t_env $'RIPGREP_CONFIG_PATH=nofile\377' hello h
t_env $'RIPGREP_CONFIG_PATH=nofile\364\217\277\277' hello h
t_env RIPGREP_CONFIG_PATH= hello h

# A valid name with U+10FFFF in it found by the walker (not given as a path). It is four escape
# characters in an OS string, but Lean's `readDir` hands it over as the one character, so the
# walker turns it into the OS string (`Walkdir.push`) and every consumer reads its bytes: this
# worked before the OS layer, and the cases guard that it still does (the glob, the ignore
# files, `--max-filesize`, `-L`'s loop check, the sort). The scratch directory holds only valid
# UTF-8 names. (Since P11.15d the walker lists every directory itself, so the names are
# the shim's; the cases are the same guard.)
AST=$'a\364\217\277\277b.txt'
ASTBIG=$'big\364\217\277\277.txt'
ASTDIR=$'d\364\217\277\277'
scratch
file "sub/$AST" 'hello astral
'
file sub/plain.txt 'hello plain
'
file "sub/$ASTBIG" 'hello big
xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx
'
file "$ASTDIR/ignored.txt" 'hello ignored
'
file "$ASTDIR/kept.txt" 'hello kept
'
file "$ASTDIR/.gitignore" 'ignored.txt
'
file "$ASTDIR/inner/$AST" 'hello inner astral
'
ln -s sub "$dir/"$'l\364\217\277\277'
ln -s "sub/$AST" "$dir/"$'f\364\217\277\277'
t hello sub
t -H hello sub
t --files sub
t_timed --json hello sub
t -c hello sub
t -l hello sub
t --vimgrep hello sub
t --null -l hello sub
t --path-separator '#' hello sub
t --sort path hello sub
t --sortr path hello sub
t --sort path --files sub
t --sortr path --files sub
t -g $'*\364\217\277\277*' --files sub
t -g $'!*\364\217\277\277*' --files sub
t -g "$AST" --files sub
t -g "sub/$AST" --files sub
t --iglob $'*\364\217\277\277B*' --files sub
t -g '*.txt' hello sub
t -t all hello sub
t --max-filesize 30 hello sub
t --max-filesize 30 --files sub
t hello "$ASTDIR"
t --files "$ASTDIR"
t --files --no-ignore "$ASTDIR"
t -L hello sub "$ASTDIR"
t hello
t --files
t -L --files
t_timed --json hello
t --sort path --files
t -g $'*\364\217\277\277*' --files
t hello $'l\364\217\277\277'
t -L hello $'l\364\217\277\277'
t hello $'f\364\217\277\277'
t -H hello $'f\364\217\277\277'
t --hidden hello "$ASTDIR"
file .gitignore "$AST
"
mkdir "$dir/.git"
t --files
t --files sub
t hello
file .gitignore $'*\364\217\277\277*\n'
t --files
t --files sub "$ASTDIR"
t hello

# A directory with a name that is not UTF-8, given as a root, in a repository: the ignore files
# above it (`.gitignore` of the directory that holds it: `addParents`' `canonicalize`) and inside
# it (`addChild`), `-L` through a link inside it and through a link to it (`checkLoop`),
# `--sort`/`--sortr` over its UTF-8 children, `--max-filesize` and globs. `t --files` with no path
# walks the directory that holds `d\200` (the end of this section: P11.15d).
DIR=$'d\200'
scratch
mkdir "$dir/.git" "$dir/$DIR" "$dir/$DIR/sub"
file .gitignore '*.log
'
file "$DIR/a.txt" 'hello a
'
file "$DIR/b.log" 'hello b
'
file "$DIR/c.txt" 'hello c
'
file "$DIR/.gitignore" 'c.txt
'
file "$DIR/sub/d.txt" 'hello d
'
file "$DIR/sub/e.log" 'hello e
'
file "$DIR/big.txt" 'hello big
xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx
'
ln -s sub "$dir/$DIR/lnk"
ln -s "$DIR" "$dir/"$'l\200'
t hello "$DIR"
t --files "$DIR"
t --no-ignore --files "$DIR"
t --no-ignore-parent --files "$DIR"
t --no-ignore-vcs --files "$DIR"
t -L --files "$DIR"
t -L hello "$DIR"
t -L --files $'l\200'
t --files $'l\200'
t --sort path --files "$DIR"
t --sortr path --files "$DIR"
t --max-filesize 20 --files "$DIR"
t --max-filesize 20 hello "$DIR"
t -g '*.txt' --files "$DIR"
t -g '**/d.txt' --files "$DIR"
t -g 'a*' --files "$DIR"
t -L -g '*.txt' --files "$DIR"
# From the directory that holds it, the walk enters `d\200` itself (the walker lists every
# directory through the shim since P11.15d, so the two ways of reaching it agree).
t --files
t hello
t -L --files
t -L hello
t --sort path --files
t --sortr path --files
t --max-filesize 20 --files
t --max-filesize 20 hello
t -g '*.txt' --files
t --no-ignore --files

# ---- P11.15d: names found by the walker (PLAN.md P11.15d, DECISIONS.md D-030) ----
# The walker lists every directory through the shim (`Os.IO.readDirEntries`), so a name that is not
# UTF-8 is found, printed, matched, ignored and sorted as rg does it. Every command below was run
# on rg 15.2.0 before it was written here, through a wrapper that logged its exit code and the size
# of its output: each case prints something and exits 0 or 1, except the ones marked as errors
# (the message is stderr, which the harness only compares for presence). The names:
#   foo\377bar        one byte that is not UTF-8 (rgtest `r210`, `notutf8`)
#   sub/a\200.txt     a continuation byte, in a directory
#   a<U+10FFFF>b.txt  a valid name that the escape of `Os.decode` writes as four characters
# `x\200`, `xé` and `x<U+10FFFF>` are the names whose order is not that of the escaped strings:
# the byte 0x80 sorts below `é` (C3 A9), and U+10FFFF (F4 8F BF BF) sorts below the byte 0xFF.
BAD=$'foo\377bar'
A80=$'a\200.txt'
AST=$'a\364\217\277\277b.txt'

# The walk of the plan: `ok`, `foo\377bar`, `sub/a\200.txt` (and `sub/b.txt`).
scratch
file ok 'hello ok
'
file "$BAD" 'hello bad
world
'
file "sub/$A80" 'hello sub bad
'
file sub/b.txt 'hello sub b
'
t hello
t -n hello
t -H hello
t --files
t --files --sort path
t --files --sortr path
t --sort path hello
t --sortr path hello
t_timed --json hello
t_timed --json --stats hello
t -l hello
t -c hello
t --count-matches hello
t --vimgrep hello
t --null -l hello
t --heading hello
t --heading -n hello
t --color always hello
t --color always --files
t_timed --stats hello
t -o hello
t -b hello
t -r X hello
t --files -0
t -g '*.txt' --files
t -g '*.txt' hello
t -g 'foo*' --files
t -g 'foo*' hello
t -g '!foo*' --files
t --iglob 'FOO*' --files
t --iglob 'SUB/A?.TXT' --files
t -g 'sub/*' --files
t -g '**/a?.txt' --files
t -g '[a-z]*.txt' --files
t -g '*' --files
t -g 'foo?bar' --files
t -g 'foo[!a-z]bar' --files
t --type-add 'tx:*.txt' -t tx --files
t --type-add 'tx:*.txt' -T tx --files
t --type-add 'fb:foo?bar' -t fb --files
t --max-filesize 13 --files
t --max-filesize 13 hello
t --hidden --files
t --files sub
t hello sub
t hello .
t --files .
t --files ./
t hello ./sub/
t --files --no-ignore --sort path

# The same, with the names in a directory that is not the root: a name that is not UTF-8 found
# below one that is not UTF-8 either (`d\200/b\377.txt`), and `-L`/`--max-depth`.
scratch
file ok 'hello ok
'
file $'d\200/b\377.txt' 'hello nested
'
file $'d\200/in/c\377' 'hello deeper
'
file $'d\200/in/d.txt' 'hello d
'
file $'e\377/x.txt' 'hello e
'
t hello
t --files
t --files --sort path
t --files --sortr path
t --sort path hello
t --sortr path hello
t_timed --json hello
t --max-depth 1 --files
t --max-depth 2 --files
t --max-depth 1 hello
t --files -g '*.txt'
t --files -g '**/in/**'
t --files -g '**/c*'
t --files -g '!**/in'
t --files -g 'd?/*'

# Order. Sorted by file name the walker orders each directory by bytes, and `--sortr path`
# (`Path::cmp`) compares the bytes of each component. `x\200` is below `xé` by bytes and above it
# as an escaped string, so a port that sorted the strings gets these wrong.
scratch
for n in xa $'x\200' $'x\303\251' $'x\364\217\277\277' $'x\360\237\230\200' $'x\377' $'x\177'; do
  file "$n.txt" "hello $n
"
done
t --files
t --files --sort path
t --files --sortr path
t --sort path hello
t --sortr path hello
t --sort path -l hello
t --sortr path -l hello
t_timed --json --sort path hello
# The same names as directories, one level down: `Path::cmp` compares component by component.
scratch
for n in xa $'x\200' $'x\303\251' $'x\364\217\277\277' $'x\377'; do
  file "$n/n.txt" "hello $n
"
  file "$n/m.txt" "hello m $n
"
done
t --files
t --files --sort path
t --files --sortr path
t --sort path hello
t --sortr path hello
t --sortr path -l hello
# Names that differ only after a byte that is not UTF-8, and a name that is a prefix of another.
scratch
for n in $'p\200' $'p\200a' $'p\200\200' $'p' $'p\303' $'p\303\251' $'p\377'; do
  file "$n" "hello $n
"
done
t --files --sort path
t --files --sortr path
t --sort path hello
t --sortr path hello

# Ignore files that name such files, in a repository (`.git/`): `.gitignore` (and `.ignore`,
# `.rgignore`, `--ignore-file`) lines are bytes, and a name that is not UTF-8 matches a line
# made of the same bytes.
scratch
mkdir "$dir/.git"
file ok 'hello ok
'
file "$BAD" 'hello bad
'
file "sub/$A80" 'hello sub bad
'
file sub/b.txt 'hello sub b
'
file "$AST" 'hello astral
'
filef .gitignore 'foo\xffbar\n'
t --files
t hello
t --no-ignore --files
t --no-ignore-vcs --files
filef .gitignore 'foo?bar\n'
t --files
filef .gitignore 'foo*\n'
t --files
t hello
filef .gitignore '*.txt\n'
t --files
filef .gitignore '*.txt\n!a?.txt\n'
t --files
filef .gitignore 'sub/\n'
t --files
filef .gitignore '/foo*\n'
t --files
filef .gitignore 'a\xf4\x8f\xbf\xbfb.txt\n'
t --files
filef .gitignore '*\xf4\x8f\xbf\xbf*\n'
t --files
t hello
filef .gitignore 'sub/a\x80.txt\n'
t --files
filef .gitignore 'a\x80.txt\n'
t --files
filef .gitignore '[a]\x80.txt\n'
t --files
filef .gitignore '*\x80.txt\n'
t --files
rm "$dir/.gitignore"
filef .ignore 'foo\xffbar\n'
t --files
t --no-ignore --files
rm "$dir/.ignore"
filef .rgignore 'foo\xffbar\n'
t --files
rm "$dir/.rgignore"
filef sub/.gitignore 'a\x80.txt\n'
t --files
t hello
filef sub/.gitignore '*\x80*\n'
t --files
rm "$dir/sub/.gitignore"
filef ig 'foo\xffbar\n'
t --ignore-file ig --files
filef .git/info/exclude 'foo\xffbar\n'
t --files
t --no-ignore-exclude --files
rm "$dir/.git/info/exclude"
# A directory named by a pattern, in the root and below.
mkdir "$dir/$(printf 'dd\200')"
file $'dd\200/in' 'hello in dd
'
filef .gitignore 'dd\x80/\n'
t --files
filef .gitignore 'dd\x80\n'
t --files
filef .gitignore 'dd*/\n!dd\x80/in\n'
t --files
# A pattern of one escape in the `.gitignore` of the directory that holds the name, found by the walker.
mkdir "$dir/nest"
file $'nest/q\200' 'hello q
'
file nest/r.txt 'hello r
'
filef nest/.gitignore 'q\x80\n'
rm "$dir/.gitignore"
t --files
t hello
# A global gitignore that lists it.
filef g 'foo\xffbar\n'
mkdir -p "$dir/.xdg/git"
filef .xdg/git/ignore 'foo\xffbar\n'
t_env "XDG_CONFIG_HOME=$dir/.xdg" --files
t_env "XDG_CONFIG_HOME=$dir/.xdg" --no-ignore-global --files
t_env "XDG_CONFIG_HOME=$dir/.xdg" hello

# `-L` through a link that has such a name, a link loop, and a link that does not resolve.
scratch
file ok 'hello ok
'
file "sub/$A80" 'hello sub bad
'
file sub/b.txt 'hello sub b
'
ln -s sub "$dir/"$'l\200'
ln -s "sub/$A80" "$dir/"$'k\377'
t --files
t hello
t -L --files
t -L hello
t -L --files --sort path
t -L --sortr path hello
t_timed -L --json hello
t -L -g '*.txt' --files
t -L -g 'l?/*' --files
t -L --max-depth 1 --files
ln -s . "$dir/"$'loop\377'
# A loop is an error message and exit 2 in both binaries; the other entries are still printed.
t -L --files
t -L hello
t -L --files --sort path
ln -s nowhere "$dir/"$'dang\377'
t --files
t -L --files
t -L hello
t -L --no-messages --files

# `--max-filesize` over such names (`skip_filesize` stats `ent.path()`).
scratch
file "$BAD" 'hello bad
xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx
'
file "sub/$A80" 'hello small
'
file "$AST" 'hello astral
xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx
'
t --max-filesize 30 --files
t --max-filesize 30 hello
t --max-filesize 30 -c hello
t --max-filesize 10K --files
t --max-filesize 30 --files --sort path
t --max-filesize 1 --files

# A directory that cannot be read: its name is in the message, and the rest of the walk goes on.
scratch
file ok 'hello ok
'
file $'u\377/x.txt' 'hello hidden
'
file z 'hello z
'
chmod 000 "$dir/"$'u\377'
t --files
t hello
t --files --sort path
t --no-messages --files
chmod 755 "$dir/"$'u\377'

# A name that is a valid U+10FFFF: walked, sorted next to bytes (it is below the byte 0xFF and
# above the byte 0xF0), matched by a glob and ignored.
scratch
mkdir "$dir/.git"
file "$AST" 'hello astral
'
file $'a\377b.txt' 'hello ff
'
file $'a\360b.txt' 'hello f0
'
file $'a\364b.txt' 'hello f4
'
t --files
t hello
t --files --sort path
t --files --sortr path
t --sort path hello
t -g $'a\364\217\277\277*' --files
t -g 'a?b.txt' --files
t -g 'a????b.txt' --files
t -g '*.txt' --files
filef .gitignore 'a\xf4\x8f\xbf\xbfb.txt\n'
t --files
filef .gitignore 'a\xffb.txt\n'
t --files
filef .gitignore 'a?b.txt\n'
t --files

# The paths that git's configuration and the environment name (`var_os`: `HOME`, `XDG_CONFIG_HOME`,
# `GIT_CONFIG_GLOBAL`, `GIT_CONFIG_SYSTEM`) and the `core.excludesFile` a configuration holds
# (text: it must be UTF-8, and a value that is not falls through to the next file).
scratch
mkdir "$dir/.git"
file a.txt 'hello a
'
file b.txt 'hello b
'
file c.log 'hello c
'
XB=$'xdg\377'
XA=$'xdg\364\217\277\277'
mkdir -p "$dir/$XB/git" "$dir/$XA/git"
file "$XB/git/ignore" 'a.txt
'
file "$XA/git/ignore" '*.log
'
# The default `$XDG_CONFIG_HOME/git/ignore`.
t_env "XDG_CONFIG_HOME=$dir/$XB" --files
t_env "XDG_CONFIG_HOME=$dir/$XB" hello
t_env "XDG_CONFIG_HOME=$dir/$XB" --no-ignore-global --files
t_env "XDG_CONFIG_HOME=$dir/$XA" --files
t_env "XDG_CONFIG_HOME=$dir/$XA" hello
t_env "XDG_CONFIG_HOME=$dir/$XA" --no-ignore-global --files
# `$XDG_CONFIG_HOME/git/config` holding `core.excludesFile`, as a path that is UTF-8 and as one
# that is not (the second falls through to the default, `git/ignore`).
file ex-b 'b.txt
'
file ex-c 'c.log
'
file $'ex\364\217\277\277' 'a.txt
'
file "$XB/git/config" "[core]
	excludesFile = $dir/ex-b
"
file "$XA/git/config" "[core]
	excludesFile = $dir/ex-c
"
t_env "XDG_CONFIG_HOME=$dir/$XB" --files
t_env "XDG_CONFIG_HOME=$dir/$XA" --files
filef "$XB/git/config" "[core]\n\texcludesFile = $dir/ex\\xff\n"
t_env "XDG_CONFIG_HOME=$dir/$XB" --files
file "$XB/git/config" "[core]
	excludesFile = $dir/ex"$'\364\217\277\277'"
"
t_env "XDG_CONFIG_HOME=$dir/$XB" --files
t_env "XDG_CONFIG_HOME=$dir/$XB" hello
# `GIT_CONFIG_GLOBAL` and `GIT_CONFIG_SYSTEM`, at paths that are not UTF-8.
GB=$'gc\377'
GA=$'gc\364\217\277\277'
file "$GB" "[core]
	excludesFile = $dir/ex-b
"
file "$GA" "[core]
	excludesFile = $dir/ex-c
"
t_env "GIT_CONFIG_GLOBAL=$dir/$GB" --files
t_env "GIT_CONFIG_GLOBAL=$dir/$GB" hello
t_env "GIT_CONFIG_GLOBAL=$dir/$GA" --files
t_env "GIT_CONFIG_SYSTEM=$dir/$GB" --files
t_env "GIT_CONFIG_SYSTEM=$dir/$GA" --files
t_env "GIT_CONFIG_GLOBAL=$dir/$GB" --no-ignore-global --files
# `HOME`: `$HOME/.gitconfig`, `$HOME/.config/git/ignore`, and `~` in `core.excludesFile`
# (`expand_tilde` takes the lossy text of `$HOME`: a byte that is not UTF-8 becomes U+FFFD there).
HB=$'home\377'
HA=$'home\364\217\277\277'
mkdir -p "$dir/$HB/.config/git" "$dir/$HA/.config/git"
file "$HB/.config/git/ignore" 'a.txt
'
file "$HA/.config/git/ignore" '*.log
'
t_env "HOME=$dir/$HB" --files
t_env "HOME=$dir/$HA" --files
t_env "HOME=$dir/$HA" hello
file "$HB/.gitconfig" "[core]
	excludesFile = $dir/ex-b
"
file "$HA/.gitconfig" "[core]
	excludesFile = $dir/ex-c
"
t_env "HOME=$dir/$HB" --files
t_env "HOME=$dir/$HA" --files
file "$HB/ign" 'b.txt
'
file "$HA/ign" 'b.txt
'
file "$HB/.gitconfig" '[core]
	excludesFile = ~/ign
'
file "$HA/.gitconfig" '[core]
	excludesFile = ~/ign
'
t_env "HOME=$dir/$HB" --files
t_env "HOME=$dir/$HA" --files
t_env "HOME=$dir/$HA" --no-ignore-global --files
# An empty value is the same as none.
t_env "XDG_CONFIG_HOME=" --files
t_env "GIT_CONFIG_GLOBAL=" --files

# The working directory has such a name (`current_dir()`), with a global gitignore rooted there
# and paths given both relative and absolute.
scratch
CB=$'cw\377'
CA=$'cw\364\217\277\277'
mkdir -p "$dir/.xdg/git"
file .xdg/git/ignore '/a.txt
*.log
'
for c in "$CB" "$CA"; do
  mkdir -p "$dir/$c/.git" "$dir/$c/sub"
  file "$c/a.txt" 'hello a
'
  file "$c/b.txt" 'hello b
'
  file "$c/x.log" 'hello x
'
  file "$c/sub/c.txt" 'hello c
'
done
for c in "$CB" "$CA"; do
  cwd=$c
  t_env "XDG_CONFIG_HOME=$dir/.xdg" --files
  t_env "XDG_CONFIG_HOME=$dir/.xdg" hello
  t_env "XDG_CONFIG_HOME=$dir/.xdg" --files .
  t_env "XDG_CONFIG_HOME=$dir/.xdg" --files "$dir/$c"
  t_env "XDG_CONFIG_HOME=$dir/.xdg" hello "$dir/$c"
  t_env "XDG_CONFIG_HOME=$dir/.xdg" hello "$dir/$c/sub"
  t_env "XDG_CONFIG_HOME=$dir/.xdg" --no-ignore-global --files "$dir/$c"
  t --files
  t --files "$dir/$c"
  t --files --sort path "$dir/$c"
  t_timed --json hello "$dir/$c"
done
unset cwd

# A linked worktree (`.git` is a file) whose git directory has a name that is not plain text:
# `resolve_git_commondir` reads the `gitdir:` line of `.git` and the `commondir` file as text
# (`BufRead::lines`: a byte that is not UTF-8 is an I/O error, the rest of the walk goes on), and
# the path they give is an OS string. U+10FFFF is valid text and four escapes as an OS string; a
# port that kept the one character would look for the byte 0xFF and never find `info/exclude`.
# Found by a probe (the line was `String`, not an OS string); the case file has the absolute and
# the relative `commondir`, and the error.
G=$'g\364\217\277\277'
scratch
mkdir -p "$dir/$G/wt1" "$dir/$G/common/info"
file a.txt 'hello a
'
file b.txt 'hello b
'
file "$G/common/info/exclude" 'a.txt
'
file "$G/wt1/commondir" '../common
'
file .git "gitdir: $dir/$G/wt1
"
t --files
t hello
t --no-ignore-exclude --files
t --no-ignore --files
file "$G/wt1/commondir" "$dir/$G/common
"
t --files
t hello
t --no-ignore-vcs --files
H=$'h\377'
scratch
mkdir -p "$dir/$H/wt1" "$dir/$H/common/info"
file a.txt 'hello a
'
file b.txt 'hello b
'
file "$H/common/info/exclude" 'a.txt
'
file "$H/wt1/commondir" '../common
'
file .git "gitdir: $dir/$H/wt1
"
# The first line of `.git` is not UTF-8: an error message on stderr, and nothing is excluded.
t --files
t hello
