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
# none lets the walker find such a name in a directory read by Lean's `readDir` (P11.15d adds
# those cases).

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
# No case here lets the walker find such a name in a directory listed by Lean's `readDir`:
# explicit paths only, and directories that are themselves given as roots (UTF-8 children).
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
# UTF-8 names, so no case reaches P11.15d's part of the walk.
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
# is not here: it walks the directory that holds `d\200`, a name that Lean's `readDir` reads as
# U+FFFD (P11.15d).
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
