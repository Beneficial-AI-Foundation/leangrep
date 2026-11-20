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
# Not here: a file that exists under a name that is not UTF-8, given as a path or found by the
# walker (P11.15c and P11.15d add those cases to this file). The paths below do not exist, so
# both binaries fail on them whatever they are called.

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
