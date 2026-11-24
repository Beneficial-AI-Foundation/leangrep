# Phase 13 (P13.20): ignore rules and -g globs that globset answers with the three strategies
# that are not Rust's: a basename prefix (`w*`), a basename suffix (`*w`), and a literal at the
# start of a path component (`**/w/...`). Each stands beside the rules that must still win or
# lose against it. The oracle is rg: no expected output is written here (TESTING.md).

scratch
file build.log 'needle
'
file build/out.txt 'needle
'
file src/build.rs 'needle
'
file src/rebuild 'needle
'
file src/buildings/a.c 'needle
'
file src/buildings/a.h 'needle
'
file src/buildings/a.txt 'needle
'
file src/buildings/buildings/c.c 'needle
'
file src/deep/buildings/b.c 'needle
'
file notes~ 'needle
'
file src/notes~ 'needle
'
file src/~notes 'needle
'
file tmp 'needle
'
file tmpfile 'needle
'
file src/tmp/x 'needle
'
file café 'needle
'
file écrit.txt 'needle
'
file été/x.c 'needle
'
file src/été/y.h 'needle
'

# No rules: the list every case below cuts from.
t --files

# A basename prefix; a `!` rule after it wins, before it loses; a directory-only form; an
# anchored form (not a basename rule: a control).
file .ignore 'build*
'
t --files
t -c needle
file .ignore 'build*
!build.rs
'
t --files
file .ignore '!build.rs
build*
'
t --files
file .ignore 'build*/
'
t --files
file .ignore '/build*
'
t --files
file .ignore 'build*
buil*
!buildings
'
t --files

# A basename suffix; with an extension rule beside it; a name equal to the literal.
file .ignore '*~
'
t --files
file .ignore '*~
!src/notes~
'
t --files
file .ignore '*.log
*g
'
t --files
file .ignore 'tmp*
'
t --files
file .ignore '*tmp
'
t --files
file .ignore '*tmp/
'
t --files

# A literal at the start of a component: once in a path, twice, and never.
file .ignore '**/buildings/*.[ch]
'
t --files
t -l needle
file .ignore '**/buildings/*
!**/buildings/*.txt
'
t --files
file .ignore '**/src/**/b.c
**/build?rs
'
t --files
file .ignore '**/nothing/*.c
'
t --files

# Names that are not ASCII.
file .ignore 'é*
'
t --files
file .ignore '*é
'
t --files
file .ignore '**/été/*.[ch]
'
t --files

# The same globs as overrides (-g), where a match keeps a file and `!` drops it; and with
# --iglob, which leaves every glob to its regex (a control).
file .ignore ''
t --files -g 'build*'
t --files -g '!build*'
t --files -g '*~'
t --files -g '!*~' -g '!tmp*'
t --files -g '**/buildings/*.[ch]'
t --files -g '!**/buildings/*.[ch]'
t --files -g 'é*'
t --files --iglob 'BUILD*'
t --files --iglob '!*TMP'
t -c needle -g 'tmp*'
