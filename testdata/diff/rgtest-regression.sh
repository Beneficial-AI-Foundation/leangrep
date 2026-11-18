# Ported from reference/ripgrep/tests/regression.rs. One `scratch` block per rgtest!,
# named in a comment. The expected output is not copied: real rg is the oracle.
# See TESTING.md ("Porting ripgrep's integration tests").
SHERLOCK='For the Doctor Watsons of this world, as opposed to the Sherlock
Holmeses, success in the province of detective work must always
be, to a very large extent, the result of luck. Sherlock Holmes
can extract a clew from a wisp of straw or a flake of cigar ash;
but Doctor Watson has to have it taken out for him and dusted,
and exhibited clearly, with a label attached.
'

# rgtest!(r16)
scratch
mkdir "$dir/.git" "$dir/ghi"
mkdir -p "$dir/def/ghi"
file .gitignore 'ghi/'
file ghi/toplevel.txt 'xyz'
file def/ghi/subdir.txt 'xyz'
t xyz

# rgtest!(r25)
scratch
mkdir "$dir/.git"
file .gitignore '/llvm/'
file src/llvm/foo 'test'
t test
t_in src test

# rgtest!(r30)
scratch
file .gitignore 'vendor/**
!vendor/manifest'
file vendor/manifest 'test'
t test

# rgtest!(r49)
scratch
file .gitignore 'foo/bar'
file test/foo/bar/baz 'test'
t xyz

# rgtest!(r50)
scratch
file .gitignore 'XXX/YYY/'
file abc/def/XXX/YYY/bar 'test'
file ghi/XXX/YYY/bar 'test'
t xyz

# rgtest!(r64)
scratch
file dir/abc ''
file foo/abc ''
t --files foo

# rgtest!(r65)
scratch
mkdir "$dir/.git"
file .gitignore 'a/'
file a/foo 'xyz'
file a/bar 'xyz'
t xyz

# rgtest!(r67)
scratch
mkdir "$dir/.git"
file .gitignore '/*
!/dir'
file foo/bar 'test'
file dir/bar 'test'
t test

# rgtest!(r87)
scratch
mkdir "$dir/.git"
file .gitignore 'foo
**no-vcs**'
file foo 'test'
t test

# rgtest!(r90)
scratch
mkdir "$dir/.git"
file .gitignore '!.foo'
file .foo 'test'
t test

# rgtest!(r93)
scratch
file foo '192.168.1.1'
t '(\d{1,3}\.){3}\d{1,3}'

# rgtest!(r99)
scratch
file foo1 'test'
file foo2 'zzz'
file bar 'test'
t -j1 --heading test

# rgtest!(r105_part2)
scratch
file foo 'zztest'
t --column test

# rgtest!(r127)
scratch
mkdir "$dir/.git"
file .gitignore 'foo/sherlock
'
file foo/sherlock "$SHERLOCK"
file foo/watson "$SHERLOCK"
t Sherlock

# rgtest!(r128)
scratch
filef foo '01234567\x0b\n\x0b\n\x0b\n\x0b\nx'
t -n x

# rgtest!(r131)
scratch
mkdir "$dir/.git"
file .gitignore 'TopÑapa'
file TopÑapa 'test'
t test

# rgtest!(r137)
scratch
file sherlock "$SHERLOCK"
ln -s "$dir/sherlock" "$dir/sym1"
ln -s "$dir/sherlock" "$dir/sym2"
t -j1 Sherlock ./ sym1 sym2

# rgtest!(r156)
scratch
file testcase.txt '#parse('"'"'widgets/foo_bar_macros.vm'"'"')
#parse ( '"'"'widgets/mobile/foo_bar_macros.vm'"'"' )
#parse ("widgets/foobarhiddenformfields.vm")
#parse ( "widgets/foo_bar_legal.vm" )
#include( '"'"'widgets/foo_bar_tips.vm'"'"' )
#include('"'"'widgets/mobile/foo_bar_macros.vm'"'"')
#include ("widgets/mobile/foo_bar_resetpw.vm")
#parse('"'"'widgets/foo-bar-macros.vm'"'"')
#parse ( '"'"'widgets/mobile/foo-bar-macros.vm'"'"' )
#parse ("widgets/foo-bar-hiddenformfields.vm")
#parse ( "widgets/foo-bar-legal.vm" )
#include( '"'"'widgets/foo-bar-tips.vm'"'"' )
#include('"'"'widgets/mobile/foo-bar-macros.vm'"'"')
#include ("widgets/mobile/foo-bar-resetpw.vm")
'
t -N '#(?:parse|include)\s*\(\s*(?:"|'"'"')[./A-Za-z_-]+(?:"|'"'"')' testcase.txt

# rgtest!(r184)
scratch
file .gitignore '.*'
file foo/bar/baz 'test'
t test
t_in ./foo/bar test

# rgtest!(r199)
scratch
file foo 'tEsT'
t --smart-case '\btest\b'

# rgtest!(r206)
scratch
file foo/bar.txt 'test'
t test -g '*.txt'

# rgtest!(r229)
scratch
file foo 'economie'
t -S '[E]conomie'

# rgtest!(r251)
scratch
file foo 'привет
Привет
ПрИвЕт'
t -i 'привет'

# rgtest!(r256)
scratch
file bar/baz 'test'
ln -s "$dir/bar" "$dir/foo"
t test foo

# rgtest!(r256_j1)
scratch
file bar/baz 'test'
ln -s "$dir/bar" "$dir/foo"
t -j1 test foo

# rgtest!(r270)
scratch
file foo '-test'
t -e -test

# rgtest!(r279)
scratch
file foo 'test'
t -q test

# rgtest!(r405)
scratch
file foo/bar/file1.txt 'test'
file bar/foo/file2.txt 'test'
t -g '!/foo/**' test

# rgtest!(r451_only_matching_as_in_issue)
scratch
file digits.txt '1 2 3
'
t --only-matching '[0-9]+' digits.txt

# rgtest!(r451_only_matching)
scratch
file digits.txt '1 2 3
123
'
t --only-matching --column '[0-9]' digits.txt

# rgtest!(r483_matching_no_stdout)
scratch
file file.py ''
t --quiet --files --glob '*.py'

# rgtest!(r483_non_matching_exit_code)
scratch
file file.rs ''
t --quiet --files --glob '*.py'

# rgtest!(r493)
scratch
file input.txt "peshwaship 're seminomata"
t -o "\\b 're \\b" input.txt

# rgtest!(r506_word_not_parenthesized)
scratch
file wb.txt 'min minimum amin
max maximum amax'
t -w -o 'min|max' wb.txt

# rgtest!(r553_switch)
scratch
file sherlock "$SHERLOCK"
t -i sherlock
t -i sherlock -i

# rgtest!(r553_flag)
scratch
file sherlock "$SHERLOCK"
t -C 1 'world|attached' sherlock
t -C 1 'world|attached' sherlock -C 0

# rgtest!(r568_leading_hyphen_option_args): only the first command; the other two use
# `-r` and wait for P11.3, so the test counts as waiting in TESTING.md.
scratch
file file 'foo bar -baz
'
t -e-baz -e -baz file

# rgtest!(r807)
scratch
mkdir "$dir/.git"
file .gitignore '.a/b'
file .a/b/file 'test'
file .a/c/file 'test'
t --hidden test

# rgtest!(r2711)
scratch
file a/.ignore '.foo'
file a/b/.foo ''
t --hidden --files
t --hidden --files ./
t --hidden --files a
t --hidden --files a/b
t --hidden --files ./a
t_in a --hidden --files
t_in a/b --hidden --files
t_in ./a --hidden --files

# rgtest!(r829_original)
scratch
file .ignore '/a/b'
file a/b/test.txt 'Sample text'
t Sample
t Sample a
t_in a Sample

# rgtest!(r829_2731)
scratch
file some_dir/build/foo 'string'
file .ignore 'build/
!/some_dir/build/'
t -l string
t -l string some_dir
t -l string ./some_dir
t -l string some_dir/build
t -l string ./some_dir/build

# rgtest!(r829_2747)
scratch
file a/c/b/foo ''
file a/src/f/b/foo ''
file .ignore '/a/*/b'
t --files
t --files a/src
t_in a/src --files

# rgtest!(r829_2778)
scratch
file .ignore '/parent/*.txt'
file parent/ignore-me.txt ''
file parent/subdir/dont-ignore-me.txt ''
t --files
t_in parent --files

# rgtest!(r829_2836)
scratch
file .ignore '/testdir/sub/sub2/
'
file testdir/sub/sub2/foo ''
t --files
t_in testdir --files

# rgtest!(r829_2933)
scratch
file .ignore '/testdir/sub/sub2/'
file testdir/sub/sub2/testfile 'needle'
t_in testdir --files-with-matches needle

# rgtest!(r1064)
scratch
file input 'abc'
t 'a(.*c)'
