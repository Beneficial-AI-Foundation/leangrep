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

# rgtest!(r105_part1)
scratch
file foo 'zztest'
t --vimgrep test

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

# rgtest!(r210)
# The name `foo\xffbar` is not UTF-8 (Rust: `OsStr::from_bytes`); the argument and the file
# are the same bytes, and rg prints them back (P11.15c).
scratch
file $'foo\377bar' 'test'
t -H test $'foo\377bar'

# rgtest!(r228)
scratch
mkdir "$dir/foo"
t --ignore-file foo test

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

# rgtest!(r391)
scratch
mkdir "$dir/.git"
file lock ''
file bar.py ''
file .git/packed-refs ''
file .git/description ''
t --no-ignore --hidden --follow --files --glob '!{.git,node_modules,plugged}/**' --glob '*.{js,json,php,md,styl,scss,sass,pug,html,config,py,cpp,c,go,hs}'

# rgtest!(r405)
scratch
file foo/bar/file1.txt 'test'
file bar/foo/file2.txt 'test'
t -g '!/foo/**' test

# rgtest!(r428_color_context_path): its `--hyperlink-format=` is accepted since P11.17 (A-20)
scratch
file sherlock 'foo
bar'
t -A1 -H --no-heading -N --colors=match:none --color=always --hyperlink-format= foo

# rgtest!(r428_unrecognized_style)
scratch
file file.txt 'Sherlock'
t --colors=match:style: Sherlock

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

# rgtest!(r568_leading_hyphen_option_args)
scratch
file file 'foo bar -baz
'
t -e-baz -e -baz file
t -rni bar file
t -r -n -i bar file

# rgtest!(r599)
scratch
file input.txt '

test
'
t --color ansi --colors path:none --colors line:none --colors match:fg:red --colors match:style:nobold --line-number '^$' input.txt

# rgtest!(r693_context_in_contextless_mode)
scratch
file foo 'xyz
'
file bar 'xyz
'
t -C1 -c --sort-files xyz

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

# rgtest!(r900)
scratch
file sherlock "$SHERLOCK"
file pat ''
t -fpat sherlock

# rgtest!(r1064)
scratch
file input 'abc'
t 'a(.*c)'

# rgtest!(r1098)
scratch
mkdir "$dir/.git"
file .gitignore 'a**b'
file afoob 'test'
t test

# rgtest!(r1130)
scratch
file foo 'test'
t --files-with-matches test foo
t --files-without-match nada foo

# rgtest!(r1159_invalid_flag)
scratch
t --wat

# rgtest!(r1159_exit_status)
scratch
file foo 'test'
t test
t -q test
t test no-file
t -q test foo no-file
t nada
t -q nada
t nada no-file
t -q nada foo no-file

# rgtest!(r1163)
scratch
filef bom.txt '\xef\xbb\xbftest123\ntest123'
t '^test123'

# rgtest!(r1164)
scratch
mkdir "$dir/.git"
file .gitignore 'myfile'
file MYFILE 'test'
t --ignore-file-case-insensitive test
# Rust appends the flag to the same command.
t --ignore-file-case-insensitive test --no-ignore-file-case-insensitive

# rgtest!(r1173)
scratch
mkdir "$dir/.git"
file .gitignore '**'
file foo 'test'
t test

# rgtest!(r1174)
scratch
mkdir "$dir/.git"
file .gitignore '**/**/*'
file a/foo 'test'
t test

# rgtest!(r1176_literal_file)
scratch
file patterns 'foo(bar
'
file test 'foo(bar'
t -F -f patterns test

# rgtest!(r1176_line_regex)
scratch
file patterns 'foo
'
file test 'foobar
foo
barfoo
'
t -x -f patterns test

# rgtest!(r1203_reverse_suffix_literal)
scratch
file test '153.230000
'
t '\d\d\d00' test
t '\d\d\d000' test

# rgtest!(r1223_no_dir_check_for_default_path)
scratch
mkdir "$dir/-"
file a.json '{}'
file a.txt 'some text'
filef stdin 'a.json\na.txt'
t_stdin stdin a

# rgtest!(r1259_drop_last_byte_nonl)
scratch
file patterns-nonl '[foo]'
file patterns-nl '[foo]
'
file test 'fz'
t -f patterns-nonl test
t -f patterns-nl test

# rgtest!(r1311_multi_line_term_replace)
scratch
filef input 'hello\nworld\n'
t -U -r'?' -n '\n' input

# rgtest!(r1319)
scratch
file input 'CCAGCTACTCGGGAGGCTGAGGCTGGAGGATCGCTTGAGTCCAGGAGTTC'
t 'TTGAGTCCAGGAG[ATCG]{2}C'

# rgtest!(r1334_invert_empty_patterns)
scratch
file zero-patterns ''
file one-pattern '
'
file haystack 'one
two
three
'
t -f zero-patterns haystack
t -f one-pattern haystack
t -vf zero-patterns haystack
t -vf one-pattern haystack

# rgtest!(r1334_crazy_literals)
scratch
pats=''
for _ in $(seq 40); do pats+='1.208.0.0/12\n'; done
filef patterns "$pats"
file corpus '1.208.0.0/12
'
t -Ff patterns corpus

# rgtest!(r1380)
scratch
file foo 'a
b
c
d
e
d
e
d
e
d
e
'
t -A2 -m1 d foo

# rgtest!(r1389_bad_symlinks_no_biscuit)
scratch
mkdir "$dir/mydir"
file mydir/file.txt test
ln -s "$dir/mydir" "$dir/mylink"
t test --no-ignore --sort path mylink

# rgtest!(r1446_respect_excludes_in_worktree)
scratch
file repo/.git/info/exclude ignored
file repo/.git/worktrees/repotree/commondir ../..
file repotree/.git 'gitdir: repo/.git/worktrees/repotree'
file repotree/ignored ''
file repotree/not-ignored ''
t --sort path --files repotree

# rgtest!(r1537)
scratch
file foo 'abc;de,fg'
t ';(.*,){1}'

# rgtest!(r1559)
scratch
filef foo 'type A struct {\n\tTaskID int `json:"taskID"`\n}\n\ntype B struct {\n\tObjectID string `json:"objectID"`\n\tTaskID   int    `json:"taskID"`\n}\n'
t 'TaskID +int'

# rgtest!(r1638)
scratch
filef foo '\xef\xbb\xbfx'
t --column x

# rgtest!(r1739_replacement_lineterm_match)
scratch
file test 'a
'
t '-r${0}f' '.*' test

# rgtest!(f1757)
scratch
file .ignore 'rust/target'
file rust/source.rs 'needle'
file rust/target/rustdoc-output.html 'needle'
t --files-with-matches needle rust
t --files-with-matches needle ./rust
file .ignore 'rust1/target/onemore'
file rust1/source.rs 'needle'
file rust1/target/onemore/rustdoc-output.html 'needle'
t --files-with-matches needle rust1
t --files-with-matches needle ./rust1

# rgtest!(r1765)
scratch
file test '
'
t 'x?' --crlf --color always

# rgtest!(r1838_nul_error_with_binary_detection)
scratch
file test 'foo
'
t 'foo\x00?'
t -a 'foo\x00?'

# rgtest!(r1866)
scratch
filef test 'foobar\nfoobar\nfoo quux'
t --multiline --vimgrep 'foobar\nfoobar\nfoo|quux' test

# rgtest!(r1868_context_passthru_override)
scratch
file test 'foo
bar
baz
quux
'
t -C1 bar test
t --passthru bar test
t --passthru -C1 bar test
t -C1 --passthru bar test
t --passthru -B1 bar test
t -B1 --passthru bar test
t --passthru -A1 bar test
t -A1 --passthru bar test

# rgtest!(r1878)
scratch
filef test 'a\nbaz\nabc\n'
t -U --no-mmap '^baz' test
t -U --mmap '^baz' test
t -U --no-mmap '(?-m)^baz' test
t -U --mmap '(?-m)^baz' test
t -U --no-mmap '\Abaz' test
t -U --mmap '\Abaz' test

# rgtest!(r1891)
scratch
file test '
##
'
t -won '' test

# rgtest!(r2094)
scratch
filef haystack 'a\nb\nc\na\nb\nc'
t --no-line-number --no-filename --multiline --max-count=1 --passthru --replace=B b haystack

# rgtest!(r2095)
scratch
file test $'#!/usr/bin/env bash

zero=one

a=one

if true; then
\ta=(
\t\ta
\t\tb
\t\tc
\t)
\ttrue
fi

a=two

b=one
});
'
t --line-number --multiline --only-matching --replace '${value}' '^(?P<indent>\s*)a=(?P<value>(?ms:[(].*?[)])|.*?)$' test

# rgtest!(r2198)
scratch
file .ignore a
file .rgignore b
file a ''
file b ''
file c ''
t --files --sort path
t --files --sort path --no-ignore-dot

# rgtest!(r2208)
scratch
file test '# Compile requirements.txt files from all found or specified requirements.in files (compile).
# Use -h to include hashes, -u dep1,dep2... to upgrade specific dependencies, and -U to upgrade all.
pipc () {  # [-h] [-U|-u <pkgspec>[,<pkgspec>...]] [<reqs-in>...] [-- <pip-compile-arg>...]
    emulate -L zsh
    unset REPLY
    if [[ $1 == --help ]] { zpy $0; return }
    [[ $ZPY_PROCS ]] || return

    local gen_hashes upgrade upgrade_csv
    while [[ $1 == -[hUu] ]] {
        if [[ $1 == -h ]] { gen_hashes=--generate-hashes; shift   }
        if [[ $1 == -U ]] { upgrade=1;                    shift   }
        if [[ $1 == -u ]] { upgrade=1; upgrade_csv=$2;    shift 2 }
    }
}
'
t -N -U -r '$usage' '^(?P<predoc>\n?(# .*\n)*)(alias (?P<aname>pipc)="[^"]+"|(?P<fname>pipc) \(\) \{)(  #(?P<usage> .+))?' test

# rgtest!(r2236)
scratch
file .ignore 'foo\/'
file foo/bar 'test
'
t test

# rgtest!(r2480)
scratch
file file 'FooBar
'
t -e '' file
t -e ')(' file
t --only-matching -e Foo -e Bar file
t -e 'Fo(oB)a(r)' --replace '${0}_${1}_${2}${3}' file
t --only-matching -e '(?i)foo' -e bar file
t --only-matching -e '(?i)notfoo' -e bar file

# rgtest!(r2574)
scratch
file haystack 'some.domain.com
some.domain.com/x
'
t --no-filename --no-unicode -w -o '(\w+\.)*domain\.(\w+)'

# rgtest!(r2658_null_data_line_regexp)
scratch
filef haystack 'foo\0bar\0quux\0'
t --null-data --line-regexp bar

# rgtest!(r2770_gitignore_error)
scratch
file .git ''
file .gitignore '**/bar/*'
file foo/bar/baz 'quux'
t -l quux
t_in foo -l quux

# rgtest!(r2944_incorrect_bytes_searched)
scratch
file haystack 'foo1
foo2
foo3
foo4
foo5
'
t_timed --stats -m2 foo .

# rgtest!(r2990_trip_over_trailing_dot)
scratch
file asdf/foo ''
file asdf./foo ''
t --files -g '!asdf/'
t --files -g '!asdf./'

# rgtest!(r3067_gitignore_error)
scratch
file .git ''
file .gitignore 'foobar/debug'
file foobar/some/debug/flag 'baz'
file foobar/debug/flag2 'baz'
t baz

# rgtest!(r3108_files_without_match_quiet_exit)
scratch
file yes-match 'abc'
file non-match 'xyz'
t -q abc non-match
t -q abc yes-match
t --files-with-matches -q abc non-match
t --files-with-matches -q abc yes-match
t --files-without-match abc non-match
t --files-without-match abc yes-match
t --files-without-match -q abc non-match
t --files-without-match -q abc yes-match

# rgtest!(r3127_gitignore_allow_unclosed_class)
scratch
mkdir "$dir/.git"
file .gitignore '[abc'
file '[abc' ''
file test ''
t --files

# rgtest!(r3127_glob_flag_not_allow_unclosed_class)
scratch
file '[abc' ''
file test ''
t --files -g '[abc'

# rgtest!(r3173_hidden_whitelist_only_dot)
scratch
file subdir/.foo.txt 'text'
file .ignore '!.foo.txt'
t --files
t --files .
t --files ./
t_in subdir --files
t_in subdir --files .
t_in subdir --files ./

# rgtest!(r3179_global_gitignore_cwd)
scratch
mkdir -p "$dir/a/b/c"
file a/b/c/haystack ''
file .test.gitignore '/haystack'
# Rust canonicalizes the directory (macOS /var is a link to /private/var); so does this.
t_in a/b/c --files --ignore-file "$(realpath "$dir")/.test.gitignore" "$(realpath "$dir")"

# rgtest!(r3180_look_around_panic)
scratch
filef haystack ' b b b b b b b b\nc\n'
t '(^|[^a-z])((([a-z]+)?)\s)?b(\s([a-z]+)?)($|[^a-z])' haystack -U -rx

# rgtest!(r3275_git_global_config_env)
scratch
file .git ''
file foo/foo1 ''
file foo/foo2 ''
file global-excludes-nonstandard 'foo2'
filef global-config-nonstandard "[core]\n\texcludesFile = $dir/global-excludes-nonstandard"
t_env "GIT_CONFIG_GLOBAL=$dir/global-config-nonstandard" --files foo
