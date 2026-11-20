# Ported from reference/ripgrep/tests/feature.rs. One `scratch` block per rgtest!,
# named in a comment. The expected output is not copied: real rg is the oracle.
# See TESTING.md ("Porting ripgrep's integration tests").
SHERLOCK='For the Doctor Watsons of this world, as opposed to the Sherlock
Holmeses, success in the province of detective work must always
be, to a very large extent, the result of luck. Sherlock Holmes
can extract a clew from a wisp of straw or a flake of cigar ash;
but Doctor Watson has to have it taken out for him and dusted,
and exhibited clearly, with a label attached.
'
# SHERLOCK with CRLF line endings, for `filef` (tests/hay.rs SHERLOCK_CRLF).
SHERLOCK_CRLF='For the Doctor Watsons of this world, as opposed to the Sherlock\r
Holmeses, success in the province of detective work must always\r
be, to a very large extent, the result of luck. Sherlock Holmes\r
can extract a clew from a wisp of straw or a flake of cigar ash;\r
but Doctor Watson has to have it taken out for him and dusted,\r
and exhibited clearly, with a label attached.\r
'

# rgtest!(f1_utf16_auto)
# After f1_sjis's place (not applicable: -E). A UTF-16LE file with a BOM is transcoded, which
# needs no flag (P11.14b). Its text is "Шерлок Холмс".
scratch
filef foo '\xff\xfe(\x045\x04@\x04;\x04>\x04:\x04 \x00%\x04>\x04;\x04<\x04A\x04'
t 'Шерлок Холмс'

# rgtest!(f7)
scratch
file sherlock "$SHERLOCK"
file pat 'Sherlock
Holmes'
t -fpat sherlock

# rgtest!(f7_stdin)
# The stdin file has a hidden name, so the search of ./ (stdin is used up) does not list it.
scratch
file sherlock "$SHERLOCK"
file .stdin 'Sherlock'
t_stdin .stdin -f-

# rgtest!(f20_no_filename)
scratch
file sherlock "$SHERLOCK"
t --no-filename --no-filename Sherlock

# rgtest!(f34_only_matching)
scratch
file sherlock "$SHERLOCK"
t -o Sherlock

# rgtest!(f34_only_matching_line_column)
scratch
file sherlock "$SHERLOCK"
t -o --column -n Sherlock

# rgtest!(f45_relative_cwd)
scratch
filef .not-an-ignore 'foo\n/bar'
mkdir -p "$dir/bar" "$dir/baz/bar" "$dir/baz/baz/bar"
file bar/test 'test'
file baz/bar/test 'test'
file baz/baz/bar/test 'test'
file baz/foo 'test'
file baz/test 'test'
file foo 'test'
file test 'test'
# First, a baseline without applying ignore rules.
t -l test
# Now again with the ignore file activated (Rust appends the flag to the same command).
t -l test --ignore-file .not-an-ignore
# Now inside the baz directory: the ignore file is interpreted relative to the cwd.
t_in baz --ignore-file ../.not-an-ignore -l test

# rgtest!(f45_precedence_with_others)
scratch
file .not-an-ignore '*.log'
file .ignore '!imp.log'
file imp.log 'test'
file wat.log 'test'
t --ignore-file .not-an-ignore test

# rgtest!(f45_precedence_internal)
scratch
file .not-an-ignore1 '*.log'
file .not-an-ignore2 '!imp.log'
file imp.log 'test'
file wat.log 'test'
t --ignore-file .not-an-ignore1 --ignore-file .not-an-ignore2 test

# rgtest!(f68_no_ignore_vcs)
scratch
mkdir "$dir/.git"
file .gitignore 'foo'
file .ignore 'bar'
file foo 'test'
file bar 'test'
t --no-ignore-vcs test

# rgtest!(f70_smart_case)
scratch
file sherlock "$SHERLOCK"
t -S sherlock

# rgtest!(f89_files_with_matches)
scratch
file sherlock "$SHERLOCK"
t --null --files-with-matches Sherlock

# rgtest!(f89_files_without_match)
scratch
file sherlock "$SHERLOCK"
file file.py 'foo'
t --null --files-without-match Sherlock

# rgtest!(f89_count)
scratch
file sherlock "$SHERLOCK"
t --null --count Sherlock

# rgtest!(f89_files)
scratch
file sherlock "$SHERLOCK"
t --null --files

# rgtest!(f89_match)
scratch
file sherlock "$SHERLOCK"
t --null -C1 Sherlock

# rgtest!(f109_max_depth)
scratch
file one/pass 'far'
file one/too/many 'far'
t --maxdepth 2 far

# rgtest!(f109_case_sensitive_part1)
scratch
file foo 'tEsT'
t --smart-case --case-sensitive test

# rgtest!(f109_case_sensitive_part2)
scratch
file foo 'tEsT'
t --ignore-case --case-sensitive test

# rgtest!(f129_matches)
scratch
filef foo 'test\ntest abcdefghijklmnopqrstuvwxyz test'
t -M26 test

# rgtest!(f129_context)
scratch
filef foo 'test\nabcdefghijklmnopqrstuvwxyz'
t -M20 -C1 test

# rgtest!(f129_replace)
scratch
filef foo 'test\ntest abcdefghijklmnopqrstuvwxyz test'
t -M26 -rfoo test

# rgtest!(f159_max_count)
scratch
file foo 'test
test'
t -m1 test

# rgtest!(f159_max_count_zero)
scratch
file foo 'test
test'
t -m0 test

# rgtest!(f196_persistent_config)
scratch
file sherlock "$SHERLOCK"
t sherlock sherlock
file .ripgreprc '--ignore-case'
t_env RIPGREP_CONFIG_PATH=.ripgreprc sherlock sherlock

# rgtest!(f243_column_line)
scratch
file foo 'test'
t --column test

# rgtest!(f263_sort_files)
scratch
file foo test
file abc test
file zoo test
file bar test
t --sort-files test

# rgtest!(f263_sort_files_reverse)
scratch
file foo test
file abc test
file zoo test
file bar test
t --sortr=path test

# rgtest!(f275_pathsep)
scratch
file foo/bar 'test'
t test --path-separator Z

# rgtest!(f362_dfa_size_limit)
scratch
file sherlock "$SHERLOCK"
t --dfa-size-limit 10 'For\s' sherlock

# rgtest!(f362_exceeds_regex_size_limit)
scratch
t --regex-size-limit 10K '[0-9]\w+'

# The f411 tests check the statistics with `contains`; here every line is compared, with the
# times normalised (t_timed, TESTING.md section 4). f411_parallel_search_stats prints the
# matches of two files, whose order changes between runs of rg with two threads, so it runs
# without its -j2 (D-025); the quiet variant prints only statistics and keeps it.
# rgtest!(f411_single_threaded_search_stats)
scratch
file sherlock "$SHERLOCK"
t_timed -j1 --stats Sherlock

# rgtest!(f411_parallel_search_stats)
scratch
file sherlock_1 "$SHERLOCK"
file sherlock_2 "$SHERLOCK"
t_timed --stats Sherlock

# rgtest!(f411_single_threaded_quiet_search_stats)
scratch
file sherlock "$SHERLOCK"
t_timed --quiet -j1 --stats Sherlock

# rgtest!(f411_parallel_quiet_search_stats)
scratch
file sherlock_1 "$SHERLOCK"
file sherlock_2 "$SHERLOCK"
t_timed -j2 --quiet --stats Sherlock

# rgtest!(f416_crlf)
scratch
filef sherlock "$SHERLOCK_CRLF"
t --crlf 'Sherlock$' sherlock

# rgtest!(f416_crlf_multiline)
scratch
filef sherlock "$SHERLOCK_CRLF"
t --crlf -U 'Sherlock$' sherlock

# rgtest!(f416_crlf_only_matching)
scratch
filef sherlock "$SHERLOCK_CRLF"
t --crlf -o 'Sherlock$' sherlock

# rgtest!(f419_zero_as_shortcut_for_null)
scratch
file sherlock "$SHERLOCK"
t -0 --count Sherlock

# rgtest!(f740_passthru)
scratch
file file '
foo
bar
foobar

baz
'
file patterns 'foo
bar
'
t -n --passthru foo file
t -n --passthru -e foo -e bar file
t -n --passthru -f patterns file
t -n --passthru -c foo file
t -n --passthru -o foo file
t -n --passthru -r wat foo file

# rgtest!(f948_exit_code_match)
scratch
file sherlock "$SHERLOCK"
t .

# rgtest!(f948_exit_code_no_match)
scratch
file sherlock "$SHERLOCK"
t NADA

# rgtest!(f948_exit_code_error)
scratch
file sherlock "$SHERLOCK"
t '*'

# rgtest!(f917_trim)
scratch
filef sherlock 'zzz\n    For the Doctor Watsons of this world, as opposed to the Sherlock\n  Holmeses, success in the province of detective work must always\n\tbe, to a very large extent, the result of luck. Sherlock Holmes\n     can extract a clew from a wisp of straw or a flake of cigar ash;\nbut Doctor Watson has to have it taken out for him and dusted,\n and exhibited clearly, with a label attached.\n'
t -n -B1 -A2 --trim Holmeses sherlock

# rgtest!(f917_trim_match)
scratch
filef sherlock 'zzz\n    For the Doctor Watsons of this world, as opposed to the Sherlock\n  Holmeses, success in the province of detective work must always\n\tbe, to a very large extent, the result of luck. Sherlock Holmes\n     can extract a clew from a wisp of straw or a flake of cigar ash;\nbut Doctor Watson has to have it taken out for him and dusted,\n and exhibited clearly, with a label attached.\n'
t -n -B1 -A2 --trim '\s+Holmeses' sherlock

# rgtest!(f917_trim_multi_standard)
scratch
file haystack '     0123456789abcdefghijklmnopqrstuvwxyz'
t --multiline --trim -r'$0' --no-filename 'a\n?bc'

# rgtest!(f917_trim_max_columns_normal)
scratch
file haystack '     0123456789abcdefghijklmnopqrstuvwxyz'
t --trim --max-columns-preview -M8 --no-filename abc

# rgtest!(f917_trim_max_columns_matches)
scratch
file haystack '     0123456789abcdefghijklmnopqrstuvwxyz'
t --trim --max-columns-preview -M8 --color=always --colors=path:none --no-filename abc

# rgtest!(f917_trim_max_columns_multi_standard)
scratch
file haystack '     0123456789abcdefghijklmnopqrstuvwxyz'
# --color=always forces the "slow" printing path without putting colors in the output.
t --multiline --trim --max-columns-preview -M8 --color=always --colors=path:none --no-filename 'a\n?bc'

# rgtest!(f917_trim_max_columns_multi_only_matching)
scratch
file haystack '     0123456789abcdefghijklmnopqrstuvwxyz'
t --multiline --trim --max-columns-preview -M8 --only-matching --no-filename '.*a\n?bc.*'

# rgtest!(f917_trim_max_columns_multi_per_match)
scratch
file haystack '     0123456789abcdefghijklmnopqrstuvwxyz'
t --multiline --trim --max-columns-preview -M8 --vimgrep --no-filename '.*a\n?bc.*'

# rgtest!(f993_null_data)
scratch
filef test 'foo\x00bar\x00\x00\x00baz\x00'
t --null-data '.+' test

# rgtest!(f1078_max_columns_preview1)
scratch
file sherlock "$SHERLOCK"
t -M46 --max-columns-preview 'exhibited|dusted|has to have it'

# rgtest!(f1078_max_columns_preview2)
scratch
file sherlock "$SHERLOCK"
t -M43 --max-columns-preview -rxxx 'exhibited|dusted|has to have it'

# rgtest!(f1138_no_ignore_dot)
# Needs `--sort path` (P11.9a) and `--no-ignore-dot`, `--ignore-file` (P11.10), so P11.13 ports
# it. In Rust each command repeats the arguments of the one before: `cmd` is the same builder.
scratch
mkdir "$dir/.git"
file .gitignore foo
file .ignore bar
file .fzf-ignore quux
file foo ''
file bar ''
file quux ''
t --sort path --files
t --sort path --files --no-ignore-dot
t --sort path --files --no-ignore-dot --ignore-file .fzf-ignore

# rgtest!(f1207_auto_encoding)
# The BOM is detected without `-E none`, so the NUL of the second code unit is not in the text
# (it is U+6200): `\x00` finds nothing even with -a (the test asserts exit code 1).
scratch
filef foo '\xFF\xFE\x00\x62'
t -a '\x00' foo

# rgtest!(f1414_no_require_git)
scratch
file .gitignore foo
file foo ''
file bar ''
t --sort path --files
t --sort path --files --sort path --files --no-require-git
t --sort path --files --sort path --files --no-require-git --sort path --files --no-require-git --require-git

# rgtest!(f1420_no_ignore_exclude)
scratch
mkdir -p "$dir/.git/info"
file .git/info/exclude foo
file bar ''
file foo ''
t --sort path --files
t --sort path --files --no-ignore-exclude

# rgtest!(f1466_no_ignore_files)
# Test that --no-ignore-files disables --ignore-file, and that --ignore-files overrides
# --no-ignore-files; then that -u does not disable --ignore-file (a new command in Rust).
scratch
file .myignore bar
file bar ''
file foo ''
t --sort path --files
t --sort path --files --ignore-file .myignore
t --sort path --files --ignore-file .myignore --no-ignore-files
t --sort path --files --ignore-file .myignore --no-ignore-files --ignore-files
t --sort path --files --ignore-file .myignore
t --sort path --files --ignore-file .myignore -u

# rgtest!(f2361_sort_nested_files)
# Lists files without reading them, so it needs no atimes set. In Rust the second command
# repeats the first one's arguments: `cmd` is the same builder.
scratch
file foo 1
sleep 0.2
mkdir -p "$dir/dir"
sleep 0.2
file dir/bar 1
t --sort accessed --files
file foo 2
sleep 0.2
file dir/bar 2
sleep 0.2
t --sort accessed --files --sort accessed --files

# rgtest!(f1404_nothing_searched_warning)
scratch
file .ignore 'ignored-dir/**'
file ignored-dir/foo 'needle'
t needle

# rgtest!(f1404_nothing_searched_ignored)
scratch
file .ignore 'ignored-dir/**'
file ignored-dir/foo 'needle'
t --no-messages needle

# rgtest!(f1842_field_context_separator)
scratch
file sherlock "$SHERLOCK"
t -n -A1 'Doctor Watsons' sherlock
t --field-context-separator '!' -n -A1 'Doctor Watsons' sherlock
t --field-context-separator '!!' -n -A1 'Doctor Watsons' sherlock
t --field-context-separator '\x7F' -n -A1 'Doctor Watsons' sherlock
t --field-context-separator '' -n -A1 'Doctor Watsons' sherlock

# rgtest!(f1842_field_match_separator)
scratch
file sherlock "$SHERLOCK"
t -n 'Doctor Watsons' sherlock
t --field-match-separator '!' -n 'Doctor Watsons' sherlock
t --field-match-separator '!!' -n 'Doctor Watsons' sherlock
t --field-match-separator '\x7F' -n 'Doctor Watsons' sherlock
t --field-match-separator '' -n 'Doctor Watsons' sherlock

# rgtest!(f2288_context_partial_override)
scratch
file test '1
2
3
4
5
6
7
8
9
'
t -C1 -A2 5 test

# rgtest!(f2288_context_partial_override_rev)
scratch
file test '1
2
3
4
5
6
7
8
9
'
t -A2 -C1 5 test

# rgtest!(no_context_sep)
scratch
filef test 'foo\nctx\nbar\nctx\nfoo\nctx'
t -A1 --no-context-separator foo test

# rgtest!(no_context_sep_overrides)
scratch
filef test 'foo\nctx\nbar\nctx\nfoo\nctx'
t -A1 --context-separator AAA --no-context-separator foo test

# rgtest!(no_context_sep_overridden)
scratch
filef test 'foo\nctx\nbar\nctx\nfoo\nctx'
t -A1 --no-context-separator --context-separator AAA foo test

# rgtest!(context_sep)
scratch
filef test 'foo\nctx\nbar\nctx\nfoo\nctx'
t -A1 --context-separator AAA foo test

# rgtest!(context_sep_default)
scratch
file test 'foo
ctx
bar
ctx
foo
ctx'
t -A1 foo test

# rgtest!(context_sep_empty)
scratch
filef test 'foo\nctx\nbar\nctx\nfoo\nctx'
t -A1 --context-separator '' foo test

# rgtest!(no_unicode)
scratch
file test 'δ'
t -i --no-unicode Δ

# rgtest!(stop_on_nonmatch)
scratch
file test 'line1
line2
line3
line4
line5'
t --stop-on-nonmatch '[235]'
