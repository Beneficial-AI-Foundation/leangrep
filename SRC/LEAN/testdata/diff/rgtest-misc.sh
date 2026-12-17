# Ported from reference/ripgrep/tests/misc.rs. One `scratch` block per rgtest!,
# named in a comment. The expected output is not copied: real rg is the oracle.
# See TESTING.md ("Porting ripgrep's integration tests").
SHERLOCK='For the Doctor Watsons of this world, as opposed to the Sherlock
Holmeses, success in the province of detective work must always
be, to a very large extent, the result of luck. Sherlock Holmes
can extract a clew from a wisp of straw or a flake of cigar ash;
but Doctor Watson has to have it taken out for him and dusted,
and exhibited clearly, with a label attached.
'

# rgtest!(single_file)
scratch
file sherlock "$SHERLOCK"
t Sherlock sherlock

# rgtest!(dir)
scratch
file sherlock "$SHERLOCK"
t Sherlock

# rgtest!(line_numbers)
scratch
file sherlock "$SHERLOCK"
t -n Sherlock sherlock

# rgtest!(columns)
scratch
file sherlock "$SHERLOCK"
t --column Sherlock sherlock

# rgtest!(with_filename)
scratch
file sherlock "$SHERLOCK"
t -H Sherlock sherlock

# rgtest!(with_heading)
scratch
file sherlock "$SHERLOCK"
t --with-filename --heading Sherlock sherlock

# rgtest!(with_heading_default)
scratch
file sherlock "$SHERLOCK"
file foo 'Sherlock Holmes lives on Baker Street.'
t -j1 --heading Sherlock

# rgtest!(inverted)
scratch
file sherlock "$SHERLOCK"
t -v Sherlock sherlock

# rgtest!(inverted_line_numbers)
scratch
file sherlock "$SHERLOCK"
t -n -v Sherlock sherlock

# rgtest!(case_insensitive)
scratch
file sherlock "$SHERLOCK"
t -i sherlock sherlock

# rgtest!(word)
scratch
file sherlock "$SHERLOCK"
t -w as sherlock

# rgtest!(word_period)
scratch
file haystack '...'
t -ow . haystack

# rgtest!(line)
scratch
file sherlock "$SHERLOCK"
t -x 'Watson|and exhibited clearly, with a label attached.' sherlock

# rgtest!(literal)
scratch
file sherlock "$SHERLOCK"
file file $'blib\n()\nblab\n'
t -F '()' file

# rgtest!(quiet)
scratch
file sherlock "$SHERLOCK"
t -q Sherlock sherlock

# rgtest!(replace)
scratch
file sherlock "$SHERLOCK"
t -r FooBar Sherlock sherlock

# rgtest!(replace_groups)
scratch
file sherlock "$SHERLOCK"
t -r '$2, $1' '([A-Z][a-z]+) ([A-Z][a-z]+)' sherlock

# rgtest!(replace_named_groups)
scratch
file sherlock "$SHERLOCK"
t -r '$last, $first' '(?P<first>[A-Z][a-z]+) (?P<last>[A-Z][a-z]+)' sherlock

# rgtest!(replace_with_only_matching)
scratch
file sherlock "$SHERLOCK"
t -o -r '$1' 'of (\w+)' sherlock

# rgtest!(file_types)
scratch
file sherlock "$SHERLOCK"
file file.py 'Sherlock'
file file.rs 'Sherlock'
t -t rust Sherlock

# rgtest!(file_types_all)
scratch
file sherlock "$SHERLOCK"
file file.py 'Sherlock'
t -t all Sherlock

# rgtest!(file_types_negate)
scratch
file file.py 'Sherlock'
file file.rs 'Sherlock'
t -T rust Sherlock

# rgtest!(file_types_negate_all)
scratch
file sherlock "$SHERLOCK"
file file.py 'Sherlock'
t -T all Sherlock

# rgtest!(file_type_clear)
scratch
file sherlock "$SHERLOCK"
file file.py 'Sherlock'
file file.rs 'Sherlock'
t --type-clear rust -t rust Sherlock

# rgtest!(file_type_add)
scratch
file sherlock "$SHERLOCK"
file file.py 'Sherlock'
file file.rs 'Sherlock'
file file.wat 'Sherlock'
t --type-add 'wat:*.wat' -t wat Sherlock

# rgtest!(file_type_add_compose)
scratch
file sherlock "$SHERLOCK"
file file.py 'Sherlock'
file file.rs 'Sherlock'
file file.wat 'Sherlock'
t --type-add 'wat:*.wat' --type-add 'combo:include:wat,py' -t combo Sherlock

# rgtest!(glob)
scratch
file sherlock "$SHERLOCK"
file file.py 'Sherlock'
file file.rs 'Sherlock'
t -g '*.rs' Sherlock

# rgtest!(glob_negate)
scratch
file file.py 'Sherlock'
file file.rs 'Sherlock'
t -g '!*.rs' Sherlock

# rgtest!(glob_case_insensitive)
scratch
file sherlock "$SHERLOCK"
file file.HTML 'Sherlock'
t --iglob '*.html' Sherlock

# rgtest!(glob_case_sensitive)
scratch
file sherlock "$SHERLOCK"
file file1.HTML 'Sherlock'
file file2.html 'Sherlock'
t --glob '*.html' Sherlock

# rgtest!(glob_always_case_insensitive)
scratch
file sherlock "$SHERLOCK"
file file.HTML 'Sherlock'
t --glob-case-insensitive --glob '*.html' Sherlock

# rgtest!(byte_offset_only_matching)
scratch
file sherlock "$SHERLOCK"
t -b -o Sherlock

# rgtest!(count)
scratch
file sherlock "$SHERLOCK"
t --count Sherlock

# rgtest!(count_matches)
scratch
file sherlock "$SHERLOCK"
t --count-matches the

# rgtest!(count_matches_inverted)
scratch
file sherlock "$SHERLOCK"
t --count-matches --invert-match Sherlock

# rgtest!(count_matches_via_only)
scratch
file sherlock "$SHERLOCK"
t --count --only-matching the

# rgtest!(include_zero)
scratch
file sherlock "$SHERLOCK"
t --count --include-zero nada

# rgtest!(include_zero_override)
scratch
file sherlock "$SHERLOCK"
t --count --include-zero --no-include-zero nada

# rgtest!(files_with_matches)
scratch
file sherlock "$SHERLOCK"
t --files-with-matches Sherlock

# rgtest!(files_without_match)
scratch
file sherlock "$SHERLOCK"
file file.py 'foo'
t --files-without-match Sherlock

# rgtest!(after_context)
scratch
file sherlock "$SHERLOCK"
t -A 1 Sherlock sherlock

# rgtest!(after_context_line_numbers)
scratch
file sherlock "$SHERLOCK"
t -A 1 -n Sherlock sherlock

# rgtest!(before_context)
scratch
file sherlock "$SHERLOCK"
t -B 1 Sherlock sherlock

# rgtest!(before_context_line_numbers)
scratch
file sherlock "$SHERLOCK"
t -B 1 -n Sherlock sherlock

# rgtest!(context)
scratch
file sherlock "$SHERLOCK"
t -C 1 'world|attached' sherlock

# rgtest!(context_line_numbers)
scratch
file sherlock "$SHERLOCK"
t -C 1 -n 'world|attached' sherlock

# P10.2: the remaining 47 rgtest! cases, from max_filesize_parse_no_suffix on.
# Not ported here (TESTING.md section 5): preprocessing*, compressed_* (skip tier, not
# applicable). Every other test of misc.rs is in this file, at its Rust position; the ones that
# needed a later-tier flag were added by the Phase 11 task that ported it.

# rgtest!(max_filesize_parse_error_length)
scratch
t --max-filesize 44444444444444444444

# rgtest!(max_filesize_parse_error_suffix)
scratch
t --max-filesize 45k

# rgtest!(max_filesize_parse_no_suffix)
scratch
truncate -s 40 "$dir/foo"
truncate -s 60 "$dir/bar"
t --max-filesize 50 --files

# rgtest!(max_filesize_parse_k_suffix)
scratch
truncate -s 3048 "$dir/foo"
truncate -s 4100 "$dir/bar"
t --max-filesize 4K --files

# rgtest!(max_filesize_parse_m_suffix)
scratch
truncate -s 1000000 "$dir/foo"
truncate -s 1400000 "$dir/bar"
t --max-filesize 1M --files

# rgtest!(max_filesize_suffix_overflow)
scratch
truncate -s 1000000 "$dir/foo"
t --max-filesize 34359738368G --files

# rgtest!(ignore_hidden)
scratch
file .sherlock "$SHERLOCK"
t Sherlock

# rgtest!(no_ignore_hidden)
scratch
file .sherlock "$SHERLOCK"
t --hidden Sherlock

# rgtest!(ignore_git)
scratch
file sherlock "$SHERLOCK"
mkdir "$dir/.git"
file .gitignore 'sherlock
'
t Sherlock

# rgtest!(ignore_generic)
scratch
file sherlock "$SHERLOCK"
file .ignore 'sherlock
'
t Sherlock

# rgtest!(ignore_ripgrep)
scratch
file sherlock "$SHERLOCK"
file .rgignore 'sherlock
'
t Sherlock

# rgtest!(no_ignore)
scratch
file sherlock "$SHERLOCK"
file .gitignore 'sherlock
'
t --no-ignore Sherlock

# rgtest!(ignore_git_parent)
scratch
mkdir "$dir/.git"
file .gitignore 'sherlock
'
file foo/sherlock "$SHERLOCK"
t_in foo Sherlock

# rgtest!(ignore_git_parent_stop)
scratch
file .gitignore 'sherlock
'
mkdir -p "$dir/foo/.git"
file foo/bar/sherlock "$SHERLOCK"
t_in foo/bar Sherlock

# rgtest!(ignore_git_parent_stop_file)
scratch
file .gitignore 'sherlock
'
file foo/.git ''
file foo/bar/sherlock "$SHERLOCK"
t_in foo/bar Sherlock

# rgtest!(ignore_ripgrep_parent_no_stop)
scratch
file .rgignore 'sherlock
'
mkdir -p "$dir/foo/.git"
file foo/bar/sherlock "$SHERLOCK"
t_in foo/bar Sherlock

# rgtest!(no_parent_ignore_git)
scratch
mkdir "$dir/.git"
file .gitignore 'sherlock
'
file foo/.gitignore 'watson
'
file foo/sherlock "$SHERLOCK"
file foo/watson "$SHERLOCK"
t_in foo --no-ignore-parent Sherlock

# rgtest!(ignore_git_multi_root_order)
scratch
mkdir "$dir/.git"
file .gitignore 'src/invalid
'
file src/invalid 'this
'
file src/valid 'this
'
file tests/valid 'this
'
t --files-with-matches this src tests
t --files-with-matches this tests src

# rgtest!(ignore_rgignore_multi_root_order)
scratch
file .rgignore 'beta/**/*.svg
'
file alpha/a.txt 'AWS
'
file beta/x.svg 'AWS
'
t --files-with-matches AWS alpha beta
t --files-with-matches AWS beta alpha

# rgtest!(symlink_nofollow)
scratch
mkdir -p "$dir/foo/bar"
ln -s "$dir/foo/baz" "$dir/foo/bar/baz"
file foo/baz/sherlock "$SHERLOCK"
t_in foo/bar Sherlock

# rgtest!(symlink_follow)
scratch
mkdir -p "$dir/foo/bar" "$dir/foo/baz"
file foo/baz/sherlock "$SHERLOCK"
ln -s "$dir/foo/baz" "$dir/foo/bar/baz"
t_in foo/bar -L Sherlock

# rgtest!(unrestricted1)
scratch
file sherlock "$SHERLOCK"
file .gitignore 'sherlock
'
t -u Sherlock

# rgtest!(unrestricted2)
scratch
file .sherlock "$SHERLOCK"
t -uu Sherlock

# rgtest!(unrestricted3)
scratch
file sherlock "$SHERLOCK"
filef hay 'foo\0bar\nfoo\0baz\n'
t -uuu foo

# rgtest!(vimgrep)
scratch
file sherlock "$SHERLOCK"
t --vimgrep 'Sherlock|Watson'

# rgtest!(vimgrep_no_line)
scratch
file sherlock "$SHERLOCK"
t --vimgrep -N 'Sherlock|Watson'

# rgtest!(vimgrep_no_line_no_column)
scratch
file sherlock "$SHERLOCK"
t --vimgrep -N --no-column 'Sherlock|Watson'

# rgtest!(binary_convert)
scratch
filef file 'foo\0bar\nfoo\0baz\n'
t --no-mmap foo file

# rgtest!(binary_convert_mmap)
scratch
filef file 'foo\0bar\nfoo\0baz\n'
t --mmap foo file

# rgtest!(binary_quit)
scratch
filef file 'foo\0bar\nfoo\0baz\n'
t --no-mmap foo -gfile

# rgtest!(binary_quit_mmap)
scratch
filef file 'foo\0bar\nfoo\0baz\n'
t --mmap foo -gfile

# rgtest!(binary_search_mmap)
scratch
filef file 'foo\0bar\nfoo\0baz\n'
t -a --mmap foo file

# rgtest!(binary_search_no_mmap)
scratch
filef file 'foo\0bar\nfoo\0baz\n'
t -a --no-mmap foo file

# rgtest!(files)
scratch
file file ''
file dir/file ''
t --files

# rgtest!(type_list)
scratch
t --type-list

# P11.9a: `sort_setup` of misc.rs, and the three tests that use it. The sleeps are Rust's.
sort_setup() {
  scratch
  file a test
  sleep 0.1
  mkdir -p "$dir/dir"
  sleep 0.1
  file dir/c test
  sleep 0.1
  file b test
  sleep 0.1
  file dir/d test
}

# A deviation from the Rust setup, for the harness only (TESTING.md section 4, "Access times"):
# both binaries run in this directory one after the other, and the first one's reads can move
# the atimes the second sorts by. So each atime is set, in the order the files were made, to a
# distinct date in the future, which no read moves on a `relatime` mount, and again before each
# binary runs (`before_each`), since on a `strictatime` mount every read moves it to now.
sort_atimes() {
  touch -a -d 2099-01-01 "$dir/a"
  touch -a -d 2099-01-02 "$dir/dir/c"
  touch -a -d 2099-01-03 "$dir/b"
  touch -a -d 2099-01-04 "$dir/dir/d"
}

# rgtest!(sort_files)
sort_setup
t --sort path test

# rgtest!(sort_accessed)
sort_setup
before_each=sort_atimes
t --sort accessed test

# rgtest!(sortr_accessed)
sort_setup
t --sortr accessed test
before_each=
