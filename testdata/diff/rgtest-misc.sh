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

# rgtest!(glob_case_sensitive)
scratch
file sherlock "$SHERLOCK"
file file1.HTML 'Sherlock'
file file2.html 'Sherlock'
t --glob '*.html' Sherlock

# rgtest!(count)
scratch
file sherlock "$SHERLOCK"
t --count Sherlock

# rgtest!(count_matches_via_only)
scratch
file sherlock "$SHERLOCK"
t --count --only-matching the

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
