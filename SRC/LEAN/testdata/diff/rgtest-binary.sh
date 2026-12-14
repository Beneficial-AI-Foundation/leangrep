# Ported from reference/ripgrep/tests/binary.rs. One `scratch` block per rgtest!,
# named in a comment. The expected output is not copied: real rg is the oracle.
# See TESTING.md ("Porting ripgrep's integration tests").
#
# HAY is tests/data/sherlock-nul.txt (copied to testdata/rgtest-data/): 90 KB with a NUL
# byte after the first 64 KB buffer. The eight `mmap_*` tests are not ported (D-009).

hay() { # a fresh directory holding HAY as `hay`
  scratch
  cp "$root/LEAN/testdata/rgtest-data/sherlock-nul.txt" "$dir/hay"
}

# rgtest!(after_match1_implicit)
hay
t --no-mmap -n 'Project Gutenberg EBook' -g hay

# rgtest!(after_match1_explicit)
hay
t --no-mmap -n 'Project Gutenberg EBook' hay

# rgtest!(after_match1_stdin)
hay
t_stdin hay --no-mmap -n 'Project Gutenberg EBook'

# rgtest!(after_match1_implicit_binary)
hay
t --no-mmap -n --binary 'Project Gutenberg EBook' -g hay

# rgtest!(after_match1_implicit_text)
hay
t --no-mmap -n --text 'Project Gutenberg EBook' -g hay

# rgtest!(after_match1_explicit_text)
hay
t --no-mmap -n --text 'Project Gutenberg EBook' hay

# rgtest!(after_match1_implicit_path)
hay
t --no-mmap -l 'Project Gutenberg EBook' -g hay

# rgtest!(after_match1_implicit_quiet)
hay
t --no-mmap -q 'Project Gutenberg EBook' -g hay

# rgtest!(after_match1_implicit_count)
hay
t --no-mmap -c 'Project Gutenberg EBook' -g hay

# rgtest!(after_match1_implicit_count_binary)
hay
t --no-mmap -c --binary 'Project Gutenberg EBook' -g hay

# rgtest!(after_match1_explicit_count)
hay
t --no-mmap -c 'Project Gutenberg EBook' hay

# rgtest!(after_match2_implicit)
hay
t --no-mmap -n 'Project Gutenberg EBook|a medical student' -g hay

# rgtest!(after_match2_implicit_text)
hay
t --no-mmap -n --text 'Project Gutenberg EBook|a medical student' -g hay

# rgtest!(before_match1_implicit)
hay
t --no-mmap -n Heaven -g hay

# rgtest!(before_match1_explicit)
hay
t --no-mmap -n Heaven hay

# rgtest!(before_match1_implicit_binary)
hay
t --no-mmap -n --binary Heaven -g hay

# rgtest!(before_match1_implicit_text)
hay
t --no-mmap -n --text Heaven -g hay

# rgtest!(before_match2_implicit)
hay
t --no-mmap -n 'a medical student' -g hay

# rgtest!(before_match2_explicit)
hay
t --no-mmap -n 'a medical student' hay

# rgtest!(before_match2_implicit_text)
hay
t --no-mmap -n --text 'a medical student' -g hay

# rgtest!(matching_files_inconsistent_with_count)
# file1.txt: `cat here`, 150,000 padding lines, then a NUL byte (Rust's loop, as a pipeline).
scratch
{ printf 'cat here\n'; yes 'padding line' | head -n 150000; printf '\0'; } >"$dir/file1.txt"
file file2.txt 'cat here'
t --sort=path -l cat
t --sort=path -c cat
t --sort=path -c cat --binary
t --sort=path -c cat --text
