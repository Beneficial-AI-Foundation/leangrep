# Ported from reference/ripgrep/tests/multiline.rs. One `scratch` block per rgtest!,
# named in a comment. The expected output is not copied: real rg is the oracle.
# See TESTING.md ("Porting ripgrep's integration tests").
SHERLOCK='For the Doctor Watsons of this world, as opposed to the Sherlock
Holmeses, success in the province of detective work must always
be, to a very large extent, the result of luck. Sherlock Holmes
can extract a clew from a wisp of straw or a flake of cigar ash;
but Doctor Watson has to have it taken out for him and dusted,
and exhibited clearly, with a label attached.
'

# rgtest!(overlap1)
scratch
filef test 'xxx\nabc\ndefxxxabc\ndefxxx\nxxx'
t -n -U 'abc\ndef' test

# rgtest!(overlap2)
scratch
filef test 'xxx\nabc\ndefabc\ndefxxx\nxxx'
t -n -U 'abc\ndef' test

# rgtest!(dot_no_newline)
scratch
file sherlock "$SHERLOCK"
t -n -U 'of this world.+detective work' sherlock

# rgtest!(dot_all)
scratch
file sherlock "$SHERLOCK"
t -n -U --multiline-dotall 'of this world.+detective work' sherlock

# rgtest!(only_matching)
scratch
file sherlock "$SHERLOCK"
t -n -U --only-matching 'Watson|Sherlock\p{Any}+?Holmes' sherlock

# rgtest!(vimgrep)
scratch
file sherlock "$SHERLOCK"
t -n -U --vimgrep 'Watson|Sherlock\p{Any}+?Holmes' sherlock

# rgtest!(stdin)
scratch
file sherlock "$SHERLOCK"
t_stdin sherlock -n -U 'of this world\p{Any}+?detective work'

# rgtest!(context)
scratch
file sherlock "$SHERLOCK"
t -n -U -C1 'detective work\p{Any}+?result of luck' sherlock
