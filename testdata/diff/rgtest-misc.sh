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
