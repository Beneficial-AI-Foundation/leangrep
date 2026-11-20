# Ported from reference/ripgrep/tests/json.rs. One `scratch` block per rgtest!, named in a
# comment. The expected output is not copied: real rg is the oracle, and every case goes through
# t_timed because the messages carry elapsed times (TESTING.md section 4). The Rust tests decode
# the messages and check some fields; the whole output is compared here, which includes them.
# Not ported: `r1412_look_behind_match_missing` (runs only with PCRE2).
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

# rgtest!(basic)
scratch
file sherlock "$SHERLOCK"
t_timed --json -B1 'Sherlock Holmes' sherlock

# rgtest!(replacement)
scratch
file sherlock "$SHERLOCK"
t_timed --json -B1 'Sherlock Holmes' -r 'John Watson' sherlock

# rgtest!(quiet_stats)
scratch
file sherlock "$SHERLOCK"
t_timed --json --quiet --stats 'Sherlock Holmes' sherlock

# rgtest!(notutf8) (a file name that is not UTF-8, found by the walker: P11.15d)
scratch
filef $'foo\xFFbar' 'quux\xFFbaz'
t_timed --json '(?-u)\xFF'

# rgtest!(notutf8_file)
scratch
filef foo 'quux\xFFbaz'
t_timed --json '(?-u)\xFF'

# rgtest!(crlf)
scratch
filef sherlock "$SHERLOCK_CRLF"
t_timed --json --crlf 'Sherlock$' sherlock

# rgtest!(r1095_missing_crlf)
scratch
filef foo 'test\r\n'
t_timed --json test
t_timed --json test --crlf

# rgtest!(r1095_crlf_empty_match)
scratch
filef foo 'test\r\n\n'
t_timed -U --json '\n'
t_timed -U --json '\n' --crlf
