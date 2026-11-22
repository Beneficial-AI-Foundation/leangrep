# Searches of stdin when stdin is a pipe this script writes and may hold open (`t_live`,
# P12R.2a). rg reads what the pipe holds; a search that is done before the end of the input
# ends while the writer is still open.
scratch

# Done when: a match with -q ends the search while the producer is open.
t_live open 'hit\n' -- -q hit -
t_live open 'miss\n' 'hit\n' -- -q hit -
t_live open 'hit\n' -- -m1 hit -
t_live open 'hit\n' -- -l hit -
# No match: the search ends only at the end of the input.
t_live close 'miss\n' -- -q hit -
t_live close 'miss\n' 'more\n' -- hit -
# A BOM split across writes: the BOM probe reads until it has 3 bytes.
t_live close '\xEF\xBB' '\xBFhit\n' -- hit -
t_live close '\xEF' '\xBB\xBF' 'hit\n' -- -n hit -
t_live close '\xFF' '\xFEh\x00i\x00t\x00\n\x00' -- hit -
t_live close '\xEF\xBB' -- -c '' -
# Repeated stdin: the first search reads to the end, the second finds nothing.
t_live close 'hit 1\n' 'hit 2\n' -- hit - -
t_live close 'a\n' 'hit\n' -- -c hit - -
# Pieces of a line in several writes.
t_live close 'h' 'it\nno' '\n' -- -n hit -
# Not here: a NUL written after a match (`'hit\n' '\x00\n'`), whose output depends on
# whether the first read sees the second write. P12R.2c can add it synchronised on the output
# of `--line-buffered`.
