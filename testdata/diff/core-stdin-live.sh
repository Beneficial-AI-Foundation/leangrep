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
# whether the first read sees the second write. The `early` cases below can hold the second
# write until the first line of output has arrived.

# --- P12R.2c: output reaches stdout as the printer makes it. A match, then 300 KB that does not
# match, the pipe held open: with --line-buffered the match is out before the pipe is closed.
big=$(yes miss | head -n 60000)
t_live early 'hit\n' "$big\n" -- --line-buffered hit -
t_live early 'hit\n' "$big\n" -- --line-buffered -n hit -
t_live early 'miss\nhit\nmiss\n' "$big\n" -- --line-buffered -C1 hit -
t_live early 'hit\n' "$big\n" -- --line-buffered --heading hit -
# The elapsed times of --json and --stats differ run to run: normalise them as t_timed does.
timed=1
t_live early 'hit\n' "$big\n" -- --line-buffered --json hit -
t_live early 'hit\n' "$big\n" -- --line-buffered --stats hit -
unset timed
# Block buffered (no --line-buffered), several inputs, and output to the end only.
t_live close 'hit\n' "$big\n" -- hit -
t_live close 'hit\n' "$big\n" -- -n -A1 --heading hit - -
t_live close 'hit\n' "$big\n" -- -c hit -

# --- P12R.2b: which stdin is searched when no path is given (`is_readable_stdin`).
# A directory with `f` ("dir foo") and a stdin ("stdin foo") of each kind: a file, a FIFO
# or socket or pipe is searched instead of `./`; /dev/null, a terminal and a closed stdin are not.
scratch
file f $'dir foo\n'
file in $'stdin foo\n'
t_fifo 'stdin foo\n' foo
t_fifo 'stdin foo\n' -c foo
t_fifo 'stdin foo\n' foo -
t_fifo '' foo
t_socket 'stdin foo\n' foo
t_socket 'stdin foo\n' -c foo
t_stdin in foo
t_live close 'stdin foo\n' -- foo
t foo
t_tty foo
t_closed foo
# A FIFO or socket is not searched when a path is named, or for --files.
t_fifo 'stdin foo\n' foo f
t_socket 'stdin foo\n' foo f
t_fifo 'stdin foo\n' --files
t_socket 'stdin foo\n' --files
# --debug: the stdin line (log text on stderr: compared as empty or not only).
t_fifo 'stdin foo\n' --debug foo
t_socket 'stdin foo\n' --debug foo

# --- P12R.2d: a pattern file on a pipe is validated line by line as it arrives. `FF 0A` and the
# pipe held open: the line-1 error and exit 2 come before the writer closes (`open` requires it).
# `-f /dev/stdin` opens the same pipe by path, which is the `-f PATH` branch on a live peer.
scratch
file hay $'hit\nh\xc3\xa9llo\nmiss\n'
t_live open '\xff\n' -- -f - hay
t_live open 'ok\n' '\xff\n' -- -f - hay
t_live open 'ok\nbad\xe2\x82' '\n' -- -f - hay
t_live open '\xff\n' -- -f /dev/stdin hay
t_live open 'ok\n' '\xff\n' -- -f /dev/stdin hay
# Valid patterns split across writes: a multibyte character, a CRLF, a blank line, a last
# line with no newline.
t_live close 'h\xc3' '\xa9llo\n' -- -f - hay
t_live close 'hit\r' '\n' -- -f - hay
t_live close 'miss\r' '\nhit\r' '\n' -- -n -f - hay
t_live close '\n' '\n' -- -c -f - hay
t_live close 'mi' 'ss' -- -f - hay
t_live close 'mi' 'ss' -- -f /dev/stdin hay
t_live close 'hit\n' '\xff' -- -f - hay
t_live close 'hit\n' 'h\xc3' -- -f - hay
t_live close '' -- -f - hay
t_live close 'hit\n' -- -f - -e miss hay
