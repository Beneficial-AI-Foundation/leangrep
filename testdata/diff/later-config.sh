# Later tier (P11.11b): the configuration file (`RIPGREP_CONFIG_PATH`, `--no-config`), the message
# flags (`--no-messages`, `--no-ignore-messages` and their negations) and the buffering flags
# (`--line-buffered`, `--block-buffered`). A case gives the file's name with `t_env`, which sets
# the one variable the harness otherwise clears; the paths are relative to the directory the case
# runs in. Every config file here has a hidden name, so a search of `./` does not list it. No case
# uses a flag of P11.9a, P11.10 or P11.11a (P11.13 combines them). Not here, because the two
# binaries differ on purpose (TESTING.md "Known divergences"): `--help` in the file (rg panics,
# exit 101) and a line that is not UTF-8 (rg keeps it as an argument).
#
# Whether anything goes to stderr is compared, not its text, so most of the facts below show up
# as "a message" or "no message".

HAY='Foo
foo
bar
foo bar
'

# The file's format: comments, blank lines, trimmed lines, CRLF, a last line without a newline.
scratch
file hay "$HAY"
file .rc '# a comment

   -n
-i
'
filef .rc-crlf '-n\r\n  -i \r\n# comment\r\n'
file .rc-nonl '-n'
file .rc-hashes '#-n
  # -i
-i'
file .rc-empty ''
file .rc-blank '


# only a comment
'
file .rc-eq '--max-count=1'
file .rc-value '-m
1'
file .rc-short '-m1'
t_env RIPGREP_CONFIG_PATH=.rc foo hay
t_env RIPGREP_CONFIG_PATH=.rc-crlf foo hay
t_env RIPGREP_CONFIG_PATH=.rc-nonl foo hay
t_env RIPGREP_CONFIG_PATH=.rc-hashes foo hay
t_env RIPGREP_CONFIG_PATH=.rc-empty foo hay
t_env RIPGREP_CONFIG_PATH=.rc-blank foo hay
t_env RIPGREP_CONFIG_PATH=.rc-eq foo hay
t_env RIPGREP_CONFIG_PATH=.rc-value foo hay
t_env RIPGREP_CONFIG_PATH=.rc-short foo hay
t_env "RIPGREP_CONFIG_PATH=$dir/.rc" foo hay

# The file's arguments come before the command line's: the command line wins.
t_env RIPGREP_CONFIG_PATH=.rc -N foo hay
t_env RIPGREP_CONFIG_PATH=.rc -s foo hay
t_env RIPGREP_CONFIG_PATH=.rc-eq -m2 foo hay
t_env RIPGREP_CONFIG_PATH=.rc -c foo hay

# --no-config on the command line skips the file, wherever it is, and once or twice is the same.
t_env RIPGREP_CONFIG_PATH=.rc --no-config foo hay
t_env RIPGREP_CONFIG_PATH=.rc foo --no-config hay
t_env RIPGREP_CONFIG_PATH=.rc --no-config --no-config foo hay
t_env RIPGREP_CONFIG_PATH=nope --no-config foo hay
t --no-config foo hay
# In the file it does nothing: the file is read already.
file .rc-noconfig '--no-config
-n'
t_env RIPGREP_CONFIG_PATH=.rc-noconfig foo hay

# A missing file and a directory: a message, then the search goes on. The message is hidden by
# --no-messages on the command line (not by the one in a file that cannot be read), and an empty
# variable gives no message.
mkdir "$dir/adir"
t_env RIPGREP_CONFIG_PATH=nope foo hay
t_env RIPGREP_CONFIG_PATH=adir foo hay
t_env RIPGREP_CONFIG_PATH=nope --no-messages foo hay
t_env RIPGREP_CONFIG_PATH=adir --no-messages foo hay
t_env RIPGREP_CONFIG_PATH=nope --no-messages --messages foo hay
t_env RIPGREP_CONFIG_PATH= foo hay

# A pattern in the file is the first positional argument; `-e` in the file makes both words of
# the command line paths.
file .rc-pat 'foo'
file .rc-e '-e
bar'
file .rc-e2 '-e
foo
-n'
t_env RIPGREP_CONFIG_PATH=.rc-pat hay
t_env RIPGREP_CONFIG_PATH=.rc-pat -n hay
t_env RIPGREP_CONFIG_PATH=.rc-e hay hay
t_env RIPGREP_CONFIG_PATH=.rc-e foo hay
t_env RIPGREP_CONFIG_PATH=.rc-e2 -e bar hay
t_env RIPGREP_CONFIG_PATH=.rc-e2 -c hay

# A bad flag value, an unknown flag, and a flag that needs a value, all in the file: exit 2, as
# on the command line.
file .rc-bad '-m
x'
file .rc-unknown '--no-such-flag'
file .rc-novalue '-m'
t_env RIPGREP_CONFIG_PATH=.rc-bad foo hay
t_env RIPGREP_CONFIG_PATH=.rc-unknown foo hay
t_env RIPGREP_CONFIG_PATH=.rc-novalue foo hay

# --no-messages in the file hides what comes after it (a missing path), and the exit code stays
# 2: `err_message!` sets `errored` first. --messages on the command line brings it back.
file .rc-nomsg '--no-messages'
t_env RIPGREP_CONFIG_PATH=.rc-nomsg foo hay missing
t_env RIPGREP_CONFIG_PATH=.rc-nomsg --messages foo hay missing
t_env RIPGREP_CONFIG_PATH=.rc-nomsg -q foo hay missing

# Each flag of this task in a file, and all four together.
file .rc-line '--line-buffered'
file .rc-block '--block-buffered'
file .rc-nim '--no-ignore-messages'
file .rc-all '--line-buffered
--block-buffered
--no-messages
--no-ignore-messages'
t_env RIPGREP_CONFIG_PATH=.rc-line foo hay
t_env RIPGREP_CONFIG_PATH=.rc-block foo hay
t_env RIPGREP_CONFIG_PATH=.rc-nim foo hay
t_env RIPGREP_CONFIG_PATH=.rc-all foo hay missing
t_env RIPGREP_CONFIG_PATH=.rc-all --messages foo hay missing

# --no-messages: an error still exits 2, only its message goes.
t --no-messages foo hay missing
t --no-messages foo missing
t --no-messages -q foo hay missing
t --no-messages -q foo missing hay
t --no-messages --messages foo hay missing
t --messages --no-messages foo hay missing
t --no-messages foo hay
t -q foo hay missing

# A bad `.ignore` glob: a message in both binaries. --no-ignore-messages and --no-messages hide
# it, --ignore-messages (after --no-ignore-messages) and --messages (after --no-messages) bring
# it back, and a flag does not undo the other.
scratch
file hay "$HAY"
file .ignore 'a
{b
'
t foo
t --no-ignore-messages foo
t --no-messages foo
t --no-ignore-messages --ignore-messages foo
t --no-messages --messages foo
t --no-ignore-messages --messages foo
t --no-messages --ignore-messages foo
t --ignore-messages --no-ignore-messages foo
t --no-ignore-messages -c foo
file .rc-nim '--no-ignore-messages'
file .rc-nomsg '--no-messages'
t_env RIPGREP_CONFIG_PATH=.rc-nim foo
t_env RIPGREP_CONFIG_PATH=.rc-nomsg foo
t_env RIPGREP_CONFIG_PATH=.rc-nim --ignore-messages foo
t_env RIPGREP_CONFIG_PATH=.rc-nomsg --messages foo

# The buffering flags change when output is flushed, not what it is: both orders, negated, and
# a pipe that closes after a few lines. The last one given decides, and a negation gives back the
# default (block buffering when stdout is not a terminal). `big` holds far more than a pipe does,
# so the writer always meets the closed pipe; with a few lines the race with `head` would decide.
scratch
file hay "$(for i in 1 2 3 4 5 6 7 8 9 10; do echo "foo $i"; done)
"
file big "$(seq -f 'foo %.0f' 100000)
"
file .rc-line '--line-buffered'
file .rc-block '--block-buffered'
t --line-buffered foo hay
t --block-buffered foo hay
t_head 1 --line-buffered foo big
t_head 1 --block-buffered foo big
t_head 1 --line-buffered --block-buffered foo big
t_head 1 --block-buffered --line-buffered foo big
t_head 1 --line-buffered --no-line-buffered foo big
t_head 1 --block-buffered --no-block-buffered foo big
t_head 1 --no-line-buffered foo big
t_head 1 --no-block-buffered foo big
t_head 1 --line-buffered --no-block-buffered foo big
t_head 1 --block-buffered --no-line-buffered foo big
t_head 3 -n --line-buffered foo big
t_head 3 -n --block-buffered foo big
t_head 3 --line-buffered --files
t_head 1 --block-buffered -c foo big
t_env RIPGREP_CONFIG_PATH=.rc-line foo hay
t_env RIPGREP_CONFIG_PATH=.rc-block --line-buffered foo hay
t_env RIPGREP_CONFIG_PATH=.rc-line --block-buffered foo hay
