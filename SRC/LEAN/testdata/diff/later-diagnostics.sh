# Later tier (P11.12): `--debug` and `--trace`, and the "similar flags" hint after an unrecognised
# flag. The harness compares stdout, the exit code and whether stderr is empty, not its text, so
# each case checks that the flag changes nothing else (the same stdout and exit code as without
# it) and that both binaries write something to stderr, or nothing: every run that gets past the
# special modes logs from `config.rs` or `parse.rs` first, and `--debug --version` logs nothing.
# The text of the log lines and of the hint is checked by the `flags-parse` suite. The other
# crates' log lines are not ported (D-027, PR-5): that is why no case here depends on one.
# Only flags that are supported without P11.9a, P11.10 and P11.11a are used (P11.13 combines the
# rest). Every config file here has a hidden name, so a search of `./` does not list it.

HAY='Foo
foo
bar
foo bar
'

scratch
file hay "$HAY"
file other 'foo other
'
mkdir "$dir/sub" && printf 'foo in sub\n' >"$dir/sub/s.txt"

# A search of one file, with each flag and with both, in both orders: the last one wins.
t foo hay
t --debug foo hay
t --trace foo hay
t --trace --debug foo hay
t --debug --trace foo hay
t --debug --debug foo hay

# The output modes, the way the other modes search.
t --debug -c foo hay
t --debug -l foo hay
t --debug -q foo hay
t --debug -n foo hay
t --debug -o foo hay
t --debug --count-matches foo hay
t --trace -c foo hay sub
t --trace -n foo
t --debug --files
t --trace --files
t --debug --files hay sub
t_timed --debug --stats foo hay
t_timed --debug --json foo hay
t_timed --trace --json foo hay

# No match: exit 1, and a pattern or a path that is wrong: exit 2.
t --debug nomatch hay
t --trace nomatch hay
t --debug 'a(' hay
t --trace 'a(' hay
t --debug foo missing
t --debug foo hay missing
t --debug
t --trace
t --debug -m x foo hay
t --debug -m 1 foo hay

# Messages: --debug is not a message, so --no-messages does not hide it (and does not change
# the exit code of an error either).
t --debug --no-messages foo hay
t --debug --no-messages foo hay missing
t --no-messages --debug foo hay
t --debug --no-ignore-messages foo hay
t --debug --messages foo hay

# No path: ./ is searched, or stdin when it is not a terminal and not empty: the heuristic.
t --debug foo
t --trace foo
t_stdin hay --debug foo
t_stdin hay --trace foo
t_stdin hay --debug foo -
t_stdin hay --debug --files
t_stdin hay --debug foo hay

# A symbolic link that is not followed is skipped, and the skip is logged; the other files are
# searched as before.
ln -s hay "$dir/link"
ln -s nonexistent "$dir/broken"
t --debug foo
t --debug --files
t --trace -c foo
t --debug foo link

# The configuration file: --debug, or --trace, in the file or on the line; the file's lines are
# logged. A missing file, a directory and an empty variable each log and may print a message.
file .rc '-n
'
file .rc-debug '--debug
-n
'
file .rc-trace '--trace'
file .rc-empty ''
file .rc-hidden '--no-messages
--debug'
mkdir "$dir/adir"
t_env RIPGREP_CONFIG_PATH=.rc foo hay
t_env RIPGREP_CONFIG_PATH=.rc --debug foo hay
t_env RIPGREP_CONFIG_PATH=.rc --trace foo hay
t_env RIPGREP_CONFIG_PATH=.rc-debug foo hay
t_env RIPGREP_CONFIG_PATH=.rc-trace foo hay
t_env RIPGREP_CONFIG_PATH=.rc-trace --debug foo hay
t_env RIPGREP_CONFIG_PATH=.rc-debug --no-config foo hay
t_env RIPGREP_CONFIG_PATH=.rc-empty --debug foo hay
t_env RIPGREP_CONFIG_PATH=.rc-hidden foo hay missing
t_env RIPGREP_CONFIG_PATH=nope --debug foo hay
t_env RIPGREP_CONFIG_PATH=nope --debug --no-messages foo hay
t_env RIPGREP_CONFIG_PATH=adir --debug foo hay
t_env RIPGREP_CONFIG_PATH= --debug foo hay
t_env RIPGREP_CONFIG_PATH=.rc-debug -c foo hay

# --no-config: logged (`parse.rs`), and no file is read.
t --debug --no-config foo hay
t --trace --no-config foo hay
t_env RIPGREP_CONFIG_PATH=.rc --debug --no-config foo hay

# The special modes return before anything is logged: nothing on stderr, in either order. Their
# text is our own (D-015), so stdout is cut at 0 lines, where the exit code (0 on a broken pipe)
# and whether stderr is empty are compared, as `core-edge.sh` does. With stdout to /dev/full
# the write fails at once in both and is reported: exit 2, a message, and still no log line.
t_head 0 --debug --version
t_head 0 --trace --version
t_head 0 --version --debug
t_head 0 --debug -V
t_head 0 --debug -h
t_head 0 --debug --help
t_head 0 --trace -h
t_head 0 --help --trace
t_head 0 --trace --debug --help
t_full --debug --version
t_full --trace -h
# The file is not read for a special mode: no message about a missing one (`sink` is the harness's
# variable that `t_head` sets; `t_env` has no `head` form).
sink=head:0 t_env RIPGREP_CONFIG_PATH=nope --debug --version
sink=head:0 t_env RIPGREP_CONFIG_PATH=nope --version
sink=head:0 t_env RIPGREP_CONFIG_PATH=.rc-debug --help

# A parse error comes before `set_log_levels`: only the error (exit 2), with or without the flag.
t --debug --no-such-flag foo hay
t --no-such-flag --debug foo hay
t --debug -m x foo hay
t --debug --context-separator
t --debug -j x foo hay

# Unrecognised flags: exit 2 with a hint when a name is near, without one when none is. The
# hint is on stderr in both binaries either way, so these cases check the exit code and stdout.
t --colour foo hay
t --no-ignor foo hay
t --sortt foo hay
t --null-dat foo hay
t --hidde foo hay
t --type-ad foo hay
t --context-sep foo hay
t --no-file-name foo hay
t --debgu foo hay
t --fles foo hay
t --ab foo hay
t --zzzzzz foo hay
t --line foo hay
t --debug --colour foo hay
t --colour --debug foo hay
t -@ foo hay
t --debug -@ foo hay

# `--x` and `--i` are not unrecognised: the parser's map holds short and long names together,
# so `--x` is `-x` and `--i` is `-i`.
t --x foo hay
t --i foo hay
t --debug --x foo hay
t --debug --i FOO hay
