#!/usr/bin/env bash
# Differential test: run the real rg and our binary with the same arguments in
# the same directory, and compare stdout (byte for byte), the exit code, and
# whether anything was written to stderr (the stderr text itself is not compared).
#
# usage: scripts/difftest.sh [-v] [CASEFILE...]     default: testdata/diff/*.sh
#   -v   for each failing case, also show a diff of the two stdouts
# env:  RG        oracle binary       (default: the pinned build, reference/target/release/rg,
#                                      if it exists, else rg on PATH; must be $RG_VERSION)
#       LEANGREP  binary under test   (default: .lake/build/bin/leangrep)
#       Both are resolved once, before any case runs: a name without a slash on PATH, a
#       relative path from the directory this script was started in.
#       DIFFTEST_LIVE_TIMEOUT  seconds a t_live run may take (default 10; the self-test
#       shortens it)
# exit: 0 all cases pass, 1 some case fails, 2 the harness itself cannot run, or a
#       case could not be set up (a failed fixture, scratch, file or filef stops the run
#       at once, naming the line and the operation), or a binary could not be launched
#       (env's 126 or 127): a case passes only if both binaries really ran
# With no CASEFILE, scripts/difftest-selftest.sh (the harness's own regressions) runs first.
#
# A case file is bash, sourced by this script. It may call:
#   fixture NAME        work in a fresh copy of testdata/fixtures/NAME. Every file
#                       named `_gitignore` becomes `.gitignore`, and an empty
#                       `.git/` is added so rg treats the copy as a repository.
#   scratch             work in a fresh empty directory (no `.git/`)
#   file PATH TEXT      create PATH there with TEXT, verbatim
#   filef PATH FORMAT   same, but FORMAT goes through printf %b (\0, \xHH, \n ...)
#   t ARGS...           run both binaries with ARGS and compare
#   t_stdin FILE ARGS.. same, with stdin read from FILE
#   t_in SUBDIR ARGS... same as t, but run inside SUBDIR of the work directory
#   t_env K=V ARGS...   same as t, with one more variable in the (empty) environment
#   t_full ARGS...      same as t, with stdout to /dev/full, where every write fails.
#                       Only the exit code and stderr are compared.
#   t_append ARGS...    same as t, with stdout appended to `out`, a file of the work directory
#                       that holds `hit` and has a hard link `alias` (both made afresh for each
#                       binary). The compared stdout is `out` afterwards.
#   t_head N ARGS...    same as t, with stdout piped to `head -n N`, which closes the
#                       pipe after N lines. head's output is the stdout compared.
#   t_closed ARGS...    same as t, with stdin closed instead of /dev/null
#   before_each=FUNC    (a variable, not a command) call the case file's FUNC right before
#                       each binary runs, in every following case until it is unset; for
#                       state the first binary's run may change, such as access times
#                       (TESTING.md section 4, "Access times")
#   t_pty ARGS...       same as t, with stdin, stdout and stderr one terminal, made as GNOME
#                       Terminal (VTE) makes it: TIOCGPTPEER with O_CLOEXEC (A-102). What the
#                       terminal shows (stdout and stderr, with its \r\n) is the stdout compared.
#   t_timed ARGS...     same as t, except that both stdouts go through one normaliser before
#                       they are compared: it replaces the number of the two time lines of
#                       --stats and the values of every JSON duration object (see `normalise`).
#                       Nothing else is changed: byte counts and the shape of each line are
#                       still compared exactly.
#   t_stdin_timed FILE ARGS...   t_timed with stdin read from FILE, as t_stdin
#   t_live MODE CHUNK... -- ARGS...
#                       same as t, with stdin an anonymous pipe that this script writes:
#                       each CHUNK in turn (printf %b), flushed, with a short pause between
#                       them. MODE `close` then closes the pipe. MODE `open` keeps it open
#                       and requires each binary to exit before it is closed: rg not doing so
#                       is a harness error (exit 2), leangrep not doing so a failure. Every
#                       run is bounded by `timeout`: rg timing out is a harness error, and
#                       leangrep timing out a failure, even when both time out alike.
# See TESTING.md for conventions.
set -uo pipefail

RG_VERSION=15.2.0 # must match DECISIONS.md D-001
# Prepended to every command line, for both binaries (DECISIONS.md D-009):
#   -j1        one thread, so results come out in a deterministic order
#   --no-mmap  the port never mmaps, and rg's mmap path detects binary files differently
INJECT=(-j1 --no-mmap)

root=$(cd "$(dirname "$0")/.." && pwd)
verbose=0
while getopts v opt; do
  case $opt in
    v) verbose=1 ;;
    *) echo "usage: $0 [-v] [CASEFILE...]" >&2; exit 2 ;;
  esac
done
shift $((OPTIND - 1))

# resolve NAME: NAME as an absolute path to an executable, looked up on PATH when it has no
# slash, otherwise relative to the directory the script was started from. Done once, here,
# because every run happens after a `cd` into the work directory.
resolve() {
  local p
  p=$(command -v -- "$1") && [ -f "$p" ] || return
  [[ $p == /* ]] || p=$PWD/$p
  printf '%s\n' "$p"
}
ref=$root/reference
pinned=$ref/target/release/rg
[ -n "${RG:-}" ] || [ ! -x "$pinned" ] || RG=$pinned
RG=$(resolve "${RG:-rg}") || { echo "difftest: oracle ${RG:-rg} not found or not executable (set RG)" >&2; exit 2; }
LEANGREP=$(resolve "${LEANGREP:-$root/LEAN/.lake/build/bin/leangrep}") ||
  { echo "difftest: ${LEANGREP:-leangrep} not found or not executable; run 'lake build'" >&2; exit 2; }
if [ "$("$RG" --version | head -n1 | cut -d' ' -f1-2)" != "ripgrep $RG_VERSION" ]; then
  echo "difftest: $RG is not ripgrep $RG_VERSION, the version this port follows." >&2
  if [ -x "$pinned" ]; then
    echo "  The pinned one is built; unset RG, or: RG=$pinned $0" >&2
  else
    echo "  Build the pinned one (see TESTING.md); this script uses it by itself when RG is not set:" >&2
    [ -d "$ref/ripgrep" ] || echo "  $root/scripts/fetch-reference.sh" >&2
    echo "  cargo build --release --locked --manifest-path $ref/ripgrep/Cargo.toml --target-dir $ref/target" >&2
  fi
  exit 2
fi

work=$(mktemp -d) || { echo "difftest: cannot create a temporary directory" >&2; exit 2; }
trap 'rm -rf "$work"' EXIT
mkdir "$work/home" || { echo "difftest: cannot create '$work/home'" >&2; exit 2; }
dir='' sections=0 pass=0 fail=0

# setup_failed WHAT: a set-up helper (fixture, scratch, file, filef) failed. Stop the whole
# run with exit 2, naming the case file's line and the operation, so no case runs on a
# half-built directory. The helpers run in this shell (case files are sourced), so the exit
# ends the suite.
setup_failed() {
  echo "difftest: ${BASH_SOURCE[2]#"$root"/}:${BASH_LINENO[1]}: set-up failed: $1" >&2
  exit 2
}

fixture() {
  [ -d "$root/LEAN/testdata/fixtures/$1" ] || { echo "difftest: no fixture '$1'" >&2; exit 2; }
  sections=$((sections + 1)) dir=$work/s$sections
  cp -a "$root/LEAN/testdata/fixtures/$1" "$dir" || setup_failed "fixture $1: cannot copy it to '$dir'"
  # find ignores the status of -exec ... \;, so the list is read first and each mv checked.
  local g gs
  gs=$(find "$dir" -name _gitignore) || setup_failed "fixture $1: cannot list its _gitignore files"
  while IFS= read -r g; do
    [ -n "$g" ] || continue
    mv -T "$g" "${g%_gitignore}.gitignore" || setup_failed "fixture $1: cannot rename '$g' to .gitignore"
  done <<<"$gs"
  mkdir "$dir/.git" || setup_failed "fixture $1: cannot create '$dir/.git'"
}

scratch() {
  sections=$((sections + 1)) dir=$work/s$sections
  mkdir "$dir" || setup_failed "scratch: cannot create '$dir'"
}

file() {
  [ -n "$dir" ] || setup_failed "file $1: call 'fixture' or 'scratch' first"
  mkdir -p "$(dirname "$dir/$1")" && printf '%s' "$2" >"$dir/$1" || setup_failed "file $1: cannot write it"
}

filef() {
  [ -n "$dir" ] || setup_failed "filef $1: call 'fixture' or 'scratch' first"
  mkdir -p "$(dirname "$dir/$1")" && printf '%b' "$2" >"$dir/$1" || setup_failed "filef $1: cannot write it"
}

# run_one BIN OUT STDIN ARGS...: empty environment, so no RIPGREP_CONFIG_PATH and
# no user-level git config or global gitignore can leak into either run.
# STDIN is a file, or the word `closed`, `live` (see live_feed), `fifo` (a named FIFO that a
# background writer fills with `$fifo_data`, as `printf %b`), or `socket` or `tty` (a socket pair's
# end holding `$fifo_data`, or a pty's slave, made by a python wrapper: see t_fifo, t_socket,
# t_tty). The caller's `sink` says where stdout goes:
# unset (a file), `full` or `head:N`.
# OUT.code is written only after the binary has run, and the last run's files are
# removed first. So if the directory or stdin cannot be set up, nothing stale is
# left to compare, and run_one fails.
run_one() {
  local bin=$1 out=$2 stdin=$3
  shift 3
  if [ -n "${before_each:-}" ]; then "$before_each" || setup_failed "before_each $before_each failed"; fi
  rm -f "$out.stdout" "$out.stderr" "$out.code" "$out.open" "$out.early"
  (
    cd "$dir/${cwd:-}" || exit
    cmd=(env -i HOME="$work/home" PATH=/usr/bin:/bin ${extra_env:+"$extra_env"}
      "$bin" "${INJECT[@]}" "$@")
    if [ "$stdin" = live ]; then live_feed "$out" "${cmd[@]}"; exit; fi
    case $stdin in
      closed) exec <&- ;;
      fifo)
        mkfifo "$out.fifo" || exit
        printf '%b' "$fifo_data" >"$out.fifo" & # opens when the binary does
        trap 'kill $! 2>/dev/null; rm -f "$out.fifo"' EXIT
        exec <"$out.fifo" || exit ;;
      socket | tty)
        # Not a file: the wrapper makes the descriptor and execs the command with it as stdin.
        cmd=(python3 -I -c 'import os, sys
kind, data = sys.argv[1], sys.argv[2].encode().decode("unicode_escape").encode("latin-1")
if kind == "socket":
    import socket
    a, b = socket.socketpair()
    b.sendall(data)
    b.close()
    fd = a.fileno()
else:
    fd = os.openpty()[1]
os.dup2(fd, 0)
os.execvp(sys.argv[3], sys.argv[3:])' "$stdin" "$fifo_data" "${cmd[@]}") ;;
      *) exec <"$stdin" || exit ;;
    esac
    case ${sink:-file} in
      file) "${cmd[@]}" >"$out.stdout" 2>"$out.stderr"; echo $? >"$out.code" ;;
      full) : >"$out.stdout"; "${cmd[@]}" >/dev/full 2>"$out.stderr"; echo $? >"$out.code" ;;
      append)
        # P12R.4: stdout is `out`, a file of this directory with a hard link `alias`, both made
        # afresh for each binary; what is compared is `out` afterwards.
        rm -f out alias && printf 'hit\n' >out && ln out alias || exit
        "${cmd[@]}" >>out 2>"$out.stderr"; echo $? >"$out.code"
        cp out "$out.stdout"; rm -f out alias ;;
      head:*)
        "${cmd[@]}" 2>"$out.stderr" | head -n "${sink#head:}" >"$out.stdout"
        echo "${PIPESTATUS[0]}" >"$out.code" ;;
      pty)
        # The wrapper puts the terminal on descriptors 0 to 2, runs the command, and copies
        # what the terminal received to its own stdout; its exit code is the command's.
        python3 -I -c 'import fcntl, os, sys
m = os.open("/dev/ptmx", os.O_RDWR | os.O_NOCTTY)
fcntl.ioctl(m, 0x40045431, b"\0\0\0\0")  # TIOCSPTLCK 0: unlock the pty
p = fcntl.ioctl(m, 0x5441, os.O_RDWR | os.O_NOCTTY | os.O_CLOEXEC)  # TIOCGPTPEER, as VTE
pid = os.fork()
if pid == 0:
    os.setsid()
    for fd in (0, 1, 2):
        os.dup2(p, fd)
    os.execvp(sys.argv[1], sys.argv[1:])
os.close(p)
out = bytearray()
while True:
    try:
        chunk = os.read(m, 65536)
    except OSError:  # EIO: the command and its terminal are gone
        break
    if not chunk:
        break
    out += chunk
_, status = os.waitpid(pid, 0)
sys.stdout.buffer.write(out)
sys.exit(os.waitstatus_to_exitcode(status))' "${cmd[@]}" >"$out.stdout" 2>"$out.stderr"
        echo $? >"$out.code" ;;
    esac
  )
  [ -e "$out.code" ]
}

# live_feed OUT CMD...: run CMD with stdin the read end of a pipe whose write end only this
# shell holds (fd 3), and write `live_chunks` to it (see t_live). OUT.open is `yes` when, in
# MODE `open`, CMD exited while the pipe was still open. SIGPIPE is ignored here, after CMD
# started, so that a write after CMD exited fails instead of killing the shell, and CMD does
# not inherit the ignored signal. Every wait is bounded: `timeout` kills a CMD that hangs.
live_timeout=${DIFFTEST_LIVE_TIMEOUT:-10}
live_feed() {
  local out=$1 i open=no chunk
  shift
  exec 3> >(timeout -k 1 "$live_timeout" "$@" >"$out.stdout" 2>"$out.stderr"
    echo $? >"$out.tmp" && mv "$out.tmp" "$out.code")
  trap '' PIPE
  for chunk in "${live_chunks[@]}"; do
    printf '%b' "$chunk" >&3 2>/dev/null || break
    sleep 0.05
  done
  if [ "$live_mode" = open ]; then
    for ((i = 0; i < 250; i++)); do
      [ -e "$out.code" ] && { open=yes; break; }
      sleep 0.02
    done
  fi
  echo "$open" >"$out.open"
  if [ "$live_mode" = early ]; then
    # Wait for the first line of output while the pipe is still open, and keep it.
    for ((i = 0; i < 250; i++)); do
      [ "$(wc -l <"$out.stdout")" -gt 0 ] && break
      sleep 0.02
    done
    head -n 1 "$out.stdout" >"$out.early"
  fi
  exec 3>&-
  for ((i = 0; i < (live_timeout + 5) * 50; i++)); do
    [ -e "$out.code" ] && return 0
    sleep 0.02
  done
  return 1
}

# normalise: stdin to stdout, with every elapsed time replaced by <T>. The times of one run
# differ from the next, so a case that prints them cannot be compared byte for byte. Three
# forms exist: the two lines of --stats (`0.000123 seconds spent searching`, `... total`), and
# the duration object of --json in the key order of the printer's messages
# (`"secs":0,"nanos":123456,"human":"0.000123s"`) and in the sorted order of the summary
# (`"human":...,"nanos":...,"secs":...`). LC_ALL=C: the output may hold any bytes.
normalise() {
  LC_ALL=C sed -E \
    -e 's/^[0-9]+\.[0-9]{6} seconds (spent searching|total)$/<T> seconds \1/' \
    -e 's/"secs":[0-9]+,"nanos":[0-9]{1,9},"human":"[0-9]+\.[0-9]{6}s"/"secs":<T>,"nanos":<T>,"human":"<T>"/g' \
    -e 's/"human":"[0-9]+\.[0-9]{6}s","nanos":[0-9]{1,9},"secs":[0-9]+/"human":"<T>","nanos":<T>,"secs":<T>/g'
}

compare() { # STDIN ARGS...
  [ -n "$dir" ] || { echo "difftest: call 'fixture' or 'scratch' before 't'" >&2; exit 2; }
  local stdin=$1 where="${BASH_SOURCE[2]#"$root"/}:${BASH_LINENO[1]}" why=''
  shift
  run_one "$RG" "$work/rg" "$stdin" "$@" && run_one "$LEANGREP" "$work/lg" "$stdin" "$@" || {
    echo "difftest: $where: the case did not run: cannot enter '${cwd:-.}' or read stdin from '$stdin'" >&2
    exit 2
  }
  local rc lc
  rc=$(<"$work/rg.code") lc=$(<"$work/lg.code")
  # env exits 126 or 127 when it cannot start the binary (not found, not executable, or a
  # missing interpreter or loader); neither rg nor leangrep exits with either code itself.
  # That is a broken harness, not a result, even if both sides failed the same way.
  local side
  for side in rg:"$rc" lg:"$lc"; do
    case ${side#*:} in 126 | 127)
      echo "difftest: $where: ${side%%:*} could not be launched (exit ${side#*:}):" >&2
      head -n 3 "$work/${side%%:*}.stderr" >&2
      exit 2 ;;
    esac
  done
  if [ -n "${live_mode:-}" ]; then
    # timeout's 124, or 137 after its -k: the run was killed, so it is not a result.
    case $rc in 124 | 137)
      echo "difftest: $where: rg timed out on a live pipe (exit $rc)" >&2
      exit 2 ;;
    esac
    case $lc in 124 | 137) why+=" [leangrep timed out (exit $lc)]" ;; esac
  fi
  if [ "${live_mode:-}" = early ]; then
    # What each binary had printed (its first line) before the pipe was closed.
    [ -s "$work/rg.early" ] || {
      echo "difftest: $where: rg printed nothing while stdin was held open" >&2
      exit 2
    }
    cmp -s "$work/rg.early" "$work/lg.early" ||
      why+=" [leangrep's first line while stdin was held open differs from rg's]"
  fi
  if [ "${live_mode:-}" = open ]; then
    [ "$(<"$work/rg.open")" = yes ] || {
      echo "difftest: $where: rg did not exit while stdin was held open (exit $rc)" >&2
      exit 2
    }
    [ "$(<"$work/lg.open")" = yes ] || why+=" [leangrep did not exit while stdin was held open]"
  fi
  [ "$rc" = "$lc" ] || why+=" [exit: rg=$rc leangrep=$lc]"
  local rgout=$work/rg.stdout lgout=$work/lg.stdout
  if [ -n "${timed:-}" ]; then
    normalise <"$rgout" >"$work/rg.norm" && normalise <"$lgout" >"$work/lg.norm" || {
      echo "difftest: $where: the normaliser failed" >&2
      exit 2
    }
    rgout=$work/rg.norm lgout=$work/lg.norm
  fi
  cmp -s "$rgout" "$lgout" || why+=" [stdout differs]"
  if [ -s "$work/rg.stderr" ] && [ ! -s "$work/lg.stderr" ]; then
    why+=" [rg wrote to stderr, leangrep did not]"
  elif [ ! -s "$work/rg.stderr" ] && [ -s "$work/lg.stderr" ]; then
    why+=" [leangrep wrote to stderr, rg did not]"
  fi
  if [ -z "$why" ]; then
    pass=$((pass + 1))
    return
  fi
  fail=$((fail + 1))
  echo "FAIL $where: rg ${*@Q}$why"
  if [ "$verbose" = 1 ]; then
    diff -u --label rg --label leangrep \
      <(cat -v "$rgout") <(cat -v "$lgout") | head -n 40 | sed 's/^/    /'
    [ -s "$work/lg.stderr" ] && head -n 5 "$work/lg.stderr" | sed 's/^/    leangrep stderr: /'
  fi
}

t() { compare /dev/null "$@"; }
t_in() {
  local cwd=$1
  shift
  compare /dev/null "$@"
}
t_env() { # NAME=VALUE ARGS...: like t, with one more environment variable
  local extra_env=$1
  shift
  compare /dev/null "$@"
}
t_stdin() {
  local stdin=$dir/$1
  shift
  compare "$stdin" "$@"
}
t_full() { # ARGS...: stdout is /dev/full
  local sink=full
  compare /dev/null "$@"
}
t_append() { # ARGS...: stdout is `>>out`, `out` having a hard link `alias` (P12R.4)
  local sink=append
  compare /dev/null "$@"
}
t_head() { # N ARGS...: stdout is a pipe to `head -n N`
  local sink=head:$1
  shift
  compare /dev/null "$@"
}
t_closed() { compare closed "$@"; } # ARGS...: stdin is closed
t_pty() { local sink=pty; compare /dev/null "$@"; } # ARGS...: all three on a VTE-made terminal
t_fifo() { local fifo_data=$1; shift; compare fifo "$@"; } # DATA ARGS...: stdin is a named FIFO
t_socket() { local fifo_data=$1; shift; compare socket "$@"; } # DATA ARGS...: stdin is a socket
t_tty() { local fifo_data=''; compare tty "$@"; } # ARGS...: stdin is a terminal (a pty)
t_timed() { # ARGS...: like t, with the elapsed times of both stdouts normalised
  local timed=1
  compare /dev/null "$@"
}
t_stdin_timed() { # FILE ARGS...: t_timed with stdin read from FILE
  local timed=1 stdin=$dir/$1
  shift
  compare "$stdin" "$@"
}
t_live() { # MODE CHUNK... -- ARGS...: stdin is a pipe written by this script
  local live_mode=$1 live_chunks=()
  shift
  while [ $# -gt 0 ] && [ "$1" != -- ]; do live_chunks+=("$1"); shift; done
  [ $# -gt 0 ] && [[ $live_mode = open || $live_mode = close || $live_mode = early ]] || {
    echo "difftest: t_live: usage: t_live open|close|early CHUNK... -- ARGS..." >&2
    exit 2
  }
  shift
  compare live "$@"
}

if [ $# -eq 0 ]; then
  "$root/scripts/difftest-selftest.sh" || { echo "difftest: the harness's self-test failed" >&2; exit 2; }
  set -- "$root"/LEAN/testdata/diff/*.sh
fi
for casefile in "$@"; do
  [ -f "$casefile" ] || { echo "difftest: no such case file: $casefile" >&2; exit 2; }
  dir='' before_each=''
  # shellcheck disable=SC1090
  source "$casefile"
done

echo "difftest: $pass passed, $fail failed"
[ "$fail" -eq 0 ]
