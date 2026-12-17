#!/usr/bin/env python3
"""Fail unless the program's --version is the Lake package's version.
    python3 SRC/packaging/check_version.py SRC/LEAN/lakefile.lean path/to/leangrep
The version is written twice: in lakefile.lean and in CODE/Leangrep/Core/Flags/Doc/Version.lean, which
the program prints (DECISIONS.md A-93). This checks that the two agree (CI runs it after the build); it
cannot tell whether either is the version of the release being built."""
import re, subprocess, sys

lakefile, program = sys.argv[1:]
found = re.findall(r'^\s*version := v!"([^"]+)"', open(lakefile, encoding='utf-8').read(), re.M)
if len(found) != 1:
    sys.exit(f'{lakefile}: expected one package version, found {len(found)}')
try:
    run = subprocess.run([program, '--version'], capture_output=True, text=True)
except OSError as e:
    sys.exit(f'{program} --version did not run: {e}')
printed = run.stdout.splitlines()[0] if run.stdout else ''
if run.returncode != 0 or not printed.startswith(f'leangrep {found[0]} '):
    sys.exit(f'{lakefile} says version {found[0]}, but {program} --version printed {printed!r} (exit {run.returncode})')
print(f'version ok: {found[0]}')
