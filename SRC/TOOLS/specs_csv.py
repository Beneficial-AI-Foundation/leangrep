#!/usr/bin/env python3
"""The VeriApps Guide's name and options for SRC/scripts/gen-specs-csv.py, which does the work.
    python3 SRC/TOOLS/specs_csv.py --output specs.csv    write it from the PRIMARY docstrings
    python3 SRC/TOOLS/specs_csv.py --check               exit 1 if it, or the Challenge, is out of date"""
import pathlib, subprocess, sys

options = sys.argv[1:]
if options == ['--check']:
    args = ['--check', 'SRC/LEAN/SPEC', 'specs.csv']
elif len(options) == 2 and options[0] == '--output':
    args = ['SRC/LEAN/SPEC', str(pathlib.Path(options[1]).absolute())]
else:
    sys.exit(__doc__)
root = pathlib.Path(__file__).resolve().parents[2]
sys.exit(subprocess.call([sys.executable, '-I', 'SRC/scripts/gen-specs-csv.py', *args], cwd=root))
