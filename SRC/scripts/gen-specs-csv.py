"""Writes specs.csv from the PRIMARY docstrings of SRC/LEAN/SPEC: category rows, topic rows, one row per spec.
    python3 -I SRC/scripts/gen-specs-csv.py SRC/LEAN/SPEC specs.csv           (from the repository root; A-87)
    python3 -I SRC/scripts/gen-specs-csv.py --check SRC/LEAN/SPEC specs.csv   exit 1 if specs.csv is not what it writes (CI, A-94)
A new PRIMARY file needs a line in `topics`."""
import csv, io, re, sys, pathlib
check = sys.argv[1:2] == ['--check']
args = sys.argv[2:] if check else sys.argv[1:]
spec = pathlib.Path(args[0]) / 'LeangrepSpec/SPECS_FOR_HUMANS'
topics = [('Correctness', 'LineMatching.lean', 'Line matching'), ('Correctness', 'RegexEngine.lean', 'Regex engine'),
          ('Correctness', 'Globs.lean', 'Globs'), ('Correctness', 'IgnoreRules.lean', 'Ignore rules')]
out = io.StringIO(newline='')
w = csv.writer(out, lineterminator='\n')
w.writerow(['Folder', 'Topic', 'Specification description', 'Lean name'])
for cat in ['Security', 'Privacy', 'Stability', 'Correctness']:
    w.writerow([cat, '', '', ''])
    for c, f, topic in topics:
        if c != cat: continue
        w.writerow(['', topic, '', ''])
        for m in re.finditer(r'/--PRIMARY SPEC\n((?:(?!/--).)*?)\n-/\ndef _root_\.LeangrepSpec\.(\w+) ', (spec / c / f).read_text(), re.S):
            w.writerow(['', '', ' '.join(m.group(1).split()), m.group(2)])
csv_path = pathlib.Path(args[1])
if check:
    if not csv_path.exists() or csv_path.read_text(encoding='utf-8') != out.getvalue():
        sys.exit(f'{csv_path} differs from the PRIMARY docstrings: run SRC/scripts/gen-specs-csv.py {args[0]} {args[1]}')
    print(f'{csv_path}: matches the PRIMARY docstrings')
else:
    csv_path.write_text(out.getvalue(), encoding='utf-8', newline='')
