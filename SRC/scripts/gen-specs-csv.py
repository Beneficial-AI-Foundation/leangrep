"""Writes specs.csv from the PRIMARY docstrings of SRC/LEAN/SPEC: category rows, topic rows, one row per spec.
    python3 -I SRC/scripts/gen-specs-csv.py SRC/LEAN/SPEC specs.csv   (from the repository root; A-87)
A new PRIMARY file needs a line in `topics`."""
import csv, re, sys, pathlib
spec = pathlib.Path(sys.argv[1]) / 'LeangrepSpec/SPECS_FOR_HUMANS'
topics = [('Correctness', 'LineMatching.lean', 'Line matching'), ('Correctness', 'RegexEngine.lean', 'Regex engine'),
          ('Correctness', 'Globs.lean', 'Globs'), ('Correctness', 'IgnoreRules.lean', 'Ignore rules')]
w = csv.writer(open(sys.argv[2], 'w', newline='', encoding='utf-8'), lineterminator='\n')
w.writerow(['Folder', 'Topic', 'Specification description', 'Lean name'])
for cat in ['Security', 'Privacy', 'Stability', 'Correctness']:
    w.writerow([cat, '', '', ''])
    for c, f, topic in topics:
        if c != cat: continue
        w.writerow(['', topic, '', ''])
        for m in re.finditer(r'/--PRIMARY SPEC\n((?:(?!/--).)*?)\n-/\ndef _root_\.LeangrepSpec\.(\w+) ', (spec / c / f).read_text(), re.S):
            w.writerow(['', '', ' '.join(m.group(1).split()), m.group(2)])
