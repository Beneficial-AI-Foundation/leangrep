"""Writes specs.csv from the PRIMARY docstrings of SRC/LEAN/SPEC: category rows, topic rows, one row per spec.
    python3 -I SRC/scripts/gen-specs-csv.py SRC/LEAN/SPEC specs.csv           (from the repository root; A-87)
    python3 -I SRC/scripts/gen-specs-csv.py --check SRC/LEAN/SPEC specs.csv   exit 1 if specs.csv is not what it writes (CI, A-94)
Both modes also check the VeriApps Challenge (SPEC/Challenge.lean, SPEC/Challenge/<Category>/<Topic>.lean; A-91, A-95),
the certificate's standard: one `theorem <name> : LeangrepSpec.<name> := sorry` per PRIMARY spec, in the file of its
topic, under the same docstring (without the PRIMARY SPEC marker), and every topic file imported. The Challenge is
written by hand: on a difference this script says which claim differs and exits 1.
A new PRIMARY file needs a line in `topics`."""
import csv, io, re, sys, pathlib
check = sys.argv[1:2] == ['--check']
args = sys.argv[2:] if check else sys.argv[1:]
spec = pathlib.Path(args[0]) / 'LeangrepSpec/SPECS_FOR_HUMANS'
topics = [('Correctness', 'LineMatching.lean', 'Line matching'), ('Correctness', 'RegexEngine.lean', 'Regex engine'),
          ('Correctness', 'Globs.lean', 'Globs'), ('Correctness', 'IgnoreRules.lean', 'Ignore rules')]
primary = []  # (category, file, name, docstring) in specs.csv order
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
            primary.append((c, f, m.group(2), ' '.join(m.group(1).split())))

def challenge_problems():
    """Differences between the Challenge and the PRIMARY specs, one message each."""
    root = pathlib.Path(args[0])
    problems = []
    main = (root / 'Challenge.lean').read_text() if (root / 'Challenge.lean').exists() else ''
    claims = {}
    for p in sorted((root / 'Challenge').rglob('*.lean')):
        rel = p.relative_to(root / 'Challenge')
        if 'Challenge.' + '.'.join(rel.with_suffix('').parts) not in re.findall(r'^import (\S+)', main, re.M):
            problems.append(f'SPEC/Challenge.lean does not import Challenge/{rel}')
        text = p.read_text()
        found = re.findall(r'theorem (\w+) : LeangrepSpec\.(\w+) := sorry', text)
        docs = dict((m.group(2), ' '.join(m.group(1).split())) for m in
                    re.finditer(r'/--\s*((?:(?!-/).)*?)\s*-/\s*theorem (\w+) : LeangrepSpec\.\w+ := sorry', text, re.S))
        for thm, prop in found:
            if thm != prop: problems.append(f'Challenge/{rel}: theorem {thm} states LeangrepSpec.{prop}')
            if thm in claims: problems.append(f'Challenge/{rel}: {thm} is claimed twice')
            claims[thm] = (rel, docs.get(thm))
    for c, f, name, doc in primary:
        if name not in claims:
            problems.append(f'{name}: no claim in the Challenge (expected in Challenge/{c}/{f})'); continue
        rel, cdoc = claims.pop(name)
        if rel != pathlib.Path(c) / f: problems.append(f'{name}: claimed in Challenge/{rel}, expected Challenge/{c}/{f}')
        if cdoc is None: problems.append(f'{name}: the Challenge claim has no docstring')
        elif cdoc != doc: problems.append(f'{name}: the Challenge docstring differs from the PRIMARY docstring')
    for name, (rel, _) in claims.items():
        problems.append(f'Challenge/{rel}: {name} is not a PRIMARY spec')
    return problems

csv_path = pathlib.Path(args[1])
if check:
    if not csv_path.exists() or csv_path.read_text(encoding='utf-8') != out.getvalue():
        sys.exit(f'{csv_path} differs from the PRIMARY docstrings: run SRC/scripts/gen-specs-csv.py {args[0]} {args[1]}')
    print(f'{csv_path}: matches the PRIMARY docstrings')
else:
    csv_path.write_text(out.getvalue(), encoding='utf-8', newline='')
problems = challenge_problems()
if problems:
    sys.exit('the Challenge does not match the PRIMARY specs (edit SPEC/Challenge by hand):\n  ' + '\n  '.join(problems))
print(f'SPEC/Challenge: {len(primary)} claims match the PRIMARY specs')
