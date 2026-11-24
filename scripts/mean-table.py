"""mean-table.py BASE.txt NEW.txt [BASE_LABEL NEW_LABEL]

Reads two outputs of `scripts/bench.sh -g -n N` (the same cases) and prints a Markdown table of the
**mean** of the N runs of every case (not the best, which is what bench.sh's own row shows):
rg, GNU grep in the two locales (grep-U is the like-for-like column, TESTING.md section 6), leangrep
before and after, the change, and leangrep-after against rg and grep-U. rg's and grep's means are
taken over the runs of both files (2N runs each). A case whose `output` column is not `ok` in either
file is flagged. Ends with geometric means of the ratios over the cases that have them, and, when
there are more than ORIG cases, the same means over the first ORIG: the cases every table before
PLAN.md Phase 18 had (P18.1 added its cases after them), so that old and new tables compare.
A file argument may be several outputs of one binary, comma-separated: their runs are pooled.
"""
import math, re, sys

ORIG = 47

def parse(path):
    cases, order, cur = {}, [], None
    for line in open(path, encoding='utf-8', errors='replace'):
        m = re.match(r'^([a-z][a-z0-9_]*)\s+(\S+)\s+(\S+)\s+\S+\s+\S+\s+\S+\s+(\S+)', line)
        if m and m.group(1) not in ('case', 'rg', 'leangrep', 'tree', 'one', 'gen', 'runs', 'grep'):
            cur = m.group(1)
            cases[cur] = {'ok': m.group(4), 'rg': [], 'lg': [], 'gU': [], 'gC': []}
            order.append(cur)
            continue
        if cur is None:
            continue
        m = re.match(r'^\s+ms: rg ([0-9,]+); leangrep ([0-9,]+)', line)
        if m:
            cases[cur]['rg'] = [int(x) for x in m.group(1).split(',')]
            cases[cur]['lg'] = [int(x) for x in m.group(2).split(',')]
            continue
        m = re.match(r'^\s+grep: U ms ([0-9,]+).*?; C ms ([0-9,]+)', line)
        if m:
            cases[cur]['gU'] = [int(x) for x in m.group(1).split(',')]
            cases[cur]['gC'] = [int(x) for x in m.group(2).split(',')]
    return cases, order

def mean(xs):
    return sum(xs) / len(xs) if xs else None

def fmt(x):
    return '–' if x is None else (f'{x:.1f}' if x < 100 else f'{x:.0f}')

def parse_many(arg):
    """Several outputs of the same binary, comma-separated: their run lists are pooled per case."""
    merged, order = None, None
    for path in arg.split(','):
        cases, o = parse(path)
        if merged is None:
            merged, order = cases, o
            continue
        for c, d in cases.items():
            if c not in merged:
                merged[c] = d; order.append(c); continue
            for k in ('rg', 'lg', 'gU', 'gC'):
                merged[c][k] = merged[c][k] + d[k]
            if d['ok'] != 'ok':
                merged[c]['ok'] = d['ok']
    return merged, order

base, order = parse_many(sys.argv[1])
new, _ = parse_many(sys.argv[2])
bl = sys.argv[3] if len(sys.argv) > 3 else 'before'
nl = sys.argv[4] if len(sys.argv) > 4 else 'after'
print(f'| case | rg | grep-U | grep-C | leangrep {bl} | leangrep {nl} | change | {nl} ÷ rg | {nl} ÷ grep-U | output |')
print('|---|---:|---:|---:|---:|---:|---:|---:|---:|---|')
r_rg, r_gU, r_ch = {}, {}, {}
nruns = set()
for c in order:
    if c not in new:
        print(f'| {c} | missing in {sys.argv[2]} |'); continue
    b, n = base[c], new[c]
    nruns.update({len(b['lg']), len(n['lg'])})
    rg = mean(b['rg'] + n['rg']); gU = mean(b['gU'] + n['gU']); gC = mean(b['gC'] + n['gC'])
    lb, ln = mean(b['lg']), mean(n['lg'])
    ch = (ln - lb) / lb * 100 if lb else None
    q_rg = ln / rg if rg else None
    q_gU = ln / gU if gU else None
    ok = 'ok' if b['ok'] == 'ok' and n['ok'] == 'ok' else f"{b['ok']}/{n['ok']}"
    if ch is not None: r_ch[c] = ln / lb
    if q_rg: r_rg[c] = q_rg
    if q_gU: r_gU[c] = q_gU
    print(f"| {c} | {fmt(rg)} | {fmt(gU)} | {fmt(gC)} | {fmt(lb)} | {fmt(ln)} | "
          f"{'–' if ch is None else f'{ch:+.1f}%'} | {'–' if q_rg is None else f'{q_rg:.1f}x'} | "
          f"{'–' if q_gU is None else f'{q_gU:.1f}x'} | {ok} |")
def g(xs, d):
    return f'{math.exp(sum(math.log(x) for x in xs) / len(xs)):.{d}f}' + ('' if d == 3 else 'x') if xs else 'n/a'
def means(cs):
    a, b, u = ([r[c] for c in cs if c in r] for r in (r_ch, r_rg, r_gU))
    return (f'{nl} ÷ {bl} {g(a, 3)} ({len(a)} cases); {nl} ÷ rg {g(b, 2)} ({len(b)}); '
            f'{nl} ÷ grep-U {g(u, 2)} ({len(u)} cases with a grep column).')
print()
print(f'Means of {sorted(nruns)} runs per binary, ms. {len(order)} cases. Geometric means: ' + means(order))
if len(order) > ORIG:
    print(f'The first {ORIG} cases (those of every table before Phase 18): ' + means(order[:ORIG]))
over = [c for c in order if c in new and mean(base[c]['lg']) and
        (mean(new[c]['lg']) - mean(base[c]['lg'])) / mean(base[c]['lg']) > 0.08]
print(f'Cases more than 8% slower on the mean: {over if over else "none"}.')
