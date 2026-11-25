"""mean-table.py BASE.txt NEW.txt [BASE_LABEL NEW_LABEL]      (also: mean-table.py --self-test)

Reads two outputs of `scripts/bench.sh -g -n N` (the same cases) and prints a Markdown table of the
**mean** of the N runs of every case (not the best, which is what bench.sh's own row shows):
rg, GNU grep in the two locales (grep-U is the like-for-like column, TESTING.md section 6), leangrep
before and after, the change, and leangrep-after against rg and grep-U. rg's and grep's means are
taken over the runs of both files (2N runs each). A case whose `output` column is not `ok` in either
file is flagged. Ends with geometric means of the ratios over the cases that have them, and, when
there are more than ORIG cases, the same means over the first ORIG: the cases every table before
PLAN.md Phase 18 had (P18.1 added its cases after them), so that old and new tables compare.
A file argument may be several outputs of one binary, comma-separated: their runs are pooled.

The run lists of a log are milliseconds, either whole (logs before P18.1) or with up to six
decimals (nanoseconds, P18.1). They are read as integer nanoseconds, by splitting the text, never
through a float.

The last section is the Phase 18 gate reading (PLAN.md "Paired timing and safe task rollback",
DECISIONS.md A-34), in integer nanoseconds only. With N leangrep samples per binary of a case, the
case is *eligible* iff sum(A) >= N * 30,000,000 ns (A is the first file). Among eligible cases a
*regression* is 100 * sum(B) > 108 * sum(A), a *target gain* is 100 * sum(B) < 92 * sum(A). A case
below the floor is *informational*: its change is printed, and it is never a regression or a gain.
The reading also checks that A and B have the same N per case and that every row's `output` is ok
(the leangrep and rg runs agreed with rg's first run); when not, it says INVALID and the exit
status is 1. A grep cell that says DIFF is not checked (`tree_unicode_greek`'s always does).
"""
import math, re, sys

ORIG = 47
FLOOR_NS = 30_000_000   # A-34: the 30 ms floor, per sample

def ms_to_ns(tok):
    """'29.999' -> 29999000, '30' -> 30000000: exact (more than six decimals are cut)."""
    a, _, b = tok.partition('.')
    return int(a) * 10**6 + (int(b) * 10**6 // 10**len(b) if b else 0)

def parse_text(text):
    cases, order, cur = {}, [], None
    for line in text.splitlines():
        m = re.match(r'^([a-z][a-z0-9_]*)\s+(\S+)\s+(\S+)\s+\S+\s+\S+\s+\S+\s+(\S+)', line)
        if m and m.group(1) not in ('case', 'rg', 'leangrep', 'tree', 'one', 'gen', 'runs', 'grep'):
            cur = m.group(1)
            cases[cur] = {'ok': m.group(4), 'rg': [], 'lg': [], 'gU': [], 'gC': []}
            order.append(cur)
            continue
        if cur is None:
            continue
        m = re.match(r'^\s+ms: rg ([0-9.,]+); leangrep ([0-9.,]+)', line)
        if m:
            cases[cur]['rg'] = [ms_to_ns(x) for x in m.group(1).split(',')]
            cases[cur]['lg'] = [ms_to_ns(x) for x in m.group(2).split(',')]
            continue
        m = re.match(r'^\s+grep: U ms ([0-9.,]+).*?; C ms ([0-9.,]+)', line)
        if m:
            cases[cur]['gU'] = [ms_to_ns(x) for x in m.group(1).split(',')]
            cases[cur]['gC'] = [ms_to_ns(x) for x in m.group(2).split(',')]
    return cases, order

def parse(path):
    return parse_text(open(path, encoding='utf-8', errors='replace').read())

def mean(xs):
    """The mean of nanosecond samples, in milliseconds (int over int: correctly rounded)."""
    return sum(xs) / (len(xs) * 10**6) if xs else None

def fmt(x):
    return '–' if x is None else (f'{x:.1f}' if x < 100 else f'{x:.0f}')

def merge(parsed):
    """Several parsed outputs of the same binary: their run lists are pooled per case."""
    merged, order = None, None
    for cases, o in parsed:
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

def parse_many(arg):
    return merge(parse(path) for path in arg.split(','))

# ---- the Phase 18 gate reading, integers only

def classify(sa, sb, na, nb=None):
    """'info' (sum(A) < na * 30 ms), else 'regression', 'gain' or 'within'. sa, sb are sums of
    nanosecond samples, na and nb the sample counts; for na == nb it is the rule of PLAN.md as
    printed, and for na != nb (an invalid pair, flagged elsewhere) it compares the means."""
    nb = na if nb is None else nb
    if sa < na * FLOOR_NS:
        return 'info'
    if 100 * sb * na > 108 * sa * nb:
        return 'regression'
    if 100 * sb * na < 92 * sa * nb:
        return 'gain'
    return 'within'

def gate(base, new, order):
    """(problems, rows): rows are (case, sa, sb, na, nb, kind) for every case of A that B has."""
    problems, rows = [], []
    for c in order:
        if c not in new:
            problems.append(f'{c}: missing in the second file'); continue
        b, n = base[c], new[c]
        na, nb = len(b['lg']), len(n['lg'])
        if na == 0 or nb == 0:
            problems.append(f'{c}: no leangrep samples (A {na}, B {nb})'); continue
        if na != nb:
            problems.append(f'{c}: A has {na} samples, B has {nb}')
        for side, d in (('A', b), ('B', n)):
            if d['ok'] != 'ok':
                problems.append(f"{c}: output of {side} is {d['ok']}, not ok")
        rows.append((c, sum(b['lg']), sum(n['lg']), na, nb, classify(sum(b['lg']), sum(n['lg']), na, nb)))
    for c in new:
        if c not in base:
            problems.append(f'{c}: only in the second file')
    ns = {r[3] for r in rows} | {r[4] for r in rows}
    if len(ns) > 1:
        problems.append(f'the cases have different sample counts: {sorted(ns)}')
    return problems, rows

def pct(sa, sb):
    return 'n/a' if sa == 0 else f'{100 * (sb - sa) / sa:+.2f}%'

def ms3(sum_ns, n):
    q = sum_ns // (n * 1000)   # the mean in microseconds, cut
    return f'{q // 1000}.{q % 1000:03d}'

def print_gate(problems, rows, bl, nl):
    elig = [r for r in rows if r[5] != 'info']
    info = [r for r in rows if r[5] == 'info']
    print()
    print(f'Phase 18 gate reading (A = {bl}, B = {nl}; integer ns; pooled means; eligible iff the A mean is at '
          f'least 30 ms; regression: 100*B > 108*A; target gain: 100*B < 92*A):')
    if problems:
        print('!!! GATE INVALID: the comparison cannot be used until this is fixed !!!')
        for p in problems:
            print(f'  !!! {p}')
    else:
        print(f'  Checks passed: every case is in both files with the same number of samples '
              f'({sorted({r[3] for r in rows})}), every output verdict is ok.')
    reg = [r for r in elig if r[5] == 'regression']
    gain = [r for r in elig if r[5] == 'gain']
    print(f'  Eligible cases (A mean >= 30 ms): {len(elig)} of {len(rows)}.')
    print(f'  ELIGIBLE REGRESSIONS: {[r[0] for r in reg] if reg else "none"}.')
    print(f'  ELIGIBLE TARGET GAINS: {[r[0] for r in gain] if gain else "none"}.')
    for c, sa, sb, na, nb, kind in elig:
        print(f'    {kind:<10} {c:<26} A {ms3(sa, na):>10} ms  B {ms3(sb, nb):>10} ms  {pct(sa * nb, sb * na)}')
    print(f'  Informational cases (A mean < 30 ms; never a regression or a gain): {len(info)}.')
    for c, sa, sb, na, nb, kind in info:
        top = sb * na - sa * nb   # the delta of the means is top / (na * nb) ns
        d = abs(top) // (na * nb * 1000)   # in microseconds, cut
        print(f'    info       {c:<26} A {ms3(sa, na):>10} ms  B {ms3(sb, nb):>10} ms  {pct(sa * nb, sb * na)}  '
              f'{"-" if top < 0 else "+"}{d // 1000}.{d % 1000:03d} ms')

# ---- the self-check: python3 -I scripts/mean-table.py --self-test

def self_test():
    bad = []
    def check(what, got, want):
        ok = got == want
        print(f'{"PASS" if ok else "FAIL"}  {what}: {got}' + ('' if ok else f' (wanted {want})'))
        if not ok:
            bad.append(what)
    ms = ms_to_ns
    check('ms_to_ns 29.999', ms('29.999'), 29_999_000)
    check('ms_to_ns 32.4', ms('32.4'), 32_400_000)
    check('ms_to_ns 30', ms('30'), 30_000_000)
    check('ms_to_ns 0.000001', ms('0.000001'), 1)
    check('ms_to_ns 73.434743', ms('73.434743'), 73_434_743)
    for what, a, b, want in [
        ('10 -> 11 ms', '10', '11', 'info'),
        ('29.999 -> 33 ms', '29.999', '33', 'info'),
        ('30 -> 32.4 ms (exactly 8%)', '30', '32.4', 'within'),
        ('30 -> 32.400001 ms', '30', '32.400001', 'regression'),
        ('30 -> 33 ms', '30', '33', 'regression'),
        ('30 -> 27 ms', '30', '27', 'gain'),
        ('30 -> 27.6 ms (exactly 92%)', '30', '27.6', 'within'),
        ('30.49 -> 32.51 ms (+6.6% exact; 30 -> 33 after whole-ms rounding)', '30.49', '32.51', 'within'),
        ('30.49 -> 32.9 ms (+7.9% exact)', '30.49', '32.9', 'within'),
        ('30.49 -> 32.99 ms (+8.2% exact)', '30.49', '32.99', 'regression'),
    ]:
        check(what, classify(ms(a), ms(b), 1), want)
    check('the rounded pair of the straddle test regresses', classify(ms('30'), ms('33'), 1), 'regression')
    # N = 2 (pooled): eligible iff the sum is at least 2 x 30 ms; the sums are compared
    check('N=2: 29+31 -> 33+33', classify(ms('29') + ms('31'), ms('33') * 2, 2), 'regression')
    check('N=2: 29+30.999 -> 33+33 (sum under 60 ms)', classify(ms('29') + ms('30.999'), ms('33') * 2, 2), 'info')
    # the same through the parser, a log of the old form and one of the new form, pooled
    def log(rows):
        return ''.join(f'{c:<28} 0.010 0.050     3x    1.0    1.0  {v}\n    ms: rg 1,1; leangrep {a}\n'
                       for c, a, v in rows)
    old = log([('c_info', '10,10', 'ok'), ('c_edge', '29,31', 'ok'), ('c_reg', '29,31', 'ok'), ('c_gain', '29,31', 'ok')])
    new = log([('c_info', '11,11', 'ok'), ('c_edge', '32.4,32.4', 'ok'), ('c_reg', '33.000000,33', 'ok'),
               ('c_gain', '27,27.000000', 'ok')])
    a, order = merge([parse_text(old)]); b, _ = merge([parse_text(new)])
    problems, rows = gate(a, b, order)
    check('parser: no problems', problems, [])
    check('parser: kinds', {r[0]: r[5] for r in rows},
          {'c_info': 'info', 'c_edge': 'within', 'c_reg': 'regression', 'c_gain': 'gain'})
    # pooling two files of one binary doubles N
    a2, _ = merge([parse_text(old), parse_text(old)])
    check('pooled N', len(a2['c_edge']['lg']), 4)
    # the checks: different N, a verdict that is not ok, a case missing
    bad_new = log([('c_info', '11', 'ok'), ('c_edge', '32,32', 'DIFF'), ('c_reg', '33,33', 'ok')])
    b2, _ = merge([parse_text(bad_new)])
    problems, _ = gate(a, b2, order)
    check('checks: sample count, verdict and missing case are all named', len(problems), 4)
    # the old integer logs: the mean is the same as the mean of the integers
    check('mean of old integers', mean([ms('29'), ms('31')]), 30.0)
    print('self-test: ' + ('FAILED: ' + ', '.join(bad) if bad else 'all passed'))
    return 1 if bad else 0

def main():
    if sys.argv[1:] == ['--self-test']:
        return self_test()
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
    problems, rows = gate(base, new, order)
    print_gate(problems, rows, bl, nl)
    return 1 if problems else 0

if __name__ == '__main__':
    sys.exit(main())
