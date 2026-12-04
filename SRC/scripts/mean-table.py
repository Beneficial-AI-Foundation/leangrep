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
DECISIONS.md A-35), in integer nanoseconds only, and it decides on **medians** (A-35; before P18.1b
it read means, A-34). For a case, m2(X) is twice the median of the pooled leangrep samples of X (the
two middle samples summed for an even count, twice the middle one for an odd count: exact). The
case is *eligible* iff m2(A) >= 60,000,000 (a median of at least 30 ms; A is the first file).
Among eligible cases a *regression* is 100 * m2(B) > 108 * m2(A), a *target gain* is
100 * m2(B) < 92 * m2(A). A case below the floor is *informational*: its change is printed, and it
is never a regression or a gain. The table, its mean columns and the geometric means above the gate
reading stay on means, so that every earlier table compares. The reading also checks that A and B
have the same N per case and that every row's `output` is ok (the leangrep and rg runs agreed with
rg's first run); when not, it says INVALID and the exit status is 1. A grep cell that says DIFF is
not checked (`tree_unicode_greek`'s always does).
"""
import math, re, sys

ORIG = 47
FLOOR_M2 = 60_000_000   # A-34/A-35: the 30 ms floor, on twice the median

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

def m2(xs):
    """Twice the median of integer samples: exact (the two middle ones summed for an even count)."""
    s = sorted(xs); n = len(s)
    return 2 * s[n // 2] if n % 2 else s[n // 2 - 1] + s[n // 2]

def classify(ma, mb):
    """ma, mb are twice the medians (m2) of A and B: 'info' (ma < 60 ms, a median under 30 ms), else
    'regression' (100 * mb > 108 * ma), 'gain' (100 * mb < 92 * ma) or 'within'."""
    if ma < FLOOR_M2:
        return 'info'
    if 100 * mb > 108 * ma:
        return 'regression'
    if 100 * mb < 92 * ma:
        return 'gain'
    return 'within'

def gate(base, new, order):
    """(problems, rows): rows are (case, m2(A), m2(B), na, nb, kind) for every case of A that B has."""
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
        ma, mb = m2(b['lg']), m2(n['lg'])
        rows.append((c, ma, mb, na, nb, classify(ma, mb)))
    for c in new:
        if c not in base:
            problems.append(f'{c}: only in the second file')
    ns = {r[3] for r in rows} | {r[4] for r in rows}
    if len(ns) > 1:
        problems.append(f'the cases have different sample counts: {sorted(ns)}')
    return problems, rows

def pct(sa, sb):
    return 'n/a' if sa == 0 else f'{100 * (sb - sa) / sa:+.2f}%'

def ms3(two_ns):
    """The median, from twice the median in ns: milliseconds with three decimals, cut."""
    q = two_ns // 2000   # microseconds
    return f'{q // 1000}.{q % 1000:03d}'

def print_gate(problems, rows, bl, nl):
    elig = [r for r in rows if r[5] != 'info']
    info = [r for r in rows if r[5] == 'info']
    print()
    print(f'Phase 18 gate reading, decision on medians (A-35) (A = {bl}, B = {nl}; integer ns; pooled samples; '
          f'eligible iff the A median is at least 30 ms; regression: 100*B > 108*A; target gain: 100*B < 92*A):')
    if problems:
        print('!!! GATE INVALID: the comparison cannot be used until this is fixed !!!')
        for p in problems:
            print(f'  !!! {p}')
    else:
        print(f'  Checks passed: every case is in both files with the same number of samples '
              f'({sorted({r[3] for r in rows})}), every output verdict is ok.')
    reg = [r for r in elig if r[5] == 'regression']
    gain = [r for r in elig if r[5] == 'gain']
    print(f'  Eligible cases (A median >= 30 ms): {len(elig)} of {len(rows)}.')
    print(f'  ELIGIBLE REGRESSIONS: {[r[0] for r in reg] if reg else "none"}.')
    print(f'  ELIGIBLE TARGET GAINS: {[r[0] for r in gain] if gain else "none"}.')
    for c, ma, mb, na, nb, kind in elig:
        print(f'    {kind:<10} {c:<26} A {ms3(ma):>10} ms  B {ms3(mb):>10} ms  {pct(ma, mb)}')
    print(f'  Informational cases (A median < 30 ms; never a regression or a gain): {len(info)}.')
    for c, ma, mb, na, nb, kind in info:
        d = abs(mb - ma) // 2000   # the delta of the medians in microseconds, cut
        print(f'    info       {c:<26} A {ms3(ma):>10} ms  B {ms3(mb):>10} ms  {pct(ma, mb)}  '
              f'{"-" if mb < ma else "+"}{d // 1000}.{d % 1000:03d} ms')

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
    def one(a, b):   # a single sample on each side: the median is the sample
        return classify(m2([ms(a)]), m2([ms(b)]))
    for what, a, b, want in [
        ('10 -> 11 ms', '10', '11', 'info'),
        ('29.999 -> 33 ms', '29.999', '33', 'info'),
        ('30 -> 32.4 ms (exactly 8%)', '30', '32.4', 'within'),
        ('30 -> 32.400001 ms', '30', '32.400001', 'regression'),
        ('30 -> 33 ms', '30', '33', 'regression'),
        ('30 -> 27 ms', '30', '27', 'gain'),
        ('30 -> 27.6 ms (exactly 92%)', '30', '27.6', 'within'),
        ('30 -> 27.599999 ms', '30', '27.599999', 'gain'),
        ('30.49 -> 32.51 ms (+6.6% exact; 30 -> 33 after whole-ms rounding)', '30.49', '32.51', 'within'),
        ('30.49 -> 32.9 ms (+7.9% exact)', '30.49', '32.9', 'within'),
        ('30.49 -> 32.99 ms (+8.2% exact)', '30.49', '32.99', 'regression'),
    ]:
        check(what, one(a, b), want)
    check('the rounded pair of the straddle test regresses', one('30', '33'), 'regression')
    # medians: odd count, even count (the mean of the two middle ones, exact), order does not matter
    check('m2 of 3 samples is twice the middle one', m2([ms('50'), ms('1'), ms('30')]), 60_000_000)
    check('m2 of 4 samples is the two middle ones summed', m2([ms('50'), ms('1'), ms('30'), ms('31')]), 61_000_000)
    c18 = [ms('40')] * 9 + [ms('50.000001')] * 9
    check('m2 of 18 samples (9 of 40 ms, 9 of 50.000001 ms)', m2(c18), 90_000_001)
    check('the median of 18 samples is exact: 45.000000 ms (cut to 45.000)', ms3(m2(c18)), '45.000')
    # N = 2 (pooled): the median is the mean of the two samples; eligible iff it is at least 30 ms
    check('N=2: 29+31 -> 33+33', classify(m2([ms('29'), ms('31')]), m2([ms('33')] * 2)), 'regression')
    check('N=2: 29+30.999 -> 33+33 (median under 30 ms)', classify(m2([ms('29'), ms('30.999')]), m2([ms('33')] * 2)), 'info')
    # a case whose mean is at least 30 ms and whose median is below it is informational
    skew = [ms('10')] * 5 + [ms('100')] * 4
    check('mean 50 ms, median 10 ms: informational', classify(m2(skew), m2([ms('12')] * 9)), 'info')
    check('mean of that case', mean(skew), 50.0)
    # two modes: A seven of 450 ms and two of 650, B five of 450 and four of 650. The means differ by
    # +9.0% (a regression on means: the A-34 reading), the medians are equal (within: the A-35 reading)
    ta = [ms('450')] * 7 + [ms('650')] * 2
    tb = [ms('450')] * 5 + [ms('650')] * 4
    check('two modes: the change of the means is +9.0%', f'{(mean(tb) - mean(ta)) / mean(ta) * 100:+.1f}%', '+9.0%')
    check('two modes: on the means it would regress', 100 * sum(tb) > 108 * sum(ta), True)
    check('two modes: the medians are equal', (m2(ta), m2(tb)), (900_000_000, 900_000_000))
    check('two modes: within', classify(m2(ta), m2(tb)), 'within')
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
