#!/usr/bin/env python3
"""Corpus of the oracle's `hybrid` subcommand for searches (PLAN.md P17.3, TESTING.md section 3).

One line per DFA, tab-separated:
  search\t<build options>\t<search>;<search>;...\t<pattern>\t<pattern>...
Build options are those of `scripts/hybrid-corpus.txt` plus `maxclears=<n>` and `bytesper=<n>`.
A search is comma-separated: `rev`, `anch=yes`, `anch=<n>`, `earliest`, `span=<lo>..<hi>`,
`win=<n>`, `hay=<hex>`, `reset`; the haystack stays for the searches after the one that gives
it. All the searches of a line run on one cache. The oracle's doc comment on `hybrid_search`
says what each option does.

Sections:
 1. the patterns of PATTERNS over the haystacks of HAYSTACKS, forward and (on a `reverse` DFA)
    backward, unanchored and anchored: every span (the whole haystack, each start to the end,
    0 to each end, 1 to the end less one), earliest on every other one, on one cache;
 2. the same with a window origin: for each span starting at `s`, `win` at `s`, one before it and
    halfway;
 3. empty and short spans inside multibyte encodings, UTF-8 mode on and off;
 4. quit bytes, one outside each edge of an interior span, and Unicode word boundaries with
    non-ASCII bytes around;
 5. several patterns, `each`, anchored patterns, a pattern out of range, anchored without `each`;
 6. caches that give up: the smallest cache with no clear allowed (`maxclears=0`), every span
    of a haystack on one cache, forward and backward, with and without byte classes, and
    with a reset in the middle;
 7. the efficiency policy on long haystacks: a pattern whose DFA is far bigger than the smallest
    cache, so the cache clears again and again, with `maxclears` 1 or 2 and `bytesper` 1 to 8, so
    that a clear succeeds or the search gives up depending on the bytes searched since the last
    clear (the search progress `search_update` keeps);
 8. the same decision taken at the end-of-input transition: a first search that makes the cache
    clear once, then a run of known transitions of length L and a last byte or the end of input
    that needs a new state, for a sweep of L and `bytesper`, so that the progress `search_finish`
    has or has not folded in decides whether that clear succeeds;
 9. the cache capacity swept from the minimum over 1,500 bytes, over patterns whose epsilon
    closures drive the determinizer's stack far past four states (a 13-, 20- and 60-way `(?i)`
    alternation, 30 and 100 patterns at once: the Thompson compiler turns an alternation of
    plain literals into sparse transitions, so those never do), with no clear allowed, or one
    clear and `bytesper`: the capacity `Vec` gives the stack (4, 8, 16, or exactly what an
    extend reserves: 13, 20, 29, 38, 60, 100, 118 here) decides at which transition the cache is
    full, so that every give-up offset depends on it (P17.3b, PR-13).
"""

HAYSTACKS = [
    b"foo",
    b" foo ",
    b"foobar foo",
    b"xfoo\nfoo$",
    b"ab\ncd\n",
    "é foo é".encode(),
    b"\xff foo \xfe",
    b"abcabcabc",
]

# (build options without `reverse`, patterns)
PATTERNS = [
    ("-", ["foo"]),
    ("-", ["foo|foobar"]),
    ("-", ["(?-u)\\bfoo\\b"]),
    ("-", ["(?m)^foo$"]),
    ("-", ["\\Afoo\\z"]),
    ("-", ["(?-u)\\B"]),
    ("-", ["[a-c]+c"]),
    ("-", ["(a|ab)(c|bcd)"]),
    ("-", [""]),
    ("-", ["a*"]),
    ("-", ["foo", "bar", "abc"]),
    ("all", ["a+", "ab+", "abc"]),
    ("each", ["foo", "o+", "c"]),
    ("specialize", ["(?m)^foo|bar$"]),
    ("noclasses", ["[ab]+c"]),
    ("uwb", ["\\b[a-z]+\\b"]),
]


def hx(b):
    return b.hex()


def spans(n):
    out = [(0, n)]
    out += [(i, n) for i in range(1, n + 1)]
    out += [(0, j) for j in range(n)]
    if n >= 2:
        out.append((1, n - 1))
    return out


def emit(build, searches, patterns):
    print("\t".join(["search", build or "-", ";".join(searches)] + patterns))


def with_opt(build, *extra):
    parts = [o for o in build.split(",") if o != "-"] + list(extra)
    return ",".join(parts) if parts else "-"


def chain(hay, direction, anchored, windows):
    """One search per span; the haystack goes with the first."""
    out = []
    first = True
    k = 0
    for (s, e) in spans(len(hay)):
        k += 1
        wins = [None]
        if windows and s >= 1:
            wins = sorted({s, s - 1, s // 2})
        for w in wins:
            opts = []
            if direction == "rev":
                opts.append("rev")
            if anchored:
                opts.append("anch=yes")
            if k % 2 == 0:
                opts.append("earliest")
            opts.append(f"span={s}..{e}")
            if w is not None:
                opts.append(f"win={w}")
            if first:
                opts.append(f"hay={hx(hay)}")
                first = False
            out.append(",".join(opts))
    return out


def section1_2():
    for windows in (False, True):
        for build, patterns in PATTERNS:
            for hay in HAYSTACKS:
                # `uwb` and Unicode `\w`: a non-ASCII haystack gives quit errors, which is the point.
                for direction in ("fwd", "rev"):
                    for anchored in (False, True):
                        b = with_opt(build, "reverse") if direction == "rev" else build
                        emit(b, chain(hay, direction, anchored, windows), patterns)


def section3():
    hays = ["☃".encode(), "a☃b".encode(), "é".encode(), "😀x".encode(), b"ab"]
    for utf8 in (True, False):
        for patterns in ([""], ["a*"], ["\\w*"], ["(?m)^$"], ["x*"], ["a?|☃"]):
            for hay in hays:
                for direction in ("fwd", "rev"):
                    opts = []
                    if direction == "rev":
                        opts.append("reverse")
                    if not utf8:
                        opts.append("utf8=false")
                    searches = []
                    first = True
                    for i in range(len(hay) + 1):
                        for j in range(i, len(hay) + 1):
                            o = ["rev"] if direction == "rev" else []
                            if (i + j) % 3 == 0:
                                o.append("earliest")
                            o.append(f"span={i}..{j}")
                            if first:
                                o.append(f"hay={hx(hay)}")
                                first = False
                            searches.append(",".join(o))
                    emit(",".join(opts) or "-", searches, patterns)


def section4():
    # A quit byte `x` just outside each edge of an interior span; the pattern keeps the DFA
    # alive to the edge (`[ab]+`) or ends it before (`ab`: dead after a match).
    hays = [b"xabx", b"yabx", b"xaby", b"yaby", b"abxab", b"aaxbb", b"xx", b"yabxabx"]
    for patterns in (["[ab]+"], ["ab*"], ["a+b"], ["ab"], ["$"], ["^"], ["(?-u)\\b"], ["a|b|\\x78"], ["(?m)^ab$"]):
        for opts in ("quit=0x78", "quit=0x78,specialize"):
            for hay in hays:
                for direction in ("fwd", "rev"):
                    b = opts + (",reverse" if direction == "rev" else "")
                    for anchored in (False, True):
                        emit(b, chain(hay, direction, anchored, False), patterns)
                        emit(b, chain(hay, direction, anchored, True)[:40], patterns)
    # The Unicode word boundary heuristic: non-ASCII bytes next to the span.
    hays = ["é ab é".encode(), "ab é".encode(), "é ab".encode(), b"ab cd", "1é2".encode()]
    for patterns in (["\\b[a-z]+\\b"], ["\\b"], ["\\Ba"], ["[0-9]+\\b"]):
        for hay in hays:
            for direction in ("fwd", "rev"):
                b = "uwb" + (",reverse" if direction == "rev" else "")
                for windows in (False, True):
                    emit(b, chain(hay, direction, False, windows), patterns)


def section5():
    hay = b"foo bar foo"
    for direction in ("fwd", "rev"):
        build = "each" + (",reverse" if direction == "rev" else "")
        # Anchored patterns 0, 1, 2, a pattern out of range; each from several starts.
        searches = []
        first = True
        for pid in (0, 1, 2, 7):
            for s in (0, 4, 8, 11):
                for e in (11,):
                    o = ["rev"] if direction == "rev" else []
                    o += [f"anch={pid}", f"span={s}..{e}"]
                    if first:
                        o.append(f"hay={hx(hay)}")
                        first = False
                    searches.append(",".join(o))
        emit(build, searches, ["foo", "bar", "o+"])
        # Anchored patterns without `each`: the error.
        searches = [f"anch={pid},span=0..11,hay={hx(hay)}" if i == 0 else f"anch={pid},span=0..11"
                    for i, pid in enumerate((0, 1))]
        emit("reverse" if direction == "rev" else "-", [("rev," if direction == "rev" else "") + x for x in searches],
             ["foo", "bar"])
        # All patterns, leftmost-first and all matches: the pattern ID of the match.
        for kind in ("-", "all"):
            b = with_opt(kind, "reverse") if direction == "rev" else kind
            emit(b, chain(hay, direction, False, False), ["foo", "bar", "oo", "o+", "foo bar"])


def section6():
    # `[aβ]{n}` and friends on the smallest cache, no clear allowed: every search gives up, or
    # finishes if the states it needs are in the cache. All spans of a haystack on one cache.
    cases = [
        (["[aβ]{9}"], "aaaaaaaaaaaaa".encode()),
        (["[aβ]{9}"], "βββββββββββββ".encode()),
        (["[aβ]{9}"], "aβaβaβaβaβaβa".encode()),
        (["abc", "abd", "xyz"], b"abcabdxyzabcabd"),
        (["a+b+c+"], b"aabbccaabbcc"),
        (["(?m)^foo$"], b"x\nfoo\nfoo\n"),
        (["\\bfoo\\b"], b"x foo foo y"),
        (["a{6}"], b"aaaaaaaaaaaa"),
    ]
    for patterns, hay in cases:
        for extra in ("", ",noclasses", ",specialize"):
            for direction in ("fwd", "rev"):
                for uwb in ("",) if "\\b" not in patterns[0] else (",uwb",):
                    b = "cap=0,skipcheck,maxclears=0" + extra + uwb
                    if direction == "rev":
                        b += ",reverse"
                    emit(b, chain(hay, direction, False, False), patterns)
                    # The same with a window origin before each start.
                    emit(b, chain(hay, direction, False, True)[:60], patterns)
                    # A reset in the middle: the second half starts from an empty cache.
                    ss = chain(hay, direction, False, False)
                    half = len(ss) // 2
                    emit(b, ss[:half] + [ss[half] + ",reset"] + ss[half + 1:], patterns)
    # The efficiency policy: a cache that clears is fine while it searches enough bytes per state.
    for patterns, hay in cases[:4]:
        for direction in ("fwd", "rev"):
            b = "cap=0,skipcheck,maxclears=1,bytesper=100" + (",reverse" if direction == "rev" else "")
            emit(b, chain(hay, direction, False, False), patterns)


def lcg_ab(n, seed):
    out = bytearray()
    x = seed
    for _ in range(n):
        x = (x * 1103515245 + 12345) & 0x7FFFFFFF
        out.append(ord("a") if (x >> 16) & 1 else ord("b"))
    return bytes(out)


def section7():
    hay = lcg_ab(400, 7)
    n = len(hay)
    for patterns in (["[ab]*a[ab]{5}"], ["(a|b)*b(a|b){4}c?"]):
        for direction in ("fwd", "rev"):
            for cap in (1500, 2000, 3000, 5000):
                for maxclears in (1, 2):
                    for bytesper in (1, 2, 4, 8, 16, 32):
                        b = f"cap={cap},skipcheck,maxclears={maxclears},bytesper={bytesper}"
                        if direction == "rev":
                            b += ",reverse"
                        r = "rev," if direction == "rev" else ""
                        searches = [f"{r}span=0..{n},hay={hx(hay)}", f"{r}span=100..{n}", f"{r}span=0..300",
                                    f"{r}earliest,span=20..380", f"{r}span=0..{n}"]
                        emit(b, searches, patterns)


def section8():
    warm = b"bcdebcdebcde"
    for patterns in (["a+b"], ["a{2,5}c"], ["(ab|ba)+c"], ["a{4}"]):
        for noclasses in ("", ",noclasses"):
            for direction in ("fwd", "rev"):
                for bytesper in (1, 2, 3, 4, 5, 6, 8):
                    for run in (0, 1, 2, 3, 5, 8, 13, 21, 34, 55):
                        b = f"cap=0,skipcheck,maxclears=1,bytesper={bytesper}{noclasses}"
                        if direction == "rev":
                            b += ",reverse"
                        r = "rev," if direction == "rev" else ""
                        hay2 = b"a" * run + b"c" + b"b"
                        # The second search reads the byte after the span (the `b`) or ends at
                        # the end of the haystack; both need a state the cache may not have.
                        searches = [f"{r}span=0..{len(warm)},hay={hx(warm)}",
                                    f"{r}span=0..{len(hay2)},hay={hx(hay2)}",
                                    f"{r}span=0..{run + 1},hay={hx(hay2)}",
                                    f"{r}span=0..{run + 1},hay={hx(b'a' * run + b'bc')}"]
                        emit(b, searches, patterns)


# Section 9's patterns, each with the minimum cache capacity (the oracle's
# `Config::get_minimum_cache_capacity`, forward and on the reverse NFA) and a haystack. A capacity
# below the minimum is raised to it by `skipcheck`. The largest stack capacity the port reaches on
# each is in the comment (the test of P17.3b prints it): 13, 20 and 38, 60 and 118, 30, 100.
_WORDS20 = ["alpha", "beta", "gamma", "delta", "epsilon", "zeta", "eta", "theta", "iota", "kappa",
            "lambda", "mu", "nu", "xi", "omicron", "pi", "rho", "sigma", "tau", "upsilon"]
DEEP = [
    (["(?i)(foo|bar|baz|qux|quux|corge|grault|garply|waldo|fred|plugh|xyzzy|thud)+"], 3197, 3197,
     b"FOObarBAZquxthudFredxyzzy"),
    (["(?i)(" + "|".join(_WORDS20) + ")+x"], 4169, 4493, b"alphaBETAgammaxzeta ETA THETAiotax"),
    (["(?i)(" + "|".join(_WORDS20 + [w + "2" for w in _WORDS20] + [w + "3" for w in _WORDS20]) + ")+x"],
     11443, 12415, b"alphaBETAgammaxzeta ETA THETAiotax"),
    ([f"w{i}x" for i in range(30)], 4799, 4799, b"w1xw2xw29xw0xw7x"),
    ([f"w{i}x" for i in range(100)], 15089, 15089, b"w1xw2xw99xw0xw57x"),
]


def section9():
    for patterns, min_fwd, min_rev, hay in DEEP:
        n = len(hay)
        for direction in ("fwd", "rev"):
            r = "rev," if direction == "rev" else ""
            minimum = min_rev if direction == "rev" else min_fwd
            searches = [f"{r}span=0..{n},hay={hx(hay)}", f"{r}span=3..{n}", f"{r}earliest,span=0..{n}",
                        f"{r}span=0..{n - 4}"]
            for cap in range(minimum, minimum + 1500, 11):
                b = f"cap={cap},skipcheck,maxclears=0"
                if direction == "rev":
                    b += ",reverse"
                emit(b, searches, patterns)
            for cap in range(minimum, minimum + 1500, 25):
                b = f"cap={cap},skipcheck,maxclears=1,bytesper=3"
                if direction == "rev":
                    b += ",reverse"
                emit(b, searches, patterns)


section1_2()
section3()
section4()
section5()
section6()
section7()
section8()
section9()
