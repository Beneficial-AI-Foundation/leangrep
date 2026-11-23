#!/usr/bin/env python3
"""Corpus of the oracle's `hybrid` subcommand for regexes (PLAN.md P17.4, TESTING.md section 3).

One line per regex (two lazy DFAs and one cache), tab-separated:
  regex\t<build options>\t<search>;<search>;...\t<pattern>\t<pattern>...
Build options are those of `scripts/hybrid-corpus.txt` plus `maxclears=<n>`, `bytesper=<n>` and
`pre` (a prefilter from the prefix literals, as the regex suite's `hybrid-prefilter` builds it).
A search is comma-separated: `anch=yes`, `anch=<n>`, `earliest`, `span=<lo>..<hi>`, `win=<n>`,
`hay=<hex>`, `reset`, `iter` (a `Searcher::try_advance` loop to its end or its error) and
`limit=<n>`; the haystack stays for the searches after the one that gives it. All the searches of
a line run on one cache. The oracle's doc comment on `hybrid_regex` says what each option does.

Sections:
 1. every span of eight haystacks over sixteen patterns and some multi-pattern sets, unanchored
    and anchored, earliest on every other span, one cache for the line;
 2. the same with a window origin at each span's start, one before it and halfway;
 3. where the start of a match is ambiguous or the pattern that wins is not the first: for
    each span both without and with `earliest`, with and without window origins, so that the
    reverse search's narrowing (`input.start..end`), its `earliest := false`, its anchoring and
    its window origin each change an answer somewhere (`abc|c`, `a+` in a run, `(?m)^ab` after
    `z`, competing patterns, `all`, `each` and anchored patterns);
 4. iteration (`Searcher::try_advance`) over the whole haystack, a span, a window, with a limit;
 5. a prefilter from the prefix literals, with `specialize`, with look-around in the prefix, and
    a quit byte that only the reverse search can read;
 6. errors in the middle of an iteration: quit bytes after some matches, give-up policies on
    the smallest cache (`maxclears`, `bytesper`) with matches yielded before the error, a reverse
    search that gives up, a reset between iterations, and the cache capacity swept.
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

# (build options, patterns)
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

# Competing patterns: which pattern wins, and where its match starts.
COMPETING = [
    ["abc", "ab", "a"],
    ["a", "ab", "abc"],
    ["b", "ab"],
    ["ab", "a(b)"],
    ["bc", "abc", "c"],
    ["c", "bc", "abc"],
    ["x*", "a+"],
    ["a+", "x*"],
    ["foo", "foo"],
    ["foobar", "foo", "bar"],
    ["[ab]+", "a+b+"],
    ["a|b", "b|a", "ab"],
    ["a+b", "b+c", "a+bc"],
    ["(?m)^ab", "b$", "ab$"],
    ["\\w+", "\\S+"],
    ["", "a"],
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
    print("\t".join(["regex", build or "-", ";".join(searches)] + patterns))


def with_opt(build, *extra):
    parts = [o for o in build.split(",") if o != "-"] + list(extra)
    return ",".join(parts) if parts else "-"


def chain(hay, anchored, windows, both=False, extra=()):
    """One search per span (two with `both`: without and with `earliest`); the haystack goes
    with the first."""
    out = []
    first = True
    k = 0
    for (s, e) in spans(len(hay)):
        k += 1
        wins = [None]
        if windows and s >= 1:
            wins = sorted({s, s - 1, s // 2})
        for w in wins:
            for earliest in ((False, True) if both else (k % 2 == 0,)):
                opts = list(extra)
                if anchored:
                    opts.append("anch=yes")
                if earliest:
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
                for anchored in (False, True):
                    emit(build, chain(hay, anchored, windows), patterns)
        for patterns in COMPETING:
            for build in ("-", "all"):
                for hay in (b"abc", b"xabcx", b"ab\nab", b"foobar", b"aabbcc"):
                    emit(build, chain(hay, False, windows), patterns)


# (build options, patterns, haystack)
AMBIGUOUS = [
    ("-", ["abc|c"], b"abc"),
    ("-", ["abc|c"], b"xabcx"),
    ("-", ["abc|c"], b"zzabcabc"),
    ("-", ["a+"], b"xaaaa"),
    ("-", ["a+"], b"aaaa"),
    ("-", ["a+?"], b"aaaa"),
    ("-", ["[ab]*b|a"], b"xabab"),
    ("-", ["(?m)^ab"], b"zab\nab"),
    ("-", ["(?m)^ab|b"], b"zab"),
    ("-", ["(?-u)\\bfoo"], b"xfoo foo"),
    ("-", ["(?-u)\\Bfoo"], b"xfoo foo"),
    ("-", ["a|ab|abc"], b"zabcab"),
    ("-", ["(a|ab)(c|bcd)"], b"zabcd"),
    ("-", ["a*"], b"baab"),
    ("-", ["a*?"], b"baab"),
    ("-", ["(?m)^$"], b"a\n\nb"),
    ("-", ["x|ax|aax"], b"aaax"),
    ("all", ["a+", "ab+", "abc"], b"zabc"),
    ("all", ["abc|c", "b|ab"], b"xabcx"),
    ("each", ["abc|c", "c"], b"xabcx"),
]


def section3():
    for build, patterns, hay in AMBIGUOUS:
        for windows in (False, True):
            for anchored in (False, True):
                emit(build, chain(hay, anchored, windows, both=True), patterns)
    for patterns in COMPETING:
        for build in ("-", "all", "each", "each,all"):
            for hay in (b"abc", b"xabcx", b"zbcabc", b"aabbcc"):
                for windows in (False, True):
                    emit(build, chain(hay, False, windows, both=True), patterns)
        # Anchored patterns: the winning pattern is the one asked for, or the error.
        for pid in range(len(patterns) + 1):
            emit("each", [f"anch={pid},span=0..3,hay={hx(b'abc')}", f"anch={pid},earliest,span=1..3"], patterns)
    emit("-", ["anch=0,span=0..3,hay=616263", "anch=1,span=0..3"], ["abc", "ab"])


def section4():
    for build, patterns in PATTERNS:
        for hay in HAYSTACKS:
            n = len(hay)
            searches = [f"iter,hay={hx(hay)}", "iter,earliest", f"iter,span=1..{max(n - 1, 1)}",
                        "iter,win=1", f"iter,win=1,span=2..{max(n, 2)}", "iter,limit=1", "iter,limit=2,anch=yes",
                        "iter,anch=yes"]
            emit(build, searches, patterns)
    for patterns in COMPETING:
        for build in ("-", "all", "each"):
            hay = b"zabc abc aabbcc abcabc"
            emit(build, [f"iter,hay={hx(hay)}", "iter,earliest", "iter,win=3", "iter,win=3,earliest,span=5..15"],
                 patterns)
    # An empty match that abuts the previous match is dropped: the rule of `Searcher`.
    for patterns in (["a*"], ["(?m)^"], ["\\b"], ["x*"], ["a*?"], [""], ["a|"]):
        hay = b"baab a\naab"
        emit("-", [f"iter,hay={hx(hay)}", "iter,win=2", "iter,span=3..8", "iter,earliest"], patterns)
    # Empty matches inside a multibyte character, UTF-8 mode on and off.
    for utf8 in ("-", "utf8=false"):
        for patterns in (["", "a?"], ["\\w*"], ["(?m)^$"], ["a?|☃"]):
            for hay in ("☃".encode(), "a☃b".encode(), "é😀".encode()):
                emit(utf8, [f"iter,hay={hx(hay)}", "iter,earliest", "iter,win=1"], patterns)


def section5():
    pats = [["foo"], ["foo", "bar"], ["foo|foobar"], ["(?i)foo"], ["fo+"], ["(?-u)\\bfoo"], ["(?m)^foo"],
            ["(?m)^(foo|bar)"], ["(?-u)\\b(foo|bar)\\b"], ["foo[0-9]+"], ["\\Afoo"], ["a|b|c|x"], ["abc|abd"],
            ["\\.rs"], ["Foo|FOO|foo"], ["fn|let|if"], ["(?-u)\\Bfoo"]]
    hays = [b"foo", b"xfoo foo", b"foo foo\nfoo", b"barfoo foo bar", b"\nfoo\n", b"Foo FOO foo", b"fn x let y if z",
            b"x.rs y.rs", b"abc abd", b"foo123 bar99"]
    for patterns in pats:
        for build in ("pre", "pre,specialize", "pre,all", "pre,noclasses"):
            for hay in hays:
                n = len(hay)
                emit(build, [f"iter,hay={hx(hay)}", "iter,earliest", f"span=1..{n}", f"span=1..{n},win=1",
                             f"anch=yes,span=0..{n}", f"iter,win=1,span=2..{n}"], patterns)
    # A quit byte that only the reverse search can read: the forward search jumps to the
    # candidate with the prefilter, and the anchored reverse search stops two bytes after the
    # match start (it reads one more byte than the match needs, then the dead state).
    for quit in ("quit=10", "quit=0x78"):
        for patterns in (["foo"], ["(?m)^foo"], ["fo+"]):
            for build in (quit, "pre," + quit, "pre,specialize," + quit):
                for hay in (b"\nxxfoo", b"\nxfoo", b"\nfoo", b"xxxxfoo\n", b"\n\nxxfoo foo", b"xxxfoo xxxfoo"):
                    n = len(hay)
                    emit(build, [f"hay={hx(hay)}", f"span=1..{n}", f"span=2..{n}", f"span=3..{n},win=2", "iter",
                                 f"iter,span=2..{n}"], patterns)


def words(n, seed):
    out = []
    x = seed
    ws = [b"foo", b"bar", b"baz", b"qux", b"a", b"bb", b"ccc"]
    for _ in range(n):
        x = (x * 1103515245 + 12345) & 0x7FFFFFFF
        out.append(ws[(x >> 16) % len(ws)])
    return b" ".join(out)


def section6():
    # Quit bytes: matches before the error, the error's byte and offset.
    for quit in ("quit=10", "quit=0x20", "quit=0x78"):
        for build in (quit, quit + ",specialize", quit + ",all", quit + ",noclasses"):
            for patterns in (["foo"], ["[a-z]+"], ["foo\\p{any}+bar"], ["a+", "b+"], ["\\w+"], ["o*"]):
                for hay in (b"foo foo\nfoo", b"foo\nbar", b"foo bar\nxfoo", b"foo\nxfoo\nbar", b"abc xyz foo\n"):
                    n = len(hay)
                    emit(build, [f"iter,hay={hx(hay)}", "iter,earliest", f"iter,span=1..{n}", f"span=0..{n}",
                                 "iter,anch=yes", f"iter,win=2,span=3..{n}"], patterns)
    # Give-up policies on the smallest cache: the cache is shared by all the searches of an
    # iteration, so the later searches of one give up after the earlier ones matched.
    pats = [["[a-z]+"], ["\\w+"], ["foo|bar|baz|qux"], ["(foo|bar)+"], ["[abc]+x|[abc]+"], ["b+"], ["a|b|c"]]
    for patterns in pats:
        for hay in (words(8, 1), words(12, 2), words(20, 3)):
            for maxclears in (0, 1, 2, 3, 5):
                for extra in ("", ",noclasses", ",specialize", ",all", ",bytesper=3", ",bytesper=40"):
                    b = f"cap=0,skipcheck,maxclears={maxclears}" + extra
                    emit(b, [f"iter,hay={hx(hay)}", "iter,earliest", f"iter,win=3", "reset,iter", f"iter,limit=3"],
                         patterns)
    # The reverse search gives up, or the forward one does: a sweep of capacities with one clear
    # allowed, a few patterns, one search each.
    for patterns in (["[a-z]+x"], ["foo[a-z]*bar"], ["(a|b)*c(a|b){3}"], ["\\w+\\s\\w+"]):
        hay = b"abababcababab foobarfoo xyzfoobar abababcababab"
        n = len(hay)
        for cap in range(0, 3000, 97):
            for maxclears in (0, 1):
                b = f"cap={cap},skipcheck,maxclears={maxclears}"
                emit(b, [f"iter,hay={hx(hay)}", f"span=3..{n}", f"anch=yes,span=0..{n}", "iter,earliest"], patterns)


section1_2()
section3()
section4()
section5()
section6()
