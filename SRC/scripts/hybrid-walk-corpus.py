#!/usr/bin/env python3
"""Corpus of the oracle's `hybrid` subcommand for walks (PLAN.md P17.2, TESTING.md section 3).

One line per walk, tab-separated:
  walk\t<build options>\t<walk options>\t<pattern>\t<pattern>...
Build options are those of `scripts/hybrid-corpus.txt` plus `maxclears=<n>` and `bytesper=<n>`
(`minimum_cache_clear_count`, `minimum_bytes_per_state`). Walk options: `rev`, `anch=yes`,
`anch=<n>`, `span=<lo>..<hi>`, `win=<n>`, `hay=<hex>`, `then=<hex>` (repeatable), `reset`.
The oracle's doc comment on `hybrid_walk` says what each does.

Sections:
 1. every distinct pattern list of `scripts/dfa-corpus.txt` (P16.1's lines) whose options the lazy
    DFA has, forward on the DFA it builds, and reverse on a `reverse` DFA, over two haystacks each;
    a line the lazy DFA cannot build (a Unicode word boundary without `uwb`) is recorded as the
    build error (only the dense corpus's lines are such; the later sections build);
 2. the five start configurations (look-behind byte: word, `\\n`, `\\r`, custom, none), forward and
    reverse, with and without `specialize`;
 3. `each` with anchored patterns, a pattern index out of range, anchored without `each`;
 4. quit bytes, and the start error when the look-behind byte is one;
 5. windows (`win=`) and chained walks (`then=`, with and without `reset`);
 6. caches that clear (`cap=0,skipcheck`, and small capacities), the saved source on an unknown
    edge over a range of capacities, and give-up policies.
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))

HAYSTACKS = [
    b"",
    b"a",
    b"abc",
    b"foo bar",
    b"foobar baz",
    b"aabbab",
    b"a1_ b",
    "αβγ x".encode(),
    "δ_x1 é".encode(),
    "日本語".encode(),
    b"\nfoo\n",
    b"a\r\nb\r\nab",
    b"\xffab\xfe",
    b"make maple maker",
    b"/* c */ \"s\" x",
    b"abab" * 4,
]


def hx(b):
    return b.hex()


def line(build, walk, patterns):
    print("\t".join(["walk", build or "-", walk or "-"] + patterns))


# Options the dense corpus has that the lazy DFA has too.
KEEP = {"all", "each", "noclasses", "uwb", "specialize", "reverse", "utf8=false"}


def keep(opt):
    return opt in KEEP or opt.startswith("quit=") or opt.startswith("lineterm=")


def section1():
    seen = set()
    n = 0
    with open(os.path.join(HERE, "..", "LEAN", "testdata", "dfa-corpus.txt"), encoding="utf-8") as f:
        for raw in f:
            raw = raw.rstrip("\n")
            if not raw or raw.startswith("#"):
                continue
            fields = raw.split("\t")
            opts = [o for o in fields[0].split(",") if o != "-"]
            patterns = fields[1:]
            if "anchored" in opts or "unanchored" in opts or "both" in opts:
                continue
            mapped = [o for o in opts if keep(o)]
            key = (tuple(mapped), tuple(patterns))
            if key in seen:
                continue
            seen.add(key)
            build = ",".join(mapped)
            rev = "reverse" in mapped
            for k in range(2):
                h = HAYSTACKS[(n + 5 * k) % len(HAYSTACKS)]
                line(build, ("rev," if rev else "") + "hay=" + hx(h), patterns)
            n += 1


def section2():
    # Word assertions need `uwb` (the haystacks are ASCII, so nothing quits) or `(?-u)`; the
    # line assertions are the same with or without. Each pattern runs under both.
    pats = [(r"\bfoo", "uwb"), (r"(?-u)\bfoo", ""), (r"(?m)^foo$", "uwb"), (r"(?m)^a", ""),
            (r"a$", ""), (r"\Bx", "uwb"), (r"(?-u)\Bx", ""), (r"foo\b", "uwb"), (r"(?-u)foo\b", "")]
    # Look-behind bytes: a word byte, \n, \r, a non-word byte, none.
    for p, base in pats:
        for spec in [base, (base + ",specialize").lstrip(",")]:
            for lb in [b"w", b"\n", b"\r", b" "]:
                hay = lb + b"foo\nxa" + lb
                for rev in ("", "rev,"):
                    # Forward: the byte before the span; reverse: the byte after it.
                    sp = "span=1..7"
                    line(spec, rev + sp + ",hay=" + hx(hay), [p])
            # No look-behind byte: the span starts the haystack (forward), ends it (reverse).
            line(spec, "hay=" + hx(b"foo\nxa"), [p])
            line(spec, "rev,hay=" + hx(b"foo\nxa"), [p])
    # A custom line terminator (0) as the look-behind byte.
    for p in [r"(?m)^a", r"(?m)a$", r"(?-u)\ba", r"\ba"]:
        for spec in ["lineterm=0,uwb", "lineterm=0,uwb,specialize"]:
            line(spec, "span=1..3,hay=" + hx(b"\x00a\x00a\x00"), [p])
            line(spec, "rev,span=1..3,hay=" + hx(b"\x00a\x00a\x00"), [p])
    # The CRLF family.
    for p in [r"(?mR)^a", r"(?mR)a$", r"(?Rm)^$"]:
        line("", "span=1..4,hay=" + hx(b"\r\na\r\n"), [p])
        line("", "rev,span=1..4,hay=" + hx(b"\r\na\r\n"), [p])
        line("", "span=2..4,hay=" + hx(b"\r\na\r\n"), [p])


def section3():
    pats = ["foo", "bar", "foobar", "a+b"]
    hay = hx(b"foobar aab")
    for anch in ["yes", "0", "1", "2", "3", "4", "7"]:
        line("each", "anch=" + anch + ",hay=" + hay, pats)
        line("each,specialize", "anch=" + anch + ",hay=" + hay, pats)
        line("each,all", "anch=" + anch + ",hay=" + hay, pats)
        line("each,reverse", "rev,anch=" + anch + ",hay=" + hay, pats)
    # Anchored for a pattern without `each`: the start error.
    for anch in ["0", "1"]:
        line("", "anch=" + anch + ",hay=" + hay, pats)
        line("", "rev,anch=" + anch + ",hay=" + hay, pats)
    line("", "anch=yes,hay=" + hay, pats)
    line("", "anch=yes,span=3..9,hay=" + hay, pats)
    line("each", "anch=yes,span=3..9,hay=" + hay, pats)
    line("each", "anch=1,span=3..9,hay=" + hay, pats)
    # Match order and several matches in one state.
    line("all,each", "hay=" + hx(b"foobar"), ["foo", "foo|bar", "foobar", "(?:)"])
    line("all", "hay=" + hx(b"foobar"), ["foo", "foo|bar", "foobar", "(?:)"])
    line("", "hay=" + hx(b"foobar"), ["foo", "foo|bar", "foobar", "(?:)"])
    line("all", "hay=" + hx(b"ab"), ["a", "ab", "b", "[ab]*"])
    line("each", "hay=" + hx(b"ab"), [])
    line("", "hay=" + hx(b"ab"), [])


def section4():
    pats = [r"a+b", r"\w+", r"[a-z]+\d"]
    hay = b"xyz a1b9 \xffq"
    for q in ["quit=10", "quit=0x80..0xFF", "quit=97", "quit=32", "quit=0xFF", "quit=0..9"]:
        line(q, "hay=" + hx(hay), pats)
        line(q + ",specialize", "hay=" + hx(hay), pats)
        line(q, "rev,hay=" + hx(hay), pats)
        # The look-behind byte is a quit byte: the start error. Forward: the byte before the
        # span; reverse: the byte after it.
        line(q, "span=1..5,hay=" + hx(b"axyz a"), pats)
        line(q, "rev,span=1..5,hay=" + hx(b"axyz a"), pats)
        line(q, "span=2..6,hay=" + hx(b"\nxyz a1b9\xff"), pats)
        line(q, "rev,span=0..4,hay=" + hx(b"\nxyz a1b9\xff"), pats)
    line("quit=0xC3", "hay=" + hx("é x".encode()), [r"\w", "x"])
    line("uwb", "hay=" + hx("é x".encode()), [r"\bx"])
    line("uwb", "span=2..3,hay=" + hx("é x".encode()), [r"\bx"])
    line("uwb", "hay=" + hx(b"a x"), [r"\bx"])
    line("uwb,reverse", "rev,hay=" + hx(b"a x"), [r"\bx"])
    line("uwb,reverse", "rev,hay=" + hx("a é".encode()), [r"x\b"])


def section5():
    pats = [r"(?-u)\bfoo", r"(?m)^foo$", r"a+b"]
    hay = b"xfoo\nfoo\naab"
    # A window: the whole haystack with the logical start at `win`; the record is the walk of
    # the slice. The span's start is the window's start (an empty look-behind, not the byte
    # before it) or inside it.
    for win in [0, 1, 3, 5]:
        for p in pats:
            line("", "win=%d,span=%d..%d,hay=%s" % (win, win, len(hay), hx(hay)), [p])
            line("", "win=%d,span=%d..%d,hay=%s" % (win, win + 1, len(hay), hx(hay)), [p])
            line("reverse", "rev,win=%d,span=%d..%d,hay=%s" % (win, win, len(hay) - 1, hx(hay)), [p])
            line("specialize", "win=%d,span=%d..%d,hay=%s" % (win, win, len(hay), hx(hay)), [p])
    # Chained walks on one cache: the second reuses the first's states and transitions.
    for build in ["", "specialize", "all", "each", "noclasses"]:
        for p in [["a+b"], ["foo", "bar"], [r"(?-u)\bfoo\b", "o+"]]:
            line(build, "hay=%s,then=%s" % (hx(b"aab xfoo"), hx(b"aab foo bar")), p)
            line(build, "hay=%s,then=%s,then=%s" % (hx(b"foo"), hx(b"foo!"), hx(b"fo")), p)
            line(build, "rev,hay=%s,then=%s" % (hx(b"aab xfoo"), hx(b"foo aab")), p)
    # `reset` between the walks: the second walk has the IDs of a new cache.
    for build in ["", "specialize", "each"]:
        for p in [["a+b"], ["foo", "bar"]]:
            line(build, "hay=%s,then=%s,reset" % (hx(b"aab foo"), hx(b"foo aab bar")), p)
            line(build, "hay=%s,then=%s,then=%s,reset" % (hx(b"aab"), hx(b"foo"), hx(b"bar")), p)


def section6():
    # Caches that clear: `cap=0,skipcheck` is the smallest cache (five states). The IDs and
    # the counts differ from the port's by D-031: the test compares the kinds of state.
    pats = [["a+b"], ["foo", "bar"], [r"\w+\s+\w+"], [r"(?m)^\w+$"], [r"\p{Greek}+x"]]
    hays = [b"aab aab ab xaab foo bar ", "αβγ x αβ x".encode(), b"foo\nbar\nfoo bar\n" * 2]
    for p in pats:
        for h in hays:
            for build in ["cap=0,skipcheck", "cap=0,skipcheck,specialize", "cap=0,skipcheck,all",
                          "cap=0,skipcheck,each,noclasses"]:
                line(build, "hay=" + hx(h), p)
                line(build, "rev,hay=" + hx(h), p)
    # Small capacities above the minimum: a few states fit.
    for cap in [500, 700, 1000, 2000]:
        for p in pats[:3]:
            line("cap=%d,skipcheck" % cap, "hay=" + hx(hays[0]), p)
    # A clear while a start state is saved (specialize tags it), and a chain on the same cache.
    for p in pats[:3]:
        line("cap=0,skipcheck,specialize", "hay=%s,then=%s" % (hx(hays[0]), hx(hays[2])), p)
        line("cap=0,skipcheck", "hay=%s,then=%s,reset" % (hx(hays[0]), hx(hays[2])), p)
    # The saved source on an unknown edge: `abcde`, then `abcx` and others from the start state
    # again, on one cache, at capacities from the minimum (980) up, until nothing clears. Rust and
    # the port clear at slightly different points (D-031); the test compares kinds.
    pair = ["abcde", "abcx"]
    chain = "hay=%s,then=%s,then=%s,then=%s" % (hx(b"zabcdez"), hx(b"abcxabcde"), hx(b"xabcxe"), hx(b"abcdeabcx"))
    for cap in range(980, 1600, 40):
        line("cap=%d,skipcheck,all" % cap, chain, pair)
        line("cap=%d,skipcheck,all,specialize" % cap, chain, pair)
    # An edge whose destination exists while a new state does not fit: a long haystack, so the
    # cache is full and its states are visited again.
    lcg = []
    x = 12345
    for _ in range(120):
        x = (x * 1103515245 + 12345) % 2147483648
        lcg.append("abcx"[(x // 65536) % 4])
    long_hay = hx("".join(lcg).encode())
    for p in ["[a-c]{1,6}x", "(a|b|c)*c(a|b|c){3}x"]:
        for cap in range(700, 1500, 50):
            line("cap=%d,skipcheck" % cap, "hay=" + long_hay, [p])
    # Give-up policies: the cache may clear `maxclears` times; then it gives up, or goes on if it
    # has searched `bytesper` bytes per state. Rust's offsets of the give-up are not the port's
    # (the stack capacity term), so the test checks the kinds so far, and that an error of the port
    # is the give-up error.
    for p in pats[:3]:
        line("cap=0,skipcheck,maxclears=0", "hay=" + hx(hays[0]), p)
        line("cap=0,skipcheck,maxclears=2", "hay=" + hx(hays[0]), p)
        line("cap=0,skipcheck,maxclears=1,bytesper=1", "hay=" + hx(hays[0] * 4), p)


def main():
    print("# Corpus of the oracle's `hybrid` subcommand, walks (generated by scripts/hybrid-walk-corpus.py;"
          " do not edit).")
    section1()
    section2()
    section3()
    section4()
    section5()
    section6()


if __name__ == "__main__":
    main()
