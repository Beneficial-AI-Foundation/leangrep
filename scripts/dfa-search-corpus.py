#!/usr/bin/env python3
"""Corpus of the oracle's `dfa-search` subcommand (PLAN.md P15.4, TESTING.md section 3).

One line per search, tab-separated:
  <file of testdata/dfa/>\t<fwd|rev>\t<yes|no>\t<0|1>\t<start>\t<end>\t<haystack in hex>
(direction, anchored, earliest, the span). Every haystack runs on the forward grapheme and word
DFAs and the reverse grapheme DFA, anchored, over the whole haystack, from every start offset
to the end, from 0 to every end offset, and over 1..len-1; earliest on every other span. A few
unanchored searches check the error of these anchored-only DFAs.
"""

GF = "grapheme_break_fwd.littleendian.dfa"
GR = "grapheme_break_rev.littleendian.dfa"
WF = "simple_word_fwd.littleendian.dfa"

HAYSTACKS = [
    b"",
    b"a",
    b"abc",
    b"foo bar_9!",
    "αβγ".encode(),
    "日本語".encode(),
    "😀x".encode(),
    "éx".encode(),
    "à́̂b".encode(),
    "🇺🇸🇫🇷".encode(),
    "🇺🇸🇫x".encode(),
    b"a\r\nb",
    b"\r\n\r\n",
    b"\r\r\n",
    "한국어".encode(),
    "각x".encode(),
    "👨‍👩‍👧!".encode(),
    "δ_x1 é".encode(),
    b"\xffabc",
    b"ab\xffcd",
    b"abc\xe2\x82",
    b"\xe2\x82\xac\xe2\x82",
    b"\xf0\x9f\x98a\xcc\x81",
]


def spans(n):
    out = [(0, n)]
    out += [(i, n) for i in range(1, n + 1)]
    out += [(0, j) for j in range(n)]
    if n >= 2:
        out.append((1, n - 1))
    return out


def main():
    lines = []
    for hay in HAYSTACKS:
        for k, (s, e) in enumerate(spans(len(hay))):
            for f, d in [(GF, "fwd"), (WF, "fwd"), (GR, "rev")]:
                lines.append(f"{f}\t{d}\tyes\t{k % 2}\t{s}\t{e}\t{hay.hex()}")
    for hay in [b"", b"abc", "é".encode()]:
        for f, d in [(GF, "fwd"), (WF, "fwd"), (GR, "rev")]:
            lines.append(f"{f}\t{d}\tno\t0\t0\t{len(hay)}\t{hay.hex()}")
    print("\n".join(lines))


main()
