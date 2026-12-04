#!/usr/bin/env python3
"""Corpus of the oracle's `graphemes` subcommand (PLAN.md P15.5, TESTING.md section 3).

One haystack in hex per line. The class of each scalar is read from regex-syntax's
`unicode_tables/grapheme_cluster_break.rs` and the `EXTENDED_PICTOGRAPHIC` table of
`property_bool.rs` in `reference/`, not from the port's converted tables. In this order:
  A. every ordered pair of the 15 categories (the 13 Grapheme_Cluster_Break values,
     Extended_Pictographic, any other), each category represented by two scalars that are
     in it and in no other (the first and the last such scalar of its table), all four
     combinations;
  B. the sequences with a rule of their own: emoji ZWJ sequences (GB11), one to five
     regional indicators (GB12, GB13), Hangul syllable sequences (GB6 to GB8), consonant,
     virama, consonant (GB9c, which bstr's DFA lacks), CR LF;
  C. ASCII with whitespace at each place `decode_grapheme`'s ASCII shortcut tests;
  D. invalid UTF-8 before, inside and after a cluster.
Every haystack is written once, first occurrence kept.

Usage (normally through scripts/gen-golden.sh):  python3 -I scripts/grapheme-corpus.py
"""
import re
from pathlib import Path

TABLES = Path(__file__).resolve().parent.parent / "reference" / "regex-syntax-0.8.11" / "src" / "unicode_tables"

CLASSES = ["CR", "LF", "CONTROL", "EXTEND", "ZWJ", "REGIONAL_INDICATOR", "PREPEND",
           "SPACINGMARK", "L", "V", "T", "LV", "LVT"]

CHAR = r"'((?:\\u\{[0-9a-fA-F]+\}|\\.|[^'\\]))'"
ESCAPES = {"\\n": "\n", "\\r": "\r", "\\t": "\t", "\\'": "'", "\\\\": "\\", "\\0": "\0"}


def rust_char(s):
    if s.startswith("\\u{"):
        return int(s[3:-1], 16)
    return ord(ESCAPES.get(s, s))


def table(path, name):
    text = path.read_text(encoding="utf-8")
    m = re.search(rf"pub const {name}: &'static \[\(char, char\)\] =\s*&\[(.*?)\];", text, re.S)
    if not m:
        raise SystemExit(f"{path}: no table {name}")
    return [(rust_char(a), rust_char(b)) for a, b in re.findall(rf"\({CHAR},\s*{CHAR}\)", m.group(1))]


def main():
    tables = {c: table(TABLES / "grapheme_cluster_break.rs", c) for c in CLASSES}
    tables["EXTPICT"] = table(TABLES / "property_bool.rs", "EXTENDED_PICTOGRAPHIC")

    def owner(cp):
        return [c for c, rs in tables.items() if any(a <= cp <= b for a, b in rs)]

    reps = {}
    for c, rs in tables.items():
        alone = [cp for a, b in rs for cp in (a, b) if owner(cp) == [c]]
        if len(alone) < 2:
            alone = [cp for a, b in rs for cp in range(a, b + 1) if owner(cp) == [c]]
        reps[c] = [alone[0], alone[-1]]
    reps["OTHER"] = [ord("a"), 0x65E5]  # 'a', '日'
    for cp in reps["OTHER"]:
        assert owner(cp) == [], hex(cp)

    out = []
    for c1 in reps:
        for c2 in reps:
            for a in reps[c1]:
                for b in reps[c2]:
                    out.append((chr(a) + chr(b)).encode())

    zwj, man, woman, girl, tone, ri = "‍", "👨", "👩", "👧", "\U0001F3FB", "🇺🇸🇫🇷🇩"
    out += [s.encode() for s in [
        man + zwj + woman, man + zwj + woman + zwj + girl, man + tone + zwj + woman,
        man + "́" + zwj + woman, man + zwj + "a", "a" + zwj + woman, zwj + man,
        man + zwj + zwj + woman, "❤️" + zwj + "🔥",
    ]]
    for n in range(1, 6):
        out += [ri[:n].encode(), ("a" + ri[:n]).encode(), (ri[:n] + "a").encode(),
                (ri[:n] + "́").encode(), (ri[:n] + zwj + ri[:1]).encode()]
    L, V, T, LV, LVT = "ᄀ", "ᅡ", "ᆨ", "가", "각"
    out += [s.encode() for s in [
        L + V + T, L + LV, L + LVT, L + L + V, LV + V, LV + T, LVT + T, LVT + V, V + V + T,
        T + T, LV + L, T + L, L + V + T + "́", "한국어",
    ]]
    out += [s.encode() for s in [
        "क्ष", "क्‍ष", "क््ष",
        "कि", "؀a", "؀ ", "\r\n", "\r\r\n", "\r\n\n", "\n\r", "a\r\nb",
    ]]
    for ws in " \t\n\x0b\x0c\r":
        out += [s.encode() for s in [
            ws, ws + ws, "a" + ws, ws + "a", ws + "ab", "a" + ws + "b", ws + "́",
            "a" + ws + "́", "ab" + ws, ws + "é", ws + "‍",
        ]]
    out += [s.encode() for s in ["ab", "abc", "á", "ab́", "áb", "é́x",
                                 "ab" + man + zwj + woman + "cd"]]
    acute, eur = "́".encode(), "€".encode()
    out += [
        b"\xff", b"\xff\xff", b"\xffa", b"a\xff", b"\xff" + "é".encode(), "é".encode() + b"\xff",
        b"e\xff" + acute, b"e" + acute[:1], b"e" + acute[:1] + b"x", eur[:2], eur[:2] + b"a",
        eur[:1] + eur, b"\xed\xa0\x80", b"\xc0\x80", b"\xf4\x90\x80\x80", b"\xf0\x9f\x98a",
        man.encode() + zwj.encode()[:2], man.encode() + zwj.encode()[:2] + woman.encode(),
        man.encode()[:3] + zwj.encode() + woman.encode(), "🇺".encode() + "🇸".encode()[:3],
        b"\x80" + acute, "क्".encode() + b"\xe0\xa4", b"a\x80b\xc3",
        b"\r\xff\n", b" \xff", b"\xff ",
    ]

    seen = set()
    for hay in out:
        if hay not in seen:
            seen.add(hay)
            print(hay.hex())


main()
