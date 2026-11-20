#!/usr/bin/env python3
"""Corpus of the oracle's `utf16` subcommand (PLAN.md P11.14a, TESTING.md section 3).

One line per decoder, tab-separated:
  <le|be>\t<1|0>\t<input in hex, or ->\t<step>,<step>,...
The decoder is encoding_rs's `new_decoder_with_bom_removal` for that byte order. The flag picks
`decode_to_utf8` (1) or `decode_to_utf8_without_replacement` (0). A step is `feed:room:last`:
the call gets up to `feed` bytes of what the previous calls left unread (the oracle clamps it
and moves its cursor by each call's `read`), a destination of `room` bytes, and `last` (0 or 1).

What the corpus covers: no BOM, each BOM, a doubled BOM, the other order's BOM at the start and
after one, a BOM cut after its first byte, a BOM alone; every surrogate case (a pair, high then
BMP, high then high, lone low, high at the end, high and an odd byte at the end); an odd trailing
byte; U+0000, also right after a high surrogate; runs of ASCII, of 2- and 3-byte BMP and of
astral characters; the inputs of the eight `utf_16.rs` tests that decode to UTF-16 (not ported),
fed one byte and three bytes at a time; rooms 0 to 8, 16, 4096 and 8192; every split point of
inputs up to 12 bytes; and random inputs and steps from a fixed seed.

encoding_rs panics in two places, and a record must not reach either:
  - on a decoder that has finished (a call with `last` that returned `InputEmpty`): the oracle
    ends a record there, so a corpus may leave steps behind that never run;
  - on a call that starts after the first byte of a BOM was the whole of the first call
    (`SeenUtf16LeFirst` or `SeenUtf16BeFirst`), with room under 4, and with input or `last`.
    `fix_rooms` raises such a room to 4, and the oracle stops with a message if it was missed.
Run with `python3 -I`; the output is the same on every run.
"""

import sys

LONG_LE = "00000000000000003dd8a9dc00000000000000003dd80000000000000000a9dc000000000000000000000000000000003dd8ff00000000000000003dd8a9dc00000000000000003dd80000000000000000a9dc000000000000000000000000000000003dd8"
LONG_BE = "0000000000000000d83ddca90000000000000000d83d0000000000000000dca900000000000000000000000000000000d83dff0000000000000000d83ddca90000000000000000d83d0000000000000000dca900000000000000000000000000000000d83d"
REST = 1 << 20  # a feed that means "everything that is left"
ROOMS = [0, 1, 2, 3, 4, 5, 6, 7, 8, 16, 4096, 8192]


class Rng:
    """SplitMix64, as `Tests.Rng` in the Lean tests, so the corpus does not depend on Python."""

    def __init__(self, seed):
        self.state = seed

    def next(self):
        m = (1 << 64) - 1
        self.state = (self.state + 0x9E3779B97F4A7C15) & m
        z = self.state
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & m
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & m
        return z ^ (z >> 31)

    def below(self, n):
        return self.next() % n

    def pick(self, xs):
        return xs[self.below(len(xs))]


def units(us, be):
    out = bytearray()
    for u in us:
        out += u.to_bytes(2, "big" if be else "little")
    return bytes(out)


def utf16(text, be):
    return units(text_units(text), be)


def text_units(text):
    us = []
    for ch in text:
        c = ord(ch)
        if c >= 0x10000:
            c -= 0x10000
            us += [0xD800 + (c >> 10), 0xDC00 + (c & 0x3FF)]
        else:
            us.append(c)
    return us


def inputs(be):
    """Named inputs for one byte order: (name, bytes). `bom` is the order's own BOM."""
    bom = units([0xFEFF], be)
    other = units([0xFEFF], not be)
    u = lambda *us: units(us, be)
    t = lambda s: utf16(s, be)
    out = [
        ("empty", b""),
        ("a", t("a")),
        ("ab", t("ab")),
        ("abc", t("abc")),
        ("bom", bom),
        ("bom ab", bom + t("ab")),
        ("bom bom ab", bom + bom + t("ab")),
        ("bom other ab", bom + other + t("ab")),
        ("other ab", other + t("ab")),
        ("other", other),
        ("bom first byte", bom[:1]),
        ("bom first byte, ab", bom[:1] + t("ab")),
        ("bom first byte, odd", bom[:1] + b"\x41"),
        ("first byte, 2nd byte, odd", bom[:1] + bom[1:2] + b"\x41"),
        ("first byte of other bom", other[:1]),
        ("é ä", t("éä")),
        ("☃", t("☃")),
        ("日本語", t("日本語")),
        ("😀", t("😀")),
        ("💩☃", t("💩☃")),
        ("a😀b", t("a😀b")),
        ("x é ☃ 😀", t("xé☃😀")),
        ("bom é", bom + t("é")),
        ("bom 😀", bom + t("😀")),
        ("pair", u(0xD83D, 0xDCA9)),
        ("high, bmp", u(0xD83D, 0x2603)),
        ("high, ascii", u(0xD83D, 0x61)),
        ("high, high", u(0xD83D, 0xD83D)),
        ("high, high, low", u(0xD83D, 0xD83D, 0xDCA9)),
        ("high, high, bmp", u(0xD83D, 0xD83E, 0x2603)),
        ("lone low", u(0xDCA9)),
        ("lone low, bmp", u(0xDCA9, 0x2603)),
        ("low, low", u(0xDCA9, 0xDCA9)),
        ("a, low, b", u(0x61, 0xDCA9, 0x62)),
        ("high at the end", u(0x61, 0xD83D)),
        ("high at the end, after a pair", u(0xD83D, 0xDCA9, 0xD83D)),
        ("high, odd byte", u(0x61, 0xD83D) + b"\xA9"),
        ("high alone, odd byte", u(0xD83D) + b"\xA9"),
        ("odd byte", t("a") + b"\x62"),
        ("odd byte after bom", bom + t("a") + b"\x62"),
        ("one byte", b"\x41"),
        ("nul", u(0)),
        ("a nul b", u(0x61, 0, 0x62)),
        ("nul nul", u(0, 0)),
        ("high, nul", u(0xD83D, 0)),
        ("high, nul, a", u(0xD83D, 0, 0x61)),
        ("high, high, nul", u(0xD83D, 0xD83E, 0)),
        ("bom nul", bom + u(0)),
        # The inputs of the eight tests that decode to UTF-16 (`utf_16.rs`), not ported.
        ("test: one by one", bytes.fromhex("00 61 00 E4 26 03 D8 3D DC A9" if be else "61 00 E4 00 03 26 3D D8 A9 DC")),
        ("test: three at a time", bytes.fromhex("00 E4 26 03 D8 3D DC A9 00 61 00 E4" if be else "E4 00 03 26 3D D8 A9 DC 61 00 E4 00")),
        ("test: bom prefixed split", bytes.fromhex("FE FD" if be else "FF FD")),
        ("test: bom prefix", bytes.fromhex("FE" if be else "FF")),
        # The inputs of `test_utf_16_decode` and the two `near_end` tests, in this byte order.
        ("test: near end", bytes.fromhex("26 03 26 03" if be else "03 26 03 26")),
        ("test: ab odd", bytes.fromhex("00 61 00" if be else "61 00 62")),
        ("test: high, odd low byte", bytes.fromhex("D8 3D DC" if be else "3D D8 A9")),
        ("test: pair, bmp", bytes.fromhex("D8 3D DC A9 26 03" if be else "3D D8 A9 DC 03 26")),
        ("test: low, bmp", bytes.fromhex("DC A9 26 03" if be else "A9 DC 03 26")),
        ("test: high, bmp", bytes.fromhex("D8 3D 26 03" if be else "3D D8 03 26")),
    ]
    # `long_le` and `long_be` of `test_utf_16_decode` (101 bytes: zeros, pairs, a lone high, a
    # lone low, an odd byte in the middle, a high surrogate at the end) as the test cuts them:
    # `[..50]` and `[51..]`. The same text, with an odd byte in front, in this corpus's own cut.
    long_hex = LONG_BE if be else LONG_LE
    long_ = bytes.fromhex(long_hex)
    out.append(("test: long, first half", long_[:50]))
    out.append(("test: long, second half", long_[51:]))
    out.append(("long: odd alignment", long_[50:]))
    # Runs: ASCII, 2-byte, 3-byte, astral and a mix, long enough to cross the 4-byte room edge
    # of the fast path (`convert_unaligned_utf16_to_utf8`) at every offset.
    out.append(("ascii run 9", t("abcdefghi")))
    out.append(("ascii run 70", t("0123456789" * 7)))
    out.append(("ascii run 200", t("The quick brown fox jumps over the lazy dog. " * 5)[: 400]))
    out.append(("2-byte run", t("éàüöäçñß" * 5)))
    out.append(("3-byte run", t("日本語のテキスト" * 4)))
    out.append(("astral run", t("😀🎉💩🚀" * 5)))
    out.append(("mixed run", t("ab é日😀 " * 8)))
    out.append(("bom, mixed run", bom + t("ab é日😀 " * 8)))
    out.append(("ascii then high at the end", t("a" * 30) + u(0xD83D)))
    out.append(("ascii then lone low", t("a" * 30) + u(0xDCA9) + t("b" * 5)))
    return out


def split_points(n):
    return range(n + 1)


def first_bom(be):
    return 0xFE if be else 0xFF


def fix_rooms(steps, inp, be):
    """Raise the room of the call that follows a BOM's first byte to 4, as the header says.

    A mirror of the checks in the oracle's `utf16`. The state `SeenUtf16*First` arises only when
    the first call that is not empty and not `last` is exactly the BOM's first byte, which the
    decoder reads whole (the cursor is then at 1), so no other cursor needs tracking."""
    out = []
    started = False  # a call with input or `last` has run
    seen_first = False
    for feed, room, last in steps:
        n = min(feed, len(inp) - (1 if seen_first else 0))
        starts = False
        if seen_first:
            if n > 0 or last:
                room = max(room, 4)
                seen_first = False
        elif not started and n == 1 and not last and inp[0] == first_bom(be):
            starts = True
        if n > 0 or last:
            started = True
        if starts:
            seen_first = True
        out.append((feed, room, last))
    return out


def fmt(steps):
    return ",".join(f"{f}:{r}:{1 if l else 0}" for f, r, l in steps)


def line(be, replace, inp, steps):
    steps = fix_rooms(steps, inp, be)
    return "\t".join(["be" if be else "le", "1" if replace else "0", inp.hex() or "-", fmt(steps)])


def main():
    lines = []
    rng = Rng(0x1EAF6E9)
    big = lambda n: n <= 40  # inputs that the per-byte and draining schedules also run on
    for be in (False, True):
        for name, inp in inputs(be):
            n = len(inp)
            # Whole input in each room, then the rest in a big room; `last` at once for a few.
            for room in ROOMS if big(n) else (0, 4, 7, 8, 4096, 8192):
                lines.append(line(be, True, inp, [(REST, room, False), (REST, 4096, False), (REST, 4096, True)]))
            for room in (0, 4, 8, 4096):
                lines.append(line(be, True, inp, [(REST, room, True), (REST, 4096, True)]))
            # Draining with a small room: each call writes a little (or nothing), `last` at the
            # end, with replacement and raw.
            if n <= 24:
                for room in (4, 5):
                    steps = [(REST, room, False)] * (n + 2) + [(REST, room, True)] * (n + 3)
                    lines.append(line(be, True, inp, steps))
                lines.append(line(be, False, inp, [(REST, 4, False)] * (n + 2) + [(REST, 4, True)] * (n + 3)))
            # Raw: calls repeated until every malformed sequence has been returned.
            k = min(6, n // 2 + 2)
            lines.append(line(be, False, inp, [(REST, 4096, False)] * k + [(REST, 4096, True)] * k))
            # One byte and three bytes at a time.
            for room in (4096, 4):
                if room == 4096 and n <= 60 or big(n):
                    lines.append(line(be, True, inp, [(1, room, False)] * n + [(0, room, True)] * 2))
                    lines.append(line(be, True, inp, [(3, room, False)] * (n // 3 + 1) + [(0, room, True)] * 2))
            if n > 60:  # the runs: chunks of 7 and 33 bytes (odd sizes, so units are cut)
                for feed in (7, 33):
                    lines.append(line(be, True, inp, [(feed, 4096, False)] * (n // feed + 1) + [(0, 4096, True)] * 2))
            if big(n):
                lines.append(line(be, False, inp, [(1, 4096, False), (1, 4096, False)] * n + [(0, 4096, True)] * 3))
                lines.append(line(be, False, inp, [(3, 4096, False)] * (2 * n // 3 + 4) + [(0, 4096, True)] * 3))
            # Every split point of an input up to 12 bytes: head and tail in a big room (`last`
            # with the tail), raw with the calls repeated, a head room of 3 then 4.
            if n <= 12:
                for i in split_points(n):
                    lines.append(line(be, True, inp, [(i, 4096, False), (REST, 4096, True)]))
                    lines.append(line(be, False, inp, [(i, 4096, False)] + [(REST, 4096, False)] * 2 + [(REST, 4096, True)] * 2))
                    lines.append(line(be, True, inp, [(i, 3, False), (REST, 4, False), (REST, 4096, True)]))
            # The `testing.rs` helper: every split point, room `max_utf8_buffer_length` (what a
            # fresh removing decoder says: 1 + 3 * ((n + 1) / 2)), head then tail with `last`.
            if 1 < n <= 52:
                room = 1 + 3 * ((n + 1) // 2)
                for i in range(n):
                    lines.append(line(be, True, inp, [(i, room, False), (REST, room, True)]))
    # Random inputs and steps.
    alphabet = [0x61, 0x7F, 0x80, 0xE4, 0x7FF, 0x800, 0x2603, 0xFFFD, 0xFEFF, 0xFFFE, 0, 0xD7FF,
                0xD800, 0xD83D, 0xDBFF, 0xDC00, 0xDCA9, 0xDFFF, 0xE000, 0x0A]
    feeds = [0, 1, 2, 3, 4, 5, 7, 11, 100, REST]
    for _ in range(300):
        be = rng.below(2) == 1
        us = [rng.pick(alphabet) for _ in range(rng.below(24))]
        inp = units(us, be)
        if rng.below(3) == 0:
            inp = inp[: len(inp) - rng.below(2)] + (b"\x41" if rng.below(2) else b"")
        if rng.below(4) == 0 and inp:
            inp = inp[1:] if rng.below(2) else b"\xFF" + inp
        steps = []
        for _ in range(1 + rng.below(6)):
            steps.append((rng.pick(feeds), rng.pick(ROOMS), rng.below(8) == 0))
        steps += [(REST, 4096, False)] * 2 + [(REST, 4096, True)] * 3
        lines.append(line(be, rng.below(3) != 0, inp, steps))
    sys.stdout.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
