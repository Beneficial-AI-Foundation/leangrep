#!/usr/bin/env python3
"""Corpus of the oracle's `sparse-dfa` subcommand (PLAN.md P15.3, TESTING.md section 3).

One line per case, tab-separated:
  file\t<name>                      read a file of testdata/dfa/ whole
  prefix\t<name>\t<len>             read its first <len> bytes
  corrupt\t<name>\t<offset>\t<hex>  read it with <hex> written at <offset>
Offsets are computed from the grapheme file's layout, so a reader of this script can see which
field each corruption hits. Run from the repository root.
"""
import struct

G = "grapheme_break_fwd.littleendian.dfa"
FILES = [G, "grapheme_break_fwd.bigendian.dfa", "grapheme_break_rev.littleendian.dfa",
         "simple_word_fwd.littleendian.dfa"]


def u32(d, o):
    return struct.unpack_from("<I", d, o)[0]


def le32(n):
    return struct.pack("<I", n).hex()


def layout(d):
    """Offsets of the fields of a little-endian sparse DFA."""
    trans = 48                       # label 32, endianness 4, version 4, unused 4, flags 4
    sparse_len_at = trans + 8 + 256  # state length, pattern length, byte classes
    sparse = sparse_len_at + 4
    start = sparse + u32(d, sparse_len_at)
    table = start + 4 + 256 + 4 + 4 + 4 + 4  # kind, byte map, stride, patterns, two universals
    special = table + 2 * 6 * 4              # no per-pattern starts in these files
    states = {}                              # state ID -> (ntrans, is_match, its offset)
    o = sparse
    while o < start:
        n = struct.unpack_from("<H", d, o)[0]
        m, n = n >> 15, n & 0x7FFF
        states[o - sparse] = (n, m, o)
        p = o + 2 + 6 * n
        if m:
            p += 4 + 4 * u32(d, p)
        o = p + 1 + d[p]
    return sparse, start, table, special, states


def main():
    out = [f"file\t{f}" for f in FILES]
    d = open(f"LEAN/testdata/dfa/{G}", "rb").read()
    sparse, start, table, special, states = layout(d)
    first_match = min(i for i, (_, m, _) in states.items() if m)
    _, _, mo = states[first_match]
    start_id = u32(d, table + 6 * 4)  # the first anchored start
    two = next(i for i, (n, m, _) in states.items() if n >= 2 and not m)
    corrupt = [
        (0, b"x".hex()),                       # label
        (32, le32(0xFFFE)),                    # endianness check
        (36, le32(3)),                         # version
        (40, le32(1)),                         # unused space: ignored
        (44, le32(7)),                         # flags: all set
        (48, le32(len(states) + 1)),           # state length
        (52, le32(2)),                         # pattern length
        (56 + 255, "ff"),                      # byte class of 0xFF beyond the alphabet
        (sparse - 4, le32(0)),                 # sparse transitions length 0
        (sparse - 4, le32(0xFFFFFFFF)),        # sparse transitions length too big
        (sparse + 2 + 2, le32(1)),             # DEAD's EOI transition to no state
        (sparse + 2 + 2, le32(u32(d, special + 4))),  # DEAD's EOI transition to quit
        (sparse + 8, "04"),                    # DEAD's accelerator length 4
        (sparse + 8, "01"),                    # DEAD's accelerator length 1
        (states[start_id][2], "0000"),         # a state's transition count 0
        (states[start_id][2], "0201"),         # ... and 258
        (mo, "0100"),                          # a match state not marked as one
        (mo + 2 + 6 * states[first_match][0], le32(0)),  # a match state with no patterns
        (mo + 2 + 6 * states[first_match][0] + 4, le32(0x7FFFFFFF)),  # a bad pattern ID
        (states[two][2] + 2, "ff00"),          # an input range whose start is above its end
        (start, le32(3)),                      # start kind
        (start + 260, le32(7)),                # start table stride
        (start + 264, le32(0x7FFFFFFF)),       # start table pattern count
        (start + 268, le32(0xFFFFFFFE)),       # universal unanchored start: no state ID
        (start + 272, le32(start_id)),         # universal anchored start: not validated
        (table + 6 * 4, le32(start_id + 1)),   # a start ID that is no state
        (table + 6 * 4, le32(first_match)),    # a start ID moved to a match state
        (special, le32(len(d))),               # special max beyond the sparse bytes
        (special + 8, le32(0xFFFF)),           # min_match above max_match
        (special + 32, "01"),                  # quit set: byte 0
    ]
    out += [f"corrupt\t{G}\t{o}\t{h}" for o, h in corrupt]
    # 200 prefixes spread over the whole file, with the boundaries of the header's fields.
    n = len(d)
    lens = {0, 31, 47, n - 1, sparse - 1, sparse, start, table, special, special + 31}
    lens |= {i * (n - 1) // 193 for i in range(194)}
    out += [f"prefix\t{G}\t{k}" for k in sorted(k for k in lens if k < n)]
    print("\n".join(out))


main()
