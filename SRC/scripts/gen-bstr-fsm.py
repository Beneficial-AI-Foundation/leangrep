#!/usr/bin/env python3
"""Write bstr's forward grapheme DFA as hex text for `include_str` (PLAN.md P15.5, D-007).

Reads `reference/bstr-1.13.0/src/unicode/fsm/grapheme_break_fwd.littleendian.dfa` and writes
`Leangrep/Bstr/Unicode/Fsm/grapheme_break_fwd.littleendian.hex` (64 bytes per line, lower
case). Lake does not track `include_str` files, so the file's sha256 is stamped into
`GraphemeBreakFwd.lean`, whose text then changes with the data.

Usage:  python3 -I scripts/gen-bstr-fsm.py   (only when the reference changes)
"""
import hashlib
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "reference" / "bstr-1.13.0" / "src" / "unicode" / "fsm" / "grapheme_break_fwd.littleendian.dfa"
DIR = ROOT / "LEAN" / "CODE" / "Leangrep" / "Bstr" / "Unicode" / "Fsm"
OUT = DIR / "grapheme_break_fwd.littleendian.hex"
MODULE = DIR / "GraphemeBreakFwd.lean"


def main():
    data = SRC.read_bytes()
    text = "".join(data[i:i + 64].hex() + "\n" for i in range(0, len(data), 64))
    OUT.write_text(text, encoding="ascii")
    digest = hashlib.sha256(text.encode()).hexdigest()
    module, n = re.subn(r"(?m)^-- hex sha256: .*$", f"-- hex sha256: {digest}",
                        MODULE.read_text(encoding="utf-8"))
    if n != 1:
        raise SystemExit(f"{MODULE}: no '-- hex sha256:' line")
    MODULE.write_text(module, encoding="utf-8")
    print(f"{OUT.relative_to(ROOT)}: {len(data)} bytes")


main()
