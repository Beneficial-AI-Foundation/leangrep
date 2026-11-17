#!/usr/bin/env python3
"""Convert regex-syntax's Unicode tables into text files that Lean embeds (D-007).

Reads   reference/regex-syntax-<ver>/src/unicode_tables/<file>.rs
Writes  Leangrep/RegexSyntax/UnicodeTables/<file>_<const>.txt  (lower case, committed)

Each output line is one range of the Rust `&[(char, char)]` table: start and end
as upper-case hex code points separated by a space. `UnicodeTables.lean` embeds
the files with `include_str` and decodes them.

So far only the tables the AST parser needs (Rust's `char::is_alphabetic`,
`is_numeric` and `is_whitespace`); P2.7 adds the rest and a manifest.

Run from anywhere:  python3 -I scripts/gen-unicode-tables.py
"""
import hashlib
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "reference" / "regex-syntax-0.8.11" / "src" / "unicode_tables"
OUT = ROOT / "Leangrep" / "RegexSyntax" / "UnicodeTables"

# (Rust file without .rs, constant name)
TABLES = [
    ("property_bool", "ALPHABETIC"),
    ("property_bool", "WHITE_SPACE"),
    ("general_category", "NUMBER"),
]

ESCAPES = {"\\\\": "\\", "\\'": "'", '\\"': '"', "\\0": "\0", "\\t": "\t",
           "\\n": "\n", "\\r": "\r"}
CHAR = r"'((?:\\u\{[0-9a-fA-F]+\}|\\.|[^'\\])+)'"
ENTRY = re.compile(r"\(\s*" + CHAR + r"\s*,\s*" + CHAR + r"\s*\)")


def char(lit):
    """The code point of a Rust char literal's contents."""
    if lit.startswith("\\u{"):
        return int(lit[3:-1], 16)
    s = ESCAPES.get(lit, lit)
    if len(s) != 1:
        raise SystemExit(f"bad char literal {lit!r}")
    return ord(s)


def table(text, name):
    m = re.search(rf"pub const {name}: &'static \[\(char, char\)\] = &\[(.*?)\];", text, re.S)
    if not m:
        raise SystemExit(f"table {name} not found")
    return [(char(a), char(b)) for a, b in ENTRY.findall(m.group(1))]


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    for file, name in TABLES:
        ranges = table((SRC / f"{file}.rs").read_text(encoding="utf-8"), name)
        out = OUT / f"{file}_{name.lower()}.txt"
        out.write_text("".join(f"{a:X} {b:X}\n" for a, b in ranges))
        print(f"{out.relative_to(ROOT)}: {len(ranges)} ranges")
    # Lake does not track `include_str` files, only the module's own text: stamp a hash of
    # the tables into it so that changed tables rebuild it.
    digest = hashlib.sha256(b"".join(f.read_bytes() for f in sorted(OUT.glob("*.txt"))))
    module = ROOT / "Leangrep" / "RegexSyntax" / "UnicodeTables.lean"
    text, n = re.subn(r"(?m)^-- tables sha256: .*$", f"-- tables sha256: {digest.hexdigest()}",
                      module.read_text(encoding="utf-8"))
    if n != 1:
        raise SystemExit(f"{module}: no '-- tables sha256:' line")
    module.write_text(text, encoding="utf-8")


main()
