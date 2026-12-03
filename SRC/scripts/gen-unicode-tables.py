#!/usr/bin/env python3
"""Convert regex-syntax's Unicode tables into text files that Lean embeds (D-007).

Reads   reference/regex-syntax-<ver>/src/unicode_tables/<module>.rs
Writes  Leangrep/RegexSyntax/UnicodeTables/<module>.txt and manifest.txt (committed)

Formats (one record per line, fields separated by one space, code points in upper-case hex):
- Range modules (`age`, `general_category`, ...): a line `@NAME` starts the table that the
  module's `BY_NAME` lists under NAME, in `BY_NAME` order; each following line is one range,
  `START END`. `perl_word` has no `BY_NAME`; its one table is `@PERL_WORD`.
- `case_folding_simple.txt`: `KEY V1 V2 ...`, the key and its equivalence class.
- `property_names.txt`: `ALIAS CANONICAL`.
- `property_values.txt`: `@PROPERTY` starts a property; then `ALIAS CANONICAL` lines.
- `manifest.txt`: `MODULE NAME COUNT` for every table written, COUNT being its entries.

Not converted: `perl_decimal` and `perl_space`, which Rust does not compile under its default
features (`general_category` and `property_bool` hold the same tables).

`UnicodeTables.lean` embeds the files with `include_str` and decodes each module on first use.

Run from anywhere:  python3 -I scripts/gen-unicode-tables.py
"""
import hashlib
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "reference" / "regex-syntax-0.8.11" / "src" / "unicode_tables"
OUT = ROOT / "LEAN" / "CODE" / "Leangrep" / "RegexSyntax" / "UnicodeTables"

RANGE_MODULES = ["age", "general_category", "grapheme_cluster_break", "perl_word",
                 "property_bool", "script", "script_extension", "sentence_break", "word_break"]

ESCAPES = {"\\\\": "\\", "\\'": "'", '\\"': '"', "\\0": "\0", "\\t": "\t",
           "\\n": "\n", "\\r": "\r"}
CHAR = r"'((?:\\u\{[0-9a-fA-F]+\}|\\.|[^'\\])+)'"
RANGE = re.compile(r"\(\s*" + CHAR + r"\s*,\s*" + CHAR + r"\s*\)")
STR = r'"([^"\\]*)"'
PAIR = re.compile(r"\(\s*" + STR + r"\s*,\s*" + STR + r"\s*\)")


def char(lit):
    """The code point of a Rust char literal's contents."""
    if lit.startswith("\\u{"):
        return int(lit[3:-1], 16)
    s = ESCAPES.get(lit, lit)
    if len(s) != 1:
        raise SystemExit(f"bad char literal {lit!r}")
    return ord(s)


def body(text, name, typ):
    """The text between `&[` and the closing `];` of `pub const NAME: TYPE`. (`];` cannot
    occur inside a char or string literal of these tables.)"""
    m = re.search(rf"pub const {name}: {re.escape(typ)}\s*=\s*&\[(.*?)\];", text, re.S)
    if not m:
        raise SystemExit(f"table {name} not found")
    return m.group(1)


def parse_all(regex, b, what):
    """Every match of `regex` in `b`, checking that nothing but separators is left over."""
    rest = regex.sub("", b)
    if not re.fullmatch(r"[\s,]*", rest):
        raise SystemExit(f"{what}: unparsed text {rest.strip()[:60]!r}")
    return regex.findall(b)


def ranges(text, name):
    b = body(text, name, "&'static [(char, char)]")
    return [(char(a), char(e)) for a, e in parse_all(RANGE, b, name)]


def pairs(b, what):
    ps = parse_all(PAIR, b, what)
    for p in ps:
        for s in p:
            if not s or " " in s or s.startswith("@"):
                raise SystemExit(f"{what}: {s!r} cannot be written as a field")
    return ps


def write(name, lines, manifest):
    (OUT / f"{name}.txt").write_text("".join(line + "\n" for line in lines))
    print(f"{name}.txt: {sum(c for m, _, c in manifest if m == name)} entries"
          f" in {sum(1 for m, _, _ in manifest if m == name)} tables")


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    for old in OUT.glob("*.txt"):
        old.unlink()
    manifest = []

    for module in RANGE_MODULES:
        text = (SRC / f"{module}.rs").read_text(encoding="utf-8")
        if module == "perl_word":
            by_name = [("PERL_WORD", "PERL_WORD")]
        else:
            b = body(text, "BY_NAME", "&'static [(&'static str, &'static [(char, char)])]")
            by_name = parse_all(re.compile(r'\(\s*"([^"]+)"\s*,\s*([A-Z0-9_]+)\s*\)'), b,
                                f"{module} BY_NAME")
        if [n for n, _ in by_name] != sorted(n for n, _ in by_name):
            raise SystemExit(f"{module}: BY_NAME is not sorted")
        lines = []
        for name, const in by_name:
            rs = ranges(text, const)
            lines.append(f"@{name}")
            lines += [f"{a:X} {e:X}" for a, e in rs]
            manifest.append((module, name, len(rs)))
        write(module, lines, manifest)

    text = (SRC / "case_folding_simple.rs").read_text(encoding="utf-8")
    b = body(text, "CASE_FOLDING_SIMPLE", "&'static [(char, &'static [char])]")
    entry = re.compile(r"\(\s*" + CHAR + r"\s*,\s*&\[([^\]]+)\]\s*\)")
    entries = [(char(k), [char(v) for v in re.findall(CHAR, vs)])
               for k, vs in parse_all(entry, b, "CASE_FOLDING_SIMPLE")]
    manifest.append(("case_folding_simple", "CASE_FOLDING_SIMPLE", len(entries)))
    write("case_folding_simple",
          [" ".join(f"{c:X}" for c in [k] + vs) for k, vs in entries], manifest)

    text = (SRC / "property_names.rs").read_text(encoding="utf-8")
    ps = pairs(body(text, "PROPERTY_NAMES", "&'static [(&'static str, &'static str)]"),
               "PROPERTY_NAMES")
    manifest.append(("property_names", "PROPERTY_NAMES", len(ps)))
    write("property_names", [f"{a} {c}" for a, c in ps], manifest)

    text = (SRC / "property_values.rs").read_text(encoding="utf-8")
    b = body(text, "PROPERTY_VALUES",
             "&'static [(\n    &'static str,\n    &'static [(&'static str, &'static str)],\n)]")
    props = parse_all(re.compile(r'\(\s*"([^"]+)",\s*&\[(.*?)\],\s*\)', re.S), b,
                      "PROPERTY_VALUES")
    lines = []
    for prop, b in props:
        ps = pairs(b, prop)
        lines.append(f"@{prop}")
        lines += [f"{a} {c}" for a, c in ps]
        manifest.append(("property_values", prop, len(ps)))
    write("property_values", lines, manifest)

    (OUT / "manifest.txt").write_text("".join(f"{m} {n} {c}\n" for m, n, c in manifest))
    print(f"manifest.txt: {len(manifest)} tables")

    # Lake does not track `include_str` files, only the module's own text: stamp a hash of
    # the tables into it so that changed tables rebuild it.
    digest = hashlib.sha256(b"".join(f.read_bytes() for f in sorted(OUT.glob("*.txt"))))
    module = ROOT / "LEAN" / "CODE" / "Leangrep" / "RegexSyntax" / "UnicodeTables.lean"
    text, n = re.subn(r"(?m)^-- tables sha256: .*$", f"-- tables sha256: {digest.hexdigest()}",
                      module.read_text(encoding="utf-8"))
    if n != 1:
        raise SystemExit(f"{module}: no '-- tables sha256:' line")
    module.write_text(text, encoding="utf-8")


main()
