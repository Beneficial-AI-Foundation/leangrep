#!/usr/bin/env python3
"""Print the pattern corpus for `tools/oracle unicode-class` (PLAN.md P2.8, TESTING.md 3).

Read from regex-syntax's `unicode_tables/property_names.rs` and `property_values.rs`, not
from our converted tables, so that a conversion bug cannot hide a query. In this order:
  A. `\\p{alias}` for every property name alias;
  B. three more spellings of every canonical property name;
  C. `\\p{name=value}` for every value alias of every property with values, the property
     named by each of its aliases in turn;
  D. `\\p{Name:value}` for every canonical value, spelled in turn as each of SPELLINGS;
  E. `\\p{alias}` for every value alias of General_Category and Script (both may be named
     alone);
  F. `\\pX` for every ASCII letter X;
  G. the short list EXTRA: special names, near misses, errors.

Output: one pattern per line, UTF-8, first occurrence kept.
Usage (normally through scripts/gen-golden.sh):  python3 -I scripts/unicode-class-corpus.py
"""
import re
import sys
from pathlib import Path

TABLES = (Path(__file__).resolve().parent.parent
          / "reference" / "regex-syntax-0.8.11" / "src" / "unicode_tables")
PAIR = re.compile(r'\("([^"]*)", "([^"]*)"\)')

# Spellings the loose matching of UAX44-LM3 must accept: case, `_`, `-`, spaces, an `is`
# prefix, and non-ASCII characters (dropped by the normalizer).
SPELLINGS = [
    lambda s: s,
    lambda s: s.upper().replace("_", "-"),
    lambda s: "Is " + s.replace("_", " "),
    lambda s: s[:1] + "é" + s[1:].lower(),
]

EXTRA = [
    # Names `class` and `gencat` treat specially.
    r"\p{Any}", r"\p{any}", r"\p{ASCII}", r"\p{Assigned}", r"\p{gc=Any}", r"\p{gc=ASCII}",
    r"\p{gc=Assigned}", r"\p{Decimal_Number}", r"\p{gc=Decimal_Number}", r"\p{White_Space}",
    r"\p{wspace}", r"\p{space}",
    # General categories whose abbreviations are also property names, and `isc`.
    r"\p{cf}", r"\p{sc}", r"\p{lc}", r"\p{gc=cf}", r"\p{isc}", r"\p{is c}", r"\p{IS_C}",
    r"\p{c}", r"\p{Is Cf}", r"\p{ISO_Comment}", r"\p{Script=isc}",
    # Properties that exist but are not binary, or have no value tables here.
    r"\p{Age}", r"\p{Script}", r"\p{Script_Extensions}", r"\p{Block}", r"\p{Bidi_Class}",
    r"\p{Bidi_Class=L}", r"\p{Block=Basic_Latin}", r"\p{Line_Break=BA}", r"\p{ccc=0}",
    r"\p{Alphabetic=Yes}", r"\p{Name=A}",
    # Unknown names and values.
    r"\p{nope}", r"\p{gc=nope}", r"\p{sc=nope}", r"\p{scx=nope}", r"\p{age=nope}",
    r"\p{age=99.0}", r"\p{age=V99_0}", r"\p{gcb=nope}", r"\p{wb=nope}", r"\p{sb=nope}",
    r"\p{nope=Lu}", r"\p{}", r"\p{=}", r"\p{gc=}", r"\p{=Lu}", r"\p{ }", r"\p{é}",
    # Age is cumulative; Unassigned is a value of Age too.
    r"\p{age=1.1}", r"\p{age=V16_0}", r"\p{age=Unassigned}", r"\p{age=na}",
]


def pairs(text):
    return PAIR.findall(text)


def main():
    names = pairs((TABLES / "property_names.rs").read_text())
    values_text = (TABLES / "property_values.rs").read_text()
    # Split property_values.rs into its per-property blocks: `"Name",` then `&[ ... ]`.
    values = {}
    for m in re.finditer(r'\(\s*"([A-Za-z_]+)",\s*&\[(.*?)\],\s*\)', values_text, re.S):
        values[m.group(1)] = pairs(m.group(2))
    assert len(names) > 200 and len(values) == 7, (len(names), sorted(values))

    out, seen = [], set()

    def add(p):
        if p not in seen:
            seen.add(p)
            out.append(p)

    for alias, _ in names:                                            # A
        add(r"\p{%s}" % alias)
    canonical_names = sorted({c for _, c in names})
    for c in canonical_names:                                         # B
        for spell in SPELLINGS[1:]:
            add(r"\p{%s}" % spell(c))
    for prop, vals in values.items():                                 # C
        aliases = [a for a, c in names if c == prop] + [prop]
        for i, (alias, _) in enumerate(vals):
            add(r"\p{%s=%s}" % (aliases[i % len(aliases)], alias))
    for prop, vals in values.items():                                 # D
        for i, canon in enumerate(sorted({c for _, c in vals})):
            add(r"\p{%s:%s}" % (prop, SPELLINGS[i % len(SPELLINGS)](canon)))
    for prop in ("General_Category", "Script"):                       # E
        for alias, _ in values[prop]:
            add(r"\p{%s}" % alias)
    for x in "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz":  # F
        add(r"\p" + x)
    for p in EXTRA:                                                   # G
        add(p.replace(r"é", "é"))

    sys.stdout.buffer.write("".join(p + "\n" for p in out).encode())


main()
