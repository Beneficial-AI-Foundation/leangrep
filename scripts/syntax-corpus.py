#!/usr/bin/env python3
"""Print the pattern corpus for `tools/oracle syntax` (PLAN.md P2.1, TESTING.md section 3).

Patterns, in this order, first occurrence kept:
  1. every regex in testdata/regex/*.json (files sorted by name);
  2. the string-literal pattern passed to a test helper (`parser(..)`, `parser_octal(..)`,
     `t(..)`, `props(..)`, ...) in the test modules of regex-syntax's src/ast/parse.rs and
     src/hir/translate.rs. Patterns the tests build with `format!` are not found;
  3. the short list EXTRA below.

Output: one line per entry, the pattern's UTF-8 bytes in hex, optionally followed by
space-separated `key=value` parser options. A plain line is run under every configuration
of the oracle; a line with options (from `parser_nest_limit` and `parser_empty_min_range`)
is run once, with those options on top of the defaults. Every pattern also has a plain line.

Usage (normally through scripts/gen-golden.sh):  python3 -I scripts/syntax-corpus.py
"""
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SYNTAX = ROOT / "reference" / "regex-syntax-0.8.11" / "src"

# Test helper -> extra parser options. Octal and ignore-whitespace are oracle configurations
# already, so those helpers need no options.
HELPERS = {
    "parse": {}, "parser": {}, "parser_octal": {}, "parser_ignore_whitespace": {},
    "parser_empty_min_range": {"empty_min_range": "true"}, "parser_nest_limit": {},
    "t": {}, "t_err": {}, "t_bytes": {}, "props": {}, "props_bytes": {},
}
CALL = re.compile(r"\b(" + "|".join(HELPERS) + r")\(\s*")
# Whole patterns for error kinds the test modules only reach through a sub-parser: the
# inputs of parse.rs's `parse_flags` and `parse_flag` tests inside `(?..)`, and a non-ASCII
# line terminator (`InvalidLineTerminator`, translate.rs `hir_dot`).
EXTRA = [(f"(?{s}", {}) for s in
         ["isU", "isUa:)", "isUi:)", "i-sU-i:)", "-)", "i-)", "iU-)", "a)", "☃)",
          "i)", "m)", "s)", "U)", "u)", "R)", "x)"]]
EXTRA += [(p, {"line_terminator": "128", "utf8": "false"}) for p in [".", "(?-u).", "(?m)^$"]]
SIMPLE = {"n": "\n", "r": "\r", "t": "\t", "\\": "\\", "0": "\0", "'": "'", '"': '"'}


def rust_string(src: str, i: int):
    """Decode the Rust string literal starting at src[i]. Returns (value, end) or None."""
    m = re.match(r'r(#*)"', src[i:])
    if m:
        close = '"' + m.group(1)
        start = i + m.end()
        end = src.index(close, start)
        return src[start:end], end + len(close)
    if src[i] != '"':
        return None
    out, j = [], i + 1
    while src[j] != '"':
        if src[j] != "\\":
            out.append(src[j])
            j += 1
            continue
        c = src[j + 1]
        if c in SIMPLE:
            out.append(SIMPLE[c])
            j += 2
        elif c == "x":
            out.append(chr(int(src[j + 2:j + 4], 16)))
            j += 4
        elif c == "u":
            close = src.index("}", j)
            out.append(chr(int(src[j + 3:close], 16)))
            j = close + 1
        elif c == "\n":  # line continuation: skip the newline and leading whitespace
            j += 2
            while src[j] in " \t\n\r":
                j += 1
        else:
            raise ValueError(f"unknown escape \\{c} at {j}")
    return "".join(out), j + 1


def test_patterns(path: Path):
    src = path.read_text()
    src = src[src.index("\nmod tests {"):]
    for m in CALL.finditer(src):
        lit = rust_string(src, m.end())
        if lit is None:
            continue
        pattern, end = lit
        opts = dict(HELPERS[m.group(1)])
        if m.group(1) == "parser_nest_limit":
            opts["nest_limit"] = re.match(r"\s*,\s*(\d+)", src[end:]).group(1)
        yield pattern, opts


def main():
    entries = []
    for f in sorted((ROOT / "testdata" / "regex").glob("*.json")):
        for t in json.loads(f.read_text()):
            entries += [(p, {}) for p in t["regexes"]]
    for f in [SYNTAX / "ast" / "parse.rs", SYNTAX / "hir" / "translate.rs"]:
        for pattern, opts in test_patterns(f):
            entries.append((pattern, {}))
            if opts:
                entries.append((pattern, opts))
    for pattern, opts in EXTRA:
        entries += [(pattern, {}), (pattern, opts)] if opts else [(pattern, {})]
    seen = set()
    for pattern, opts in entries:
        line = " ".join([pattern.encode().hex()] + [f"{k}={v}" for k, v in sorted(opts.items())])
        if line not in seen:
            seen.add(line)
            print(line)


if __name__ == "__main__":
    main()
