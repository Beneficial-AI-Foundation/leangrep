#!/usr/bin/env python3
"""Convert the regex crates' TOML test data into normalized JSON.

Reads   reference/regex-<ver>/testdata/*.toml and reference/regex-fowler-<ver>/*.toml
Writes  testdata/regex/<group>.json  (committed, so tests do not need ./reference)

Lean has no TOML parser in its standard library, so the Lean test driver reads
this JSON instead. All of the regex-test crate's defaulting and unescaping
(reference/regex-test-*/lib.rs, `RegexTests::load_slice`) is applied here, so
the Lean side only decodes plain fields. Format: see TESTING.md.

Run from anywhere:  python3 -I scripts/gen-regex-testdata.py
"""
import json
import sys
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "LEAN" / "testdata" / "regex"

# Same files, same order, as `suite()` in regex-automata/tests/lib.rs.
# (regex-lite.toml is not part of that suite.)
GROUPS = [
    "anchored", "bytes", "crazy", "crlf", "earliest", "empty", "expensive",
    "flags", "iter", "leftmost-all", "line-terminator", "misc", "multiline",
    "no-unicode", "overlapping", "regression", "set", "substring", "unicode",
    "utf8", "word-boundary", "word-boundary-special",
    "fowler/basic", "fowler/nullsubexpr", "fowler/repetition",
]
KNOWN_KEYS = {
    "name", "regex", "haystack", "bounds", "matches", "match-limit", "compiles",
    "anchored", "case-insensitive", "unescape", "unicode", "utf8",
    "line-terminator", "match-kind", "search-kind",
}
SIMPLE = {"0": 0x00, "\\": 0x5C, "r": 0x0D, "n": 0x0A, "t": 0x09}
HEX = set("0123456789abcdefABCDEF")


def unescape(s: str) -> bytes:
    """Port of bstr's `Vec::unescape_bytes` (bstr/src/escape_bytes.rs).

    Invalid or incomplete escapes unescape as themselves.
    """
    out = bytearray()
    it = iter(s)
    for ch in it:
        if ch != "\\":
            out += ch.encode()
            continue
        e = next(it, None)
        if e is None:
            out += b"\\"
        elif e in SIMPLE:
            out.append(SIMPLE[e])
        elif e != "x":
            out += b"\\" + e.encode()
        else:
            h1 = next(it, None)
            if h1 is None:
                out += b"\\x"
            elif h1 not in HEX:
                out += b"\\x" + h1.encode()
            else:
                h2 = next(it, None)
                if h2 is None:
                    out += b"\\x" + h1.encode()
                elif h2 not in HEX:
                    out += b"\\x" + h1.encode() + h2.encode()
                else:
                    out.append(int(h1 + h2, 16))
    return bytes(out)


def norm_match(m):
    """The four `matches` formats -> {"id": n, "spans": [[s, e] | null, ...]}."""
    if isinstance(m, dict):
        spans = [m["span"]] if "span" in m else m["spans"]
        ident = m["id"]
    elif m and isinstance(m[0], int):
        spans, ident = [m], 0
    else:
        spans, ident = m, 0
    spans = [s if s else None for s in spans]
    if not spans or spans[0] is None:
        raise ValueError(f"match must have a non-empty group 0: {m!r}")
    return {"id": ident, "spans": spans}


def norm_test(group: str, name: str, t: dict) -> dict:
    unknown = set(t) - KNOWN_KEYS
    if unknown:
        raise ValueError(f"{group}/{name}: unknown keys {sorted(unknown)}")
    hay = unescape(t["haystack"]) if t.get("unescape", False) else t["haystack"].encode()
    term = unescape(t["line-terminator"]) if t.get("line-terminator") else b"\n"
    if len(term) != 1:
        raise ValueError(f"{group}/{name}: line terminator must be one byte")
    # `bounds` is written either as `[start, end]` or `{ start = .., end = .. }`.
    bounds = t.get("bounds")
    if isinstance(bounds, dict):
        bounds = [bounds["start"], bounds["end"]]
    return {
        "name": f"{group}/{name}",
        "regexes": [t["regex"]] if isinstance(t["regex"], str) else t["regex"],
        "haystack": hay.hex(),
        "bounds": bounds if bounds else [0, len(hay)],
        "matches": [norm_match(m) for m in t["matches"]],
        "match_limit": t.get("match-limit"),
        "compiles": t.get("compiles", True),
        "anchored": t.get("anchored", False),
        "case_insensitive": t.get("case-insensitive", False),
        "unicode": t.get("unicode", True),
        "utf8": t.get("utf8", True),
        "line_terminator": term[0],
        "match_kind": t.get("match-kind", "leftmost-first"),
        "search_kind": t.get("search-kind", "leftmost"),
    }


def source(group: str) -> Path:
    if group.startswith("fowler/"):
        pattern, rel = "regex-fowler-*", group.split("/")[1] + ".toml"
    else:
        pattern, rel = "regex-[0-9]*", f"testdata/{group}.toml"
    dirs = sorted((ROOT / "reference").glob(pattern))
    if len(dirs) != 1:
        sys.exit(f"expected exactly one reference/{pattern}; run scripts/fetch-reference.sh")
    return dirs[0] / rel


def main() -> None:
    OUT.mkdir(parents=True, exist_ok=True)
    total = 0
    for group in GROUPS:
        with open(source(group), "rb") as f:
            tests = tomllib.load(f).get("test", [])
        out, seen, unnamed = [], set(), 1
        for t in tests:
            name = t.get("name", "")
            if not name:
                name, unnamed = str(unnamed), unnamed + 1
            if name in seen:
                raise ValueError(f"duplicate test name {group}/{name}")
            seen.add(name)
            out.append(norm_test(group, name, t))
        body = ",\n".join(json.dumps(t, ensure_ascii=False) for t in out)
        (OUT / (group.replace("/", "-") + ".json")).write_text(f"[\n{body}\n]\n", encoding="utf-8")
        total += len(out)
        print(f"{len(out):5d}  {group}")
    print(f"{total:5d}  total")


if __name__ == "__main__":
    main()
