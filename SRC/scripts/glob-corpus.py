#!/usr/bin/env python3
"""Corpus for `tools/oracle glob` (TESTING.md section 3, PLAN.md P7.2).

Writes `path<TAB><hex>` lines (the paths every glob is matched against), then
`glob<TAB><hex>` lines. The globs are every glob of the `matches!` and `nmatches!` cases of
globset's `glob.rs`, then every gitignore line in ripgrep's tests: the `ignored!` and
`not_ignored!` cases of `ignore/src/gitignore.rs`, the ignore files `ignore/src/dir.rs` and
`tests/*.rs` write, and the `.gitignore` files of `ignore/tests/`. Comments and blank lines
are dropped; duplicates keep their first place. Run with `python3 -I`; needs ./reference.
"""
import glob as pyglob
import re
import sys

REF = "reference/ripgrep/crates"
TESTS = "reference/ripgrep/tests"

# A Rust string literal: raw (`r"..."`, `r#"..."#`) or ordinary.
LIT = r'(?:r(#*)"(.*?)"\1|"((?:[^"\\]|\\.)*)")'
ESC = {"n": "\n", "t": "\t", "r": "\r", "0": "\0", "\\": "\\", '"': '"', "'": "'"}


def unescape(m, g=1):
    """The value of the literal whose `LIT` groups start at group `g` of `m`."""
    if m.group(g + 1) is not None:
        return m.group(g + 1)
    s, out, i = m.group(g + 2), [], 0
    while i < len(s):
        if s[i] != "\\":
            out.append(s[i]); i += 1; continue
        c = s[i + 1]
        if c in ESC:
            out.append(ESC[c]); i += 2
        elif c == "x":
            out.append(chr(int(s[i + 2:i + 4], 16))); i += 4
        elif c == "u":
            j = s.index("}", i)
            out.append(chr(int(s[i + 3:j], 16))); i = j + 1
        elif c == "\n":  # line continuation
            i += 2
            while i < len(s) and s[i] in " \t\n": i += 1
        else:
            raise ValueError(f"unknown escape \\{c}")
    return "".join(out)


def literals_after(text, call, arg):
    """The `arg`-th (0-based) string-literal argument of every `call(` in `text`."""
    out = []
    for m in re.finditer(re.escape(call) + r"\(", text):
        lits = list(re.finditer(LIT, text[m.end():m.end() + 2000], re.S))
        # Only literals before the call's closing `);`.
        end = text.find(");", m.end())
        lits = [l for l in lits if m.end() + l.start() < end]
        if len(lits) > arg:
            out.append(unescape(lits[arg]))
    return out


def gitignore_lines():
    contents = []
    gi = open(f"{REF}/ignore/src/gitignore.rs").read()
    contents += literals_after(gi, "ignored!", 0)  # after ROOT, the first literal is the glob
    contents += literals_after(gi, "not_ignored!", 0)
    dirrs = open(f"{REF}/ignore/src/dir.rs").read()
    contents += literals_after(dirrs, "wfile", 0)
    for f in sorted(pyglob.glob(f"{TESTS}/*.rs")):
        text = open(f).read()
        for m in re.finditer(r'\.create\(\s*' + LIT + r'\s*,\s*' + LIT, text, re.S):
            name = unescape(m, 1)
            if "ignore" in name or "exclude" in name:
                contents.append(unescape(m, 4))
    for f in sorted(pyglob.glob(f"{REF}/ignore/tests/*.gitignore")):
        contents.append(open(f, encoding="utf-8-sig").read())
    lines = []
    for c in contents:
        for line in c.splitlines():
            if line.strip() and not line.startswith("#"):
                lines.append(line)
    return lines


# Paths: those of glob.rs's cases, then ones that exercise separators, hidden files, case,
# extensions, backslashes and non-ASCII names.
EXTRA_PATHS = [
    "", "/", "a", "A", "a/b", "a/b/c", "foo", "foo/", "foo/bar", "foo/bar/baz", "bar/foo",
    "src/main.rs", "src/lib.rs", "src/a/b/c.rs", "SRC/MAIN.RS", "Cargo.lock", "cat-file.c",
    "mozilla-sha1/sha1.c", "months", "a/months", ".gitignore", ".git/config", ".hidden/x",
    "x/.hidden", "dir/", "dir/sub/", "/abs/path/file.txt", "a\\b", "foo.txt", "foo.TXT",
    "foo.tar.gz", "..", "a/..", "./foo", "sherlock", "sub/sherlock", "file.rs.bak",
    "ÄÖÜ/ü.txt", "☃/x", "x☃y", "test", "tests/test.rs", "target/debug/x", "node_modules/a/b",
    "{a,b}", "[ab]", "a*b", "a?b", "!x", "#x", " x", "x ", "x\\ ", "ab/c/def", "c/main.rs",
    "C/main.c", "a\nb", "x\n.rs",
]


def main():
    text = open(f"{REF}/globset/src/glob.rs").read()
    globs, paths = [], []
    for m in re.finditer(r"^\s*n?matches!\(\s*\w+,\s*" + LIT + r"\s*,\s*" + LIT, text,
                         re.M | re.S):
        globs.append(unescape(m, 1))
        paths.append(unescape(m, 4))
    globs += gitignore_lines()
    paths += EXTRA_PATHS
    out = sys.stdout
    for kind, items in (("path", paths), ("glob", globs)):
        seen = set()
        for s in items:
            if s in seen:
                continue
            seen.add(s)
            out.write(f"{kind}\t{s.encode().hex()}\n")


if __name__ == "__main__":
    main()
