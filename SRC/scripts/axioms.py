"""The axiom guard (TESTING.md section 7), outside Lean: builds PROOF and checks that every
`#print axioms` in it printed only propext, Classical.choice and Quot.sound (or no axiom at all),
and that each one printed. It was `#guard_msgs in` before each `#print axioms`; the VeriApps Lean
Comparator does not classify `#guard_msgs`, so the check reads the build's output instead.

usage: python3 -I scripts/axioms.py        exit: 0 clean, 1 otherwise
"""
import pathlib
import re
import subprocess
import sys

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
LEAN = pathlib.Path(__file__).resolve().parent.parent / "LEAN"

want = sum(len(re.findall(r"^\s*#print axioms ", p.read_text(encoding="utf-8"), re.M))
           for p in (LEAN / "PROOF").rglob("*.lean"))
build = subprocess.run(["lake", "build", "PROOF"], cwd=LEAN, capture_output=True, text=True)
out = build.stdout + build.stderr
if build.returncode != 0:
    print(out[-4000:])
    sys.exit("axioms: lake build PROOF failed")
bad = []
seen = len(re.findall(r"'[^']+' does not depend on any axioms", out))
for name, axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", out):
    seen += 1
    extra = {a.strip() for a in axioms.split(",")} - ALLOWED
    if extra:
        bad.append(f"  {name}: {', '.join(sorted(extra))}")
if bad:
    sys.exit("axioms: not only propext, Classical.choice and Quot.sound:\n" + "\n".join(bad))
if seen != want:
    sys.exit(f"axioms: {want} `#print axioms` in PROOF but {seen} printed")
print(f"axioms: ok ({seen})")
