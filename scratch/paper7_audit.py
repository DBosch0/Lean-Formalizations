"""Check Paper VII registration and claim labels against a fresh lake lean audit log.

This checks source conventions and Lean output, not mathematical equivalence
between the paper and formal statements. Run with assertions enabled.
"""
from pathlib import Path
import re
import sys

if not __debug__:
    raise RuntimeError("Run without -O")
base = Path(__file__).resolve().parents[1]
paper = (base.parent / "papers/paper7/paper7.tex").read_text()
inventory = (base / "docs/paper7.md").read_text()
labels = re.findall(r"\\begin\{(?:theorem|lemma|proposition|corollary)\}[^\n]*?\\label\{([^}]+)", paper)
rows = re.findall(r"^\| [\dA-Z]+\.\d+ \| ([^ ]+) \|", inventory.split("## Statement inventory", 1)[1], re.M)
assert len(labels) == len(re.findall(r"\\begin\{(?:theorem|lemma|proposition|corollary)\}", paper))
assert labels == rows and len(labels) == len(set(labels)), (labels, rows)
root = (base / "GaussianComparison.lean").read_text().splitlines()
directory = base / "GaussianComparison/Attention"
files = sorted(directory.glob("Shortcut*.lean")) + [directory / "Proportional.lean"]
names = set()
for path in files:
    assert root.count("import GaussianComparison.Attention." + path.stem) == 1, path
    src = path.read_text()
    assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b", src), path
    namespaces = []
    for line in src.splitlines():
        if m := re.fullmatch(r"namespace ([\w.]+)", line):
            namespaces.append(m[1])
        elif namespaces and line == "end " + namespaces[-1]:
            namespaces.pop()
        elif m := re.match(r"\s*(?:@\[.*?\] )?(?:theorem|lemma) ([\w.']+)", line):
            name = ".".join(namespaces + [m[1]])
            assert name not in names, name
            names.add(name)
audit = (base / "scratch/Axioms.lean").read_text()
printed = re.findall(r"^#print axioms (\S+)", audit, re.M)
subset = [x for x in printed if x.startswith(("GaussianComparison.Attention.Shortcut.", "GaussianComparison.Attention.Proportional."))]
assert names == set(subset) and len(names) == len(subset), names.symmetric_difference(subset)
log = Path(sys.argv[1]).read_text()
assert "sorryAx" not in log and "error:" not in log
entries = re.findall(r"^'(.+?)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", log, re.M)
assert len(entries) == len(printed), (len(entries), len(printed))
assert names <= {n for n, _ in entries}, names - {n for n, _ in entries}
deps = {x.strip() for _, xs in entries for x in xs.split(",") if x.strip()}
assert deps <= {"propext", "Classical.choice", "Quot.sound"}, deps
print(len(labels), "labels,", len(files), "modules,", len(names), "Paper VII declarations")
print(len(entries), "project checks,", sum(not xs for _, xs in entries), "axiom-free,", sorted(deps))
