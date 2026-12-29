"""Compare Paper III labels and mapped declarations against a fresh Lean axiom log.

Run from lean/ after lake build and lake lean scratch/Axioms.lean > /tmp/axioms.log.
This checks coverage and dependencies. It cannot check mathematical equivalence.
"""
import re
import sys
from collections import Counter
from pathlib import Path


def require(test, message):
    if not test:
        sys.exit(message)


log = Path(sys.argv[1]).read_text()
require(not re.search(r"(^error:|: error:)", log, re.M), "Lean reported errors")
reports = re.findall(
    r"^'([^\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
    log, re.M,
)
registered = re.findall(r"^#print axioms (\S+)", Path("scratch/Axioms.lean").read_text(), re.M)
require(len(reports) == len(registered), "Incomplete axiom log")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for expected, (name, axioms) in zip(registered, reports):
    require(name == expected or name.endswith("." + expected), f"Unexpected report {name} for {expected}")
    extra = {s.strip() for s in axioms.split(",") if s.strip()} - allowed
    require(not extra, f"{name} depends on {extra}")

tex = re.sub(r"(?<!\\)%.*", "", Path("../papers/paper3/paper3.tex").read_text())
env = r"\\begin\{(?:maintheorem|theorem|lemma|proposition|corollary|definition)\}"
labels = re.findall(env + r"\s*(?:\[.*?\])?\s*\\label\{([^}]+)\}", tex, re.S)
require(len(labels) == len(re.findall(env, tex)), "Unlabelled statement")
rows = [line.split("|") for line in Path("docs/paper3.md").read_text().splitlines()
        if line.startswith("| `")]
keys = [row[1].split("`")[1] for row in rows]
require(Counter(keys) == Counter(labels) and len(set(keys)) == len(labels),
        f"Check duplicate or missing labels {set(keys) ^ set(labels)}")
index = Path("docs/statement-index.md").read_text()
links = re.findall(r"\[`([^`]+)`\]\(https://raw\.githubusercontent\.com/DBosch0/Papers/main/paper3/paper3\.pdf#page=\d+ \"TeX line (\d+)\"\) \| "
                   r"([^|\n]+) \| \[Details\]\(paper3.md#L(\d+)\)", index)
require(Counter(labels) == Counter(link[0] for link in links), "Paper III index differs from manuscript")
claim_map = Path("docs/paper3.md").read_text().splitlines()
for label, line, targets, detail in links:
    require(r"\label{" + label + "}" in tex.splitlines()[int(line)-1], f"Stale manuscript link for {label}")
    row = claim_map[int(detail)-1]
    require(row.startswith("| `" + label + "`"), f"Stale claim map link for {label}")
    refs = re.findall(r"\[`([\w.]+)`\]\(\.\./([^#]+)#L(\d+)\)", targets)
    require(refs and len(refs) == targets.count("#L"), f"Missing Lean links for {label}")
    for name, source, number in refs:
        declaration = Path(source).read_text().splitlines()[int(number)-1]
        require(re.search(r"\b(?:theorem|lemma|def) (?:\w+\.)*" + re.escape(name) + r"\b", declaration),
                f"Stale Lean link for {label} ({name})")
        require(any(short.split(".")[-1] == name.split(".")[-1] for short in row.split("|")[2].split("`")[1::2]),
                f"Unmapped primary declaration for {label} ({name})")
checked = set()
for label, row in zip(keys, rows):
    names = [s for s in row[2].split("`")[1::2] if re.fullmatch(r"[\w.]+", s)]
    proofs = []
    for short in names:
        if label == "def:c" and short in {"wta", "cta"}:
            continue
        hits = {name for name, _ in reports if name.startswith(("GaussianComparison.Limit.", "GaussianComparison.Cascade."))
                and name.endswith("." + short)}
        require(len(hits) == 1, f"{label} needs a unique audited declaration for {short}, found {hits}")
        proofs.extend(hits)
    require(proofs, f"No proof mapped for {label}")
    checked.update(proofs)
    print(label, *proofs)
# The two prose arguments have no numbered environments. Check their
# conclusions explicitly, and require reports for all public supporting lemmas.
supplement = set()
for module in "Trunc Limit Value Pressure Row Spin Saddle Exist".split():
    source = Path(f"GaussianComparison/Limit/Perc{module}.lean").read_text()
    supplement.update("GaussianComparison.Limit.Perc." + name for name in
                      re.findall(r"^(?:theorem|lemma) (\S+)", source, re.M))
for short in ("truncation", "tail_zero", "soft_error", "ground_limit", "value_limit",
              "bounded_to_value", "row_convex", "existsUnique_saddle", "Saddle.unique",
              "Saddle.minimum", "Saddle.value", "Saddle.threshold"):
    require("GaussianComparison.Limit.Perc." + short in supplement, f"Missing perceptron proof {short}")
missing = supplement - {name for name, _ in reports}
require(not missing, f"Unaudited perceptron proofs {missing}")
print(f"{len(labels)} labels, {len(checked)} mapped declarations, "
      f"{len(supplement)} supplementary perceptron proofs, {len(reports)} axiom reports")
