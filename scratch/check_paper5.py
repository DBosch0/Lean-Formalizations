"""Compare Paper V labels and mapped declarations against a fresh Lean axiom log.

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

tex = re.sub(r"(?<!\\)%.*", "", Path("../papers/paper5/paper5.tex").read_text())
env = r"\\begin\{(?:theorem|lemma|proposition|corollary)\}"
labels = re.findall(env + r"\s*(?:\[.*?\])?\s*\\label\{([^}]+)\}", tex, re.S)
require(len(labels) == len(re.findall(env, tex)), "Unlabelled statement")
index = Path("docs/statement-index.md").read_text()
rows = re.findall(r"\[`([^`]+)`\]\(https://raw\.githubusercontent\.com/DBosch0/Papers/main/paper5/paper5\.pdf#page=\d+ \"TeX line (\d+)\"\) \| "
                  r"\[`(\w+)`\]\(../(.*?)#L(\d+)\)", index)
require(Counter(labels) == Counter(row[0] for row in rows)
        and len(set(labels)) == len(labels), "Statement index differs from Paper V")
audited = {name for name, _ in reports}
checked = set()


def check(name):
    matches = {f"GaussianComparison.Cascade.{prefix}{name}" for prefix in ("", "Cav.")} & audited
    require(len(matches) == 1, f"Missing or ambiguous axiom report for {name}")
    checked.update(matches)


for label, line, name, source, number in rows:
    require(r"\label{" + label + "}" in tex.splitlines()[int(line)-1], f"Stale link for {label}")
    decl = Path(source).read_text().splitlines()[int(number)-1]
    require(re.search(r"\b(?:theorem|lemma) (?:\w+\.)*" + name + r"\b", decl),
            f"Stale declaration link for {name}")
    check(name)

# Include continuation rows and component bounds in the claim map.
mapping = Path("docs/paper5.md").read_text().split("## Claim by claim", 1)[1]
mapped = set()
for row in mapping.splitlines():
    if not row.startswith(("| `", "| |")):
        continue
    key, cell = row.split("|")[1:3]
    mapped.update(re.findall(r"`([\w:]+)`", key))
    if "hyp:" in key:
        continue
    for name in re.findall(r"`([.\w]+)`", cell.split("(", 1)[0]):
        check(name)
require(set(labels) <= mapped, f"Missing claim rows {set(labels) - mapped}")
for kind, label, declaration, source in [
    ("hypothesis", "hyp:Cjoint", "HypCjoint", "HighT"),
    ("hypothesis", "hyp:Ctype_k", "HypCtype", "Product"),
]:
    require(label in mapped and re.search(r"\\begin\{" + kind + r"\}.*\\label\{" + label + r"\}", tex),
            f"Missing {label}")
    require("def " + declaration + " " in Path(f"GaussianComparison/Cascade/{source}.lean").read_text(),
            f"Missing definition {declaration}")
require("fact:sync" in mapped and r"\label{fact:sync}" in tex, "Missing synchronisation fact")
for name in """
c11_hypotheses mixed_selector bmConvFact cubeConvFact ampSEFact
Sys.Good.finOuter state_recFin oneB_eq_repE type_limit_of_joint
FFG_ge_lip FFG_le FFG_exchange tendsto_errL
Sys.Good.F_cost lem_compact_shells_b averaged_path kernel_nonpos_iff
upper_approx lem_typemod_uniform thm_matrix_hj_slice_a thm_matrix_hj_slice_b
sum_on_support lem_finsync_prefix lem_functionals_a_in lem_functionals_b
lem_functionals_b_extension lem_functionals_c TinExt.tinQ_lip TinQL.tinQQ_dist
lem_gtype_b lem_gtype_c dgnu_tendsto_L1 typeAllB_explicit cor_statbound_explicit
near_type_limit near_type_defect ground_sequence compact_net_sequence
scale_product cor_matrix_compact_two_scaled cor_matrix_compact_c_ub_explicit
lem_nuc_red_b cor_matrix_gramshell_ub_explicit
""".split():
    check(name)
print(f"{len(labels)} results, two hypotheses and one cited fact. "
      f"{len(checked)} distinct mapped declarations. {len(reports)} clean axiom reports.")
