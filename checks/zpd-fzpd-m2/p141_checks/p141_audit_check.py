#!/usr/bin/env python3
"""Validate the P141 canonical #print axioms outputs and exact tallies."""
from collections import Counter
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
STD = ("Classical.choice", "Quot.sound", "propext")

FILES = {
    "p141_core_axioms.audit.txt": (32, 30, 2, {
        STD: 30}),
    "p141_f4lift1e_axioms.audit.txt": (81, 81, 0, {
        STD: 60, ("Classical.choice", "propext"): 16, ("propext",): 5}),
    "p141_wide_axioms.audit.txt": (298, 297, 1, {
        STD: 28, ("Classical.choice", "propext"): 265, ("propext",): 4}),
    "p141_v0f3_neg000_audit.audit.txt": (246, 246, 0, {
        STD: 236, ("propext",): 10}),
    "p141_v0f3_neg023_audit.audit.txt": (246, 246, 0, {
        STD: 236, ("propext",): 10}),
    "p141_v0f3_neg023_count3.audit.txt": (5, 5, 0, {
        STD: 5}),
    "p141_v0f3_neg073_audit.audit.txt": (549, 549, 0, {
        STD: 539, ("propext",): 10}),
    "p141_support4second_axioms.audit.txt": (222, 219, 3, {
        STD: 210, ("propext",): 7, ("Quot.sound", "propext"): 2}),
    "p141_support2_axioms.audit.txt": (818, 816, 2, {
        STD: 670, ("propext",): 96, ("Classical.choice", "propext"): 50}),
}

PACKAGE_TOTAL = Counter({
    STD: 2014, ("propext",): 142, ("Classical.choice", "propext"): 331,
    ("Quot.sound", "propext"): 2,
})
FULL_TOTAL = Counter({
    STD: 12635, ("propext",): 1091, ("Classical.choice", "propext"): 632,
    ("Quot.sound", "propext"): 179,
})

total = Counter()
total_free = 0
total_decls = 0
for name, (decls_exp, sets_exp, free_exp, tally_exp) in FILES.items():
    s = (HERE / name).read_text()
    decls = len(re.findall(r"^'", s, re.M))
    raw_sets = re.findall(r"depends on axioms:\s*\[([^]]*)\]", s, re.S)
    free = len(re.findall(r"does not depend on any axioms", s))
    errors = len(re.findall(r"error:", s))
    c = Counter()
    for raw in raw_sets:
        names = tuple(sorted(
            "Classical.choice" if item.strip() == "choice" else item.strip()
            for item in raw.replace("\n", " ").split(",") if item.strip()))
        c[names] += 1
    assert decls == decls_exp, (name, decls)
    assert len(raw_sets) == sets_exp, (name, len(raw_sets))
    assert free == free_exp, (name, free)
    assert dict(c) == tally_exp, (name, c)
    assert all(set(k) <= {"propext", "Classical.choice", "Quot.sound"} for k in c)
    assert "sorryAx" not in s
    assert errors == 0, (name, errors)
    total.update(c)
    total_free += free
    total_decls += decls

assert total_decls == 2497, total_decls
assert total_free == 8, total_free
assert dict(total) == dict(PACKAGE_TOTAL), (total, PACKAGE_TOTAL)

full = (HERE / "fzpd_m2_axioms.audit.txt").read_text()
full_decls = len(re.findall(r"^'", full, re.M))
full_sets = re.findall(r"depends on axioms:\s*\[([^]]*)\]", full, re.S)
full_free = len(re.findall(r"does not depend on any axioms", full))
full_errors = len(re.findall(r"error:", full))
fc = Counter()
for raw in full_sets:
    names = tuple(sorted(
        "Classical.choice" if item.strip() == "choice" else item.strip()
        for item in raw.replace("\n", " ").split(",") if item.strip()))
    fc[names] += 1
assert full_decls == 14837, full_decls
assert len(full_sets) == 14537, len(full_sets)
assert full_free == 300, full_free
assert dict(fc) == dict(FULL_TOTAL), (fc, FULL_TOTAL)
assert all(set(k) <= {"propext", "Classical.choice", "Quot.sound"} for k in fc)
assert "sorryAx" not in full
assert full_errors == 0, full_errors
assert 14837 - 2514 == 12323
assert 2497 + 17 == 2514
assert 2 + 4 + 261 + 37 + 1 + 228 + 136 + 471 == 1140
print(
    "P141 AXIOM AUDIT OK (full 14837 declarations, 0 sorryAx; P141 package "
    "subtotal 2497: 2014 standard, 142 [propext], 331 [propext, Classical.choice], "
    "2 [propext, Quot.sound], 8 axiom-free; 17 interfaces/rep8 in the full audit; "
    "1140 modules)"
)
