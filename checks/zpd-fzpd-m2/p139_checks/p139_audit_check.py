#!/usr/bin/env python3
"""Validate the five P139 canonical #print axioms outputs and exact tallies."""
from collections import Counter
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
FILES = {
    "p139_mask7_axioms.audit.txt": (115, 112, 3, {
        ("Classical.choice", "Quot.sound", "propext"): 101,
        ("propext",): 8, ("Classical.choice", "propext"): 3}),
    "p139_trace_core_axioms.audit.txt": (288, 285, 3, {
        ("Classical.choice", "Quot.sound", "propext"): 110,
        ("Classical.choice", "propext"): 167, ("propext",): 8}),
    "p139_c3_axioms.audit.txt": (58, 58, 0, {
        ("Classical.choice", "Quot.sound", "propext"): 55, ("propext",): 3}),
    "p139_v0f3_neg068_axioms.audit.txt": (263, 261, 2, {
        ("Classical.choice", "Quot.sound", "propext"): 253, ("propext",): 8}),
    "p139_v0f4_pos0_axioms.audit.txt": (226, 225, 1, {
        ("Classical.choice", "Quot.sound", "propext"): 220,
        ("propext",): 4, ("Quot.sound", "propext"): 1}),
}
total = Counter()
total_free = 0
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
assert total_free == 9 and sum(total.values()) == 941
assert dict(total) == {
    ("Classical.choice", "Quot.sound", "propext"): 739,
    ("propext",): 31, ("Classical.choice", "propext"): 170,
    ("Quot.sound", "propext"): 1}
assert 12 + 14 + 19 + 61 + 192 == 298
assert 115 + 288 + 58 + 263 + 226 == 950
print("P139 AXIOM AUDIT OK (950 declarations: 739 standard, 31 [propext], "
      "170 [propext, Classical.choice], 1 [propext, Quot.sound], 9 axiom-free; "
      "0 sorryAx)")
