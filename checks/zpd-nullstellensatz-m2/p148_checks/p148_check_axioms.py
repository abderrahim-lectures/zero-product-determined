#!/usr/bin/env python3
"""Validate P148's complete canonical #print axioms output and exact tally."""
from collections import Counter
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
s = (HERE / "p148_axioms.audit.txt").read_text()
decls = len(re.findall(r"^'Zpd\.PaperM2\.", s, re.M))
raw_sets = re.findall(r"depends on axioms:\s*\[([^]]*)\]", s, re.S)
normalized = []
for raw in raw_sets:
    names = tuple(sorted(
        "Classical.choice" if item.strip() == "choice" else item.strip()
        for item in raw.replace("\n", " ").split(",") if item.strip()))
    normalized.append(names)
axiom_free = len(re.findall(r"does not depend on any axioms", s))
errors = len(re.findall(r"error:", s))
tally = Counter(normalized)
expected = {
    ("Classical.choice", "Quot.sound", "propext"): 120,
    ("propext",): 30,
    ("Quot.sound", "propext"): 2,
}
assert decls == 160, decls
assert len(raw_sets) + axiom_free == 160, (len(raw_sets), axiom_free)
assert axiom_free == 8, axiom_free
assert dict(tally) == expected, (tally, expected)
assert all(set(names) <= {"propext", "Classical.choice", "Quot.sound"}
           for names in normalized)
assert "sorryAx" not in s
assert errors == 0, errors
print("P148 CANONICAL AXIOM AUDIT OK (160 declarations: 120 full standard, 30 [propext], 2 [propext, Quot.sound], 8 axiom-free, 0 sorryAx)")
