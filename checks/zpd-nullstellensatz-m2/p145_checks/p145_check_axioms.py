#!/usr/bin/env python3
"""Validate P145's complete canonical #print axioms output and exact tally."""
from collections import Counter
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
s = (HERE / "p145_axioms.audit.txt").read_text()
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
    ("Classical.choice", "Quot.sound", "propext"): 47,
    ("Quot.sound", "propext"): 2,
}
assert decls == 49, decls
assert len(raw_sets) == 49, len(raw_sets)
assert axiom_free == 0, axiom_free
assert dict(tally) == expected, (tally, expected)
assert all(set(names) <= {"propext", "Classical.choice", "Quot.sound"}
           for names in normalized)
assert "sorryAx" not in s
assert errors == 0, errors
print("P145 CANONICAL AXIOM AUDIT OK (49 declarations: 47 full standard, 2 [propext, Quot.sound], 0 axiom-free, 0 sorryAx)")
