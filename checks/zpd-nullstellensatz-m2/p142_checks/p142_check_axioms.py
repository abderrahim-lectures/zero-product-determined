#!/usr/bin/env python3
"""Validate P142's complete canonical #print axioms output and exact tally."""
from collections import Counter
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
s = (HERE / "p142_axioms.audit.txt").read_text()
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
    ("Classical.choice", "Quot.sound", "propext"): 185,
    ("Quot.sound", "propext"): 15,
    ("propext",): 2,
}
assert decls == 213, decls
assert len(raw_sets) == 202, len(raw_sets)
assert axiom_free == 11, axiom_free
assert dict(tally) == expected, (tally, expected)
assert all(set(names) <= {"propext", "Classical.choice", "Quot.sound"}
           for names in normalized)
assert "sorryAx" not in s
assert errors == 0, errors
assert 13 + 14 + 17 + 38 + 17 + 42 + 56 + 16 == 213
print(
    "P142 CANONICAL AXIOM AUDIT OK (213 declarations: "
    "185 full standard, 15 [propext, Quot.sound], 2 [propext], "
    "11 axiom-free, 0 sorryAx)"
)
