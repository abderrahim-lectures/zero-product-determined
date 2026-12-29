#!/usr/bin/env python3
"""Validate P149's complete canonical #print axioms output and exact tally."""
from collections import Counter
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
s = (HERE / "p149_axioms.audit.txt").read_text()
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
    ("Classical.choice", "Quot.sound", "propext"): 174,
    ("propext",): 12,
    ("Quot.sound", "propext"): 1,
}
assert decls == 196, decls
assert len(raw_sets) + axiom_free == 196, (len(raw_sets), axiom_free)
assert axiom_free == 9, axiom_free
assert dict(tally) == expected, (tally, expected)
assert all(set(names) <= {"propext", "Classical.choice", "Quot.sound"}
           for names in normalized)
assert "sorryAx" not in s
assert errors == 0, errors
print("P149 CANONICAL AXIOM AUDIT OK (196 declarations: 174 full standard, 12 [propext], 1 [propext, Quot.sound], 9 axiom-free, 0 sorryAx)")
