#!/usr/bin/env python3
"""Independently validate P154's complete canonical #print axioms output."""
from collections import Counter
from pathlib import Path
import csv
import json
import re

HERE = Path(__file__).resolve().parent
manifest = json.loads((HERE / "p154_axioms.expected.json").read_text())
names = manifest["declarations"]
with (HERE / "p154_modules.tsv").open(newline="") as handle:
    expected_count = sum(int(row["declarations"])
                         for row in csv.DictReader(handle, delimiter="\t"))
s = (HERE / "p154_axioms.audit.txt").read_text()
assert "sorryAx" not in s
assert "error:" not in s, s
allowed = {"propext", "Classical.choice", "Quot.sound"}
display_order = ("propext", "Classical.choice", "Quot.sound")
tally = Counter()
for name in names:
    pattern = re.compile(
        rf"'{re.escape(name)}'(?: depends on axioms:\s*\[([^]]*)\]|"
        r"( does not depend on any axioms))", re.S)
    matches = pattern.findall(s)
    assert len(matches) == 1, (name, len(matches))
    raw, axiom_free = matches[0]
    if axiom_free:
        axioms = ()
    else:
        found = {
            "Classical.choice" if item.strip() == "choice" else item.strip()
            for item in raw.replace("\n", " ").split(",") if item.strip()
        }
        assert found <= allowed, (name, found)
        axioms = tuple(item for item in display_order if item in found)
    tally[axioms] += 1
assert len(names) == expected_count and len(names) == len(set(names))
assert sum(tally.values()) == len(names)
reports = len(re.findall(r"depends on axioms:", s)) + len(
    re.findall(r"does not depend on any axioms", s))
assert reports == len(names), (reports, len(names))
expected = {
    ("propext", "Classical.choice", "Quot.sound"): 120,
    ("Quot.sound",): 1,
}
assert dict(tally) == expected, (tally, expected)
print(f"P154 CANONICAL AXIOM AUDIT OK ({len(names)} declarations, 0 sorryAx, 0 Lean errors)")
for axioms, count in sorted(tally.items(), key=lambda item: (-item[1], item[0])):
    label = ", ".join(axioms) if axioms else "axiom-free"
    print(f"{count}: [{label}]")
