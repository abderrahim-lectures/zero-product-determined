#!/usr/bin/env python3
"""Check the exact P133 axiom-audit output and the declaration-count arithmetic.

`fzpd_m2_axioms.lean` and `fzpd_m2_axioms.audit.txt` are the exact `#print axioms`
audit of the canonical `zpd-fzpd-m2` library after P133.  The expected tally is
10245 commands and 10497 output lines: 8906 with
`[propext, Classical.choice, Quot.sound]`, 860 with `[propext]`, 70 with
`[propext, Classical.choice]`, 170 with `[propext, Quot.sound]`, and 239
axiom-free, with no `sorryAx`.
"""
import collections
import pathlib
import re

HERE = pathlib.Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED = {
    ("propext", "Classical.choice", "Quot.sound"): 8906,
    ("propext",): 860,
    ("propext", "Classical.choice"): 70,
    ("propext", "Quot.sound"): 170,
    (): 239,
}


def main():
    source = (HERE / "fzpd_m2_axioms.lean").read_text()
    text = (HERE / "fzpd_m2_axioms.audit.txt").read_text()
    commands = len(re.findall(r"^#print axioms\s+\S+", source, re.M))
    tally = collections.Counter()
    names = []
    for match in re.finditer(r"'(.+?)' depends on axioms: \[([^\]]*)\]", text, re.S):
        names.append(match.group(1))
        axioms = tuple(p.strip() for p in match.group(2).split(",") if p.strip())
        assert not (set(axioms) - ALLOWED), f"unexpected axioms on {match.group(1)}"
        tally[axioms] += 1
    no_axioms = re.findall(r"'(.+?)' does not depend on any axioms", text)
    names.extend(no_axioms)
    tally[()] = len(no_axioms)
    assert "sorryAx" not in text
    assert len(text.splitlines()) == 10497
    assert commands == len(names) == len(set(names)) == 10245
    for key, count in EXPECTED.items():
        assert tally[key] == count, (key, tally[key], count)
    assert sum(tally.values()) == 10245
    # Package arithmetic from the P133 report.
    assert 9 + 27 + 13 + 36 + 35 == 120  # P130
    assert 9 + 6 + 47 + 22 == 84  # P132
    assert 22 + 23 + 26 + 48 + 57 + 6 == 182  # P133
    assert 9859 + 120 + 84 == 10063 and 10063 + 182 == 10245
    print("P133 AUDIT CHECK OK: 10245 declarations, 10497 lines, no sorryAx; tally matches")


if __name__ == "__main__":
    main()
