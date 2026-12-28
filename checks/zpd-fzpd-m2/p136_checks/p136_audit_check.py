#!/usr/bin/env python3
"""Check the exact P136 axiom-audit output and the declaration-count arithmetic.

`fzpd_m2_axioms.lean` and `fzpd_m2_axioms.audit.txt` are the exact `#print axioms`
audit of the canonical `zpd-fzpd-m2` library after P136.  The expected tally is
11373 commands and 11683 output lines: 9865 with
`[propext, Classical.choice, Quot.sound]`, 918 with `[propext]`, 131 with
`[propext, Classical.choice]`, 176 with `[propext, Quot.sound]`, and 283
axiom-free, with no `sorryAx`.
"""
import collections
import pathlib
import re

HERE = pathlib.Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED = {
    ("propext", "Classical.choice", "Quot.sound"): 9865,
    ("propext",): 918,
    ("propext", "Classical.choice"): 131,
    ("propext", "Quot.sound"): 176,
    (): 283,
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
    assert len(text.splitlines()) == 11683
    assert commands == len(names) == len(set(names)) == 11373
    for key, count in EXPECTED.items():
        assert tally[key] == count, (key, tally[key], count)
    assert sum(tally.values()) == 11373
    # Package arithmetic from the P136 report: 1128 P136 declarations split as
    # 959 standard, 58 propext, 61 propext+choice, 6 propext+Quot.sound, 44 axiom-free.
    assert 25 + 14 + 47 + 10 + 146 + 54 + 46 + 76 + 433 + 277 == 1128
    assert 959 + 58 + 61 + 6 + 44 == 1128
    assert 10245 + 1128 == 11373
    print("P136 AUDIT CHECK OK: 11373 declarations, 11683 lines, no sorryAx; tally matches")


if __name__ == "__main__":
    main()
