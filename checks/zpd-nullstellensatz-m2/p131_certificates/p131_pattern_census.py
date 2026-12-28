#!/usr/bin/env python3
"""Exact discovery/limitation check for the M5 common-word certificate.

This is not used by the Lean proof.  Normalize the isolated word to 0,...,9
and T to the even positions.  Enumerate four-sets with run cost seven, no odd
gaps and split-two intersection with T.  Then enumerate disjoint ordered pairs
and all possible middle subsets of their explicit seven-label run covers.
"""
from itertools import combinations

WORD = tuple(range(10))
T = frozenset((0, 2, 4, 6, 8))


def run_data(retained):
    cost = len(retained)
    odd = 0
    run = 0
    for x in WORD:
        if x in retained:
            cost += run // 2
            odd += run % 2
            run = 0
        else:
            run += 1
    cost += run // 2
    odd += run % 2
    return cost, odd


def run_cover(retained):
    selected = set(retained)
    run = []
    for x in WORD:
        if x in retained:
            selected.update(run[1::2])
            run = []
        else:
            run.append(x)
    selected.update(run[1::2])
    return frozenset(selected)


def middle_choices(root, cover):
    # cover = root union V, |root|=4, |cover|=7, |V|=5,
    # |root intersection V|=2.  Hence V consists of the three new cover
    # labels and two of the four root labels.
    extras = cover - root
    assert len(extras) == 3
    return [extras | set(pair) for pair in combinations(root, 2)]


def main():
    rows = []
    for values in combinations(WORD, 4):
        root = frozenset(values)
        if run_data(root) == (7, 0) and len(root & T) == 2:
            cover = run_cover(root)
            assert len(cover) == 7
            rows.append((root, cover))
    assert len(rows) == 35

    pairs = [(a, ua, b, ub) for a, ua in rows for b, ub in rows if a.isdisjoint(b)]
    assert len(pairs) == 102

    survivors = []
    for a, ua, b, ub in pairs:
        va_choices = middle_choices(a, ua)
        vb_choices = middle_choices(b, ub)
        assert len(va_choices) == len(vb_choices) == 6
        if all(len(b & va) in (1, 2) for va in va_choices) and all(
            len(a & vb) in (1, 2) for vb in vb_choices
        ):
            survivors.append((a, ua, b, ub))
            assert all(len(b & va) == 2 for va in va_choices)
            assert all(len(a & vb) == 2 for vb in vb_choices)
    assert len(survivors) == 78
    print("PASS: 35 one-block patterns and 102 ordered disjoint two-block patterns")
    print("PASS: cross-intersection bounds exclude 24 patterns; 78 patterns remain")
    print("PASS: on those 78 patterns every possible cross intersection has size two")
    print("The 78 survivors are an exact obstruction to a contradiction from these")
    print("run-cover and intersection conditions alone; this script is not a Lean proof.")


if __name__ == "__main__":
    main()
