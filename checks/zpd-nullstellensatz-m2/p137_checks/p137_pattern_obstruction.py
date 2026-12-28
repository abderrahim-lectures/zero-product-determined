#!/usr/bin/env python3
"""Abstract set/scalar obstruction for the self-dual target-four branch.

This is not a PartitionProp model and not a counterexample to the paper.  It
checks that the existing minimal-pair and general detected-set scalar rules do
not, by themselves, contradict the self-dual geometry proved in Lean.
"""
from itertools import combinations

LABELS = frozenset(range(10))
SETS = {r: [frozenset(x) for x in combinations(LABELS, r)] for r in (4, 5)}
A = frozenset({0, 1, 2, 3})
C = frozenset({0, 4, 5, 6})
R = frozenset({7, 8, 9})
BS = [R | frozenset(x) for x in combinations(sorted(C - A), 2)]
DS = [R | frozenset(x) for x in combinations(sorted(A - C), 2)]


def minimal_pair_rule(x, sx, y, sy):
    """Necessary pairwise rules for inclusion-minimal detected sets."""
    if x != y and x < y:
        return False
    if len(x) == 4 and len(y) == 4:
        if sx != sy and len(x & y) != 1:
            return False
        if (not x & y or len(x | y) <= 6) and sx != sy:
            return False
    elif (len(x), len(y)) in ((4, 5), (5, 4)):
        if sx != sy and len(x & y) != 2:
            return False
        if not x & y and sx != sy:
            return False
    elif len(x | y) <= 6 and sx != sy:
        return False
    return True


def minimal_valid(data):
    return all(
        minimal_pair_rule(x, sx, y, sy) and minimal_pair_rule(y, sy, x, sx)
        for i, (x, sx) in enumerate(data)
        for y, sy in data[i + 1 :]
    )


def detected_valid(data):
    """General balanced-overlap and detected-subset scalar propagation."""
    for x, sx in data:
        for y, sy in data:
            if len(y) == 5 and len(x) < len(x & y) + 2 and sx != sy:
                return False
            if x <= y and len(y) < 7 and sx != sy:
                return False
    return True


def main():
    counts = {4: 0, 5: 0}
    examples = {}
    for b in BS:
        for d in DS:
            if not minimal_valid([(A, 0), (C, 1), (b, 0), (d, 1)]):
                continue
            for t in SETS[5]:
                for mu in (1, 2):
                    data = [(A, 0), (C, 1), (b, 0), (d, 1), (t, mu)]
                    if not minimal_valid(data):
                        continue
                    for wc in (4, 5):
                        for w in SETS[wc]:
                            if not w <= LABELS - t:
                                continue
                            minimal = data + [(w, mu)]
                            if not minimal_valid(minimal):
                                continue
                            detected = minimal + [(LABELS - x, sx) for x, sx in minimal]
                            if not detected_valid(detected):
                                continue
                            counts[wc] += 1
                            examples.setdefault(wc, (b, d, t, mu, w))
    print("ABSTRACT SELF-DUAL PATTERNS", counts, "TOTAL", sum(counts.values()))
    for wc, example in examples.items():
        print(wc, [sorted(x) if isinstance(x, frozenset) else x for x in example])
    assert counts == {4: 1107, 5: 1512}


if __name__ == "__main__":
    main()
