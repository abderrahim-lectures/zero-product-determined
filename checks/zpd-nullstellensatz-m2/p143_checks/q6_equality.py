#!/usr/bin/env python3
"""Exact finite arithmetic certificates for the P143 q=6 decomposition."""
from itertools import combinations

labels = range(12)
four_sets = [frozenset(c) for c in combinations(labels, 4)]
pairs = 0
meeting = 0
for i, a in enumerate(four_sets):
    for b in four_sets[i:]:
        pairs += 1
        if a & b:
            meeting += 1
            assert len(a | b) <= 7
            assert len(a | b) < 6 + 2
        elif len(a | b) < 6 + 2:
            raise AssertionError("a disjoint four-set pair was incorrectly allowed")
        # The union identity used by the Lean proof is exact on every pair.
        assert len(a | b) + len(a & b) == len(a) + len(b) == 8

# The boundary itself is genuinely different: two disjoint four-sets and each
# of their eight-label complements do not satisfy the allowed <8 cardinality.
a = frozenset(range(4))
b = frozenset(range(4, 8))
assert not a & b
assert len(a | b) == 8
assert len(labels) - len(a) == 8
assert len(labels) - len(b) == 8
assert not len(labels) - len(a) < 8

# Every non-four minimal candidate has an allowed complement, the fact used by
# `scalar_eq_of_disjoint_minimal_four_of_nonfour`.
nonfour = 0
for card in range(4, 7):
    for s in combinations(labels, card):
        if card != 4:
            nonfour += 1
            assert 12 - card < 8

# Three ratio fibers and a sixteen-word residual give exactly the reported
# lower bound N >= 24 in the non-proportional range N >= 17.
for n in range(17, 129):
    assert (n <= 3 * (n - 16)) == (24 <= n), n

print(
    "P143 Q6 EQUALITY ARITHMETIC OK "
    f"fourSets={len(four_sets)} pairsWithRepetition={pairs} "
    f"meetingPairs={meeting} nonfourComplementCases={nonfour} "
    "threeFiberSupportThreshold=24"
)
