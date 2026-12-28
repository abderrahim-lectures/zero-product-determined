#!/usr/bin/env python3
"""Independent exact certificate for TargetFourCommonCoverObstruction.lean.

This is an abstract word-pattern obstruction only. It does not construct a
PartitionProp pair or a counterexample to the multilinear Nullstellensatz.
"""
from itertools import combinations

LABELS = frozenset(range(10))
A = frozenset((0, 1, 2, 3))
C = frozenset((0, 4, 5, 6))
B = frozenset((4, 5, 7, 8, 9))
D = frozenset((1, 2, 7, 8, 9))
SIGMA_B = (0, 5, 6, 4, 2, 7, 3, 8, 1, 9)
SIGMA_D = (6, 9, 4, 8, 0, 1, 3, 2, 5, 7)
INV_B = (0, 8, 4, 6, 3, 1, 2, 5, 7, 9)
INV_D = (4, 5, 7, 6, 2, 8, 0, 9, 3, 1)


def gaps(word, retained):
    positions = [i for i, x in enumerate(word) if x in retained]
    return ([positions[0]]
            + [positions[i + 1] - positions[i] - 1
               for i in range(len(positions) - 1)]
            + [9 - positions[-1]])


def run_cover_bound(word, retained):
    # Every retained label costs one; each outside run contributes floor(g/2).
    return len(retained) + sum(g // 2 for g in gaps(word, retained))


def odd_gap_count(word, retained):
    return sum(g % 2 for g in gaps(word, retained))


def position_cover(word, labels):
    return all(word[i] in labels or word[i + 1] in labels for i in range(9))


def path_edges(word):
    return {frozenset((word[i], word[i + 1])) for i in range(9)}


def main():
    for word, inverse in ((SIGMA_B, INV_B), (SIGMA_D, INV_D)):
        assert len(set(word)) == 10 and set(word) == LABELS
        assert all(word[inverse[x]] == x for x in LABELS)
        assert all(inverse[word[i]] == i for i in range(10))

    R = LABELS - (A | C)
    assert (len(A), len(B), len(C), len(D)) == (4, 5, 4, 5)
    assert len(A & C) == 1
    assert B <= LABELS - A and D <= LABELS - C
    assert B & D == R and len(R) == 3

    assert position_cover(SIGMA_B, B)
    assert position_cover(SIGMA_B, LABELS - B)
    assert position_cover(SIGMA_D, D)
    assert position_cover(SIGMA_D, LABELS - D)

    expected = (
        (SIGMA_B, C, 7, 0),
        (SIGMA_B, D, 7, 1),
        (SIGMA_D, A, 7, 0),
        (SIGMA_D, B, 7, 1),
    )
    for word, retained, bound, odd in expected:
        actual = (run_cover_bound(word, retained), odd_gap_count(word, retained))
        assert actual == (bound, odd), (word, retained, actual)
        print(f"word={word} set={sorted(retained)} gaps={gaps(word, retained)} "
              f"runCoverBound={actual[0]} oddGapCount={actual[1]}")

    edges = path_edges(SIGMA_B) | path_edges(SIGMA_D)
    independent_four = []
    for quad in combinations(sorted(LABELS), 4):
        q = frozenset(quad)
        if all(not edge <= q for edge in edges):
            independent_four.append(quad)
    assert independent_four == []

    checked = 0
    for mask in range(1 << 10):
        if mask.bit_count() >= 7:
            continue
        checked += 1
        U = frozenset(x for x in LABELS if mask & (1 << x))
        assert not (position_cover(SIGMA_B, U) and position_cover(SIGMA_D, U)), U
    assert checked == 848

    print(f"union path edges={len(edges)}; independent four-sets=0")
    print(f"common allowed position covers=0 (checked {checked} subsets of cardinal < 7)")
    print("geometry, inverse permutations, parity covers, and all run/odd-gap identities: PASS")


if __name__ == "__main__":
    main()
