#!/usr/bin/env python3
"""Exact boundary for same-target-set competitor iteration.

For matching edges (0,3,6,8), C={0,3,6,8}, and the displayed residual word,
an unrestricted low-run separator orientation exists.  No orientation has any
successful independent four-set contained in C's complement.  Thus the six-set
isolating cover need not contain C, and a competitor need not again be covered
by C.  This is a geometric obstruction only, not a PartitionProp model.
"""
from itertools import combinations

EDGES = (0, 3, 6, 8)
C = frozenset(EDGES)
TAU = (0, 1, 2, 3, 4, 5, 6, 7, 9, 8)
LABELS = frozenset(range(10))
QUADS = list(combinations(range(10), 4))


def oriented(bits):
    w = list(range(10))
    for k, i in enumerate(EDGES):
        if bits & (1 << k):
            w[i], w[i + 1] = w[i + 1], w[i]
    return tuple(w)


def gaps(word, retained):
    pos = {x: i for i, x in enumerate(word)}
    p = sorted(pos[x] for x in retained)
    return (p[0], p[1] - p[0] - 1, p[2] - p[1] - 1,
            p[3] - p[2] - 1, 9 - p[3])


def run_bound(word, retained):
    return len(retained) + sum(g // 2 for g in gaps(word, retained))


def independent(word, q):
    q = frozenset(q)
    return all(not frozenset((a, b)) <= q for a, b in zip(word, word[1:]))


def successful_quads(word):
    return [q for q in QUADS if independent(word, q) and independent(TAU, q)]


def main():
    assert run_bound(TAU, C) == 7
    assert all(g % 2 == 0 for g in gaps(TAU, C))
    unrestricted = []
    rows = []
    for bits in range(16):
        w = oriented(bits)
        quads = successful_quads(w)
        complement_quads = [q for q in quads if not C.intersection(q)]
        bound = run_bound(w, C)
        low = bound < 7
        assert not complement_quads, (bits, w, complement_quads)
        if low and quads:
            unrestricted.append((bits, w, quads))
        rows.append((bits, bound, len(quads), len(complement_quads)))
    assert unrestricted
    print("matching=", EDGES, "C=", sorted(C), "tau=", TAU)
    print("C gaps in tau=", gaps(TAU, C), "runCoverBound=7")
    print("bits, oriented run bound, successful Q count, Q subset C^c count:")
    for row in rows:
        print(row)
    print("unrestricted low-run successes=", len(unrestricted))
    print("COMPLEMENT SEPARATOR OBSTRUCTION OK: no successful Q subset C^c; geometric only")


if __name__ == "__main__":
    main()
