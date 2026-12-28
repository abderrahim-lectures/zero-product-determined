#!/usr/bin/env python3
"""Exhaustive arithmetic certificate for the endpoint/no-near phenomenon.

For sigma=id and T=parityCover sigma 0, enumerate all four-label A with
runCoverBound sigma A=7, oddGapCount A sigma=0 and |A intersect T|=2.
There are 35. Every other parity cover meets A in one or two labels, hence is
neither disjoint from A nor has union of size <=6 with A. Relabelling labels
makes an arbitrary word the identity. The other endpoint follows by replacing
T with its complement. This is a finite combinatorial certificate only; it is
not a Lean proof and says nothing about residual linear equations.
"""
from itertools import combinations


def runs(word, retained):
    cost = len(retained)
    odd = 0
    run = 0
    gaps = []
    for x in word:
        if x in retained:
            cost += run // 2
            odd += run % 2
            gaps.append(run)
            run = 0
        else:
            run += 1
    cost += run // 2
    odd += run % 2
    gaps.append(run)
    return cost, odd, tuple(gaps)


def parity(k):
    return {2 * i + (i < k) for i in range(5)}


def main():
    word = tuple(range(10))
    t = parity(0)
    rows = []
    for a_tuple in combinations(range(10), 4):
        a = set(a_tuple)
        cost, odd, gaps = runs(word, a)
        if (cost, odd) != (7, 0) or len(a & t) != 2:
            continue
        intersections = tuple(len(a & parity(k)) for k in range(6))
        positions = tuple(x for x in word if x in a)
        assert tuple(x % 2 for x in positions) == (0, 1, 0, 1)
        assert all(x in (1, 2) for x in intersections)
        rows.append((a_tuple, gaps, positions, intersections))
    assert len(rows) == 35
    assert len({row[3] for row in rows}) == 15
    for a, gaps, positions, intersections in rows:
        print(f"A={a} gaps={gaps} positions={positions} intersections={intersections}")
    print("PASS 35/35 maximal-even-run split-two label patterns")
    print("PASS every parity intersection is 1 or 2; no near/disjoint same-word cover")
    print("PASS all A-positions alternate even,odd,even,odd; 15 intersection sequences")
    print("PARITY POSITION CENSUS OK (combinatorial certificate, not a Lean proof)")


if __name__ == "__main__":
    main()
