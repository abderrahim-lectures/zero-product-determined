#!/usr/bin/env python3
"""Exact finite checks for the m7 direction-3 obstructions.

These are abstract label/run-pattern checks, not a PartitionProp counterexample.
"""
from itertools import combinations, product

N = 10
SIGMA = tuple(range(N))
T = frozenset(range(0, N, 2))
TC = frozenset(range(1, N, 2))


def parity(k):
    return frozenset(2 * i + (i < k) for i in range(5))


def gaps(word, retained):
    answer, run = [], 0
    for x in word:
        if x in retained:
            answer.append(run)
            run = 0
        else:
            run += 1
    answer.append(run)
    return tuple(answer)


def run_pattern(word, retained):
    gs = gaps(word, retained)
    return len(retained) + sum(g // 2 for g in gs), sum(g % 2 for g in gs)


def cycle_type(word):
    seen, cycles = set(), []
    for i in range(N):
        if i not in seen:
            j, length = i, 0
            while j not in seen:
                seen.add(j)
                j = word[j]
                length += 1
            if length > 1:
                cycles.append(length)
    return tuple(sorted(cycles, reverse=True))


def distance(word):
    return sum(length - 1 for length in cycle_type(word))


def covers_matching(matching, retained):
    return all(a in retained or b in retained for a, b in matching)


def path_vertex_cover_at_most_six(first, second):
    edges = set()
    for word in (first, second):
        for a, b in zip(word, word[1:]):
            edges.add((min(a, b), max(a, b)))
    for size in range(7):
        for labels in combinations(range(N), size):
            retained = set(labels)
            if all(a in retained or b in retained for a, b in edges):
                return False
    return True


def main():
    maximal_a = [frozenset(a) for a in combinations(range(N), 4)
                 if run_pattern(SIGMA, frozenset(a)) == (7, 0)
                 and len(frozenset(a) & T) == 2]
    assert len(maximal_a) == 35
    pairs = [(a, b) for a in maximal_a for b in maximal_a if not a & b]
    assert len(pairs) == 102
    matchings = [tuple((e, e + 1) for e in edges)
                 for edges in combinations(range(N - 1), 4)
                 if all(e + 1 not in edges for e in edges)]
    assert len(matchings) == 15
    for a, b in pairs:
        assert any(covers_matching(m, T) and covers_matching(m, TC)
                   and not covers_matching(m, a) and not covers_matching(m, b)
                   for m in matchings), (a, b)
    print("PASS 35 maximal A patterns; 102 disjoint A,B pairs")
    print("PASS every pair has a cube matching covered by T,Tc but by neither A nor B")

    all_six = [a for a in maximal_a
               if all(len(a & parity(k)) == 2 for k in range(6))]
    assert len(all_six) == 10
    disjoint_all_six = [(a, b) for a in all_six for b in all_six if not a & b]
    assert len(disjoint_all_six) == 30
    assert all(len(a) == 4 and all(sorted(a)[2 * i + 1] == sorted(a)[2 * i] + 1
                                  for i in range(2)) for a in all_six)
    print("PASS all-six-intersection-two restriction: 10 A patterns, 30 ordered pairs")

    a = frozenset((0, 1, 2, 3))
    tau = (2, 0, 4, 8, 6, 9, 7, 1, 5, 3)
    assert run_pattern(SIGMA, a) == (7, 0)
    assert run_pattern(tau, a)[0] < 7
    assert run_pattern(tau, T) == (7, 1)
    assert run_pattern(tau, TC) == (7, 1)
    assert path_vertex_cover_at_most_six(SIGMA, tau)
    print("PASS common-isolation obstruction: all run hypotheses, no vertex cover <=6")

    far_tau = (2, 0, 4, 6, 8, 1, 5, 3, 9, 7)
    assert run_pattern(far_tau, a)[0] < 7
    assert run_pattern(far_tau, T) == (7, 1)
    assert run_pattern(far_tau, TC) == (7, 1)
    assert cycle_type(far_tau) == (10,)
    assert distance(far_tau) == 9
    print("PASS distance-9 A-good run-pattern example (one 10-cycle)")

    near_tau = (0, 1, 2, 4, 3, 5, 6, 8, 7, 9)
    assert run_pattern(near_tau, a)[0] < 7
    assert run_pattern(near_tau, T) == (7, 1)
    assert run_pattern(near_tau, TC) == (7, 1)
    assert cycle_type(near_tau) == (2, 2)
    assert distance(near_tau) == 2
    print("PASS nearest-pattern example has two disjoint swaps, not a short-cycle proof")

    # All 32 words of the sharp top cube satisfy the all-six-two support condition
    # for A={0,1,2,3}, B={4,5,6,7}.  This rules out a support-counting contradiction.
    b = frozenset((4, 5, 6, 7))
    top_words = []
    for bits in product(range(2), repeat=5):
        word = tuple(x for i in range(5)
                     for x in ((2 * i, 2 * i + 1) if bits[i] == 0
                               else (2 * i + 1, 2 * i)))
        assert all(len(frozenset(word[2 * j + (j < k)] for j in range(5)) & a) == 2
                   and len(frozenset(word[2 * j + (j < k)] for j in range(5)) & b) == 2
                   for k in range(6))
        top_words.append(word)
    assert len(set(top_words)) == 32
    print("PASS sharp 32-word top cube satisfies every all-six-two support constraint")
    print("PATTERN OBSTRUCTIONS OK (abstract patterns only; no PartitionProp model)")


if __name__ == "__main__":
    main()
