#!/usr/bin/env python3
"""Exhaustive ten-label, fifteen-matching parity-separator check.

For each four-edge matching of the ten-position path, let C be its four left
labels. For every permutation tau whose five C-gaps are all even, there is an
orientation of the four matching edges and a four-set independent in both the
oriented word and tau. This is a finite geometric statement, not a proof of
TargetMinimalFourExclusion. The regression also records that the unflipped
base orientation can fail even though some other orientation succeeds.
"""
from itertools import combinations, permutations

N = 10
QUADS = list(combinations(range(N), 4))
assert len(QUADS) == 210
MATCHINGS = [
    (a, b, c, d)
    for a in range(9)
    for b in range(a + 2, 9)
    for c in range(b + 2, 9)
    for d in range(c + 2, 9)
]
assert len(MATCHINGS) == 15
FULL = (1 << len(QUADS)) - 1

contains = [[0] * N for _ in range(N)]
for i, q in enumerate(QUADS):
    for a in combinations(q, 2):
        contains[a[0]][a[1]] |= 1 << i
        contains[a[1]][a[0]] |= 1 << i


def independent_mask(word):
    mask = FULL
    for a, b in zip(word, word[1:]):
        mask &= ~contains[a][b]
    return mask


def even_gaps(word, C):
    pos = [0] * N
    for i, x in enumerate(word):
        pos[x] = i
    p = sorted(pos[c] for c in C)
    return (
        p[0] % 2 == 0
        and (9 - p[3]) % 2 == 0
        and all((p[k + 1] - p[k]) % 2 == 1 for k in range(3))
    )


def oriented_word(edges, bits):
    w = list(range(N))
    for k, i in enumerate(edges):
        if bits & (1 << k):
            w[i], w[i + 1] = w[i + 1], w[i]
    return w


cube_masks = [
    [independent_mask(oriented_word(edges, bits)) for bits in range(16)]
    for edges in MATCHINGS
]
possible_masks = [
    __import__("functools").reduce(int.__or__, masks, 0) for masks in cube_masks
]

# Regression: C={0,2,4,6}, gaps (0,0,2,0,4). The base orientation fails.
regression = (4, 6, 3, 5, 0, 2, 1, 8, 7, 9)
reg_mask = independent_mask(regression)
assert even_gaps(regression, MATCHINGS[0])
assert not (reg_mask & cube_masks[0][0])
assert reg_mask & possible_masks[0]

checked = 0
eligible = 0
for tau in permutations(range(N)):
    checked += 1
    mask = independent_mask(tau)
    pos = [0] * N
    for i, x in enumerate(tau):
        pos[x] = i
    for j, edges in enumerate(MATCHINGS):
        p = sorted(pos[c] for c in edges)
        if p[0] % 2 or (9 - p[3]) % 2:
            continue
        if any((p[k + 1] - p[k]) % 2 != 1 for k in range(3)):
            continue
        eligible += 1
        if not (mask & possible_masks[j]):
            raise AssertionError((j, edges, tau))
print(f"PARITY SEPARATOR OK: {checked} permutations, {eligible} eligible matching-word pairs")
print("REGRESSION OK: base orientation fails; some depth-four orientation succeeds")
