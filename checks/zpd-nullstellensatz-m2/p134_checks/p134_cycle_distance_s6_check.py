#!/usr/bin/env python3
"""Independent S4--S6 checks of the P134 exact transposition-rank formula."""
from itertools import permutations


def cycle_rank(word):
    seen = set()
    support = 0
    nontrivial = 0
    for start in word:
        if start in seen:
            continue
        x, length = start, 0
        while x not in seen:
            seen.add(x)
            length += 1
            x = word[x]
        if length > 1:
            support += length
            nontrivial += 1
    return support - nontrivial


def check(n):
    identity = tuple(range(n))
    swaps = [(i, j) for i in range(n) for j in range(i + 1, n)]
    distance = {identity: 0}
    queue = [identity]
    for current in queue:
        for i, j in swaps:
            out = list(current)
            out[i], out[j] = out[j], out[i]
            nxt = tuple(out)
            if nxt not in distance:
                distance[nxt] = distance[current] + 1
                queue.append(nxt)
    expected = 1
    for k in range(2, n + 1):
        expected *= k
    assert len(distance) == expected
    for word, dist in distance.items():
        assert dist == cycle_rank(word), (n, word, dist, cycle_rank(word))
    print(f"P134 S{n} DISTANCE CHECK OK ({expected} permutations; BFS minimum = support-card cycleType)")

for size in (4, 5, 6):
    check(size)
