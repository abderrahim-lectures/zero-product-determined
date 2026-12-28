#!/usr/bin/env python3
"""Independent S4 check of the P134 exact transposition-rank formula."""
from itertools import permutations

n = 4
identity = tuple(range(n))
transpositions = [(i, j) for i in range(n) for j in range(i + 1, n)]

def swap(word, i, j):
    out = list(word)
    out[i], out[j] = out[j], out[i]
    return tuple(out)

# The formula used in Lean counts only nonidentity cycles.
def cycle_rank(word):
    seen = set()
    support = 0
    nontrivial = 0
    for start in word:
        if start in seen:
            continue
        x = start
        length = 0
        while x not in seen:
            seen.add(x)
            length += 1
            x = word[x]
        if length > 1:
            support += length
            nontrivial += 1
    return support - nontrivial

words = list(permutations(range(n)))
distance = {identity: 0}
queue = [identity]
while queue:
    current = queue.pop(0)
    for i, j in transpositions:
        nxt = swap(current, i, j)
        if nxt not in distance:
            distance[nxt] = distance[current] + 1
            queue.append(nxt)
assert len(distance) == 24
for word in words:
    assert distance[word] == cycle_rank(word), (word, distance[word], cycle_rank(word))
print("P134 S4 DISTANCE CHECK OK (24 permutations; BFS minimum = support-card cycleType in every case)")
