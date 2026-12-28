#!/usr/bin/env python3
"""Exact stdlib-only counterexample to unrestricted SupportedMinimalConnected.

The field is F2.  This implementation uses the literal SameBlock key:
relative order of retained labels and the gap of every outside label.
"""
from collections import defaultdict, deque
from itertools import product
import json

BASE = (8, 5, 6, 2, 7, 4, 1, 3, 0, 9)
TERMS = [
    ((1, 4, 6, 8), (5, 3, 4, 6, 9, 0, 2, 8, 1, 7)),
    ((0, 2, 4, 7), BASE),
    ((0, 2, 4, 8), BASE),
    ((0, 2, 5, 7), BASE),
    ((0, 2, 5, 8), BASE),
]
A = sum(1 << x for x in (0, 1, 2, 3))
C = sum(1 << x for x in (0, 4, 5, 6))
E = sum(1 << x for x in (0, 2, 4, 8))


def labels(u):
    return tuple(x for x in range(10) if (u >> x) & 1)


def cube(edges, base):
    out = defaultdict(int)
    for bits in product((0, 1), repeat=4):
        word = list(base)
        for bit, edge in zip(bits, edges):
            if bit:
                word[edge], word[edge + 1] = word[edge + 1], word[edge]
        out[tuple(word)] ^= 1  # In F2 the cube signs are all 1.
    return {w: a for w, a in out.items() if a}


def position(word):
    result = [0] * 10
    for i, x in enumerate(word):
        result[x] = i
    return result


def same_block_key(u, word):
    pos = position(word)
    retained = labels(u)
    order = tuple(sorted(retained, key=pos.__getitem__))
    gaps = tuple(sum(pos[x] < pos[j] for x in retained)
                 for j in range(10) if not ((u >> j) & 1))
    return order, gaps


def detected(alpha, u):
    sums = defaultdict(int)
    for word, coefficient in alpha.items():
        sums[same_block_key(u, word)] ^= coefficient
    return any(sums.values())


def parity_cover(word, k):
    return sum(1 << word[2 * i + (1 if i < k else 0)] for i in range(5))


def attached(word, u):
    return any((u & parity_cover(word, k)) == u for k in range(6))


def components(vertices, adjacency):
    unseen = set(vertices)
    result = []
    while unseen:
        root = unseen.pop()
        component = {root}
        queue = [root]
        while queue:
            u = queue.pop()
            for v in adjacency[u] & unseen:
                unseen.remove(v)
                component.add(v)
                queue.append(v)
        result.append(component)
    return sorted(result, key=len, reverse=True)


def main():
    alpha = defaultdict(int)
    for edges, base in TERMS:
        for word, coefficient in cube(edges, base).items():
            alpha[word] ^= coefficient
    alpha = {w: a for w, a in alpha.items() if a}
    assert len(alpha) == 32

    det = {u: detected(alpha, u) for u in range(1 << 10)}
    assert not any(det[u] for u in det if u.bit_count() < 4)
    det4 = {u for u in det if u.bit_count() == 4 and det[u]}
    det5 = {u for u in det if u.bit_count() == 5 and det[u]}
    min5 = {u for u in det5 if not any((v & u) == v for v in det4)}
    assert (len(det4), len(det5), len(min5)) == (52, 148, 0)
    minimal = det4 | min5
    minimal_all = {u for u in det if det[u] and not any(
        v != u and (v & u) == v and det[v] for v in det)}
    assert minimal == minimal_all
    assert A in minimal and C in minimal and E in minimal
    assert (A & C).bit_count() == 1

    attachment = {u: {w for w in alpha if attached(w, u)} for u in minimal}
    supported_adj = {u: set() for u in minimal}
    for u in minimal:
        for v in minimal:
            if attachment[u] & attachment[v]:
                supported_adj[u].add(v)
    supported = components(minimal, supported_adj)
    assert list(map(len, supported)) == [50, 1, 1]
    assert not attachment[C] and not attachment[E]
    assert all(attachment[u] for u in supported[0])

    short_adj = {u: set() for u in minimal}
    for u in minimal:
        for v in minimal:
            if u != v and ((u & v) == 0 or (u | v).bit_count() <= 6):
                short_adj[u].add(v)
    short = components(minimal, short_adj)
    assert list(map(len, short)) == [52]

    print(json.dumps({
        "result": "PASS", "field": "F2", "depth": 4,
        "support": len(alpha), "det4": len(det4), "det5": len(det5),
        "min5": len(min5), "lower_detected": 0,
        "supported_component_sizes": list(map(len, supported)),
        "unattached_minimal_sets": [labels(C), labels(E)],
        "short_component_sizes": list(map(len, short)),
        "conclusion": "ShortConnected holds and SupportedMinimalConnected fails",
        "limitation": "source-only; no A,C,B,D residual geometry, PartitionProp pair, or TargetMinimalFourExclusion counterexample",
    }, default=list))


if __name__ == "__main__":
    main()
