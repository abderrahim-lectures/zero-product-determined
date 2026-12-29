#!/usr/bin/env python3
"""Independent exact finite checks for the two-fixed-label gadget.

This is not used by the Lean proof.  Matrix arithmetic and permutation
composition are implemented independently over prime fields.
"""
from collections import deque, Counter
from itertools import permutations


def unit(dim, r, c, value=1):
    return {(r, c): value}


def add(*ms):
    out = {}
    for m in ms:
        for key, value in m.items():
            out[key] = out.get(key, 0) + value
    return {key: value for key, value in out.items() if value}


def smul(a, m):
    return {key: a * value for key, value in m.items() if a * value}


def mul(m, n, dim, p):
    out = {}
    for (i, k), a in m.items():
        for (k2, j), b in n.items():
            if k == k2:
                key = (i, j)
                out[key] = (out.get(key, 0) + a * b) % p
    return {key: value for key, value in out.items() if value}


def old_matrix(gamma, d, i, p):
    dim = d + 1
    vtx = lambda j: j if j < dim else 0
    if i == 0:
        m = unit(dim, 0, 0)
    elif i == 1:
        m = add(unit(dim, 0, 0), smul(gamma, unit(dim, 0, 1)))
    elif i == 2:
        m = unit(dim, 1, 1)
    elif i == 3:
        m = add(unit(dim, 0, 1), unit(dim, 1, 1))
    else:
        a, b = vtx(i // 2 - 1), vtx(i // 2)
        m = add(unit(dim, a, b), unit(dim, b, b))
    return {key: value % p for key, value in m.items() if value % p}


def tail_matrix(gamma, d, k, i, p):
    n = 2 * (k + 2)
    if i < n:
        return old_matrix(gamma, d, i, p)
    c, b = k + 2, k + 3
    return unit(d + 1, c, b) if i == n else unit(d + 1, b, 0)


def word_eval(gamma, d, k, word, p, fixed=True):
    dim = d + 1
    # Identity matrix.
    out = {(i, i): 1 for i in range(dim)}
    for i in word:
        matrix = tail_matrix(gamma, d, k, i, p) if fixed else old_matrix(gamma, d, i, p)
        out = mul(out, matrix, dim, p)
    return out


def allowed(k):
    if k == 0:
        return [(0, 1, 2, 3), (0, 1, 3, 2), (1, 0, 3, 2)]
    n = 2 * (k + 1)
    return [p + pair for p in allowed(k - 1)
            for pair in ((n, n + 1), (n + 1, n))]


def compose(f, g):
    """Lean permutation multiplication: (f*g)(x)=f(g(x))."""
    return tuple(f[g[x]] for x in range(len(f)))


def inverse(f):
    out = [0] * len(f)
    for i, j in enumerate(f):
        out[j] = i
    return tuple(out)


def distances(n):
    identity = tuple(range(n))
    dist = {identity: 0}
    queue = deque([identity])
    swaps = [(i, j) for i in range(n) for j in range(i + 1, n)]
    while queue:
        f = queue.popleft()
        for i, j in swaps:
            trans = list(range(n))
            trans[i], trans[j] = trans[j], trans[i]
            g = compose(tuple(trans), f)
            if g not in dist:
                dist[g] = dist[f] + 1
                queue.append(g)
    assert len(dist) == factorial(n)
    return dist


def factorial(n):
    out = 1
    for i in range(2, n + 1):
        out *= i
    return out


def run_case(k, d, p, gamma, dist):
    n = 2 * (k + 2)
    total = n + 2
    prefix = (n, n + 1)
    id_word = tuple(range(n))
    full_word = (1, 0, 3, 2) if k == 0 else None
    if k == 1:
        full_word = (1, 0, 3, 2, 5, 4)
    assert full_word is not None
    allowed_set = set(allowed(k))
    nonzero = 0
    for word in permutations(range(total)):
        value = word_eval(gamma, d, k, word, p)
        if not value:
            continue
        nonzero += 1
        assert word[:2] == prefix and word[2:] in allowed_set, (k, p, gamma, word)
        old = word_eval(gamma, d, k, word[2:], p, fixed=False)
        connector = unit(d + 1, k + 2, 0)
        assert value == mul(connector, old, d + 1, p), (k, p, gamma, word)
        if word not in (prefix + id_word, prefix + full_word):
            # The Lean distance is transpositionRank(tau*sigma^-1).
            first = compose(prefix + id_word, inverse(word))
            second = compose(prefix + full_word, inverse(word))
            assert dist[first] < k + 2 and dist[second] < k + 2, (
                k, p, gamma, word, dist[first], dist[second])
    endpoint = compose(prefix + full_word, inverse(prefix + id_word))
    assert dist[endpoint] == k + 2, (k, p, gamma, dist[endpoint])
    expected_id = smul(gamma, unit(d + 1, k + 2, k + 1))
    expected_id = {key: value % p for key, value in expected_id.items() if value % p}
    assert word_eval(gamma, d, k, prefix + id_word, p) == expected_id
    assert word_eval(gamma, d, k, prefix + full_word, p) == unit(d + 1, k + 2, k + 1)
    return nonzero


def main():
    tally = Counter()
    for k, d in ((0, 3), (1, 4)):
        n = 2 * (k + 2) + 2
        dist = distances(n)
        assert len(dist) == factorial(n)
        for p in (2, 3):
            for gamma in range(p):
                count = run_case(k, d, p, gamma, dist)
                tally[k, p, gamma] = count
                print(f"OK k={k} d={d} F{p} gamma={gamma}: "
                      f"words={factorial(n)} nonzero={count} endpointDistance={k+2}")
    print("FIXED-TAIL EXACT FINITE CHECK OK", dict(tally))


if __name__ == "__main__":
    main()
