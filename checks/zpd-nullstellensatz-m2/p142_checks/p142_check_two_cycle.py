#!/usr/bin/env python3
"""Independent exact finite check of the joined two-cycle evaluations."""
from itertools import permutations

N1 = N2 = 3
D = 5
G1, G2 = 2, 3


def mu(a, b):
    return [[int(i == a and j == b) for j in range(D)] for i in range(D)]


def add(x, y):
    return [[x[i][j] + y[i][j] for j in range(D)] for i in range(D)]


def scale(c, x):
    return [[c * x[i][j] for j in range(D)] for i in range(D)]


def mul(x, y):
    return [[sum(x[i][k] * y[k][j] for k in range(D)) for j in range(D)]
            for i in range(D)]


def stair_index(n, i):
    return i if i + 2 < n else 2 * (n // 2) - 1


def stair_matrix(v, j):
    return mu(v(j // 2), v(j // 2)) if j % 2 == 0 else mu(v(j // 2), v(j // 2 + 1))


def single_cycle(n, v, gamma, i):
    if i + 1 < n:
        return stair_matrix(v, stair_index(n, i))
    return add(mu(v(n // 2), v(n // 2)), scale(gamma, mu(v(0), v(0))))


def ported_cycle(n, v, gamma, entry, i):
    ans = single_cycle(n, v, gamma, i)
    if i == 0:
        ans = add(ans, mu(entry, v(0)))
    if i == n - 1:
        ans = add(ans, scale(gamma, mu(entry, v(0))))
    return ans


def aligned(p, q):
    return tuple(p[i] if i < N1 else N1 + q[i - N1] for i in range(N1 + N2))


def main():
    v1 = lambda k: k % D
    v2 = lambda k: (N1 // 2 + 1 + k) % D
    entry = v1(N1 // 2)
    tup = ([single_cycle(N1, v1, G1, i) for i in range(N1)] +
           [ported_cycle(N2, v2, G2, entry, i) for i in range(N2)])
    local = [((0, 1, 2), 1), ((2, 0, 1), G1), ((0, 2, 1), G1)]
    local2 = [((0, 1, 2), 1), ((2, 0, 1), G2), ((0, 2, 1), G2)]
    expected = {}
    for (p, sp), (q, sq) in ((a, b) for a in local for b in local2):
        expected[aligned(p, q)] = scale(sp * sq, mu(v1(0), v2(N2 // 2)))
        # The value word is exactly the ordered old-prefix/new-suffix split.
        assert aligned(p, q) == p + tuple(N1 + x for x in q)
    nonzero = {}
    for sigma in permutations(range(N1 + N2)):
        value = [[int(i == j) for j in range(D)] for i in range(D)]
        for i in sigma:
            value = mul(value, tup[i])
        if any(value[i][j] for i in range(D) for j in range(D)):
            nonzero[sigma] = value
    assert len(nonzero) == 9, len(nonzero)
    assert set(nonzero) == set(expected), (set(nonzero) - set(expected), set(expected) - set(nonzero))
    for sigma, value in nonzero.items():
        assert value == expected[sigma], sigma
    identity = (0, 1, 2, 3, 4, 5)
    full = aligned((2, 0, 1), (2, 0, 1))
    assert nonzero[identity] == mu(0, 3)
    assert nonzero[full] == scale(6, mu(0, 3))
    print("TWO-CYCLE EXACT FINITE CHECK OK")
    print("n1=n2=3 d=5 gamma1=2 gamma2=3 words=720 nonzero=9")
    print("all nine aligned identity/full/lens evaluations verified; identity scalar=1 full scalar=6")


if __name__ == "__main__":
    main()
