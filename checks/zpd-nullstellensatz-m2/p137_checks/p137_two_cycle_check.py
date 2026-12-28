#!/usr/bin/env python3
"""Symbolic exploration of two disjoint single-cycle blocks with rectangular connectors."""
from collections import defaultdict
from itertools import permutations


def pmul(a, b):
    out = defaultdict(int)
    for (x, y), c in a.items():
        for (u, v), d in b.items():
            out[x + u, y + v] += c * d
    return {e: c for e, c in out.items() if c}


def mmul(A, B):
    out = defaultdict(lambda: defaultdict(int))
    for (i, j), a in A.items():
        for (k, l), b in B.items():
            if j == k:
                for e, c in pmul(a, b).items():
                    out[i, l][e] += c
    return {ij: dict(p) for ij, p in out.items() if any(p.values())}


def add(*As):
    out = defaultdict(lambda: defaultdict(int))
    for A in As:
        for ij, p in A.items():
            for e, c in p.items():
                out[ij][e] += c
    return {ij: dict(p) for ij, p in out.items() if any(p.values())}


def E(i, j, exp=(0, 0), coeff=1):
    return {(i, j): {exp: coeff}}


def B(j, s=0):
    k = j // 2
    return E(s + k, s + k) if j % 2 == 0 else E(s + k, s + k + 1)


def one_gadget(n, s, var):
    """The P135 single-cycle gadget, shifted by s and with gamma variable var."""
    q = n // 2
    X = [B(j, s) for j in range(n - 2)] + [B(2 * q - 1, s)]
    exp = (1, 0) if var == 0 else (0, 1)
    X += [add(E(s + q, s + q), E(s, s, exp))]
    return X, s + q


def two_gadget(n1, n2):
    X1, t1 = one_gadget(n1, 0, 0)
    s2 = t1 + 1
    X2, t2 = one_gadget(n2, s2, 1)
    connector = E(t1, s2)
    # The first connector replaces an unweighted initial loop.  The last one
    # replaces the gamma-weighted initial loop and must carry the same weight.
    X2[0] = add(X2[0], connector)
    X2[-1] = add(X2[-1], E(t1, s2, (0, 1)))
    return X1 + X2, t1, s2, t2


def local_words(n):
    """Expected local word orders and their gamma exponents."""
    out = {tuple(range(n)): 0}
    if n >= 3:
        out[tuple([0, n - 1] + list(range(1, n - 1)))] = 1
    out[tuple([n - 1] + list(range(n - 1)))] = 1
    return out


def rank(p):
    seen = [False] * len(p)
    cycles = 0
    for i in range(len(p)):
        if not seen[i]:
            cycles += 1
            j = i
            while not seen[j]:
                seen[j] = True
                j = p[j]
    return len(p) - cycles


def inv(p):
    out = [0] * len(p)
    for i, j in enumerate(p):
        out[j] = i
    return tuple(out)


def comp(a, b):
    return tuple(a[b[i]] for i in range(len(a)))


def perm_from_word(w):
    p = list(range(len(w)))
    for i, j in enumerate(w):
        p[j] = i
    return tuple(p)


def check(n1, n2, verbose=False):
    assert n2 >= 3, "the degenerate second transposition uses the canonical repaired gadget"
    X, t1, s2, t2 = two_gadget(n1, n2)
    m = n1 + n2
    W1 = local_words(n1)
    W2 = local_words(n2)
    expected = {}
    for w1, e1 in W1.items():
        for w2, e2 in W2.items():
            w = w1 + tuple(n1 + j for j in w2)
            expected[w] = (e1, e2)
    actual = {}
    one = {(i, i): {(0, 0): 1} for i in range(t2 + 1)}
    for w in permutations(range(m)):
        M = one
        for i in w:
            M = mmul(M, X[i])
            if not M:
                break
        if M:
            actual[w] = M
    assert set(actual) == set(expected), (n1, n2, 'words', set(actual) ^ set(expected))
    for w, exp in expected.items():
        assert actual[w] == E(0, t2, exp), (n1, n2, w, actual[w], E(0, t2, exp))
    full1 = tuple([n1 - 1] + list(range(n1 - 1)))
    full2 = tuple([n2 - 1] + list(range(n2 - 1)))
    full_word = full1 + tuple(n1 + j for j in full2)
    full = perm_from_word(full_word)
    ell = rank(full)
    for w in actual:
        p = perm_from_word(w)
        if w != tuple(range(m)):
            assert rank(p) < ell or w == full_word, (n1, n2, 'id rank', w, rank(p), ell)
        if w != tuple(range(m)) and w != full_word:
            assert rank(comp(full, inv(p))) < ell, (n1, n2, 'relative rank', w)
    d = next(d for d in range(2, 40) if m < 2 * d - 3)
    assert t2 < d, (n1, n2, t2, d)
    if verbose:
        print(f'n1={n1} n2={n2} words={len(actual)} terminal={t2} min_d={d} ell={ell}')
    return len(actual), t2, d


def second_transposition_counterexample():
    """The unmodified port rule is degenerate when the second block is 2+2."""
    X, t1, s2, t2 = two_gadget(2, 2)
    values = {}
    for w in permutations(range(4)):
        M = {(i, i): {(0, 0): 1} for i in range(t2 + 1)}
        for i in w:
            M = mmul(M, X[i])
            if not M:
                break
        if M:
            values[w] = M
    identity = tuple(range(4))
    full = (1, 0, 3, 2)
    assert values[identity] == E(0, 2, (0, 1))
    assert values[full] == E(0, 3, (1, 1))
    print('SECOND-TRANSPOSITION COUNTEREXAMPLE: identity and full evaluations land in different matrix units; use the canonical repaired four-variable gadget')


def main():
    cases = words = 0
    for m in range(4, 9):
        for n1 in range(2, m - 1):
            n2 = m - n1
            if n2 < 3:
                continue
            w, t, d = check(n1, n2, True)
            cases += 1
            words += w
    print(f'TWO-CYCLE DISJOINT CONNECTOR OK: {cases} cases through total degree 8; {words} exact symbolic word certificates')
    second_transposition_counterexample()


if __name__ == '__main__':
    main()
