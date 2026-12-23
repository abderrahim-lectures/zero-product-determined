#!/usr/bin/env python3
"""Exact checker for zpd-nullstellensatz-m3-d5.

Checks, over the integers and with no sampling:
  1. all 120 words at the isolating tuple T=(E00,E01,E11,E12,E22);
  2. the chain conditions of Lemma lem:chain;
  3. every relabelled tuple T_pi against all 120 words;
  4. a linear coefficient test f(T_pi)=f(pi) E02 on integer vectors.

Run from this directory:
    python3 p26_deg5_check.py
Ends with:  ALL P26 CHECKS PASSED
"""
from itertools import permutations


def mat_mul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)]
            for i in range(3)]


def unit(i, j):
    A = [[0] * 3 for _ in range(3)]
    A[i][j] = 1
    return A


def mat_eq(A, B):
    return A == B


def is_zero(A):
    return all(x == 0 for row in A for x in row)


def perm_sign(p):
    inv = sum(1 for i in range(len(p)) for j in range(i + 1, len(p)) if p[i] > p[j])
    return -1 if inv % 2 else 1


def word_value(perm, x):
    M = [[1 if i == j else 0 for j in range(3)] for i in range(3)]
    for k in range(5):
        M = mat_mul(M, x[perm[k]])
    return M


def chain_holds(perm):
    a = (0, 0, 1, 1, 2)
    b = (0, 1, 1, 2, 2)
    return all(b[perm[r]] == a[perm[r + 1]] for r in range(4))


def perm_inverse(p):
    inv = [0] * len(p)
    for i, v in enumerate(p):
        inv[v] = i
    return tuple(inv)


def main():
    a = (0, 0, 1, 1, 2)
    b = (0, 1, 1, 2, 2)
    T = [unit(a[k], b[k]) for k in range(5)]
    perms = list(permutations(range(5)))
    assert len(perms) == 120
    assert not is_zero(unit(0, 2))

    identity = (0, 1, 2, 3, 4)
    rows = []
    for p in perms:
        val = word_value(p, T)
        expected = unit(0, 2) if p == identity else [[0] * 3 for _ in range(3)]
        assert mat_eq(val, expected), p
        rows.append(("".join(map(str, p)),
                     "E02" if p == identity else "0",
                     "1" if chain_holds(p) else "0",
                     str(perm_sign(p))))
    assert sum(1 for p in perms if chain_holds(p)) == 1
    assert chain_holds(identity)

    for pi in perms:
        inv = perm_inverse(pi)
        Tpi = [T[inv[i]] for i in range(5)]
        for sigma in perms:
            val = word_value(sigma, Tpi)
            expected = unit(0, 2) if sigma == pi else [[0] * 3 for _ in range(3)]
            assert mat_eq(val, expected), (pi, sigma)
        for coeffs in (tuple(range(1, 121)),
                       tuple((-1) ** i * (i + 1) for i in range(120)),
                       tuple((i * i + 3) % 7 for i in range(120))):
            total = [[0] * 3 for _ in range(3)]
            for sigma, c in zip(perms, coeffs):
                val = word_value(sigma, Tpi)
                for r in range(3):
                    for s in range(3):
                        total[r][s] += c * val[r][s]
            f_pi = coeffs[perms.index(pi)]
            expected = [[f_pi if (r, s) == (0, 2) else 0 for s in range(3)]
                        for r in range(3)]
            assert total == expected, (pi, coeffs[:3])

    with open("certificate.tsv", "w", encoding="utf-8") as fh:
        fh.write("permutation\tword_value_at_T\tchain_holds\tsign\n")
        for row in rows:
            fh.write("\t".join(row) + "\n")

    print("all 120 words at T: OK")
    print("chain equations hold only for the identity: OK")
    print("all 120 relabelled tuples checked on all 120 words: OK")
    print("coefficient test f(T_pi)=f(pi)E02: OK")
    print("ALL P26 CHECKS PASSED")


if __name__ == "__main__":
    main()
