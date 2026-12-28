#!/usr/bin/env python3
"""Exact F_2 checks for the P104 active-graph / row-space reduction.

For m and source-minimal d (u=d-1), let R_U be the F_2 row space spanned by
the block-indicator vectors of the staircase partition P_U on S_m, with
|U|=u.  For a cut A union B of all u-subsets, let R_cross be the span of the
row spaces R_{U cap V} over all cross pairs U in A, V in B.

The script checks the exact identity:
    if |A| <= |B|, then R_cross = R_A  (and R_cross subset R_A always).
Equivalently, over F_2 the active maximal-partition graph is connected for
every nonzero alpha in the checked cuts.  This is finite evidence only; no
all-m proof is claimed.  All arithmetic is exact F_2 linear algebra on Python
integers used as bitsets.
"""

import itertools
import sys
import time


def words(m):
    return list(itertools.permutations(range(m)))


def key(w, U):
    S = set(U)
    order = []
    gap = {}
    c = 0
    for x in w:
        if x in S:
            c += 1
            order.append(x)
        else:
            gap[x] = c
    return tuple(order), tuple(gap[x] for x in range(len(w)) if x not in S)


def rank_f2(rows):
    piv = {}
    for y in rows:
        while y:
            p = y.bit_length() - 1
            if p in piv:
                y ^= piv[p]
            else:
                piv[p] = y
                break
    return len(piv)


def all_checks(m, d, max_cuts=None, seed=0):
    W = words(m)
    N = len(W)
    u = d - 1
    maxs = list(itertools.combinations(range(m), u))
    M = len(maxs)
    cache = {}

    def masklist(U):
        U = tuple(sorted(U))
        if U not in cache:
            dct = {}
            for i, w in enumerate(W):
                k = key(w, U)
                dct[k] = dct.get(k, 0) | (1 << i)
            cache[U] = list(dct.values())
        return cache[U]

    total = 1 << (M - 1)
    if max_cuts is not None and total > max_cuts:
        # Deterministic strided sample of cuts.
        step = max(1, total // max_cuts)
        cuts = list(range(0, total, step))[:max_cuts]
    else:
        cuts = range(total)
    checked = 0
    bad = 0
    for bits in cuts:
        A = [maxs[0]]
        B = []
        for j in range(M - 1):
            if (bits >> j) & 1:
                A.append(maxs[j + 1])
            else:
                B.append(maxs[j + 1])
        if not B:
            continue
        cross = []
        for U in A:
            su = set(U)
            for V in B:
                I = tuple(x for x in U if x in set(V))
                cross += masklist(I)
        r0 = rank_f2(cross)
        rowsA = []
        for U in A:
            rowsA += masklist(U)
        rowsB = []
        for U in B:
            rowsB += masklist(U)
        rA = rank_f2(cross + rowsA)
        rB = rank_f2(cross + rowsB)
        expected = (rA == r0) if len(A) <= len(B) else (rB == r0)
        checked += 1
        if not expected:
            bad += 1
            print("FAIL", m, d, "cut", bits, "sizes", len(A), len(B),
                  "r0", r0, "rA", rA, "rB", rB, flush=True)
            if bad >= 5:
                break
    print("m=%d d=%d u=%d cuts=%d bad=%d total_max_sets=%d N=%d"
          % (m, d, u, checked, bad, M, N), flush=True)
    return bad


def wcq_pair_deletion_check():
    """Exact F_3 check that the double-projection/pair-deletion equations,
    support inclusion and transposition proportionality do not synchronize.

    At (m,d)=(4,4), w=(1,0,3,2), q=[x2,x3][x0,x1],
    alpha=delta_w+c*q (c=1), beta=delta_w.  This is a combinatorial
    obstruction to a double-projection induction route, not a counterexample
    to thm:source.
    """
    m = 4
    p = 3
    W = list(itertools.permutations(range(m)))
    ix = {w: i for i, w in enumerate(W)}
    w = (1, 0, 3, 2)
    q = [(2, 3, 0, 1), (2, 3, 1, 0), (3, 2, 0, 1), (3, 2, 1, 0)]
    alpha = [0] * len(W)
    beta = [0] * len(W)
    alpha[ix[w]] = 1
    beta[ix[w]] = 1
    for t, s in zip(q, [1, -1, -1, 1]):
        alpha[ix[t]] = s % p
    # support inclusion
    assert all(beta[i] == 0 or alpha[i] != 0 for i in range(len(W)))
    # transposition proportionality for value swaps (the source tau*w)
    for a in range(m):
        for b in range(a + 1, m):
            for j, word in enumerate(W):
                swapped = tuple(b if x == a else a if x == b else x for x in word)
                k = ix[swapped]
                assert (beta[k] * alpha[j] - beta[j] * alpha[k]) % p == 0
    # and for position swaps (right multiplication)
    for a in range(m):
        for b in range(a + 1, m):
            for j, word in enumerate(W):
                v = list(word)
                v[a], v[b] = v[b], v[a]
                k = ix[tuple(v)]
                assert (beta[k] * alpha[j] - beta[j] * alpha[k]) % p == 0
    # pair-deletion block sums are proportional for every deleted label pair
    for a in range(m):
        for b in range(a + 1, m):
            rem = [i for i in range(m) if i not in (a, b)]
            rw = list(itertools.permutations(rem))
            rix = {z: i for i, z in enumerate(rw)}
            da = [0] * len(rw)
            db = [0] * len(rw)
            for j, word in enumerate(W):
                z = tuple(x for x in word if x not in (a, b))
                r = rix[z]
                da[r] = (da[r] + alpha[j]) % p
                db[r] = (db[r] + beta[j]) % p
            if all(x == 0 for x in da):
                assert all(x == 0 for x in db)
            else:
                u = next(i for i, x in enumerate(da) if x)
                assert all((db[v] * da[u] - db[u] * da[v]) % p == 0
                           for v in range(len(rw)))
    # not proportional
    assert not all(beta[i] % p == alpha[i] % p for i in range(len(W)))
    assert not all(beta[i] == 0 for i in range(len(W)))
    print("Pair-deletion + support + transposition obstruction at (4,4) "
          "over F_3: PASS (nonproportional beta exists)", flush=True)


def main():
    t0 = time.time()
    bad = 0
    bad += all_checks(4, 4)
    bad += all_checks(5, 5)
    bad += all_checks(6, 5, max_cuts=60)
    wcq_pair_deletion_check()
    print("P104 row-space/active-graph finite checks: %s (%.2fs)"
          % ("PASS" if bad == 0 else "FAIL", time.time() - t0), flush=True)
    if bad:
        sys.exit(1)


if __name__ == "__main__":
    main()
