#!/usr/bin/env python3
"""Exact finite checks for FiniteNondegenerate.

The functions below directly mirror the canonical Lean definitions of
SameBlock, partSum, PartitionProp and Detected.  They are an independent
finite audit, not a substitute for the checked Lean proof.
"""
from itertools import permutations, product
from math import comb, factorial


def words(m):
    return list(permutations(range(m)))


def subsets(m):
    return [sum(1 << i for i in range(m) if mask >> i & 1)
            for mask in range(1 << m)]


def members(mask, m):
    return [i for i in range(m) if mask >> i & 1]


def inverse_position(w):
    ans = [0] * len(w)
    for pos, label in enumerate(w):
        ans[label] = pos
    return ans


def same_block(mask, sigma, tau, m):
    """Literal finite version of PartitionKernel.SameBlock."""
    us = members(mask, m)
    spi, tpi = inverse_position(sigma), inverse_position(tau)
    for u in us:
        for v in us:
            if (spi[u] < spi[v]) != (tpi[u] < tpi[v]):
                return False
    for j in range(m):
        if not (mask >> j & 1):
            sb = sum(spi[u] < spi[j] for u in us)
            tb = sum(tpi[u] < tpi[j] for u in us)
            if sb != tb:
                return False
    return True


def block_classes(m, allowed):
    ws = words(m)
    classes = {}
    for mask in allowed:
        for sigma in ws:
            classes[mask, sigma] = [i for i, tau in enumerate(ws)
                                    if same_block(mask, sigma, tau, m)]
    return ws, classes


def part_sums(vec, ws, classes, allowed, p):
    return {(mask, i): sum(vec[j] for j in classes[mask, ws[i]]) % p
            for mask in allowed for i in range(len(ws))}


def local_scalars(a, b, mask, ws, p):
    return [lam for lam in range(p)
            if all(b[mask, i] == lam * a[mask, i] % p
                   for i in range(len(ws)))]


def partition_prop(a, b, allowed, ws, p):
    return all(local_scalars(a, b, mask, ws, p) for mask in allowed)


def nondegenerate(a, shifted, allowed, ws, p):
    # Check both conjuncts of GenericNondegenerate.NondegeneratePartitionPair.
    if not partition_prop(a, shifted, allowed, ws, p):
        return False
    for mask in allowed:
        detected = any(a[mask, i] != 0 for i in range(len(ws)))
        if detected and not any(lam != 0 for lam in
                                local_scalars(a, shifted, mask, ws, p)):
            return False
    return True


def check_model(m, d, p):
    allowed = [mask for mask in subsets(m) if mask.bit_count() < d]
    ws, classes = block_classes(m, allowed)
    vectors = list(product(range(p), repeat=len(ws)))
    sums = {v: part_sums(v, ws, classes, allowed, p) for v in vectors}
    pairs = shifts = 0
    for alpha in vectors:
        a = sums[alpha]
        for beta in vectors:
            b = sums[beta]
            if not partition_prop(a, b, allowed, ws, p):
                continue
            pairs += 1
            relevant = {(-b[mask, i]) * pow(a[mask, i], -1, p) % p
                        for mask in allowed for i in range(len(ws))
                        if a[mask, i] != 0}
            for c in range(p):
                shifted_vec = tuple((beta[i] + c * alpha[i]) % p
                                    for i in range(len(ws)))
                shifted = part_sums(shifted_vec, ws, classes, allowed, p)
                lhs = nondegenerate(a, shifted, allowed, ws, p)
                rhs = c not in relevant
                assert lhs == rhs, (m, d, p, alpha, beta, c, lhs, rhs)
                shifts += 1
    print(f"exact model m={m} d={d} F=F{p}: "
          f"{pairs} partition pairs, {shifts} shifts, 0 failures")


def bound_table():
    for d, m in [(2, 1), (3, 2), (7, 10), (8, 12)]:
        allowed_card = sum(comb(m, k) for k in range(min(d, m + 1)))
        bound = allowed_card * factorial(m)
        print(f"(d,m)=({d},{m}): allowed labels={allowed_card}, "
              f"uniform bound={bound}")


def zero_source_edge():
    # In the zero pair every old all-block ratio is 0/0 = 0, while no source
    # block is detected and hence the relevant exceptional set is empty.
    for p in (2, 3, 5):
        m, d = 2, 1
        allowed = [mask for mask in subsets(m) if mask.bit_count() < d]
        ws, classes = block_classes(m, allowed)
        zero = (0,) * len(ws)
        sums = part_sums(zero, ws, classes, allowed, p)
        relevant = {(-sums[mask, i]) * pow(sums[mask, i], -1, p) % p
                    for mask in allowed for i in range(len(ws))
                    if sums[mask, i] != 0}
        assert relevant == set()
        assert nondegenerate(sums, sums, allowed, ws, p)
    print("zero-source edge: relevant set empty and zero shift nondegenerate; 0 failures")


if __name__ == "__main__":
    bound_table()
    zero_source_edge()
    for m, d, p in [(2, 1, 2), (2, 1, 3), (2, 1, 5),
                    (3, 2, 2), (3, 2, 3)]:
        check_model(m, d, p)
    print("ALL FINITE NONDEGENERATE CHECKS PASSED")
