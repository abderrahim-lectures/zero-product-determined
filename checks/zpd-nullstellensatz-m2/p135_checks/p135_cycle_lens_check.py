#!/usr/bin/env python3
"""Exact finite checks for the P135 cycle-lens metric identities.

These permutations use the Lean convention `(f * g)(x) = f(g(x))`.
The checks are finite evidence for the independently proved general Lean
theorems, not a substitute for those proofs.
"""
from itertools import product


def identity(n):
    return tuple(range(n))


def compose(f, g):
    return tuple(f[g[i]] for i in range(len(g)))


def inverse(f):
    out = [0] * len(f)
    for i, x in enumerate(f):
        out[x] = i
    return tuple(out)


def swap(n, a, b):
    out = list(range(n))
    out[a], out[b] = out[b], out[a]
    return tuple(out)


def rank(f):
    seen = set()
    cycles = 0
    for i in range(len(f)):
        if i not in seen:
            cycles += 1
            j = i
            while j not in seen:
                seen.add(j)
                j = f[j]
    return len(f) - cycles


def full_cycle(n, offset, length):
    assert 0 <= offset and offset + length <= n
    out = list(range(n))
    for i in range(length):
        out[offset + i] = offset + (i + 1) % length
    return tuple(out)


def shorten(c, x):
    return compose(swap(len(c), x, c[x]), c)


def list_prod(words):
    out = identity(len(words[0]))
    for word in words:
        out = compose(out, word)
    return out


def check_single():
    checked = 0
    for n in range(3, 10):
        c = full_cycle(n, 0, n)
        assert rank(c) == n - 1
        for x in range(n):
            g = shorten(c, x)
            assert g[x] == x
            assert rank(g) + 1 == rank(c)
            assert compose(c, inverse(g)) == swap(n, x, c[x])
            assert rank(compose(c, inverse(g))) == 1
            checked += 1
    return checked


def choices(c):
    words = [identity(len(c)), c]
    support = [i for i in range(len(c)) if c[i] != i]
    words.extend(shorten(c, x) for x in support if c[c[x]] != x)
    return words


def check_products(offsets_lengths):
    n = max(offset + length for offset, length in offsets_lengths)
    cs = [full_cycle(n, offset, length) for offset, length in offsets_lengths]
    cprod = list_prod(cs)
    checked = 0
    for gs in product(*(choices(c) for c in cs)):
        gprod = list_prod(gs)
        relative = compose(cprod, inverse(gprod))
        block_relative = list_prod([compose(c, inverse(g)) for c, g in zip(cs, gs)])
        assert relative == block_relative
        if any(g != c for c, g in zip(cs, gs)):
            assert rank(gprod) < rank(cprod)
        if any(g != identity(n) for g in gs):
            assert rank(relative) < rank(cprod)
        checked += 1
    return checked


single = check_single()
two_two = check_products([(0, 2), (2, 2)])
two_three = check_products([(0, 2), (2, 3)])
three_three = check_products([(0, 3), (3, 3)])
two_four = check_products([(0, 4), (4, 4)])
four_five = check_products([(0, 4), (4, 5)])
print(f"P135 SINGLE-CYCLE CHECK OK ({single} shortenings; lengths 3 through 9)")
print(f"P135 SMALL-PRODUCT CHECK OK (2+2: {two_two}; 2+3: {two_three}; 3+3: {three_three})")
print(f"P135 DISJOINT-PRODUCT CHECK OK (two 4-cycles: {two_four} aligned choices)")
print(f"P135 DISJOINT-PRODUCT CHECK OK (4-cycle and 5-cycle: {four_five} aligned choices)")
print("P135 CYCLE-LENS EXACT CHECKS OK")
