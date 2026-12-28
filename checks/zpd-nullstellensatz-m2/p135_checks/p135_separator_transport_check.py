#!/usr/bin/env python3
"""Exhaustively verify the (4,5,2) separator normalization orbit."""
from itertools import combinations

A0 = frozenset((0, 1, 2, 3))
T0 = frozenset((0, 2, 4, 6, 8))
I0 = (0, 2)
X0 = (1, 3)
Y0 = (4, 6, 8)
Z0 = (5, 7, 9)
labels = frozenset(range(10))
checked = 0
for a_tuple in combinations(range(10), 4):
    A = frozenset(a_tuple)
    for t_tuple in combinations(range(10), 5):
        T = frozenset(t_tuple)
        if len(A & T) != 2:
            continue
        I = tuple(sorted(A & T))
        X = tuple(sorted(A - T))
        Y = tuple(sorted(T - A))
        Z = tuple(sorted(labels - (A | T)))
        assert (len(I), len(X), len(Y), len(Z)) == (2, 2, 3, 3)
        rho = [None] * 10
        for source, target in zip(I0, I):
            rho[source] = target
        for source, target in zip(X0, X):
            rho[source] = target
        for source, target in zip(Y0, Y):
            rho[source] = target
        for source, target in zip(Z0, Z):
            rho[source] = target
        assert len(rho) == 10 and len(set(rho)) == 10 and None not in rho
        assert frozenset(rho[x] for x in I0) == A & T
        assert frozenset(rho[x] for x in X0) == A - T
        assert frozenset(rho[x] for x in Y0) == T - A
        assert frozenset(rho[x] for x in Z0) == labels - (A | T)
        assert frozenset(rho[x] for x in A0) == A
        assert frozenset(rho[x] for x in T0) == T
        checked += 1
assert checked == 25200, checked
print(f'P135 SEPARATOR NORMALIZATION OK ({checked} set pairs; explicit S10 transport for every (4,5,2) pair)')
