#!/usr/bin/env python3
"""Independent exact F2 check of MixedSumAuxiliary's nonconstant certificate."""
from itertools import permutations, product

N = 3

def z(): return (0,) * 9

def E(r, c):
    return tuple(int(i == r and j == c) for i in range(N) for j in range(N))

def add(a, b): return tuple((x + y) % 2 for x, y in zip(a, b))

def mul(a, b):
    return tuple(sum(a[N*i+k] * b[N*k+j] for k in range(N)) % 2
                 for i in range(N) for j in range(N))

def prod_word(v, perm):
    out = E(0, 0)
    for i in range(1, N): out = add(out, E(i, i))
    for i in perm: out = mul(out, v[i])
    return out

def show(a):
    return "/".join("".join(str(x) for x in a[N*i:N*i+N]) for i in range(N))

v0 = (E(2, 1), E(1, 2), E(2, 2))
v1 = (E(1, 2), z(), E(0, 1))
w = (E(2, 1), E(0, 2), E(0, 0))

values = {}
for perm in permutations(range(N)):
    mixed = z()
    for bits in product((0, 1), repeat=N):
        if len(set(bits)) == 1: continue
        term = E(0, 0)
        for i in range(1, N): term = add(term, E(i, i))
        for i in perm:
            term = mul(term, (v0 if bits[i] == 0 else v1)[i])
        mixed = add(mixed, term)
    aux = prod_word(w, perm)
    assert mixed == aux, (perm, show(mixed), show(aux))
    values[perm] = mixed
    print(perm, show(mixed))
assert len(set(values.values())) > 1
assert values[(0, 1, 2)] == z()
assert values[(2, 1, 0)] == E(0, 1)

# A nonzero zero-total coefficient vector satisfying both source premises.
f = {(0, 1, 2): 1, (2, 0, 1): 1}
assert sum(f.values()) % 2 == 0

def eval_pm(v):
    out = z()
    for perm, coefficient in f.items():
        for _ in range(coefficient % 2): out = add(out, prod_word(v, perm))
    return out

assert eval_pm(w) == z()
assert add(eval_pm(v0), eval_pm(v1)) == z()
print("AUXILIARY CERTIFICATE OK: all 6 raw words agree; mixed totals are nonconstant")
print("SOURCE RELATION OK: f is nonzero zero-total; auxiliary and diagonal evaluations vanish")
