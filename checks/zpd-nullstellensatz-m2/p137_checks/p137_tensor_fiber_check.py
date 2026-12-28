"""Exact F2 sanity check for the coordinate-fiber relation theorem."""
from itertools import product

vectors = ((0, 0), (1, 0), (0, 1), (1, 1))
tuples = list(product(vectors, vectors))


def A(x, y):
    return ((x[1] & y[0]) ^ (x[0] & y[1]),
            (x[0] & y[0]) ^ (x[1] & y[1]))


def B(x, y):
    return (x[0] ^ x[1]) & y[0]


checked = 0
for coordinate in (0, 1):
    for base in tuples:
        fiber = [x for x in tuples
                 if all(x[k] == base[k] for k in (0, 1) if k != coordinate)]
        for mask in range(1 << len(fiber)):
            av = [0, 0]
            bv = 0
            for k, x in enumerate(fiber):
                if mask >> k & 1:
                    a = A(*x)
                    av[0] ^= a[0]
                    av[1] ^= a[1]
                    bv ^= B(*x)
            if av == [0, 0]:
                assert bv == 0, (coordinate, base, mask)
                checked += 1

# P135's two pure tensors are e1⊗e0 and e0⊗e1.
e0, e1 = vectors[1], vectors[2]
x, y = (e1, e0), (e0, e1)
assert A(*x) == A(*y) == (1, 0)
assert (B(*x) ^ B(*y)) == 1
assert sum(x[k] != y[k] for k in (0, 1)) == 2
print(f"coordinate-fiber relations checked: {checked}; all preserved")
print("cross-fiber relation confirmed: both coordinates change and B is not preserved")
