"""Exact F2 certificate for aggregate (not pointwise) word orthogonality.

Run: python3 mixed_sum_certificate.py
Only the Python standard library is used.
"""

from itertools import product

E = ((1, 0), (0, 0))
I = ((1, 0), (0, 1))
ZERO = ((0, 0), (0, 0))
V = {False: (E, E), True: (I, I)}
PERMS = ((0, 1), (1, 0))


def add(a, b):
    return tuple(tuple((a[i][j] + b[i][j]) % 2 for j in range(2)) for i in range(2))


def mul(a, b):
    return tuple(
        tuple(sum(a[i][k] * b[k][j] for k in range(2)) % 2 for j in range(2))
        for i in range(2)
    )


def word(perm, matrices):
    return mul(matrices[perm[0]], matrices[perm[1]])


def tensor_term(a, b):
    # Rows are indexed by (i,k), columns by (j,l).  A pure tensor has rank <= 1.
    return [
        [(a[i][k] * b[j][l]) % 2 for j in range(2) for l in range(2)]
        for i in range(2)
        for k in range(2)
    ]


def tensor_add(a, b):
    return [[(x + y) % 2 for x, y in zip(ra, rb)] for ra, rb in zip(a, b)]


def rank_f2(a):
    a = [row[:] for row in a]
    rank = 0
    for col in range(len(a[0])):
        pivot = next((r for r in range(rank, len(a)) if a[r][col]), None)
        if pivot is None:
            continue
        a[rank], a[pivot] = a[pivot], a[rank]
        for r in range(len(a)):
            if r != rank and a[r][col]:
                a[r] = [(x + y) % 2 for x, y in zip(a[r], a[rank])]
        rank += 1
    return rank


mixed_nonzero = 0
for perm in PERMS:
    total = ZERO
    for choices in product((False, True), repeat=2):
        if len(set(choices)) == 1:
            continue
        value = word(perm, [V[choices[i]][i] for i in range(2)])
        print(f"perm={perm}, choices={choices}, mixed word={value}")
        assert value == E
        mixed_nonzero += value != ZERO
        total = add(total, value)
    assert total == ZERO
    print(f"perm={perm}: aggregate mixed sum={total}")

assert mixed_nonzero == 4
T = tensor_add(tensor_term(E, E), tensor_term(I, I))
rank = rank_f2(T)
print("diagonal tensor coordinates (row=(i,k), column=(j,l)):")
for row in T:
    print(row)
print(f"tensor rank over F2 = {rank}")
assert rank == 2
print("CERTIFICATE OK: 4 nonzero mixed words, both aggregate sums zero, non-pure tensor rank 2")


# Nonzero constant remainder over the integers, hence over Q, at (d,m)=(3,2).
def eye(n):
    return tuple(tuple(int(i == j) for j in range(n)) for i in range(n))


def zero(n):
    return tuple(tuple(0 for _ in range(n)) for _ in range(n))


def add_z(a, b):
    return tuple(tuple(a[i][j] + b[i][j] for j in range(len(a))) for i in range(len(a)))


def scale_z(s, a):
    return tuple(tuple(s * x for x in row) for row in a)


def mul_z(a, b):
    n = len(a)
    return tuple(tuple(sum(a[i][k] * b[k][j] for k in range(n)) for j in range(n))
                 for i in range(n))


E3 = ((1, 0, 0), (0, 0, 0), (0, 0, 0))
I3 = eye(3)
V3 = {False: (E3, E3), True: (I3, I3)}
K = scale_z(2, E3)
for perm in PERMS:
    total = zero(3)
    for choices in product((False, True), repeat=2):
        if len(set(choices)) == 1:
            continue
        matrices = [V3[choices[i]][i] for i in range(2)]
        value = mul_z(matrices[perm[0]], matrices[perm[1]])
        assert value == E3
        total = add_z(total, value)
    assert total == K
    print(f"Q certificate, perm={perm}: nonzero constant mixed sum={total}")
assert K != zero(3)
assert 2 < 2 * 3 - 3
print("NONZERO-K CERTIFICATE OK over Q at source-range (d,m)=(3,2)")
