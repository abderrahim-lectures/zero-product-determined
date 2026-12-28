"""Exact two-path sanity check for the word-orthogonal expansion.

Over M_3, the tuples (E01,E11) and (E02,E21) have only the identity
word nonzero.  Both evaluate to E01, while every mixed word vanishes.
Their tensor difference has rank two, hence is not a pure tensor.
"""
from itertools import product

N = 3
ZERO = [[0] * N for _ in range(N)]


def mu(a, b):
    return [[int(i == a and j == b) for j in range(N)] for i in range(N)]


def add(*xs):
    return [[sum(x[i][j] for x in xs) for j in range(N)] for i in range(N)]


def scale(c, x):
    return [[c * a for a in row] for row in x]


def mul(x, y):
    return [[sum(x[i][k] * y[k][j] for k in range(N)) for j in range(N)]
            for i in range(N)]


def is_zero(x):
    return all(a == 0 for row in x for a in row)


v = [(mu(0, 1), mu(1, 1)), (mu(0, 2), mu(2, 1))]
c = (1, -1)
# Weight coordinate zero; coordinate one is unweighted.
z = (add(scale(c[0], v[0][0]), scale(c[1], v[1][0])),
     add(v[0][1], v[1][1]))

mixed = 0
for s in product((0, 1), repeat=2):
    if s[0] == s[1]:
        continue
    for swap in (False, True):
        x = (scale(c[s[0]], v[s[0]][0]), v[s[1]][1])
        word = mul(x[1], x[0]) if swap else mul(x[0], x[1])
        assert is_zero(word), (s, swap, word)
        mixed += 1

# Check the expansion for every coefficient pair in {-1,0,1}.
pairs = list(product((-1, 0, 1), repeat=2))
for coeff in pairs:
    def eval_pm(x):
        return add(scale(coeff[0], mul(x[0], x[1])),
                   scale(coeff[1], mul(x[1], x[0])))
    lhs = eval_pm(z)
    rhs = add(scale(c[0], eval_pm(v[0])), scale(c[1], eval_pm(v[1])))
    assert lhs == rhs, (coeff, lhs, rhs)

# Flatten the two pure tensor summands into 9x9 matrices.
def outer(x, y):
    return [[x[a][b] * y[c][d] for c in range(N) for d in range(N)]
            for a in range(N) for b in range(N)]


tensor = [[outer(*v[0])[i][j] - outer(*v[1])[i][j]
           for j in range(N * N)] for i in range(N * N)]
nonzero_positions = [(i, j) for i in range(N * N) for j in range(N * N)
                     if tensor[i][j] != 0]
assert len(nonzero_positions) == 2
# Two nonzero entries in distinct rows and columns imply rank two.
(i0, j0), (i1, j1) = nonzero_positions
assert i0 != i1 and j0 != j1
print(f"mixed word certificates checked: {mixed}")
print(f"weighted expansion checked for {len(pairs)} coefficient pairs")
print("tensor difference has rank 2: genuinely non-pure")
