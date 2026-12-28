"""Exact F2 check for the simple-tensor/kernel-inclusion obstruction.

For x=(x0,x1), y=(y0,y1) in F2^2:
  A(x,y) = (x1*y0+x0*y1, x0*y0+x1*y1),
  B(x,y) = (x0+x1)*y0.
All arithmetic is modulo two.
"""

Vec = tuple[int, int]
vectors: tuple[Vec, ...] = ((0, 0), (1, 0), (0, 1), (1, 1))


def add(x: Vec, y: Vec) -> Vec:
    return (x[0] ^ y[0], x[1] ^ y[1])


def A(x: Vec, y: Vec) -> Vec:
    return ((x[1] & y[0]) ^ (x[0] & y[1]),
            (x[0] & y[0]) ^ (x[1] & y[1]))


def B(x: Vec, y: Vec) -> int:
    return (x[0] ^ x[1]) & y[0]


simple_zeros = [(x, y) for x in vectors for y in vectors if A(x, y) == (0, 0)]
assert all(B(x, y) == 0 for x, y in simple_zeros)

# The two pure tensors are e1⊗e0 and e0⊗e1.
e0, e1 = (1, 0), (0, 1)
left = add(A(e1, e0), A(e0, e1))
right = B(e1, e0) ^ B(e0, e1)
assert left == (0, 0)
assert right == 1
assert A(e1, e0) == A(e0, e1) == (1, 0)
assert B(e1, e0) == 1 and B(e0, e1) == 0
print(f"simple zero-locus inclusion verified ({len(simple_zeros)} simple zeros)")
print("A(e1,e0)=A(e0,e1)=(1,0), so their sum is zero in F2^2")
print("B(e1,e0)+B(e0,e1)=1: finite relation is not preserved")
print("TENSOR OBSTRUCTION CHECK OK")
