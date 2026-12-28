#!/usr/bin/env python3
"""Independently check the canonical mask-0x6 certificate data over F2.

The certificate data live in `mask6_data.json`, extracted verbatim from the
`table1` definition in `lean/Research/Zpd/F2NegTableData1Core.lean`.  This is
an exact external cross-check, not a replacement for the Lean kernel proof.
It uses no external witness file and no third-party packages.
"""
from itertools import product, permutations
from pathlib import Path
import json
import sys

sys.set_int_max_str_digits(20000)

HERE = Path(__file__).resolve().parent
DATA = json.loads((HERE / "mask6_data.json").read_text())

MASK = DATA["mask"]
COEFF = DATA["coeff"]
SUPP = DATA["support"]
X = [tuple(row) for row in DATA["X"]]
Y = tuple(DATA["Y"])
C = sum(1 << i for i, bit in enumerate(DATA["C"]) if bit)
FACTORS = int(DATA["factors"])
WORDS = list(permutations(range(4)))

assert MASK == 6
assert len(COEFF) == 24 and len(WORDS) == 24
assert sum(1 << i for i, bit in enumerate(COEFF) if bit) == MASK

# Binary 2x2 matrices are packed as four bits in entry order 00,01,10,11.
def mm(a, b):
    a00, a01, a10, a11 = [(a >> i) & 1 for i in range(4)]
    b00, b01, b10, b11 = [(b >> i) & 1 for i in range(4)]
    return ((a00*b00 ^ a01*b10) |
            ((a00*b01 ^ a01*b11) << 1) |
            ((a10*b00 ^ a11*b10) << 2) |
            ((a10*b01 ^ a11*b11) << 3))

def eval4(xs):
    out = 0
    for c, w in zip(COEFF, WORDS):
        if c:
            out ^= mm(mm(mm(xs[w[0]], xs[w[1]]), xs[w[2]]), xs[w[3]])
    return out

def mon(q, xs):
    ds = [(q // (4 ** (3-s))) % 4 for s in range(4)]
    return ((xs[0] >> ds[0]) & (xs[1] >> ds[1]) &
            (xs[2] >> ds[2]) & (xs[3] >> ds[3]) & 1)

def phi(xs):
    return sum(mon(q, xs) for q in SUPP) & 1

def rank(rows):
    rows = list(rows)
    piv = []
    for col in range(4):
        k = next((k for k in range(len(piv), len(rows)) if (rows[k] >> col) & 1), None)
        if k is None:
            continue
        rows[len(piv)], rows[k] = rows[k], rows[len(piv)]
        for j in range(len(rows)):
            if j != len(piv) and ((rows[j] >> col) & 1):
                rows[j] ^= rows[len(piv)]
        piv.append(col)
    return len(piv)

zeros = 0
for xs in product(range(16), repeat=4):
    if eval4(xs) == 0:
        zeros += 1
        assert phi(xs) == 0, ('zero-preservation failure', xs)
assert zeros == 34432, zeros
assert [phi(x) for x in X] == [0, 0, 0, 0]
assert phi(Y) == 1
outs = [eval4(x) for x in X]
assert rank(outs) == 4
relation = 0
for i in range(4):
    if (C >> i) & 1:
        relation ^= outs[i]
assert relation == eval4(Y)

for a, b, d in product(range(16), repeat=3):
    u = (FACTORS >> (4 * (a * 256 + b * 16 + d))) & 15
    for r in range(4):
        lhs = sum(((u >> s) & 1) * ((eval4((a, b, d, 1 << r)) >> s) & 1)
                  for s in range(4)) & 1
        rhs = phi((a, b, d, 1 << r))
        assert lhs == rhs, ('row-factor failure', a, b, d, r, u, lhs, rhs)

print('P136 MASK 0x6 EXACT DATA CHECKS PASSED')
print(f'zeros={zeros}; support={SUPP}; output-rank=4; row-factors=4096; factor-bits={FACTORS.bit_length()}')
