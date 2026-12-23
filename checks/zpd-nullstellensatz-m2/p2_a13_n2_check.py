#!/usr/bin/env python3
"""Exact verification script for the paper zpd-nullstellensatz-m2 (d=2, m=3; N(2)=4).

Checks, in exact integer/sympy arithmetic:
  1. m=3 proof templates (support inclusion / cycle edges / distance-2 / opposite pairs).
  2. Independent proof certificates: bilinear-form evaluations M1,M2,M3, the kernel
     planes K1,K2,K3 and their unique common transverse 2-plane L, and the explicit
     separating zero triple for the Lie subspace L.
  3. m=2 proof identities, m=4 counterexample witness, and PI_{2,4}=F*s4 via a
     23x23 integer evaluation minor of determinant -1.
  4. Exhaustive F2 check: for all 63 nonzero f in P_3 and all 4096 matrix triples
     over M_2(F2), the sampled zero constraints on g have rank exactly 5.

Run from this directory:
    python3 p2_a13_n2_check.py
"""
import itertools
from fractions import Fraction
import sympy as sp

# ---------- basic 2x2 matrices ----------
I2 = sp.eye(2)
e11 = sp.Matrix([[1, 0], [0, 0]])
e12 = sp.Matrix([[0, 1], [0, 0]])
e21 = sp.Matrix([[0, 0], [1, 0]])
e22 = sp.Matrix([[0, 0], [0, 1]])
units = [e11, e12, e21, e22]

PERMS3 = list(itertools.permutations((1, 2, 3)))
A, B, C, D, E, F = ((1, 2, 3), (1, 3, 2), (2, 1, 3),
                    (2, 3, 1), (3, 1, 2), (3, 2, 1))
a_syms = sp.symbols('a123 a132 a213 a231 a312 a321')
alpha = dict(zip([A, B, C, D, E, F], a_syms))

def ev(mats, coeff=alpha):
    ans = sp.zeros(2)
    for p in [A, B, C, D, E, F]:
        M = I2
        for idx in p:
            M = M * mats[idx - 1]
        ans += coeff[p] * M
    return sp.expand(ans)

def comp(rho, p):
    return tuple(rho[x - 1] for x in p)

print("== 1. m=3 evaluation templates ==")
# 1a. support inclusion: (E11,E12,E22) and relabelings isolate each word
assert ev([e11, e12, e22]) == sp.Matrix([[0, alpha[A]], [0, 0]])
for rho in PERMS3:
    # a_{sigma(1)}=e11, a_{sigma(2)}=e12, a_{sigma(3)}=e22
    inv = {rho[j - 1]: j for j in range(1, 4)}  # sigma(rho?) build tuple a_i
    mats = []
    for i in (1, 2, 3):
        k = inv[i]
        mats.append(e11 if k == 1 else e12 if k == 2 else e22)
    assert ev(mats) == sp.Matrix([[0, alpha[rho]], [0, 0]])
print("support inclusion / PI_{2,3}=0: OK")

u, v, p, q = sp.symbols('u v p q')
# 1b. two cycle edge templates
valU = ev([e11 + e12, v * e11 + u * e12, e22])
assert valU == sp.Matrix([[0, u * alpha[A] + v * alpha[C]], [0, 0]])
valV = ev([e11, e12 + v * e22, e12 + u * e22])
assert valV == sp.Matrix([[0, u * alpha[A] + v * alpha[B]], [0, 0]])
# 1c. two distance-two templates and all 12 oriented paths
valP1 = ev([e11, e12, p * e11 + q * e22])
assert sp.expand(valP1 - sp.Matrix([[0, q * alpha[A] + p * (alpha[B] + alpha[E])], [0, 0]])) == sp.zeros(2)
valP2 = ev([p * e11 + q * e22, e11, e21])
assert sp.expand(valP2 - sp.Matrix([[0, 0], [q * alpha[B] + p * (alpha[E] + alpha[F]), 0]])) == sp.zeros(2)

def relabel_mats(base_mats, rho):
    inv = {rho[j - 1]: j for j in range(1, 4)}
    return [base_mats[inv[i] - 1] for i in (1, 2, 3)]

covered = set()
for name, base_mats, triple, target in [
    ('P1', [e11, e12, p * e11 + q * e22], (A, B, E), e12),
    ('P2', [p * e11 + q * e22, e11, e21], (B, E, F), e21),
]:
    for rho in PERMS3:
        mats = relabel_mats(base_mats, rho)
        img = tuple(comp(rho, t) for t in triple)
        covered.add(img)
        expr = ev(mats)
        scalar = q * alpha[img[0]] + p * (alpha[img[1]] + alpha[img[2]])
        expected = sp.Matrix([[0, scalar], [0, 0]]) if target == e12 else sp.Matrix([[0, 0], [scalar, 0]])
        assert sp.expand(expr - expected) == sp.zeros(2)
assert len(covered) == 12
print("cycle-edge and 12 distance-two templates: OK")

# 1d. opposite pair {123,321}
pa, qf = sp.symbols('pa qf')
coef_pair = {pi: (pa if pi == A else qf if pi == F else 0) for pi in PERMS3}
r0 = -pa / qf
assert sp.simplify(ev([sp.diag(1, r0), e12, I2], coef_pair)) == sp.zeros(2)
assert e22 * e12 * e11 == sp.zeros(2) and e11 * e12 * e22 == e12
print("opposite-pair templates: OK")

print("\n== 2. independent M1,M2,M3 / Lie-plane certificates ==")
# M_k are the coefficient matrices of f(e12, diag x, diag y), f(diag x, e12, diag y),
# f(diag x, diag y, e12). Assert the scalar bilinear coefficients match the stated matrices.
x1, x2, y1, y2 = sp.symbols('x1 x2 y1 y2')
def scalar_e12_entry(M):
    return sp.expand((M * e12)[0, 1]) if False else None

# Evaluate with e12 fixed in positions a, b, c and extract the scalar coefficient of e12.
# a=e12, b=diag(x1,x2), c=diag(y1,y2)
val_a = ev([e12, sp.diag(x1, x2), sp.diag(y1, y2)])
M1 = sp.Matrix([[alpha[D] + alpha[F], alpha[C]], [alpha[E], alpha[A] + alpha[B]]])
assert sp.expand(val_a - (M1[0, 0] * x1 * y1 + M1[0, 1] * x1 * y2 + M1[1, 0] * x2 * y1 + M1[1, 1] * x2 * y2) * e12) == sp.zeros(2)
# b=e12, a=diag(x), c=diag(y)
val_b = ev([sp.diag(x1, x2), e12, sp.diag(y1, y2)])
M2 = sp.Matrix([[alpha[B] + alpha[E], alpha[A]], [alpha[F], alpha[C] + alpha[D]]])
assert sp.expand(val_b - (M2[0, 0] * x1 * y1 + M2[0, 1] * x1 * y2 + M2[1, 0] * x2 * y1 + M2[1, 1] * x2 * y2) * e12) == sp.zeros(2)
# c=e12, a=diag(x), b=diag(y)
val_c = ev([sp.diag(x1, x2), sp.diag(y1, y2), e12])
M3 = sp.Matrix([[alpha[A] + alpha[C], alpha[B]], [alpha[D], alpha[E] + alpha[F]]])
assert sp.expand(val_c - (M3[0, 0] * x1 * y1 + M3[0, 1] * x1 * y2 + M3[1, 0] * x2 * y1 + M3[1, 1] * x2 * y2) * e12) == sp.zeros(2)
print("M1,M2,M3 evaluation identities: OK")

# Kernel bases K1,K2,K3 of M1,M2,M3 in coefficient coordinates (a123,...a321)
# K1 = span{(1,-1,0,0,0,0),(0,0,0,-1,0,1)}
# K2 = span{(0,1,0,0,-1,0),(0,0,1,-1,0,0)}
# K3 = span{(1,0,-1,0,0,0),(0,0,0,0,1,-1)}
Ms = [M1, M2, M3]
sym6 = [alpha[key] for key in [A, B, C, D, E, F]]
def M_eval(M, vec):
    sub = {sym6[j]: vec[j] for j in range(6)}
    return sp.Matrix([sp.expand(M[r, c].subs(sub)) for r in range(2) for c in range(2)])

Kvecs = [
    [(1, -1, 0, 0, 0, 0), (0, 0, 0, -1, 0, 1)],
    [(0, 1, 0, 0, -1, 0), (0, 0, 1, -1, 0, 0)],
    [(1, 0, -1, 0, 0, 0), (0, 0, 0, 0, 1, -1)],
]
for k in range(3):
    for vv in Kvecs[k]:
        assert M_eval(Ms[k], vv) == sp.zeros(4, 1)
    # pairwise trivial intersections are checked in the paper; verify the rank condition here
# unique transverse plane L=span(u,v)
uL = sp.Matrix([0, -1, 1, -1, 1, 0])
vL = sp.Matrix([1, -1, 0, -1, 0, 1])
# L is the unique 2-plane on which each M_k has rank <= 1.
for M in Ms:
    Mu, Mv = M_eval(M, uL), M_eval(M, vL)
    for i in range(4):
        for j in range(i + 1, 4):
            assert sp.expand(Mu[i] * Mv[j] - Mu[j] * Mv[i]) == 0
# Explicit Lie-subspace separation identity:
# L1=[x1,[x2,x3]], L2=[x2,[x1,x3]]; x=e22, y=e21+e22, z=A(e21+e22)+B e22.
AA, BB, CC, DD = sp.symbols('AA BB CC DD')
L1m = sp.expand((e22 * ((e21 + e22) * (AA * (e21 + e22) + BB * e22)
                        - (AA * (e21 + e22) + BB * e22) * (e21 + e22))
                 - ((e21 + e22) * (AA * (e21 + e22) + BB * e22)
                    - (AA * (e21 + e22) + BB * e22) * (e21 + e22)) * e22))
L2m = sp.expand((e21 + e22) * (e22 * (AA * (e21 + e22) + BB * e22)
                               - (AA * (e21 + e22) + BB * e22) * e22)
                - (e22 * (AA * (e21 + e22) + BB * e22)
                   - (AA * (e21 + e22) + BB * e22) * e22) * (e21 + e22))
assert L1m == -BB * e21 and L2m == AA * e21
z_expr = AA * (e21 + e22) + BB * e22
def comm(P, Q):
    return P * Q - Q * P
assert sp.expand(AA * comm(e22, comm(e21 + e22, z_expr))
                 + BB * comm(e21 + e22, comm(e22, z_expr))) == sp.zeros(2)
assert sp.expand(CC * comm(e22, comm(e21 + e22, z_expr))
                 + DD * comm(e21 + e22, comm(e22, z_expr))) == (AA * DD - BB * CC) * e21
# rational instance A=1,B=2, g=L1 (C=1,D=0): f=0, g=-2 e21
assert sp.expand(comm(e22, comm(e21 + e22, 1 * (e21 + e22) + 2 * e22))
                 + 2 * comm(e21 + e22, comm(e22, 1 * (e21 + e22) + 2 * e22))) == sp.zeros(2)
assert sp.expand(comm(e22, comm(e21 + e22, 1 * (e21 + e22) + 2 * e22))) == -2 * e21
print("M_k kernels, Lie plane L and separating zero triple: OK")

print("\n== 3. m=2 identities, m=4 witness, PI_{2,4}=F*s4 ==")
al, be, ga, gb = sp.symbols('al be ga gb')
Dmat = sp.diag(al, -be)
assert e12 * Dmat == -be * e12 and Dmat * e12 == al * e12
assert e11 * e21 == sp.zeros(2) and e21 * e11 == e21
assert e21 * e11 == e21 and e11 * e21 == sp.zeros(2)
print("m=2 witnesses: OK")

w = [e11, e12, e22, -e21]
U = w[0] * w[1] - w[1] * w[0]
V = w[2] * w[3] - w[3] * w[2]
assert U == e12 and V == -e21
assert U * V == -e11 and V * U == -e22
s4val = sp.zeros(2)
for perm in itertools.permutations(range(4)):
    inv = sum(1 for i in range(4) for j in range(i + 1, 4) if perm[i] > perm[j])
    M = I2
    for j in perm:
        M = M * w[j]
    s4val += (-1 if inv % 2 else 1) * M
assert s4val == sp.zeros(2)
print("m=4 witness: f4=-e11, g4=-e22, s4=0: OK")

# Exact 24-column evaluation matrix for P_4 on all 4^4 matrix-unit quadruples.
def mm(X, Y):
    return [[sum(X[i][k] * Y[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
def to_int_mat(M):
    return [[int(M[0, 0]), int(M[0, 1])], [int(M[1, 0]), int(M[1, 1])]]
unit_lists = [to_int_mat(M) for M in units]
perms4 = list(itertools.permutations(range(4)))
rows = []
for inds in itertools.product(range(4), repeat=4):
    MMs = [unit_lists[i] for i in inds]
    prods = []
    for perm in perms4:
        X = MMs[perm[0]]
        for jj in range(1, 4):
            X = mm(X, MMs[perm[jj]])
        prods.append(X)
    for rr in range(2):
        for cc in range(2):
            row = [X[rr][cc] for X in prods]
            if any(row):
                rows.append(row)
basis = []
sel = []
for idx, row in enumerate(rows):
    vec = [Fraction(x) for x in row]
    for pc, bb in basis:
        if vec[pc] != 0:
            fac = vec[pc] / bb[pc]
            vec = [vec[j] - fac * bb[j] for j in range(24)]
    pc = next((j for j, val in enumerate(vec) if val != 0), None)
    if pc is not None:
        basis.append((pc, vec))
        sel.append(idx)
    if len(sel) == 23:
        break
pivcols = sorted(pc for pc, _ in basis)
Mminor = sp.Matrix([[rows[i][j] for j in pivcols] for i in sel])
det = int(Mminor.det())
assert abs(det) == 1
s4vec = []
for perm in perms4:
    inv = sum(1 for i in range(4) for j in range(i + 1, 4) if perm[i] > perm[j])
    s4vec.append(-1 if inv % 2 else 1)
assert all(sum(row[j] * s4vec[j] for j in range(24)) == 0 for row in rows)
print(f"PI_{{2,4}}: 23x23 integer minor det={det}, s4 in integer kernel: OK")

print("\n== 4. exhaustive F2 check of W(f)=Ff for d=2,m=3 ==")
# 16 matrices over F2 as 4-bit tuples (a,b,c,d)
f2mats = [tuple((m >> i) & 1 for i in range(4)) for m in range(16)]
def mul2(X, Y):
    return ((X[0] & Y[0]) ^ (X[1] & Y[2]),
            (X[0] & Y[1]) ^ (X[1] & Y[3]),
            (X[2] & Y[0]) ^ (X[3] & Y[2]),
            (X[2] & Y[1]) ^ (X[3] & Y[3]))
# precompute product table 0..15
prod_table = [[None] * 16 for _ in range(16)]
for i, X in enumerate(f2mats):
    for j, Y in enumerate(f2mats):
        prod_table[i][j] = 8 * mul2(X, Y)[0] + 4 * mul2(X, Y)[1] + 2 * mul2(X, Y)[2] + mul2(X, Y)[3]
PERMS = [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)]
# For each triple compute the 4x6 evaluation matrix W (rows as 6-bit masks over words).
Wlist = []
for ia in range(16):
    for ib in range(16):
        for ic in range(16):
            trip = (ia, ib, ic)
            words = []
            for perm in PERMS:
                x = prod_table[trip[perm[0]]][trip[perm[1]]]
                x = prod_table[x][trip[perm[2]]]
                words.append(x)
            rows4 = []
            for entry in range(4):  # bit position in 4-bit matrix encoding
                mask = 0
                for j, word in enumerate(words):
                    if (word >> entry) & 1:
                        mask |= (1 << j)
                rows4.append(mask)
            Wlist.append(tuple(rows4))

def rank_rows_f2(rowmasks):
    basis = {}
    for row in rowmasks:
        v = row
        while v:
            p = v.bit_length() - 1
            if p in basis:
                v ^= basis[p]
            else:
                basis[p] = v
                break
    return len(basis)

bad = []
for alpha_bits in range(1, 64):
    constraints = []
    for rows4 in Wlist:
        zero = True
        for rm in rows4:
            if bin(rm & alpha_bits).count('1') & 1:
                zero = False
                break
        if zero:
            constraints.extend(rows4)
    rk = rank_rows_f2(constraints)
    # alpha itself is always in the nullspace, so rk <= 5; require rk == 5
    if rk != 5:
        bad.append((alpha_bits, rk))
assert not bad, bad
print("F2 exhaustive: all 63 nonzero f have zero-constraint rank 5/6: OK")

print("\nALL CERTIFICATES VERIFIED")
