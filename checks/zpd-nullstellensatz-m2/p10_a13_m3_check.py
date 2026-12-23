#!/usr/bin/env python3
"""Exact verification script for results/p10-a13-m3.md.

Verifies, in exact integer / SymPy / finite-field arithmetic:
  1. Symbolic embedding identity M_2(F) -> M_3(F), A -> diag(A,0), and
     support isolation / PI_{3,3}=0 on M_3 by matrix units.
  2. Exhaustive F_2 check for all 63 nonzero f in P_3 over M_3^3 (rows from
     the embedded M_2(F_2) triples): every zero-constraint span has rank 5/6.
  3. Exhaustive F_3 check for all 364 projective coefficient classes in P_3
     over M_3^3 (rows from embedded M_2(F_3) triples, 81^3 triples in
     deterministic order): every class reaches rank 5/6.
  4. Exact Q check for all 364 projective {-1,0,1}-coefficient classes,
     using integer triples with entries in {-1,0,1}; witness rows are
     re-ranked exactly over Q with Fractions.
  5. Special matrix families in M_3: matrix units (all 729 triples, all 364
     classes), symbolic diagonals, rank-one matrices, companion matrices,
     scalar matrices.
  6. Degree-4 wall tests for M_3: the d=2 counterexample pair f4,g4 fails on
     M_3 (explicit witness), s4 is nonzero on M_3 (so PI_{3,4}=0 follows
     from PI_{2,4}=F s4), matrix-unit rank 23 certificates for named
     degree-4 polynomials, and exact modular/Q zero-generation tests for a
     deterministic suite of degree-4 coefficient vectors.

Run from the repository root:
    python3 results/scripts/p10_a13_m3_check.py
"""
import itertools
import random
import time
from collections import Counter
from fractions import Fraction

import numpy as np
import sympy as sp

PERMS3 = list(itertools.permutations((0, 1, 2)))   # 123,132,213,231,312,321
PERMS4 = list(itertools.permutations((0, 1, 2, 3)))
P = 1000003  # auxiliary large prime; determinant nonzero mod P => nonzero over Q


# ----------------------------------------------------------------------------
# small exact linear algebra helpers
# ----------------------------------------------------------------------------
def gf_rank(rows, p):
    """Rank over F_p of a list of integer rows."""
    if not rows:
        return 0
    A = [[int(x) % p for x in r] for r in rows]
    m = len(A)
    n = len(A[0])
    rank = 0
    for c in range(n):
        pr = None
        for i in range(rank, m):
            if A[i][c]:
                pr = i
                break
        if pr is None:
            continue
        A[rank], A[pr] = A[pr], A[rank]
        inv = pow(A[rank][c], p - 2, p)
        row = A[rank]
        for j in range(c, n):
            row[j] = row[j] * inv % p
        for i in range(m):
            if i != rank and A[i][c]:
                f = A[i][c]
                Ai = A[i]
                for j in range(c, n):
                    Ai[j] = (Ai[j] - f * row[j]) % p
        rank += 1
        if rank == n:
            break
    return rank


def exact_rank_Q(rows):
    """Exact rank over Q of a small integer/rational matrix (Fractions)."""
    if not rows:
        return 0
    A = [[Fraction(x) for x in r] for r in rows]
    m = len(A)
    n = len(A[0])
    rank = 0
    for c in range(n):
        pr = None
        for i in range(rank, m):
            if A[i][c] != 0:
                pr = i
                break
        if pr is None:
            continue
        A[rank], A[pr] = A[pr], A[rank]
        piv = A[rank][c]
        A[rank] = [x / piv for x in A[rank]]
        for i in range(m):
            if i != rank and A[i][c] != 0:
                f = A[i][c]
                A[i] = [A[i][j] - f * A[rank][j] for j in range(n)]
        rank += 1
        if rank == n:
            break
    return rank


# ----------------------------------------------------------------------------
# 1. symbolic embedding and support isolation
# ----------------------------------------------------------------------------
def sym_f(mats, coeffs, perms):
    """Evaluate multilinear f with coefficient list coeffs on sympy matrices."""
    n = mats[0].shape[0]
    out = sp.zeros(n, n)
    for perm, c in zip(perms, coeffs):
        M = sp.eye(n)
        for idx in perm:
            M = M * mats[idx]
        out += c * M
    return sp.expand(out)


print("== 1. symbolic embedding M_2 -> M_3 and support isolation ==")
alpha_syms = sp.symbols('a123 a132 a213 a231 a312 a321')
A2 = sp.Matrix(2, 2, sp.symbols('A11 A12 A21 A22'))
B2 = sp.Matrix(2, 2, sp.symbols('B11 B12 B21 B22'))
C2 = sp.Matrix(2, 2, sp.symbols('C11 C12 C21 C22'))


def emb(M2):
    """Block embedding A -> diag(A,0) into M_3."""
    return sp.Matrix([
        [M2[0, 0], M2[0, 1], 0],
        [M2[1, 0], M2[1, 1], 0],
        [0, 0, 0],
    ])


lhs = sym_f([emb(A2), emb(B2), emb(C2)], alpha_syms, PERMS3)
rhs = emb(sym_f([A2, B2, C2], alpha_syms, PERMS3))
assert sp.expand(lhs - rhs) == sp.zeros(3, 3)
print("embedding identity f(diag(A,0),diag(B,0),diag(C,0)) = diag(f(A,B,C),0): OK")

E11 = sp.Matrix([[1, 0, 0], [0, 0, 0], [0, 0, 0]])
E12 = sp.Matrix([[0, 1, 0], [0, 0, 0], [0, 0, 0]])
E22 = sp.Matrix([[0, 0, 0], [0, 1, 0], [0, 0, 0]])
for sigma in PERMS3:
    # a_{sigma(1)}=E11, a_{sigma(2)}=E12, a_{sigma(3)}=E22
    mats = [None, None, None]
    for pos, var_idx in enumerate(sigma):
        mats[var_idx] = [E11, E12, E22][pos]
    val = sym_f(mats, alpha_syms, PERMS3)
    which = PERMS3.index(sigma)
    target = sp.zeros(3, 3)
    target[0, 1] = alpha_syms[which]
    assert val == target
print("support isolation on M_3: six matrix-unit tuples give alpha_sigma E12: OK")
print("PI_{3,3}=0 follows; support inclusion also follows: OK")


# ----------------------------------------------------------------------------
# 2. exhaustive F_2 over all 63 nonzero coefficient vectors, embedded M_2 triples
# ----------------------------------------------------------------------------
print("\n== 2. exhaustive F_2 check for M_3 (embedded M_2 triples) ==")
# 2x2 matrices over F2 as 4-tuples (a,b,c,d); index 0..15
mats2_f2 = [(a, b, c, d) for a in (0, 1) for b in (0, 1)
            for c in (0, 1) for d in (0, 1)]
idx2_f2 = {m: i for i, m in enumerate(mats2_f2)}


def mul2_f2(A, B):
    a, b, c, d = A
    e, f, g, h = B
    return ((a * e + b * g) % 2, (a * f + b * h) % 2,
            (c * e + d * g) % 2, (c * f + d * h) % 2)


mul2_f2_tab = [[idx2_f2[mul2_f2(A, B)] for B in mats2_f2] for A in mats2_f2]
entries2_f2 = [list(m) for m in mats2_f2]


def add_row_f2(basis, row):
    v = row
    for piv in sorted(basis):
        if (v >> piv) & 1:
            v ^= basis[piv]
    if v:
        piv = v.bit_length() - 1
        basis[piv] = v
        return True
    return False


bases_f2 = [[] for _ in range(64)]  # indexed by 6-bit alpha; use list of piv:row? simpler dict
bases_f2 = [dict() for _ in range(64)]
for ia in range(16):
    for ib in range(16):
        for ic in range(16):
            w0 = mul2_f2_tab[mul2_f2_tab[ia][ib]][ic]
            w1 = mul2_f2_tab[mul2_f2_tab[ia][ic]][ib]
            w2 = mul2_f2_tab[mul2_f2_tab[ib][ia]][ic]
            w3 = mul2_f2_tab[mul2_f2_tab[ib][ic]][ia]
            w4 = mul2_f2_tab[mul2_f2_tab[ic][ia]][ib]
            w5 = mul2_f2_tab[mul2_f2_tab[ic][ib]][ia]
            ws = (w0, w1, w2, w3, w4, w5)
            rows = []
            for e in range(4):
                mask = 0
                for s, w in enumerate(ws):
                    if entries2_f2[w][e]:
                        mask |= 1 << s
                rows.append(mask)
            if not any(rows):
                continue
            for alpha_bits in range(1, 64):
                if all((bin(r & alpha_bits).count('1') % 2) == 0 for r in rows):
                    for r in rows:
                        add_row_f2(bases_f2[alpha_bits], r)
for alpha_bits in range(1, 64):
    assert len(bases_f2[alpha_bits]) == 5, (alpha_bits, len(bases_f2[alpha_bits]))
print("F2: all 63 nonzero coefficient vectors have zero-row rank 5/6: OK")


# ----------------------------------------------------------------------------
# 3. exhaustive F_3 over all 364 projective coefficient classes, embedded M_2 triples
# ----------------------------------------------------------------------------
print("\n== 3. exhaustive F_3 check for M_3 (embedded M_2 triples) ==")
mats2_f3 = [(a, b, c, d) for a in range(3) for b in range(3)
            for c in range(3) for d in range(3)]
idx2_f3 = {m: i for i, m in enumerate(mats2_f3)}


def mul2_f3(A, B):
    a, b, c, d = A
    e, f, g, h = B
    return ((a * e + b * g) % 3, (a * f + b * h) % 3,
            (c * e + d * g) % 3, (c * f + d * h) % 3)


mul2_f3_tab = [[idx2_f3[mul2_f3(A, B)] for B in mats2_f3] for A in mats2_f3]
entries2_f3 = [list(m) for m in mats2_f3]
alphas_f3 = []
for v in itertools.product(range(3), repeat=6):
    if all(x == 0 for x in v):
        continue
    for x in v:
        if x:
            if x == 1:
                alphas_f3.append(v)
            break
alpha3_idx = {a: i for i, a in enumerate(alphas_f3)}
N3 = len(alphas_f3)  # 364


def canon_f3(v):
    for x in v:
        if x % 3:
            inv = 1 if x % 3 == 1 else 2
            return tuple((y * inv) % 3 for y in v)
    return None


def kernel_lines_f3(rows):
    A = [list(r) for r in rows]
    piv = []
    r = 0
    for c in range(6):
        pr = None
        for i in range(r, 4):
            if A[i][c] % 3:
                pr = i
                break
        if pr is None:
            continue
        A[r], A[pr] = A[pr], A[r]
        inv = 1 if A[r][c] % 3 == 1 else 2
        A[r] = [(x * inv) % 3 for x in A[r]]
        for i in range(4):
            if i != r and A[i][c] % 3:
                f = A[i][c]
                A[i] = [(A[i][j] - f * A[r][j]) % 3 for j in range(6)]
        piv.append(c)
        r += 1
        if r == 4:
            break
    free = [c for c in range(6) if c not in piv]
    if not free:
        return []
    lines = []
    seen = set()
    for vals in itertools.product(range(3), repeat=len(free)):
        if all(v == 0 for v in vals):
            continue
        v = [0] * 6
        for c, val in zip(free, vals):
            v[c] = val
        for i, c in enumerate(piv):
            v[c] = (-sum(A[i][f] * v[f] for f in free)) % 3
        cvec = canon_f3(tuple(x % 3 for x in v))
        if cvec not in seen:
            seen.add(cvec)
            lines.append(alpha3_idx[cvec])
    return lines


bases_f3 = [dict() for _ in range(N3)]
ranks_f3 = [0] * N3
done_f3 = [False] * N3
remaining_f3 = [N3]


def add_rows_f3(aid, rows):
    if done_f3[aid]:
        return
    B = bases_f3[aid]
    rk = ranks_f3[aid]
    for r0 in rows:
        v = [x % 3 for x in r0]
        for piv in sorted(B):
            if v[piv] % 3:
                f = v[piv] % 3
                bv = B[piv]
                v = [(v[j] - f * bv[j]) % 3 for j in range(6)]
        for i, x in enumerate(v):
            if x % 3:
                inv = 1 if x % 3 == 1 else 2
                B[i] = [(y * inv) % 3 for y in v]
                rk += 1
                break
        if rk >= 5:
            break
    ranks_f3[aid] = rk
    if rk >= 5 and not done_f3[aid]:
        done_f3[aid] = True
        remaining_f3[0] -= 1


t0 = time.time()
triples_f3 = 0
for ia in range(81):
    if remaining_f3[0] == 0:
        break
    for ib in range(81):
        if remaining_f3[0] == 0:
            break
        for ic in range(81):
            triples_f3 += 1
            w0 = mul2_f3_tab[mul2_f3_tab[ia][ib]][ic]
            w1 = mul2_f3_tab[mul2_f3_tab[ia][ic]][ib]
            w2 = mul2_f3_tab[mul2_f3_tab[ib][ia]][ic]
            w3 = mul2_f3_tab[mul2_f3_tab[ib][ic]][ia]
            w4 = mul2_f3_tab[mul2_f3_tab[ic][ia]][ib]
            w5 = mul2_f3_tab[mul2_f3_tab[ic][ib]][ia]
            ws = (w0, w1, w2, w3, w4, w5)
            rows = [tuple(entries2_f3[w][e] for w in ws) for e in range(4)]
            if not any(any(x % 3 for x in r) for r in rows):
                continue
            for aid in kernel_lines_f3(rows):
                add_rows_f3(aid, rows)
            if remaining_f3[0] == 0:
                break
assert remaining_f3[0] == 0, remaining_f3[0]
assert all(r == 5 for r in ranks_f3)
print(f"F3: all 364 projective classes have zero-row rank 5/6 "
      f"(stopped after {triples_f3} triples, {time.time()-t0:.2f}s): OK")


# ----------------------------------------------------------------------------
# 4. exact Q check for all 364 {-1,0,1} projective classes, embedded M_2 triples
# ----------------------------------------------------------------------------
print("\n== 4. exact Q check for all 364 {-1,0,1} classes ==")
mats_q = [(a, b, c, d) for a in (-1, 0, 1) for b in (-1, 0, 1)
          for c in (-1, 0, 1) for d in (-1, 0, 1)]


def mul2_q(A, B):
    a, b, c, d = A
    e, f, g, h = B
    return (a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h)


pairmul_q = [[mul2_q(A, B) for B in mats_q] for A in mats_q]
entries2_q = [list(m) for m in mats_q]
alphas_q = []
for v in itertools.product((-1, 0, 1), repeat=6):
    if all(x == 0 for x in v):
        continue
    for x in v:
        if x:
            if x > 0:
                alphas_q.append(v)
            break
assert len(alphas_q) == 364
Amat_q = np.array(alphas_q, dtype=np.int64)
NQ = len(alphas_q)
bases_q = [dict() for _ in range(NQ)]
ranks_q = [0] * NQ
witness_q = [[] for _ in range(NQ)]
done_q = np.zeros(NQ, dtype=bool)
remaining_q = [NQ]


def add_rows_q(aids, rows):
    for aid in aids:
        if done_q[aid]:
            continue
        B = bases_q[aid]
        rk = ranks_q[aid]
        for r in rows:
            v = [int(x) % P for x in r]
            for piv in sorted(B):
                if v[piv]:
                    f = v[piv]
                    bv = B[piv]
                    for j in range(piv, 6):
                        v[j] = (v[j] - f * bv[j]) % P
            for i in range(6):
                if v[i]:
                    inv = pow(v[i], P - 2, P)
                    B[i] = [x * inv % P for x in v]
                    rk += 1
                    witness_q[aid].append(tuple(r))
                    break
            if rk >= 5:
                break
        ranks_q[aid] = rk
        if rk >= 5 and not done_q[aid]:
            done_q[aid] = True
            remaining_q[0] -= 1


t0 = time.time()
triples_q = 0
for ia in range(81):
    if remaining_q[0] == 0:
        break
    for ib in range(81):
        if remaining_q[0] == 0:
            break
        for ic in range(81):
            triples_q += 1
            A = mats_q[ia]
            B = mats_q[ib]
            C = mats_q[ic]
            ws = (mul2_q(pairmul_q[ia][ib], C),
                  mul2_q(pairmul_q[ia][ic], B),
                  mul2_q(pairmul_q[ib][ia], C),
                  mul2_q(pairmul_q[ib][ic], A),
                  mul2_q(pairmul_q[ic][ia], B),
                  mul2_q(pairmul_q[ic][ib], A))
            rows = [tuple(w[e] for w in ws) for e in range(4)]
            if all(all(x == 0 for x in r) for r in rows):
                continue
            R = np.array(rows, dtype=np.int64)
            dots = Amat_q @ R.T
            mask = (dots == 0).all(axis=1)
            aids = np.nonzero(mask)[0]
            if len(aids):
                add_rows_q(aids, rows)
            if remaining_q[0] == 0:
                break
assert remaining_q[0] == 0, (remaining_q[0], triples_q)
for aid in range(NQ):
    assert exact_rank_Q(witness_q[aid]) == 5, (aid, alphas_q[aid])
    # every witness row is orthogonal to alpha over Z
    for r in witness_q[aid]:
        assert sum(alphas_q[aid][j] * r[j] for j in range(6)) == 0
print(f"Q: all 364 projective {{-1,0,1}} classes have exact zero-row rank 5/6 "
      f"(stopped after {triples_q} triples, {time.time()-t0:.2f}s): OK")


# ----------------------------------------------------------------------------
# 5. special M_3 matrix families
# ----------------------------------------------------------------------------
print("\n== 5. special matrix families in M_3 ==")


def mul3(A, B):
    return (
        A[0] * B[0] + A[1] * B[3] + A[2] * B[6],
        A[0] * B[1] + A[1] * B[4] + A[2] * B[7],
        A[0] * B[2] + A[1] * B[5] + A[2] * B[8],
        A[3] * B[0] + A[4] * B[3] + A[5] * B[6],
        A[3] * B[1] + A[4] * B[4] + A[5] * B[7],
        A[3] * B[2] + A[4] * B[5] + A[5] * B[8],
        A[6] * B[0] + A[7] * B[3] + A[8] * B[6],
        A[6] * B[1] + A[7] * B[4] + A[8] * B[7],
        A[6] * B[2] + A[7] * B[5] + A[8] * B[8],
    )


def wordmats3(A, B, C):
    AB = mul3(A, B)
    AC = mul3(A, C)
    BA = mul3(B, A)
    BC = mul3(B, C)
    CA = mul3(C, A)
    CB = mul3(C, B)
    return (mul3(AB, C), mul3(AC, B), mul3(BA, C),
            mul3(BC, A), mul3(CA, B), mul3(CB, A))


def U3(i, j):
    v = [0] * 9
    v[i * 3 + j] = 1
    return tuple(v)


# symbolic diagonal matrices
x1, x2, x3, y1, y2, y3, z1, z2, z3 = sp.symbols('x1 x2 x3 y1 y2 y3 z1 z2 z3')
Dx = sp.diag(x1, x2, x3)
Dy = sp.diag(y1, y2, y3)
Dz = sp.diag(z1, z2, z3)
prod_diag = sp.diag(x1 * y1 * z1, x2 * y2 * z2, x3 * y3 * z3)
for perm in PERMS3:
    M = sp.eye(3)
    for idx in perm:
        M = M * [Dx, Dy, Dz][idx]
    assert sp.expand(M - prod_diag) == sp.zeros(3, 3)
f_diag = sym_f([Dx, Dy, Dz], alpha_syms, PERMS3)
assert sp.expand(f_diag - sum(alpha_syms) * prod_diag) == sp.zeros(3, 3)
print("symbolic diagonal matrices: all six words equal diag(x_i y_i z_i): OK")

# integer families
fam_units = [U3(i, j) for i in range(3) for j in range(3)]
vecs_rank1 = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0)]
fam_rank1 = [tuple(u[r] * v[c] for r in range(3) for c in range(3))
             for u in vecs_rank1 for v in vecs_rank1]
fam_companion = []
for t in (-2, -1, 0, 1, 2):
    fam_companion.append((0, 0, t, 1, 0, 0, 0, 1, 0))
    fam_companion.append((0, 1, 0, 0, 0, 1, t, 0, 0))
fam_scalar = []
for t in (-2, -1, 0, 1, 2):
    v = [0] * 9
    v[0] = v[4] = v[8] = t
    fam_scalar.append(tuple(v))

fam_triples = {}
for name, fam in [('matrix_units', fam_units), ('rank_one', fam_rank1),
                  ('companion', fam_companion), ('scalar', fam_scalar)]:
    lst = [wordmats3(A, B, C) for A, B, C in itertools.product(fam, repeat=3)]
    fam_triples[name] = lst
    print(f"  {name}: {len(fam)} matrices, {len(lst)} triples precomputed")


def family_rank(alpha, triples):
    rows = []
    for words in triples:
        val = [0] * 9
        for s, c in enumerate(alpha):
            if c:
                W = words[s]
                for k in range(9):
                    val[k] += c * W[k]
        if all(x == 0 for x in val):
            for e in range(9):
                row = tuple(words[s][e] for s in range(6))
                if any(row):
                    assert sum(alpha[s] * row[s] for s in range(6)) == 0
                    rows.append(row)
    rows = list(dict.fromkeys(rows))
    return gf_rank(rows, P)


# all 364 Q classes, matrix-unit zeros only
t0 = time.time()
mu_dist = Counter(family_rank(a, fam_triples['matrix_units']) for a in alphas_q)
print(f"  matrix-unit zeros alone over all 364 Q classes: rank distribution {dict(sorted(mu_dist.items()))} ({time.time()-t0:.2f}s)")
assert max(mu_dist) == 5 and sum(mu_dist.values()) == 364

# selected representative coefficient vectors
selected = {}
for i in range(6):
    a = [0] * 6
    a[i] = 1
    selected[f'basis_{i}'] = tuple(a)
selected['cyclic_123+231+312'] = (1, 0, 0, 0, 1, 1)
selected['cyclic_alt'] = (1, 0, 0, 0, -1, 1)
selected['sym_all_ones'] = (1, 1, 1, 1, 1, 1)
selected['gencomm'] = tuple(
    {PERMS3[0]: 1, PERMS3[5]: -1}.get(p, 0) for p in PERMS3)
selected['Lie_1'] = (1, -1, 0, -1, 0, 1)
selected['Lie_2'] = (0, -1, 1, 1, -1, 0)
rng = random.Random(3)
for k in range(4):
    selected[f'rand_{k}'] = tuple(rng.choice([-1, 0, 1, 1, 2]) for _ in range(6))

print("  selected coefficient classes (ranks of zero constraints):")
for name, alpha in selected.items():
    r_mu = family_rank(alpha, fam_triples['matrix_units'])
    r_ro = family_rank(alpha, fam_triples['rank_one'])
    r_cp = family_rank(alpha, fam_triples['companion'])
    r_sc = family_rank(alpha, fam_triples['scalar'])
    # diagonal/scalar zeros contribute the all-ones row iff sum(alpha)=0
    r_diag = 1 if sum(alpha) == 0 else 0
    print(f"    {name:20s} units={r_mu} diag={r_diag} rank1={r_ro} companion={r_cp} scalar={r_sc}")


# ----------------------------------------------------------------------------
# 6. degree-4 wall tests for M_3
# ----------------------------------------------------------------------------
print("\n== 6. degree-4 tests for M_3 ==")


def widx4(perm):
    return PERMS4.index(tuple(perm))


def eval_poly4(mats, alpha):
    words = []
    for perm in PERMS4:
        M = mats[perm[0]]
        for idx in perm[1:]:
            M = mul3(M, mats[idx])
        words.append(M)
    out = [0] * 9
    for s, c in enumerate(alpha):
        if c:
            W = words[s]
            for k in range(9):
                out[k] += c * W[k]
    return tuple(out)


# 6a. explicit failure of the d=2 pair f4,g4 on M_3
A = U3(0, 0)   # E11
B = U3(0, 1)   # E12
C = U3(0, 2)   # E13
D = U3(2, 0)   # E31
U = tuple(mul3(A, B)[k] - mul3(B, A)[k] for k in range(9))
V = tuple(mul3(C, D)[k] - mul3(D, C)[k] for k in range(9))
assert U == U3(0, 1)
assert V == tuple(U3(0, 0)[k] - U3(2, 2)[k] for k in range(9))  # E11-E33
f4 = [0] * 24
g4 = [0] * 24
f4[widx4((0, 1, 2, 3))] += 1
f4[widx4((1, 0, 2, 3))] -= 1
f4[widx4((0, 1, 3, 2))] -= 1
f4[widx4((1, 0, 3, 2))] += 1
g4[widx4((2, 3, 0, 1))] += 1
g4[widx4((3, 2, 0, 1))] -= 1
g4[widx4((2, 3, 1, 0))] -= 1
g4[widx4((3, 2, 1, 0))] += 1
val_f4 = eval_poly4((A, B, C, D), f4)
val_g4 = eval_poly4((A, B, C, D), g4)
assert val_f4 == (0,) * 9
assert val_g4 == U3(0, 1)
print("d=2 pair fails on M_3: A=E11,B=E12,C=E13,D=E31 gives f4=0, g4=E12: OK")

# 6b. s4 is not zero on M_3, hence PI_{3,4}=0 using PI_{2,4}=F s4


def sign4(perm):
    inv = sum(1 for i in range(4) for j in range(i + 1, 4) if perm[i] > perm[j])
    return -1 if inv % 2 else 1


s4 = [sign4(p) for p in PERMS4]
val_s4 = eval_poly4((U3(0, 1), U3(1, 2), U3(2, 0), U3(1, 1)), s4)
expected = tuple(U3(0, 0)[k] - U3(2, 2)[k] for k in range(9))
assert val_s4 == expected
assert any(val_s4)
print("s4(E12,E23,E31,E22) = E11-E22 != 0 in every field: OK (so PI_{3,4}=0)")

# 6c. matrix-unit rank 23 certificates over Q for named degree-4 polynomials
print("  precomputing M_3 matrix-unit word evaluations (6561 quadruples)...")
t0 = time.time()
Wmu4 = np.zeros((6561, 24, 9), dtype=np.int16)
E9 = fam_units
for ti, mats in enumerate(itertools.product(E9, repeat=4)):
    for s, perm in enumerate(PERMS4):
        M = mats[perm[0]]
        for idx in perm[1:]:
            M = mul3(M, mats[idx])
        Wmu4[ti, s, :] = M
print(f"  precomputation done ({time.time()-t0:.2f}s)")


def matrix_unit_rank23(alpha):
    a = np.array(alpha, dtype=np.int64)
    vals = np.tensordot(Wmu4, a, axes=([1], [0]))
    zeromask = (vals == 0).all(axis=1)
    rows = Wmu4[zeromask].transpose(0, 2, 1).reshape(-1, 24)
    if rows.size == 0:
        return 0
    uniq = np.unique(rows, axis=0)
    r = gf_rank(uniq.tolist(), P)
    # sanity: all rows orthogonal to alpha
    assert np.all(rows @ a == 0)
    return r


named_count = 0
for perm in PERMS4:
    alpha = [0] * 24
    alpha[widx4(perm)] = 1
    assert matrix_unit_rank23(alpha) == 23
    named_count += 1
assert matrix_unit_rank23(s4) == 23
assert matrix_unit_rank23(f4) == 23
assert matrix_unit_rank23(g4) == 23
named_count += 3
# Lie monomials of degree 4
def bracket_poly(Ap, Bp):
    out = {}
    for p, ca in Ap.items():
        for q, cb in Bp.items():
            w = p + q
            out[w] = out.get(w, 0) + ca * cb
            w2 = q + p
            out[w2] = out.get(w2, 0) - ca * cb
    return {k: v for k, v in out.items() if v}


x1v = {(0,): 1}
x2v = {(1,): 1}
x3v = {(2,): 1}
x4v = {(3,): 1}
lie_monos = [
    bracket_poly(bracket_poly(bracket_poly(x1v, x2v), x3v), x4v),
    bracket_poly(bracket_poly(bracket_poly(x1v, x3v), x2v), x4v),
    bracket_poly(bracket_poly(bracket_poly(x1v, x4v), x2v), x3v),
    bracket_poly(bracket_poly(x1v, x2v), bracket_poly(x3v, x4v)),
    bracket_poly(bracket_poly(x1v, x3v), bracket_poly(x2v, x4v)),
    bracket_poly(bracket_poly(x1v, x4v), bracket_poly(x2v, x3v)),
]
for poly in lie_monos:
    alpha = [0] * 24
    for perm, c in poly.items():
        alpha[widx4(perm)] += c
    assert matrix_unit_rank23(alpha) == 23
    named_count += 1
print(f"degree-4 matrix-unit rank 23 over Q for {named_count} named coefficient vectors "
      "(24 basis words, s4, f4, g4, 6 Lie monomials): OK")
# sparse two-word transposition sums: matrix-unit zeros alone drop to rank 22
id4 = widx4((0, 1, 2, 3))
tau01 = [0, 1, 2, 3]
tau01[0], tau01[1] = tau01[1], tau01[0]
for cc, expect in ((1, 22), (2, 22), (-1, 23)):
    alpha = [0] * 24
    alpha[id4] = 1
    alpha[widx4(tuple(tau01))] = cc
    got = matrix_unit_rank23(alpha)
    assert got == expect, (cc, got)
print("matrix-unit zeros alone give rank 22 for e_1234 + c e_2134 (c=1,2), rank 23 for c=-1: OK")

# 6d. modular zero-generation tests over F_2, F_3, F_7, F_1000003

def make_family_mod(p):
    fam = []
    seen = set()

    def add(M):
        M = tuple(x % p for x in M)
        if M not in seen and any(M):
            seen.add(M)
            fam.append(M)

    scales = [1] if p == 2 else ([1, 2] if p == 3 else [1, 2, p - 1, p - 2])
    for i in range(9):
        for c in scales:
            v = [0] * 9
            v[i] = c
            add(v)
    units = [U3(i, j) for i in range(3) for j in range(3)]
    for u in units:
        for v in units:
            if u == v:
                continue
            for c in ([1] if p == 2 else [1, p - 1]):
                add([(u[k] + c * v[k]) % p for k in range(9)])
    vals = range(p) if p <= 3 else [0, 1, p - 1]
    for dg in itertools.product(vals, repeat=3):
        v = [0] * 9
        v[0], v[4], v[8] = dg
        add(v)
    vecs = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    if p > 2:
        vecs += [(1, 1, 0), (1, 0, 1), (0, 1, 1),
                 (1, p - 1, 0), (1, 0, p - 1), (0, 1, p - 1)]
    for u in vecs:
        for v in vecs:
            add([u[r] * v[c] % p for r in range(3) for c in range(3)])
    cs = range(p) if p <= 3 else [0, 1, p - 1, 2]
    for c in cs:
        add([0, 0, c, 1, 0, 0, 0, 1, 0])
        add([0, 1, 0, 0, 0, 1, c, 0, 0])
        add([0, c, 0, 1, 0, 0, 0, 0, 0])
        add([0, 0, 0, 0, 0, c, 0, 1, 0])
    rng_f = random.Random(12345)
    for _ in range(30 if p > 3 else 15):
        add([rng_f.choice([0, 1, p - 1] if p > 2 else [0, 1]) for _ in range(9)])
    return fam


def nullspace_mod(L, p):
    m = len(L)
    n = len(L[0])
    A = [[x % p for x in row] for row in L]
    piv = []
    r = 0
    for c in range(n):
        pr = None
        for i in range(r, m):
            if A[i][c]:
                pr = i
                break
        if pr is None:
            continue
        A[r], A[pr] = A[pr], A[r]
        inv = pow(A[r][c], p - 2, p)
        A[r] = [(x * inv) % p for x in A[r]]
        for i in range(m):
            if i != r and A[i][c]:
                f = A[i][c]
                A[i] = [(A[i][j] - f * A[r][j]) % p for j in range(n)]
        piv.append(c)
        r += 1
        if r == m:
            break
    free = [c for c in range(n) if c not in piv]
    basis = []
    for f in free:
        v = [0] * n
        v[f] = 1
        for i, pc in enumerate(piv):
            v[pc] = (-A[i][f]) % p
        basis.append(v)
    return basis


def wordmats4_mod(mats, p):
    out = []
    for perm in PERMS4:
        M = mats[perm[0]]
        for idx in perm[1:]:
            M = mul3(M, mats[idx])
        out.append(tuple(x % p for x in M))
    return out


def eval_alpha_mod(words, alpha, p):
    out = [0] * 9
    for s, c in enumerate(alpha):
        if c:
            W = words[s]
            for k in range(9):
                out[k] = (out[k] + c * W[k]) % p
    return out


def rank_basis_mod_add(B, row, p):
    v = [x % p for x in row]
    for piv in sorted(B):
        if v[piv]:
            f = v[piv]
            bv = B[piv]
            for j in range(piv, len(v)):
                v[j] = (v[j] - f * bv[j]) % p
    for i, x in enumerate(v):
        if x:
            inv = pow(x, p - 2, p)
            B[i] = [y * inv % p for y in v]
            return True
    return False


def zerogen_rank23(alpha, p, max_triples, seed, fam):
    basis_mats = []
    for k in range(9):
        v = [0] * 9
        v[k] = 1
        basis_mats.append(tuple(v))
    B = {}
    rng = random.Random(seed)
    for _ in range(max_triples):
        a = rng.choice(fam)
        b = rng.choice(fam)
        c = rng.choice(fam)
        L = [[0] * 9 for _ in range(9)]
        for k, E in enumerate(basis_mats):
            words = wordmats4_mod((a, b, c, E), p)
            val = eval_alpha_mod(words, alpha, p)
            for i in range(9):
                L[i][k] = val[i]
        ns = nullspace_mod(L, p)
        if not ns:
            continue
        for nv in ns:
            if all(x == 0 for x in nv):
                continue
            d = tuple(nv)
            words = wordmats4_mod((a, b, c, d), p)
            val = eval_alpha_mod(words, alpha, p)
            assert all(x == 0 for x in val)
            for e in range(9):
                row = [words[s][e] for s in range(24)]
                rank_basis_mod_add(B, row, p)
            if len(B) >= 23:
                return 23
    return len(B)


t0 = time.time()
id4 = widx4((0, 1, 2, 3))
for p in (2, 3, 7, 1000003):
    fam = make_family_mod(p)
    alist = []
    for i, j in itertools.combinations(range(4), 2):
        arr = [0, 1, 2, 3]
        arr[i], arr[j] = arr[j], arr[i]
        tau = tuple(arr)
        for c in ([1] if p == 2 else [1, 2]):
            a = [0] * 24
            a[id4] = 1
            a[widx4(tau)] = c % p
            alist.append(a)
    rng4 = random.Random(271828 + p)
    for _ in range(8):
        a = [rng4.randrange(p) for _ in range(24)]
        if not any(a):
            a[0] = 1
        alist.append(a)
    for k in range(10):
        supp = rng4.sample(range(24), 3 if k % 2 else 2)
        a = [0] * 24
        for s in supp:
            a[s] = rng4.choice([1, p - 1]) if p > 2 else 1
        alist.append(a)
    for idx_a, alpha in enumerate(alist):
        r = zerogen_rank23(alpha, p, 1500, 90000 + p * 100 + idx_a, fam)
        assert r == 23, (p, idx_a, r)
    print(f"  modular zero-generation p={p}: {len(alist)} coefficient vectors reach rank 23/24: OK")
print(f"  modular degree-4 suite done ({time.time()-t0:.2f}s)")

# 6e. exact Q zero-generation for a small deterministic degree-4 suite
print("  exact Q zero-generation tests...")


def make_family_Q():
    fam = []
    seen = set()

    def add(v):
        v = tuple(v)
        if v not in seen and any(v):
            seen.add(v)
            fam.append(v)

    units = [U3(i, j) for i in range(3) for j in range(3)]
    for u in units:
        for c in (1, -1):
            add([c * x for x in u])
    for u in units:
        for v in units:
            if u == v:
                continue
            for c in (1, -1):
                add([u[k] + c * v[k] for k in range(9)])
    for dg in itertools.product((-1, 0, 1), repeat=3):
        v = [0] * 9
        v[0], v[4], v[8] = dg
        add(v)
    vecs = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (1, 0, 1),
            (0, 1, 1), (1, -1, 0), (1, 0, -1), (0, 1, -1)]
    for u in vecs:
        for v in vecs:
            add([u[r] * v[c] for r in range(3) for c in range(3)])
    for t in (-2, -1, 0, 1, 2):
        add([0, 0, t, 1, 0, 0, 0, 1, 0])
        add([0, 1, 0, 0, 0, 1, t, 0, 0])
    rng_q = random.Random(999)
    for _ in range(30):
        add([rng_q.choice([-1, 0, 1]) for _ in range(9)])
    return fam


def exact_Q_rank23(alpha, max_triples, seed, fam):
    basis_mats = []
    for k in range(9):
        v = [0] * 9
        v[k] = 1
        basis_mats.append(tuple(v))
    B = {}
    rng = random.Random(seed)
    for _ in range(max_triples):
        a = rng.choice(fam)
        b = rng.choice(fam)
        c = rng.choice(fam)
        L = [[0] * 9 for _ in range(9)]
        for k, E in enumerate(basis_mats):
            words = []
            for perm in PERMS4:
                M = (a, b, c, E)[perm[0]]
                for idx in perm[1:]:
                    M = mul3(M, (a, b, c, E)[idx])
                words.append(M)
            out = [0] * 9
            for s, coeff in enumerate(alpha):
                if coeff:
                    W = words[s]
                    for i in range(9):
                        out[i] += coeff * W[i]
            for i in range(9):
                L[i][k] = out[i]
        ns = sp.Matrix(L).nullspace()
        if not ns:
            continue
        for vec in ns:
            den = 1
            for x in vec:
                den = sp.ilcm(den, sp.denom(x))
            d = tuple(int(x * den) for x in vec)
            if not any(d):
                continue
            words = []
            for perm in PERMS4:
                M = (a, b, c, d)[perm[0]]
                for idx in perm[1:]:
                    M = mul3(M, (a, b, c, d)[idx])
                words.append(M)
            for e in range(9):
                row = tuple(words[s][e] for s in range(24))
                # Fraction Gaussian add
                v = [Fraction(x) for x in row]
                for piv in sorted(B):
                    if v[piv]:
                        f = v[piv]
                        bv = B[piv]
                        for j in range(piv, 24):
                            v[j] -= f * bv[j]
                for i, x in enumerate(v):
                    if x:
                        B[i] = [y / x for y in v]
                        break
            if len(B) >= 23:
                return 23
    return len(B)


famQ = make_family_Q()
qtest = []
for tau in [(1, 0, 2, 3), (3, 1, 2, 0)]:
    a = [0] * 24
    a[id4] = 1
    a[widx4(tau)] = 1
    qtest.append(a)
rng_qa = random.Random(12)
qtest.append([rng_qa.randint(-2, 2) for _ in range(24)])
for idx_a, alpha in enumerate(qtest):
    r = exact_Q_rank23(alpha, 100, 700 + idx_a, famQ)
    assert r == 23, (idx_a, r)
print(f"  exact Q degree-4 zero-generation: {len(qtest)} coefficient vectors reach rank 23/24: OK")

# 6f. search of source-style matrix-unit transposition templates:
#     a_p = f_p + f_q, a_q = A f_p - B f_q, others f_i.
#     Proves templates exist for 5 transpositions and none for (1,4).
print("  transposition-template search in M_3 (9^4 matrix-unit sequences)...")


def transposition_template_exists(p, q):
    tau = list((0, 1, 2, 3))
    tau[p], tau[q] = tau[q], tau[p]
    tau = tuple(tau)
    id_idx = widx4((0, 1, 2, 3))
    tau_idx = widx4(tau)
    for f in itertools.product(fam_units, repeat=4):
        vals = []
        for AA, BB in ((0, 0), (1, 0), (0, 1)):
            mats = []
            for i in range(4):
                if i == p:
                    mats.append(tuple(f[i][k] + f[q][k] for k in range(9)))
                elif i == q:
                    mats.append(tuple(AA * f[p][k] - BB * f[q][k] for k in range(9)))
                else:
                    mats.append(f[i])
            Ws = []
            for perm in PERMS4:
                M = mats[perm[0]]
                for idx in perm[1:]:
                    M = mul3(M, mats[idx])
                Ws.append(M)
            vals.append(Ws)
        ok = True
        for sidx in range(24):
            if sidx in (id_idx, tau_idx):
                continue
            c0 = vals[0][sidx]
            cA = tuple(vals[1][sidx][k] - c0[k] for k in range(9))
            cB = tuple(vals[2][sidx][k] - c0[k] for k in range(9))
            if any(c0) or any(cA) or any(cB):
                ok = False
                break
        if not ok:
            continue
        c0i, cAi, cBi = vals[0][id_idx], tuple(vals[1][id_idx][k] - vals[0][id_idx][k] for k in range(9)), tuple(vals[2][id_idx][k] - vals[0][id_idx][k] for k in range(9))
        c0t, cAt, cBt = vals[0][tau_idx], tuple(vals[1][tau_idx][k] - vals[0][tau_idx][k] for k in range(9)), tuple(vals[2][tau_idx][k] - vals[0][tau_idx][k] for k in range(9))
        if any(c0i) or any(c0t) or any(cBt):
            continue
        if any(cBi[k] + cAt[k] for k in range(9)):
            continue
        if not (any(cAi) or any(cBi) or any(cAt) or any(cBt)):
            continue
        return True
    return False


exists_flags = []
for i, j in itertools.combinations(range(4), 2):
    exists_flags.append((i, j, transposition_template_exists(i, j)))
print("    template existence by transposition positions:", exists_flags)
assert [e for _, _, e in exists_flags] == [True, True, False, True, True, True]

print("\nALL CERTIFICATES VERIFIED")
