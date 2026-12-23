#!/usr/bin/env python3
"""Exact certificates for P25: m(K_A)=41, m(K_B)=40, m(K_C)=41 and the 13 classes.

Run from repository root:
    python3 results/scripts/p25_a09_m42_decomp_check.py

Checks (exact, no sampling):
  1. rank distributions of Types A,B,C over F_2,F_3 and dim V_K = 44;
  2. symbolic 3x3 minor identities giving affine spaces of dimensions 41,40,41;
  3. Type A coordinate sparse-point lemma inputs; Type B reciprocal-pair lemma
     on all 5248 allowed diagonal triples; Type C rank<=1 locus and all four
     tuning templates;
  4. the 13 isomorphism classes over F_2,F_3: associativity, dim A^2=5,
     annihilator dimensions, kernel K_beta reconstructed from X1,Y1, rank
     profile equal to the stated Type A/B/C, hence m(A) in {41,40,41};
  5. all 4-subspaces inside the 5-dimensional annihilators of R_3b and R_3c
     yield Type A (31 choices over F_2, 121 over F_3).

Ends with:  ALL P25 CHECKS PASSED
"""
from itertools import product, combinations, permutations
import sympy as sp

# ---------------------------------------------------------------- linear algebra
def rank_mod(mat, p):
    A = [[x % p for x in row] for row in mat]
    n = len(A)
    if n == 0:
        return 0
    m = len(A[0])
    r = 0
    for c in range(m):
        piv = next((i for i in range(r, n) if A[i][c] % p), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c], -1, p)
        A[r] = [(v * inv) % p for v in A[r]]
        for i in range(n):
            if i != r and A[i][c] % p:
                f = A[i][c]
                A[i] = [(A[i][j] - f * A[r][j]) % p for j in range(m)]
        r += 1
        if r == n:
            break
    return r

def nullspace_mod(mat, p):
    """Basis of {x : mat x = 0}; vectors are returned as lists."""
    A = [[x % p for x in row] for row in mat]
    n = len(A); m = len(A[0]) if n else 0
    pivots = []
    r = 0
    for c in range(m):
        piv = next((i for i in range(r, n) if A[i][c] % p), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c], -1, p)
        A[r] = [(v * inv) % p for v in A[r]]
        for i in range(n):
            if i != r and A[i][c] % p:
                f = A[i][c]
                A[i] = [(A[i][j] - f * A[r][j]) % p for j in range(m)]
        pivots.append(c)
        r += 1
        if r == n:
            break
    free = [c for c in range(m) if c not in pivots]
    basis = []
    for fc in free:
        v = [0] * m
        v[fc] = 1
        for i, pc in enumerate(pivots):
            v[pc] = (-A[i][fc]) % p
        basis.append(v)
    return basis

def span_independent(vecs, p):
    basis = []
    for v in vecs:
        if rank_mod(basis + [v], p) > len(basis):
            basis.append([x % p for x in v])
    return basis

def complement_basis(sub, dim, p):
    """Given an independent list sub in K^dim, return vectors extending it to a basis."""
    basis = [list(v) for v in sub]
    extra = []
    for i in range(dim):
        e = [1 if j == i else 0 for j in range(dim)]
        if rank_mod(basis + [e], p) > len(basis):
            basis.append(e); extra.append(e)
    return extra

# ---------------------------------------------------------------- Types A, B, C
def basis_matrix(typ, idx):
    M = [[0] * 7 for _ in range(7)]
    if typ == 'A':
        top = [(1, 1), (1, 2), (2, 1), (2, 2)]
    elif typ == 'B':
        top = [(0, 1), (0, 2), (1, 0), (2, 0)]
    elif typ == 'C':
        top = [((0, 1), (1, 0)), (1, 1), (1, 2), (2, 1)]
    else:
        raise ValueError(typ)
    outside = [(i, j) for i in range(7) for j in range(7)
               if not (i < 3 and j < 3)]
    if idx < 4:
        t = top[idx]
        if typ == 'C' and idx == 0:
            for i, j in t:
                M[i][j] = 1
        else:
            i, j = t
            M[i][j] = 1
    else:
        i, j = outside[idx - 4]
        M[i][j] = 1
    return M

def V_basis(typ):
    return [basis_matrix(typ, i) for i in range(44)]

def top_matrix(typ, coeffs):
    M = [[0] * 7 for _ in range(7)]
    x, y, z, w = coeffs
    if typ == 'A':
        M[1][1], M[1][2], M[2][1], M[2][2] = x, y, z, w
    elif typ == 'B':
        M[0][1], M[0][2], M[1][0], M[2][0] = x, y, z, w
    elif typ == 'C':
        M[0][1] = M[1][0] = x
        M[1][1], M[1][2], M[2][1] = y, z, w
    return M

TYPE_PROFILES = {
    2: {'A': {0: 1, 1: 9, 2: 6}, 'B': {0: 1, 1: 6, 2: 9},
        'C': {0: 1, 1: 5, 2: 10}},
    3: {'A': {0: 1, 1: 32, 2: 48}, 'B': {0: 1, 1: 16, 2: 64},
        'C': {0: 1, 1: 14, 2: 66}},
}

def check_types():
    for p in (2, 3):
        for typ in 'ABC':
            prof = {}
            for coeffs in product(range(p), repeat=4):
                r = rank_mod(top_matrix(typ, coeffs), p)
                assert r <= 2
                prof[r] = prof.get(r, 0) + 1
            assert prof == TYPE_PROFILES[p][typ], (p, typ, prof)
            print(f"F_{p} Type {typ} rank profile {prof}: OK")
        for typ in 'ABC':
            B = V_basis(typ)
            rows = [[B[k][i][j] for k in range(44)] for i in range(7) for j in range(7)]
            assert rank_mod(rows, p) == 44
    print("dim V_A = dim V_B = dim V_C = 44: OK")

def symbolic_minor_certificates():
    def sym_matrix(typ):
        M = sp.zeros(7, 7)
        if typ == 'A':
            a, b, c, d = sp.symbols('a b c d')
            M[1, 1], M[1, 2], M[2, 1], M[2, 2] = a, b, c, d
        elif typ == 'B':
            b, c, d, g = sp.symbols('b c d g')
            M[0, 1], M[0, 2], M[1, 0], M[2, 0] = b, c, d, g
        elif typ == 'C':
            a, b, c, d = sp.symbols('a b c d')
            M[0, 1] = M[1, 0] = a
            M[1, 1], M[1, 2], M[2, 1] = b, c, d
        for i in range(7):
            for j in range(7):
                if i < 3 and j < 3:
                    continue
                M[i, j] = sp.Symbol(f'x{i+1}{j+1}')
        return M

    a, b, c, d = sp.symbols('a b c d'); x14, x41, x24, x34 = sp.symbols('x14 x41 x24 x34')
    # Type A, rows/cols (1,2,4)
    M = sym_matrix('A')
    sub = sp.Matrix([[M[0,0],M[0,1],M[0,3]],[M[1,0],M[1,1],M[1,3]],[M[3,0],M[3,1],M[3,3]]])
    exprA = sp.expand(sub.det())
    assert exprA == -a * x14 * x41
    assert sp.expand(exprA.subs({a: 1, x14: 1, x41: 1})) == -1
    # Type B, rows/cols (1,2,3)x(1,2,4)
    Mb = sym_matrix('B')
    sub = sp.Matrix([[Mb[0,0],Mb[0,1],Mb[0,3]],[Mb[1,0],Mb[1,1],Mb[1,3]],[Mb[2,0],Mb[2,1],Mb[2,3]]])
    exprB = sp.expand(sub.det())
    bb, dd, gg = sp.symbols('b d g')
    assert exprB == -bb*dd*x34 + bb*gg*x24
    assert sp.expand(exprB.subs({bb: 1, dd: 1, x24: 0, x34: 1})) == -1
    # Type C, rows/cols (1,2,3)x(1,2,4)
    Mc = sym_matrix('C')
    sub = sp.Matrix([[Mc[0,0],Mc[0,1],Mc[0,3]],[Mc[1,0],Mc[1,1],Mc[1,3]],[Mc[2,0],Mc[2,1],Mc[2,3]]])
    exprC = sp.expand(sub.det())
    assert exprC == -a**2 * x34 + a * d * x14
    assert sp.expand(exprC.subs({a: 1, d: 0, x34: 1})) == -1
    for p in (2, 3):
        assert (-1) % p != 0
    print("symbolic minors: A -> -a*x14*x41, B -> -b*d*x34+b*g*x24, C -> -a^2*x34+a*d*x14; values -1: OK")

# ---------------------------------------------------------------- Type B and C lemmas
def check_type_B_completion_lemma():
    Z = {(1,1),(2,2),(2,3),(3,2),(3,3)}
    allowed = {(i,j) for i in range(1,8) for j in range(1,8) if (i,j) not in Z}
    total = 0
    for r1, r2, r3 in combinations(range(1,8), 3):
        rows = (r1, r2, r3)
        for c1, c2, c3 in permutations(range(1,8), 3):
            cols = (c1, c2, c3)
            if not all((rows[t], cols[t]) in allowed for t in range(3)):
                continue
            total += 1
            assert any((rows[a], cols[b]) in allowed and (rows[b], cols[a]) in allowed
                       for a in range(3) for b in range(a+1, 3))
    assert total == 5248
    print(f"Type B reciprocal-pair lemma on all {total} allowed diagonal triples: OK")

def check_type_C_templates():
    for p in (2, 3):
        for a, b, c, d in product(range(p), repeat=4):
            M = top_matrix('C', (a, b, c, d))
            r = rank_mod(M, p)
            assert (r <= 1) == (a % p == 0 and (c * d) % p == 0)
    print("Type C top-left rank<=1 locus {a=0, c*d=0} over F2,F3: OK")
    for p in (2, 3):
        a0 = 1 % p
        for i in [1, 2]:
            for j in range(4, 8):
                for t in range(p):
                    M = [[0]*7 for _ in range(7)]
                    M[0][1] = M[1][0] = a0
                    M[i-1][j-1] = t   # B_{i,j}
                    assert rank_mod(M, p) <= 2
        for i in range(4, 8):
            for j in [1, 2]:
                for t in range(p):
                    M = [[0]*7 for _ in range(7)]
                    M[0][1] = M[1][0] = a0
                    M[i-1][j-1] = t   # C_{i,j}
                    assert rank_mod(M, p) <= 2
        for i in range(4, 8):
            for j in range(4, 8):
                for t in range(p):
                    M = [[0]*7 for _ in range(7)]
                    M[0][1] = M[1][0] = a0
                    M[0][j-1] = t     # B_{1,j}
                    M[i-1][1] = a0    # C_{i,2}
                    M[i-1][j-1] = t   # D_{i,j}
                    assert rank_mod(M, p) <= 2
        d0 = 1 % p
        for j in range(4, 8):
            for t in range(p):
                M = [[0]*7 for _ in range(7)]
                M[0][1] = M[1][0] = a0
                M[2][1] = d0              # d
                M[0][j-1] = t             # B_{1,j}
                M[2][j-1] = ((d0 * pow(a0, -1, p)) * t) % p  # B_{3,j}
                assert rank_mod(M, p) <= 2
        c0 = 1 % p
        for i in range(4, 8):
            for t in range(p):
                M = [[0]*7 for _ in range(7)]
                M[0][1] = M[1][0] = a0
                M[1][2] = c0              # c
                M[i-1][0] = (t * a0) % p  # C_{i,1}
                M[i-1][2] = (t * c0) % p  # C_{i,3}
                assert rank_mod(M, p) <= 2
        print(f"F_{p}: all four Type C tuning templates have rank<=2 for every t: OK")

def check_coordinate_pair_ranks():
    for typ in ('A', 'B'):
        B = V_basis(typ)
        for p in (2, 3):
            for i in range(44):
                for j in range(i, 44):
                    for a, b in product(range(p), repeat=2):
                        if a == 0 and b == 0:
                            continue
                        M = [[(a*B[i][r][c] + b*B[j][r][c]) % p for c in range(7)]
                             for r in range(7)]
                        assert rank_mod(M, p) <= 2
        print(f"Type {typ}: all F2/F3 combinations of <=2 coordinate directions have rank<=2: OK")

# ---------------------------------------------------------------- 13 algebra classes
def alg_from_products(n, p, names, products):
    idx = {w: i for i, w in enumerate(names)}
    mult = [[[0]*n for _ in range(n)] for __ in range(n)]
    for a, b, out in products:
        ia, ib = idx[a], idx[b]
        for cname, val in out.items():
            mult[ia][ib][idx[cname]] = (mult[ia][ib][idx[cname]] + val) % p
    return mult

def build_non_nilpotent(p):
    out = {}
    out['R2'] = alg_from_products(7, p, ['e','x1','x2','y1','y2','c1','c2'], [
        ('e','e',{'e':1}), ('e','x1',{'x1':1}), ('e','x2',{'x2':1}),
        ('y1','e',{'y1':1}), ('y2','e',{'y2':1})])
    out['R3a'] = alg_from_products(7, p, ['e1','e2','x','y','c1','c2','c3'], [
        ('e1','e1',{'e1':1}), ('e2','e2',{'e2':1}),
        ('e1','x',{'x':1}), ('y','e1',{'y':1}), ('y','x',{'c1':1})])
    out['R3b'] = alg_from_products(7, p, ['e','x','y1','y2','c1','c2','c3'], [
        ('e','e',{'e':1}), ('e','x',{'x':1}),
        ('y1','e',{'y1':1}), ('y2','e',{'y2':1}), ('y1','x',{'c1':1})])
    out['R3c'] = alg_from_products(7, p, ['e','x1','x2','y','c1','c2','c3'], [
        ('e','e',{'e':1}), ('e','x1',{'x1':1}), ('e','x2',{'x2':1}),
        ('y','e',{'y':1}), ('y','x1',{'c1':1})])
    out['R3d'] = alg_from_products(7, p, ['e','eps','x','y','c1','c2','c3'], [
        ('e','e',{'e':1}), ('e','eps',{'eps':1}), ('eps','e',{'eps':1}),
        ('e','x',{'x':1}), ('y','e',{'y':1}), ('y','x',{'c1':1})])
    out['R4ind'] = alg_from_products(7, p, ['e','x','y','u1','u2','u3','d'], [
        ('e','e',{'e':1}), ('e','x',{'x':1}), ('y','e',{'y':1}),
        ('u1','u2',{'d':1}), ('y','x',{'u3':1})])
    out['R4prop'] = alg_from_products(7, p, ['e','x','y','u1','u2','u3','d'], [
        ('e','e',{'e':1}), ('e','x',{'x':1}), ('y','e',{'y':1}),
        ('u1','u1',{'d':1}), ('y','x',{'u3':1})])
    out['R6'] = alg_from_products(7, p, ['e','x','y','x2','xy','yx','y2'], [
        ('e','e',{'e':1}), ('x','x',{'x2':1}), ('x','y',{'xy':1}),
        ('y','x',{'yx':1}), ('y','y',{'y2':1})])
    return out

def build_b3_1(p, m, n, ell):
    names = ['x','y','xx','xy','yx','yy','z']
    idx = {w: i for i, w in enumerate(names)}
    M = [[[0]*7 for _ in range(7)] for __ in range(7)]
    uv = ['x','y']
    for iu, u in enumerate(uv):
        for iv, v in enumerate(uv):
            M[iu][iv][idx[u+v]] = 1
    for iu in (0,1):
        for iv in (0,1):
            for iw in (0,1):
                b = 2 + 2*iv + iw
                val = m[iu]*n[iv]*ell[iw] % p
                if val: M[iu][b][6] = (M[iu][b][6] + val) % p
                val = m[iv]*n[iw]*ell[iu] % p
                if val: M[b][iu][6] = (M[b][iu][6] + val) % p
    return M

def build_nilpotent(p):
    a, b, c = (1,0), (0,1), (1,1)
    return {
        'N_all': build_b3_1(p, a, a, a),
        'N_mn': build_b3_1(p, a, a, b),
        'N_ml': build_b3_1(p, a, b, a),
        'N_nl': build_b3_1(p, a, b, b),
        'N_dist': build_b3_1(p, a, b, c),
    }

def is_associative(M, p):
    n = len(M)
    for i in range(n):
        for j in range(n):
            for k in range(n):
                # compare (e_i e_j) e_k and e_i (e_j e_k)
                v1 = [0]*n; v2 = [0]*n
                for a in range(n):
                    if M[i][j][a]:
                        for s in range(n):
                            v1[s] = (v1[s] + M[i][j][a]*M[a][k][s]) % p
                    if M[j][k][a]:
                        for s in range(n):
                            v2[s] = (v2[s] + M[i][a][s]*M[j][k][a]) % p
                if v1 != v2:
                    return False
    return True

def ann_left_basis(M, p):
    n = len(M)
    rows = []
    for j in range(n):
        for out in range(n):
            rows.append([M[i][j][out] for i in range(n)])
    return span_independent(nullspace_mod(rows, p), p)

def ann_right_basis(M, p):
    n = len(M)
    rows = []
    for i in range(n):
        for out in range(n):
            rows.append([M[i][j][out] for j in range(n)])
    return span_independent(nullspace_mod(rows, p), p)

def span_independent(vecs, p):
    basis = []
    for v in vecs:
        if not any(v):
            continue
        if rank_mod(basis + [v], p) > len(basis):
            basis.append([x % p for x in v])
    return basis

def dim_A2_basis(M, p):
    n = len(M)
    return span_independent([M[i][j] for i in range(n) for j in range(n)], p)

def kernel_beta_basis(M, X1, Y1, p):
    n = len(M)
    cols = []
    for x in X1:
        for y in Y1:
            v = [0]*n
            for i in range(n):
                if not x[i]:
                    continue
                for j in range(n):
                    if not y[j]:
                        continue
                    for out in range(n):
                        v[out] = (v[out] + x[i]*y[j]*M[i][j][out]) % p
            cols.append(v)
    mat = [[cols[c][r] for c in range(len(cols))] for r in range(n)]
    return nullspace_mod(mat, p)

def profile_from_matrix_space(K, p):
    assert len(K) == 4 and all(len(v) == 9 for v in K)
    cnt = {}
    for coeffs in product(range(p), repeat=4):
        mat3 = [[0]*3 for _ in range(3)]
        for cf, v in zip(coeffs, K):
            if cf:
                for i in range(9):
                    mat3[i//3][i%3] = (mat3[i//3][i%3] + cf*v[i]) % p
        r = rank_mod(mat3, p)
        cnt[r] = cnt.get(r, 0) + 1
    return cnt

TYPE_MAP = {
    'R2': 'A', 'R3a': 'B', 'R3b': 'A', 'R3c': 'A', 'R3d': 'C',
    'R4ind': 'B', 'R4prop': 'B', 'R6': 'B',
    'N_all': 'C', 'N_mn': 'C', 'N_ml': 'C', 'N_nl': 'C', 'N_dist': 'C',
}

def hyperplane_bases_5(Rbasis, p):
    """All 4-dimensional subspaces of the 5-space spanned by Rbasis."""
    assert len(Rbasis) == 5
    seen = set()
    for h in product(range(p), repeat=5):
        if not any(h):
            continue
        # normalize first nonzero coordinate to 1 (one representative per line)
        first = next(i for i in range(5) if h[i])
        if h[first] != 1:
            continue
        coords = nullspace_mod([[h[i] for i in range(5)]], p)
        assert len(coords) == 4
        vecs = []
        for c in coords:
            v = [0]*7
            for t, cf in enumerate(c):
                if cf:
                    for s in range(7):
                        v[s] = (v[s] + cf*Rbasis[t][s]) % p
            vecs.append(v)
        key = tuple(tuple(v) for v in vecs)
        if key not in seen:
            seen.add(key)
            yield vecs
    assert len(seen) == (p**5 - 1)//(p - 1)

def check_all_classes():
    for p in (2, 3):
        classes = {}
        classes.update(build_non_nilpotent(p))
        classes.update(build_nilpotent(p))
        assert len(classes) == 13
        typeA_prof = TYPE_PROFILES[p]['A']
        for name, M in classes.items():
            assert is_associative(M, p), (p, name)
            A2 = dim_A2_basis(M, p)
            assert len(A2) == 5, (p, name, len(A2))
            L = ann_left_basis(M, p)
            R = ann_right_basis(M, p)
            assert len(L) >= 4 and len(R) >= 4, (p, name, len(L), len(R))
            X0 = L[:4]
            Y0 = R[:4]
            X1 = complement_basis(X0, 7, p)
            Y1 = complement_basis(Y0, 7, p)
            assert len(X1) == 3 and len(Y1) == 3
            K = kernel_beta_basis(M, X1, Y1, p)
            assert len(K) == 4, (p, name, len(K))
            prof = profile_from_matrix_space(K, p)
            typ = TYPE_MAP[name]
            assert prof == TYPE_PROFILES[p][typ], (p, name, typ, prof)
            # hyperplane independence for the two dim-5 annihilator classes
            if name in ('R3b', 'R3c'):
                if name == 'R3b':
                    Rbig = R
                    assert len(Rbig) == 5 and len(L) == 4
                    X0b, X1b = L[:4], X1
                    count = 0
                    for Y0h in hyperplane_bases_5(Rbig, p):
                        Y1h = complement_basis(Y0h, 7, p)
                        Kh = kernel_beta_basis(M, X1b, Y1h, p)
                        assert len(Kh) == 4
                        assert profile_from_matrix_space(Kh, p) == typeA_prof
                        count += 1
                    assert count == (p**5 - 1)//(p - 1)
                else:  # R3c: dim L=5, vary X0
                    Lbig = L
                    assert len(Lbig) == 5 and len(R) == 4
                    Y0b, Y1b = R[:4], Y1
                    count = 0
                    for X0h in hyperplane_bases_5(Lbig, p):
                        X1h = complement_basis(X0h, 7, p)
                        Kh = kernel_beta_basis(M, X1h, Y1b, p)
                        assert len(Kh) == 4
                        assert profile_from_matrix_space(Kh, p) == typeA_prof
                        count += 1
                    assert count == (p**5 - 1)//(p - 1)
        print(f"F_{p}: all 13 classes associative, dim A^2=5, kernel profiles match Type A/B/C; "
              f"all hyperplane choices for R3b,R3c give Type A: OK")

def main():
    check_types()
    symbolic_minor_certificates()
    check_type_B_completion_lemma()
    check_type_C_templates()
    check_coordinate_pair_ranks()
    check_all_classes()
    print()
    print("Summary over every field K:")
    print("  m(K_A) = 41 and m(K_A') = 41  (codim c=3; R2 uses K_A, R3b and R3c use K_A' and its transpose)")
    print("  m(K_B) = 40  (codim c=4; R3a, R4ind, R4prop, R6)")
    print("  m(K_C) = 41  (codim c=3; R3d, N_all, N_mn, N_ml, N_nl, N_dist)")
    print("  13 classes: 9 with m=41 and 4 with m=40; none attains 42.")
    print("\nALL P25 CHECKS PASSED")

if __name__ == '__main__':
    main()
