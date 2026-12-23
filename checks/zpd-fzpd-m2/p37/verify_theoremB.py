#!/usr/bin/env python3
"""Standalone exact verifier for the audited Theorem B (swarm smy0btvxq, member m1).

Checks, over Z / finite fields (no floating point):
  1. The 24 word contractions span the 20-dimensional space W over EVERY field:
     an explicit 20x20 minor equals 1 (unimodular).
     The odd-characteristic decomposition basis {T+,T-} + 18 traceless word
     contractions has an explicit 20x20 minor of determinant -64, and the 18
     traceless rows have an 18x18 minor of determinant -16.  Thus over every
     field of characteristic != 2, W = span{T+,T-} + W2 is a direct sum and
     dim W2 = 18 (T+=tr(abc), T-=tr(acb), W2={sum tr(S_pi w_pi): S_pi in sl2}).
  2. 44 universal zero triples (all six word products zero) from uz44_cert.json:
     their tensors have an explicit 44x44 minor of determinant
     645488468627244630147072 = 2^68 * 3^7, nonzero over every field of
     characteristic not 2,3.  All 24 word contractions vanish on all 44 tensors.
     Hence ann(UZ)=W over every field of characteristic != 2,3.
  3. Diagonal-slice coefficient kernels: for each slot s=0,1,2 and each
     E01,E10, the kernel of the bilinear coefficient map is
       K0=span(e0-e1,e3-e5), K1=span(e2-e3,e1-e4), K2=span(e0-e2,e4-e5).
  4. The elementary bilinear vanishing lemma holds exhaustively over F_2,F_3,F_5,F_7.
  5. Linear-algebra intersection lemma spot checks and exact exceptional line:
     K_s, exception alpha=b(-q,1,q-1,1,q-1,-q); symbolic identities for the
     exceptional direction k0 in K0 cap (F alpha+K1) cap (F alpha+K2).
     (Exhaustive all-projective-lines scan over F5,F7,F11 is done by
      work/linlemma_scan.cpp, run from run_all.sh.)
"""
import itertools, json, os, sys
import numpy as np
import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
PERMS = [(0,1,2),(0,2,1),(1,0,2),(1,2,0),(2,0,1),(2,1,0)]

def word_matrix(pi):
    M = np.zeros((4,64), dtype=object)
    for i in range(4):
        for j in range(4):
            for k in range(4):
                mats = []
                for pos in pi:
                    idx = [i,j,k][pos]
                    Mu = np.zeros((2,2), dtype=int); Mu[idx//2, idx%2] = 1
                    mats.append(Mu)
                prod = mats[0] @ mats[1] @ mats[2]
                for r in range(4):
                    M[r, (i*4+j)*4+k] = int(prod[r//2, r%2])
    return M.astype(np.int64)

WM = [word_matrix(pi) for pi in PERMS]

def rank_rows(rows, p):
    """Rank and pivot columns of a list/array of rows over F_p."""
    B = [[int(x) % p for x in row] for row in rows]
    n = len(B); m = len(B[0]) if n else 0; r = 0; piv = []
    for c in range(m):
        pw = next((i for i in range(r,n) if B[i][c]), None)
        if pw is None: continue
        B[r], B[pw] = B[pw], B[r]
        inv = pow(B[r][c], -1, p)
        B[r] = [(x*inv) % p for x in B[r]]
        for i in range(n):
            if i != r and B[i][c]:
                f = B[i][c]
                B[i] = [(B[i][j] - f*B[r][j]) % p for j in range(m)]
        piv.append(c); r += 1
    return r, piv

def select_independent_rows(rows, p, target):
    B = {}; chosen = []
    for idx, row in enumerate(rows):
        v = [int(x) % p for x in row]
        for pc in sorted(B):
            if v[pc]:
                coef = v[pc]; br = B[pc]
                v = [(v[k] - coef*br[k]) % p for k in range(len(v))]
        pc = next((k for k in range(len(v)) if v[k]), None)
        if pc is not None:
            inv = pow(v[pc], -1, p)
            v = [(x*inv) % p for x in v]
            B[pc] = v; chosen.append(idx)
            if len(chosen) == target: break
    return chosen, sorted(B.keys())

def integer_det(M):
    return int(sp.Matrix([[int(x) for x in row] for row in M]).det(method='bareiss'))

def check_W_structure():
    print("== 1. Word-contraction space W and its odd-characteristic decomposition ==")
    rows24 = [row for M in WM for row in M]  # 6 words x 4 output entries
    # unimodular certificate valid over every field (find via mod 2 pivots)
    chosen_rows, cols = select_independent_rows(rows24, 2, 20)
    assert len(chosen_rows) == 20
    M = np.array(rows24, dtype=object)[np.ix_(chosen_rows, cols)]
    det_uni = integer_det(M)
    assert abs(det_uni) == 1, det_uni
    # four independent integral trace-cyclicity relations among the 24 rows
    rels = [
        [0,0,0,0,-1,0,0,-1,1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0],
        [-1,0,0,-1,0,0,0,0,0,0,0,0,1,0,0,1,0,0,0,0,0,0,0,0],
        [-1,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1,0,0,0,0],
        [0,0,0,0,-1,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1],
    ]
    for rel in rels:
        for j in range(64):
            assert sum(rel[i]*int(rows24[i][j]) for i in range(24)) == 0
    # The four relations have pairwise disjoint supports {8,11},{12,15},{16,19},{20,23},
    # so they are linearly independent over every field.
    for p in [2,3,5,7,11,13]:
        r, _ = rank_rows(rows24, p)
        assert r == 20, (p, r)
    print(f"   24 word rows: 4 independent integral trace relations + unimodular 20x20 minor det={det_uni}: OK (rank 20 over every field)")
    # odd-characteristic decomposition basis
    dec20 = [WM[0][0] + WM[0][3], WM[1][0] + WM[1][3]]  # T+, T-
    for M in WM:
        dec20 += [M[0] - M[3], M[1], M[2]]  # H_pi, X_pi, Y_pi
    dec20 = np.array(dec20, dtype=np.int64)
    for p in [3,5,7,11,13]:
        r, piv = rank_rows(dec20, p)
        assert r == 20, (p, r)
        r18, _ = rank_rows(dec20[2:], p)
        assert r18 == 18, (p, r18)
    _, piv20 = rank_rows(dec20, 3)
    det20 = integer_det(dec20[:, piv20[:20]])
    assert det20 == -64, det20
    _, piv18 = rank_rows(dec20[2:], 3)
    det18 = integer_det(dec20[2:, piv18[:18]])
    assert det18 == -16, det18
    # T+, T- are linearly independent
    assert rank_rows(dec20[:2], 5)[0] == 2
    print(f"   decomposition basis: 20x20 minor det={det20}, traceless 18x18 minor det={det18}: OK")
    print("   => over char != 2, W = span{T+,T-} (+) W2, dim W2=18, dim W=20.")
    return rows24, dec20

def check_universal_zeros(rows24):
    print("== 2. Universal-zero certificate and ann(UZ)=W for char != 2,3 ==")
    data = json.load(open(os.path.join(HERE, 'uz44_cert.json')))
    assert [tuple(x) for x in data['perms']] == PERMS
    triples = data['triples']; cols = data['cols']
    assert len(triples) == 44 and len(cols) == 44
    def mm(A,B):
        return np.array([A[0]*B[0]+A[1]*B[2], A[0]*B[1]+A[1]*B[3],
                         A[2]*B[0]+A[3]*B[2], A[2]*B[1]+A[3]*B[3]], dtype=object)
    rows = []
    for t_idx, triple in enumerate(triples):
        mats = [np.array(v, dtype=object) for v in triple]
        for pi in PERMS:
            prod = mm(mm(mats[pi[0]], mats[pi[1]]), mats[pi[2]])
            assert all(int(x) == 0 for x in prod), (t_idx, pi, prod)
        a, b, c = mats
        tensor = np.einsum('i,j,k->ijk', a, b, c).reshape(64)
        rows.append([int(x) for x in tensor])
    # all word contractions annihilate every universal-zero tensor
    for row in rows24:
        row = np.array(row, dtype=object)
        for t in rows:
            val = int(np.dot(row, np.array(t, dtype=object)))
            assert val == 0, val
    M = np.array(rows, dtype=object)[:, cols]
    det = integer_det(M)
    assert abs(det) == 2**68 * 3**7, det
    fac = sp.factorint(abs(det))
    print(f"   44 triples: all six word products zero; 44x44 minor det={det} = {fac}: OK")
    print("   all 24 word contractions vanish on the 44 tensors => W subset ann(UZ);")
    print("   dim W=20, dim span>=44 in dim 64 => ann(UZ)=W over every char != 2,3: OK")

def check_diagonal_kernels():
    print("== 3. Diagonal-slice coefficient kernels K_s ==")
    p, q, r, s = sp.symbols('p q r s')
    D1 = sp.Matrix([[p,0],[0,q]]); D2 = sp.Matrix([[r,0],[0,s]])
    mons = [p*r, p*s, q*r, q*s]
    expected = [
        [[1,-1,0,0,0,0],[0,0,0,1,0,-1]],
        [[0,0,-1,1,0,0],[0,-1,0,0,1,0]],
        [[-1,0,1,0,0,0],[0,0,0,0,-1,1]],
    ]
    for slot in range(3):
        rest = [t for t in range(3) if t != slot]
        for kk, E in [(1, sp.Matrix([[0,1],[0,0]])),
                      (2, sp.Matrix([[0,0],[1,0]]))]:
            cs = []
            for pi in PERMS:
                x = [None,None,None]
                x[slot] = E; x[rest[0]] = D1; x[rest[1]] = D2
                W = x[pi[0]] * x[pi[1]] * x[pi[2]]
                if kk == 1:
                    scalar = sp.expand(W[0,1]); others = [W[0,0], W[1,1], W[1,0]]
                else:
                    scalar = sp.expand(W[1,0]); others = [W[0,0], W[1,1], W[0,1]]
                assert all(sp.expand(z) == 0 for z in others)
                cs.append(scalar)
            rows = [[sp.Poly(c, *[p,q,r,s]).coeff_monomial(m) for m in mons] for c in cs]
            ns = sp.Matrix(rows).T.nullspace()
            vecs = [[int(x) for x in v] for v in ns]
            exp = expected[slot]
            assert len(vecs) == len(exp) == 2
            assert rank_rows(vecs, 1000003)[0] == 2
            assert rank_rows(vecs + exp, 1000003)[0] == 2
    print("   all 6 slot/entry combinations give kernels K0,K1,K2 as stated: OK")

def check_bilinear_lemma():
    print("== 4. Bilinear vanishing lemma (exhaustive over F_2,F_3,F_5,F_7) ==")
    for p in [2,3,5,7]:
        npairs = 0
        for a in itertools.product(range(p), repeat=4):
            if not any(a): continue
            # constraints on M (4 entries) from all x,y with x^T A y = 0
            constraints = []
            for x0 in range(p):
                for x1 in range(p):
                    for y0 in range(p):
                        for y1 in range(p):
                            L = (a[0]*x0*y0 + a[1]*x0*y1 + a[2]*x1*y0 + a[3]*x1*y1) % p
                            if L == 0:
                                constraints.append([(x0*y0)%p, (x0*y1)%p, (x1*y0)%p, (x1*y1)%p])
            r, _ = rank_rows(constraints, p)
            assert r == 3, (p, a, r)  # solution space of M is 1-dimensional = F*A
            npairs += 1
        print(f"   F_{p}: all {npairs} nonzero bilinear forms L have annihilator in (2,2) forms = F*L: OK")

def dimI_mod(alpha, p):
    K = [
      [[1,-1,0,0,0,0],[0,0,0,1,0,-1]],
      [[0,0,-1,1,0,0],[0,-1,0,0,1,0]],
      [[-1,0,1,0,0,0],[0,0,0,0,-1,1]],
    ]
    def nullspace(rows, m):
        B = [[x % p for x in row] for row in rows]
        n = len(B); r = 0; piv = []
        for c in range(m):
            pw = next((i for i in range(r,n) if B[i][c]), None)
            if pw is None: continue
            B[r],B[pw] = B[pw],B[r]
            inv = pow(B[r][c], -1, p); B[r] = [(x*inv)%p for x in B[r]]
            for i in range(n):
                if i != r and B[i][c]:
                    f = B[i][c]; B[i] = [(B[i][j]-f*B[r][j])%p for j in range(m)]
            piv.append(c); r += 1
        R = B[:r]; ps = set(piv); free = [c for c in range(m) if c not in ps]
        out = []
        for fc in free:
            v = [0]*m; v[fc] = 1
            for i,pc in enumerate(piv): v[pc] = (-R[i][fc])%p
            out.append(v)
        return out
    cons = []
    a = [x % p for x in alpha]
    for Ks in K:
        cons += nullspace([a] + Ks, 6)  # basis of (F alpha + K_s)^perp
    return len(nullspace(cons, 6))

def check_linear_lemma():
    print("== 5. Linear intersection lemma: exact exceptional line and spot checks ==")
    # symbolic exceptional direction
    b, q = sp.symbols('b q')
    alpha = [b*(-q), b, b*(q-1), b, b*(q-1), b*(-q)]
    k0 = [b*q*(-1), b*q, 0, b*q, 0, b*q*(-1)]
    k1 = [0, b*(q-1), b*(1-q), b*(q-1), b*(1-q), 0]
    k2 = [b*q*(q-1), 0, -b*q*(q-1), 0, -b*q*(q-1), b*q*(q-1)]
    def sub(u,v): return [sp.expand(u[i]-v[i]) for i in range(6)]
    def eqvec(u,v): return all(sp.expand(u[i]-v[i]) == 0 for i in range(6))
    assert eqvec(sub(k0,k1), alpha)
    assert eqvec(sub(k0,k2), [sp.expand(q*x) for x in alpha])
    # membership in K0,K1,K2
    def span(coefs, basis):
        return [sp.expand(sum(coefs[j]*basis[j][i] for j in range(len(coefs)))) for i in range(6)]
    K0b = [[1,-1,0,0,0,0],[0,0,0,1,0,-1]]
    K1b = [[0,0,-1,1,0,0],[0,-1,0,0,1,0]]
    K2b = [[-1,0,1,0,0,0],[0,0,0,0,-1,1]]
    assert eqvec(span([-b*q, b*q], K0b), k0)
    assert eqvec(k1, span([b*(q-1), b*(1-q)], K1b))
    assert eqvec(k2, span([-b*q*(q-1), b*q*(q-1)], K2b))
    assert sp.expand(sum(alpha)) == 0
    assert sp.expand(alpha[0]+alpha[3]+alpha[4]) == 0
    assert sp.expand(alpha[1]+alpha[2]+alpha[5]) == 0
    v2 = [1,0,-1,0,-1,1]
    inv = lambda z: sp.simplify(z)
    assert eqvec(v2, span([-1, 1], K2b))
    assert eqvec([sp.simplify(v2[i] + alpha[i]/(b*(q-1))) for i in range(6)],
                 span([-1/(q-1), 1/(q-1)], K0b))
    assert eqvec([sp.simplify(v2[i] + alpha[i]/(b*q)) for i in range(6)],
                 span([1/q, -1/q], K1b))
    # symbolic solution of x = lambda_s alpha + k_s (set b=1 for the rank, scaling alpha does not change I)
    a0 = [sp.expand(x.subs(b,1)) for x in alpha]
    rows_sys = []
    Klist = [K0b, K1b, K2b]
    for ss in range(3):
        for i in range(6):
            row = [0]*15
            row[i] = 1
            row[6+ss] = -a0[i]
            row[9+2*ss] = -Klist[ss][0][i]
            row[9+2*ss+1] = -Klist[ss][1][i]
            rows_sys.append(row)
    Msys = sp.Matrix(rows_sys)
    assert Msys.rank() == 13
    assert len(Msys.nullspace()) == 2
    print("   symbolic exceptional line: alpha=b(-q,1,q-1,1,q-1,-q), k0-k1=alpha, k0-k2=q*alpha,")
    print("   k0 in K0 cap (F alpha+K1) cap (F alpha+K2), S=C+=C-=0; v2=(1,0,-1,0,-1,1) in I(alpha), dim I=2: OK")
    # explicit finite checks of dim I
    for p in [5,7]:
        for qv in range(p):
            al = [(-qv)%p, 1, (qv-1)%p, 1, (qv-1)%p, (-qv)%p]
            dim = dimI_mod(al, p)
            if qv in (0,1): assert dim == 1, (p,qv,dim)
            else: assert dim == 2, (p,qv,dim)
        alinf = [(-1)%p, 0, 1, 0, 1, (-1)%p]
        assert dimI_mod(alinf, p) == 1
        # a few r_f=4 points
        for al in [[1,0,0,0,0,0],[1,1,1,1,1,1],[1,2,3,4,5,6]]:
            if p == 5: al = [x % p for x in al]
            else: al = [x % p for x in al]
            S = sum(al) % p; Cp = (al[0]+al[3]+al[4])%p
            if S != 0 or Cp != 0:
                assert dimI_mod(al, p) == 1, (p,al,dimI_mod(al,p))
    print("   over F_5,F_7: exceptional q=2..p-1 give dim I=2; q=0,1,infinity give dim 1; OK")

if __name__ == '__main__':
    rows24, dec20 = check_W_structure()
    check_universal_zeros(rows24)
    check_diagonal_kernels()
    check_bilinear_lemma()
    check_linear_lemma()
    print("ALL CHECKS PASSED.")
