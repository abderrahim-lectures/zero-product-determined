#!/usr/bin/env python3
"""Exact checks for results/p21-a09-dim7-kernel.md (ZPD-A09, dim 7 kernels).

Reproduction command (from the repository root):
    python3 results/scripts/p21_a09_dim7_kernel_check.py

All arithmetic is exact over F_2, F_3 and F_5 (modular linear algebra),
with symbolic determinant identities for the kernel types.  No sampling.
"""
import itertools, sys
from collections import Counter

# ----------------------------------------------------------------------
# finite-field linear algebra (small dimensions, pure Python)
# ----------------------------------------------------------------------
def rref(rows, p, ncols=None):
    if not rows:
        return [], []
    if ncols is None:
        ncols = len(rows[0])
    M = [[x % p for x in r] for r in rows]
    piv = []
    r = 0
    for c in range(ncols):
        pr = None
        for i in range(r, len(M)):
            if M[i][c]:
                pr = i
                break
        if pr is None:
            continue
        M[r], M[pr] = M[pr], M[r]
        inv = pow(M[r][c], -1, p)
        M[r] = [(x * inv) % p for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c]:
                f = M[i][c]
                M[i] = [(M[i][j] - f * M[r][j]) % p for j in range(ncols)]
        piv.append(c)
        r += 1
        if r == len(M):
            break
    return M[:r], piv

def rank(rows, p, ncols=None):
    if not rows:
        return 0
    if ncols is None:
        ncols = len(rows[0])
    return len(rref(rows, p, ncols)[0])

def span_basis(vecs, p, ncols=None):
    if not vecs:
        return []
    if ncols is None:
        ncols = len(vecs[0])
    R, _ = rref(vecs, p, ncols)
    return [tuple(r) for r in R]

def nullspace(rows, p, ncols):
    if not rows:
        return [tuple(1 if i == j else 0 for j in range(ncols)) for i in range(ncols)]
    R, piv = rref(rows, p, ncols)
    free = [j for j in range(ncols) if j not in piv]
    out = []
    for f in free:
        v = [0] * ncols
        v[f] = 1
        for i, c in enumerate(piv):
            v[c] = (-R[i][f]) % p
        out.append(tuple(v))
    return out

def vsub(a, b, p):
    return tuple((x - y) % p for x, y in zip(a, b))

def complement_basis(sub, p, n):
    B = span_basis(sub, p, n)
    _, piv = rref(B, p, n) if B else ([], [])
    used = set(piv)
    return [tuple(1 if j == i else 0 for j in range(n)) for i in range(n) if i not in used]

class Alg:
    def __init__(self, n, p, mult):
        self.n, self.p, self.mult = n, p, mult

    def mul(self, a, b):
        n, p = self.n, self.p
        out = [0] * n
        for i, ai in enumerate(a):
            if ai:
                for j, bj in enumerate(b):
                    if bj:
                        c = (ai * bj) % p
                        row = self.mult[i][j]
                        for k in range(n):
                            out[k] = (out[k] + c * row[k]) % p
        return tuple(out)

    def check_assoc(self):
        n, p = self.n, self.p
        E = [tuple(1 if k == i else 0 for k in range(n)) for i in range(n)]
        for i in range(n):
            for j in range(n):
                for l in range(n):
                    if self.mul(self.mul(E[i], E[j]), E[l]) != self.mul(E[i], self.mul(E[j], E[l])):
                        return False, (i, j, l)
        return True, None

    def product_subspace(self, U, V):
        return span_basis([self.mul(a, b) for a in U for b in V], self.p, self.n)

    def powers(self, maxk=12):
        n, p = self.n, self.p
        E = [tuple(1 if k == i else 0 for k in range(n)) for i in range(n)]
        A = E
        out = []
        for k in range(1, maxk + 1):
            out.append(A)
            if not A:
                break
            A = self.product_subspace(A, E)
            if k > 1 and A == out[-1]:
                break
        return out

    def ann_l(self):
        n, p = self.n, self.p
        rows = []
        for j in range(n):
            for t in range(n):
                rows.append([self.mult[i][j][t] for i in range(n)])
        return nullspace(rows, p, n)

    def ann_r(self):
        n, p = self.n, self.p
        rows = []
        for i in range(n):
            for t in range(n):
                rows.append([self.mult[i][k][t] for k in range(n)])
        return nullspace(rows, p, n)

    def center(self):
        n, p = self.n, self.p
        rows = []
        for j in range(n):
            for t in range(n):
                rows.append([(self.mult[i][j][t] - self.mult[j][i][t]) % p for i in range(n)])
        return nullspace(rows, p, n)

    def idempotents(self):
        n, p = self.n, self.p
        out = []
        for a in itertools.product(range(p), repeat=n):
            if any(a) and self.mul(a, a) == a:
                out.append(a)
        return out

    def is_nilpotent(self):
        n = self.n
        A = [tuple(1 if k == i else 0 for k in range(n)) for i in range(n)]
        E = A[:]
        for _ in range(n + 2):
            if not A:
                return True
            A = self.product_subspace(A, E)
        return False

def intersection(U, V, p, n):
    if not U or not V:
        return []
    rows = []
    for coord in range(n):
        rows.append([U[i][coord] for i in range(len(U))] + [(-V[j][coord]) % p for j in range(len(V))])
    ns = nullspace(rows, p, len(U) + len(V))
    vecs = []
    for v in ns:
        vecs.append(tuple(sum(v[i] * U[i][k] for i in range(len(U))) % p for k in range(n)))
    return span_basis(vecs, p, n)

def kernel_beta(A, X1, Y1):
    p = A.p
    cols = [A.mul(x, y) for x in X1 for y in Y1]
    M = [[cols[idx][t] for idx in range(len(cols))] for t in range(A.n)]
    return nullspace(M, p, len(cols))

def mat_rank(c, p):
    rows = [[c[3 * i + j] % p for j in range(3)] for i in range(3)]
    return rank(rows, p, 3)

def rank_profile(K, p):
    k = len(K)
    cnt = Counter()
    for coeffs in itertools.product(range(p), repeat=k):
        c = [0] * 9
        for a, v in zip(coeffs, K):
            if a:
                for i in range(9):
                    c[i] = (c[i] + a * v[i]) % p
        cnt[mat_rank(tuple(c), p)] += 1
    return dict(sorted(cnt.items()))

def all_subspaces(k, p, d):
    if d == 0:
        return [()]
    if d == k:
        return [tuple(tuple(1 if j == i else 0 for j in range(k)) for i in range(k))]
    res = []
    for piv in itertools.combinations(range(k), d):
        free = [(i, c) for i in range(d) for c in range(k) if c not in piv and c > piv[i]]
        for vals in itertools.product(range(p), repeat=len(free)):
            M = [[0] * k for _ in range(d)]
            for i, c in enumerate(piv):
                M[i][c] = 1
            for (i, c), v in zip(free, vals):
                M[i][c] = v
            res.append(tuple(tuple(r) for r in M))
    return res

def alpha_K(K, p):
    """Max dim of affine subspace of span(K) all of whose matrices have rank 3,
    or -1 if there is no invertible element."""
    k = len(K)
    elems = list(itertools.product(range(p), repeat=k))
    def idx(co):
        z = 0
        for a in co:
            z = z * p + a
        return z
    inv = set()
    for co in elems:
        c = tuple(sum(co[j] * K[j][i] for j in range(k)) % p for i in range(9))
        if mat_rank(c, p) == 3:
            inv.add(idx(co))
    if not inv:
        return -1
    for d in range(k, -1, -1):
        for W in all_subspaces(k, p, d):
            Wels = []
            for cw in itertools.product(range(p), repeat=d):
                Wels.append(tuple(sum(cw[t] * W[t][j] for t in range(d)) % p for j in range(k)))
            seen = set()
            for v in elems:
                cos = [tuple((v[j] + w[j]) % p for j in range(k)) for w in Wels]
                key = tuple(sorted(idx(x) for x in cos))
                if key in seen:
                    continue
                seen.add(key)
                if all(idx(x) in inv for x in cos):
                    return d
    return -1

def alg_from_products(n, p, names, products):
    idx = {w: i for i, w in enumerate(names)}
    mult = [[tuple([0] * n) for _ in range(n)] for __ in range(n)]
    for a, b, outdict in products:
        vec = [0] * n
        for cname, val in outdict.items():
            vec[idx[cname]] = (vec[idx[cname]] + val) % p
        mult[idx[a]][idx[b]] = tuple(vec)
    return Alg(n, p, mult)

# ----------------------------------------------------------------------
# the eight non-nilpotent classes in the decomposition class (all fields)
# ----------------------------------------------------------------------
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

# ----------------------------------------------------------------------
# the five nilpotent classes in the decomposition class (dim A^3 = 1)
# ----------------------------------------------------------------------
def build_b3_1(p, m, n, ell):
    """Basis x,y,xx,xy,yx,yy,z; beta(x^i y^j)=basis word,
    T(u,v,w)=m(u)n(v)ell(w) gives V*B and B*V products into K z."""
    names = ['x','y','xx','xy','yx','yy','z']
    idx = {w: i for i, w in enumerate(names)}
    M = [[[0]*7 for _ in range(7)] for __ in range(7)]
    for iu, u in enumerate(['x','y']):
        for iv, v in enumerate(['x','y']):
            M[idx[u]][idx[v]][idx[u+v]] = 1
    for iu in (0, 1):
        for iv in (0, 1):
            for iw in (0, 1):
                b = 2 + 2*iv + iw
                val = m[iu]*n[iv]*ell[iw] % p
                if val:
                    M[iu][b][6] = (M[iu][b][6] + val) % p
                val = m[iv]*n[iw]*ell[iu] % p
                if val:
                    M[b][iu][6] = (M[b][iu][6] + val) % p
    return Alg(7, p, [[tuple(r) for r in row] for row in M])

def build_nilpotent(p):
    a, b, c = (1,0), (0,1), (1,1)
    return {
        'N_all':  build_b3_1(p, a, a, a),
        'N_mn':   build_b3_1(p, a, a, b),
        'N_ml':   build_b3_1(p, a, b, a),
        'N_nl':   build_b3_1(p, a, b, b),
        'N_dist': build_b3_1(p, a, b, c),
    }

def invariants(A, p):
    n = A.n
    E = [tuple(1 if k == i else 0 for k in range(n)) for i in range(n)]
    A2 = A.product_subspace(E, E)
    A3 = A.product_subspace(A2, E)
    L = span_basis(A.ann_l(), p, n)
    R = span_basis(A.ann_r(), p, n)
    Z = intersection(L, R, p, n)
    center = span_basis(A.center(), p, n)
    comm = span_basis([vsub(A.mul(a, b), A.mul(b, a), p) for a in E for b in E], p, n)
    res = {
        'dimA2': len(A2), 'dimA3': len(A3),
        'ann_l': len(L), 'ann_r': len(R), 'Ann': len(Z),
        'center': len(center), 'comm': len(comm),
        'nilpotent': A.is_nilpotent(),
        'nidem': len(A.idempotents()),
        'powers': [len(P) for P in A.powers(8)[:6]],
    }
    if len(L) >= 4 and len(R) >= 4:
        X0 = L[:4]
        Y0 = R[:4]
        X1 = complement_basis(X0, p, n)
        Y1 = complement_basis(Y0, p, n)
        K = kernel_beta(A, X1, Y1)
        res['Kdim'] = len(K)
        res['Kprof'] = rank_profile(K, p)
        res['alpha'] = alpha_K(K, p)
    return res

def tensor_orbit_equiv(p, t1, t2):
    """Check if two trilinear tensors on F_p^2 (8 entries, index i*4+j*2+k)
    are equivalent under GL_2(F_p) and a nonzero scalar."""
    def mats(p):
        for a,b,c,d in itertools.product(range(p), repeat=4):
            if (a*d - b*c) % p:
                yield a,b,c,d
    def transform(t, g, c):
        a,b,c0,d = g
        # g e_0 = a e0 + c0 e1, g e_1 = b e0 + d e1 (columns)
        Tinv = t
        out = [0]*8
        cols = [(a, c0), (b, d)]
        for i in range(2):
            for j in range(2):
                for k in range(2):
                    val = 0
                    for ii in range(2):
                        for jj in range(2):
                            for kk in range(2):
                                val += t[ii*4+jj*2+kk] * cols[i][ii] * cols[j][jj] * cols[k][kk]
                    out[i*4+j*2+k] = (c * val) % p
        return tuple(out)
    for g in mats(p):
        for c in range(1,p):
            if transform(t1,g,c)==tuple(t2):
                return True
    return False

def format_prof(prof):
    return '{' + ','.join(f'{k}:{v}' for k, v in sorted(prof.items())) + '}'

def main():
    print('=== P21 exact checks (ZPD-A09 dimension-7 kernels) ===')
    for p in (2, 3):
        print(f'--- F_{p} ---')
        classes = build_non_nilpotent(p)
        classes.update(build_nilpotent(p))
        for name, A in classes.items():
            ok, info = A.check_assoc()
            assert ok, (name, info)
            inv = invariants(A, p)
            assert inv['dimA2'] == 5, (name, inv)
            print(f'{name}: Ann(l,r,Ann)=({inv["ann_l"]},{inv["ann_r"]},{inv["Ann"]}) '
                  f'A^3={inv["dimA3"]} center={inv["center"]} nilp={inv["nilpotent"]} '
                  f'K={format_prof(inv["Kprof"])} alpha={inv["alpha"]}')
        # all 8 non-nilpotent classes occur over both fields: are they pairwise distinct by invariants?
        invs = []
        for name in build_non_nilpotent(p):
            inv = invariants(classes[name], p)
            invs.append((name, (inv['ann_l'], inv['ann_r'], inv['Ann'], inv['dimA3'],
                                inv['center'], inv['comm'], inv['nidem'], inv['nilpotent'])))
        assert len(set(t[1] for t in invs)) == len(invs), 'non-nilpotent invariants collide'
        print('non-nilpotent invariant tuples pairwise distinct:', len(invs))
        # pairwise non-isomorphism of the five nilpotent classes: trilinear tensors T=m⊗n⊗l
        a, b, cvec = (1,0), (0,1), (1,1)
        patterns = {'N_all':(a,a,a), 'N_mn':(a,a,b), 'N_ml':(a,b,a),
                    'N_nl':(a,b,b), 'N_dist':(a,b,cvec)}
        def tensor_of(m, n, l):
            return tuple((m[i]*n[j]*l[k]) % p for i in range(2) for j in range(2) for k in range(2))
        ts = {name: tensor_of(*pat) for name, pat in patterns.items()}
        names_n = list(patterns)
        for i in range(len(names_n)):
            for j in range(i+1, len(names_n)):
                assert not tensor_orbit_equiv(p, ts[names_n[i]], ts[names_n[j]]), (names_n[i], names_n[j])
        print('nilpotent classes pairwise non-equivalent by GL_2 orbit of T: 5')
        print(f'total decomposition classes over F_{p}:', len(classes))
        # exact PGL2 orbit counts on P((T^3)^*) for the A_lambda family
        W3 = [(a,b,c) for a in range(2) for b in range(2) for c in range(2)]
        W3i = {w:i for i,w in enumerate(W3)}
        def gl2(p):
            return [(a,b,c,d) for a,b,c,d in itertools.product(range(p),repeat=4)
                    if (a*d-b*c)%p]
        def act_lam(lam, g):
            a,b,c,d = g
            M = ((a,c),(b,d))
            out=[0]*8
            for wi,w in enumerate(W3):
                coef=0
                for t in W3:
                    cc=1
                    for k in range(3):
                        cc=(cc*M[w[k]][t[k]])%p
                    if cc: coef=(coef+cc*lam[W3i[t]])%p
                out[wi]=coef
            return tuple(out)
        def proj_norm(lam):
            for x in lam:
                if x%p:
                    inv=pow(x%p,-1,p)
                    return tuple((y*inv)%p for y in lam)
            return None
        proj=set()
        for v in itertools.product(range(p),repeat=8):
            if any(v): proj.add(proj_norm(v))
        G=gl2(p); seen=set(); reps=[]
        for v in sorted(proj):
            if v in seen: continue
            orb=set(proj_norm(act_lam(v,g)) for g in G)
            seen |= orb; reps.append(v)
        assert len(reps) == (51 if p==2 else 161), (p,len(reps))
        # count of decomposition-class orbits among all lambda orbits
        def build_lambda_alg(lam):
            m = [[[0]*7 for _ in range(7)] for __ in range(7)]
            for a in (0,1):
                for b in (0,1):
                    m[a][b][2+2*a+b] = 1
            for a in (0,1):
                for b in (0,1):
                    for c in (0,1):
                        idx = 2+2*b+c
                        val = lam[W3i[(a,b,c)]]
                        if val:
                            m[a][idx][6] = (m[a][idx][6]+val)%p
                            m[2+2*a+b][c][6] = (m[2+2*a+b][c][6]+val)%p
            return Alg(7,p,[[tuple(r) for r in row] for row in m])
        decomp=0
        for lam in reps:
            A = build_lambda_alg(lam)
            ok, info = A.check_assoc(); assert ok, info
            E = [tuple(1 if k==i else 0 for k in range(7)) for i in range(7)]
            assert len(A.product_subspace(E,E)) == 5
            if len(span_basis(A.ann_l(),p,7)) >= 4 and len(span_basis(A.ann_r(),p,7)) >= 4:
                decomp += 1
        assert decomp == 5, (p,decomp)
        print(f'F_{p}: A_lambda PGL2 orbits={len(reps)}, decomposition-class orbits={decomp}')
        # Lemma 4.3: dim(RV+VR)>=6 for every 2-subspace R of V tensor V
        for R in all_subspaces(4,p,2):
            rows=[]
            for r in R:
                for c in (0,1):
                    row=[0]*8
                    for ab in range(4):
                        if r[ab]:
                            a=ab//2; b=ab%2
                            row[4*a+2*b+c] = (row[4*a+2*b+c]+r[ab])%p
                    rows.append(row)
                    row=[0]*8
                    for ab in range(4):
                        if r[ab]:
                            a=ab//2; b=ab%2
                            row[4*c+2*a+b] = (row[4*c+2*a+b]+r[ab])%p
                    rows.append(row)
            assert rank(rows,p,8)>=6, (p,R)
        print(f'F_{p}: Lemma 4.3 verified on all 2-subspaces of V tensor V')
    # rank profile formulas for kernel Types A,B,C over F_q
    for q in (2, 3, 5):
        # Type A: matrices [[0,0,0],[0,a,b],[0,c,d]]
        typeA = Counter()
        typeB = Counter()
        typeC = Counter()
        for a, b, c, d in itertools.product(range(q), repeat=4):
            MA = [0,0,0, 0,a,b, 0,c,d]
            MB = [0,b,c, d,0,0, a,0,0]
            MC = [0,a,0, a,b,c, 0,d,0]
            for M, cnt in ((MA, typeA), (MB, typeB), (MC, typeC)):
                rows = [[M[3*i+j] for j in range(3)] for i in range(3)]
                cnt[rank(rows, q, 3)] += 1
        assert typeA[0] == typeB[0] == typeC[0] == 1 and 3 not in typeA and 3 not in typeB and 3 not in typeC
        assert typeA[1] == (q-1)*(q+1)**2
        assert typeB[1] == 2*(q*q-1)
        assert typeC[1] == (q-1)*(2*q+1)
        assert sum(typeA.values()) == q**4 == sum(typeB.values()) == sum(typeC.values())
        print(f'F_{q}: TypeA={dict(sorted(typeA.items()))} TypeB={dict(sorted(typeB.items()))} TypeC={dict(sorted(typeC.items()))}')
    # outside-decomposition witnesses and m(A)=42 example at F2/F3
    for p in (2, 3):
        # K^5 + N_2
        A = alg_from_products(7, p, ['e1','e2','e3','e4','e5','n1','n2'],
                              [(f'e{i}', f'e{i}', {f'e{i}': 1}) for i in range(1, 6)])
        ok, info = A.check_assoc(); assert ok, info
        inv = invariants(A, p); assert inv['dimA2'] == 5 and inv['ann_l'] == 2 and inv['ann_r'] == 2
        # K + N6 rank-functional (l,r)=(2,5)
        n = 7
        mult = [[tuple([0]*n) for _ in range(n)] for __ in range(n)]
        mult[0][0] = (1,0,0,0,0,0,0)
        for i in range(1, 7):
            for j in range(1, 7):
                if j == 3:
                    v = [0]*n
                    for k in range(4):
                        v[3+k] = 1 if i == 3+k else 0
                    mult[i][j] = tuple(v)
        B = Alg(n, p, mult)
        ok, info = B.check_assoc(); assert ok, info
        invB = invariants(B, p); assert invB['dimA2'] == 5 and invB['ann_l'] == 2 and invB['ann_r'] == 5
        # A_(3,2) attaining m(A)=42: basis x,y,x2,xy,yx,x3,x2y with y^2=0 and truncation
        words = [('x',), ('y',), ('x','x'), ('x','y'), ('y','x'), ('x','x','x'), ('x','x','y')]
        wmap = {w: i for i, w in enumerate(words)}
        def word(i):
            return words[i]
        def mulword(w1, w2):
            w = w1 + w2
            if len(w) > 3:
                return None
            if any(w[k] == 'y' and w[k+1] == 'y' for k in range(len(w)-1)):
                return None
            return w if w in wmap else None
        C = Alg(7, p, [[tuple([0]*7) for _ in range(7)] for __ in range(7)])
        M = [[[0]*7 for _ in range(7)] for __ in range(7)]
        for i, wi in enumerate(words):
            for j, wj in enumerate(words):
                w = mulword(wi, wj)
                if w is not None:
                    M[i][j][wmap[w]] = 1
        C = Alg(7, p, [[tuple(r) for r in row] for row in M])
        ok, info = C.check_assoc(); assert ok, info
        E = [tuple(1 if k == i else 0 for k in range(7)) for i in range(7)]
        C2 = C.product_subspace(E, E)
        Lc = span_basis(C.ann_l(), p, 7); Rc = span_basis(C.ann_r(), p, 7)
        assert len(C2) == 5 and len(Lc) == 4 and len(Rc) == 3
        X1 = complement_basis(Lc, p, 7); Y1 = complement_basis(Rc, p, 7)
        assert len(X1) == 3 and len(Y1) == 4
        K = kernel_beta(C, X1, Y1)
        assert len(K) == 7
        # X1=<x,y,x^2> = indices 0,1,2; Y1=<x,y,x^2,xy> = indices 0,1,2,3
        # K is the span of the 3x4 block matrices M(a,b,c,d,e,f,g) from m5:
        # rows: [0,0,a,b], [0,c,d,e], [-a,-b,f,g].
        def block(a,b,c,d,e,f,g):
            return tuple([0,0,a%p,b%p, 0,c%p,d%p,e%p, (-a)%p,(-b)%p,f%p,g%p])
        block_basis = [block(1,0,0,0,0,0,0), block(0,1,0,0,0,0,0),
                       block(0,0,1,0,0,0,0), block(0,0,0,1,0,0,0),
                       block(0,0,0,0,1,0,0), block(0,0,0,0,0,1,0),
                       block(0,0,0,0,0,0,1)]
        assert rank(K + block_basis, p, 12) == 7
        # affine subspace a=1,c=1 (codim 2 in K): the top-left 3x3 minor using
        # columns 1,2,3 is det = a^2 c = 1, so every element has 3x4 block rank 3
        # and hence 7x7 tensor rank >= 3.  Dimension = 37 + (7-2) = 42.
        for vals in itertools.product(range(p), repeat=5):
            b,d,e,f,g = vals
            Mb = block(1,b,1,d,e,f,g)
            mat34 = [list(Mb[4*i:4*i+4]) for i in range(3)]
            assert rank(mat34, p, 4) == 3
        print(f'F_{p}: outside witnesses K^5+N2 (2,2), K+N6 (2,5); A_(3,2) (4,3) Kdim=7, m(A)=42 flat verified')
    print('ALL P21 CHECKS PASSED')

if __name__ == '__main__':
    main()
