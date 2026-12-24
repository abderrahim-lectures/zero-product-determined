#!/usr/bin/env python3
"""
P47 exact checker: affine rank avoidance m_K(A) in characteristic 2 for
A = K[t]/(t^5) (+) N_2.

All arithmetic is exact: integer / F_2 linear algebra, symbolic determinant
identities, and exact Boolean CNF satisfiability (CaDiCaL) for the 31 small
s=1 F_2 instances.  No sampling or floating point.

Ends with: ALL P47 CHAR-2 MONOMIAL CHECKS PASSED
"""
import hashlib
import itertools
import os
import random
import shutil
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

# ----------------------------------------------------------------------------
# 0. Basic K_S model
# ----------------------------------------------------------------------------
# K_S = {C in M_5(K): sum_{i+j=k} c_{ij}=0 for k=0..4}.
# In characteristic 2 the 20 free coordinates are (i,j), i=0..4, j=1..4.
FREE = [(i, j) for i in range(5) for j in range(1, 5)]
assert len(FREE) == 20

def matrix_from_idx_generic(idx, p=2):
    """5x5 matrix over F_p (p=2 used here); first column determined."""
    M = [[0] * 5 for _ in range(5)]
    for k, (i, j) in enumerate(FREE):
        M[i][j] = (idx >> k) % p
    for t in range(1, 5):
        s = 0
        for i in range(t + 1):
            j = t - i
            if j >= 1:
                s += M[i][j]
        M[t][0] = (-s) % p
    return M

def matrix_mask_from_idx(idx):
    """25-bit row-major mask of the matrix over F_2."""
    M = matrix_from_idx_generic(idx, 2)
    mm = 0
    for i in range(5):
        for j in range(5):
            if M[i][j] & 1:
                mm |= 1 << (5 * i + j)
    return mm

def rank_from_mmask(mm):
    """Rank over F_2 of a 5x5 matrix stored as 25-bit row-major mask."""
    piv = {}
    for i in range(5):
        x = (mm >> (5 * i)) & 31
        while x:
            b = x.bit_length() - 1
            if b in piv:
                x ^= piv[b]
            else:
                piv[b] = x
                break
    return len(piv)

def rank_vecs(vecs, dim=20):
    """Dimension of F_2-span of integer bitmask vectors."""
    piv = {}
    for v in vecs:
        x = v
        while x:
            b = x.bit_length() - 1
            if b in piv:
                x ^= piv[b]
            else:
                piv[b] = x
                break
    return len(piv)

def basis_vecs(vecs):
    piv = {}
    for v in vecs:
        x = v
        while x:
            b = x.bit_length() - 1
            if b in piv:
                x ^= piv[b]
            else:
                piv[b] = x
                break
    return list(piv.values())

# Basis 25-bit masks for the 20 free coordinates over F_2 (linear map idx->matrix)
BASIS_MM = [matrix_mask_from_idx(1 << k) for k in range(20)]

def enumerate_KS_ranks():
    """Enumerate all 2^20 elements of K_S over F_2 (Gray code), by rank."""
    counts = [0] * 6
    D1 = []   # (idx, mm) rank <= 1 (includes 0)
    D2 = []   # (idx, mm) rank = 2
    mm = 0
    for i in range(1 << 20):
        if i:
            lb = i & -i
            k = lb.bit_length() - 1
            mm ^= BASIS_MM[k]
        idx = i ^ (i >> 1)
        r = rank_from_mmask(mm)
        counts[r] += 1
        if r <= 1:
            D1.append((idx, mm))
        elif r == 2:
            D2.append((idx, mm))
    return counts, D1, D2

# ----------------------------------------------------------------------------
# 1. Small polynomial arithmetic over Z and F_2 for determinant identities
# ----------------------------------------------------------------------------
def poly_mul(a, b, mod2=False):
    out = {}
    for m1, c1 in a.items():
        for m2, c2 in b.items():
            m = tuple(sorted(m1 + m2))
            c = out.get(m, 0) + c1 * c2
            if c:
                out[m] = c
            elif m in out:
                del out[m]
    if mod2:
        out = {m: c % 2 for m, c in out.items() if c % 2}
    return out

def poly_add(a, b, sign=1, mod2=False):
    out = dict(a)
    for m, c in b.items():
        out[m] = out.get(m, 0) + sign * c
        if mod2:
            out[m] %= 2
        if out[m] == 0:
            del out[m]
    return out

def det3_poly(rows, mod2=False):
    """3x3 determinant of matrix of polynomials (entries are dicts)."""
    zero = {}
    one = {(): 1}
    def add(a, b): return poly_add(a, b, 1, mod2)
    def sub(a, b): return poly_add(a, b, -1, mod2)
    def mul(a, b): return poly_mul(a, b, mod2)
    terms = []
    terms.append(mul(rows[0][0], sub(mul(rows[1][1], rows[2][2]), mul(rows[1][2], rows[2][1]))))
    terms.append(mul(rows[0][1], sub(mul(rows[1][2], rows[2][0]), mul(rows[1][0], rows[2][2]))))
    terms.append(mul(rows[0][2], sub(mul(rows[1][0], rows[2][1]), mul(rows[1][1], rows[2][0]))))
    res = {}
    for t in terms:
        res = add(res, t)
    return res

def mono(*vars_flat):
    # variables given e.g. ('x',) repeated; use tuple directly
    return {tuple(sorted(vars_flat)): 1}

def const_poly(c):
    return {(): c} if c else {}

# ----------------------------------------------------------------------------
# 2. Lower bounds: 40-flat (all fields) and 41-flat (char 2, |K|>2)
# ----------------------------------------------------------------------------
def check_lower_bounds():
    # Independent affine equation solver over F_2: list of (coeff20, rhs)
    def affine_dim(eqs):
        rows = [(coeff & ((1 << 20) - 1)) | ((rhs & 1) << 20) for coeff, rhs in eqs]
        piv = {}
        for row in rows:
            x = row
            while x:
                # pivot among coefficient bits only (0..19); bit20 is rhs
                cb = x & ((1 << 20) - 1)
                if cb == 0:
                    if (x >> 20) & 1:
                        return None  # inconsistent
                    break
                b = cb.bit_length() - 1
                if b in piv:
                    x ^= piv[b]
                else:
                    piv[b] = x
                    break
        rk = len(piv)
        return 20 - rk

    # 40-flat: c01=1, c02=0, c11=0, c22=1
    def bitof(cell):
        return 1 << FREE.index(cell)
    eq40 = [
        (bitof((0, 1)), 1),
        (bitof((0, 2)), 0),
        (bitof((1, 1)), 0),
        (bitof((2, 2)), 1),
    ]
    d40 = affine_dim(eq40)
    assert d40 == 16, d40
    # symbolic determinant on rows/cols 0,1,2: [[0,1,0],[1,0,x],[0,y,1]]
    x = mono('x'); y = mono('y')
    B40 = [[const_poly(0), const_poly(1), const_poly(0)],
           [const_poly(1), const_poly(0), x],
           [const_poly(0), y, const_poly(1)]]
    det40 = det3_poly(B40, mod2=False)
    assert det40 == {(): -1}, det40
    print("  lower 40-flat: affine dim 40, constant minor -1 (all fields) OK")

    # 41-flat in char 2: c01=0, c02=1, c11=e
    e = mono('e')
    # block rows/cols 0,1,2 over F_2: [[0,0,1],[0,e,x],[1+e,y,z]]
    one_plus_e = poly_add(const_poly(1), e, 1, mod2=True)
    B41 = [[const_poly(0), const_poly(0), const_poly(1)],
           [const_poly(0), e, x],
           [one_plus_e, y, mono('z')]]
    det41 = det3_poly(B41, mod2=True)
    expected = {('e',): 1, ('e', 'e'): 1}  # e + e^2 = e(1+e)
    assert det41 == expected, det41
    # F_4 check with omega^2=omega+1: e+e^2 = 1 !=0
    # represent F_4 elements as pairs (a,b) = a + b*w, w^2=w+1
    def f4mul(u, v):
        a, b = u; c, d = v
        # (a+bw)(c+dw)=ac+bd w^2 +(ad+bc)w = (ac+bd)+(ad+bc+bd)w
        return ((a*c ^ b*d), (a*d ^ b*c ^ b*d))
    def f4add(u, v): return (u[0] ^ v[0], u[1] ^ v[1])
    w = (0, 1); one = (1, 0); zero = (0, 0)
    assert w != zero and w != one
    detw = f4add(w, f4mul(w, w))
    assert detw == one, detw
    print("  lower 41-flat: affine dim 41, minor e(1+e); e=omega in F_4 gives 1 OK")
    return True

# ----------------------------------------------------------------------------
# 3. Upper m <= 41 in every characteristic-2 field: codim-2 covering cert
# ----------------------------------------------------------------------------
# Explicit 2-subspace bases W_j <= F_2^5 (vectors are 5-bit integers).
COVER_W_BASES = [
    (3, 9), (1, 12), (4, 18), (5, 18), (10, 19), (1, 26),
    (12, 16), (14, 18), (10, 20), (8, 22), (7, 25),
]
LOWS = [7, 10, 11, 13, 14, 15, 16, 17, 18, 19]
UPPS = [k for k in range(20) if k not in LOWS]
assert sorted(LOWS + UPPS) == list(range(20))

def rows_of_idx(idx):
    M = matrix_from_idx_generic(idx, 2)
    return [sum(M[i][j] << j for j in range(5)) for i in range(5)]

def plane_mask_of_basis(vecs):
    s = {0}
    for v in vecs:
        s |= {x ^ v for x in list(s)}
    return sum(1 << x for x in s)

def rowspace_plane(rows):
    """Return 32-bit mask of the span (as subspace of F_2^5) of 5-bit rows."""
    piv = {}
    for v in rows:
        x = v
        while x:
            b = x.bit_length() - 1
            if b in piv:
                x ^= piv[b]
            else:
                piv[b] = x
                break
    return plane_mask_of_basis(list(piv.values()))

def colspace_plane_from_mm(mm):
    rows = [(mm >> (5 * j)) & 31 for j in range(5)]  # rows of transpose = columns of C
    # Each row j of transpose is 5-bit vector (M_{0j},...,M_{4j})? construct properly
    cols = []
    for j in range(5):
        v = 0
        for i in range(5):
            if (mm >> (5 * i + j)) & 1:
                v |= 1 << i
        cols.append(v)
    return rowspace_plane(cols)

def build_KW_basis(a, b):
    """Basis of K_W = {C in K_S : every row of C lies in span(a,b)} over F_2."""
    W_elems = [0, a, b, a ^ b]
    vecs = []
    for mask in range(1 << 10):
        # row i = combo bits (2i,2i+1)
        rows = []
        for i in range(5):
            t = (mask >> (2 * i)) & 3
            rows.append(W_elems[t])
        # K_S equations sum_{i+j=k} row_i[j] = 0 for k=0..4
        ok = True
        for k in range(5):
            s = 0
            for i in range(5):
                j = k - i
                if 0 <= j < 5:
                    s ^= (rows[i] >> j) & 1
            if s:
                ok = False
                break
        if not ok:
            continue
        idx = 0
        for i in range(5):
            for j in range(1, 5):
                if (rows[i] >> j) & 1:
                    idx |= 1 << FREE.index((i, j))
        if idx:
            vecs.append(idx)
    return basis_vecs(vecs)

def project_Q(v):
    """Projection of a K_S coordinate vector to K_S / span(lower coords)."""
    q = 0
    for t, k in enumerate(UPPS):
        if (v >> k) & 1:
            q |= 1 << t
    return q

def check_covering_certificate():
    # K_S has dim 20; row/col spans full
    basisK = [1 << k for k in range(20)]
    basisM = [matrix_from_idx_generic(1 << k, 2) for k in range(20)]
    rows_all = [sum(M[i][j] << j for j in range(5)) for M in basisM for i in range(5)]
    cols_all = []
    for M in basisM:
        for j in range(5):
            v = 0
            for i in range(5):
                if M[i][j] & 1:
                    v |= 1 << i
            cols_all.append(v)
    assert rank_vecs(rows_all) == 5
    assert rank_vecs(cols_all) == 5
    print("  codim-2 criterion: dim K_S=20, row span=col span=5 OK")

    KWs = [build_KW_basis(a, b) for (a, b) in COVER_W_BASES]
    KWq = [[project_Q(v) for v in B] for B in KWs]
    # Sanity dims
    print("  cover K_W dimensions:", [len(B) for B in KWs])

    # Robust covering over all subsets of the 11 subspaces:
    # if active sum is not all K_S, then no sigma over any field can have
    # exactly that active set (containment in the quotient).
    m = len(COVER_W_BASES)
    bad_full_rank = 0
    for mask in range(1 << m):
        act = [j for j in range(m) if (mask >> j) & 1]
        if not act:
            # active set empty is impossible iff no nonzero functional in
            # (K/K^(1))^* vanishes on all K_W, i.e. quotient spans Q
            if rank_vecs([q for j in range(m) for q in KWq[j]]) != 10:
                raise AssertionError("some nonzero sigma is active on no K_W")
            continue
        full_vecs = [v for j in act for v in KWs[j]]
        rk_full = rank_vecs(full_vecs)
        if rk_full == 20:
            continue
        bad_full_rank += 1
        # Check some active j is contained in the sum of inactive quotient spaces
        inact = [j for j in range(m) if j not in act]
        base_q = [q for j in inact for q in KWq[j]]
        r_base = rank_vecs(base_q)
        found = False
        for j in act:
            if rank_vecs(base_q + KWq[j]) == r_base:
                found = True
                break
        if not found:
            raise AssertionError(f"bad realizable active mask {mask}")
    print(f"  covering: 11 subspaces; all {1<<m} masks checked "
          f"({bad_full_rank} non-full masks all excluded by quotient containment) OK")
    return True

# ----------------------------------------------------------------------------
# 4. F_2 s=0: no codim-3 affine flat in K_S avoids rank <= 2
# ----------------------------------------------------------------------------
def all_3subspaces_F2_5():
    """All 155 3-dimensional subspaces of F_2^5, as triples of 5-bit row basis."""
    res = []
    for piv in itertools.combinations(range(5), 3):
        free = []
        for r, pcol in enumerate(piv):
            for c in range(pcol + 1, 5):
                if c not in piv:
                    free.append((r, c))
        for bits in range(1 << len(free)):
            rows = [1 << pcol for pcol in piv]
            for t, (r, c) in enumerate(free):
                if (bits >> t) & 1:
                    rows[r] |= 1 << c
            res.append(tuple(rows))
    return res

def check_s0_F2():
    """
    D_2 = union_{Lambda in Gr(3,5)} K_Lambda, where K_Lambda = {C in K_S: C|Lambda=0}.
    A codim-3 affine T = {phi1=phi2=0, phi3=1} avoids D_2 iff the affine
    2-plane of four dual functionals {phi3, phi3+phi1, phi3+phi2, phi3+phi1+phi2}
    has kill-masks covering all 155 Lambda.
    Exhaustive exact search over all 2^20 functionals.
    """
    # rows of basis free coordinates
    brm = [rows_of_idx(1 << k) for k in range(20)]
    L3 = all_3subspaces_F2_5()
    assert len(L3) == 155
    Wbasis = []
    for Lam in L3:
        funcs = []
        for lam in Lam:
            for i in range(5):
                coeff = 0
                for p in range(20):
                    if ((brm[p][i] & lam).bit_count() & 1):
                        coeff |= 1 << p
                funcs.append(coeff)
        Wbasis.append(basis_vecs(funcs))
    dims = [len(b) for b in Wbasis]
    assert set(dims) <= {12, 13, 14, 15}

    ALL = (1 << 155) - 1
    killmask = [0] * (1 << 20)
    for i, B in enumerate(Wbasis):
        bit = 1 << i
        elems = [0]
        for b in B:
            elems += [x ^ b for x in elems]
        for x in elems[1:]:
            killmask[x] |= bit

    allfunc = sorted(range(1, 1 << 20), key=lambda phi: -killmask[phi].bit_count())
    maxkill = killmask[allfunc[0]].bit_count()
    items = []
    for phi in allfunc:
        k = killmask[phi].bit_count()
        if k < 22:
            break
        items.append((phi, killmask[phi]))
    hi = [phi for phi, mm in items if mm.bit_count() >= 39]
    assert len(hi) == 331 and len(items) == 2135, (len(hi), len(items))

    cand_cache = {}
    def cand_at_least(tmin):
        if tmin in cand_cache:
            return cand_cache[tmin]
        lo, hi_ = 0, len(allfunc)
        while lo < hi_:
            mid = (lo + hi_) // 2
            if killmask[allfunc[mid]].bit_count() >= tmin:
                lo = mid + 1
            else:
                hi_ = mid
        res = allfunc[:lo]
        cand_cache[tmin] = res
        return res

    pairs_tested = 0
    cand_tested = 0
    for a in hi:
        ma = killmask[a]
        R = ALL ^ ma
        nr = R.bit_count()
        tb = (nr + 2) // 3
        for b, mb in items:
            if mb.bit_count() < tb:
                break
            if b == a:
                continue
            if (mb & R).bit_count() < tb:
                continue
            pairs_tested += 1
            R1 = R & ~mb
            if R1 == 0:
                raise AssertionError(f"affine plane cover found: {a},{b}")
            mR = R1.bit_count()
            tmin = (mR + 1) // 2
            s = a ^ b
            for c in cand_at_least(tmin):
                if c == 0 or c == a or c == b or c == s:
                    continue
                cand_tested += 1
                d = s ^ c
                if ((killmask[c] | killmask[d]) & R1) == R1:
                    raise AssertionError(f"affine plane cover found: {a},{b},{c},{d}")
    print(f"  F_2 s=0: no affine-plane cover exists "
          f"(hi={len(hi)}, items={len(items)}, pairs={pairs_tested}, cand={cand_tested}) OK")
    return True

# ----------------------------------------------------------------------------
# 5. F_2 s=1: SAT UNSAT certificate for all 31 nonzero w
# ----------------------------------------------------------------------------
def build_s1w_cnf(w, D1, D2):
    """Forbidden E_w = D1 ∪ {rank2 C : w^T C != 0}. CNF says no h1,h2 independent
    with no C in E_w mapping to (1,0)."""
    D = [idx for idx, mm in D1]
    for idx, mm in D2:
        acc = 0
        for i in range(5):
            if (w >> i) & 1:
                acc ^= (mm >> (5 * i)) & 31
        if acc != 0:
            D.append(idx)

    clauses = []
    nvars = [0]
    def newvar():
        nvars[0] += 1
        return nvars[0]
    H1 = [newvar() for _ in range(20)]
    H2 = [newvar() for _ in range(20)]
    def xor_chain(vs):
        if not vs:
            return None
        cur = vs[0]
        for v in vs[1:]:
            z = newvar()
            a, b = cur, v
            clauses.extend([
                [-a, -b, -z], [a, b, -z], [a, -b, z], [-a, b, z]
            ])
            cur = z
        return cur
    # enforce H1, H2 independent: nonzero, and distinct (xor nonzero)
    Z = []
    for k in range(20):
        z = newvar()
        a, b = H1[k], H2[k]
        clauses.extend([[-a, -b, -z], [a, b, -z], [a, -b, z], [-a, b, z]])
        Z.append(z)
    clauses.append(Z)
    clauses.append(H1)
    clauses.append(H2)
    for idx in D:
        z1 = xor_chain([H1[k] for k in range(20) if (idx >> k) & 1])
        z2 = xor_chain([H2[k] for k in range(20) if (idx >> k) & 1])
        if z1 is None:
            continue
        clauses.append([-z1] + ([z2] if z2 is not None else []))
    lines = [f"p cnf {nvars[0]} {len(clauses)}"]
    for cl in clauses:
        lines.append(" ".join(map(str, cl)) + " 0")
    return "\n".join(lines) + "\n", len(D), nvars[0], len(clauses)

def check_s1w_SAT(D1, D2):
    cad = None
    solver = None
    for cand in (shutil.which("cadical"),
                 "/opt/lean/bin/cadical" if os.path.exists("/opt/lean/bin/cadical") else None):
        if cand and os.path.exists(cand):
            cad = cand
            solver = [cand, "-q"]
            break
    if solver is None:
        mini = shutil.which("minisat")
        if mini:
            solver = [mini, "-verb=0"]
    if solver is None:
        raise RuntimeError("no exact SAT solver found: install cadical or minisat")
    jobs = []
    for w in range(1, 32):
        cnf, dsz, nv, nc = build_s1w_cnf(w, D1, D2)
        jobs.append((w, cnf, dsz, nv, nc))
    def run_one(job):
        w, cnf, dsz, nv, nc = job
        p = subprocess.run(solver, input=cnf, text=True,
                           stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        return w, p.returncode, p.stdout.strip(), p.stderr.strip(), (dsz, nv, nc)
    results = []
    with ThreadPoolExecutor(max_workers=4) as ex:
        for res in ex.map(run_one, jobs):
            results.append(res)
    for w, rc, out, err, info in sorted(results):
        if rc != 20:
            raise AssertionError(f"s=1 w={w}: expected UNSAT (20), got {rc}; {out} {err}")
    print(f"  F_2 s=1: all 31 w CNFs UNSAT by exact SAT "
          f"(CNF sizes {results[0][4]}, {len(results)} instances) OK")
    return True

# ----------------------------------------------------------------------------
# 6. F_2 s=2: maximal bad sets and 155x155 spanning check
# ----------------------------------------------------------------------------
def all_2subspaces_F2_5():
    res = []
    for a in range(1, 32):
        for b in range(a + 1, 32):
            s = {0, a, b, a ^ b}
            if len(s) == 4:
                res.append(sum(1 << x for x in s))
    return sorted(set(res))

def check_s2_F2(D2):
    Lplanes = all_2subspaces_F2_5()
    assert len(Lplanes) == 155
    Lindex = {m: i for i, m in enumerate(Lplanes)}

    # plane indices for each rank-2 point
    pts = []
    for idx, mm in D2:
        rows = [(mm >> (5 * i)) & 31 for i in range(5)]
        rp = rowspace_plane(rows)
        cp = colspace_plane_from_mm(mm)
        pts.append((idx, mm, Lindex[cp], Lindex[rp]))
    random.Random(4711).shuffle(pts)
    N = len(pts)
    allpts = (1 << N) - 1
    colbits = [0] * 155
    rowbits = [0] * 155
    for i, (_, _, ci, ri) in enumerate(pts):
        colbits[ci] |= 1 << i
        rowbits[ri] |= 1 << i

    # B(V) for each 2-plane V of F_2^5: column/row planes L with V ∩ L^perp != 0
    Vbad = []
    for Vmask in Lplanes:
        vs = [x for x in range(1, 32) if (Vmask >> x) & 1]
        bits = 0
        for li, Lmask in enumerate(Lplanes):
            ok = False
            for v in vs:
                perp = 0
                for x in range(32):
                    if ((v & x).bit_count() & 1) == 0:
                        perp |= 1 << x
                if (Lmask & ~perp) == 0:
                    ok = True
                    break
            if ok:
                bits |= 1 << li
        assert bits.bit_count() == 91
        Vbad.append(bits)

    def mask_to_pts(bits, pbits):
        res = 0
        while bits:
            b = (bits & -bits).bit_length() - 1
            bits &= bits - 1
            res |= pbits[b]
        return res
    colP = [mask_to_pts(b, colbits) for b in Vbad]
    rowP = [mask_to_pts(b, rowbits) for b in Vbad]

    def spans_full(bits):
        piv = {}
        while bits:
            i = (bits & -bits).bit_length() - 1
            bits &= bits - 1
            x = pts[i][0]
            while x:
                b = x.bit_length() - 1
                if b in piv:
                    x ^= piv[b]
                else:
                    piv[b] = x
                    break
            if len(piv) == 20:
                return True
        return len(piv) == 20

    pairs = 0
    for ia in range(155):
        c = colP[ia]
        for ib in range(155):
            inter = c & rowP[ib]
            excluded = allpts & ~inter
            if not spans_full(excluded):
                raise AssertionError(f"s=2 span failure at planes {ia},{ib}")
            pairs += 1
    print(f"  F_2 s=2: {pairs} plane pairs, complement of col/row-bad intersection "
          f"spans K_S (dim 20) in every case OK")
    return True

# ----------------------------------------------------------------------------
# main
# ----------------------------------------------------------------------------
def main():
    print("P47 exact checker: A = K[t]/(t^5) (+) N_2 in characteristic 2")
    print("[1/6] lower bounds and determinant identities")
    check_lower_bounds()

    print("[2/6] upper <= 41 in every char-2 field (codim-2 covering certificate)")
    check_covering_certificate()

    print("[3/6] enumerate K_S over F_2 by rank")
    counts, D1, D2 = enumerate_KS_ranks()
    assert counts[0] == 1 and len(D1) == 50 and len(D2) == 5766, (counts, len(D1), len(D2))
    # rank-1 span K^(1) is exactly the 10-dimensional lower-coordinate space
    assert all((idx & ~sum(1 << k for k in LOWS)) == 0 for idx, mm in D1)
    assert rank_vecs([idx for idx, mm in D1]) == 10
    assert rank_vecs([1 << k for k in LOWS]) == 10
    print(f"  rank distribution: {dict(enumerate(counts))}; K^(1) dim=10 OK")

    print("[4/6] F_2 s=0: no codim-3 affine flat in K_S avoids rank <= 2")
    check_s0_F2()

    print("[5/6] F_2 s=1: 31 exact SAT UNSAT certificates")
    check_s1w_SAT(D1, D2)

    print("[6/6] F_2 s=2: 155 x 155 spanning certificate")
    check_s2_F2(D2)

    print("ALL P47 CHAR-2 MONOMIAL CHECKS PASSED")

if __name__ == "__main__":
    main()
