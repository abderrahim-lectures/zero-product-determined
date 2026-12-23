"""P29 ZPD-A07: exact checks for the 8-dimensional non-split-basic
zpd-not-2-zpd classification.

Verified objects:
  * M_2(F[eps]/(eps^2)): basis [E11,E12,E21,E22, eps E11,...]; rank T=14,
    dim ker T=50; 49 explicit integral two-sided zero-pair tensors with
    Smith form diag(1^49); witness phi(X,Y)=Tr(X0 Y1) in ker(T)^perp.
  * M_2(D), D=F(alpha), alpha^2=c, char F=2, c not in F^2:
    same basis with alpha; rank T=14, dim ker T=50; 48 explicit zero pairs
    over F_2[c] (entries are polynomials in c) whose tensor matrix has
    rank 48 over F_2(c) (certified by evaluation in GF(2^8) at c=tau);
    two witnesses Phi_1(X,Y)=Tr(X1 Y0), Phi_2(X,Y)=Tr(X1 Y1) vanish on all
    two-sided zero pairs and are independent modulo im T_A^* via two
    explicit tensors t1,t2 in ker T_A with evaluation matrix I_2.

Run from project root:
    python3 results/scripts/p29_a07_dim8_nonsplit_check.py
Expected output ends with:
    ALL P29 CHECKS PASSED (...s)
"""
import json, os, time
import sympy as sp
from sympy.matrices.normalforms import smith_normal_form
from sympy.polys.domains import GF

# Exact rational function field F_2(c), used for symbolic rank checks.
F2C = GF(2).frac_field('c')
F2C_GEN = F2C.gens[0]
F2C_ZERO = F2C.zero
F2C_ONE = F2C.one

def poly_to_F2C(mask):
    if mask == 0:
        return F2C_ZERO
    r = F2C_ZERO
    p = F2C_ONE
    m = mask
    while m:
        if m & 1:
            r = r + p
        m >>= 1
        p = p * F2C_GEN
    return r

def rank_over_F2C(poly_rows):
    A = [[poly_to_F2C(m) for m in row] for row in poly_rows]
    n = len(A); m = len(A[0]) if A else 0
    r = 0
    for c in range(m):
        pr = None
        for i in range(r, n):
            if A[i][c] != F2C_ZERO:
                pr = i; break
        if pr is None:
            continue
        A[r], A[pr] = A[pr], A[r]
        inv = F2C_ONE / A[r][c]
        A[r] = [v * inv for v in A[r]]
        for i in range(r + 1, n):
            if A[i][c] != F2C_ZERO:
                f = A[i][c]
                A[i] = [A[i][j] - f * A[r][j] for j in range(m)]
        r += 1
        if r == n:
            break
    return r

HERE = os.path.dirname(os.path.abspath(__file__))
CERT = os.path.join(HERE, "p29_certificates.json")

# ---------------------------------------------------------------------------
# integer / polynomial / GF(2^8) helpers
# ---------------------------------------------------------------------------
def snf_nonzero(rows):
    if not rows:
        return []
    S = smith_normal_form(sp.Matrix(rows), domain=sp.ZZ)
    return [abs(int(S[i, i])) for i in range(min(S.rows, S.cols)) if S[i, i] != 0]

def assert_unit_snf(rows, rank, label):
    d = snf_nonzero(rows)
    assert len(d) == rank and all(x == 1 for x in d), (label, len(d), set(d))

def rref_rank_mod(rows, ncols, p):
    A = [[int(x) % p for x in r] for r in rows]
    n = len(A); r = 0
    for c in range(ncols):
        pr = None
        for i in range(r, n):
            if A[i][c]:
                pr = i; break
        if pr is None:
            continue
        A[r], A[pr] = A[pr], A[r]
        inv = pow(A[r][c], p - 2, p)
        A[r] = [(x * inv) % p for x in A[r]]
        for i in range(n):
            if i != r and A[i][c]:
                f = A[i][c]
                A[i] = [(A[i][j] - f * A[r][j]) % p for j in range(ncols)]
        r += 1
        if r == n:
            break
    return r

# GF(2^8), modulus x^8+x^4+x^3+x+1
MOD = 0b100011011

def gmul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        if a & 0x100:
            a ^= MOD
    return r

def gpow(a, n):
    r = 1
    while n:
        if n & 1:
            r = gmul(r, a)
        a = gmul(a, a); n >>= 1
    return r

def ginv(a):
    assert a != 0
    return gpow(a, 254)

# polynomials over F2, encoded as bitmasks (bit i = coefficient of c^i)
def pmul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1; b >>= 1
    return r

def poly_eval(a, t):
    if a == 0:
        return 0
    bits = bin(a)[2:]
    r = 0
    for ch in bits:
        r = gmul(r, t) ^ (1 if ch == '1' else 0)
    return r

def gf_rank(vecs):
    A = [v[:] for v in vecs if any(v)]
    n = len(A); m = len(A[0]) if A else 0
    r = 0
    for c in range(m):
        pr = None
        for i in range(r, n):
            if A[i][c]:
                pr = i; break
        if pr is None:
            continue
        A[r], A[pr] = A[pr], A[r]
        inv = ginv(A[r][c])
        A[r] = [gmul(x, inv) for x in A[r]]
        for i in range(n):
            if i != r and A[i][c]:
                f = A[i][c]
                A[i] = [A[i][j] ^ gmul(f, A[r][j]) for j in range(m)]
        r += 1
        if r == n:
            break
    return r

# ---------------------------------------------------------------------------
# D8 = M_2(F[eps]/(eps^2)), integer table, basis standard order
# indices 0..3: E11,E12,E21,E22 (entry a=2*row+col); 4..7: eps E_a
# ---------------------------------------------------------------------------
def entry_rc(a):
    return a // 2, a % 2

def build_M2dual():
    M = [[[0] * 8 for _ in range(8)] for _ in range(8)]
    for p in range(8):
        e1, a = p // 4, p % 4
        i, j = entry_rc(a)
        for q in range(8):
            e2, b = q // 4, q % 4
            k, l = entry_rc(b)
            if j == k:
                e = e1 + e2
                if e <= 1:
                    out = e * 4 + 2 * i + l
                    M[p][q][out] += 1
    return M

def mul_int(M, x, y):
    out = [0] * 8
    for i, xi in enumerate(x):
        if xi:
            for j, yj in enumerate(y):
                if yj:
                    c = xi * yj
                    for k in range(8):
                        if M[i][j][k]:
                            out[k] += c * M[i][j][k]
    return out

def T_rows_int(M):
    rows = [[0] * 64 for _ in range(16)]
    for p in range(8):
        for q in range(8):
            u = mul_int(M, [1 if k == p else 0 for k in range(8)],
                           [1 if k == q else 0 for k in range(8)])
            v = mul_int(M, [1 if k == q else 0 for k in range(8)],
                           [1 if k == p else 0 for k in range(8)])
            col = p * 8 + q
            for k in range(8):
                rows[k][col] = u[k]
                rows[8 + k][col] = v[k]
    return rows

def tensor_int(x, y):
    return [x[i] * y[j] for i in range(8) for j in range(8)]

def check_associative_unital_int(M, unit):
    # associativity on all basis triples
    for a in range(8):
        for b in range(8):
            for c in range(8):
                lhs = [0] * 8; rhs = [0] * 8
                for k in range(8):
                    if M[a][b][k]:
                        for l in range(8):
                            lhs[l] += M[a][b][k] * M[k][c][l]
                    if M[b][c][k]:
                        for l in range(8):
                            rhs[l] += M[a][k][l] * M[b][c][k]
                assert lhs == rhs, ('assoc', a, b, c)
    # unit
    for j in range(8):
        left = [0] * 8; right = [0] * 8
        for i in range(8):
            if unit[i]:
                for k in range(8):
                    left[k] += unit[i] * M[i][j][k]
                    right[k] += unit[i] * M[j][i][k]
        assert left == [1 if k == j else 0 for k in range(8)]
        assert right == [1 if k == j else 0 for k in range(8)]

def verify_M2dual(rec):
    M = build_M2dual()
    check_associative_unital_int(M, [1, 0, 0, 1, 0, 0, 0, 0])
    T = T_rows_int(M)
    assert_unit_snf(T, 14, 'T_M2dual')
    assert 64 - 14 == 50
    # zero-pair tensors
    rows = []
    for x, y in rec['pairs']:
        assert not any(mul_int(M, x, y)), ('xy', x, y)
        assert not any(mul_int(M, y, x)), ('yx', x, y)
        rows.append(tensor_int(x, y))
    assert len(rows) == 49
    assert_unit_snf(rows, 49, 'M2dual zero pairs')
    # witness phi(X,Y)=Tr(X0 Y1)
    trans = [0, 2, 1, 3]
    phi = [0] * 64
    for a in range(4):
        phi[a * 8 + (4 + trans[a])] += 1
    # vanishes on all stored zero pairs
    for x, y in rec['pairs']:
        val = sum(phi[p * 8 + q] * x[p] * y[q] for p in range(8) for q in range(8))
        assert val == 0, ('phi on pair', x, y, val)
    # kernel tensor t = E11 (x) eps E11 - eps E11 (x) E11  (indices 0 and 4)
    t = [0] * 64
    t[0 * 8 + 4] = 1
    t[4 * 8 + 0] = -1
    for row in T:
        assert sum(row[j] * t[j] for j in range(64)) == 0
    val = sum(phi[p * 8 + q] * t[p * 8 + q] for p in range(8) for q in range(8))
    assert val == 1
    # mod primes cross-check nonstandardness
    for p in (2, 3, 1000000007):
        assert rref_rank_mod(T + [phi], 64, p) > rref_rank_mod(T, 64, p)
    return 14, 50, 49, 1

# ---------------------------------------------------------------------------
# M_2(D), D=F(alpha), alpha^2=c, char2, entries in F_2[c]
# Each D element is [a,b] (polynomials bitmasks) meaning a + b*alpha.
# ---------------------------------------------------------------------------
def dadd(x, y):
    return (x[0] ^ y[0], x[1] ^ y[1])

def dmul(x, y):
    a, b = x; d, e = y
    # (a+b alpha)(d+e alpha) = (a d + b e c) + (a e + b d) alpha, char 2
    return (pmul(a, d) ^ pmul(pmul(b, e), 2), pmul(a, e) ^ pmul(b, d))

def mat_mul_D(X, Y):
    out = []
    for i in range(4):
        a = i // 2; b = i % 2
        # entries row-major: index 2*row+col -> X[2*a+0], X[2*a+1]
        pass
    # explicit 2x2 multiplication assuming row-major 0:(0,0),1:(0,1),2:(1,0),3:(1,1)
    def mm(i, j):
        r = []
        for k in range(2):
            p = dmul(X[2 * i + k], Y[2 * k + j])
            r.append(p)
        return dadd(r[0], r[1])
    return [mm(i, j) for i in range(2) for j in range(2)]

def tensor_row_poly(X, Y):
    row = [0] * 64
    for a in range(4):
        xa, xb = X[a]
        for b in range(4):
            ya, yb = Y[b]
            row[a * 8 + b] ^= pmul(xa, ya)
            row[a * 8 + (4 + b)] ^= pmul(xa, yb)
            row[(4 + a) * 8 + b] ^= pmul(xb, ya)
            row[(4 + a) * 8 + (4 + b)] ^= pmul(xb, yb)
    return row

def T_rows_poly():
    # structure constants for A=M2(D) in standard basis
    # product basis p,q as polynomial in c
    rows = [[0] * 64 for _ in range(16)]
    def prod(p, q):
        e1, a = p // 4, p % 4
        e2, b = q // 4, q % 4
        i, j = entry_rc(a); k, l = entry_rc(b)
        if j != k:
            return None
        out_entry = 2 * i + l
        e = e1 + e2
        if e == 0:
            return (out_entry, 1)
        if e == 1:
            return (4 + out_entry, 1)
        return (out_entry, 2)  # alpha^2 = c, bitmask 2
    for p in range(8):
        for q in range(8):
            col = p * 8 + q
            for copy in (0, 1):
                r = prod(p, q) if copy == 0 else prod(q, p)
                if r is not None:
                    idx, coef = r
                    rows[copy * 8 + idx][col] ^= coef
    return rows

def verify_M2purely(rec):
    pairs = rec['pairs']
    assert len(pairs) == 48
    polynomial_rows = []
    for x, y in pairs:
        X = [tuple(e) for e in x]
        Y = [tuple(e) for e in y]
        XY = mat_mul_D(X, Y)
        YX = mat_mul_D(Y, X)
        assert all(e == (0, 0) for e in XY), ('xy nonzero', x, y, XY)
        assert all(e == (0, 0) for e in YX), ('yx nonzero', x, y, YX)
        polynomial_rows.append(tensor_row_poly(X, Y))
    # rank 48 over the rational function field F_2(c) (exact symbolic row reduction)
    rk_sym = rank_over_F2C(polynomial_rows)
    assert rk_sym == 48, ('M2(D) symbolic zero-pair rank', rk_sym)
    # independent specialization check at c=tau in GF(2^8)
    tau = rec['eval_tau']
    eval_rows = [[poly_eval(p, tau) for p in row] for row in polynomial_rows]
    rk = gf_rank(eval_rows)
    assert rk == 48, ('M2(D) zero-pair eval rank', rk)
    # T rank over F_2(c) (structural proof gives rank 14 over every char-2 field)
    Tp = T_rows_poly()
    assert rank_over_F2C(Tp) == 14
    eval_T = [[poly_eval(p, tau) for p in row] for row in Tp]
    assert gf_rank(eval_T) == 14
    # witnesses Phi_1(X,Y)=Tr(X1 Y0), Phi_2(X,Y)=Tr(X1 Y1)
    trans = [0, 2, 1, 3]
    phi1 = [0] * 64
    phi2 = [0] * 64
    for a in range(4):
        phi1[(4 + a) * 8 + trans[a]] ^= 1
        phi2[(4 + a) * 8 + (4 + trans[a])] ^= 1
    # vanish on all stored zero pairs (polynomial identity)
    for row in polynomial_rows:
        v1 = 0; v2 = 0
        for idx in range(64):
            if phi1[idx]:
                v1 ^= row[idx]
            if phi2[idx]:
                v2 ^= row[idx]
        assert v1 == 0 and v2 == 0
    # kernel tensors t1=E11(x)alpha E11 - alpha E11(x)E11,
    # t2=alpha E11(x)alpha E11 - E11(x)c E11  (minus=plus in char2)
    t1 = [0] * 64; t2 = [0] * 64
    t1[0 * 8 + 4] ^= 1
    t1[4 * 8 + 0] ^= 1
    t2[4 * 8 + 4] ^= 1
    t2[0 * 8 + 0] ^= 2  # scalar c
    for t in (t1, t2):
        for row in Tp:
            s = 0
            for j in range(64):
                if row[j] and t[j]:
                    s ^= pmul(row[j], t[j])
            assert s == 0, ('t not in ker T', t)
    def eval_phi(phi, t):
        val = 0
        for idx in range(64):
            if phi[idx] and t[idx]:
                val ^= t[idx]  # phi coeff is 1
        return val
    M = [[eval_phi(phi, t) for t in (t1, t2)] for phi in (phi1, phi2)]
    assert M == [[1, 0], [0, 1]], M
    return 14, 50, 48, 2

def main():
    t0 = time.time()
    data = json.load(open(CERT))
    print("=== non-split-basic dimension 8 certificates ===")
    rT, kT, w0, de = verify_M2dual(data['M2dual'])
    print(f"  M_2(F[eps]/(eps^2))   rankT={rT:2d} kerT={kT:2d} W0={w0:2d} defect={de}")
    rT, kT, w0, de = verify_M2purely(data['M2purely'])
    print(f"  M_2(D), purely insp.  rankT={rT:2d} kerT={kT:2d} W0={w0:2d} defect={de}")
    print(f"  M_2(D) zero-pair eval rank at c={data['M2purely']['eval_tau']}: 48; witnesses independent mod im T*: 2")
    print("  Split M_2(F)-block strata: 8 zpd classes, 7 are 2-zpd (structural proof)")
    print(f"ALL P29 CHECKS PASSED ({time.time()-t0:.2f}s)")

if __name__ == '__main__':
    main()
