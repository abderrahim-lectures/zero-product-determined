#!/usr/bin/env python3
"""Exact certificates for ZPD-A13 degree-4 multilinear Nullstellensatz on M_3(F).

Result proved in results/p15-a13-m3-d4.md:
  For every field F and all f,g in P_4 = F[S_4],
  Z_{M_3(F)}(f) subseteq Z_{M_3(F)}(g)  =>  g in F f.
This script checks every finite / symbolic certificate used in the proof:
 1. isolating matrix-unit tuple and support inclusion / PI_{3,4}=0;
 2. the 17 exact integer pair templates (all 24 words on both slices);
 3. the support graph on S_4: maximum disconnected size 7, exactly 48
    maximal disconnected supports, three relabelling orbits M1,M2,M3;
 4. injectivity of the degree-3 contraction on M1 and M2;
 5. the two deletion patterns on M3 and connectivity of the residual triple;
 6. the known M_2 degree-4 pair failure witness on M_3.
All arithmetic is exact integer arithmetic. Prints ALL P15 CERTIFICATES VERIFIED.
"""
import itertools, json

TEMPLATES = json.loads(r"""[
 {
  "tau": "0132",
  "p": 2,
  "C": {
   "0": [
    1,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0
   ],
   "1": [
    0,
    1,
    0,
    0,
    0,
    0,
    0,
    0,
    0
   ],
   "3": [
    0,
    0,
    0,
    0,
    0,
    1,
    0,
    0,
    0
   ]
  },
  "Q_id": [
   0,
   0,
   0,
   0,
   1,
   0,
   0,
   0,
   0
  ],
  "P_tau": [
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   -1
  ],
  "V": [
   0,
   0,
   1,
   0,
   0,
   0,
   0,
   0,
   0
  ]
 },
 {
  "tau": "0231",
  "p": 1,
  "C": {
   "0": [
    0,
    1,
    0,
    0,
    0,
    0,
    0,
    0,
    0
   ],
   "2": [
    0,
    0,
    0,
    1,
    0,
    0,
    0,
    0,
    0
   ],
   "3": [
    0,
    0,
    1,
    0,
    0,
    0,
    0,
    0,
    0
   ]
  },
  "Q_id": [
   0,
   0,
   0,
   0,
   1,
   0,
   0,
   0,
   0
  ],
  "P_tau": [
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   -1
  ],
  "V": [
   0,
   0,
   1,
   0,
   0,
   0,
   0,
   0,
   0
  ]
 },
 {
  "tau": "0312",
  "p": 3,
  "C": {
   "0": [
    0,
    1,
    0,
    0,
    0,
    0,
    0,
    0,
    0
   ],
   "1": [
    0,
    0,
    0,
    1,
    0,
    0,
    0,
    0,
    0
   ],
   "2": [
    0,
    0,
    1,
    0,
    0,
    0,
    0,
    0,
    0
   ]
  },
  "Q_id": [
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   1
  ],
  "P_tau": [
   0,
   0,
   0,
   0,
   -1,
   0,
   0,
   0,
   0
  ],
  "V": [
   0,
   0,
   1,
   0,
   0,
   0,
   0,
   0,
   0
  ]
 },
 {
  "tau": "1023",
  "p": 0,
  "C": {
   "1": [
    0,
    1,
    0,
    0,
    0,
    0,
    0,
    0,
    0
   ],
   "2": [
    0,
    0,
    0,
    0,
    0,
    1,
    0,
    0,
    0
   ],
   "3": [
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    1
   ]
  },
  "Q_id": [
   1,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0
  ],
  "P_tau": [
   0,
   0,
   0,
   0,
   -1,
   0,
   0,
   0,
   0
  ],
  "V": [
   0,
   0,
   1,
   0,
   0,
   0,
   0,
   0,
   0
  ]
 },
 {
  "tau": "1203",
  "p": 0,
  "C": {
   "1": [
    0,
    1,
    0,
    0,
    0,
    0,
    0,
    0,
    0
   ],
   "2": [
    0,
    0,
    0,
    0,
    0,
    1,
    0,
    0,
    0
   ],
   "3": [
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    1,
    0
   ]
  },
  "Q_id": [
   1,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0
  ],
  "P_tau": [
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   -1
  ],
  "V": [
   0,
   1,
   0,
   0,
   0,
   0,
   0,
   0,
   0
  ]
 },
 {
  "tau": "1230",
  "p": 0,
  "C": {
   "1": [
    0,
    1,
    0,
    0,
    0,
    0,
    0,
    0,
    0
   ],
   "2": [
    0,
    0,
    0,
    0,
    1,
    0,
    0,
    0,
    0
   ],
   "3": [
    0,
    0,
    0,
    0,
    0,
    1,
    0,
    0,
    0
   ]
  },
  "Q_id": [
   1,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0
  ],
  "P_tau": [
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   -1
  ],
  "V": [
   0,
   0,
   1,
   0,
   0,
   0,
   0,
   0,
   0
  ]
 },
 {
  "tau": "2013",
  "p": 2,
  "C": {
   "0": [
    0,
    1,
    0,
    0,
    0,
    0,
    0,
    0,
    0
   ],
   "1": [
    0,
    0,
    0,
    0,
    0,
    1,
    0,
    0,
    0
   ],
   "3": [
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    1,
    0
   ]
  },
  "Q_id": [
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   1
  ],
  "P_tau": [
   -1,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0
  ],
  "V": [
   0,
   1,
   0,
   0,
   0,
   0,
   0,
   0,
   0
  ]
 },
 {
  "tau": "3012",
  "p": 3,
  "C": {
   "0": [
    0,
    1,
    0,
    0,
    0,
    0,
    0,
    0,
    0
   ],
   "1": [
    0,
    0,
    0,
    0,
    1,
    0,
    0,
    0,
    0
   ],
   "2": [
    0,
    0,
    0,
    0,
    0,
    1,
    0,
    0,
    0
   ]
  },
  "Q_id": [
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   1
  ],
  "P_tau": [
   -1,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0
  ],
  "V": [
   0,
   0,
   1,
   0,
   0,
   0,
   0,
   0,
   0
  ]
 },
 {
  "tau": "0321",
  "p": 0,
  "C": {
   "1": [
    0,
    1,
    0,
    0,
    0,
    0,
    0,
    0,
    0
   ],
   "2": [
    0,
    0,
    0,
    1,
    0,
    0,
    0,
    0,
    0
   ],
   "3": [
    0,
    1,
    0,
    0,
    0,
    0,
    0,
    1,
    0
   ]
  },
  "Q_id": [
   0,
   0,
   0,
   0,
   0,
   0,
   -1,
   0,
   1
  ],
  "P_tau": [
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   1
  ],
  "V": [
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   -1,
   0
  ]
 },
 {
  "tau": "1032",
  "p": 2,
  "C": {
   "0": [
    1,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0
   ],
   "1": [
    1,
    1,
    0,
    0,
    0,
    0,
    0,
    0,
    0
   ],
   "3": [
    0,
    0,
    1,
    0,
    0,
    -1,
    0,
    0,
    0
   ]
  },
  "Q_id": [
   0,
   0,
   0,
   0,
   1,
   0,
   0,
   0,
   0
  ],
  "P_tau": [
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   1
  ],
  "V": [
   0,
   0,
   -1,
   0,
   0,
   0,
   0,
   0,
   0
  ]
 },
 {
  "tau": "2103",
  "p": 2,
  "C": {
   "0": [
    0,
    1,
    0,
    0,
    0,
    0,
    0,
    0,
    0
   ],
   "1": [
    0,
    0,
    0,
    1,
    0,
    0,
    0,
    0,
    0
   ],
   "3": [
    0,
    0,
    0,
    0,
    0,
    1,
    0,
    0,
    1
   ]
  },
  "Q_id": [
   0,
   0,
   -1,
   0,
   0,
   0,
   0,
   0,
   0
  ],
  "P_tau": [
   0,
   1,
   -1,
   0,
   0,
   0,
   0,
   0,
   0
  ],
  "V": [
   0,
   0,
   -1,
   0,
   0,
   0,
   0,
   0,
   0
  ]
 },
 {
  "tau": "2310",
  "p": 0,
  "C": {
   "1": [
    1,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0
   ],
   "2": [
    0,
    1,
    0,
    0,
    0,
    0,
    0,
    0,
    1
   ],
   "3": [
    0,
    0,
    0,
    0,
    1,
    0,
    1,
    0,
    0
   ]
  },
  "Q_id": [
   0,
   0,
   0,
   0,
   0,
   0,
   1,
   0,
   0
  ],
  "P_tau": [
   0,
   -1,
   0,
   0,
   0,
   0,
   0,
   0,
   0
  ],
  "V": [
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   1,
   0
  ]
 },
 {
  "tau": "3201",
  "p": 2,
  "C": {
   "0": [
    1,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0
   ],
   "1": [
    0,
    1,
    0,
    0,
    1,
    0,
    0,
    0,
    0
   ],
   "3": [
    0,
    0,
    1,
    0,
    0,
    0,
    0,
    1,
    0
   ]
  },
  "Q_id": [
   0,
   0,
   0,
   0,
   0,
   -1,
   0,
   0,
   0
  ],
  "P_tau": [
   0,
   0,
   0,
   0,
   0,
   0,
   1,
   -1,
   0
  ],
  "V": [
   0,
   -1,
   0,
   0,
   0,
   0,
   0,
   0,
   0
  ]
 },
 {
  "tau": "3210",
  "p": 0,
  "C": {
   "1": [
    1,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0
   ],
   "2": [
    0,
    1,
    0,
    0,
    0,
    0,
    1,
    0,
    0
   ],
   "3": [
    0,
    0,
    0,
    0,
    0,
    1,
    0,
    0,
    0
   ]
  },
  "Q_id": [
   0,
   0,
   0,
   1,
   0,
   0,
   0,
   0,
   0
  ],
  "P_tau": [
   0,
   0,
   -1,
   0,
   0,
   0,
   0,
   0,
   0
  ],
  "V": [
   0,
   0,
   0,
   0,
   0,
   1,
   0,
   0,
   0
  ]
 },
 {
  "tau": "0213",
  "p": 2,
  "C": {
   "0": [
    1,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0
   ],
   "1": [
    0,
    1,
    0,
    0,
    1,
    0,
    0,
    0,
    0
   ],
   "3": [
    0,
    0,
    0,
    0,
    0,
    1,
    0,
    0,
    0
   ]
  },
  "Q_id": [
   0,
   0,
   0,
   0,
   1,
   0,
   0,
   0,
   0
  ],
  "P_tau": [
   0,
   -1,
   0,
   0,
   0,
   0,
   0,
   0,
   0
  ],
  "V": [
   0,
   0,
   1,
   0,
   0,
   0,
   0,
   0,
   0
  ]
 },
 {
  "tau": "1302",
  "p": 3,
  "C": {
   "0": [
    0,
    0,
    0,
    0,
    0,
    1,
    0,
    1,
    0
   ],
   "1": [
    0,
    0,
    0,
    0,
    1,
    0,
    0,
    -1,
    0
   ],
   "2": [
    -1,
    0,
    0,
    1,
    0,
    0,
    0,
    0,
    0
   ]
  },
  "Q_id": [
   1,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0
  ],
  "P_tau": [
   0,
   0,
   0,
   1,
   1,
   1,
   0,
   0,
   0
  ],
  "V": [
   0,
   0,
   0,
   -1,
   0,
   0,
   1,
   0,
   0
  ]
 },
 {
  "tau": "2031",
  "p": 1,
  "C": {
   "0": [
    0,
    0,
    0,
    0,
    0,
    -1,
    0,
    0,
    1
   ],
   "2": [
    0,
    0,
    0,
    0,
    0,
    1,
    0,
    1,
    0
   ],
   "3": [
    1,
    0,
    0,
    0,
    0,
    0,
    -1,
    0,
    0
   ]
  },
  "Q_id": [
   0,
   0,
   0,
   0,
   0,
   0,
   -1,
   -1,
   -1
  ],
  "P_tau": [
   -1,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0
  ],
  "V": [
   0,
   0,
   0,
   -1,
   0,
   0,
   1,
   0,
   0
  ]
 }
]""")

PERMS = list(itertools.permutations(range(4)))
PID = {p: i for i, p in enumerate(PERMS)}
ID = PID[(0, 1, 2, 3)]

def midx(i, j):
    return 3 * i + j

def matmul(A, B):
    return tuple(
        sum(A[midx(i, k)] * B[midx(k, j)] for k in range(3))
        for i in range(3) for j in range(3)
    )

def word_values(mats, var_pos=None, var_mat=None):
    out = []
    for perm in PERMS:
        M = None
        for q in perm:
            A = var_mat if (var_pos is not None and q == var_pos) else mats[q]
            M = A if M is None else matmul(M, A)
        out.append(M)
    return out

def nz(A):
    return any(A)

def unit(i, j):
    v = [0] * 9
    v[midx(i, j)] = 1
    return tuple(v)

def ident3():
    v = [0] * 9
    v[0] = v[4] = v[8] = 1
    return tuple(v)

# 1. Support inclusion and PI_{3,4}=0
iso = (unit(0, 0), unit(0, 1), unit(1, 1), unit(1, 2))  # E00,E01,E11,E12
vals = word_values(iso)
nzwords = [PERMS[i] for i, v in enumerate(vals) if nz(v)]
assert nzwords == [(0, 1, 2, 3)], nzwords
assert vals[ID] == unit(0, 2)
print("1. isolating tuple E00,E01,E11,E12: only w_0123 nonzero (=E02): OK")

# 2. Seventeen exact pair templates over Z
A = {
    '0132','0213','0231','0312','0321','1023','1032','1203',
    '1230','1302','2013','2031','2103','2310','3012','3201','3210'
}
found = set()
for T in TEMPLATES:
    tau_s = T["tau"]
    tau = tuple(int(c) for c in tau_s)
    ti = PID[tau]
    p = T["p"]
    C = [None] * 4
    for q, v in T["C"].items():
        C[int(q)] = tuple(v)
    C[p] = ident3()
    Q = tuple(T["Q_id"])
    P = tuple(T["P_tau"])
    V = tuple(T["V"])
    assert nz(V)
    vQ = word_values(C, p, Q)
    vP = word_values(C, p, P)
    for w in range(24):
        if w != ID:
            assert not nz(vQ[w]), (tau_s, "Q nonzero on non-id", PERMS[w], vQ[w])
        if w != ti:
            assert not nz(vP[w]), (tau_s, "P nonzero on non-tau", PERMS[w], vP[w])
    assert vQ[ID] == V
    assert vP[ti] == tuple(-x for x in V)
    found.add(tau_s)

assert found == A and len(found) == 17
print("2. all 17 integer pair templates verified on all 24 words: OK")

def inv(p):
    q = [0] * 4
    for i, v in enumerate(p):
        q[v] = i
    return tuple(q)

def comp(p, q):
    return tuple(p[q[i]] for i in range(4))

# 3. Support graph on S_4
S = PERMS
Sidx = {p: i for i, p in enumerate(S)}
allowed = {tuple(int(c) for c in s) for s in A}
assert all(inv(p) in allowed for p in allowed), "A not inverse-closed"
adj = [0] * 24
for i, s in enumerate(S):
    mask = 0
    for j, t in enumerate(S):
        if i != j and comp(inv(s), t) in allowed:
            mask |= 1 << j
    adj[i] = mask
assert all(bin(a).count("1") == 17 for a in adj), "graph not 17-regular"
print("3a. A inverse-closed; graph on S_4 is 17-regular: OK")

nonnb = [i for i in range(24) if i != ID and not ((adj[ID] >> i) & 1)]
assert len(nonnb) == 6
maxdisc = 0
for msk in range(1, 1 << len(nonnb)):
    B = {nonnb[k] for k in range(len(nonnb)) if (msk >> k) & 1}
    Acomp = set()
    for v in range(24):
        if v in B:
            continue
        if all(not ((adj[v] >> b) & 1) for b in B):
            Acomp.add(v)
    if ID in Acomp:
        maxdisc = max(maxdisc, len(Acomp) + len(B))
assert maxdisc == 7, maxdisc

def mask_connected(mask):
    verts = [i for i in range(24) if (mask >> i) & 1]
    if len(verts) <= 1:
        return True
    seen = 1 << verts[0]
    frontier = 1 << verts[0]
    while frontier:
        newf = 0
        f = frontier
        while f:
            b = f & -f
            u = b.bit_length() - 1
            f ^= b
            newf |= adj[u] & mask & ~seen
        if not newf:
            break
        seen |= newf
        frontier = newf
    return seen == mask

disc = set()
for k in range(2, 8):
    for comb in itertools.combinations(range(24), k):
        mask = 0
        for i in comb:
            mask |= 1 << i
        if not mask_connected(mask):
            disc.add(mask)
maximal = []
for m in disc:
    is_max = True
    for v in range(24):
        if not ((m >> v) & 1) and (m | (1 << v)) in disc:
            is_max = False
            break
    if is_max:
        maximal.append(m)
assert len(maximal) == 48, len(maximal)

rho_list = list(itertools.permutations(range(4)))
def act(mask, rho):
    out = 0
    m = mask
    while m:
        b = m & -m
        i = b.bit_length() - 1
        m ^= b
        p = S[i]
        q = tuple(rho[x] for x in p)
        out |= 1 << Sidx[q]
    return out

def canon(mask):
    return min(act(mask, rho) for rho in rho_list)

M1 = [(0,1,2,3),(0,1,3,2),(2,1,3,0),(3,1,2,0)]
M2 = [(0,1,2,3),(0,3,2,1),(1,3,2,0),(3,1,2,0)]
M3 = [(0,1,2,3),(0,1,3,2),(0,2,3,1),(1,0,3,2),(2,1,3,0),(3,0,2,1),(3,1,0,2)]
def mask_of(W):
    return sum(1 << Sidx[w] for w in W)
canons = {canon(m) for m in maximal}
assert canons == {canon(mask_of(M1)), canon(mask_of(M2)), canon(mask_of(M3))}
assert mask_of(M3) in maximal
print("3b. max disconnected size 7; 48 maximal supports; 3 orbits M1,M2,M3: OK")

# 4. M1, M2: contraction deleting symbol 0 is injective
for name, M in [("M1", M1), ("M2", M2)]:
    d0 = [tuple(x for x in w if x != 0) for w in M]
    assert len(set(d0)) == 4, (name, d0)
print("4. M1,M2: deletion of symbol 0 injective on the 4 words: OK")

# 5. M3 deletion patterns and residual connectivity
def delete_std(w, j):
    rem = [x for x in w if x != j]
    order = sorted(rem)
    rank = {v: i for i, v in enumerate(order)}
    return tuple(rank[x] for x in rem)

d2 = [delete_std(w, 2) for w in M3]
d0 = [delete_std(w, 0) for w in M3]
assert d2[0] == d2[1] and len(set(d2)) == 6 and len(set(d2[2:])) == 5
assert len(set(d2[2:]) & {d2[0]}) == 0
assert d0[1] == d0[3] and len(set(d0)) == 6
assert len(set(d0) - {d0[1]}) == 5
res = [M3[0], M3[1], M3[3]]
for a, b in itertools.combinations(res, 2):
    assert comp(inv(a), b) in allowed, (a, b, comp(inv(a), b))
print("5. M3 deletion patterns and residual three-word connectivity: OK")

# 6. Known M_2 degree-4 pair failure witness on M_3
def poly_eval4(mats, coeffs):
    out = [0] * 9
    wv = word_values(mats)
    for perm, c in coeffs.items():
        if c:
            v = wv[PID[perm]]
            for k in range(9):
                out[k] += c * v[k]
    return tuple(out)

f4 = {(0,1,2,3): 1, (1,0,2,3): -1, (0,1,3,2): -1, (1,0,3,2): 1}
g4 = {(2,3,0,1): 1, (2,3,1,0): -1, (3,2,0,1): -1, (3,2,1,0): 1}
W = (unit(0,0), unit(0,1), unit(0,2), unit(2,0))
assert poly_eval4(W, f4) == (0,) * 9
assert poly_eval4(W, g4) == unit(0,1)
print("6. M_2 pair f4,g4 fails on M_3 at (E00,E01,E02,E20): f4=0, g4=E01: OK")
print("\nALL P15 CERTIFICATES VERIFIED")
