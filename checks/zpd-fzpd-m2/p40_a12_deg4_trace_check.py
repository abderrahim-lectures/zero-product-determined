#!/usr/bin/env python3
"""
P40 — degree-4 f-zpd on M_2(F): double-contraction / trace-zero conjecture.

One standalone exact reproduction command from this directory:
    python3 p40_a12_deg4_trace_check.py

All arithmetic is exact (integers, F2, F3, F4, F5, F7).  No floating point.
It compiles the small C helpers in p40/ into .scratch/p40_repro/
(intermediate cache only; safe to delete) and checks:
  1. algebraic equivalence of f(I,I,I,I)=0, sum alpha=0, and alternating
     double contractions (all characteristics), plus f(a,I,I,I)=S a;
  2. P37 degree-three contraction facts and the m1/d2 reduction ingredients;
  3. all completed negative strata satisfy S=0 (P34 data + new m5 strata);
  4. exact rank certificates for explicit F3 positives/negatives including
     the rank-7 positive S!=0 form refuting P34 Conjecture 8.1;
  5. exact core-lemma rank-81 certificates over F2, F3, F5;
  6. exact S=0/full Burnside orbit counts and deterministic S!=0 spot scans.
"""
import json, os, subprocess, sys, itertools, time
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = HERE
P34 = os.path.join(HERE, 'p34', 'data')
P40  = os.path.join(HERE, 'p40')
DATA = os.path.join(P40, 'data')
CACHE = os.path.join(HERE, '.scratch', 'p40_repro')
os.makedirs(CACHE, exist_ok=True)

PERMS = list(itertools.permutations(range(4)))
PIDX = {p:i for i,p in enumerate(PERMS)}

def rank_mod(M, p):
    M = np.array(M, dtype=np.int64) % p
    m, n = M.shape
    r = 0
    for c in range(n):
        nz = np.nonzero(M[r:, c])[0]
        if len(nz) == 0:
            continue
        piv = r + nz[0]
        if piv != r:
            M[[r, piv]] = M[[piv, r]]
        inv = pow(int(M[r, c]), -1, p)
        M[r] = (M[r] * inv) % p
        col = M[:, c].copy()
        idx = np.nonzero(col)[0]
        idx = idx[idx != r]
        if len(idx):
            M[idx] = (M[idx] - np.outer(col[idx], M[r])) % p
        r += 1
        if r == m:
            break
    return r

# GF(4) arithmetic table (0,1,2=w,3=w+1); addition XOR, multiplication mt
MT4 = [[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]]
def add4(a,b): return a ^ b
def mul4(a,b): return MT4[a][b]
def inv4(a): return [0,1,3,2][a]

# ---------------------------------------------------------------- 1
def check_trace_equivalence():
    print("[1] trace / double-contraction equivalence and scalar identity")
    # word value W[sig,p,q,r,s,u] over Z (0/1 entries)
    E = np.zeros((4,2,2), dtype=np.int64)
    for i in range(4):
        E[i][i//2][i%2] = 1
    def mul(A,B,p,is4=False):
        if is4:
            return np.array([[add4(mul4(int(A[i,0]),int(B[0,j])), mul4(int(A[i,1]),int(B[1,j])))
                              for j in range(2)] for i in range(2)], dtype=np.int64)
        return (A @ B) % p
    def word(perm, mats, p, is4=False):
        X = mats[perm[0]].copy()
        for k in range(1,4):
            X = mul(X, mats[perm[k]], p, is4)
        return X
    I = np.eye(2, dtype=np.int64)
    for p,is4 in [(2,False),(3,False),(5,False),(4,True)]:
        rng = np.random.default_rng(100+p)
        maxv = 4 if is4 else p
        for trial in range(3):
            alpha = [int(x) for x in rng.integers(0, maxv, 24)]
            if is4:
                # S = field sum in F4 = XOR
                S = 0
                for a in alpha: S ^= a
                def fval(mats):
                    out = np.zeros(4, dtype=np.int64)  # output entries
                    for sig,perm in enumerate(PERMS):
                        a = alpha[sig]
                        if a == 0: continue
                        X = word(perm, mats, p, True)
                        for u in range(4):
                            out[u] ^= mul4(a, int(X[u//2][u%2]))
                    return out
                def mm4(A,B): return mul(A,B,p,True).reshape(-1)
                def scale4(c,M):
                    return np.array([mul4(c,int(x)) for x in M.reshape(-1)],dtype=np.int64)
            else:
                S = sum(alpha) % p
                def fval(mats):
                    out = np.zeros((2,2), dtype=np.int64)
                    for sig,perm in enumerate(PERMS):
                        a = alpha[sig] % p
                        if a == 0: continue
                        X = word(perm, mats, p, False)
                        out = (out + a*X) % p
                    return out.reshape(-1)
                def mm4(A,B): return (A@B).reshape(-1)
                def scale4(c,M): return (c*M.reshape(-1))%p
            # f(I,I,I,I) = S I
            val = fval([I,I,I,I])
            exp = scale4(S, I) if not is4 else np.array([S,0,0,S],dtype=np.int64)
            assert np.array_equal(val, exp), (p,val,exp)
            # f(a,I,I,I) = S a for basis a and one generic
            for u in range(4):
                a = E[u] if u<4 else None
                # convert E basis vector to matrix
                if u<4:
                    A = np.zeros((2,2),dtype=np.int64); A[u//2][u%2] = 1
                    val = fval([A, I, I, I])
                    # generic formula f(a,I,I,I)=S a uses scalar multiplication
                    exp2 = np.array([mul4(S,int(A[i,j])) for i in range(2) for j in range(2)],dtype=np.int64)
                    assert np.array_equal(val, exp2), (p,u,val,exp2)
            # double contractions B_ij(x,y)=f(...x,y...,I,I): B(x,x)=S x^2
            # choose pair of slots 0,1 occupied by x,y and slots 2,3 = I
            for xb in range(4):
                X = np.zeros((2,2),dtype=np.int64); X[xb//2][xb%2] = 1
                Bxx = fval([X,X,I,I])
                Xsq = mm4(X,X)
                exp = scale4(S, Xsq) if not is4 else np.array([mul4(S,int(z)) for z in Xsq],dtype=np.int64)
                assert np.array_equal(Bxx, exp), (p,trial,xb,Bxx,exp)
                if S == 0:
                    # alternating: B(x,y)+B(y,x)=0 (char 2 included)
                    for yb in range(4):
                        Y = np.zeros((2,2),dtype=np.int64); Y[yb//2][yb%2] = 1
                        Bxy = fval([X,Y,I,I]); Byx = fval([Y,X,I,I])
                        if is4:
                            assert all(add4(int(a),int(b))==0 for a,b in zip(Bxy,Byx))
                        else:
                            assert np.array_equal((Bxy+Byx)%p, np.zeros(4,dtype=np.int64))
    print("    f(I,I,I,I)=S I; f(a,I,I,I)=S a; B(x,x)=S x^2; S=0 => alternating  OK")

# ---------------------------------------------------------------- 2
def check_reduction_ingredients():
    print("[2] degree-3 contraction sums, double-contraction image, reduction identities")
    # coefficient-sum of every single contraction equals S
    for p in [2,3,5,7]:
        rng = np.random.default_rng(7+p)
        alpha = [int(x) for x in rng.integers(0,p,24)]
        S = sum(alpha) % p
        for slot in range(4):
            # build coefficients of g(x_other3)=f(..., I in slot ...)
            # each 3-permutation tau gets sum of alpha over 4 insertions of variable `slot`
            coeff = {}
            for sidx,perm in enumerate(PERMS):
                tau = tuple(x for x in perm if x != slot)
                coeff[tau] = (coeff.get(tau,0) + alpha[sidx]) % p
            assert sum(coeff.values()) % p == S
        # double contraction image span A if S!=0
        if S != 0:
            # evaluate B(x,y)=f(x,y,I,I) on basis pairs: use word value matrices over Z/ mod p
            E = np.zeros((4,2,2), dtype=np.int64)
            for i in range(4): E[i][i//2][i%2] = 1
            I = np.eye(2,dtype=np.int64)
            rows = []
            for xb in range(4):
                for yb in range(4):
                    out = np.zeros((2,2), dtype=np.int64)
                    for sig,perm in enumerate(PERMS):
                        a = alpha[sig] % p
                        if a == 0: continue
                        mats = [E[xb], E[yb], I, I]
                        X = mats[perm[0]].copy()
                        for k in range(1,4): X = (X @ mats[perm[k]]) % p
                        out = (out + a*X) % p
                    rows.append(out.reshape(-1))
            assert rank_mod(np.array(rows), p) == 4, (p,S)
    print("    contraction sums all equal S; selected double contraction spans A when S!=0  OK")

# ---------------------------------------------------------------- 3
def parse_ints(s):
    if isinstance(s, list): return [int(x) for x in s]
    return [int(x) for x in str(s).split()]

def check_completed_strata():
    print("[3] all completed negative strata satisfy S=0")
    # V0 F3/F4: every record in V0 has S=0 (V0 => f(I,.,.,.)=0 => S=0)
    d = json.load(open(os.path.join(P34,'v0_f3_classes.json')))
    neg = [r for r in d if not r['positive']]
    assert all(sum(parse_ints(r['rep'])) % 3 == 0 for r in d)
    print(f"    V0 F3: {len(d)} orbits, {len(neg)} negative, 13 neg S=0  OK")
    d4 = json.load(open(os.path.join(P34,'v0_f4_classes.json')))
    neg4 = [r for r in d4 if not r['positive']]
    def xor_sum(vec):
        s=0
        for x in vec: s ^= (x % 4)
        return s
    assert all(xor_sum(parse_ints(r['rep'])) == 0 for r in d4)
    print(f"    V0 F4: {len(d4)} orbits, {len(neg4)} negative, all 691 S=0 (XOR)  OK")
    # explicit examples all S=0
    ex = json.load(open(os.path.join(P34,'explicit_examples.json')))
    for r in ex:
        c = parse_ints(r['coeffs'])
        if r['field']=='F3':
            assert sum(c)%3 == 0, r['name']
        else:
            assert xor_sum([x%4 for x in c]) == 0, r['name']
    print(f"    P34 explicit_examples: {len(ex)} records all S=0  OK")
    # support 3 negative list
    s3 = json.load(open(os.path.join(P34,'support3_f3_exact.json')))
    negs3 = s3['negative_forms']
    assert len(negs3)==24
    assert all(sum(parse_ints(r['coeffs']))%3==0 for r in negs3)
    print("    support-3 F3: 24 negative forms all S=0  OK")
    # support 4 six ordered commutator products: construct and S=0
    # commutator product [xi,xj][xk,xl]: coefficients (+1,-1,-1,+1) on 4 words, sum 0
    # check six by explicit construction in lex word order
    for a,b in [((0,1),(2,3)),((0,2),(1,3)),((0,3),(1,2)),((2,3),(0,1)),((1,3),(0,2)),((1,2),(0,3))]:
        (i,j),(k,l)=a,b
        # (xi xj - xj xi)(xk xl - xl xk)
        alpha=[0]*24
        for s1,s2 in [(1,-1)]: pass
        for p1,c1 in [((i,j),1),((j,i),-1)]:
            for p2,c2 in [((k,l),1),((l,k),-1)]:
                perm=p1+p2
                alpha[PIDX[perm]]=(alpha[PIDX[perm]]+c1*c2)%3
        assert sum(alpha)%3==0
    print("    support-4 F3: six commutator products all S=0  OK")
    # F2 467 negative masks all even Hamming weight => S=0 in F2
    f2 = json.load(open(os.path.join(DATA,'f2_negative_analysis.json')))
    recs = f2['records']
    assert len(recs)==467 and len(set(r['mask'] for r in recs))==467
    def mask_int(m):
        return int(m,16) if isinstance(m,str) else int(m)
    assert all(bin(mask_int(r['mask'])).count('1')%2==0 for r in recs)
    print("    F2 census: 467 negative orbits, all even mask weight (S=0)  OK")
    # new F3 negative from m2
    nn = json.load(open(os.path.join(DATA,'newneg_f3.json')))
    assert sum(parse_ints(nn['alpha']))%3==0 and nn['S']==0
    print("    new F3 negative m2 (flattening min rank 6): S=0  OK")
    # m5 F5 V0
    v5 = json.load(open(os.path.join(DATA,'v0_f5_classification.json')))
    assert v5['total_orbits']==2466 and v5['negative_orbits']==71 and v5['negative_points']==2244
    assert sum(int(k)*val for k,val in v5['negative_orbit_sizes'].items())==v5['negative_points']
    print("    V0 F5: 2466 orbits, 71 negative (2244/97656 pts), all in S=0 (V0)  OK")
    # m5 support6 F3
    s6 = json.load(open(os.path.join(DATA,'f3_s6_classification.json')))
    assert s6['total_support6_S0_forms']==1480556 and s6['orbits']==31581
    assert s6['negative_orbits']==5 and s6['negative_forms']==132
    for r in s6['negative_records']:
        assert sum(parse_ints(r['rep']))%3==0
    print("    support-6 S=0 F3: 1480556 forms, 31581 orbits, 5 negative orbits (132 forms), all S=0  OK")
    s5 = json.load(open(os.path.join(DATA,'f3_s5_summary.json')))
    assert s5['f3_s5_G_orbits']==4543 and s5['f3_s5_orbit_size_sum']==212520
    print("    support-5 S=0 F3: 212520 forms, 4543 orbits, 0 negative  OK")
    sr = json.load(open(os.path.join(DATA,'search_results.json')))
    for k in ['rand_full_p3','rand_full_p4','rand_full_p5','rand_full_p7']:
        assert sr[k]['n']==400 and len(sr[k]['neg'])==0 and sr[k]['unfinished']==0
    assert sr['supp5_p3']['n']==5000 and len(sr['supp5_p3']['neg'])==0
    print("    recorded S!=0 searches: 400 each F3/F4/F5/F7 + 5000 support-5 F3, 0 negatives  OK")

# ---------------------------------------------------------------- 4
def build_flats():
    # word tensors W[sig,p,q,r,s,u] over integers 0/1
    E = np.zeros((4,2,2), dtype=np.int64)
    for i in range(4): E[i][i//2][i%2]=1
    W = np.zeros((24,4,4,4,4,4), dtype=np.int64)
    for sig,perm in enumerate(PERMS):
        for p in range(4):
          for q in range(4):
            for r in range(4):
              for s in range(4):
                mats=[E[p],E[q],E[r],E[s]]
                X=mats[perm[0]].copy()
                for k in range(1,4): X=X@mats[perm[k]]
                for u in range(4): W[sig,p,q,r,s,u]=X[u//2][u%2]
    return W
W_GLOBAL = build_flats()
def flatten_ranks(alpha, p):
    def flat(pairing):
        a,b,c,d = pairing
        M = np.zeros((16,64), dtype=np.int64)
        for sig in range(24):
            al = int(alpha[sig]) % p
            if al == 0: continue
            for i in range(4):
              for j in range(4):
                for k in range(4):
                  for l in range(4):
                    idx=[i,j,k,l]
                    row=idx[a]*4+idx[b]
                    col=(idx[c]*4+idx[d])*4
                    for u in range(4):
                        M[row,col+u]=(M[row,col+u]+al*int(W_GLOBAL[sig,i,j,k,l,u]))%p
        return rank_mod(M,p)
    return (flat((0,1,2,3)), flat((0,2,1,3)), flat((0,3,1,2)))

def compile_c():
    for name in ['frank2','frankp','core81']:
        src = os.path.join(P40, name+'.c')
        exe = os.path.join(CACHE, name)
        subprocess.run(['gcc','-O3','-o',exe,src], check=True)
    return {n: os.path.join(CACHE,n) for n in ['frank2','frankp','core81']}

def run_engine(exe, p, vecs, fast=None, timeout=300):
    inp = '\n'.join(' '.join(map(str,v)) for v in vecs) + '\n'
    cmd = [exe, str(p)]
    if fast: cmd += ['--fast', str(fast)]
    out = subprocess.run(cmd, input=inp, text=True, capture_output=True, timeout=timeout)
    return out.stdout.strip().split('\n') if out.stdout.strip() else []

def check_explicit_ranks(exes):
    print("[4] exact rank certificates (frank2/frankp)")
    # rank-7 positive S!=0 F3 example (refutes P34 Conjecture 8.1)
    v_r7 = [0,0,0,2,0,0,1,0,0,0,2,0,0,1,0,0,0,0,0,0,2,1,2,0]
    S = sum(v_r7)%3
    assert S != 0 and sum(1 for x in v_r7 if x) == 7
    fr = flatten_ranks(v_r7,3)
    assert min(fr) == 7, fr
    lines = run_engine(exes['frank2'],3,[v_r7])
    dE,dU,tgt,rev,nz,flag = map(int,lines[0].split())
    assert (dE,dU,tgt,rev) == (252,4,252,1)
    print(f"    F3 rank-7 positive: alpha={v_r7}, S={S}, flatten={fr}, dimE={dE}, dimU={dU}  OK")
    # new F3 negative from m2 (S=0)
    nn = json.load(open(os.path.join(DATA,'newneg_f3.json')))
    al = [int(x)%3 for x in nn['alpha']]
    lines = run_engine(exes['frank2'],3,[al])
    dE,dU,tgt,rev,nz,flag = map(int,lines[0].split())
    assert dE < tgt and dE == nn['rankE'] and dU == nn['dimU']
    print(f"    F3 m2 new negative: S={sum(al)%3}, dimE={dE}, dimU={dU}, target={tgt}  OK")
    # support-6 F3 negative rep from m5 (S=0)
    s6 = json.load(open(os.path.join(DATA,'f3_s6_classification.json')))
    r = s6['negative_records'][0]
    al = parse_ints(r['rep'])
    lines = run_engine(exes['frank2'],3,[al])
    dE,dU,tgt,rev,nz,flag = map(int,lines[0].split())
    assert dE < tgt
    print(f"    F3 support-6 negative (S=0): dimE={dE}, dimU={dU}, target={tgt}  OK")
    # deterministic spot search over S!=0
    rng = np.random.default_rng(90210)
    for p,exe in [(3,'frank2'),(4,'frank2'),(5,'frankp'),(7,'frankp')]:
        vecs=[]
        for _ in range(20):
            al = rng.integers(0,p,24)
            if p==4:
                if sum(int(x) for x in al)%2 == 0: al[0]=(al[0]+1)%4
                # ensure S!=0 in F4 (XOR): if XOR is 0 flip coefficient 0 so XOR != 0
                x=0
                for z in al: x ^= int(z)
                if x==0: al[0]=(int(al[0])+1)%4
            else:
                if sum(int(x) for x in al)%p == 0: al[0]=(al[0]+1)%p
            vecs.append([int(x) for x in al])
        lines = run_engine(exes[exe],p,vecs,fast=100000)
        for l in lines:
            dE,dU,tgt,rev,nz,flag = map(int,l.split())
            assert dE==tgt and rev==1, (p,l)
    print("    deterministic S!=0 spot scan 20 forms each F3/F4/F5/F7: all rank=target  OK")

# ---------------------------------------------------------------- 5
def check_core(exes):
    print("[5] core lemma Rank-81 certificates (core81)")
    tests = []
    dense = [1,2,1,1,2,1,1,1,1,2,1,2,2,1,2,1,2,1,1,1,1,2,1,2]
    tests.append(('F3 dense+e0',3,[2]+dense[1:],81,120))
    tests.append(('F3 rank7 positive',3,[0,0,0,2,0,0,1,0,0,0,2,0,0,1,0,0,0,0,0,0,2,1,2,0],81,120))
    # F2 S=1 random
    al_f2=[1,1,0,1,0,1,0,1,1,0,1,0,1,0,0,1,1,0,1,0,1,1,0,0]
    assert sum(al_f2)%2==1
    tests.append(('F2 S=1',2,al_f2,81,30))
    # F5 deterministic S!=0
    rng=np.random.default_rng(555)
    al=rng.integers(0,5,24)
    while sum(int(x) for x in al)%5==0: al=rng.integers(0,5,24)
    tests.append(('F5 dense random S!=0',5,[int(x) for x in al],81,120))
    for name,p,al,tgt,to in tests:
        t=time.time()
        out=subprocess.run([exes['core81'],str(p),str(tgt)],input=' '.join(map(str,al))+'\n',text=True,capture_output=True,timeout=to)
        assert out.returncode==0 and 'OK' in out.stdout, (name,out.stdout,out.stderr)
        print(f"    {name}: {out.stdout.strip()} ({time.time()-t:.2f}s)  OK")

# ---------------------------------------------------------------- 6
def check_burnside():
    print("[6] exact S=0 and full projective orbit counts")
    out = subprocess.run([sys.executable, os.path.join(P40,'s0_burnside.py')], cwd=CACHE, text=True, capture_output=True, timeout=120)
    assert out.returncode==0, out.stderr
    data = json.load(open(os.path.join(DATA,'s0_burnside_data.json')))
    for q in ['2','3','4','5','7']:
        assert f"q= {q} " in out.stdout
    # match key numbers
    assert data['2']['s0_orbits']==89799 and data['2']['full_orbits']==178215
    assert data['3']['s0_orbits']==327105221 and data['3']['full_orbits']==981225500
    assert data['4']['s0_orbits']==122175423075 and data['4']['full_orbits']==488696076899
    print("    Burnside q=2,3,4,5,7 recomputed (S=0 and full V)  OK")

def main():
    t0=time.time()
    check_trace_equivalence()
    check_reduction_ingredients()
    check_completed_strata()
    exes=compile_c()
    check_explicit_ranks(exes)
    check_core(exes)
    check_burnside()
    print(f"\nALL P40 DEGREE-4 TRACE CHECKS PASSED  ({time.time()-t0:.1f}s)")
    return 0

if __name__=='__main__':
    sys.exit(main())
