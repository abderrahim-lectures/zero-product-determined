#!/usr/bin/env python3
"""
Exact verifier for the S!=0 zero-trace-pair theorem (direction d1, m7).

It checks:
 1. the three explicit zero families (P/D0/H) as exact polynomial/rational identities;
 2. the S3 transform table reducing P1 and WH to 18 factors F0..F17;
 3. the exact covering certificate
       16*(S*F3*F6*F9)^2 = sum_{k=1..9} C_k * Q_k   over Z
    (certificate polynomials in cert_int.json), and the mod-2 certificate
       S*F3*F6*F9 = sum C2_k Q_k (mod 2);
 4. (optional, default on) exhaustive finite-field check over F5 and F7 that the
    three families applied over S3 produce an actual zero with nonzero trace pair
    for every S!=0 coefficient line.
All arithmetic is exact.
"""
import json, itertools, sys, os
from collections import defaultdict
import sympy as sp

A = sp.symbols('a0 a1 a2 a3 a4 a5')
A = list(A)
WORDS = [(0,1,2),(0,2,1),(1,0,2),(1,2,0),(2,0,1),(2,1,0)]
PERMS = list(itertools.permutations(range(3)))

# ---------- basic matrix/word operations (sympy exact) ----------
def mm_sym(X, Y):
    return sp.Matrix([[X[0,0]*Y[0,0]+X[0,1]*Y[1,0], X[0,0]*Y[0,1]+X[0,1]*Y[1,1]],
                      [X[1,0]*Y[0,0]+X[1,1]*Y[1,0], X[1,0]*Y[0,1]+X[1,1]*Y[1,1]]])
def mat_sym(v):
    return sp.Matrix([[v[0], v[1]], [v[2], v[3]]])
def eval_f_sym(alpha, a, b, c):
    mats = [a, b, c]
    out = sp.zeros(2, 2)
    for coef, w in zip(alpha, WORDS):
        P = sp.eye(2)
        for idx in w:
            P = mm_sym(P, mats[idx])
        out = out + coef * P
    return sp.expand(out)
def trace_sym(M):
    return sp.expand(M[0,0] + M[1,1])

# ---------- the 18 factors ----------
F = [None]*18
F[0] = A[0] + A[5]
F[1] = A[1] + A[3]
F[2] = A[2] + A[4]
F[3] = A[0]*A[1] + A[0]*A[2] - A[3]*A[5] - A[4]*A[5]
F[4] = A[0]*A[1] + A[0]*A[4] - A[2]*A[5] - A[3]*A[5]
F[5] = A[0]*A[1] + A[1]*A[2] - A[3]*A[4] - A[3]*A[5]
F[6] = A[0]*A[1] + A[1]*A[4] - A[2]*A[3] - A[3]*A[5]
F[7] = A[0]*A[2] + A[0]*A[3] - A[1]*A[5] - A[4]*A[5]
F[8] = A[0]*A[2] + A[1]*A[2] - A[3]*A[4] - A[4]*A[5]
F[9] = A[0]*A[2] - A[1]*A[4] + A[2]*A[3] - A[4]*A[5]
F[10]= A[0]*A[3] - A[1]*A[4] - A[1]*A[5] + A[2]*A[3]
F[11]= A[0]*A[4] + A[1]*A[4] - A[2]*A[3] - A[2]*A[5]
F[12]= A[0]*A[1]*A[2] + A[3]*A[4]*A[5]
F[13]= A[0]*A[1]*A[3] + A[0]*A[1]*A[5] + A[0]*A[3]*A[5] + A[1]*A[3]*A[5]
F[14]= A[0]*A[1]*A[4] + A[2]*A[3]*A[5]
F[15]= A[0]*A[2]*A[3] + A[1]*A[4]*A[5]
F[16]= A[0]*A[2]*A[4] + A[0]*A[2]*A[5] + A[0]*A[4]*A[5] + A[2]*A[4]*A[5]
F[17]= A[1]*A[2]*A[3] + A[1]*A[2]*A[4] + A[1]*A[3]*A[4] + A[2]*A[3]*A[4]
for i in range(18):
    F[i] = sp.expand(F[i])

S = sp.expand(F[0] + F[1] + F[2])
Cplus = A[0] + A[3] + A[4]
Cminus = A[1] + A[2] + A[5]

# ---------- permutation action: (sigma.alpha)_{sigma(w)}=alpha_w ----------
def act_perm(alpha, perm):
    out = [None]*6
    for si, sig in enumerate(WORDS):
        out[WORDS.index(tuple(perm[sig[k]] for k in range(3)))] = alpha[si]
    return out

def D0_of(al):
    a0,a1,a2,a3,a4,a5 = al
    return sp.expand(a0*a2 - a1*a4 + a2*a3 - a4*a5)
def G3_of(al):
    a0,a1,a2,a3,a4,a5 = al
    return sp.expand(a0*a3 - a1*a4 - a1*a5 + a2*a3)
def H4_of(al):
    a0,a1,a2,a3,a4,a5 = al
    return sp.expand(a1*a2*a3 + a1*a2*a4 + a1*a3*a4 + a2*a3*a4)
def H_of(al):
    a0,a1,a2,a3,a4,a5 = al
    return sp.expand(a0*a2*a3 + a1*a4*a5)
def w_of(al):
    return sp.expand(al[2] + al[4])

# ---------- 1. three families ----------
def check_families():
    a0,a1,a2,a3,a4,a5 = A
    # Main P family
    d1 = a0+a2; e1 = a2*(a1+a4); f1 = a1
    d2 = a4+a5; e2 = -a4*(a2+a3); f2 = a3
    B0 = sp.expand(e1*f2 - f1*e2)
    Z  = sp.expand(f1*d2 - d1*f2)
    B3 = sp.expand(d1*e2 - e1*d2)
    C1 = sp.expand(-S*B0*Z*D0_of(A))
    Amat = mat_sym((1,0,0,0))
    Bmat = mat_sym((sp.expand(B0*D0_of(A)), sp.expand(a2*C1), -a4, sp.expand(B3*D0_of(A))))
    Cmat = mat_sym((sp.expand(Z*D0_of(A)), C1, 1, 0))
    Fc = eval_f_sym(A, Amat, Bmat, Cmat)
    assert all(sp.expand(Fc[i,j]) == 0 for i in range(2) for j in range(2)), "P family zero failed"
    Tp = trace_sym(mm_sym(mm_sym(Amat,Bmat),Cmat))
    Tm = trace_sym(mm_sym(mm_sym(Amat,Cmat),Bmat))
    P1 = sp.expand(sp.expand(w_of(A))*D0_of(A)*G3_of(A)*H4_of(A))
    assert sp.expand(Tp - P1*Cminus) == 0
    assert sp.expand(Tm + P1*Cplus) == 0
    # D0 family
    X,Y = sp.symbols('X Y')
    B0m = mat_sym((0,X,Y,0)); C0m = mat_sym((0,1,1,0))
    Fd = eval_f_sym(A, Amat, B0m, C0m)
    # we do not impose the kernel relations here; check the raw expressions:
    assert sp.expand(Fd[0,0] - ((a0+a3)*X + (a1+a5)*Y)) == 0
    assert sp.expand(Fd[1,1] - (a4*X + a2*Y)) == 0
    assert Fd[0,1] == 0 and Fd[1,0] == 0
    assert trace_sym(mm_sym(mm_sym(Amat,B0m),C0m)) == X
    assert trace_sym(mm_sym(mm_sym(Amat,C0m),B0m)) == Y
    # H family rational identities
    H = a0*a2*a3 + a1*a4*a5
    w = a2 + a4
    c0 = -D0_of(A)/S
    # R1, R2 are the S-multiples of the two right hand sides
    R1 = sp.expand(-(a0+a2)*S + (a1+a4)*a2*D0_of(A))
    R2 = sp.expand(-(a4+a5)*S - (a2+a3)*a4*D0_of(A))
    # solution of [[a1,a0*a2],[a3,-a4*a5]] [b3,c3]^T = [R1/S,R2/S]^T, det=-H:
    # b3 = Rb3/(S*H), c3 = Rc3/(S*H)
    SH = sp.expand(S*H)
    Rb3 = sp.expand(a4*a5*R1 + a0*a2*R2)
    Rc3 = sp.expand(a3*R1 - a1*R2)
    # clear denominators S*H: b' = (S H) b, c' = (S H) c, both polynomial
    Bp = mat_sym((SH, sp.expand(a2*SH), sp.expand(-a4*SH), Rb3))
    Cp = mat_sym((sp.expand(-D0_of(A)*H), SH, SH, Rc3))
    FHp = eval_f_sym(A, Amat, Bp, Cp)
    for i in range(2):
        for j in range(2):
            assert sp.expand(FHp[i,j]) == 0, ("H family zero failed", i, j)
    TpHp = trace_sym(mm_sym(mm_sym(Amat,Bp),Cp))
    TmHp = trace_sym(mm_sym(mm_sym(Amat,Cp),Bp))
    assert sp.expand(TpHp - sp.expand(w*Cminus*S*H**2)) == 0
    assert sp.expand(TmHp + sp.expand(w*Cplus*S*H**2)) == 0
    print("1. three explicit zero families: exact identities OK")

# ---------- 2. S3 transform table ----------
def check_transform_table():
    targets = {
        (0,1,2): ( 9, +1, [2,9,10,17], [2,15]),
        (0,2,1): ( 9, -1, [2,7,9,16], [2,15]),
        (1,0,2): ( 3, +1, [0,3,5,13], [0,12]),
        (1,2,0): ( 6, +1, [1,4,6,13], [1,14]),
        (2,0,1): ( 3, -1, [0,3,8,16], [0,12]),
        (2,1,0): ( 6, -1, [1,6,11,17], [1,14]),
    }
    for perm, (did, sg, pids, wids) in targets.items():
        t = act_perm(A, perm)
        D0t = D0_of(t)
        P1t = sp.expand(w_of(t)*D0_of(t)*G3_of(t)*H4_of(t))
        WHt = sp.expand(w_of(t)*H_of(t))
        assert sp.expand(D0t - sg*F[did]) == 0
        prodP = sp.Integer(1)
        for i in pids: prodP = sp.expand(prodP*F[i])
        prodW = sp.Integer(1)
        for i in wids: prodW = sp.expand(prodW*F[i])
        assert sp.expand(P1t - prodP) == 0
        assert sp.expand(WHt - prodW) == 0
    print("2. S3 transform table (D0, P1, WH in terms of F0..F17): OK")

# ---------- 3. exact covering certificates ----------
def sparse_helpers():
    def pmul(p,q,mod=None):
        r = defaultdict(int)
        for e1,c1 in p.items():
            for e2,c2 in q.items():
                e = tuple(e1[i]+e2[i] for i in range(6))
                r[e] += c1*c2
        if mod is None:
            return {e:v for e,v in r.items() if v}
        else:
            return {e:v%mod for e,v in r.items() if v%mod}
    def padd(p,q,mod=None):
        r = dict(p)
        for e,c in q.items():
            r[e] = r.get(e,0) + c
            if mod is not None: r[e] %= mod
            if r[e] == 0: del r[e]
        return r
    def pscale(p,c,mod=None):
        if mod is None:
            return {e:v*c for e,v in p.items() if v*c}
        else:
            return {e:(v*c)%mod for e,v in p.items() if (v*c)%mod}
    return pmul,padd,pscale

def to_sparse_sym_poly(expr):
    P = sp.Poly(sp.expand(expr), *A, domain=sp.ZZ)
    return {mon: int(c) for mon,c in P.terms()}

def check_certificates():
    pmul,padd,pscale = sparse_helpers()
    # convert F to sparse integer dicts
    Fs = [to_sparse_sym_poly(x) for x in F]
    # sparse polynomial from raw list helper
    def rawpoly(terms):
        d = defaultdict(int)
        for c, idxs in terms:
            ex=[0]*6
            for i in idxs: ex[i]+=1
            d[tuple(ex)] += c
        return {e:v for e,v in d.items() if v}
    # Use sympy conversions above (F already expanded); Fs from sympy is reliable.
    Qs = [pmul(pmul(Fs[0],Fs[5]),Fs[13]),
          pmul(pmul(Fs[0],Fs[8]),Fs[16]),
          pmul(Fs[0],Fs[12]),
          pmul(pmul(Fs[1],Fs[4]),Fs[13]),
          pmul(pmul(Fs[1],Fs[11]),Fs[17]),
          pmul(Fs[1],Fs[14]),
          pmul(pmul(Fs[2],Fs[7]),Fs[16]),
          pmul(pmul(Fs[2],Fs[10]),Fs[17]),
          pmul(Fs[2],Fs[15])]
    Ss = padd(padd(Fs[0],Fs[1]),Fs[2])
    Ds = pmul(pmul(Fs[3],Fs[6]),Fs[9])
    SD2 = pmul(pmul(Ss,Ds),pmul(Ss,Ds))
    lhs = pscale(SD2, 16)
    cert = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'cert_int.json')))
    rhs = {}
    for k in range(1,10):
        ck = {tuple(int(x) for x in ek.split(',')): int(c) for ek,c in cert[str(k)].items()}
        rhs = padd(rhs, pmul(ck, Qs[k-1]))
    assert lhs == rhs, "integer certificate identity failed"
    # mod 2 certificate
    def raw_gf2(s):
        if s.strip() in ('0',''): return {}
        d=defaultdict(int)
        for term in s.strip().split('+'):
            if term=='1': e=(0,)*6
            else:
                ex=[0]*6
                for fac in term.split('*'):
                    if '^' in fac:
                        v,expo=fac.split('^'); ex[int(v[1:])]=int(expo)
                    else: ex[int(fac[1:])]=1
                e=tuple(ex)
            d[e]^=1
        return {e:1 for e,v in d.items() if v}
    C2 = {
      1: raw_gf2("a2+a4"),
      2: raw_gf2("a1+a3"),
      3: raw_gf2("a0^2*a1+a0*a1^2+a0^2*a2+a0*a2^2+a0*a1*a3+a1*a2*a3+a1^2*a4+a0*a2*a4+a0*a1*a5+a0*a2*a5+a0*a3*a5+a1*a3*a5+a3^2*a5+a0*a4*a5+a2*a4*a5+a4^2*a5+a3*a5^2+a4*a5^2"),
      4: raw_gf2("a2+a4"),
      5: raw_gf2("a0+a5"),
      6: raw_gf2("a0^2*a1+a0*a1^2+a0^2*a2+a0*a1*a3+a0*a2*a3+a1*a2*a3+a2^2*a3+a2*a3^2+a1^2*a4+a1*a2*a4+a1*a3*a4+a2*a3*a4+a1*a4^2+a0*a1*a5+a0*a2*a5+a0*a3*a5+a1*a3*a5+a3^2*a5+a0*a4*a5+a3*a4*a5+a3*a5^2+a4*a5^2"),
      7: raw_gf2("a1+a3"),
      8: raw_gf2("a0+a5"),
      9: raw_gf2("a0^2*a1+a0*a1^2+a0^2*a2+a0*a1*a2+a0*a2^2+a1*a2*a3+a2^2*a3+a2*a3^2+a0*a1*a4+a1^2*a4+a0*a2*a4+a1*a2*a4+a1*a3*a4+a2*a3*a4+a1*a4^2+a0*a1*a5+a0*a2*a5+a0*a3*a5+a1*a3*a5+a2*a3*a5+a0*a4*a5+a2*a4*a5+a3*a4*a5+a4^2*a5+a3*a5^2+a4*a5^2"),
    }
    Fs2=[{e:v%2 for e,v in d.items() if v%2} for d in Fs]
    def mul2(a,b): return pmul(a,b,mod=2)
    Qs2=[mul2(mul2(Fs2[0],Fs2[5]),Fs2[13]),
         mul2(mul2(Fs2[0],Fs2[8]),Fs2[16]),
         mul2(Fs2[0],Fs2[12]),
         mul2(mul2(Fs2[1],Fs2[4]),Fs2[13]),
         mul2(mul2(Fs2[1],Fs2[11]),Fs2[17]),
         mul2(Fs2[1],Fs2[14]),
         mul2(mul2(Fs2[2],Fs2[7]),Fs2[16]),
         mul2(mul2(Fs2[2],Fs2[10]),Fs2[17]),
         mul2(Fs2[2],Fs2[15])]
    # direct S*D mod2:
    S2={e:v%2 for e,v in Ss.items() if v%2}
    D2={e:v%2 for e,v in Ds.items() if v%2}
    lhs2=pmul(S2,D2,mod=2)
    rhs2={}
    for k in range(1,10):
        rhs2=padd(rhs2,pmul(C2[k],Qs2[k-1],mod=2),mod=2)
    assert lhs2==rhs2, "mod 2 certificate identity failed"
    print("3. covering certificates: 16(S F3 F6 F9)^2 = sum C_k Q_k over Z and SD = sum C2_k Q_k mod 2: OK")

# ---------- 4. finite-field sanity check ----------
def finite_check(p):
    def inv(x): return pow(x%p, p-2, p)
    def mmf(X,Y):
        return ((X[0]*Y[0]+X[1]*Y[2])%p,(X[0]*Y[1]+X[1]*Y[3])%p,
                (X[2]*Y[0]+X[3]*Y[2])%p,(X[2]*Y[1]+X[3]*Y[3])%p)
    def evf(al,a,b,c):
        mats=[a,b,c]; out=[0,0,0,0]
        for coef,w in zip(al,WORDS):
            P=(1,0,0,1)
            for idx in w: P=mmf(P,mats[idx])
            for r in range(4): out[r]=(out[r]+coef*P[r])%p
        return tuple(out)
    def trf(M): return (M[0]+M[3])%p
    def trpair(a,b,c):
        return trf(mmf(mmf(a,b),c)), trf(mmf(mmf(a,c),b))
    def D0f(al):
        a0,a1,a2,a3,a4,a5=al
        return (a0*a2-a1*a4+a2*a3-a4*a5)%p
    def fam_P(al):
        a0,a1,a2,a3,a4,a5=al; S=sum(al)%p
        D0=D0f(al)
        d1=(a0+a2)%p; e1=a2*(a1+a4)%p; f1=a1%p
        d2=(a4+a5)%p; e2=-a4*(a2+a3)%p; f2=a3%p
        B0=(e1*f2-f1*e2)%p; Z=(f1*d2-d1*f2)%p; B3=(d1*e2-e1*d2)%p
        c1=(-S*B0*Z*D0)%p
        A0=(1,0,0,0)
        B0m=((B0*D0)%p,(a2*c1)%p,(-a4)%p,(B3*D0)%p)
        C0m=((Z*D0)%p,c1,1,0)
        return evf(al,A0,B0m,C0m)==(0,0,0,0) and trpair(A0,B0m,C0m)!=(0,0)
    def fam_D0(al):
        a0,a1,a2,a3,a4,a5=al
        if D0f(al)!=0: return False
        # nonzero kernel vector of [[a0+a3,a1+a5],[a4,a2]]
        if (a0+a3)%p==0 and a4%p==0:
            X,Y=1,0
        elif a4%p==0:
            X,Y=(-(a1+a5)*inv(a0+a3))%p,1
        else:
            X,Y=1,(-a4*inv(a2))%p if a2%p else (0,0)
            if a2%p==0:
                X,Y=1,0
        A0=(1,0,0,0); B0m=(0,X,Y,0); C0m=(0,1,1,0)
        return evf(al,A0,B0m,C0m)==(0,0,0,0) and trpair(A0,B0m,C0m)!=(0,0)
    def fam_H(al):
        a0,a1,a2,a3,a4,a5=al; S=sum(al)%p
        H=(a0*a2*a3+a1*a4*a5)%p; w=(a2+a4)%p
        if S==0 or H==0 or w==0: return False
        D0=D0f(al); c0=(-D0*inv(S))%p
        r1=(-(a0+a2)-(a1+a4)*a2*c0)%p
        r2=(-(a4+a5)+(a2+a3)*a4*c0)%p
        b3=((r1*(-a4*a5)-(a0*a2)*r2)*inv(-H))%p
        c3=((a1*r2-a3*r1)*inv(-H))%p
        A0=(1,0,0,0); B0m=(1,a2%p,(-a4)%p,b3); C0m=(c0,1,1,c3)
        return evf(al,A0,B0m,C0m)==(0,0,0,0) and trpair(A0,B0m,C0m)!=(0,0)
    count=0; bad=0
    for vals in itertools.product(range(p), repeat=5):
        a5=(1-sum(vals))%p
        al=tuple(vals)+(a5,)
        count+=1
        ok=False
        for perm in PERMS:
            t=tuple((act_perm(list(al),perm))[i]%p for i in range(6))
            if fam_D0(t) or fam_H(t) or fam_P(t):
                ok=True; break
        if not ok: bad+=1
    return count,bad

if __name__=='__main__':
    check_families()
    check_transform_table()
    check_certificates()
    args=sys.argv[1:]
    if '--no-fields' not in args:
        for p in [5,7]:
            cnt,bad=finite_check(p)
            assert bad==0
            print(f"4. finite-field sanity F_{p}: {cnt} S=1 coefficient lines, failures = {bad}")
    print("ALL EXACT CHECKS PASSED")
