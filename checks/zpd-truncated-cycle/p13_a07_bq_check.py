#!/usr/bin/env python3
"""Core exact checks for the B_q theorem (ZPD-A07), q=2..6.

Checks:
  * t_q in ker T and Phi_q(t_q)=1 over Z for q=2..8;
  * matrix encoding identities for random zero pairs over F_2,F_3,F_5;
  * exact rank of T_{B_q} over F_2,F_3,Q for q=2..6;
  * derived dim ker T and dim ker m = dim W_left = n^2-n.
"""
import random, sys
from itertools import product
import sympy as sp

def idx(q,i,r): return (r % (q+1))*q + (i % q)

def build_product(q):
    n=q*(q+1); prod=[[-1]*n for _ in range(n)]
    for i in range(q):
        for r in range(q+1):
            a=r*q+i
            for j in range(q):
                for s in range(q+1):
                    b=s*q+j
                    if j==(i+r)%q and r+s<=q:
                        prod[a][b]=(r+s)*q+i
    return prod

def mul_vec(q,prod,x,y,p):
    n=q*(q+1); out=[0]*n
    for a,xa in enumerate(x):
        if xa:
            for b,yb in enumerate(y):
                if yb:
                    t=prod[a][b]
                    if t>=0: out[t]=(out[t]+xa*yb)%p
    return out

def mat_mul(A,B,p):
    q=len(A); R=[[0]*q for _ in range(q)]
    for i in range(q):
        for k in range(q):
            if A[i][k]:
                aik=A[i][k]
                for j in range(q):
                    if B[k][j]: R[i][j]=(R[i][j]+aik*B[k][j])%p
    return R

def mat_zero(A,p): return all(v%p==0 for row in A for v in row)
def lower(A): return [[A[i][j] if i>=j else 0 for j in range(len(A))] for i in range(len(A))]
def add(A,B,p): return [[(A[i][j]+B[i][j])%p for j in range(len(A))] for i in range(len(A))]
def tr(A,p): return sum(A[i][i] for i in range(len(A)))%p

def to_CL(q,x,p=10**9+7):
    C=[[0]*q for _ in range(q)]; L=[[0]*q for _ in range(q)]
    for i in range(q):
        for j in range(i,q): C[i][j]=x[idx(q,i,j-i)]%p
        for j in range(i+1): L[i][j]=x[idx(q,i,q+j-i)]%p
    return C,L

def phi_q(q,x,y,p=10**9+7):
    v=0
    for i in range(q):
        for r in range(0,q-i):
            v=(v+x[idx(q,i,r)]*y[idx(q,(i+r)%q,q-r)])%p
    return v

def check_tq():
    for q in range(2,9):
        n=q*(q+1); prod=build_product(q)
        t=[[0]*n for _ in range(n)]
        for i in range(q):
            t[idx(q,i,0)][idx(q,i,q)] += 1
            t[idx(q,i,1)][idx(q,(i+1)%q,q-1)] -= 1
        for swapped in (False,True):
            out=[0]*n
            for a in range(n):
                for b in range(n):
                    c=t[a][b] if not swapped else t[b][a]
                    if not c: continue
                    ia,ra=a%q,a//q; ib,rb=b%q,b//q
                    if ib==(ia+ra)%q and ra+rb<=q:
                        out[idx(q,ia,ra+rb)] += c
            assert all(v==0 for v in out), (q,swapped,out)
        ph=0
        for a in range(n):
            ia,ra=a%q,a//q
            if ra>q-1-ia: continue
            ib=idx(q,(ia+ra)%q,q-ra)
            ph += t[a][ib]
        assert ph==1,(q,ph)
    print("t_q in ker T and Phi_q(t_q)=1 for q=2..8: OK")

def random_zero_pair(q,prod,p,rng):
    n=q*(q+1)
    for _ in range(200):
        x=[rng.randrange(p) for _ in range(n)]
        if not any(x): continue
        rows=[]
        for which in (0,1):
            for k in range(n):
                row=[0]*n
                for a in range(n):
                    if not x[a]: continue
                    for b in range(n):
                        t=prod[a][b] if which==0 else prod[b][a]
                        if t==k: row[b]=(row[b]+x[a])%p
                rows.append(row)
        M=[r[:] for r in rows]; r=0; piv=[]
        for c in range(n):
            sel=None
            for i in range(r,len(M)):
                if M[i][c]%p: sel=i;break
            if sel is None: continue
            M[r],M[sel]=M[sel],M[r]
            inv=pow(M[r][c],p-2,p)
            M[r]=[(v*inv)%p for v in M[r]]
            for i in range(len(M)):
                if i!=r and M[i][c]%p:
                    f=M[i][c]
                    M[i]=[(M[i][j]-f*M[r][j])%p for j in range(n)]
            piv.append((c,r)); r+=1
        free=[c for c in range(n) if c not in {pc for pc,_ in piv}]
        if not free: continue
        y=[0]*n
        for f in free:
            coef=rng.randrange(p)
            if not coef: continue
            v=[0]*n; v[f]=1
            for pc,row in piv: v[pc]=(-M[row][f])%p
            for b in range(n): y[b]=(y[b]+coef*v[b])%p
        if not any(y): continue
        return x,y
    raise RuntimeError("no zero pair found")

def check_matrix_encoding():
    for q in (2,3,4,5,6):
        prod=build_product(q)
        for p in (2,3,5):
            rng=random.Random(100*q+p)
            for _ in range(2):
                x,y=random_zero_pair(q,prod,p,rng)
                assert not any(mul_vec(q,prod,x,y,p))
                assert not any(mul_vec(q,prod,y,x,p))
                C,L=to_CL(q,x,p); D,M=to_CL(q,y,p)
                assert mat_zero(mat_mul(C,D,p),p)
                assert mat_zero(mat_mul(D,C,p),p)
                assert mat_zero(lower(add(mat_mul(C,M,p),mat_mul(L,D,p),p)),p)
                assert mat_zero(lower(add(mat_mul(D,L,p),mat_mul(M,C,p),p)),p)
                assert phi_q(q,x,y,p)==tr(mat_mul(M,C,p),p)==0
    print("matrix encoding identities and Phi=tr(MC) on random zero pairs: OK")

def rank_mod(rows,p):
    A=[[v%p for v in row] for row in rows]; m=len(A); ncol=len(A[0]); r=0
    for c in range(ncol):
        sel=None
        for i in range(r,m):
            if A[i][c]: sel=i;break
        if sel is None: continue
        A[r],A[sel]=A[sel],A[r]
        inv=pow(A[r][c],p-2,p)
        A[r]=[(v*inv)%p for v in A[r]]
        for i in range(r+1,m):
            if A[i][c]:
                f=A[i][c]
                A[i]=[(A[i][j]-f*A[r][j])%p for j in range(ncol)]
        r+=1
        if r==m: break
    return r

def T_rows(q):
    n=q*(q+1); prod=build_product(q)
    rows=[[0]*(n*n) for _ in range(2*n)]
    for a in range(n):
        for b in range(n):
            col=a*n+b
            t=prod[a][b]
            if t>=0: rows[t][col]+=1
            t=prod[b][a]
            if t>=0: rows[n+t][col]+=1
    return rows

def check_ranks():
    print("q  n   n^2   rankT  dimKerT  dimKer_m=dimW_left")
    for q in range(2,7):
        n=q*(q+1); rows=T_rows(q)
        r2=rank_mod(rows,2); r3=rank_mod(rows,3); rQ=sp.Matrix(rows).rank()
        assert r2==r3==rQ,(q,r2,r3,rQ)
        print(f"{q}  {n:<3} {n*n:<5} {rQ:<6} {n*n-rQ:<8} {n*n-n}")
    print("exact rank T over F2,F3,Q for q=2..6: OK")

if __name__=='__main__':
    check_tq()
    check_matrix_encoding()
    check_ranks()
    print("ALL CORE CHECKS PASSED")
