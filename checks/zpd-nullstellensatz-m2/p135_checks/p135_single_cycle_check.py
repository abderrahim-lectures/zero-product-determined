#!/usr/bin/env python3
"""Exact symbolic check for the arbitrary-single-cycle joining gadget."""
from collections import defaultdict
from itertools import permutations

# Entries are integer polynomials in one gamma: {exponent: coefficient}.
def pmul(a,b):
    out=defaultdict(int)
    for x,c in a.items():
        for y,d in b.items():out[x+y]+=c*d
    return {x:c for x,c in out.items() if c}
def mmul(A,B):
    out=defaultdict(lambda:defaultdict(int))
    for (i,j),a in A.items():
        for (k,l),b in B.items():
            if j==k:
                for x,c in pmul(a,b).items():out[i,l][x]+=c
    return {ij:dict(p) for ij,p in out.items() if any(p.values())}
def E(i,j,gamma=False):return {(i,j):{1 if gamma else 0:1}}
def Aadd(*As):
    out=defaultdict(lambda:defaultdict(int))
    for A in As:
        for ij,p in A.items():
            for x,c in p.items():out[ij][x]+=c
    return {ij:dict(p) for ij,p in out.items() if any(p.values())}
def B(j,s=0):
    k=j//2
    return E(s+k,s+k) if j%2==0 else E(s+k,s+k+1)

def gadget(n,r):
    q=n//2
    X=[B(j) for j in range(n-2)]+[B(2*q-1)]
    X+=[Aadd(E(q,q),E(0,0,True))]
    if r:
        s=q+1
        X += [E(q,s)]+[B(j,s) for j in range(r-1)]
        T=q+(r+1)//2
    else:T=q
    return X,T

def rank(p):
    seen=[False]*len(p);c=0
    for i in range(len(p)):
        if not seen[i]:
            c+=1;j=i
            while not seen[j]:seen[j]=True;j=p[j]
    return len(p)-c
def inv(p):
    q=[0]*len(p)
    for i,j in enumerate(p):q[j]=i
    return q
def comp(a,b):return tuple(a[b[i]] for i in range(len(a)))

def check(n,r):
    X,T=gadget(n,r);m=n+r
    ident=tuple(range(m));full=(n-1,)+tuple(range(n-1))+tuple(range(n,m))
    expected={ident:0,full:1}
    if n>=3:
        lens=(0,n-1)+tuple(range(1,n-1))+tuple(range(n,m))
        expected[lens]=1
    actual={}
    one={(i,i):{0:1} for i in range(T+1)}
    for p in permutations(range(m)):
        M=one
        for i in p:M=mmul(M,X[i])
        if M:actual[p]=M
    assert set(actual)==set(expected),(n,r,'words',set(actual)^set(expected))
    for p,e in expected.items():assert actual[p]==E(0,T,e==1),(n,r,p,actual[p])
    ell=rank(full)
    for p in actual:
        if p not in (ident,full):
            assert rank(p)<ell and rank(comp(full,inv(p)))<ell
    assert T<=(m+1)//2
    # Smallest d with m < 2*d-3 satisfies T < d.
    d=next(d for d in range(2,30) if m<2*d-3)
    assert T<d,(n,r,T,d)
    return len(actual),T,d

def main():
    cases=words=0
    for m in range(2,9):
        for n in range(2,m+1):
            w,T,d=check(n,m-n);cases+=1;words+=w
            print(f'm={m} cycle_length={n} fixed={m-n} words={w} final_vertex={T} min_source_d={d}')
    print(f'SINGLE-CYCLE GADGET OK: {cases} cases through degree 8; {words} exact symbolic word certificates')
if __name__=='__main__':main()
