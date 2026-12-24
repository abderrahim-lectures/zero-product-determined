import itertools, sys
from collections import Counter
# matrix entries of K3 as linear maps in q0..q22 over Fp
def coef_masks():
    C=[[[] for _ in range(4)] for _ in range(7)]
    def s(r,c,terms): C[r][c]=[(i,v) for i,v in terms]
    s(0,1,[(0,1)]); s(0,2,[(1,1)]); s(0,3,[(2,1)])
    s(1,1,[(3,1)]); s(1,2,[(4,1)]); s(1,3,[(5,1)])
    s(2,0,[(6,1)]); s(2,1,[(7,1)]); s(2,2,[(8,1)]); s(2,3,[(9,1)])
    s(3,0,[(10,1)]); s(3,1,[(11,1)]); s(3,2,[(12,1)]); s(3,3,[(13,1)])
    s(4,0,[(14,1)]); s(4,1,[(15,1)]); s(4,2,[(16,1)])
    s(5,0,[(17,1)]); s(5,1,[(6,-1)]); s(5,2,[(18,1)]); s(5,3,[(19,1)])
    s(6,0,[(20,1)]); s(6,1,[(10,-1),(16,-1)]); s(6,2,[(21,1)]); s(6,3,[(22,1)])
    return C
C=coef_masks()
def eqs_for_lambda(l,p):
    # A*l=0: 7 equations in q
    out=[]
    for r in range(7):
        row=[0]*23
        for c in range(4):
            lc=l[c]%p
            if lc:
                for i,v in C[r][c]: row[i]=(row[i]+lc*v)%p
        out.append(row)
    return out
def rref(rows,p):
    rows=[r[:] for r in rows]; m=len(rows); n=len(rows[0]); piv=[]; rr=0
    for c in range(n):
        pr=None
        for i in range(rr,m):
            if rows[i][c]%p: pr=i;break
        if pr is None: continue
        rows[rr],rows[pr]=rows[pr],rows[rr]
        inv=pow(rows[rr][c],-1,p); rows[rr]=[(x*inv)%p for x in rows[rr]]
        for i in range(m):
            if i!=rr and rows[i][c]%p:
                f=rows[i][c]; rows[i]=[(rows[i][j]-f*rows[rr][j])%p for j in range(n)]
        piv.append(c); rr+=1
        if rr==m: break
    return rows[:rr],piv
def nullspace(rows,p,n=23):
    rr,piv=rref(rows,p); pivset=set(piv)
    free=[c for c in range(n) if c not in pivset]
    bas=[]
    for fc in free:
        v=[0]*n; v[fc]=1
        for i,pc in enumerate(piv):
            v[pc]=(-rr[i][fc])%p
        bas.append(v)
    return bas
def planes(p,n=4):
    # brute force rref 2xn over Fp using first nonzero normalized; generate via rref pivots
    out=[]
    from itertools import product
    # canonical rref pairs: pivot columns i<j; entries in pivot row j cols >j, and row i cols >i excluding j
    for i in range(n):
      for j in range(i+1,n):
        # row0 pivot i; row1 pivot j; row0 may arbitrary in cols > i except j (zero at j since pivot col); row1 arbitrary >j
        free0=[c for c in range(i+1,n) if c!=j]
        free1=list(range(j+1,n))
        for vals0 in product(range(p),repeat=len(free0)):
          r0=[0]*n;r0[i]=1
          for c,x in zip(free0,vals0): r0[c]=x
          for vals1 in product(range(p),repeat=len(free1)):
            r1=[0]*n;r1[j]=1
            for c,x in zip(free1,vals1): r1[c]=x
            out.append((r0,r1))
    return out
for p in [2,3]:
  pls=planes(p)
  dims=[]; big=[]
  for L in pls:
    eqs=[]
    for l in L: eqs+=eqs_for_lambda(l,p)
    ns=nullspace(eqs,p)
    dims.append(len(ns))
    if len(ns)>=11: big.append((L,len(ns)))
  print('p',p,'num planes',len(pls),'dims',Counter(dims),'big',len(big))
  for L,d in sorted(big,key=lambda x:-x[1])[:20]: print(d,L)
