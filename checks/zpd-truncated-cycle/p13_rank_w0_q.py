#!/usr/bin/env python3
import random, sys, time, math
from fractions import Fraction
import numpy as np

P=1000000007

def build_prod(q):
 n=q*(q+1)
 prod=[[-1]*n for _ in range(n)]
 for i in range(q):
  for r in range(q+1):
   a=r*q+i
   for j in range(q):
    for s in range(q+1):
     b=s*q+j
     if j==(i+r)%q and r+s<=q: prod[a][b]=(r+s)*q+i
 return prod

def make_rows(x,q,prod):
 n=len(x)
 rows=[[0]*n for _ in range(2*n)]
 for a,xa in enumerate(x):
  if xa:
   for b in range(n):
    t=prod[a][b]
    if t>=0: rows[t][b]+=xa
    t2=prod[b][a]
    if t2>=0: rows[n+t2][b]+=xa
 return rows

def kernel_basis_Q(rows,n):
 A=[[Fraction(x) for x in row] for row in rows]
 m=len(A); r=0; piv=[]
 for c in range(n):
  sel=None
  for i in range(r,m):
   if A[i][c]: sel=i;break
  if sel is None: continue
  A[r],A[sel]=A[sel],A[r]
  inv=A[r][c]
  A[r]=[x/inv for x in A[r]]
  for i in range(m):
   if i!=r and A[i][c]:
    f=A[i][c]
    # only update from c onward
    A[i]=[A[i][j]-f*A[r][j] for j in range(n)]
  piv.append(c); r+=1
  if r==m: break
 free=[c for c in range(n) if c not in set(piv)]
 basis=[]
 for f in free:
  y=[Fraction(0)]*n; y[f]=Fraction(1)
  for idx,pc in enumerate(piv): y[pc]=-A[idx][f]
  basis.append(y)
 return basis

def clear_denoms(y):
 l=1
 for v in y: l=math.lcm(l,v.denominator)
 arr=[int(v*l) for v in y]
 g=0
 for a in arr: g=math.gcd(g,abs(a))
 if g>1: arr=[a//g for a in arr]
 return arr

def reduce_vec_insert(v, basis):
 # basis numpy array shape (n2,n2), has bool, pivot highest index
 # v np int64 mod P
 while True:
  nz=np.nonzero(v)[0]
  if len(nz)==0: return False
  p=int(nz[-1])
  if basis[p] is None:
   inv=pow(int(v[p]),P-2,P)
   if inv!=1: v=(v*inv)%P
   basis[p]=v.copy(); return True
  c=int(v[p]); bp=basis[p]
  # subtract c*bp; only keep >=0; use int64
  v=(v - bp*c)%P

def main(q, trials=2000, seed=1):
 n=q*(q+1); n2=n*n; prod=build_prod(q)
 # need rankT target compute from known formula? compute mod P quickly using T images in 2n dim
 imgs=[]
 for a in range(n):
  for b in range(n):
   v=np.zeros(2*n,dtype=np.int64)
   t=prod[a][b]
   if t>=0: v[t]=(v[t]+1)%P
   t=prod[b][a]
   if t>=0: v[n+t]=(v[n+t]+1)%P
   imgs.append(v)
 tb=[None]*(2*n); rankT=0
 for v in imgs:
  while True:
   nz=np.nonzero(v)[0]
   if len(nz)==0: break
   p=int(nz[-1])
   if tb[p] is None:
    inv=pow(int(v[p]),P-2,P); v=(v*inv)%P; tb[p]=v; rankT+=1; break
   v=(v-tb[p]*int(v[p]))%P
 target=n2-rankT-1
 print(f"q={q} n={n} modP rankT={rankT} kerT={n2-rankT} target={target}",flush=True)
 # W0 span basis mod P
 basis=[None]*n2; wrank=0; pairs=0; rng=random.Random(seed); t0=time.time()
 for tr in range(trials):
  # sparse random x entries +-1; vary support
  k=rng.randint(1,min(12,n))
  # sometimes force includes certain patterns
  supp=rng.sample(range(n),k)
  x=[0]*n
  for a in supp: x[a]=rng.choice([-1,1])
  kb=kernel_basis_Q(make_rows(x,q,prod),n)
  for yf in kb:
   yi=clear_denoms(yf)
   # tensor x ⊗ yi mod P
   v=np.zeros(n2,dtype=np.int64)
   for a,xa in enumerate(x):
    if xa:
     xm=xa%P
     for b,yb in enumerate(yi):
      if yb: v[a*n+b]=(v[a*n+b]+xm*(yb%P))%P
   pairs+=1
   if reduce_vec_insert(v,basis): wrank+=1
  if wrank>=target:
   print(f"REACHED target={target} rank={wrank} tr={tr} pairs={pairs} time={time.time()-t0:.2f}",flush=True)
   return
  if tr%50==0:
   print(f"tr={tr} pairs={pairs} rank={wrank} time={time.time()-t0:.2f}",flush=True)
 print(f"FINAL rank={wrank} target={target} pairs={pairs} time={time.time()-t0:.2f}")
if __name__=='__main__':
 q=int(sys.argv[1]); tr=int(sys.argv[2]) if len(sys.argv)>2 else 1000
 main(q,tr)
