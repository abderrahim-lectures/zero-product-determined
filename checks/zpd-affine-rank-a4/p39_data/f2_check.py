#!/usr/bin/env python3
"""Exact F2 SAT certificate for A3 s=0:
no 3 affine equations f1=1,f2=0,f3=0 on K3 (dim 23) avoid all rank<=2
matrices.  Equivalently, for every 2-plane L<=F2^4 (35 of them), at least
one of the four functionals f1, f1+f2, f1+f3, f1+f2+f3 vanishes on
K_L={A in K3: A L=0}.  CNF solved by cadical195 -> UNSAT."""
from pysat.formula import CNF, IDPool
from pysat.solvers import Solver

N=23
# ---------- K3 coordinate basis over F2 ----------
# Each basis vector is a 28-bit row-major 7x4 matrix.
basis=[]
skip={(0,0),(1,0),(4,3),(5,1),(6,1)}
for r in range(7):
    for c in range(4):
        if (r,c) in skip: continue
        bits=[0]*28
        def tog(i,j): bits[i*4+j]^=1
        tog(r,c)
        if (r,c)==(2,0): tog(5,1)
        if (r,c)==(3,0): tog(6,1)
        if (r,c)==(4,2): tog(6,1)
        basis.append(bits)
assert len(basis)==23

def mask_equation_for_Aw(w):
    rows=[]
    for r in range(7):
        m=0
        for k,b in enumerate(basis):
            v=0
            for j in range(4):
                if (w>>j)&1: v^=b[4*r+j]
            if v: m |= 1<<k
        if m: rows.append(m)
    return rows

def nullspace(rows,n=N):
    piv={}
    for m in rows:
        x=m
        while x:
            p=x.bit_length()-1
            if p in piv: x^=piv[p]
            else: piv[p]=x; break
    free=[c for c in range(n) if c not in piv]
    out=[]
    for fc in free:
        v=1<<fc
        for p,row in piv.items():
            if (row>>fc)&1: v|=1<<p
        out.append(v)
    return out

# all 2-planes in F2^4: sorted triples a<b<c with a^b^c=0
planes=[]
for a in range(1,16):
    for b in range(a+1,16):
        c=a^b
        if c>b: planes.append((a,b))
assert len(planes)==35
KL_bases=[nullspace(mask_equation_for_Aw(a)+mask_equation_for_Aw(b)) for a,b in planes]
print("A3 over F2: 2-planes",len(planes),"dims K_L",sorted(set(len(x) for x in KL_bases)))

# ---------- CNF ----------
pool=IDPool(); cnf=CNF(); aux=[0]
def newvar(): aux[0]+=1; return pool.id(('aux',aux[0]))
def xor_terms(vs):
    if len(vs)==1: return vs[0]
    cur=vs[0]
    for x in vs[1:]:
        t=newvar()
        cnf.append([-t,-cur,-x]); cnf.append([-t,cur,x]); cnf.append([t,-cur,x]); cnf.append([t,cur,-x])
        cur=t
    return cur
F=[[pool.id(('f',k,j)) for j in range(N)] for k in range(3)]
# independence of f1,f2,f3
for comb in range(1,8):
    rep=[]
    for j in range(N):
        vs=[F[k][j] for k in range(3) if (comb>>k)&1]
        rep.append(xor_terms(vs) if len(vs)>1 else vs[0])
    cnf.append(rep)
# avoidance of (1,0,0): for every L, some w in f1+span(f2,f3) vanishes on K_L
for li,bas in enumerate(KL_bases):
    opts=[]
    for comb in [(1,0,0),(1,1,0),(1,0,1),(1,1,1)]:
        wvars=[]
        for j in range(N):
            vs=[F[k][j] for k in range(3) if comb[k]]
            wvars.append(xor_terms(vs) if len(vs)>1 else vs[0])
        par=[]
        for bv in bas:
            lits=[wvars[j] for j in range(N) if (bv>>j)&1]
            if lits: par.append(xor_terms(lits))
        sel=pool.id(('sel',li,comb)); opts.append(sel)
        for p in par: cnf.append([-sel,-p])
    cnf.append(opts)
print("CNF vars",pool.top,"clauses",len(cnf.clauses))
with Solver(name='cadical195', bootstrap_with=cnf) as sol:
    res=sol.solve()
print("A3 s=0 over F2 result:", "SAT" if res else "UNSAT")
assert not res
