#!/usr/bin/env python3
"""Exact F2 SAT certificate for A3 s=0 using minisat.

No affine codimension-three subspace of K3 avoids rank<=2 matrices over F2.
For every 2-plane L<=F2^4 (35 of them), at least one of four functionals
f1, f1+f2, f1+f3, f1+f2+f3 vanishes on K_L={A in K3: A L=0}.
CNF solved by minisat -> UNSAT.
"""
import subprocess, sys, tempfile

N=23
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

planes=[]
for a in range(1,16):
    for b in range(a+1,16):
        c=a^b
        if c>b: planes.append((a,b))
assert len(planes)==35
KL_bases=[nullspace(mask_equation_for_Aw(a)+mask_equation_for_Aw(b)) for a,b in planes]
print("A3 over F2: 2-planes",len(planes),"dims K_L",sorted(set(len(x) for x in KL_bases)))

top=[0]; ids={}; clauses=[]
def newvar():
    top[0]+=1; return top[0]
def pid(key):
    if key not in ids:
        ids[key]=newvar()
    return ids[key]
class Pool:
    def id(self,k): return pid(k)
pool=Pool()
def add(cl): clauses.append(cl)
def xor_terms(vs):
    if len(vs)==1: return vs[0]
    cur=vs[0]
    for x in vs[1:]:
        t=newvar()
        add([-t,-cur,-x]); add([-t,cur,x]); add([t,-cur,x]); add([t,cur,-x])
        cur=t
    return cur
F=[[pool.id(('f',k,j)) for j in range(N)] for k in range(3)]
for comb in range(1,8):
    rep=[]
    for j in range(N):
        vs=[F[k][j] for k in range(3) if (comb>>k)&1]
        rep.append(xor_terms(vs) if len(vs)>1 else vs[0])
    add(rep)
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
        for p in par: add([-sel,-p])
    add(opts)
print("CNF vars",top[0],"clauses",len(clauses))
fd,path=tempfile.mkstemp(suffix='.cnf'); import os; os.close(fd)
with open(path,'w') as f:
    f.write("p cnf %d %d\n"%(top[0],len(clauses)))
    for c in clauses: f.write(" ".join(map(str,c))+" 0\n")
out=subprocess.run(['minisat',path,'/dev/null'],capture_output=True,text=True)
os.unlink(path)
print(out.stdout.strip().splitlines()[-1] if out.stdout.strip() else out.stderr)
assert 'UNSAT' in out.stdout
print('A3 s=0 over F2 result: UNSAT')
