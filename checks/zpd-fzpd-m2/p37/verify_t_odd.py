#!/usr/bin/env python3
# Exact verification script for the odd-characteristic trace-zero plane proof.
# Everything is done over Z / Q / F_p with exact arithmetic (no floats).
import itertools, sympy as sp
from fractions import Fraction

print("== 1. Structural formula check over Q ==")
A,B,C,D=sp.symbols('A B C D')
# matrices over Q, entries vectors length4
I=[1,0,0,1]
def mul(X,Y):
    return [sp.expand(X[0]*Y[0]+X[1]*Y[2]), sp.expand(X[0]*Y[1]+X[1]*Y[3]),
            sp.expand(X[2]*Y[0]+X[3]*Y[2]), sp.expand(X[2]*Y[1]+X[3]*Y[3])]
def addv(X,Y): return [sp.expand(X[i]+Y[i]) for i in range(4)]
def scal(X,k): return [sp.expand(k*X[i]) for i in range(4)]
def trace(X): return sp.expand(X[0]+X[3])
WORDS=list(itertools.permutations(range(3)))
def fval(alpha,a,b,c):
    mats=[a,b,c]; out=[0,0,0,0]
    for si,sig in enumerate(WORDS):
        X=mats[sig[0]]
        for s in sig[1:]: X=mul(X,mats[s])
        out=addv(out,scal(X,alpha[si]))
    return out
alpha=[A,B,C,D,-A-D,-B-C]
# test formula on symbolic generic matrices
xs=sp.symbols('x0 x1 x2 x3'); ys=sp.symbols('y0 y1 y2 y3'); zs=sp.symbols('z0 z1 z2 z3')
x=list(xs); y=list(ys); z=list(zs)
a=[sp.symbols('a0 a1 a2 a3')]; b=[sp.symbols('b0 b1 b2 b3')]; c=[sp.symbols('c0 c1 c2 c3')]
a0=sp.Symbol('a0s'); # use trace decomposition directly symbolic? Test numeric rational points instead with symbolic params A..D
import random
rng=random.Random(1)
for _ in range(3):
    av=[sp.Integer(rng.randint(-3,3)) for _ in range(4)]
    bv=[sp.Integer(rng.randint(-3,3)) for _ in range(4)]
    cv=[sp.Integer(rng.randint(-3,3)) for _ in range(4)]
    fv=fval(alpha,av,bv,cv)
    # decompose
    a0=trace(av)/2; b0=trace(bv)/2; c0=trace(cv)/2
    xv=[sp.expand(av[i]-a0*I[i]) for i in range(4)]
    yv=[sp.expand(bv[i]-b0*I[i]) for i in range(4)]
    zv=[sp.expand(cv[i]-c0*I[i]) for i in range(4)]
    def g(u,v): return trace(mul(u,v))
    def br(u,v): return [sp.expand(mul(u,v)[i]-mul(v,u)[i]) for i in range(4)]
    c1=A-C+D; c2=-A+B+C; c3=-B-D
    l1=A+C+D; l2=A+B+C; l3=B-D
    res=[sp.Integer(0)]*4
    for vec,k in [(xv,c1*g(yv,zv)),(yv,c2*g(xv,zv)),(zv,c3*g(xv,yv)),
                  (br(yv,zv),a0*l1),(br(xv,zv),b0*l2),(br(xv,yv),c0*l3)]:
        res=addv(res,scal(vec,sp.expand(k)))
    assert [sp.expand(fv[i]-res[i]) for i in range(4)]==[0,0,0,0]
print("structural formula verified on symbolic parameters at exact test points: OK")
print("c1=A-C+D, c2=-A+B+C, c3=-B-D; l1=A+C+D, l2=A+B+C, l3=B-D; relations c1+c2+c3=0, l1-l2+l3=0")

print("== 2. Orthogonal-triple span certificate ==")
d=(2,2,-2)
def gint(x,y): return sum(d[i]*x[i]*y[i] for i in range(3))
A_br={(0,1):2,(1,0):-2,(1,2):-2,(2,1):2,(0,2):2,(2,0):-2}
def brint(x,y):
    res=[0,0,0]
    for i in range(3):
        for j in range(3):
            if i!=j:
                k=3-i-j
                res[k]+=A_br[(i,j)]*x[i]*y[j]
    return res
vecs=[v for v in itertools.product([-1,0,1],repeat=3) if any(v)]
trips_orth=[]
for x in vecs:
    for y in vecs:
        if gint(x,y): continue
        for z in vecs:
            if gint(x,z)==0 and gint(y,z)==0:
                trips_orth.append((x,y,z))
def select(rows,target):
    basis={}; sel=[]; pcols=[]
    for idx,row in enumerate(rows):
        v=[Fraction(z) for z in row]
        while True:
            piv=next((i for i,z in enumerate(v) if z),None)
            if piv is None: break
            if piv in basis:
                f=v[piv]; brw=basis[piv]
                v=[v[i]-f*brw[i] for i in range(len(row))]
            else:
                basis[piv]=[z/v[piv] for z in v]; sel.append(idx); pcols.append(piv); break
        if len(sel)==target: break
    return sel,pcols
def det_int(M):
    return sp.Integer(sp.Matrix(M).det())
rows=[[x[i]*y[j]*z[k] for i in range(3) for j in range(3) for k in range(3)] for x,y,z in trips_orth]
sel,pcols=select(rows,18)
M=[[rows[i][j] for j in pcols] for i in sel]
det=abs(int(det_int(M)))
fac=sp.factorint(det)
assert fac=={2:7}, fac
print("orthogonal triples:",len(trips_orth),"selected 18, 18x18 minor =",det,"= 2^7")

print("== 3. Q=0 spanning certificate ==")
tripsQ=[]
for x in vecs:
    for y in vecs:
        for z in vecs:
            if gint(x,x)*gint(y,z)-gint(x,y)*gint(x,z)!=0: continue
            bxz=brint(x,z); bxy=brint(x,y)
            mins=[bxz[i]*bxy[j]-bxz[j]*bxy[i] for i in range(3) for j in range(i+1,3)]
            if not any(mins): continue
            tripsQ.append((x,y,z,mins))
rowsQ=[[x[i]*y[j]*z[k] for i in range(3) for j in range(3) for k in range(3)] for x,y,z,_ in tripsQ]
order=sorted(range(len(tripsQ)), key=lambda idx: 0 if all(set(sp.factorint(abs(m)).keys())<={2} for m in tripsQ[idx][3] if m) else 1)
selQ,_=select([rowsQ[i] for i in order],27)
selQ=[order[i] for i in selQ]
M=[[rowsQ[i][j] for j in range(27)] for i in selQ]
det=abs(int(det_int(M)))
assert sp.factorint(det)=={2:14}, sp.factorint(det)
for idx in selQ:
    for m in tripsQ[idx][3]:
        if m: assert set(sp.factorint(abs(m)).keys())<={2}, (idx,m)
print("Q-triples: selected 27, 27x27 minor =",det,"= 2^14; all bracket 2x2 minors are +/- powers of 2")

print("== 4. Pattern-4 spanning certificate (bracket span z^perp) ==")
tripsB=[]
for x in vecs:
    for y in vecs:
        for z in vecs:
            byz=brint(y,z); bxz=brint(x,z)
            mins=[byz[i]*bxz[j]-byz[j]*bxz[i] for i in range(3) for j in range(i+1,3)]
            if not any(mins): continue
            tripsB.append((x,y,z,mins))
rowsB=[[x[i]*y[j]*z[k] for i in range(3) for j in range(3) for k in range(3)] for x,y,z,_ in tripsB]
order=sorted(range(len(tripsB)), key=lambda idx: 0 if all(set(sp.factorint(abs(m)).keys())<={2} for m in tripsB[idx][3] if m) else 1)
selB,_=select([rowsB[i] for i in order],27)
selB=[order[i] for i in selB]
M=[[rowsB[i][j] for j in range(27)] for i in selB]
det=abs(int(det_int(M)))
assert sp.factorint(det)=={2:6}, sp.factorint(det)
for idx in selB:
    for m in tripsB[idx][3]:
        if m: assert set(sp.factorint(abs(m)).keys())<={2}, (idx,m)
print("bracket-span triples: selected 27, 27x27 minor =",det,"= 2^6; all bracket 2x2 minors are +/- powers of 2")

print("== 5. F0 lemma 15x9 coefficient matrix minors ==")
# reconstruct the 15 equations as in F0_eqs.py
rlist=[[1,0,1],[1,0,-1],[0,1,1],[0,1,-1]]
pairs=[]
for r in rlist:
    for w in [[1,0,0],[0,1,0],[0,0,1],[1,1,0]]:
        if gint(r,w)==0 and gint(w,w)!=0 and w!=r: pairs.append((tuple(r),tuple(w)))
pairs=list(dict.fromkeys(pairs))
assert len(pairs)==4
U=sp.symbols('U0 U1 U2'); V=sp.symbols('V0 V1 V2'); W=sp.symbols('W0 W1 W2')
unknowns=list(U)+list(V)+list(W)
def psi_form(x,y,z):
    return sp.expand(gint(y,z)*sum(U[i]*x[i] for i in range(3)) + gint(x,z)*sum(V[i]*y[i] for i in range(3)) + gint(x,y)*sum(W[i]*z[i] for i in range(3)))
c1,c2,c3=sp.symbols('c1 c2 c3')
eqs=[]
for r,w in pairs:
    u=[r[i]+w[i] for i in range(3)]; v=list(w)
    def addv(x,k,y): return [x[i]+k*y[i] for i in range(3)]
    tro=[(u,v,[u[i]*c1+v[i]*c2 for i in range(3)]),
         (u,[u[i]*c1+v[i]*c3 for i in range(3)],v),
         ([u[i]*c2+v[i]*c3 for i in range(3)],u,v)]
    for x,y,z in tro:
        # verify F_c=0 mod c1+c2+c3=0
        F0=[c1*gint(y,z)*x[i]+c2*gint(x,z)*y[i]+c3*gint(x,y)*z[i] for i in range(3)]
        assert all(sp.expand(e.subs(c3,-c1-c2))==0 for e in F0)
        eqs.append(psi_form(x,y,z))
for i in range(3): eqs.append(U[i]+V[i]+W[i])
Mcoef=[[sp.expand(e).coeff(unk) for unk in unknowns] for e in eqs]
assert len(Mcoef)==15 and len(Mcoef[0])==9
def subdet(rcomb,ccomb):
    return sp.expand(sp.det(sp.Matrix([[Mcoef[i][j] for j in ccomb] for i in rcomb])))
m1=subdet((0,3,6,12,13,14),(0,1,2,3,4,5))
m2=subdet((0,3,6,12,13,14),(0,1,2,6,7,8))
assert sp.expand(m1-16*(c1+c2)**3)==0, m1
assert sp.expand(m2-16*c2**3)==0, m2
print("F0 lemma: rows (0,3,6,12,13,14) minors are",m1,"=16(c1+c2)^3 and",m2,"=16 c2^3; rank 6 whenever (c1,c2)!=(0,0)")
print("ALL EXACT CHECKS PASSED")
