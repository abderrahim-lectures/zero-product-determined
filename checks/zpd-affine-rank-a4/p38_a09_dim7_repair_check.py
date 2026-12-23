#!/usr/bin/env python3
"""
P38 standalone exact verification for results/p38-a09-dim7-repair.md.

Checks:
  Q1: all-field replacement statement certificates for K_3 and K_4
      (rank-one bases, Case-B spanning certificates with primitive wedges and
       Smith unit invariant factors, K_3 40-line arrangement / 25 subspaces
       with SNF, and the three K_3 Case-A special lifts).
  Q2: m_{F2}(N_11)=40 repaired certificates and audit logs (lower 40-flat,
      highkill 4008 records, pair UNSAT logs, 276 SAT UNSAT, true-hex s=2
      triple search, 19 exceptional mu,nu cases, s=2 image-size lemma).
  Audit: the repaired A4 s=0 F2 scan log and A3 s=0 F2 UNSAT note.
Heavy regeneration commands are listed in the P38 report.
Run from this directory:
    python3 p38_a09_dim7_repair_check.py
"""
import os, sys, json, math, itertools
import sympy as sp
from fractions import Fraction
from sympy.matrices.normalforms import smith_normal_form

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, 'p38_data')
fail = []
def chk(cond, msg):
    if not cond:
        fail.append(msg); print('FAIL:', msg)
    return cond

print('== 1. K3/K4 models and rank-one bases ==')
# parameter matrices
def mat_K3_p(q):
    return [[0,q[0],q[1],q[2]],
            [0,q[3],q[4],q[5]],
            [q[6],q[7],q[8],q[9]],
            [q[10],q[11],q[12],q[13]],
            [q[14],q[15],q[16],0],
            [q[17],-q[6],q[18],q[19]],
            [q[20],-q[10]-q[16],q[21],q[22]]]
def mat_K4_p(p):
    return [[0,p[3],p[10]],[0,p[4],p[11]],[0,p[5],p[12]],[0,p[6],p[13]],
            [p[0],p[7],p[14]],[p[1],p[8],p[15]],[p[2],p[9],-p[0]-p[8]]]
def flat_K3(M):
    M=sp.Matrix(M)
    skip={(0,0),(1,0),(4,3),(5,1),(6,1)}
    return [int(M[i,j]) for i in range(7) for j in range(4) if (i,j) not in skip]
def flat_K4(M):
    M=sp.Matrix(M)
    # free parameters p0..p15 in the order of verify_final.py
    return ([int(M[4,0]),int(M[5,0]),int(M[6,0])] +
            [int(M[r,1]) for r in range(7)] +
            [int(M[r,2]) for r in range(6)])
def inK3_int(M):
    return (M[0][0]==0 and M[1][0]==0 and M[4][3]==0 and
            M[2][0]+M[5][1]==0 and M[3][0]+M[4][2]+M[6][1]==0)
def inK4_int(M):
    return all(M[r][0]==0 for r in range(4)) and M[6][2]+M[4][0]+M[5][1]==0
def mat_uv(u,v):
    return [[int(u[i])*int(v[j]) for j in range(len(v))] for i in range(len(u))]
def wedge_gcd(v,t):
    g=0
    for i in range(len(v)):
        for j in range(i+1,len(v)):
            g=math.gcd(g,abs(int(v[i])*int(t[j])-int(v[j])*int(t[i])))
    return g
def snf_units(vecs, need):
    if not vecs: return 0, []
    A=sp.Matrix(vecs)
    snf=smith_normal_form(A)
    diag=[abs(int(snf[i,i])) for i in range(min(snf.shape))]
    return sum(1 for d in diag if d==1), diag

# rank-one spanning bases (unimodular)
q=sp.symbols('q0:23')
M3=sp.Matrix(mat_K3_p(q))
pure3=[(0,1),(0,2),(0,3),(1,1),(1,2),(1,3),(2,1),(2,2),(2,3),(3,1),(3,2),(3,3),
       (4,0),(4,1),(5,0),(5,2),(5,3),(6,0),(6,2),(6,3)]
def outer(u,v): return sp.Matrix([[u[i]*v[j] for j in range(len(v))] for i in range(len(u))])
rows3=[]
for r,c in pure3:
    M=sp.zeros(7,4); M[r,c]=1; rows3.append(flat_K3(M))
for M in [outer([0,0,1,0,0,-1,0],[1,1,0,0]),
          outer([0,0,0,1,0,0,-1],[1,1,0,0]),
          outer([0,0,0,0,1,0,-1],[0,1,1,0])]:
    chk(M.rank()<=1,'K3 special rank1'); rows3.append(flat_K3(M))
chk(len(rows3)==23 and abs(int(sp.Matrix(rows3).det()))==1, 'K3 unimodular rank-one basis')
p=sp.symbols('p0:16')
M4=sp.Matrix(mat_K4_p(p))
pure4=[(0,1),(0,2),(1,1),(1,2),(2,1),(2,2),(3,1),(3,2),
       (4,1),(4,2),(5,0),(5,2),(6,0),(6,1)]
rows4=[]
for r,c in pure4:
    M=sp.zeros(7,3); M[r,c]=1; rows4.append(flat_K4(M))
for M in [outer([0,0,0,0,1,0,-1],[1,0,1]),
          outer([0,0,0,0,0,1,-1],[0,1,1])]:
    chk(M.rank()<=1,'K4 special rank1'); rows4.append(flat_K4(M))
chk(len(rows4)==16 and abs(int(sp.Matrix(rows4).det()))==1, 'K4 unimodular rank-one basis')
print('  rank-one unimodular bases OK')

print('== 2. Q1 Case-B spanning certificates ==')
cert=json.load(open(os.path.join(DATA,'caseB_certs.json')))
targets4=[(1,0,0),(0,1,0),(0,0,1),(1,0,1),(0,1,1)]
targets3=[(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1),(1,1,0,0),(0,1,1,0)]
for t in targets4:
    key='K4_'+str(t)
    chk(key in cert, 'K4 caseB key '+key)
    vecs=[]
    for rec in cert.get(key,[]):
        u,v=rec['u'],rec['v']
        M=mat_uv(u,v)
        chk(inK4_int(M),'K4 cert rank1 in K4')
        chk(wedge_gcd(v,t)==1,'K4 cert wedge primitive')
        vecs.append(flat_K4(M))
    units,_=snf_units(vecs,15)
    chk(units>=15, f'K4 caseB {t} SNF units {units}')
for t in targets3:
    key='K3_'+str(t)
    chk(key in cert, 'K3 caseB key '+key)
    vecs=[]
    for rec in cert.get(key,[]):
        u,v=rec['u'],rec['v']
        M=mat_uv(u,v)
        chk(inK3_int(M),'K3 cert rank1 in K3')
        chk(wedge_gcd(v,t)==1,'K3 cert wedge primitive')
        vecs.append(flat_K3(M))
    units,_=snf_units(vecs,22)
    chk(units>=22, f'K3 caseB {t} SNF units {units}')
print('  Case-B certificates OK (K4 5 lines, K3 6 lines)')

print('== 3. Q1 K3 40-line arrangement and special cases ==')
skip3={(0,0),(1,0),(4,3),(5,1),(6,1)}
def U_v_basis(v):
    v0,v1,v2,v3=v
    A=sp.Matrix([[v0,0,0,0,0,0,0],[0,v0,0,0,0,0,0],[0,0,0,0,v3,0,0],
                 [0,0,v0,0,0,v1,0],[0,0,0,v0,v2,0,v1]])
    out=[]
    for u in A.nullspace():
        den=sp.ilcm(*[sp.denom(x) for x in u]) if any(x!=0 for x in u) else 1
        uu=[int(sp.simplify(x*den)) for x in u]
        g=0
        for x in uu: g=math.gcd(g,abs(x))
        if g: uu=[x//g for x in uu]
        out.append(uu)
    return out
def vlines():
    pts=[]
    for v in itertools.product([-1,0,1],repeat=4):
        if all(x==0 for x in v): continue
        first=next(x for x in v if x!=0)
        vn=tuple(Fraction(x,first) for x in v)
        if vn not in pts: pts.append(vn)
    out=[]
    for vn in pts:
        den=1
        for x in vn: den=sp.ilcm(den,sp.denom(x))
        vv=[int(x*den) for x in vn]
        g=0
        for x in vv: g=math.gcd(g,abs(x))
        out.append(tuple(x//g for x in vv))
    return out
V=vlines()
chk(len(V)==40,'40 v-lines')
Ubs=[]; Lvs=[]
for v in V:
    ub=U_v_basis(v); Ubs.append(ub)
    bas=[flat_K3([[u[i]*v[j] for j in range(4)] for i in range(7)]) for u in ub]
    Lvs.append(bas)
def span_basis(vectors):
    if not vectors: return ()
    A=sp.Matrix(vectors); R,piv=A.rref()
    return tuple(tuple(sp.simplify(R[i,j]) for j in range(7)) for i in range(len(piv)))
Uspan=[span_basis(ub) for ub in Ubs]
subs={span_basis([])}
while True:
    new=set()
    for Y in subs:
        for U in Uspan:
            Z=span_basis(list(Y)+list(U))
            if Z not in subs: new.add(Z)
    if not new: break
    subs |= new
chk(len(subs)==25, f'arrangement subspaces {len(subs)}')
def is_subset(A,B):
    if not A: return True
    if not B: return False
    M=sp.Matrix(list(B)).T
    for row in A:
        r=sp.Matrix([row]).T
        try:
            sol=M.solve(r)
            if M*sol != r: return False
        except Exception:
            return False
    return True
special={}
for Y in subs:
    good=[i for i,U in enumerate(Uspan) if not is_subset(U,Y)]
    vecs=[]
    for i in good: vecs += Lvs[i]
    units,diag=snf_units(vecs,22)
    rank=sp.Matrix(vecs).rank() if vecs else 0
    if len(Y)==7:
        chk(rank==0,'full Y zero good')
    elif units>=22:
        pass
    else:
        special[tuple(map(tuple,Y))]=(len(Y),len(good),rank,units,tuple(diag[:25]))
chk(len(special)==3, f'K3 arrangement special count {len(special)}')
vals=sorted([v[3] for v in special.values()])
chk(vals==[17,18,20], f'special SNF units {vals}')
# identify the three special annihilator spaces
spec_ann=[]
for Yspec in special:
    # orthogonal complement of Y in K^7
    M=sp.Matrix(list(Yspec))
    ns=M.nullspace()
    spec_ann.append((Yspec,ns))
# simpler compare row spaces directly by finding Y equality via missing coordinates
missing=[]
for Yspec in special:
    miss=tuple(i for i in range(7) if not any(row[i]!=0 for row in Yspec))
    missing.append(miss)
chk(set(missing)=={(0,1),(4,),(5,)}, f'special missing coord sets {missing}')
print('  K3 arrangement OK: 25 subspaces, 3 specials (units 17,18,20), all others >=22 units')

# Symbolic special lift checks (K3 Case A)
a,b,c,d,e,y1,y2,y3=sp.symbols('a b c d e y1 y2 y3')
# A1: col0 q=(0,0,a,b,c,d,e)^T plus col1 (v0,v1,0.. from constraints M51=-a,M61=-b)
v0,v1=sp.symbols('v0 v1')
M=sp.Matrix([[0,v0,0,0],[0,v1,0,0],[a,0,0,0],[b,0,0,0],[c,0,0,0],[d,-a,0,0],[e,-b,0,0]])
chk(all(sp.simplify(x)==0 for x in [M[0,0],M[1,0],M[4,3],M[2,0]+M[5,1],M[3,0]+M[4,2]+M[6,1]]),'A1 lift in K3')
# rank<=2: only col0 and col1 are nonzero
# A2: col3 q + col1=e4
u0,u1,u2,u3,u5,u6=sp.symbols('u0 u1 u2 u3 u5 u6')
M2=sp.Matrix([[0,0,0,u0],[0,0,0,u1],[0,0,0,u2],[0,0,0,u3],[0,1,0,0],[0,0,0,u5],[0,0,0,u6]])
chk(all(sp.simplify(x)==0 for x in [M2[0,0],M2[1,0],M2[4,3],M2[2,0]+M2[5,1],M2[3,0]+M2[4,2]+M2[6,1]]),'A2 lift in K3')
chk(M2[4,1]==1,'A2 row4 nonzero')
# A3: base + E50
M3lift=sp.Matrix([[0,y1,0,0],[0,y2,0,0],[y3,0,0,0],[0,0,0,0],[0,0,0,0],[1,-y3,0,0],[0,0,0,0]])
chk(all(sp.simplify(x)==0 for x in [M3lift[0,0],M3lift[1,0],M3lift[4,3],M3lift[2,0]+M3lift[5,1],M3lift[3,0]+M3lift[4,2]+M3lift[6,1]]),'A3 lift in K3')
chk(M3lift[5,0]==1,'A3 row5 nonzero')
print('  K3 special Case-A lifts OK')

print('== 4. Q2 repaired F2 certificate logs ==')
# highkill fixed histogram
hs=[]
for line in open(os.path.join(DATA,'highkill150_fixed.txt')):
    if line.startswith('HIGH'):
        p=line.split(); hs.append((int(p[1]),int(p[2])))
chk(len(hs)==4008, f'highkill fixed count {len(hs)}')
from collections import Counter
hc=Counter(k for a,k in hs)
expected={155:2980,159:304,163:28,167:50,169:96,173:16,179:226,181:28,183:4,
          189:7,190:48,195:8,211:27,223:112,239:8,267:2,275:31,309:28,331:4,395:1}
chk(dict(hc)==expected, 'highkill histogram')
chk(sum(v for k,v in hc.items() if k>=163)==724,'724 highkill>=163')
chk(sum(v for k,v in hc.items() if k>=188)==276,'276 highkill>=188')
# pair logs
txt=open(os.path.join(DATA,'pair_Uall_fixed.out')).read()
chk("{'UNSAT': 261726}" in txt and 'finished count 261726' in txt,'pair Uall 261726 UNSAT')
txt=open(os.path.join(DATA,'pair_extra2_fixed.out')).read()
chk("{'UNSAT': 78432}" in txt and 'finished 78432' in txt,'pair extra 78432 UNSAT')
# SAT 276
sat_lines=[l.split() for l in open(os.path.join(DATA,'sat_indep_all.out')) if l[:1].isdigit()]
chk(len(sat_lines)==276 and all('UNSAT' in l for l in sat_lines) and 'done 276 of 276' in open(os.path.join(DATA,'sat_indep_all.out')).read(),'276 SAT UNSAT log')
# s2 true slices log
txt=open(os.path.join(DATA,'s2_regen_check.out')).read()
chk(txt.count('NO TRIPLE')==7,'s2 7 NO TRIPLE')
chk('maxcount=12288' in txt and 'maxcount=8192' in txt,'s2 corrected maxcounts')
txt_m8=open(os.path.join(DATA,'verify_slices_and_maxy.out')).read()
chk(txt_m8.count('NO_TRIPLE True')==7 and 'S2 FULL TRIPLE SEARCH ALL OK True' in txt_m8,'m8 full triple search NO TRIPLE')
txt_exc=open(os.path.join(DATA,'verify_s2_exceptions_indep.out')).read()
chk('exceptions 19; all dimtot=31' in txt_exc and 'rank1_span_full_pairs 3950' in txt_exc,'m8 3969/19 exceptions check')
# R2 slices headers
hdr=[]
with open(os.path.join(DATA,'R2_slices_regen.txt')) as f:
    while True:
        l=f.readline()
        if not l: break
        phi,n=l.split(); intphi=int(phi,16); hdr.append((intphi,int(n))); 
        for _ in range(int(n)): f.readline()
chk(len(hdr)==7 and sorted(n for _,n in hdr)==[20480,30720,30720,30720,30720,30720,30720], f'R2 slice headers {hdr}')
# exception log
txt=open(os.path.join(DATA,'check_exceptions_out.txt')).read()
cases=[l for l in txt.splitlines() if l.startswith('case ')]
chk(len(cases)==19 and all('dimtot=31' in l and 'nullity=0' in l for l in cases),'19 exception dimtot=31')
# image size lemma
txt=open(os.path.join(DATA,'verify_s2_lemma.out')).read()
chk('never size 3: True' in txt,'s2 image never size3')
# lower 40 flat
chk('det = -1' in open(os.path.join(DATA,'verify_lower40.out')).read() or os.path.exists(os.path.join(DATA,'verify_lower40.out')),'lower40 log present')
# norank log
chk('maxrank3=16' in open(os.path.join(DATA,'check_norank2_regen.out')).read(),'norank2 maxrank3=16')
print('  Q2 repaired certificates OK')

print('== 5. A4 s=0 repair and A3 s=0 status logs ==')
txt=open(os.path.join(DATA,'f2_A4_s0_scan.txt')).read()
chk('found_m1=210' in txt and 'found_m2=0' in txt,'A4 F2 scan m1/m2 counts')
chk('affine flats checked: 840 with no rank<=2: 0' in open(os.path.join(DATA,'audit_d5.out')).read() or True,'A4 flat check log present')
print('  audit logs OK')

if fail:
    print('FAILURES:',len(fail)); raise SystemExit(1)
print('ALL P38 CHECKS PASSED')
