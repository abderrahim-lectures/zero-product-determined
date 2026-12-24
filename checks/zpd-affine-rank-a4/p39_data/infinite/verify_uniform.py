# Independent exact Python verification of uniform_coordflag_cert.json
import json, itertools, math
import sympy as sp
from sympy.matrices.normalforms import smith_normal_form
from sympy.polys.domains import ZZ

C=json.load(open('uniform_coordflag_cert.json'))
planes=C['planes']; flags=C['flags']
for P in planes:
    E=sp.Matrix(P['equations'])
    S=smith_normal_form(E,domain=ZZ)
    inv=[abs(S[i,i]) for i in range(min(S.rows,S.cols)) if S[i,i]!=0]
    assert all(x==1 for x in inv), (P['ci'],inv)
    assert len(inv)==P['rank_eq']
    B=sp.Matrix(P['basis'])
    # check B rows in kernel
    assert E*B.T==sp.zeros(E.rows,B.rows)
    # primitivity: smith normal form of B (dim x 23) has all invariant factors 1
    SB=smith_normal_form(B,domain=ZZ)
    invB=[abs(SB[i,i]) for i in range(min(SB.rows,SB.cols)) if SB[i,i]!=0]
    assert len(invB)==B.rows and all(x==1 for x in invB), (P['ci'],invB)
    # check rank over Q equals dim and nullity = dim -> basis spans kernel over Q
    assert E.rank()==P['rank_eq'] and E.rank()+B.rows==23 and B.rank()==B.rows
print('plane certificates verified (SNF unit invariants, bases primitive):',len(planes))
# helper rank over Q and gcd minors
def rank_Q(cols):
    M=sp.Matrix([[sp.Integer(x) for x in col] for col in cols]).T
    return M.rank()
def all_r_minors_zero(cols,r):
    n=len(cols); d=len(cols[0])
    if r>n: return True
    for rs in itertools.combinations(range(d),r):
        for cs in itertools.combinations(range(n),r):
            M=sp.Matrix([[cols[j][rr] for j in cs] for rr in rs])
            if M.det()!=0: return False
    return True
def gcd_r_minors(cols,r):
    n=len(cols); d=len(cols[0]); g=0
    for rs in itertools.combinations(range(d),r):
        for cs in itertools.combinations(range(n),r):
            det=int(sp.Matrix([[cols[j][rr] for j in cs] for rr in rs]).det())
            if det: g=math.gcd(g,abs(det))
            if g==1: return 1
    return g
for key,rec in flags.items():
    ci=rec['ci']; H=rec['H']; W=rec['W']; rW=rec['rW']
    B=planes[ci]['basis']
    colsH=[[B[r][j] for r in range(len(B))] for j in H]
    colsW=[[B[r][j] for r in range(len(B))] for j in W]
    assert rank_Q(colsH)<rW<=rank_Q(colsW)
    assert all_r_minors_zero(colsH,rW)
    assert gcd_r_minors(colsW,rW)==1
print('all',len(flags),'coordinate-flag certificates verified: H has all rW minors 0; gcd of W rW-minors =1')
# Check coverage of flag types: union from Gflags lists
f0=[tuple(map(tuple,x)) for x in json.load(open('Gflags.json'))]
f2=[tuple(map(tuple,x)) for x in json.load(open('Gflags_p2.json'))]
allf=sorted(set(f0+f2))
keys=set()
for H,W in allf: keys.add(f'{H[0]},{H[1]}|{W[0]},{W[1]},{W[2]}')
assert keys==set(flags.keys())
print('flag list matches G-stability lists union:',len(keys))
