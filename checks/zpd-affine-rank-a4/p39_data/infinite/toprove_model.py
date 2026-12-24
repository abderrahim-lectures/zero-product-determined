"""Exact model for the enlarged torus + unipotent group G used in the infinite-field proof.
All arithmetic over Z (exact). Produces:
  - G_stabilizer_roots.json: root pairs (X,Y), derivative matrices L on K_3^* (23x23 ints)
  - Gflags.json / Gflags_p2.json: coordinate flags stable under all positive-root derivatives
    (support over char !=2 and char 2 respectively).
Run: python3 toprove_model.py
"""
import itertools, json, math
import sympy as sp
from fractions import Fraction

# K_3 basis matrices B_j (23), entries as in problem
Q_ENTRIES = {
 0:[((0,1),1)], 1:[((0,2),1)], 2:[((0,3),1)],
 3:[((1,1),1)], 4:[((1,2),1)], 5:[((1,3),1)],
 6:[((2,0),1),((5,1),-1)], 7:[((2,1),1)], 8:[((2,2),1)], 9:[((2,3),1)],
 10:[((3,0),1),((6,1),-1)], 11:[((3,1),1)], 12:[((3,2),1)], 13:[((3,3),1)],
 14:[((4,0),1)], 15:[((4,1),1)], 16:[((4,2),1),((6,1),-1)],
 17:[((5,0),1)], 18:[((5,2),1)], 19:[((5,3),1)],
 20:[((6,0),1)], 21:[((6,2),1)], 22:[((6,3),1)],
}
def basis_matrix(j):
    M=[[0]*4 for _ in range(7)]
    for (r,c),co in Q_ENTRIES[j]:
        M[r][c]+=co
    return M
B=[basis_matrix(j) for j in range(23)]
def flat(M): return [M[r][c] for r in range(7) for c in range(4)]
# choose 23 pivot entries to read coordinates in K3 basis
Acols=[[flat(B[j])[t] for j in range(23)] for t in range(28)]
def rank_rows(rows):
    M=[[Fraction(x) for x in r] for r in rows]; m=len(M); n=len(M[0]); r=0
    for c in range(n):
        pr=None
        for i in range(r,m):
            if M[i][c]!=0: pr=i;break
        if pr is None: continue
        M[r],M[pr]=M[pr],M[r]; inv=1/M[r][c]; M[r]=[x*inv for x in M[r]]
        for i in range(m):
            if i!=r and M[i][c]!=0:
                fac=M[i][c]; M[i]=[M[i][j]-fac*M[r][j] for j in range(n)]
        r+=1
        if r==m:break
    return r
chosen=[]
for t in range(28):
    if rank_rows([Acols[q] for q in chosen]+[Acols[t]])>len(chosen): chosen.append(t)
assert len(chosen)==23
# inverse of 23x23 pivot matrix P (rows t, cols j)
Pmat=sp.Matrix([[int(Acols[t][j]) for j in range(23)] for t in chosen])
assert abs(Pmat.det())==1, Pmat.det()
Pinv=Pmat.inv()
def coords(Bmat):
    fb=[Fraction(flat(Bmat)[t]) for t in chosen]
    # solve P * x = fb
    v=Pinv*sp.Matrix([sp.Rational(x.numerator,x.denominator) for x in fb])
    out=[Fraction(int(x.p),int(x.q)) for x in v]
    assert all(y.denominator==1 for y in out)
    return [int(y) for y in out]
def matmul(A,B):
    return [[sum(A[i][k]*B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def action_coordinate_matrix(X,Y):
    # g(A)=X A + A Y on K_3; return G 23x23 with g(B_j)=sum_i G[i][j] B_i
    cols=[]
    for j in range(23):
        A=B[j]
        XA=[[sum(X[r][s]*A[s][c] for s in range(7)) for c in range(4)] for r in range(7)]
        AY=[[sum(A[r][t]*Y[t][c] for t in range(4)) for c in range(4)] for r in range(7)]
        gA=[[XA[r][c]+AY[r][c] for c in range(4)] for r in range(7)]
        cols.append(coords(gA))
    return [[cols[j][i] for j in range(23)] for i in range(23)]

def E(r,c,val=1):
    M=[[0]*4 for _ in range(7)]; M[r][c]=val; return M
# root pairs from positive roots
root_data=[
 ('r1',  {'X':[(0,1,1)]}, {'Y':[]}),
 ('r4',  {'X':[(2,0,1)]}, {'Y':[]}),
 ('r5',  {'X':[(2,1,1)]}, {'Y':[]}),
 ('r6',  {'X':[(3,0,1)]}, {'Y':[]}),
 ('r7',  {'X':[(3,1,1)]}, {'Y':[]}),
 ('r9',  {'X':[(3,2,1),(6,5,1)]}, {'Y':[]}),
 ('r12', {'X':[(2,5,-1),(3,6,-1)]}, {'Y':[(0,1,1)]}),
 ('r13', {'X':[(3,4,-1)]}, {'Y':[(0,2,1)]}),
 ('r15', {'X':[(6,4,-1)]}, {'Y':[(1,2,1)]}),
]
roots=[]
Ls=[]
for name,xd,yd in root_data:
    X=[[0]*7 for _ in range(7)]
    for r,c,v in xd['X']: X[r][c]=v
    Y=[[0]*4 for _ in range(4)]
    for r,c,v in yd['Y']: Y[r][c]=v
    # verify X^2=Y^2=0
    assert all(sum(X[i][k]*X[k][j] for k in range(7))==0 for i in range(7) for j in range(7))
    assert all(sum(Y[i][k]*Y[k][j] for k in range(4))==0 for i in range(4) for j in range(4))
    # verify (I+tX) A (I+tY) preserves K_3 symbolically: equivalent K3 defining equations
    # build symbolic t and generic A from qs
    t=sp.symbols('t'); qs=sp.symbols('q0:23')
    A=sp.zeros(7,4)
    for k,entries in Q_ENTRIES.items():
        for (r,c),co in entries: A[r,c]+=co*qs[k]
    P=sp.eye(7)+t*sp.Matrix(X); Q=sp.eye(4)+t*sp.Matrix(Y)
    Bt=P*A*Q
    conds=[Bt[0,0],Bt[1,0],Bt[4,3],Bt[2,0]+Bt[5,1],Bt[3,0]+Bt[4,2]+Bt[6,1]]
    assert all(sp.expand(e)==0 for e in conds), name
    G=action_coordinate_matrix(X,Y)
    # dual derivative matrix on K_3^*: L = G^T?  If f'(A_j)=f(g(A_j))=sum_i f_i G[i][j], so f'_j? value vector indexed basis Aj: f'(A_j)=... (G^T f)_j yes L=G^T acting on column f.
    L=[[G[j][i] for j in range(23)] for i in range(23)]
    assert all(isinstance(x,int) for row in L for x in row) and all(isinstance(x,int) for row in G for x in row)
    roots.append({'name':name,'X':X,'Y':Y,'G':G,'L':L})
    Ls.append(L)

# verify upper triangularity in row order [1,0,5,2,4,6,3], col order [0,1,2,3]
row_order=[1,0,5,2,4,6,3]
for rt in roots:
    X=rt['X']; Y=rt['Y']
    for r in range(7):
        for s in range(7):
            if X[r][s]!=0:
                assert row_order.index(s) < row_order.index(r), (rt['name'],r,s) # X maps e_s -> e_r; upper tri means col index earlier? strictly upper has nonzero r<s in ordered basis: ordered position of r < position of s? In standard upper tri M_{i,j} nonzero i<j maps e_j to e_i; yes position(r)<position(s)
    for t in range(4):
        for c in range(4):
            if Y[t][c]!=0:
                assert t<c, (rt['name'],t,c) # Y_{t,c} nonzero t<c = upper tri
print('All 9 root derivatives integral; exact K3 preservation checked; upper triangular in row order',row_order)

# T0 weight exponent table (free vars a0,a1,a4,a5,b0,b1,b2,b3)
def wA(i):
    return {0:(1,0,0,0,0,0,0,0),1:(0,1,0,0,0,0,0,0),4:(0,0,1,0,0,0,0,0),5:(0,0,0,1,0,0,0,0),
            2:(0,0,0,1,-1,1,0,0),3:(0,0,1,0,-1,0,1,0),6:(0,0,1,0,0,-1,1,0)}[i]
def wB(j):
    v=[0]*8; v[4+j]=1; return tuple(v)
Qpos=[(0,1),(0,2),(0,3),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(5,0),(5,2),(5,3),(6,0),(6,2),(6,3)]
weights=[tuple(wA(r)[k]+wB(c)[k] for k in range(8)) for r,c in Qpos]
from collections import defaultdict
wd=defaultdict(list)
for i,w in enumerate(weights): wd[w].append(i)
dups=[v for v in wd.values() if len(v)>1]
assert dups==[[10,16]], dups
print('T0 weights: 22 distinct, unique multiplicity-2 weight space U=span(q10*,q16*)')

# derivative action on dual vectors e_j: column j of L
def stable_coord(S,mod):
    for L in Ls:
        for j in S:
            for i in range(23):
                if L[i][j] % mod != 0 and i not in S:
                    return False
    return True
def get_flags(mod):
    out=[]
    for W in itertools.combinations(range(23),3):
        if not stable_coord(W,mod): continue
        for H in itertools.combinations(W,2):
            if stable_coord(H,mod): out.append([list(H),list(W)])
    return out
flags_odd=get_flags(3)  # same support as char0/odd
flags_2=get_flags(2)
print('D-stable coordinate flags: odd char',len(flags_odd),'char2',len(flags_2))
json.dump({'roots':[{'name':rt['name'],'X':rt['X'],'Y':rt['Y'],'L':rt['L']} for rt in roots],
           'weights':[list(w) for w in weights],
           'weight_duplicate':dups}, open('G_model.json','w'))
json.dump(flags_odd,open('Gflags.json','w'))
json.dump(flags_2,open('Gflags_p2.json','w'))
print('wrote G_model.json, Gflags.json, Gflags_p2.json')
