import itertools, json, sys

P4=list(itertools.permutations(range(4)))
idx={p:i for i,p in enumerate(P4)}
def parity(p):
    return sum(1 for i in range(4) for j in range(i+1,4) if p[i]>p[j])%2
s4=[1 if parity(p)==0 else -1 for p in P4]

# field arithmetic: represent F_q elements as ints 0..q-1; for q=4 use GF(4) tables
class Fld:
    def __init__(self,q):
        self.q=q
        if q==4:
            mt = [[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]]
            self.mul = lambda a,b: mt[a][b]
            self.add = lambda a,b: a^b
            self.neg = lambda a:a
            self.inv = [0,1,3,2]
            self.reps = [0,1,2,3]
        else:
            p=q
            self.mul = lambda a,b:(a*b)%p
            self.add = lambda a,b:(a+b)%p
            self.neg = lambda a:(-a)%p
            self.inv = [0]+[pow(a,-1,p) for a in range(1,p)]
            self.reps = list(range(p))
    def smul(self,c,v): return [self.mul(c,x) for x in v]
    def vadd(self,a,b): return [self.add(x,y) for x,y in zip(a,b)]
    def vsub(self,a,b): return [self.add(x,self.neg(y)) for x,y in zip(a,b)]

def act_vec(v,kind,pi,F):
    out=[0]*24
    if kind=='rel':
        invpi=[0]*4
        for i,x in enumerate(pi): invpi[x]=i
        for j,tau in enumerate(P4):
            orig=tuple(invpi[tau[i]] for i in range(4))
            out[j]=v[idx[orig]]
    else:
        for j,tau in enumerate(P4):
            orig=tuple(reversed(tau))
            out[j]=v[idx[orig]]
    return out

# gauge: coordinate of word 3210 (index idx[(3,2,1,0)]) set to 0. s4 coefficient there = +1 (even parity)
GIDX=idx[(3,2,1,0)]
assert s4[GIDX]==1
def gauge(v,F):
    c=v[GIDX]
    if c==0: return list(v)
    s4c=[1 if x==1 else F.neg(1) for x in s4]
    return [F.add(x,F.neg(F.mul(c,s4c[i]))) for i,x in enumerate(v)]

def build_action(F):
    # action on V represented in 23 coords = gauge vectors with GIDX=0
    acts=[]
    for dorev in [False,True]:
        for pi in P4:
            M=[]
            for j in range(24):
                if j==GIDX: continue
                e=[0]*24; e[j]=1
                w=e
                if dorev:
                    w=act_vec(w,'rev',None,F)
                w=act_vec(w,'rel',pi,F)
                w=gauge(w,F)
                assert w[GIDX]==0
                M.append(w)
            acts.append(('rev' if dorev else 'rel',pi,M))
    assert len(acts)==48
    return acts

def mat_vec_cols(cols,v,F):
    res=[0]*24
    for j,c in enumerate(v):
        if c:
            col=cols[j]
            for i in range(24):
                if col[i]:
                    res[i]=F.add(res[i],F.mul(c,col[i]))
    return res

def nullity(M,q,F):
    # M list of rows over field elements as ints; return nullity
    A=[list(r) for r in M]
    nr=len(A); nc=len(A[0]) if nr else 0
    r=0
    for c in range(nc):
        piv=None
        for i in range(r,nr):
            if A[i][c]: piv=i;break
        if piv is None: continue
        A[r],A[piv]=A[piv],A[r]
        iv=F.inv[A[r][c]]
        A[r]=[F.mul(iv,x) for x in A[r]]
        for i in range(nr):
            if i!=r and A[i][c]:
                f=A[i][c]
                A[i]=[F.add(A[i][j],F.neg(F.mul(f,A[r][j]))) for j in range(nc)]
        r+=1
        if r==nr: break
    return nc-r, r

def restrict_W(M23,F):
    # M23 acts on 23 coords (excluding GIDX). Return matrix in basis of W={v in gauge: sum v=0}.
    # coords: use basis f_j = e_j - e_22? Wait 23 coords correspond indices sorted excluding GIDX. S=sum all 24 coeffs; s4 sum=0 so on gauge S=sum_{j!=GIDX} v_j (since member GIDX=0).
    coords=[j for j in range(24) if j!=GIDX]
    # M23 as 23x23 matrix rows? Build columns in full 24; Mmap(j)-> vector.
    def Mfull(v):
        w=mat_vec_cols(M23,v,F)
        return [w[j] for j in coords]
    # basis of W dim22: b_k = e_k - e_22 (k=0..21)
    B=[]
    for k in range(22):
        e=[0]*23; e[k]=1; e[22]=F.neg(1)
        B.append(e)
    # apply Mfull to B[k], express in coords: since output W (S preserved?), check sum=0
    b22=[0]*23; b22[22]=1
    # To express w in basis b0..b21: w = sum_{k<22} c_k (e_k-e_22): c_k=w[k]; then coeff e_22 should be -sum c_k = w[22]? Since sum w=0 yes.
    rows=[]
    # want matrix of map on W in basis B: columns images
    cols=[]
    for k in range(22):
        w=Mfull(B[k])
        # verify sum=0
        s=0
        for x in w: s=F.add(s,x)
        assert s==0
        cols.append(w[:22])
    # convert cols to rows matrix 22x22: row i has cols[k][i]
    Mrows=[[cols[k][i] for k in range(22)] for i in range(22)]
    return Mrows

def charpoly_nullity_eigenspaces(M,F):
    # M 22x22 rows over F; return dict lambda-> dim ker(M-lambda I) for lambda in F
    res={}
    n=len(M)
    for lam in F.reps:
        A=[[F.add(M[i][j], F.neg(lam) if i==j else 0) for j in range(n)] for i in range(n)]
        # lambda in field; for q=4 lam int represented 0..3 ok
        nul,rank=nullity(A,n,F)
        res[lam]=nul
    return res

def burnside(q):
    F=Fld(q)
    acts=build_action(F)
    # sanity: check S is preserved; already W built from quotient; maybe verify matrices invertible
    total=0
    fixes=[]
    for kind,pi,M in acts:
        Mw=restrict_W(M,F)
        eig=charpoly_nullity_eigenspaces(Mw,F)
        nz=[lam for lam in F.reps if lam!=0]
        fix=0
        for lam in nz:
            d=eig[lam]
            fix += (q**d - 1)//(q-1) if q==4 else ((q**d-1)//(q-1))
        # for q=4 division by q-1 integer works since q^d-1 divisible by 3
        fixes.append(fix)
        total+=fix
    assert total % 48 ==0, (q,total)
    # also count S=0 points
    pts=(q**22-1)//(q-1)
    orbits=total//48
    return pts,orbits,fixes


def burnside_full(q):
    F=Fld(q); acts=build_action(F)
    total=0
    for kind,pi,M in acts:
        # M columns are full24 vectors with GIDX=0 (and indices j!=GIDX; since GIDX=23, coords 0..22)
        rows=[[M[j][i] for j in range(23)] for i in range(23)]
        eig=charpoly_nullity_eigenspaces(rows,F)
        for lam in [l for l in F.reps if l!=0]:
            d=eig[lam]
            total += (q**d-1)//(q-1)
    assert total % 48 ==0
    return (q**23-1)//(q-1), total//48

if __name__=='__main__':
    out={}
    for q in [2,3,4,5,7]:
        pts,orb,fixes=burnside(q)
        fpts,forb=burnside_full(q)
        print('q=',q,'S=0 points=',pts,'orbits=',orb,'| full V points=',fpts,'orbits=',forb,'| S!=0 orbits=',forb-orb)
        out[str(q)]={'s0_points':pts,'s0_orbits':orb,'full_points':fpts,'full_orbits':forb,'sneq0_orbits':forb-orb,'fixes_s0':fixes}
    json.dump(out,open('s0_burnside_data.json','w'),indent=1)
    # explicit cross-check for q=2,3,4 full orbit counts vs P34/P32
    assert out['3']['full_orbits']==981225500
    assert out['4']['full_orbits']==488696076899
    assert out['2']['full_orbits']==178215  # V(F2), zero excluded
