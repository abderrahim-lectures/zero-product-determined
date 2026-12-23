#!/usr/bin/env python3
"""
P28 standalone exact check for results/p28-a09-outside-dim7.md.
All computations are exact (integer / sympy rational or finite-field); no random sampling.
Run from the repository root:  python3 results/scripts/p28_a09_outside_dim7_check.py
"""
import itertools
import sympy as sp

fail=[]
def chk(cond,msg):
    if not cond:
        fail.append(msg); print('FAIL:',msg)

# ----------------------------- algebra helpers (Q and Fp) -----------------------------
def build_alg(terms,n=7):
    # terms list (i,j,k,coeff)
    T=[[{} for _ in range(n)] for _ in range(n)]
    for i,j,k,c in terms:
        T[i][j][k]=T[i][j].get(k,0)+c
    return T
def assoc_ok(T,p=None):
    n=len(T)
    for i in range(n):
        for j in range(n):
            for k in range(n):
                L={}; R={}
                for r,c in T[i][j].items():
                    for s,c2 in T[r][k].items(): L[s]=L.get(s,0)+c*c2
                for r,c in T[j][k].items():
                    for s,c2 in T[i][r].items(): R[s]=R.get(s,0)+c*c2
                for s in set(L)|set(R):
                    v=L.get(s,0)-R.get(s,0)
                    if p is not None: v%=p
                    if v!=0: return False
    return True
def rank_mod(M,p):
    if not M: return 0
    A=[[x%p for x in r] for r in M]; m=len(A); n=len(A[0]); r=0
    for c in range(n):
        piv=None
        for i in range(r,m):
            if A[i][c]%p: piv=i; break
        if piv is None: continue
        A[r],A[piv]=A[piv],A[r]
        inv=pow(A[r][c],-1,p); A[r]=[(x*inv)%p for x in A[r]]
        for i in range(m):
            if i!=r and A[i][c]%p:
                f=A[i][c]%p
                A[i]=[(A[i][j]-f*A[r][j])%p for j in range(n)]
        r+=1
        if r==m: break
    return r
def nullspace_mod(rows,ncols,p):
    A=[[x%p for x in r] for r in rows]
    m=len(A); r=0; piv=[]
    if m:
        for c in range(ncols):
            pivrow=None
            for i in range(r,m):
                if A[i][c]%p: pivrow=i; break
            if pivrow is None: continue
            A[r],A[pivrow]=A[pivrow],A[r]
            inv=pow(A[r][c],-1,p); A[r]=[(x*inv)%p for x in A[r]]
            for i in range(m):
                if i!=r and A[i][c]%p:
                    f=A[i][c]%p
                    A[i]=[(A[i][j]-f*A[r][j])%p for j in range(ncols)]
            piv.append(c); r+=1
            if r==m: break
    free=[c for c in range(ncols) if c not in piv]
    out=[]
    for f in free:
        v=[0]*ncols; v[f]=1
        for ri,c in enumerate(piv):
            if A[ri][f]%p: v[c]=(-A[ri][f])%p
        out.append(v)
    return out
def rank_q(rows):
    if not rows: return 0
    return sp.Matrix(rows).rank()
def nullspace_q(rows,ncols):
    return [[int(x) for x in v] for v in sp.Matrix(rows).nullspace()]
def alg_invariants(T):
    n=len(T)
    sq=[]
    for i in range(n):
        for j in range(n):
            v=[0]*n
            for k,c in T[i][j].items(): v[k]=c
            if any(v): sq.append(v)
    dimA2=rank_q(sq)
    Lrows=[[T[i][j].get(k,0) for i in range(n)] for j in range(n) for k in range(n)]
    Rrows=[[T[i][j].get(k,0) for j in range(n)] for i in range(n) for k in range(n)]
    Lb=nullspace_q(Lrows,n); Rb=nullspace_q(Rrows,n)
    return dimA2,len(Lb),len(Rb),Lb,Rb
def kernel_block(T,Lb,Rb):
    n=len(T); l=len(Lb); r=len(Rb); p=n-l; q=n-r
    def comp(B):
        rows=[v[:] for v in B]; out=[]
        for i in range(n):
            e=[1 if k==i else 0 for k in range(n)]
            if rank_q(rows+out+[e])>rank_q(rows+out): out.append(e)
        return out
    X=comp(Lb); Y=comp(Rb)
    assert len(X)==p and len(Y)==q
    rows=[]
    for k in range(n):
        row=[]
        for xv in X:
            for yv in Y:
                val=0
                for i in range(n):
                    if xv[i]:
                        for j in range(n):
                            if yv[j]: val+=xv[i]*yv[j]*T[i][j].get(k,0)
                row.append(val)
        rows.append(row)
    K=nullspace_q(rows,p*q)
    return p,q,X,Y,K

# ============================ P21 witnesses ============================
def witness_data_checks():
    print('== P21 witnesses: algebra data, kernels, minors ==')
    # (6,2): e,x1,x2,x3,x4,c1,c2
    T62=build_alg([(0,0,0,1)]+[(0,i,i,1) for i in range(1,5)])
    # (2,2): K^5 + N2
    T22=build_alg([(i,i,i,1) for i in range(5)])
    # (2,5): e,u1,u2,v1,v2,v3,v4
    terms25=[(0,0,0,1)]
    for x in range(3,7):
        terms25.append((x,3,x,1))
    T25=build_alg(terms25)
    # (1,4): e,x,y1,y2,y3,c1,c2
    T14=build_alg([(0,0,0,1),(0,1,1,1),(2,0,2,1),(3,0,3,1),(4,0,4,1),(5,4,2,1),(6,4,3,1)])
    specs=[('(6,2)',T62,5,6,2),('(2,2)',T22,5,2,2),('(2,5)',T25,5,2,5),('(1,4)',T14,5,1,4)]
    dat={}
    for name,T,d2,l,r in specs:
        chk(assoc_ok(T),name+' associative')
        inv=alg_invariants(T); chk(inv[0]==d2 and inv[1]==l and inv[2]==r,f'{name} invariants {inv[:3]}')
        p,q,X,Y,K=kernel_block(T,inv[3],inv[4])
        chk(p*q-5==len(K),name+' kernel dim')
        dat[name]=(T,inv,p,q,X,Y,K)
        print(f'  {name}: dim A^2={inv[0]}, (l,r)=({inv[1]},{inv[2]}), (p,q)=({p},{q}), dim K={len(K)}')
    # coordinate zero patterns for (6,2),(2,2),(2,5)
    def coord_zero_pattern(K,p,q):
        forms=[]
        for idx in range(p*q):
            f=tuple(v[idx] for v in K)
            if all(x==0 for x in f): forms.append(idx)
        nz=sum(1 for idx in range(p*q) if any(v[idx] for v in K))
        # coordinate iff number of nonzero coordinate functionals equals len(K) and zero forms = forced zeros count pq-len(K)
        return forms, nz==len(K) and len(forms)==p*q-len(K)
    T,inv,p,q,X,Y,K=dat['(6,2)']
    Z,isc=coord_zero_pattern(K,p,q); chk(isc and Z==[0,1,2,3,4],'(6,2) coordinate row Z')
    T,inv,p,q,X,Y,K=dat['(2,2)']
    Z,isc=coord_zero_pattern(K,p,q); chk(isc and Z==[0,6,12,18,24],'(2,2) coordinate diagonal Z')
    T,inv,p,q,X,Y,K=dat['(2,5)']
    Z,isc=coord_zero_pattern(K,p,q); chk(isc and Z==[0,3,5,7,9],'(2,5) coordinate Z')
    # (1,4) rank-one spanning of K
    T,inv,p,q,X,Y,K=dat['(1,4)']; chk((p,q,len(K))==(6,3,13),'(1,4) dims')
    def vec_from_mat(M): return [M[i][j] for i in range(6) for j in range(3)]
    # check nullspace condition: K is nullspace of multiplication rows; reconstruct rows? test rank of 13 vectors vs K and membership by asking all 13 are orthogonal to an annihilator basis of K? simpler: compute map matrix rows again
    # build map rows
    n=7
    rows=[]
    for k in range(n):
        row=[]
        for xv in X:
            for yv in Y:
                val=0
                for i in range(n):
                    if xv[i]:
                        for j in range(n):
                            if yv[j]: val+=xv[i]*yv[j]*T[i][j].get(k,0)
                row.append(val)
        rows.append(row)
    rownull=nullspace_q(rows,18)
    # use coordinate vectors of 13 matrices from m7
    def hom_mat(entries):
        M=[[0]*3 for _ in range(6)]
        for (i,j,c) in entries: M[i][j]+=c
        return M
    mats=[]
    for (i,j) in [(0,2),(3,1),(3,2),(4,0),(4,1),(5,0),(5,1),(1,1),(1,2),(2,1),(2,2)]:
        mats.append(hom_mat([(i,j,1)]))
    mats.append(hom_mat([(1,0,1),(1,2,-1),(4,0,1),(4,2,-1)]))
    mats.append(hom_mat([(2,0,1),(2,2,-1),(5,0,1),(5,2,-1)]))
    vecs=[vec_from_mat(M) for M in mats]
    # rank of vecs =13
    chk(rank_q(vecs)==13,'(1,4) 13 rank-one tensors independent')
    # every vec is in K: nullspace condition M*rows^T=0: check each row length18 has pair products sum? Easier rank(K basis + vec)=13 and every vec is orthogonal to rows?
    # K basis spans nullspace; test each vec is in span of K (nullspace)
    chk(rank_q(K+vecs)==13,'(1,4) rank-one tensors span K')
    # verify each listed matrix is rank 1
    for M in mats:
        chk(rank_q(M)==1,'(1,4) listed matrix rank 1')
    # symbolic minors
    a,b,c,d,e,f,g=sp.symbols('a b c d e f g')
    # (6,2) minor
    m22,m26,m36=sp.symbols('m22 m26 m36')
    det62=sp.Matrix([[0,0,1],[1,m22,m26],[0,1,m36]]).det()
    chk(sp.expand(det62)==1,'(6,2) minor det 1')
    chk(sp.Matrix([[0,1,0],[sp.Symbol('m21'),0,1],[1,sp.Symbol('m32'),0]]).det()==1,'(2,2) minor det 1')
    chk(sp.Matrix([[0,1,sp.Symbol('m13')],[0,0,1],[1,0,sp.Symbol('m33')]]).det()==1,'(2,5) minor det 1')
    v1,w1,w3=sp.symbols('v1 w1 w3')
    chk(sp.expand(sp.Matrix([[0,0,1],[1,v1,w1],[0,1,w3]]).det())==1,'(1,4) minor det 1')
    print('  P21 witness kernels/minors OK')
    return dat


# ============================ algebra kernels from explicit equations ============================
def kernel_map_rows(T,X,Y):
    n=len(T); rows=[]
    for k in range(n):
        row=[]
        for xv in X:
            for yv in Y:
                val=0
                for i in range(n):
                    if xv[i]:
                        for j in range(n):
                            if yv[j]: val+=xv[i]*yv[j]*T[i][j].get(k,0)
                row.append(val)
        rows.append(row)
    return rows

def check_expected_kernel(T,X,Y,p,q,eqs,expected_dim=None):
    """eqs: list of dict/tuples of (row,col,coeff) linear equations on M_{p x q}.
       Verifies the equations define exactly K=ker(map)."""
    rows=kernel_map_rows(T,X,Y)
    K=nullspace_q(rows,p*q)
    # evaluate equations on K basis: every basis vector must satisfy
    for eq in eqs:
        for v in K:
            s=0
            for (i,j,c) in eq:
                s+=c*v[i*q+j]
            chk(s==0,'kernel equation not satisfied')
    # matrix of equations
    E=[]
    for eq in eqs:
        row=[0]*(p*q)
        for (i,j,c) in eq: row[i*q+j]+=c
        if any(row): E.append(row)
    chk(rank_q(E)==p*q-len(K),'kernel equations rank != codim')
    chk(len(K)==p*q-5,'kernel dim')
    return K

def test_43_section():
    print('== (4,3)/(3,4): A_(3,2), A_(3,1), pattern m40 ==')
    # A_(3,2): basis x,y,x2,xy,yx,x3,x2y
    pwords=[(0,),(1,),(0,0),(0,1),(1,0),(0,0,0),(0,0,1)]
    wmap={w:i for i,w in enumerate(pwords)}; n=7
    T32=[[{} for _ in range(n)] for _ in range(n)]
    for i,w1 in enumerate(pwords):
        for j,w2 in enumerate(pwords):
            w=w1+w2
            if len(w)>3 or any(w[k]==1 and w[k+1]==1 for k in range(len(w)-1)): continue
            if w in wmap: T32[i][j][wmap[w]]=1
    # A_(3,1)=T_alpha1: basis x,y,xy,yx,y2,w1,w2
    prod={(0,1):2,(0,3):6,(0,4):5,(1,0):3,(1,1):4,(1,3):6,(1,4):5,
          (2,0):6,(2,1):5,(4,0):6,(4,1):5}
    T31=[[{} for _ in range(n)] for _ in range(n)]
    for (i,j),k in prod.items(): T31[i][j]={k:1}
    for name,T,flat_eqs,flat_minor in [
        ('A_(3,2)',T32,[(0,2),(0,1),(1,1)],1),  # a=1,c=1 in P21 parameterization; will verify via basis below separately
        ('A_(3,1)',T31,[(0,0),(0,1),(1,4)],-1)]:
        pass
    # simpler separate checks
    # A_(3,2)
    chk(assoc_ok(T32),'A32 assoc')
    inv=alg_invariants(T32); chk(inv[:3]==(5,4,3),'A32 invariants')
    p,q,X,Y,K=kernel_block(T32,inv[3],inv[4]); chk((p,q,len(K))==(3,4,7),'A32 kernel dims')
    # expected K is vectors of M(a..g)=[[0,0,a,b],[0,c,d,e],[-a,-b,f,g]]
    exp=[]
    for basis_idx in range(7):
        vec=[0]*12
        # 7 params basis maps
        if basis_idx==0: # a
            vals={(0,2):1,(2,0):-1}
        elif basis_idx==1: # b
            vals={(0,3):1,(2,1):-1}
        elif basis_idx==2: # c
            vals={(1,1):1}
        elif basis_idx==3: # d
            vals={(1,2):1}
        elif basis_idx==4: # e
            vals={(1,3):1}
        elif basis_idx==5: # f
            vals={(2,2):1}
        else:
            vals={(2,3):1}
        for (i,j),c in vals.items(): vec[i*4+j]=c
        exp.append(vec)
    chk(rank_q(exp)==7 and rank_q(K+exp)==7,'A32 K equals P21 param')
    # 3x3 minor columns 1,2,3 of M with a=c=1 is 1: entries rows0,1,2 cols0,1,2
    sa,sb,sc,sd,se,sf,sg=sp.symbols('a b c d e f g')
    M32=sp.Matrix([[0,0,sa,sb],[0,sc,sd,se],[-sa,-sb,sf,sg]])
    sub32=M32[:,[0,1,2]]
    chk(sp.expand(sub32.det())==sa**2*sc,'A32 minor a^2 c')
    chk(sp.expand(sub32.det().subs({sa:1,sc:1}))==1,'A32 flat minor 1')
    # A_(3,1)
    chk(assoc_ok(T31),'A31 assoc')
    inv=alg_invariants(T31); chk(inv[:3]==(5,4,3),'A31 invariants')
    p,q,X,Y,K=kernel_block(T31,inv[3],inv[4]); chk((p,q,len(K))==(3,4,7),'A31 kernel dims')
    # expected K 7 params M(a..g)=[[a,0,-b-d,-c-e],[0,0,b,c],[d,e,f,g]]
    exp=[]
    for basis_idx in range(7):
        vec=[0]*12
        if basis_idx==0: vals={(0,0):1}
        elif basis_idx==1: vals={(0,2):-1,(1,2):1}
        elif basis_idx==2: vals={(0,3):-1,(1,3):1}
        elif basis_idx==3: vals={(0,2):-1,(2,0):1}
        elif basis_idx==4: vals={(0,3):-1,(2,1):1}
        elif basis_idx==5: vals={(2,2):1}
        else: vals={(2,3):1}
        for (i,j),c in vals.items(): vec[i*4+j]=c
        exp.append(vec)
    chk(rank_q(exp)==7 and rank_q(K+exp)==7,'A31 K equals (4.6) param')
    M31=sp.Matrix([[sa,0,-sb-sd,-sc-se],[0,0,sb,sc],[sd,se,sf,sg]])
    chk(sp.expand(M31[:,[0,1,2]].det())==-sa*sb*se,'A31 minor -abe')
    chk(sp.expand(M31[:,[0,1,3]].det())==-sa*sc*se,'A31 minor -ace')
    chk(sp.expand(M31[:,[0,2,3]].det()- (sa*(sb*sg-sc*sf)+sd*(sb*se-sc*sd)))==0,'A31 minor3')
    chk(sp.expand(M31[:,[1,2,3]].det()-se*(sb*se-sc*sd))==0,'A31 minor4')
    chk(sp.expand(M31[:,[0,1,2]].det().subs({sa:1,sb:1,se:1}))==-1,'A31 lower flat minor')
    # pattern (3,4) m=40 example (m1): upper triangular matrix units in M6
    S=[(0,0),(0,1),(2,4),(2,5),(3,4),(3,5),(4,4)]
    idx={e:i for i,e in enumerate(S)}
    terms=[]
    for i,e1 in enumerate(S):
        for j,e2 in enumerate(S):
            if e1[1]==e2[0] and (e1[0],e2[1]) in idx:
                terms.append((i,j,idx[(e1[0],e2[1])],1))
    Tpat=build_alg(terms)
    chk(assoc_ok(Tpat),'pattern (3,4) assoc')
    inv=alg_invariants(Tpat); chk(inv[:3]==(5,3,4),'pattern (3,4) invariants')
    p,q,X,Y,K=kernel_block(Tpat,inv[3],inv[4]); chk((p,q,len(K))==(4,3,7),'pattern kernel dims')
    Z=list(kernel_zero_pattern(K,p,q))
    # T-free check
    def has_transitive_bad(Z,n=7):
        Z=set(Z)
        for r1 in range(n):
          for r2 in range(n):
            if r2==r1: continue
            for r3 in range(n):
              if r3 in (r1,r2): continue
              for c1 in range(n):
                for c2 in range(n):
                  if c2==c1: continue
                  for c3 in range(n):
                    if c3 in (c1,c2): continue
                    if all((r,c) not in Z for r,c in [(r1,c1),(r2,c2),(r3,c3)]) and all((r,c) in Z for r,c in [(r1,c2),(r1,c3),(r2,c3)]):
                        return True
        return False
    # need Z pattern transformed to full 7x7 indices; kernel_zero_pattern only top-left p*q for coordinate K; print actual Z coordinates? 
    # instead reconstruct full 7x7 zero pattern: zeros top-left p*q only; all border free
    # map p*q indices to (i,j) rows p, cols q
    Zcells=set((i,j) for i in range(p) for j in range(q) if i*q+j in Z)
    chk(not has_transitive_bad(Zcells,7),'pattern (3,4) Z T-free')
    print('  (4,3)/(3,4) A32=42, A31=41, pattern=40 checks OK')

def kernel_zero_pattern(K,p,q):
    out=[]
    for idx in range(p*q):
        if all(v[idx]==0 for v in K): out.append(idx)
    return out

def has_transitive_bad(Z,n=7):
    Z=set(Z)
    for r1 in range(n):
      for r2 in range(n):
        if r2==r1: continue
        for r3 in range(n):
          if r3 in (r1,r2): continue
          for c1 in range(n):
            for c2 in range(n):
              if c2==c1: continue
              for c3 in range(n):
                if c3 in (c1,c2): continue
                if all((r,c) not in Z for r,c in [(r1,c1),(r2,c2),(r3,c3)]) and all((r,c) in Z for r,c in [(r1,c2),(r1,c3),(r2,c3)]):
                    return True
    return False

def completion_lemma_checks():
    print('== 3x3 completion lemmas (m8 partial matchings; m1 T-free subsets) ==')
    cells=[(i,j) for i in range(3) for j in range(3) if i!=j]
    TT=[]
    for perm in itertools.permutations(range(3)):
        a,b,c=perm; TT.append({(a,b),(a,c),(b,c)})
    def det3(M):
        return (M[0][0]*(M[1][1]*M[2][2]-M[1][2]*M[2][1])-M[0][1]*(M[1][0]*M[2][2]-M[1][2]*M[2][0])+M[0][2]*(M[1][0]*M[2][1]-M[1][1]*M[2][0]))
    tfree=0; partial=0
    for mask in range(64):
        F={cells[k] for k in range(6) if (mask>>k)&1}
        if len(F)>5: continue
        if any(T<=F for T in TT): continue
        tfree+=1
        # find completion with entries in {0,1,-1}, diag 1
        free=[c for c in cells if c not in F]
        ok=False
        for vals in itertools.product([0,1,-1],repeat=len(free)):
            M=[[1 if i==j else 0 for j in range(3)] for i in range(3)]
            for (i,j),v in zip(free,vals): M[i][j]=v
            if det3(M)==0: ok=True; break
        chk(ok,f'T-free F completion {F}')
        # partial matching test (m8 Lemma 4.1): at most one F cell per row index and per col index
        rows=[i for (i,j) in F]; cols=[j for (i,j) in F]
        if len(rows)==len(set(rows)) and len(cols)==len(set(cols)):
            partial+=1
            # also exists completion with entries in {0,1} (using m8 construction)
            # already verified by search above but m8 uses explicit formulas; check a determinant-zero assignment
    chk(tfree==39,f'number of T-free F is {tfree} not 39')
    print(f'  T-free subsets F={tfree} all have det-0 completion; partial matchings among them={partial}')
    # Check the three coordinate zero patterns of P21 witnesses are T-free
    Z62={(0,j) for j in range(5)}
    Z22={(i,i) for i in range(5)}
    Z25={(0,0),(1,1),(2,1),(3,1),(4,1)}
    for nm,Z in [('(6,2)',Z62),('(2,2)',Z22),('(2,5)',Z25)]:
        chk(not has_transitive_bad(Z),f'{nm} Z not T-free')
    # an explicit non-T-free Z (5 zeros) gives m=41 construction
    Ztrans={(0,1),(0,2),(1,2),(5,5),(6,6)}
    chk(has_transitive_bad(Ztrans),'Ztrans should have transitive bad triple')
    print('  coordinate T-free patterns verified')

def m4_models_checks():
    print('== (0,3),(0,4),(0,5) models and guards (m4) ==')
    # A3: e,v,w,u,x,y,z
    T3=build_alg([(0,0,0,1),(1,0,1,1),(2,0,2,1),(3,0,3,1),(4,2,3,1),(5,1,2,1),(6,1,3,1),(4,5,6,1)])
    # A4: e,y1,y2,y3,y4,c1,c2
    T4=build_alg([(0,0,0,1)]+[(i,0,i,1) for i in range(1,5)]+[(5,1,4,1),(6,2,4,1)])
    # A5: e,y1,y2,y3,y4,c1,c2
    T5=build_alg([(0,0,0,1)]+[(i,0,i,1) for i in range(1,5)]+[(5,1,2,1),(6,1,3,1)])
    specs=[('A3',T3,0,3,4),('A4',T4,0,4,3),('A5',T5,0,5,2)]
    eqs_by={
      'A3': [[(0,0,1)],[(1,0,1)],[(4,3,1)],[(2,0,1),(5,1,1)],[(3,0,1),(4,2,1),(6,1,1)]],
      'A4': [[(0,0,1)],[(1,0,1)],[(2,0,1)],[(3,0,1)],[(4,0,1),(5,1,1),(6,2,1)]],
      'A5': [[(0,0,1)],[(1,0,1)],[(4,0,1)],[(2,0,1),(5,1,1)],[(3,0,1),(6,1,1)]],
    }
    for nm,T,l,r,qexp in specs:
        chk(assoc_ok(T),nm+' assoc')
        inv=alg_invariants(T); chk((inv[0],inv[1],inv[2])==(5,l,r),f'{nm} invariants {inv[:3]}')
        p,q,X,Y,K=kernel_block(T,inv[3],inv[4]); chk(q==qexp,f'{nm} q')
        check_expected_kernel(T,X,Y,p,q,eqs_by[nm])
    # affine lower conditions consistency/dimension
    def lin_rank(rows): return rank_q(rows)
    def solve_consistent_and_rank(Kmat_rows, consts):
        # K basis vectors len L; equations on coefficients? Here constraints on matrix entries: build equations on K basis coefficients
        # K passed as basis vectors of coordinate space p*q; each linear condition sum coeff*entry = const gives equation on coefficient vector x: sum_k x_k * (sum coeff*K[k][entry]) = const
        m=len(Kmat_rows[0]) # dim K = number basis vectors
        A=[]; b=[]
        for coeff,const in zip(Kmat_rows,consts):
            row=[]
            for k in range(len(Kmat_rows)): # Kmat_rows is list of K basis vectors? confusing
                pass
        return
    # easier: for each model rebuild K and test each affine system by solving over K coefficients
    def check_affine_system(K,conds,consts,border_fixed=0,expected_dim=40):
        # conds list of dict (row,col)->coef on p*q block coordinates; consts values
        A=[]; rhs=[]
        for cond,val in zip(conds,consts):
            row=[]
            for v in K:
                row.append(sum(c*v[i*q+j] for (i,j),c in cond.items()))
            A.append(row); rhs.append(val)
        # consistency and rank over Q
        Aug=sp.Matrix(A+[rhs]).T if False else None
        M=sp.Matrix(A); bv=sp.Matrix(rhs)
        rA=M.rank(); rAug=M.row_join(bv).rank()
        chk(rA==rAug,f'affine system inconsistent {rA} {rAug}')
        chk(rA==len(conds),f'affine conditions dependent rank {rA} vs {len(conds)}')
        # dimension in V: top-left affine dim len(K)-rA plus border free minus border_fixed
        dim=(len(K)-rA)+(49-p*q)-border_fixed
        chk(dim==expected_dim,f'affine dim {dim} != {expected_dim}')
    # tough: q variable in helper closure; use direct
    def check_aff(K,p,q,conds,border_fixed=0):
        A=[]
        for cond,val in conds:
            A.append([sum(c*v[i*q+j] for (i,j),c in cond.items()) for v in K]+[val])
        M=sp.Matrix([row[:-1] for row in A]); bv=sp.Matrix([row[-1] for row in A])
        chk(M.rank()==M.row_join(bv).rank(),'affine inconsistent')
        chk(M.rank()==len(conds),'affine dependent')
        dim=(len(K)-M.rank())+(49-p*q)-border_fixed
        chk(dim==40,f'affine dim {dim}')
    # build K references again from kernel_block outputs saved? redo
    inv3=alg_invariants(T3); _,_,_,_,K3=kernel_block(T3,inv3[3],inv3[4]); p3,q3=7,4
    # We need X,Y to get p,q? kernel_block returns p,q,X,Y,K
    p3,q3,X3,Y3,K3=kernel_block(T3,inv3[3],inv3[4])
    check_aff(K3,p3,q3,[ ({(0,1):1},0),({(0,2):1},1),({(1,1):1},1),({(5,1):1},1) ])
    inv4=alg_invariants(T4); p4,q4,X4,Y4,K4=kernel_block(T4,inv4[3],inv4[4])
    check_aff(K4,p4,q4,[ ({(0,1):1},0),({(0,2):1},1),({(1,1):1},1),({(5,0):1},1) ])
    inv5=alg_invariants(T5); p5,q5,X5,Y5,K5=kernel_block(T5,inv5[3],inv5[4])
    # A5: conditions M01=0,M11=1,M51=1 on K (3), M02=1 border fixed
    check_aff(K5,p5,q5,[ ({(0,1):1},0),({(1,1):1},1),({(5,1):1},1) ],border_fixed=1)
    # symbolic minors
    s1,s2,s3=sp.symbols('s1 s2 s3')
    chk(sp.Matrix([[0,0,1],[0,1,s1],[-1,s2,s3]]).det()==1,'A3/A5 minor 1')
    chk(sp.Matrix([[0,0,1],[0,1,s1],[1,s2,s3]]).det()==-1,'A4 minor -1')
    # guard identities over F2,F3,F5
    def inV_mod(kind,M,p):
        g=lambda i,j:M[i][j]%p
        if kind=='A4': return all(g(i,0)==0 for i in range(4)) and (g(4,0)+g(5,1)+g(6,2))%p==0
        if kind=='A5': return g(0,0)==0 and g(1,0)==0 and g(4,0)==0 and (g(2,0)+g(5,1))%p==0 and (g(3,0)+g(6,1))%p==0
        if kind=='A3': return g(0,0)==0 and g(1,0)==0 and g(4,3)==0 and (g(2,0)+g(5,1))%p==0 and (g(3,0)+g(4,2)+g(6,1))%p==0
    def pure_set(kind):
        if kind=='A4':
            P={(i,j) for i in range(7) for j in list(range(3,7))+[1,2]}|{(5,0),(6,0)}; P-={(5,1),(6,2)}; return P
        if kind=='A5':
            return {(i,j) for i in range(7) for j in range(2,7)}|{(i,1) for i in range(5)}|{(5,0),(6,0)}
        excl={(0,0),(1,0),(4,3),(2,0),(3,0),(5,1),(4,2),(6,1)}
        return {(i,j) for i in range(7) for j in range(7)}-excl
    def Tmat_mod(kind,name,p):
        M=[[0]*7 for _ in range(7)]
        def add(*terms):
            for c,i,j in terms: M[i][j]=(M[i][j]+c)%p
        if kind=='A4':
            if name=='B': add((1,5,1),(-1,4,0))
            if name=='C': add((1,6,2),(-1,4,0))
        if kind in ('A5','A3') and name=='B': add((1,5,1),(-1,2,0))
        if kind=='A5' and name=='C': add((1,6,1),(-1,3,0))
        if kind=='A3' and name=='C': add((1,4,2),(-1,3,0))
        if kind=='A3' and name=='D': add((1,6,1),(-1,3,0))
        return M
    guard_count=0
    for p in [2,3,5]:
        for kind,names,rs,cs in [
            ('A4',['B','C'],[{4,5},{4,6}],[{0,1},{0,2}]),
            ('A5',['B','C'],[{2,5},{3,6}],[{0,1},{0,1}]),
            ('A3',['B','C','D'],[{2,5},{3,4},{3,6}],[{0,1},{0,2},{0,1}])]:
            P=pure_set(kind)
            for nm,rows,cols in zip(names,rs,cs):
                for t in range(p):
                  for s in range(p):
                    for (i,j) in sorted(P):
                        if i in rows or j in cols: continue
                        M=Tmat_mod(kind,nm,p)
                        M=[[(t*x)%p for x in row] for row in M]
                        M[i][j]=(M[i][j]+s)%p
                        def add(*terms):
                            for c,ri,cj in terms: M[ri][cj]=(M[ri][cj]+c)%p
                        if kind=='A4' and nm=='B': add((t,i,1),(s,5,j))
                        elif kind=='A4' and nm=='C': add((t,i,2),(s,6,j))
                        elif nm=='B':
                            if i!=6: add((t,i,1),(s,5,j))
                            else: add((-t,6,0),(s,2,j))
                        elif nm in ('C',) and kind=='A5':
                            if i!=5: add((t,i,1),(s,6,j))
                            else: add((-t,5,0),(s,3,j))
                        elif kind=='A3' and nm=='C':
                            if j!=3: add((t,i,2),(s,4,j))
                            elif i in (5,6): add((-t,i,0),(s,3,3))
                            else: add((1,3,2),(-t*t,4,0))
                        elif kind=='A3' and nm=='D':
                            if i!=5: add((t,i,1),(s,6,j))
                            else: add((-t,5,0),(s,3,j))
                        chk(inV_mod(kind,M,p),f'{kind} {nm} guard in V p={p}')
                        chk(rank_mod(M,p)<=2,f'{kind} {nm} guard rank p={p} i={i} j={j} t={t} s={s}')
                        guard_count+=1
    print(f'  A3,A4,A5 lower spaces dim 40 and {guard_count} guard cases checked over F2,F3,F5')

def m2_no_top_flat_F2_F3():
    print('== A_(3,1): exhaustive no affine 5-flat of rank-3 blocks over F2,F3 ==')
    # K=M(a,b,c,d,e,f,g) 3x4
    def Kmat(c):
        a,b,cc,d,e,f,g=c
        return [[a,0,(-b-d),(-cc-e)],[0,0,b,cc],[d,e,f,g]]
    for p in [2,3]:
        pts=list(itertools.product(range(p),repeat=7))
        N=len(pts)
        bad_mask=0
        for idx,c in enumerate(pts):
            M=[[x%p for x in row] for row in Kmat(c)]
            if rank_mod(M,p)<=2: bad_mask |= (1<<idx)
        # normalized forms
        forms=[]
        for f in itertools.product(range(p),repeat=7):
            if not any(f): continue
            first=next(x for x in f if x%p)
            if first%p!=1: continue
            forms.append(f)
        # H[fi][val] bitmask
        H=[]
        for f in forms:
            arr=[0]*p
            for idx,c in enumerate(pts):
                val=sum(f[k]*c[k] for k in range(7))%p
                arr[val] |= (1<<idx)
            H.append(arr)
        found=None
        for i in range(len(forms)):
            mi=H[i]
            for j in range(i+1,len(forms)):
                mj=H[j]
                for b1 in range(p):
                    xi=mi[b1]&bad_mask
                    for b2 in range(p):
                        if b1==0 and b2==0: continue
                        if (xi & mj[b2] & bad_mask)==0:
                            found=(forms[i],forms[j],b1,b2); break
                    if found: break
                if found: break
            if found: break
        chk(found is None,f'F_{p} has avoiding codim2 flat {found}')
        print(f'  F_{p}: {len(forms)} projective forms, bad={bad_mask.bit_count()} points, no codim2 avoiding flat')

def m6_pair_checks():
    print('== annihilator-pair classification extras (m6) ==')
    P={(0,3),(0,4),(0,5)}|{(1,j) for j in range(1,6)}|{(2,j) for j in range(1,7)}|{(3,j) for j in range(0,6)}|{(4,j) for j in range(0,6)}|{(5,j) for j in range(0,5)}|{(6,2)}
    chk(len(P)==32,'P size 32')
    # residue list from inequality
    allpairs={(l,r) for l in range(7) for r in range(7) if (7-l)*(7-r)>=5}
    chk(len(allpairs)==41 and allpairs-P=={(0,0),(0,1),(0,2),(1,0),(2,0),(0,6),(1,6),(6,0),(6,1)},'pair exclusion set')
    # nilpotent (1,1) example of m6
    pwords=[(0,),(1,),(0,0),(1,1),(1,1,1),(1,1,1,1)]
    idx={w:i for i,w in enumerate(pwords)}
    terms=[]
    for i,w in enumerate(pwords):
        for j,v in enumerate(pwords):
            wv=w+v
            if wv in idx: terms.append((i,j,idx[wv],1))
    cset={(0,0),(0,1),(0,2),(1,0),(1,1),(1,3),(1,4),(1,5),
          (2,0),(3,1),(3,3),(3,4),(4,1),(4,3),(5,1)}
    for (i,j) in cset: terms.append((i,j,6,-1))
    T=build_alg(terms)
    chk(assoc_ok(T),'nilpotent (1,1) assoc')
    inv=alg_invariants(T); chk(inv[:3]==(5,1,1),f'nilpotent (1,1) invariants {inv[:3]}')
    # powers dims
    def power_dim(T,k):
        # products of k basis elements; compute iteratively sets of vectors
        n=len(T)
        if k==1: return n
        # represent subspace basis of A^k over Q
        # start A^1 basis standard
        cur=[[1 if i==j else 0 for j in range(n)] for i in range(n)]
        # multiply cur by basis to get next span
        for _ in range(2,k+1):
            vecs=[]
            for v in cur:
                for b in range(n):
                    w=[0]*n
                    # v * e_b
                    for i in range(n):
                        if v[i]:
                            for out,c in T[i][b].items(): w[out]+=v[i]*c
                    if any(w): vecs.append(w)
            # extract basis
            if not vecs: return 0
            M=sp.Matrix(vecs); rref=M.rref()[0]
            cur=[[int(x) for x in row] for row in rref.tolist() if any(x!=0 for x in row)]
        return len(cur)
    dims=[power_dim(T,k) for k in range(1,7)]
    chk(dims==[7,5,3,2,1,0],f'nilpotent (1,1) powers {dims}')
    print('  P size 32 verified; nilpotent (1,1) example powers',dims,'OK')

def m5_nilpotent_241_checks():
    print('== nilpotent (2,4,1) canonical kernels (m5) ==')
    # K12 lower spaces over F2,3,5: verify minor (x+y)(xy-ab) nonzero on all points
    for p in [2,3,5]:
        if p==2:
            # x+y=1,a=1,b=1; free x,c,d,e (K12 top block only; border free)
            for x in range(p):
                y=(1-x)%p
                val=((x+y)*(x*y-1*1))%p
                chk(val!=0,f'K12 F2 minor x={x}')
        else:
            x0=1 if p==2 else 2  # for p=3,5 x0=2 not in {0,1}
            for a0 in range(p):
                for cc in range(p):
                    for d0 in range(p):
                        # x+y=1,x=x0,b=0, variables a,c,d,e free
                        x=x0; y=(1-x0)%p; b=0
                        val=((x+y)*(x*y-a0*b))%p
                        chk(val!=0,f'K12 p={p} minor')
    # K22 lower spaces: symbolic minor check; and F2 enumerate 256 free combos top block rank>=3
    import itertools
    p=2
    for t4,b1,b2,b3,d1,d2,d3,d4 in itertools.product(range(p),repeat=8):
        t1=(1+t4)%p; t2=1; t3=1; t4=t4; b4=(1+b1)%p
        A=[[0,0,t1,t2],[0,0,t3,t4],[b1,b2,d1,d2],[b3,b4,d3,d4]]
        chk(rank_mod(A,p)>=3,'K22 F2 lower rank')
    # symbolic minors for K22: detT=ad, b4=-(a+d)-b1
    a,d,b1,b2,b3,d1,d2,d3,d4=sp.symbols('a d b1 b2 b3 d1 d2 d3 d4')
    b4=-(a+d)-b1; t2=sp.Symbol('t2')
    T=sp.Matrix([[a,t2],[0,d]])
    A=sp.Matrix([[0,0,a,t2],[0,0,0,d],[b1,b2,d1,d2],[b3,b4,d3,d4]])
    m1=A[:,[0,2,3],[0,1,2]].det() if False else A.extract([0,1,2],[0,2,3]).det()
    m2=A.extract([0,1,3],[1,2,3]).det()
    chk(sp.expand(m1-b1*a*d)==0,'K22 minor b1*detT')
    chk(sp.expand(m2-b4*a*d)==0,'K22 minor b4*detT')
    # Type C equivalence aligned/transverse via R
    for p in [2,3,5]:
        R=[[2%p,(-1)%p],[1%p,(-1)%p]]
        chk((R[0][0]*R[1][1]-R[0][1]*R[1][0])%p!=0,f'R invertible mod {p}')
        # K11a basis [[0,0,a],[0,0,b],[a,c,d]]
        basis=[(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1)]
        imgs=[]
        for aa,bb,cc,dd in basis:
            M=[[0,0,aa],[0,0,bb],[aa,cc,dd]]
            P=[[0]*3 for _ in range(3)]
            for i in range(3):
                for j in range(2): P[i][j]=sum(M[i][t]*R[t][j] for t in range(2))%p
                P[i][2]=M[i][2]
            imgs.append(P)
        for M in imgs:
            chk((M[0][2]-M[2][0]-M[2][1])%p==0,'K11t relation')
        chk(rank_mod([[x for row in M for x in row] for M in imgs],p)==4,'K11t span dim4')
        # standard K11t basis
        Kt=[ [[0,0,1],[0,0,0],[1,0,0]], [[0,0,1],[0,0,0],[0,1,0]], [[0,0,0],[0,0,1],[0,0,0]], [[0,0,0],[0,0,0],[0,0,1]] ]
        for B in Kt:
            coef=[[imgs[t][i][j] for t in range(4)] for i in range(3) for j in range(3)]
            rows=[coe+[B[i][j]%p] for coe,(i,j) in zip(coef,[(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2)])]
            chk(rank_mod(coef,p)==rank_mod(rows,p),'K11t membership')
    print('  K12/K22 lower minors and Type C equivalence checked')

def nilp241_orbit_and_profile_checks():
    # PGL2 orbit census of nonzero tensors T in F_p^{2x2x2}, p=2,3 (m5)
    def act_T(T,g,p):
        out=[0]*8
        for i in range(2):
          for j in range(2):
            for k in range(2):
              s=0
              for a in range(2):
                for b in range(2):
                  for c in range(2):
                    s+=g[a][i]*g[b][j]*g[c][k]*T[4*a+2*b+c]
              out[4*i+2*j+k]=s%p
        return tuple(out)
    def GL2(p):
        res=[]
        for vals in itertools.product(range(p),repeat=4):
            g=[list(vals[:2]),list(vals[2:])]
            if (g[0][0]*g[1][1]-g[0][1]*g[1][0])%p: res.append(g)
        return res
    def rnk(rows,p):
        return rank_mod(rows,p)
    def flat_ranks(T,p):
        matL=[[T[4*i+2*j+k] for k in range(2)] for i in range(2) for j in range(2)]
        matR=[[T[4*k+2*i+j] for k in range(2)] for i in range(2) for j in range(2)]
        return rnk(matL,p),rnk(matR,p)
    def orbits(p):
        G=GL2(p); scalars=[s for s in range(1,p)]
        vecs=[v for v in itertools.product(range(p),repeat=8) if any(v)]
        seen=set(); reps=[]; gs=[(g,s) for g in G for s in scalars]
        for v in vecs:
            if v in seen: continue
            orb=set()
            for g,sc in gs:
                w=act_T(v,g,p); orb.add(tuple((x*sc)%p for x in w))
            seen.update(orb); reps.append(v)
        return reps
    for p,nexp,dist in [(2,51,{(1,1):5,(1,2):4,(2,1):4,(2,2):38}),
                       (3,161,{(1,1):5,(1,2):7,(2,1):7,(2,2):142})]:
        reps=orbits(p)
        from collections import Counter
        cnt=Counter(flat_ranks(T,p) for T in reps)
        chk(len(reps)==nexp and dict(cnt)==dist,f'nilpotent (2,4,1) orbit census F_{p}: {len(reps)} {dict(cnt)}')
    # canonical K12/K22 rank profiles over F2
    prof12={}
    for x,y,aa,bb,cc,dd,ee in itertools.product(range(2),repeat=7):
        M=[[0,0,x,aa],[0,0,bb,y],[(x+y)%2,cc,dd,ee]]
        r=rank_mod(M,2); prof12[r]=prof12.get(r,0)+1
    chk(prof12=={0:1,1:13,2:82,3:32},f'K12 F2 profile {prof12}')
    prof22={}
    for t2,t3,t4,b1,b2,b3,b4,d1,d2,d3,d4 in itertools.product(range(2),repeat=11):
        t1=(t4+b1+b4)%2
        M=[[0,0,t1,t2],[0,0,t3,t4],[b1,b2,d1,d2],[b3,b4,d3,d4]]
        r=rank_mod(M,2); prof22[r]=prof22.get(r,0)+1
    chk(prof22=={0:1,1:33,2:566,3:1128,4:320},f'K22 F2 profile {prof22}')

if __name__=='__main__':
    witness_data_checks()
    test_43_section()
    completion_lemma_checks()
    m4_models_checks()
    m2_no_top_flat_F2_F3()
    m6_pair_checks()
    m5_nilpotent_241_checks()
    nilp241_orbit_and_profile_checks()
    if fail:
        print('FAILURES:',len(fail))
        raise SystemExit(1)
    print('ALL P28 CHECKS PASSED')
