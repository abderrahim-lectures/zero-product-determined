import itertools, sys
P4=list(itertools.permutations(range(4)))
idx={p:i for i,p in enumerate(P4)}
def parity(p):
    inv=sum(1 for i in range(4) for j in range(i+1,4) if p[i]>p[j])
    return inv%2
s4=[1 if parity(p)==0 else -1 for p in P4]

def mod_data(q):
    if q==3:
        add=lambda a,b:(a+b)%3
        neg=lambda a:(-a)%3
        mul=lambda a,b:(a*b)%3
        inv=lambda a:{1:1,2:2}[a]
        zero=0
    else:
        mt=[[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]]
        add=lambda a,b:a^b
        neg=lambda a:a
        mul=lambda a,b:mt[a][b]
        inv=lambda a:[0,1,3,2][a]
        zero=0
    s4v=[x%q if q==3 else x%2 for x in s4]
    return add,neg,mul,inv,s4v

def rref(rows,q,add,mul,inv,nc,neg=None):
    if neg is None: neg=(lambda a:(-a)%3) if q==3 else (lambda a:a)
    A=[[x%q if q==3 else x%2 for x in r] for r in rows]
    nr=len(A); r=0; piv=[]
    for c in range(nc):
        p=None
        for i in range(r,nr):
            if A[i][c]: p=i;break
        if p is None: continue
        A[r],A[p]=A[p],A[r]
        iv=inv(A[r][c]); A[r]=[mul(iv,x) for x in A[r]]
        for i in range(nr):
            if i!=r and A[i][c]:
                f=A[i][c]; A[i]=[add(A[i][j],neg(mul(f,A[r][j]))) for j in range(nc)]
        piv.append(c); r+=1
    return A[:r],piv

# V0 basis from contraction nullspace computed generically via rows
def get_v0_basis(q,add,mul,inv):
    neg=(lambda a:(-a)%3) if q==3 else (lambda a:a)
    P3=list(itertools.permutations(range(3))); P3idx={p:i for i,p in enumerate(P3)}
    rows=[]
    for var in range(4):
        rem=[x for x in range(4) if x!=var]; mp={v:k for k,v in enumerate(rem)}
        for p in P3:
            row=[0]*24
            for j,perm in enumerate(P4):
                seq=tuple(mp[x] for x in perm if x!=var)
                if seq==p: row[j]=1
            rows.append(row)
    B,piv=rref(rows,q,add,mul,inv,24)
    free=[c for c in range(24) if c not in piv]
    ns=[]
    for fc in free:
        v=[0]*24; v[fc]=1
        for i,pc in enumerate(piv):
            v[pc]=neg(B[i][fc])
        ns.append(v)
    return ns

def subspace_basis_plus_s4(V0,s4v,q,add,mul,inv):
    # combine V0 basis and s4; find basis of V0 with one vector s4 and 8 others (dim V0=9)
    # rref of V0 gives pivots; find expression of s4 in V0 basis
    # Gaussian solve s4 = sum c_i V0[i]
    # use rref of transpose? simple: build matrix columns V0 basis (24x9), solve linear system
    # since V0 basis is rref-null basis with unique free coords, read coefficients from free coordinates!
    # recompute free coords from get_v0? easier: choose 8 of V0 such that along with s4 independent: test rank.
    chosen=[]; cur=[s4v]
    # incremental rank check using rref
    def rank(rows): return len(rref(rows,q,add,mul,inv,24)[1])
    cur=[s4v]
    for v in V0:
        if rank(cur+[v])>len(cur):
            cur.append(v)
        if len(cur)==9: break
    assert len(cur)==9
    return cur[0],cur[1:]

def canon(v,s4v,q,add,mul,inv):
    neg=(lambda a:(-a)%3) if q==3 else (lambda a:a)
    # set coord0=0 by subtracting c*s4 with c=v[0]/s4[0]
    c=mul(v[0],inv(s4v[0]))
    w=[add(v[i],neg(mul(c,s4v[i]))) for i in range(24)]
    # projective normalize first nonzero to1
    for x in w:
        if x:
            iv=inv(x); w=[mul(iv,z) for z in w]; break
    return tuple(w)

def group_perms():
    elems=[]
    for perm in itertools.permutations(range(4)):
        elems.append(('rel',perm))
    elems.append(('rev',None))
    return elems

def act(v,op,q,add,mul,inv):
    # rel: β_τ = α_{π^{-1} τ}; treat perms as functions i->perm[i]
    kind,pi=op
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

def reduce_norm(v,q,add,mul,inv,s4v,gen_op):
    return canon(v,s4v,q,add,mul,inv)

def enumerate_orbits(q):
    add,neg,mul,inv,s4v=mod_data(q)
    V0=get_v0_basis(q,add,mul,inv)
    s4b,basis8=subspace_basis_plus_s4(V0,s4v,q,add,mul,inv)
    # enumerate all nonzero vectors in span(basis8) up to scalar, canonical first nonzero coeff1
    visited=set(); reps=[]
    # orbit canonical via min over group generators? compute orbit closure under group (48) then min tuple
    ops=group_perms()
    # group elements: rel and rev*rel? relabelings and reversal generate all; BFS applying 24 rels + rev to vector states
    def orbit_elems(v):
        res=set(); best=None
        for pi in itertools.permutations(range(4)):
            for dorev in [False,True]:
                w=v
                if dorev:
                    w=act(w,('rev',None),q,add,mul,inv)
                w=act(w,('rel',pi),q,add,mul,inv)
                w=canon(w,s4v,q,add,mul,inv)
                res.add(w)
                if best is None or w<best: best=w
        return res,best
    # enumerate projectively on 8-dim coeff space (basis8)
    count=0
    def field_elems(): return list(range(q))
    for coeffs in itertools.product(range(q),repeat=8):
        if not any(coeffs): continue
        # normalize first nonzero coeff to1
        k=next(i for i,x in enumerate(coeffs) if x)
        if coeffs[k]!=1: continue
        v=[0]*24
        for c,bvec in zip(coeffs,basis8):
            if c:
                for i in range(24):
                    if bvec[i]: v[i]=add(v[i],mul(c,bvec[i]))
        v=canon(v,s4v,q,add,mul,inv)
        if tuple(v) in visited: continue
        elems,cw=orbit_elems(v)
        visited.update(elems)
        reps.append(cw)
    print('q',q,'total classes',(q**8-1)//(q-1),'orbits',len(reps),file=sys.stderr)
    return reps,s4v,q,add,mul,inv

if __name__=='__main__':
    q=int(sys.argv[1])
    reps,s4v,q,add,mul,inv=enumerate_orbits(q)
    for v in reps:
        print(' '.join(map(str,v)))
