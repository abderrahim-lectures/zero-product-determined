import numpy as np, itertools, random

def rref_mod(A,p):
    A=np.array(A,dtype=np.int64)%p
    if A.ndim==1: A=A.reshape(1,-1)
    m,n=A.shape; r=0; piv=[]
    for c in range(n):
        pivrow=None
        for i in range(r,m):
            if A[i,c]%p: pivrow=i;break
        if pivrow is None: continue
        A[[r,pivrow]]=A[[pivrow,r]]
        inv=pow(int(A[r,c]),-1,p); A[r]=(A[r]*inv)%p
        for i in range(m):
            if i!=r and A[i,c]%p:
                A[i]=(A[i]-A[i,c]*A[r])%p
        piv.append(c); r+=1
        if r==m: break
    return A[:r],piv

def rank_mod(A,p):
    return len(rref_mod(A,p)[0])

def nullspace_mod(A,p):
    A=np.array(A,dtype=np.int64)%p
    m,n=A.shape
    B,piv=rref_mod(A,p)
    free=[c for c in range(n) if c not in piv]
    basis=[]
    for f in free:
        v=np.zeros(n,dtype=np.int64); v[f]=1
        for ri,pc in enumerate(piv):
            v[pc]=(-B[ri,f])%p
        basis.append(v)
    return np.array(basis,dtype=np.int64) if basis else np.zeros((0,n),dtype=np.int64)

def rref_planes(p):
    res=[]
    for piv in itertools.combinations(range(4),2):
        slots=[]
        for r in range(2):
            for c in range(4):
                if c>piv[r] and c not in piv: slots.append((r,c))
        for vals in itertools.product(range(p),repeat=len(slots)):
            M=[[0]*4 for _ in range(2)]
            for r in range(2): M[r][piv[r]]=1
            for (r,c),v in zip(slots,vals): M[r][c]=v
            res.append(M)
    return res

# basis K3 matrices in q coords as in hits_f5
def basis_A():
    free_positions = [(0,1),(0,2),(0,3),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(5,0),(5,2),(5,3),(6,0),(6,2),(6,3)]
    # A_from_q basis from hits_f5:
    # build via entries
    B=[]
    for k in range(23):
        q=[1 if i==k else 0 for i in range(23)]
        M=np.zeros((7,4),dtype=np.int64)
        M[0,1]=q[0]; M[0,2]=q[1]; M[0,3]=q[2]
        M[1,1]=q[3]; M[1,2]=q[4]; M[1,3]=q[5]
        M[2,0]=q[6]; M[2,1]=q[7]; M[2,2]=q[8]; M[2,3]=q[9]
        M[3,0]=q[10]; M[3,1]=q[11]; M[3,2]=q[12]; M[3,3]=q[13]
        M[4,0]=q[14]; M[4,1]=q[15]; M[4,2]=q[16]
        M[5,0]=q[17]; M[5,1]=-q[6]; M[5,2]=q[18]; M[5,3]=q[19]
        M[6,0]=q[20]; M[6,1]=-q[10]-q[16]; M[6,2]=q[21]; M[6,3]=q[22]
        B.append(M)
    return B

BASIS_A=basis_A()

def Phi_L(U,p):
    # U 2x4 rows basis L; restriction A|_L=0 means A * U.T = 0 (4x2? A 7x4 times U.T 4x2 ->7x2)
    U=np.array(U,dtype=np.int64)%p
    Lcols=U.T  # 4x2
    cols=[]
    for M in BASIS_A:
        cols.append(((M@Lcols)%p).reshape(-1))
    return np.array(cols,dtype=np.int64).T % p  # 14 x 23

def K_L_basis(U,p):
    Phi=Phi_L(U,p)
    return nullspace_mod(Phi,p)  # rows basis

def allbad_W(W,p,planes=None):
    # W 3x23 list basis of W; returns True if B(L)!=0 all planes L over Fp
    W=np.array(W,dtype=np.int64)%p
    if planes is None: planes=rref_planes(p)
    for U in planes:
        Phi=Phi_L(U,p)
        # dim(W ∩ ker Phi)= dim W - rank([W; Phi]? wait B=W∩K_Lperp in K3^*, K_Lperp = annihilator of K_L = rowspace Phi? 
        # W subset K3^* dim 23; K_L^perp = rowspace(Phi) (since Phi maps q->A|_L, K_L=ker Phi; annihilator=rowspace Phi)
        # B = W ∩ rowspace(Phi); dimension check rank([W;Phi]) vs rank(W)+rank(Phi) no:
        # intersection dim = rank(Phi)+3 - rank([Phi;W]) >=1
        if rank_mod(Phi,p) + 3 - rank_mod(np.vstack([Phi,W]),p) < 1:
            return False,U
    return True,None

def B_basis(W,U,p):
    # return basis of W ∩ rowspace(Phi) in W coordinates? compute via solve
    W=np.array(W,dtype=np.int64)%p
    Phi=Phi_L(U,p)
    # find coefficients x (3) and y (rank Phi) such that x@W = y@Phi; nullspace of [W.T, -Phi.T]
    A=np.hstack([W.T, (-Phi.T)%p]) % p  # 23 x (3+14)
    ns=nullspace_mod(A,p)
    # each solution gives x (first3), vector x@W in W coeff; project to x, kernel corresponds 0? collect span of x
    xs=ns[:,:3] if len(ns) else np.zeros((0,3),dtype=np.int64)
    return rref_mod(xs,p)[0] if len(xs) else xs
