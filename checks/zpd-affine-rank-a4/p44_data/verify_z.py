import numpy as np, random, itertools
import modtools as M, zmod as Z, tensorcheck as T

def embed_Z(WZ):
    Zidx=[0,1,2,3,4,5,14,15,16]
    W=np.zeros((3,23),dtype=np.int64)
    for i in range(3):
        for k,idx in enumerate(Zidx): W[i,idx]=WZ[i,k]
    return W

def rand_2plane(p,rng):
    while True:
        A=np.array([[rng.randrange(p) for _ in range(3)] for _ in range(2)],dtype=np.int64)%p
        B=M.rref_mod(A,p)[0]
        if len(B)==2: return B

def W_R_l_k(R,lam,kap,p):
    # R 2x3 basis rows a vectors; W includes basis w_i for a=R_i: (a, lam*a, (0, kap*a1,kap*a2)) and w0 q14 sigma
    WZ=np.zeros((3,9),dtype=np.int64)
    # row0,1 basis for a=R
    WZ[0,0:3]=R[0]; WZ[0,3:6]=(lam*R[0])%p; WZ[0,6:9]=np.array([0,kap*R[0,0],kap*R[0,1]])%p
    WZ[1,0:3]=R[1]; WZ[1,3:6]=(lam*R[1])%p; WZ[1,6:9]=np.array([0,kap*R[1,0],kap*R[1,1]])%p
    WZ[2,6]=1 # q14
    return WZ

def W_graph(mu,kap,r,p):
    # r vector length3 row for c0 = r·a
    WZ=np.zeros((3,9),dtype=np.int64)
    for i in range(3):
        a=np.zeros(3,dtype=int); a[i]=1
        WZ[i,0:3]=a
        WZ[i,3:6]=(mu*a)%p
        WZ[i,6:9]=np.array([r[i], kap*(1 if i==0 else 0), kap*(1 if i==1 else 0)])%p
    return WZ

def hit_test_all(WZ,p,planes,S):
    # for each marked functional phi=(c0,c1,c2) on W basis, check exists L with phi(B(L))=0
    # use S_L intersections and B coefficients
    WZ=np.array(WZ,dtype=np.int64)%p
    # precompute for each L B(L) basis in W coeffs (<=3)
    Bs=[]
    for U,s in zip(planes,S):
        # B = W ∩ S: solutions w=x@WZ in S; kernel? Build matrix [WZ.T | -s.T]
        # Use direct: W coeff x with x@WZ in rowspace(s): nullspace of constraints dual
        # compute intersection basis in W coords via solve x W = y s
        A=np.hstack([WZ.T, (-s.T)%p])%p if len(s) else WZ.T
        ns=M.nullspace_mod(A,p)
        # x is first 3 entries
        xs=ns[:,:3] if len(ns) else np.zeros((0,3),dtype=int)
        B=M.rref_mod(xs,p)[0] if len(xs) else np.zeros((0,3),dtype=int)
        Bs.append(B)
    # enumerate all marked projective c
    good=0; bad=[]
    for c in itertools.product(range(p),repeat=3):
        if not any(c): continue
        # normalize projective first nonzero 1 to avoid duplicates? just count okay
        hit=False
        for B in Bs:
            if len(B)==0: continue
            Mmat=(B @ np.array(c,dtype=int))%p
            if not np.any(Mmat): hit=True; break
        if hit: good+=1
        else: bad.append(c)
    return good,bad,Bs

if __name__=='__main__':
    p=5; planes,S=Z.precompute_SZ(p); rng=random.Random(7)
    for t in range(3):
        R=rand_2plane(p,rng); lam=rng.randrange(p); kap=rng.randrange(p)
        WZ=W_R_l_k(R,lam,kap,p)
        ok,_,_=Z.allbad_Z(WZ,p,planes,S)
        good,bad,_=hit_test_all(WZ,p,planes,S)
        print('W_R_l_k',t,'R',R.tolist(),'lam',lam,'kap',kap,'allbad',ok,'hits good/bad',good,len(bad))
    for t in range(3):
        mu=rng.randrange(p); kap=rng.randrange(p); r=[rng.randrange(p) for _ in range(3)]
        WZ=W_graph(mu,kap,r,p)
        ok,_,_=Z.allbad_Z(WZ,p,planes,S)
        good,bad,_=hit_test_all(WZ,p,planes,S)
        print('graph',t,'mu',mu,'kap',kap,'r',r,'allbad',ok,'hits good/bad',good,len(bad))
