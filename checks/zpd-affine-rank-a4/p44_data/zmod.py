import numpy as np, itertools, random
import modtools as M

Zidx=[0,1,2,3,4,5,14,15,16]  # q-coordinate indices? W coords are q-dual indices same labels
# Note q coords in K3^dual? In modtools W vectors in q-coordinate dual (same 23 basis labels). Z defined span q0..q5,q14..16 yes.

def S_L_Z(U,p):
    # K_L^\perp∩Z, as subspace in Z coordinates (9)
    Phi=M.Phi_L(U,p)  # 14x23 rowspace = K_L^\perp
    # intersection rowspace(Phi) ∩ span_Z = {z: z in rowspace Phi}
    # z = x @ Phi (x 14) with nonzero only Z coords; solve x Phi[:,nonZ]=0, then z=x Phi[:,Z]
    nonZ=[i for i in range(23) if i not in Zidx]
    A=(Phi[:,nonZ].T) % p  # cols nonZ equations on x
    ns=M.nullspace_mod(A,p)  # rows x (14)
    # compute z = x @ Phi[:,Z]
    if len(ns)==0:
        return np.zeros((0,9),dtype=np.int64)
    Z=ns @ Phi[:,Zidx] % p
    return M.rref_mod(Z,p)[0]

def precompute_SZ(p):
    planes=M.rref_planes(p)
    S=[S_L_Z(np.array(U),p) for U in planes]
    return planes,S

def inter_dim(WZ,S,p):
    # WZ 3x9 rows basis (or r x9), S s x9; intersection dim = rank(W)+rank(S)-rank(vstack)
    return M.rank_mod(WZ,p)+M.rank_mod(S,p)-M.rank_mod(np.vstack([WZ,S]),p)

def allbad_Z(WZ,p,planes=None,S=None):
    WZ=np.array(WZ,dtype=np.int64)%p
    if S is None:
        planes,S=precompute_SZ(p)
    dims=[]
    for U,s in zip(planes,S):
        d=inter_dim(WZ,s,p)
        dims.append(d)
        if d<1: return False,dims,U
    return True,dims,None

def rand_subspace(dim,N,p,rng):
    while True:
        A=np.array([[rng.randrange(p) for _ in range(N)] for _ in range(dim)],dtype=np.int64)%p
        B=M.rref_mod(A,p)[0]
        if len(B)==dim:
            return B
