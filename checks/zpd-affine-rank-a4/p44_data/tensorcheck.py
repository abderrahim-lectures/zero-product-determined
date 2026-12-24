import numpy as np, itertools
import modtools as M

# build E basis in M7x4
def E_mats():
    specs=[[(0,0,1)],[(1,0,1)],[(4,3,1)],[(2,0,1),(5,1,1)],[(3,0,1),(4,2,1),(6,1,1)]]
    out=[]
    for sp in specs:
        A=np.zeros((7,4),dtype=np.int64)
        for i,j,v in sp: A[i,j]=v
        out.append(A)
    return out
E_=E_mats()

def class_basis_mats_W(Wcoords,p):
    free_positions=[(0,1),(0,2),(0,3),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(5,0),(5,2),(5,3),(6,0),(6,2),(6,3)]
    mats=[]
    for w in Wcoords:
        A=np.zeros((7,4),dtype=np.int64)
        for k,(i,j) in enumerate(free_positions):
            A[i,j]=int(w[k])%p
        mats.append(A%p)
    return mats

def V_basis(EplusW,p):
    rows=[]
    for A in E_: rows.append(A.reshape(28)%p)
    for A in EplusW: rows.append(A.reshape(28)%p)
    R=M.rref_mod(np.array(rows,dtype=np.int64),p)[0]
    return R

def kernel_h_dim_for_c(Vbasis,c,p):
    # c 7-vector; map h (4) -> c⊗h vec 28. Check all in Vb.
    # matrix of c⊗h coordinates: 28x4
    Mmat=np.zeros((28,4),dtype=np.int64)
    for i in range(7):
        for j in range(4):
            Mmat[i*4+j,j]=c[i]
    # need count h with Mmat h in rowspace Vb. Vb r x28 basis. Build projection to quotient? solve existence y: Mmat h = y Vb
    # rowspace Vb nullspace N (28 x (28-r)); condition N^T Mmat h=0
    N=M.nullspace_mod(Vbasis,p)  # k x28
    C=(N @ Mmat)%p  # k x4
    ker=M.nullspace_mod(C,p) if len(C)>0 else np.eye(4,dtype=int)
    return len(ker)  # nullspace dimension (basis rows)

def find_tensor_in_V(Wcoords,p,c_list=None):
    EplusW=class_basis_mats_W(Wcoords,p)
    Vb=V_basis(EplusW,p)
    if c_list is None:
        # enumerate projective c
        c_list=[]
        for idx in range(7):
            for rest in itertools.product(range(p),repeat=7-idx-1):
                if idx==0 or True:
                    c=[0]*7; c[idx]=1
                    for k,val in enumerate(rest): c[idx+1+k]=val
                    c_list.append(np.array(c,dtype=np.int64))
        # this includes duplicates but okay for p=5 19531
    found=[]
    for c in c_list:
        if kernel_h_dim_for_c(Vb,c,p)>=3:
            found.append(c%p)
            if len(found)>=5: break
    return Vb,found
