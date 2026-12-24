import numpy as np, random, itertools
import modtools as M, zmod as Z, verify_z as V

def primal_from_q(q,p):
    q=np.array(q,dtype=np.int64)%p
    A=np.zeros((7,4),dtype=np.int64)
    A[0,1]=q[0];A[0,2]=q[1];A[0,3]=q[2]
    A[1,1]=q[3];A[1,2]=q[4];A[1,3]=q[5]
    A[2,0]=q[6];A[2,1]=q[7];A[2,2]=q[8];A[2,3]=q[9]
    A[3,0]=q[10];A[3,1]=q[11];A[3,2]=q[12];A[3,3]=q[13]
    A[4,0]=q[14];A[4,1]=q[15];A[4,2]=q[16]
    A[5,0]=q[17];A[5,1]=-q[6];A[5,2]=q[18];A[5,3]=q[19]
    A[6,0]=q[20];A[6,1]=-q[10]-q[16];A[6,2]=q[21];A[6,3]=q[22]
    return A%p

def eval_q_on_W(q,WZ_embed,p):
    # WZ_embed is 3x23 q-coordinate vectors in K3^*; q vector length23 primal coord; pairing dot
    return (np.array(WZ_embed)%p @ np.array(q)%p)%p

def WZ_to_23(WZ,p):
    W=np.zeros((3,23),dtype=np.int64)
    Zidx=[0,1,2,3,4,5,14,15,16]
    for i in range(3):
        for k,idx in enumerate(Zidx): W[i,idx]=WZ[i,k]%p
    return W

def lift_K0(WZ,phi,p):
    # W rows basis, phi values 3. K=0: find lambda on a,b matching phi
    W=np.array(WZ,dtype=np.int64)%p
    # matrix M=W[:,0:6] (3x6); find q06 row? want q06 @ M.T? sum_j q_j W[i,j]=phi_i -> M @ q06 = phi
    M6=W[:,0:6]%p
    # solve M6 q=phi
    Aug=np.hstack([M6, np.array(phi,dtype=np.int64).reshape(3,1)])%p
    R,pivs=M.rref_mod(Aug,p)
    assert 6 not in pivs, 'inconsistent K0'
    q6=np.zeros(6,dtype=np.int64)
    for ri,pc in enumerate(pivs):
        if pc<6: q6[pc]=R[ri,6]
    q=np.zeros(23,dtype=np.int64); q[:6]=q6%p
    return q

def lift_C3(WZ,phi,p):
    # W rows basis, phi values; need C iso W->c coordinates; solve c_i · l = phi_i where C rows W[:,6:9]
    W=np.array(WZ,dtype=np.int64)%p
    Cmat=W[:,6:9]%p # 3x3 rows c vectors of W basis
    # want l (3) with sum_k W[i,6+k] l_k = phi_i -> Cmat @ l=phi
    Aug=np.hstack([Cmat, np.array(phi,dtype=np.int64).reshape(3,1)])%p
    R,pivs=M.rref_mod(Aug,p)
    assert 3 not in pivs
    l=np.zeros(3,dtype=np.int64)
    for ri,pc in enumerate(pivs):
        if pc<3: l[pc]=R[ri,3]
    q=np.zeros(23,dtype=np.int64); q[14:17]=l%p
    return q

def lift_C2z(WZ,phi,p,a3,b3):
    # W basis assumed rows: first two in U (Z3), third z=(0.. q2=a3,q5=b3..)
    W=np.array(WZ,dtype=np.int64)%p
    U=W[:2,6:9]%p
    # find l in K3* with l|_U=phi[:2]; solve U @ l = phi_U
    Aug=np.hstack([U, np.array(phi[:2],dtype=np.int64).reshape(2,1)])%p
    R,pivs=M.rref_mod(Aug,p)
    assert 3 not in pivs
    l=np.zeros(3,dtype=np.int64)
    # free set0
    for ri,pc in enumerate(pivs):
        if pc<3: l[pc]=R[ri,3]
    # if only rank? U dim2 rows independent likely rank2 -> free one
    q=np.zeros(23,dtype=np.int64)
    q[14:17]=l%p
    q[10]=0; q[22]=1
    # choose lambda,mu for row0=(-lam l2,0,lam), row1=(-mu l2,0,mu)
    phi_z=int(phi[2])%p
    if a3%p!=0:
        lam=(phi_z*pow(int(a3)%p,-1,p))%p; mu=0
    else:
        lam=0; mu=(phi_z*pow(int(b3)%p,-1,p))%p
    # row0 q0=-lam*l2, q1=0, q2=lam
    q[0]=(-lam*int(l[2]))%p; q[1]=0; q[2]=lam%p
    q[3]=(-mu*int(l[2]))%p; q[4]=0; q[5]=mu%p
    return q

def lift_WR(R,lam,kap,phi,p):
    # basis WZ rows: r1, r2, q14; phi values phi1,phi2,phi3
    # solve x in K3 with r_i·x=phi_i
    Aug=np.hstack([R%p, np.array(phi[:2],dtype=np.int64).reshape(2,1)])%p
    Rr,pivs=M.rref_mod(Aug,p)
    assert 3 not in pivs
    x=np.zeros(3,dtype=np.int64)
    for ri,pc in enumerate(pivs):
        if pc<3: x[pc]=Rr[ri,3]
    q=np.zeros(23,dtype=np.int64); q[0:3]=x%p; q[14]=phi[2]%p
    return q

if __name__=='__main__':
    p=5; rng=random.Random(99)
    # test K0 random W
    for t in range(5):
        WZ=Z.rand_subspace(3,9,p,rng)
        if M.rank_mod(WZ[:,6:9],p)!=3: continue
        phi=[rng.randrange(p) for _ in range(3)]
        q=lift_K0(WZ,phi,p)
        A=primal_from_q(q,p); W23=WZ_to_23(WZ,p)
        print('K0 rankA',M.rank_mod(A,p),'eval',eval_q_on_W(q,W23,p),'phi',phi)
    # test C3
    for t in range(5):
        WZ=Z.rand_subspace(3,9,p,rng)
        if M.rank_mod(WZ[:,6:9],p)!=3: continue
        phi=[rng.randrange(p) for _ in range(3)]
        q=lift_C3(WZ,phi,p); A=primal_from_q(q,p); W23=WZ_to_23(WZ,p)
        print('C3 rankA',M.rank_mod(A,p),'eval',eval_q_on_W(q,W23,p),'phi',phi)
    # test C2z constructed
    for t in range(5):
        U=Z.rand_subspace(2,3,p,rng)
        a3=rng.randrange(1,p); b3=rng.randrange(p)
        WZ=np.zeros((3,9),dtype=int)
        WZ[0,6:9]=U[0]; WZ[1,6:9]=U[1]
        WZ[2,2]=a3; WZ[2,5]=b3
        phi=[rng.randrange(p) for _ in range(3)]
        q=lift_C2z(WZ,phi,p,a3,b3); A=primal_from_q(q,p); W23=WZ_to_23(WZ,p)
        print('C2z rankA',M.rank_mod(A,p),'eval',eval_q_on_W(q,W23,p),'phi',phi)
    # test WR
    for t in range(5):
        R=Z.rand_subspace(2,3,p,rng); lam=1; kap=2
        WZ=V.W_R_l_k(R,lam,kap,p)
        phi=[rng.randrange(p) for _ in range(3)]
        q=lift_WR(R,lam,kap,phi,p); A=primal_from_q(q,p); W23=WZ_to_23(WZ,p)
        print('WR rankA',M.rank_mod(A,p),'eval',eval_q_on_W(q,W23,p),'phi',phi)
