import numpy as np, random
import modtools as M, zmod as Z

def class_coords_from_matrix(Mx,p):
    # represent class of 7x4 matrix in K3^* free-position coords dual q: M is a representative matrix; need w coords s.t. <w,q(A)>=tr(M^T A) for A in K3.
    # Since q_i are free-position entries of A, choose representative M with entries only at free positions: w_i=M_{free_i}; adding E changes? In quotient M/E unique? Free-position projection of M gives class coordinates? Check E has entries at pivot positions col0 etc overlaps free positions: E20+E51 has (5,1) which is not free (q6 free at (2,0), row5 col1 not free), E30+E42+E61 has (4,2) which is free q16! Pivot positions? free_positions list includes (4,2) q16 and (5,1) no. Hmm quotient coordinates: M/E; choose E basis to eliminate non-free entries? In hits_f5 representation A_from_q(q) has q entries duplicated with signs at non-free. For class w, pairing trace(M^T A(q)) = Σ M_ij A_ij(q). This equals linear in q with coefficients w_k = derivative. For free position k at (i,j), A_ij=q_k plus possibly other entries where A_from_q has -q_k at (i',j'); so w_k = M_{i,j} - M_{i',j'} for paired positions, else M_i,j. Need formula.
    # Easier: compute w_k = tr(M^T basis_A_k) where basis_A_k=A_from_q(e_k) (primal matrix). Because pairing <M,A>=tr(M^T A)=Σ M_ij A_ij; if A=Σ q_k A_k then =Σ q_k tr(M^T A_k); so w_k=tr(M^T A_k).
    w=np.zeros(23,dtype=int)
    for k,Ak in enumerate(M.BASIS_A):
        w[k]=int(np.sum(Mx*Ak)%p)
    return w%p

def free_mat_from_w(w,p):
    # canonical representative M(w)? Use our zsettools qmat free position entries? But pairing tr(M^T A) with A=A_from_q: ~ check.
    fp=[(0,1),(0,2),(0,3),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(5,0),(5,2),(5,3),(6,0),(6,2),(6,3)]
    Mx=np.zeros((7,4),dtype=int)
    for k,(i,j) in enumerate(fp): Mx[i,j]=int(w[k])%p
    return Mx

def tensor_W(c,H,p):
    # c len7, H 3x4 rows hyperplane basis; W classes span c⊗h
    H=np.array(H,dtype=int)%p
    W=[]
    for h in H:
        Mx=np.outer(c%p,h%p)%p
        W.append(class_coords_from_matrix(Mx,p))
    return np.array(W,dtype=int)%p

def K_H_equations(sig,p):
    # K_H={A in K3: A(v)=0 for v in H=ker sig}
    Hbas=M.nullspace_mod(np.array(sig,dtype=int).reshape(1,4),p)
    cols=[]
    for Mq in M.BASIS_A:
        vals=[]
        for v in Hbas:
            vals.extend((Mq@v)%p)
        cols.append(vals)
    PhiH=np.array(cols,dtype=np.int64).T%p
    KH=M.nullspace_mod(PhiH,p)
    return KH,Hbas

def V_H_matrix(sig,p):
    KH,Hbas=K_H_equations(sig,p)
    return KH,Hbas

def intersection_WVH(W,sig,p):
    KH,Hbas=V_H_matrix(sig,p)
    # w∈V_H iff w·q=0 for all q in rowspace KH => w in rowspace(KH)? Wait annihilator of KH in dual: if KH rows basis of K_H⊂K3(q), then V_H={w: w·q=0 ∀q∈KH} = rowspace(KH)? dimension KH should21? Let's see nullspace of PhiH dim? PhiH21x23 rank? KH dim? print
    # Earlier mistake: K_H dim? condition A|_H=0 21 eq on q dim23 -> kernel dim2? Wait A maps K4->K7; A|_H=0 means 7×3=21 eq rank maybe21 -> KH dim2? But K_3 dim23; yes dim2. Then annihilator V_H codim2 dim21; matrix of equations KH is 2x23 -> rowspace dim2? Wait V_H = {w: w·q=0 for q in 2-dim KH} has codim2, so V_H is 21-dim not rowspace KH (rowspace KH=2-dim); it's nullspace of KH (as equations w·q_i=0)! Yes V_H = nullspace_mod(KH,p) (21x23 basis).
    VH=M.nullspace_mod(KH,p)
    # W∩V_H: coefficients x (3) with xW in rowspace(VH) => x W = y VH
    A=np.hstack([W.T, (-VH.T)%p])%p
    ns=M.nullspace_mod(A,p)
    xs=ns[:,:3] if len(ns) else np.zeros((0,3),dtype=int)
    return M.rref_mod(xs,p)[0],KH,VH,Hbas

if __name__=='__main__':
    p=5; rng=random.Random(123)
    c=np.array([1,2,3,4,0,2,1])%p
    H=np.array([[1,0,0,0],[0,1,0,0],[0,0,1,0]])%p # hyperplane x3=0? contains coordinate axes -> not clean but W generic
    W=tensor_W(c,H,p)
    # check W not subset Z: project? test random clean sig
    sig=np.array([1,1,1,1])%p
    B,KH,VH,Hbas=intersection_WVH(W,sig,p)
    print('KH dim',len(KH),'VH rows',VH.shape,'dim W∩VH',len(B))
    # Check U=c'⊗V by finding two reps in K7⊗H
    if len(B)==2:
        U=(B@W)%p
        # convert each class w to unique representative rows in H: solve E adjustment phi_sig cancellation
        # compute phi_sig(E) and phi_sig(M(w))
        def phi(v): return (np.array(v)%p @ sig)%p
        # build E matrices
        E=[]
        for sp in [[(0,0,1)],[(1,0,1)],[(4,3,1)],[(2,0,1),(5,1,1)],[(3,0,1),(4,2,1),(6,1,1)]]:
            A=np.zeros((7,4),dtype=int)
            for i,j,vv in sp: A[i,j]=vv
            E.append(A%p)
        phiE=np.array([(A@sig)%p for A in E]).T%p #7x5
        reps=[]
        for w in U:
            Mw=free_mat_from_w(w,p)
            rhs=(-(Mw@sig))%p
            aug=np.hstack([phiE, rhs.reshape(-1,1)])%p
            R,pivs=M.rref_mod(aug,p)
            if 5 in pivs: print('no adjust'); continue
            coef=np.zeros(5,dtype=int)
            for ri,pc in enumerate(pivs):
                if pc<5: coef[pc]=R[ri,5]
            rep=Mw.copy()
            for j in range(5): rep=(rep+coef[j]*E[j])%p
            assert np.all((rep@sig)%p==0)
            reps.append(rep)
        if len(reps)==2:
            # express rows in H coordinates; compute ratio pattern: for each row i, reps[0][i] and reps[1][i] proportional to fixed v1,v2
            print('rep0 rows\n',reps[0]); print('rep1 rows\n',reps[1])
            # check existence c vector and V basis via row ratios
