# GF(4) arithmetic: elements 0,1,2,3 with bits (a0,a1), t=2, t^2=t+1=3
def add(a,b): return a^b
def mul(a,b):
    # multiply polynomials mod t^2+t+1
    a0,a1=a&1,(a>>1)&1; b0,b1=b&1,(b>>1)&1
    c0=(a0*b0 ^ a1*b1)&1
    c1=(a0*b1 ^ a1*b0 ^ a1*b1)&1
    return c0 | (c1<<1)
INV={1:1,2:3,3:2}
def inv(a): return INV[a]
def f4_rref(rows,ncols):
    A=[[x&3 for x in row] for row in rows]
    piv=[]; r=0
    for c in range(ncols):
        pr=None
        for i in range(r,len(A)):
            if A[i][c]: pr=i; break
        if pr is None: continue
        A[r],A[pr]=A[pr],A[r]
        iv=inv(A[r][c]); A[r]=[mul(x,iv) for x in A[r]]
        for i in range(len(A)):
            if i!=r and A[i][c]:
                fac=A[i][c]
                A[i]=[A[i][j]^mul(fac,A[r][j]) for j in range(ncols)]
        piv.append(c); r+=1
        if r==len(A): break
    return A[:r],piv
def f4_rank(rows,ncols): return len(f4_rref(rows,ncols)[0])
def f4_nullspace(rows,ncols):
    A,piv=f4_rref(rows,ncols)
    pivset=set(piv); out=[]
    for fc in range(ncols):
        if fc in pivset: continue
        v=[0]*ncols; v[fc]=1
        for i,pc in enumerate(piv):
            # A[i][pc]=1, equation x_pc + sum A[i][fc] x_fc=0 => x_pc = A[i][fc]*x_fc (char2)
            v[pc]=A[i][fc]
        out.append(v)
    return out

# K3 equations in q coords over F4 (integer coeffs mod characteristic2? coefficients from K_3 are 0,±1 -> in F4, -1=1)
q_of_pos={(0,1):0,(0,2):1,(0,3):2,(1,1):3,(1,2):4,(1,3):5,(2,0):6,(2,1):7,(2,2):8,(2,3):9,(3,0):10,(3,1):11,(3,2):12,(3,3):13,(4,0):14,(4,1):15,(4,2):16,(5,0):17,(5,2):18,(5,3):19,(6,0):20,(6,2):21,(6,3):22}
# note in char2 -q6 = q6, -q10-q16=q10+q16. Entry maps over F4 (coeff1 all since -1=1)
fixed_f4={(0,0):{},(1,0):{},(4,3):{},(5,1):{6:1},(6,1):{10:1,16:1}}
def entry4(r,c):
    if (r,c) in q_of_pos: return {q_of_pos[(r,c)]:1}
    return fixed_f4[(r,c)]
def eqs_lam_f4(lam):
    rows=[]
    for r in range(7):
        row=[0]*23
        for c in range(4):
            lc=lam[c]%4
            if lc:
                for k,val in entry4(r,c).items():
                    row[k]^=mul(lc,val%4)
        if any(row): rows.append(row)
    return rows
def enumerate_gr24_f4():
    import itertools
    vecs=[v for v in itertools.product(range(4),repeat=4) if any(v)]
    seen={}
    for i,a in enumerate(vecs):
        for b in vecs[i+1:]:
            R,piv=f4_rref([list(a),list(b)],4)
            if len(R)!=2: continue
            key=tuple(tuple(row) for row in R)
            if key not in seen: seen[key]=[list(R[0]),list(R[1])]
    return list(seen.values())
def KL_basis_f4(plane):
    rows=[]
    for lam in plane: rows += eqs_lam_f4(lam)
    return f4_nullspace(rows,23)
if __name__=='__main__':
    P=enumerate_gr24_f4()
    print("planes F4",len(P))
    KL=[KL_basis_f4(L) for L in P]
    from collections import Counter
    print("dims",Counter(len(b) for b in KL))
    # average support count (nonzero entries)
    supp=[]
    for b in KL:
        for v in b: supp.append(sum(1 for x in v if x))
    print("basis vectors",len(supp),"avg support",sum(supp)/len(supp),"max",max(supp))
