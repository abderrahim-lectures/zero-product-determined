#!/usr/bin/env python3
"""Audit of pi(X)=Y\\E for bottom 3x4 block B (11 coords B03=0).
B entries indexed rows 0..2 (original rows 4,5,6), cols 0..3.
B-space conditions: B[0][3]=0.
B = [[a,b,c,0],[d,e,f,g],[h,i,j,k]]
q-relations: a=q14,b=q15,c=q16,d=q17,e=-q6,f=q18,g=q19,h=q20,i=-q10-q16,j=q21,k=q22.
E = {rank B=2, first col (a,d,h)=0, and (e != 0 or i+c != 0)}
(note e=B[1][1]=-q6, i+c=B[2][1]+B[0][2]=-q10).
"""
import itertools
from geometry_audit import rref_p, null_p

def rank_p(M,p):
    if not M: return 0
    return len(rref_p(M,len(M[0]),p)[0])

def B_to_q(B):
    # returns q vector in K_3 for a chosen canonical top completion? We only need bottom entries
    # top entries q0..5,q7..9,q11..13 set 0; q6=-e, q10=-(i+c)
    a,b,c=B[0]; d,e,f,g=B[1]; h,i,j,k=B[2]
    q=[0]*23
    q[6]=(-e)%P; q[10]=(-(i+c))%P
    q[14]=a%P; q[15]=b%P; q[16]=c%P
    q[17]=d%P; q[18]=f%P; q[19]=g%P
    q[20]=h%P; q[21]=j%P; q[22]=k%P
    return q

def bottom(B):
    return [row[:] for row in B]

def in_YE(B,p):
    rk=rank_p(B,p)
    if rk>2: return False # in Y
    if rk==2 and B[0][0]%p==0 and B[1][0]%p==0 and B[2][0]%p==0:
        if (B[1][1]%p)!=0 or (B[2][1]+B[0][2])%p!=0:
            return False # in E
    return True

def extension_exists(B,p,planes=None):
    """Does there exist A in K_3 rank<=2 with bottom rows B?
    Equivalent: exists 2-plane U in K^4 containing rowspace(B) and top rows r0..r3 in U
    satisfying r0[0]=0, r1[0]=0, r2[0]=-B11, r3[0]=-(B21+B02)."""
    rkB=rank_p(B,p)
    if rkB>2: return False
    # constraints row i first coordinate
    rhs=[0,0,(-B[1][1])%p, (-(B[2][1]+B[0][2]))%p]
    # candidate U: if rkB==2 unique rowspace(B); if <=1 all 2-planes containing rowspace(B)
    if rkB==0:
        return True  # A=0 extends B=0 and satisfies all K_3 constraints
    if rkB==2:
        Ubase=rref_p(B,4,p)[0]
        return check_U(Ubase,rhs,p)
    else:
        # collect distinct spans of rowspace(B) + extra vector
        base=rref_p([r for r in B if any(r)],4,p)[0]
        seen=set()
        vecs=[v for v in itertools.product(range(p),repeat=4) if any(v)]
        for v in vecs:
            rows=base+[list(v)]
            R,piv=rref_p(rows,4,p)
            if len(R)!=2: continue
            key=tuple(tuple(r) for r in R)
            if key in seen: continue
            seen.add(key)
            if check_U([list(r) for r in R],rhs,p):
                return True
        return False

def check_U(Ubase,rhs,p):
    """Existence of r0..r3 in U=span(Ubase) with first coord prescribed rhs[i].
    Since rows independent, each r = sum c_t u_t; first coordinate linear map L: F_p^d -> F_p.
    Need rhs[i] in image of L for each i (no coupling between i)."""
    img=set()
    d=len(Ubase)
    # if d=2 enumerate all p^2 combos of basis
    for coeffs in itertools.product(range(p),repeat=d):
        val=0
        for c,u in zip(coeffs,Ubase):
            val=(val+c*u[0])%p
        img.add(val)
    return all(r%p in img for r in rhs)

def verify(p):
    global P; P=p
    # enumerate B-space (11 free entries) for p=2,3 (p=3 177147)
    free_pos=[(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(2,3)]
    planes=None
    mism=0; cntY=0; cntYE=0; cntExt=0; n=0
    for vals in itertools.product(range(p),repeat=11):
        B=[[0]*4 for _ in range(3)]
        for (r,c),v in zip(free_pos,vals): B[r][c]=v
        # B[0][3]=0
        n+=1
        inYE=in_YE(B,p)
        ext=extension_exists(B,p)
        if inYE: cntYE+=1
        if ext: cntExt+=1
        if inYE!=ext:
            mism+=1
            if mism<10: print("MISMATCH",p,B,"Y\\E",inYE,"ext",ext)
    print(f"p={p}: checked {n} B; |Y\\E|={cntYE}; |extendable|={cntExt}; mismatches={mism}")
    assert mism==0

if __name__=='__main__':
    verify(2)
    verify(3)
    print("pi(X)=Y\\E exhaustively verified over F_2 and F_3")
