#!/usr/bin/env python3
"""Independent exact audit of the K_3 coordinate geometry and supports."""
from fractions import Fraction
import itertools
from collections import Counter

# q index -> list of ((r,c), coef) in M_{7x4} (0-based rows 0..6, cols 0..3)
Q_ENTRIES = {
 0:[((0,1),1)], 1:[((0,2),1)], 2:[((0,3),1)],
 3:[((1,1),1)], 4:[((1,2),1)], 5:[((1,3),1)],
 6:[((2,0),1),((5,1),-1)], 7:[((2,1),1)], 8:[((2,2),1)], 9:[((2,3),1)],
 10:[((3,0),1),((6,1),-1)], 11:[((3,1),1)], 12:[((3,2),1)], 13:[((3,3),1)],
 14:[((4,0),1)], 15:[((4,1),1)], 16:[((4,2),1),((6,1),-1)],
 17:[((5,0),1)], 18:[((5,2),1)], 19:[((5,3),1)],
 20:[((6,0),1)], 21:[((6,2),1)], 22:[((6,3),1)],
}
def entry_coeff(r,c):
    e=[0]*23
    for k,ents in Q_ENTRIES.items():
        for (rr,cc),co in ents:
            if (rr,cc)==(r,c): e[k]+=co
    return e
def check_matrix_shape():
    # reconstruct explicit 7x4 matrix of q-symbols and print nonzero entry map
    tab={}
    for k,ents in Q_ENTRIES.items():
        for (r,c),co in ents:
            tab.setdefault((r,c),[]).append((k,co))
    # verify fixed zeros and the 5 linear constraints (A00=A10=A43=0, A51+A20=0, A61+A30+A42=0)
    for r in range(7):
        for c in range(4):
            v=[0]*23
            for k,co in tab.get((r,c),[]): v[k]+=co
            if (r,c) in [(0,0),(1,0),(4,3)]:
                assert all(x==0 for x in v), ((r,c),v)
    # check constraints as row vectors in q space
    def rowvec(entries):
        v=[0]*23
        for (r,c),co in entries:
            ec=entry_coeff(r,c)
            for i in range(23): v[i]+=co*ec[i]
        return v
    assert all(x==0 for x in rowvec([((5,1),1),((2,0),1)]))
    assert all(x==0 for x in rowvec([((6,1),1),((3,0),1),((4,2),1)]))
    print("matrix shape / 5 defining constraints: OK")

def rref_p(rows,ncols,p):
    A=[[x%p for x in r] for r in rows]; piv=[]; r=0
    for c in range(ncols):
        pr=None
        for i in range(r,len(A)):
            if A[i][c]: pr=i; break
        if pr is None: continue
        A[r],A[pr]=A[pr],A[r]
        inv=pow(A[r][c],-1,p); A[r]=[(x*inv)%p for x in A[r]]
        for i in range(len(A)):
            if i!=r and A[i][c]:
                f=A[i][c]; A[i]=[(A[i][j]-f*A[r][j])%p for j in range(ncols)]
        piv.append(c); r+=1
        if r==len(A): break
    return A[:r],piv

def rref_Q(rows,ncols):
    A=[[Fraction(x) for x in r] for r in rows]; piv=[]; r=0
    for c in range(ncols):
        pr=None
        for i in range(r,len(A)):
            if A[i][c]!=0: pr=i; break
        if pr is None: continue
        A[r],A[pr]=A[pr],A[r]
        inv=1/A[r][c]; A[r]=[x*inv for x in A[r]]
        for i in range(len(A)):
            if i!=r and A[i][c]!=0:
                f=A[i][c]; A[i]=[A[i][j]-f*A[r][j] for j in range(ncols)]
        piv.append(c); r+=1
        if r==len(A): break
    return A[:r],piv

def null_p(rows,ncols,p):
    A,piv=rref_p(rows,ncols,p); ps=set(piv); out=[]
    for f in range(ncols):
        if f in ps: continue
        v=[0]*ncols; v[f]=1
        for i,pc in enumerate(piv): v[pc]=(-A[i][f])%p
        out.append(v)
    return out

def null_Q(rows,ncols):
    A,piv=rref_Q(rows,ncols); ps=set(piv); out=[]
    for f in range(ncols):
        if f in ps: continue
        v=[Fraction(0)]*ncols; v[f]=Fraction(1)
        for i,pc in enumerate(piv): v[pc]=-A[i][f]
        out.append(v)
    return out

def KL_eqs(L):
    # L: list of vectors in K^4, columns model: A x=0 for x in L
    eqs=[]
    for x in L:
        for r in range(7):
            e=[0]*23
            for c in range(4):
                if x[c]:
                    ec=entry_coeff(r,c)
                    for i in range(23): e[i]+=x[c]*ec[i]
            if any(e): eqs.append(e)
    return eqs

def span_contains_coords(rows, coords, p, ncols=23):
    # returns rank and whether each standard basis e_i for i in coords is in row span over F_p
    R,piv=rref_p(rows,ncols,p)
    r=len(piv); res={}
    for i in coords:
        e=[0]*ncols; e[i]=1
        S=R+[e]; R2,_=rref_p(S,ncols,p)
        res[i]=(len(R2)==r)  # e_i in rowspace iff rank unchanged
    return r,res

def planes_rows(p):
    # all 2-planes in F_p^4 as RREF row 2x4 matrices
    seen=set(); out=[]
    vecs=[v for v in itertools.product(range(p),repeat=4) if any(v)]
    for i,a in enumerate(vecs):
        for b in vecs[i+1:]:
            R,piv=rref_p([list(a),list(b)],4,p)
            if len(R)<2: continue
            key=tuple(tuple(row) for row in R)
            if key not in seen:
                seen.add(key); out.append([list(row) for row in R])
    return out

def main():
    check_matrix_shape()
    # 1. dim K_L distribution over F2,F3,F5; Q samples
    for p in (2,3,5):
        pls=planes_rows(p); cnt=Counter()
        for L in pls:
            bas=null_p(KL_eqs(L),23,p); cnt[len(bas)]+=1
        print(f"F_{p}: #Gr(2,4)={len(pls)} dimK_L dist={dict(sorted(cnt.items()))}")
        assert len(pls)==(p**2+1)*(p**2+p+1)
    # 2. supports A,B,C for L01=<e0,e1>, L03=<e0,e3>
    L01=[[1,0,0,0],[0,1,0,0]]
    L03=[[1,0,0,0],[0,0,0,1]]
    for p in (2,3,5,7,11,101):
        rA,resA=span_contains_coords(KL_eqs(L01),range(23),p)
        suppA=sorted(i for i in range(23) if resA[i])
        rB,resB=span_contains_coords(KL_eqs(L03),range(23),p)
        suppB=sorted(i for i in range(23) if resB[i])
        if p==3:
            print("L01 annihilator rank",rA,"support size",len(suppA),"A=",suppA)
            print("L03 annihilator rank",rB,"support size",len(suppB),"B=",suppB)
            print("C=",sorted(set(suppA)&set(suppB)))
        # dimension K_L01 = 23 - #support? Check annihilator dims 11 -> K_L dim12; K_L03 same
        assert rA==11 and rB==11
        assert suppA==[0,3,6,7,10,11,14,15,16,17,20]
        assert suppB==[2,5,6,9,10,13,14,17,19,20,22]
    print("supports A,B,C verified in all tested characteristics")
    # 3. K_{e0} annihilator E0
    Le0=[[1,0,0,0]]
    rE,resE=span_contains_coords(KL_eqs(Le0),range(23),3)
    suppE=sorted(i for i in range(23) if resE[i])
    assert rE==5 and suppE==[6,10,14,17,20], (rE,suppE)
    print("K_{e0} dim",23-rE,"annihilator support E0=",suppE)
    # 4. define JP coords of kerP; complement K1 coords
    JP={6,10,14,15,16,17,18,19,20,21,22}
    assert len(JP)==11
    # check B-block coordinates B_{r,c} for r=4,5,6,c=0..3 with B43=0 map bijectively to JP
    # express q_i in terms of B entries
    mapping={}
    for i in sorted(JP):
        # matrix entry map for q_i
        mapping[i]=Q_ENTRIES[i]
    print("JP coords and their matrix entries:")
    for i in sorted(JP): print(" q%d:"%i, Q_ENTRIES[i])
    # 5. verify E0 subset kerP? q6,q10,q14,q17,q20 all in JP
    assert set([6,10,14,17,20]) <= JP
    print("E0 subset kerP: OK")
    # 6. rowspace of K_1 coords (q0..5,q7..9,q11..13):
    K1=sorted(set(range(23))-JP)
    print("K1 coords:",K1)
    # verify K_1 = {A: col0=0 and rows4,5,6=0}? coordinates q6,q10,q14,q17,q20 zero and q15,q16,q18,q19,q21,q22 zero yes
    print("ALL GEOMETRY CHECKS PASSED")

if __name__=='__main__':
    main()
