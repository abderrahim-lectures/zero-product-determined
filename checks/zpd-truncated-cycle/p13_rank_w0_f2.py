#!/usr/bin/env python3
"""Random exact sampling of W_0(B_q) over F2 using bit-packed Gaussian elimination.
Stops when rank reaches target=dim ker T -1 (then exact by m8 theorem bound)."""
import random, sys, time

def build_prod_tables(q):
    n=q*(q+1)
    # left mult by basis e_a: maps b -> prod[a][b] or -1
    # basis idx = r*q+i
    L=[[-1]*n for _ in range(n)]; R=[[-1]*n for _ in range(n)]
    for i in range(q):
        for r in range(q+1):
            a=r*q+i
            for j in range(q):
                for s in range(q+1):
                    b=s*q+j
                    if j==(i+r)%q and r+s<=q:
                        t=(r+s)*q+i
                        L[a][b]=t; R[b][a]=t  # R? yx term prod[b][a]
    return L,R

def kernel_basis_f2(rows,n):
    # rows list int bitmask length n; return basis vectors bitmask of {y: dot(row,y)=0}? 
    # Easier row-reduce equations matrix over variables bits. Represent each equation as coeff mask.
    # Gaussian on rows to RREF-pivot basis; then construct nullspace.
    piv={} # pivot bit -> row mask
    for v in rows:
        while v:
            p=v.bit_length()-1
            if p in piv:
                v ^= piv[p]
            else:
                piv[p]=v
                break
    # Reduce pivot rows upward to RREF (pivot bit p, eliminate p from other rows)
    ps=sorted(piv.keys())
    # rows already have highest bit pivot; eliminate pivot from lower? For nullspace systematic:
    # We have row echelon with pivots high bits, each row may include lower free bits.
    # Nonpivot variables free. For each free f, set f=1, solve pivots increasing? Since row pivot p includes bits <p, solve from low pivot to high? equation Y_p + sum lower coeff =0 so p = sum lower.
    free=[f for f in range(n) if f not in piv]
    basis=[]
    for f in free:
        y=1<<f
        for p in sorted(piv.keys()):
            row=piv[p]
            # row has pivot p and bits <p; value of sum of lower bits in y
            # dot(row,y_without_p) parity
            if ((row & ~(1<<p)) & y).bit_count() & 1:
                y |= (1<<p)
        basis.append(y)
    return basis

def op_masks_f2(x,n,L,R):
    # nonzero bits of x list
    xs=[a for a in range(n) if (x>>a)&1]
    rows=[]
    # xy=0 equations: for each output k row of coefficients y_b: sum_{a in x} prod[a][b] at k
    eqL=[0]*n
    for a in xs:
        La=L[a]
        for b in range(n):
            t=La[b]
            if t>=0: eqL[t] ^= (1<<b)
    # yx=0: sum_b y_b prod[b][a]
    eqR=[0]*n
    for a in xs:
        # prod[b][a] =? L? table R[b][a]
        for b in range(n):
            t=L[b][a]
            if t>=0: eqR[t] ^= (1<<b)
    return eqL+eqR

def add_span(basis, v):
    # basis dict pivot bit->vector over n² bits, reduced echelon
    while v:
        p=v.bit_length()-1
        if p in basis: v ^= basis[p]
        else: basis[p]=v; return True
    return False

def main(q, trials=2000, seed=1, p2=True):
    n=q*(q+1); n2=n*n
    L,R=build_prod_tables(q)
    target_ker=None
    # target = n^2 - rankT. Compute rankT over F2 from product maps.
    Trows=[]
    for a in range(n):
        for b in range(n):
            # T(e_a tensor e_b) = (prod[a][b], prod[b][a]) => basis vectors in 2n bits, but need span rank of T images dimension? rankT = dim span of image vectors.
            pass
    # Better rank of T map matrix 2n x n^2 rows: rank of row? Build columns as images in 2n, rank of set.
    imgs=[]
    for a in range(n):
        for b in range(n):
            t1=L[a][b]; t2=L[b][a]
            v=0
            if t1>=0: v ^= 1<<t1
            if t2>=0: v ^= 1<<(n+t2)
            imgs.append(v)
    # rank of span imgs over 2n bits
    tb={}
    for v in imgs:
        w=v
        while w:
            p=w.bit_length()-1
            if p in tb: w^=tb[p]
            else: tb[p]=w; break
    rankT=len(tb); target=n2-rankT-1
    print(f"q={q} n={n} rankT={rankT} kerT={n2-rankT} target W0<= {target}",flush=True)
    basis={}; pairs=0; t0=time.time()
    rng=random.Random(seed)
    for tr in range(trials):
        # random x; occasionally sparse
        if tr%5==0:
            x=rng.getrandbits(n)
        else:
            x=rng.getrandbits(n)
        if x==0: continue
        eqs=op_masks_f2(x,n,L,R)
        kb=kernel_basis_f2(eqs,n)
        for y in kb:
            if y==0: continue
            pairs+=1
            # tensor bitmask x*y: bits a*n+b for a in x,b in y
            v=0
            xs=[a for a in range(n) if (x>>a)&1]
            ys=[b for b in range(n) if (y>>b)&1]
            # build faster via precomputed? n<=42, pairs maybe few thousand; okay
            for a in xs:
                for b in ys:
                    v |= 1<<(a*n+b)
            add_span(basis,v)
        if len(basis)>=target:
            print(f"REACHED target {target} at tr={tr} pairs={pairs} time={time.time()-t0:.2f}")
            return target
        if tr%100==0:
            print(f"tr={tr} pairs={pairs} rank={len(basis)} time={time.time()-t0:.2f}",flush=True)
    print(f"FINAL rank={len(basis)} target={target} pairs={pairs} time={time.time()-t0:.2f}")
    return len(basis)

if __name__=='__main__':
    q=int(sys.argv[1]); trials=int(sys.argv[2]) if len(sys.argv)>2 else 5000
    main(q,trials)
