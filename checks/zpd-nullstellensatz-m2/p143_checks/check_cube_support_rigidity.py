#!/usr/bin/env python3
"""Exact finite checks for CubeSupportRigidity.lean."""
from itertools import permutations, combinations, product
from collections import defaultdict

def matchings(m,t):
    edges=[(i,i+1) for i in range(m-1)]
    out=[]
    for es in combinations(edges,t):
        used=[x for e in es for x in e]
        if len(set(used))==2*t:
            out.append(es)
    return out

def flip(w,e):
    w=list(w);i,j=e;w[i],w[j]=w[j],w[i];return tuple(w)

def cube(m,es,base):
    ans={}
    for mask in range(1<<len(es)):
        w=base;sgn=1
        for i,e in enumerate(es):
            if (mask>>i)&1:
                w=flip(w,e);sgn=-sgn
        ans[w]=sgn
    return ans

def check(m,t):
    groups=defaultdict(list)
    for es in matchings(m,t):
        for base in permutations(range(m)):
            c=cube(m,es,base)
            groups[frozenset(c)].append((es,base,c))
    pairs=0
    for support,cs in groups.items():
        assert len(support)==2**t
        ref=cs[0][2]
        for es,base,c in cs[1:]:
            pairs+=1
            ratios={c[w]*ref[w] for w in ref}
            assert len(ratios)==1,(m,t,es,base,ratios)
        # Exact signed expansion check modulo two distinct primes.
        for p in (101,103):
            coeff=[(3*i+1)%p for i in range(len(cs))]
            es0,base0,ref=cs[0]
            total=defaultdict(int)
            for a,(_,_,c) in zip(coeff,cs):
                for w,s in c.items(): total[w]=(total[w]+a*s)%p
            scalar=0
            for a,(_,_,c) in zip(coeff,cs):
                r=next(iter({c[w]*ref[w] for w in ref}))
                scalar=(scalar+a*r)%p
            for w in ref:
                assert total[w]==(scalar*ref[w])%p,(m,t,p,w)
    print(f'CUBE SUPPORT RIGIDITY OK m={m} t={t} cubes={sum(map(len,groups.values()))} supportClasses={len(groups)} pairs={pairs}')
    return sum(map(len,groups.values())),len(groups),pairs

totals=[check(m,t) for m,t in ((4,2),(5,2),(6,2),(6,3))]
print('ALL CUBE SUPPORT CHECKS OK',totals)
