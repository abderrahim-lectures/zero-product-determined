#!/usr/bin/env python3
"""Exact F3 obstruction to deriving one global matching for a long expansion."""
import itertools
from collections import defaultdict
M=8
EDGES=(0,2,4)
P=((0,1),(2,3),(4,5))

def cube(base):
    out={}
    for bits in itertools.product((0,1),repeat=3):
        w=list(base); sign=1
        for bit,e in zip(bits,EDGES):
            if bit:
                w[e],w[e+1]=w[e+1],w[e]; sign=-sign
        out[tuple(w)]=sign
    return out

def key(U,w):
    pos=[0]*M
    for i,x in enumerate(w): pos[x]=i
    return (tuple(sorted(U,key=lambda x:pos[x])),
            tuple(sum(pos[u]<pos[j] for u in U) for j in range(M) if j not in U))

def detected(alpha,U):
    sums=defaultdict(int)
    for w,a in alpha.items(): sums[key(U,w)]=(sums[key(U,w)]+a)%3
    return any(sums.values())

def add(terms):
    out=defaultdict(int)
    for c,v in terms:
        for w,a in v.items(): out[w]=(out[w]+c*a)%3
    return {w:a for w,a in out.items() if a}

def relabel_word(pi,w):
    return tuple(pi[x] for x in w)

def pairs(base):
    return tuple(sorted(tuple(sorted((base[e],base[e+1]))) for e in EDGES))

b0=(0,1,2,3,4,5,6,7)
b1=(0,1,2,3,4,5,7,6)
pi=(7,1,2,3,4,5,6,0)
c0,c1=cube(b0),cube(b1)
d0,d1=cube(relabel_word(pi,b0)),cube(relabel_word(pi,b1))
left=add(((1,c0),(-1,c1)))
right=add(((1,d0),(-1,d1)))
alpha=add(((1,left),(1,right)))
triples=list(itertools.combinations(range(M),3))
small=[u for k in range(3) for u in itertools.combinations(range(M),k)]
assert left and right and alpha
assert pairs(b0)==pairs(b1)==P
assert pairs(relabel_word(pi,b0))==pairs(relabel_word(pi,b1))!=P
for name,v in [('left',left),('right',right),('combined',alpha)]:
    assert all(not detected(v,u) for u in triples), name
    assert all(not detected(v,u) for u in small), name
print('LONG COMMON-MATCHING OBSTRUCTION OK')
print('field=F3, terms=4, support=',len(alpha),', detected sets of card <=3: 0')
print('two distinct matchings:',P,'and',pairs(relabel_word(pi,b0)))
print('Each pair is a non-global local relation; their sum has four displayed terms.')
