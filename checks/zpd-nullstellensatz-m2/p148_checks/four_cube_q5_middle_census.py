#!/usr/bin/env python3
"""Exact F2 detected-middle-graph search for normalized q=5 four-cube sums."""
from itertools import permutations, product, combinations
from collections import Counter, deque
import random, sys, time

Q=5; M=10
EDGES=((0,1),(2,3),(4,5))
PAIRS=tuple(frozenset(e) for e in EDGES)
FREE=tuple(range(6,M))

def swap(w,i,j):
    a=list(w); a[i],a[j]=a[j],a[i]; return tuple(a)

def cube_words(base):
    out=[]
    for mask in range(8):
        w=base
        for k,(i,j) in enumerate(EDGES):
            if mask>>k&1: w=swap(w,i,j)
        out.append(w)
    return out

def before_key(w,U):
    pos=[0]*M
    for i,x in enumerate(w): pos[x]=i
    return tuple(sum(pos[u]<pos[x] for u in U) for x in range(M))

BASES=[]
CLASS=[]
for ci,assignment in enumerate(permutations(PAIRS)):
    for free_perm in permutations(FREE):
        w=[None]*M
        for (i,j),p in zip(EDGES,assignment):
            a,b=sorted(p); w[i]=a; w[j]=b
        for i,x in zip(range(6,M),free_perm): w[i]=x
        BASES.append(tuple(w)); CLASS.append(ci)
CUBES=[cube_words(b) for b in BASES]
SETS=[frozenset(c) for c in CUBES]
MIDDLE=[frozenset(u) for u in combinations(range(M),Q) if all(p&set(u) for p in PAIRS)]
SMALL=[frozenset(u) for k in range(4) for u in combinations(range(M),k)]

# Bitset of nonzero staircase blocks, separately for every retained set.
def row(cube,U):
    counts=Counter(before_key(w,U) for w in cube)
    return frozenset(k for k,v in counts.items() if v%2)

print('precomputing',len(CUBES),'cubes on',len(MIDDLE),'middle sets',flush=True)
MID=[ [row(c,U) for U in MIDDLE] for c in CUBES ]
SMALLROWS=[ [row(c,U) for U in SMALL] for c in CUBES ]

# Johnson adjacency among the middle-set indices.
ADJ=[[] for _ in MIDDLE]
for i,U in enumerate(MIDDLE):
    for j in range(i):
        if len(U|MIDDLE[j])<=Q+1:
            ADJ[i].append(j); ADJ[j].append(i)

def components(det):
    unseen=set(det); sizes=[]
    while unseen:
        stack=[unseen.pop()]; n=0
        while stack:
            i=stack.pop(); n+=1
            for j in ADJ[i]:
                if j in unseen:
                    unseen.remove(j); stack.append(j)
        sizes.append(n)
    return sorted(sizes,reverse=True)

def evaluate(cs,check_small=False):
    if check_small:
        for k,U in enumerate(SMALL):
            x=set()
            for c in cs: x.symmetric_difference_update(SMALLROWS[c][k])
            if x: return ('small',U)
    det=[]
    for k,U in enumerate(MIDDLE):
        x=set()
        for c in cs: x.symmetric_difference_update(MID[c][k])
        if x: det.append(k)
    return components(det),det

def is_external_flip(a,b):
    """Support cosets related by one adjacent flip external to the three cube edges."""
    wa={w for w in CUBES[a]}; wb={w for w in CUBES[b]}
    return any({swap(w,i,i+1) for w in wa}==wb for i in (6,7,8))

def has_two_external_pairs(cs):
    for (i,j),(k,l) in [((0,1),(2,3)),((0,2),(1,3)),((0,3),(1,2))]:
        if is_external_flip(cs[i],cs[j]) and is_external_flip(cs[k],cs[l]): return True
    return False

def main():
    shadow_classes=len({tuple(SMALLROWS[c]) for c in range(len(CUBES))})
    print('minimum-cover shadow classes',shadow_classes)
    assert shadow_classes==6
    obstruction=(0,1,2,5)
    print('explicit q=5 non-two-external-flip configuration',obstruction,
          'has_two_external_pairs=',has_two_external_pairs(obstruction))
    assert not has_two_external_pairs(obstruction)
    mode=sys.argv[1] if len(sys.argv)>1 else 'same'
    trials=int(sys.argv[2]) if len(sys.argv)>2 else 1000
    hist=Counter(); disconnected=[]; empty=0
    if mode=='same':
        # First paired-geometry class: all choices have higher detection in F2.
        iterator=combinations(range(24),4)
    else:
        rng=random.Random(148)
        def gen():
            for _ in range(trials):
                while True:
                    cs=tuple(sorted(rng.sample(range(len(CUBES)),4)))
                    counts=Counter(CLASS[c] for c in cs)
                    if all(v%2==0 for v in counts.values()):
                        yield cs
        iterator=gen()
    start=time.time()
    for z,cs in enumerate(iterator):
        if z>=trials: break
        # All min shadows vanish by the even class multiplicities; verify small sets too.
        small=evaluate(cs,True)
        if isinstance(small,tuple) and small and small[0]=='small':
            hist['small_detected']+=1; continue
        comp,det=evaluate(cs)
        hist['trials']+=1
        hist['empty' if not det else 'nonempty']+=1
        hist['components_'+str(len(comp))]+=1
        if len(comp)>1:
            disconnected.append((cs,comp,det))
            print('DISCONNECTED',cs,comp,'bases',[BASES[c] for c in cs],flush=True)
            if len(disconnected)>=5: break
        if z and z%1000==0: print('progress',z,hist,'seconds',round(time.time()-start,1),flush=True)
    print('DONE',mode,hist,'seconds',round(time.time()-start,1))
    print('disconnected found',len(disconnected))

if __name__=='__main__': main()
