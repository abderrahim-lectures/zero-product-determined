#!/usr/bin/env python3
"""Exact q=4 common-matching support/projection census (research aid)."""
from itertools import permutations, combinations, product
from collections import defaultdict, Counter

M=8
EDGES=((0,1),(2,3),(4,5))
PAIRS=tuple(frozenset(e) for e in EDGES)

def swap(w,i,j):
    a=list(w); a[i],a[j]=a[j],a[i]; return tuple(a)

def matching(w):
    return frozenset(frozenset((w[i],w[j])) for i,j in EDGES)

BASES=[w for w in permutations(range(M)) if matching(w)==frozenset(PAIRS)]
assert len(BASES)==96

def cube_words(base):
    out=[]
    for mask in range(8):
        w=base; sign=1
        for k,(i,j) in enumerate(EDGES):
            if mask>>k&1:
                w=swap(w,i,j); sign=-sign
        out.append((w,sign))
    return out

def before_key(w,U):
    pos=[0]*M
    for i,x in enumerate(w): pos[x]=i
    return tuple(sum(pos[u]<pos[x] for u in U) for x in range(M))

# Cosets are the actual cube supports; bases in one coset differ only by signs.
cosets={}
for b in BASES:
    words=cube_words(b)
    key=frozenset(w for w,s in words)
    cosets.setdefault(key,words)
CUBES=list(cosets.values())
assert len(CUBES)==12, len(CUBES)
C0=next(c for c in CUBES if tuple(range(M)) in {w for w,s in c})
rest=[c for c in CUBES if c is not C0]

MINCOVERS=[frozenset(x) for x in product(*[tuple(p) for p in PAIRS])]
MIDCOVERS=[]
for U in combinations(range(M),4):
    U=frozenset(U)
    if all(p&U for p in PAIRS): MIDCOVERS.append(U)
assert len(MINCOVERS)==8 and len(MIDCOVERS)==28

# A cover block contains at most one support word per cube. Store its before key.
BLOCKS=[]
for U in MINCOVERS:
    per=[]
    for cube in CUBES:
        d={}
        for w,s in cube:
            k=before_key(w,U)
            assert k not in d
            d[k]=s
        per.append(d)
    BLOCKS.append(per)

# Exact retained-position projections for joint privacy.
PROJ=[]
for U in MIDCOVERS:
    labels=tuple(sorted(U))
    per=[]
    for cube in CUBES:
        d=defaultdict(list)
        for w,s in cube:
            pos=[0]*M
            for i,x in enumerate(w): pos[x]=i
            d[tuple(pos[r] for r in labels)].append(w)
        per.append(d)
    PROJ.append((U,per))

CUBE_INDEX={id(c):i for i,c in enumerate(CUBES)}

def higher4(cs):
    # characteristic two, coefficient one: every minimum-cover block has even parity
    for bi,U in enumerate(MINCOVERS):
        counts=Counter()
        for c in cs:
            for k in BLOCKS[bi][CUBE_INDEX[id(c)]]: counts[k]+=1
        if any(v%2 for v in counts.values()): return False
    return True

def private_sources(cs,U,per):
    ds=[per[CUBE_INDEX[id(c)]] for c in cs]
    out=[]
    for i in range(4):
        other=set().union(*(set(ds[j]) for j in range(4) if j!=i))
        if set(ds[i])-other: out.append(i)
    return out

def is_free_flip_pair(a,b):
    """Whether two q=4 support cosets differ by the external (6,7) position flip."""
    words_a={w for w,s in a}; words_b={w for w,s in b}
    return {swap(w,6,7) for w in words_a}==words_b

def has_two_flip_pairs(cs):
    """Check the three possible pairings, retaining all four distinct supports."""
    for (i,j),(k,l) in [((0,1),(2,3)),((0,2),(1,3)),((0,3),(1,2))]:
        if is_free_flip_pair(cs[i],cs[j]) and is_free_flip_pair(cs[k],cs[l]):
            return True
    return False

def shadow_rank():
    """Exact rational rank of the 12 signed minimum-cover shadow vectors."""
    import sympy as sp
    cols=sorted({(ui,k) for ui in range(8) for d in BLOCKS[ui] for k in d},key=repr)
    ci={k:i for i,k in enumerate(cols)}
    matrix=sp.zeros(12,len(cols))
    for i in range(12):
        for ui in range(8):
            for k,s in BLOCKS[ui][i].items(): matrix[i,ci[(ui,k)]]=s
    return matrix.rank()

def main():
    counts=Counter(); examples={}
    private_hist=Counter()
    for tail in permutations(rest,3):
        cs=(C0,)+tail
        if not higher4(cs): continue
        counts['higher']+=1
        if has_two_flip_pairs(cs): counts['two_flip_pairs']+=1
        all_private=True
        source_union=set()
        for U,per in PROJ:
            private=private_sources(cs,U,per)
            private_hist[len(private)]+=1
            source_union.update(private)
            if not private:
                all_private=False
                examples.setdefault('no_private_cover',(cs,U))
        if all_private: counts['all_covers_some_private']+=1
        else: counts['has_no_private_cover']+=1
        if source_union: counts['some_global_source']+=1
        # A fixed source cube sufficient on every middle cover.
        fixed=[]
        for i in range(4):
            if all(i in private_sources(cs,U,per) for U,per in PROJ): fixed.append(i)
        if fixed: counts['fixed_source_all_covers']+=1
        else:
            counts['no_fixed_source']+=1
            examples.setdefault('no_fixed_source',cs)
    print('bases',len(BASES),'support cosets',len(CUBES),'middle covers',len(MIDCOVERS))
    print('counts',counts)
    assert counts['higher']==counts['two_flip_pairs']==30
    print('signed minimum-shadow rank over Q',shadow_rank())
    print('private source count histogram',private_hist)
    for k,v in examples.items():
        print('example',k)
        if k=='no_private_cover':
            cs,U=v; print(' U',sorted(U)); print(' bases',[c[0][0] for c in cs])
        else: print(' bases',[c[0][0] for c in v])

if __name__=='__main__': main()
