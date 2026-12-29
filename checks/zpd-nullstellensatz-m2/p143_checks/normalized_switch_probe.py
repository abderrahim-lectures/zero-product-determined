#!/usr/bin/env python3
"""Exact normalized run-pattern check for the Plucker scalar switch."""
from itertools import permutations
from collections import Counter
A=frozenset((0,1,2,3))
B=frozenset((4,5,7,8,9))
C=frozenset((0,4,5,6))
D=frozenset((1,2,7,8,9))
base=(0,1,1,2,2,3,3,3,4,5)
# 0=A&C={0}; 1=A&D-only={1,2}; 2=B&C={4,5};
# 3=B&D-only={7,8,9}; 4=A-only-not-D={3}; 5=C-only={6}.
catA=frozenset((0,1,4)); catB=frozenset((2,3)); catC=frozenset((0,2,5))
catD=frozenset((1,3))

def gaps(w,T):
    out=[]; k=0
    for x in w:
        if x in T: out.append(k); k=0
        else: k+=1
    out.append(k); return out

def run(w,T,card): return card+sum(k//2 for k in gaps(w,T))
def odd(w,T): return sum(k%2 for k in gaps(w,T))

count=0; stats=Counter(); examples={}; base_witnesses=set()
for w in set(permutations(base)):
    if run(w,catC,4)<7 and run(w,catA,4)==7 and odd(w,catA)==0 \
       and run(w,catB,5)==7 and odd(w,catB)==1:
        count+=1
        base_witnesses.add(tuple(1 if x == 4 else x for x in w))
        key=(run(w,catC,4),odd(w,catC),run(w,catD,5),odd(w,catD))
        stats[key]+=1; examples.setdefault(key,w)
assert count == 13728, count
assert len(base_witnesses) == 4576, len(base_witnesses)
print('normalized scalar-switch refined assignments =',count)
print('normalized scalar-switch distinct A/B/C patterns =',len(base_witnesses))
print('(runC,oddC,runD,oddD): multiplicities =',stats)
for key,w in sorted(examples.items()):
    print(key,w,'gC',gaps(w,catC),'gA',gaps(w,catA),'gB',gaps(w,catB),'gD',gaps(w,catD))
