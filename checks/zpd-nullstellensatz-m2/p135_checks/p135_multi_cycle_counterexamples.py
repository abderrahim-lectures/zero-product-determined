#!/usr/bin/env python3
"""Exact counterexamples for the rejected multi-cycle concatenations."""

def E(i,j,c=1): return {(i,j):c}
def add(A,B):
    out=dict(A)
    for k,v in B.items():out[k]=out.get(k,0)+v
    return {k:v for k,v in out.items() if v}
def mul(A,B):
    out={}
    for (i,j),a in A.items():
        for (k,l),b in B.items():
            if j==k:out[i,l]=out.get((i,l),0)+a*b
    return {k:v for k,v in out.items() if v}
def prod(xs):
    out={(i,i):1 for i in range(3)}
    for x in xs:out=mul(out,x)
    return out
def rank(p):
    seen=set();cycles=0
    for i in range(len(p)):
        if i not in seen:
            cycles+=1;j=i
            while j not in seen:seen.add(j);j=p[j]
    return len(p)-cycles
def inv(p):
    out=[0]*len(p)
    for i,j in enumerate(p):out[j]=i
    return tuple(out)
def comp(a,b):return tuple(a[b[i]] for i in range(len(a)))

# Shared-boundary transposition blocks, with gamma left as the nonzero integer 3.
g=3
X1=E(0,1);X2=add(E(1,1),E(0,0,g));X3=E(1,2);X4=add(E(2,2),E(1,1,g))
eta=(0,3,1,2);rho=(1,0,3,2)
value=prod([X1,X4,X2,X3])
assert value==E(0,2,g),value
assert rank(eta)==rank(rho)==rank(comp(rho,inv(eta)))==2
print('SHARED-BOUNDARY COUNTEREXAMPLE OK: X1 X4 X2 X3 = gamma E_{0,2}; all three ranks are 2')

for h in range(3,11):
    assert 2*h>h+2
print('DISJOINT-INTERVAL DIMENSION OBSTRUCTION OK: 2h > h+2 for every tested h=3,...,10 (the proof is immediate for all h>=3)')
