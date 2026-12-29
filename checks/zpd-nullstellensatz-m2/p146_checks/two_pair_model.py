from itertools import combinations, product
from collections import deque

def perms(n):
    if n==0:
        yield ()
    else:
        for p in perms(n-1):
            for i in range(n):
                yield p[:i]+(n-1,)+p[i:]

def inv(p):
    z=[0]*len(p)
    for i,x in enumerate(p): z[x]=i
    return tuple(z)

def cube(edges,base):
    out={}
    for bits in product([0,1],repeat=len(edges)):
        w=list(base); sg=1
        for b,(i,j) in zip(bits,edges):
            if b:
                w[i],w[j]=w[j],w[i]; sg=-sg
        out[tuple(w)]=sg
    return out

def detected(vec,U,p):
    n=len(next(iter(vec)))
    blocks={}
    for w,c in vec.items():
        # fix the positions of retained labels as in the base word w itself;
        # block key is the set of (label,position) for retained labels.
        key=tuple(sorted((r,w.index(r)) for r in U))
        blocks[key]=blocks.get(key,0)+c
    # The above computes each cube's block around its own support words. For a sum,
    # caller instead supplies all vectors and uses a common permutation block key.
    return any(x%p for x in blocks.values())

def detections(vecs,n,p):
    ans={}
    for k in range(n+1):
      for U0 in combinations(range(n),k):
        U=frozenset(U0); nz=False
        # Group all support words by the positions of retained labels.
        blocks={}
        for vec,coef in vecs:
          for w,sg in vec.items():
            key=tuple(sorted((r,w.index(r)) for r in U))
            blocks[key]=blocks.get(key,0)+coef*sg
        nz=any(x%p for x in blocks.values())
        if nz: ans[U]=True
    return set(ans)

def components(detected,q):
    unseen=set(detected); cs=[]
    while unseen:
        seed=next(iter(unseen)); unseen.remove(seed); comp={seed}; dq=deque([seed])
        while dq:
            U=dq.popleft()
            for V in list(unseen):
                if len(U|V)<=q+1:
                    unseen.remove(V); comp.add(V); dq.append(V)
        cs.append(comp)
    return cs

def run(p,Qbase):
    n=8; edges=[(0,1),(2,3),(4,5)]
    C=(cube(edges,tuple(range(8))),1)
    D=(cube(edges,(0,1,2,3,4,5,7,6)),-1)
    E=(cube(edges,Qbase),1)
    free=[x for x in range(8) if x not in Qbase[:6]]
    assert len(free)==2
    Gbase=list(Qbase); Gbase[6],Gbase[7]=Gbase[7],Gbase[6]
    G=(cube(edges,tuple(Gbase)),-1)
    det=detections([C,D,E,G],n,p)
    small=[U for U in det if len(U)<=3]
    mid={U for U in det if len(U)==4}
    cs=components(mid,4)
    print('p',p,'Qbase',Qbase,'detected sizes',{k:sum(len(U)==k for U in det) for k in range(9)},'small',len(small),'middle components',list(map(len,cs)))
    for c in cs[:8]: print('  ',sorted(map(sorted,c))[:8])
    return det,cs

if __name__=='__main__':
  for p in (2,3):
    for Q in [(0,2,1,4,3,6,5,7),(0,2,1,4,3,5,6,7),(0,6,2,3,4,5,1,7),(0,2,1,3,4,6,5,7),(0,1,2,4,3,6,5,7)]:
      run(p,Q)
