from pathlib import Path

# Load the exact sparse-cube model beside this checker, independent of cwd.
exec(Path(__file__).with_name('two_pair_model.py').read_text().split("if __name__")[0])
from itertools import combinations, permutations

def matchings(labels):
    if not labels:
        yield []
    else:
        a=labels[0]
        for i in range(1,len(labels)):
            b=labels[i]; rest=labels[1:i]+labels[i+1:]
            for m in matchings(rest): yield [(a,b)]+m

def sigs(vecs,U,p=2):
    blocks={}
    for vec,coef in vecs:
      for w,sg in vec.items():
        key=tuple(sorted((r,w.index(r)) for r in U))
        blocks[key]=blocks.get(key,0)+coef*sg
    return {k for k,v in blocks.items() if v%p}

n=8; ed=[(0,1),(2,3),(4,5)]
C=(cube(ed,tuple(range(8))),1);D=(cube(ed,(0,1,2,3,4,5,7,6)),-1)
Us=list(map(frozenset,combinations(range(n),4)))
CD={U:sigs([C,D],U) for U in Us}
count=cross=disconn=0
for free in combinations(range(8),2):
  remaining=[x for x in range(8) if x not in free]
  for pairs in matchings(remaining):
   for slots in permutations(pairs):
    for bits in range(8):
      base=[None]*8
      for j,(a,b) in enumerate(slots):
        if bits>>j&1:a,b=b,a
        base[2*j:2*j+2]=[a,b]
      base[6:]=free
      E=(cube(ed,tuple(base)),1); gb=base.copy();gb[6],gb[7]=gb[7],gb[6];G=(cube(ed,tuple(gb)),-1)
      P=[{0,1},{2,3},{4,5}]; Q=[set(x) for x in pairs]
      if P==Q:continue
      count+=1; det=set(); union=set(); hascross=False
      for U in Us:
        eg=sigs([E,G],U)
        both=CD[U]|eg
        inter=CD[U]&eg
        total=both-inter # symmetric difference = parity sum of pair block values in F2
        if total:det.add(U)
        if both:union.add(U)
        if inter:hascross=True
      if hascross:
        cross+=1
        cs=components(det,4)
        if len(cs)>1:
          disconn+=1
          print('DISCONNECTED',pairs,slots,bits,base,'det',len(det),'components',list(map(len,cs)))
          raise SystemExit
        if cross<=5:
          print('cross example',pairs,slots,bits,base,'det',len(det),'union',len(union),'cancelled',len(union-det))
print('DONE count',count,'cross',cross,'disconnected',disconn)
# Publish the exact expected certificate totals, not merely a successful exit.
assert (count, cross, disconn) == (20112, 1856, 0), (count, cross, disconn)
print('P146 TWO-PAIR CERTIFICATE OK: 20112 configurations, 1856 cancellations, 0 disconnected')
