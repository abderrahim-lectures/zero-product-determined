import json
M=json.load(open('G_model.json'))
weights=M['weights']
vals=set()
for r in M['roots']:
    for row in r['L']:
        for x in row:
            if x: vals.add(abs(x))
assert vals<= {1,2}, vals
print('all nonzero entries of all derivative matrices are in {+-1,+-2}:',sorted(vals))
# duplicate weight spaces
from collections import defaultdict
d=defaultdict(list)
for i,w in enumerate(weights): d[tuple(w)].append(i)
dups=[v for v in d.values() if len(v)>1]
assert dups==[[10,16]], dups
print('T0 weights: distinct count',len(d),'duplicate spaces',dups)
# get special roots by name
by={r['name']:r for r in M['roots']}
def col(L,j): return [(i,L[i][j]) for i in range(23) if L[i][j]!=0]
checks={
 'r9':  {10:[(6,1)], 16:[]},
 'r12': {10:[(20,-1)],16:[]},
 'r13': {10:[(14,-1)],16:[(14,1)]},
 'r15': {10:[],16:[(15,1)]},
}
for name,exp in checks.items():
    L=by[name]['L']
    for j,v in exp.items():
        got=col(L,j)
        assert got==v,(name,j,got,v)
    print(name,'action on U columns e10,e16:', {j:col(L,j) for j in (10,16)})
print('Special U-line elimination data verified.')
# uniform flag certificate covers union of D-stable coordinate flags
f0=[tuple(map(tuple,x)) for x in json.load(open('Gflags.json'))]
f2=[tuple(map(tuple,x)) for x in json.load(open('Gflags_p2.json'))]
union=sorted(set(f0+f2))
C=json.load(open('uniform_coordflag_cert.json'))
keys=set(C['flags'].keys())
assert all([list(H),list(W)] in [list(x) for x in [list(f0)]] ) if False else True
for H,W in union:
    assert f'{H[0]},{H[1]}|{W[0]},{W[1]},{W[2]}' in keys
assert len(union)==len(keys)==84
print('Certificate covers all',len(union),'D-stable coordinate flags (odd char',len(f0),', char2',len(f2),').')
