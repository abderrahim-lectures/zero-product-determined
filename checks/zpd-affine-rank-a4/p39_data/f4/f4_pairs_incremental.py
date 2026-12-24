import sys,time,os,itertools
os.environ['PYTHONDONTWRITEBYTECODE']='1'
sys.path.insert(0,'.')
from f4_sat import build
from pysat.solvers import Solver

def setup():
 t0=time.time(); B,planes,KL,F=build(with_indep=False)
 pairs=list(itertools.combinations(range(23),2))
 auxs={}
 for (i,j) in pairs:
  a=B.new(); auxs[(i,j)]=a
  lits=[]
  for k in range(23):
   if k==i or k==j: continue
   lits += [F[0][k][0],F[0][k][1]]
  B.add(-a,*lits)
 print('setup built base vars',B.pool.top,'clauses',len(B.cnf.clauses),'time',time.time()-t0,flush=True)
 return B,F,pairs,auxs

def assumptions_for(i,j,F,auxs):
 units=[]
 def fix(fi,k,val):
  b0=val&1; b1=(val>>1)&1
  v0,v1=F[fi][k]
  units.append(v0 if b0 else -v0); units.append(v1 if b1 else -v1)
 fix(0,i,0); fix(0,j,0); fix(1,i,1); fix(1,j,0); fix(2,i,0); fix(2,j,1)
 return [auxs[(i,j)]]+units

if __name__=='__main__':
 B,F,pairs,auxs=setup()
 # optional list pairs from argv indices or subset
 if len(sys.argv)>1 and sys.argv[1]=='test':
  testpairs=[(0,0)] if False else pairs[:int(sys.argv[2]) if len(sys.argv)>2 else 5]
 else:
  lo=int(sys.argv[1]) if len(sys.argv)>1 else 0
  hi=int(sys.argv[2]) if len(sys.argv)>2 else len(pairs)
  testpairs=pairs[lo:hi]
 print('solving',len(testpairs),'pairs incremental',flush=True)
 with Solver(name='cadical195',bootstrap_with=B.cnf.clauses) as s:
  for cnt,(i,j) in enumerate(testpairs):
   t=time.time(); r=s.solve(assumptions=assumptions_for(i,j,F,auxs)); dt=time.time()-t
   print(cnt,(i,j),'result',r,'time',round(dt,2),flush=True)
   if r:
    print('FOUND SAT',i,j); break
