import itertools,sys,time
from pysat.solvers import Solver
from gf3_cnf import CNF
ns={}; exec(open('explore.py').read().split('for p in [2,3]')[0],ns)
planes=ns['planes']; eqs_for_lambda=ns['eqs_for_lambda']; nullspace=ns['nullspace']
p=3; n=23
pls=planes(p); KL=[]
for L in pls:
    eqs=sum([eqs_for_lambda(l,p) for l in L],[])
    KL.append(nullspace(eqs,p))
# support sets
A={0,3,6,7,10,11,14,15,16,17,20}
B={2,5,6,9,10,13,14,17,19,20,22}
C=A&B
print('sizes',len(A),len(B),len(C), 'C',sorted(C))
# verify A complement equals K_L01 coordinates? no, K_L01 is zero on A so K_L01⊥ = span functionals on A
# yes.

def make_solver(case,which='all'):
    c=CNF()
    F=[[c.trit() for i in range(n)] for m in range(3)]
    # case constraints
    if case==0:
        for i in range(n):
            if i not in C:
                c.add(F[0][i][0]); c.add(-F[0][i][1]); c.add(-F[0][i][2])
        # Actually forcing value 0 means F0_i onehot with value0; do properly
    elif case==1:
        for i in range(n):
            if i not in A:
                c.add(F[0][i][0]); c.add(-F[0][i][1]); c.add(-F[0][i][2])
        # h=f0+f1 supported B: for i not in B enforce f1_i = -f0_i
        # Since f0 zero outside A; outside B∪A both zero.
        for i in range(n):
            if i not in B:
                # f1[i] = 2*f0[i] mod3, use scale trit F0[0][0],F0[0][2],F0[0][1]
                scaled=[F[0][i][0],F[0][i][2],F[0][i][1]]
                for a in range(3):
                    c.add(-scaled[a], F[1][i][a])
                    c.add(scaled[a], -F[1][i][a])
    # independence combos 13
    combos=[]
    for a in itertools.product(range(3),repeat=3):
        if a==(0,0,0): continue
        if next(x for x in a if x)!=1: continue
        combos.append(a)
    for a in combos:
        nz=[]
        for i in range(n):
            terms=[(F[m][i],a[m]) for m in range(3) if a[m]]
            # optimize one term
            if len(terms)==1:
                x,co=terms[0]; y=x
                if co==2: y=[x[0],x[2],x[1]]
            else: y=c.add_linear_terms(terms,None)
            nz += [y[1],y[2]]
        c.add(*nz)
    # planes
    t0=time.time(); ycount=0
    for li,bas in enumerate(KL):
        if which=='e0' and not any(all(v[c]==0 for c in range(1,4)) for v in pls[li]): continue
        if which=='note0' and any(all(v[c]==0 for c in range(1,4)) for v in pls[li]): continue
        sel=[]
        for b in range(3):
            for cc in range(3):
                s=c.new(); sel.append((b,cc,s))
        c.add(*[s for _,_,s in sel])
        for i in range(len(sel)):
            for j in range(i+1,len(sel)):
                c.add(-sel[i][2],-sel[j][2])
        for bv in bas:
            termbase=[(i,coef%p) for i,coef in enumerate(bv) if coef%p]
            ys=[]
            for m in range(3):
                terms=[(F[m][i],coef) for i,coef in termbase]
                if len(terms)==1:
                    x,co=terms[0]; y=x if co==1 else [x[0],x[2],x[1]]
                else: y=c.add_linear_terms(terms,None)
                ys.append(y); ycount+=1
            for b,cc,s in sel:
                for a0,a1,a2 in itertools.product(range(3),repeat=3):
                    if (a0+b*a1+cc*a2)%3:
                        c.add(-s,-ys[0][a0],-ys[1][a1],-ys[2][a2])
    print('case',case,'built vars',c.n,'clauses',len(c.cl),'time',time.time()-t0,flush=True)
    return c,F

def solve_case(case, timeout_s=180,which='all'):
    c,F=make_solver(case,which)
    t0=time.time()
    with Solver(name='cadical195', bootstrap_with=c.cl) as s:
        r=s.solve()
        print('case',case,'result',r,'time',time.time()-t0,flush=True)
        if r:
            pos={abs(x) for x in s.get_model() if x>0}
            fs=[]
            for m in range(3):
                v=[next(a for a in range(3) if F[m][i][a] in pos) for i in range(n)]
                fs.append(v); print('f',m,v)
            return fs
    return None

if __name__=='__main__':
    case=int(sys.argv[1]) if len(sys.argv)>1 else 0
    which=sys.argv[2] if len(sys.argv)>2 else 'all'
    solve_case(case,which=which)
