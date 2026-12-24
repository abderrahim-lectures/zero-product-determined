import itertools, sys, time
from pysat.solvers import Solver

class CNF:
    def __init__(self): self.n=0; self.cl=[]
    def new(self): self.n+=1; return self.n
    def add(self,*l): self.cl.append(list(l))
    def exactly_one(self, vs):
        self.add(*vs)
        for i in range(len(vs)):
            for j in range(i+1,len(vs)):
                self.add(-vs[i],-vs[j])
    def trit(self):
        vs=[self.new(),self.new(),self.new()]; self.exactly_one(vs); return vs
    def const(self,a): # a in 0..2
        # create fixed one-hot trit (could optimize but fine)
        vs=self.trit()
        for i,v in enumerate(vs):
            self.add(v if i==a else -v)
        return vs
    def scale(self,x,c):
        c%=3
        if c==0: return [ -self.new() for _ in range(3)] # dummy false? better avoid
        if c==1: return x
        return [x[0],x[2],x[1]]
    def add_linear_terms(self, terms, target=0):
        # terms list (trit, coeff mod3), return trit for sum; if target given enforce sum=target
        # filter coeff 0
        terms=[(x,c%3) for x,c in terms if c%3]
        if not terms:
            return self.const(target) if target is not None else self.trit()
        # start cumulative = first scaled term
        x,c=terms[0]
        xs=self.scale(x,c)
        # copy? We can use xs directly as cumulative if shared; okay no mutation.
        acc=xs
        for x,c in terms[1:]:
            xs=self.scale(x,c)
            nxt=self.trit()
            # for each acc value a, x value b, nxt=(a+b)%3
            for a in range(3):
                for b in range(3):
                    self.add(-acc[a], -xs[b], nxt[(a+b)%3])
            acc=nxt
        if target is not None:
            # enforce acc == target
            # unit clauses on acc? since acc one-hot, add acc[target], and neg others
            self.add(acc[target])
            for a in range(3):
                if a!=target: self.add(-acc[a])
        return acc
    def differ_trit(self,x,y):
        # create bool boolean equal? not needed
        pass

def build(verbose=True):
    # import geometry from explore
    ns={}
    exec(open('explore.py').read().split('for p in [2,3]')[0],ns)
    planes=ns['planes']; eqs_for_lambda=ns['eqs_for_lambda']; nullspace=ns['nullspace']
    p=3; n=23
    pls=planes(p)
    KL=[]
    for L in pls:
        eqs=sum([eqs_for_lambda(l,p) for l in L],[])
        KL.append(nullspace(eqs,p))
    c=CNF()
    F=[[c.trit() for i in range(n)] for m in range(3)]
    # independence for all nonzero projective combinations (13): first nonzero coeff =1
    combos=[]
    for a0,a1,a2 in itertools.product(range(3),repeat=3):
        if (a0,a1,a2)==(0,0,0): continue
        first=next(x for x in (a0,a1,a2) if x)
        if first!=1: continue
        combos.append((a0,a1,a2))
    assert len(combos)==13
    # For each combo, compute each coordinate linear combo and OR nonzero across coords
    # careful: adding clauses before all; we can create trits then clause len46
    for a in combos:
        nz=[]
        for i in range(n):
            terms=[(F[m][i],a[m]) for m in range(3) if a[m]]
            y=c.add_linear_terms(terms,None)
            nz += [y[1],y[2]]
        c.add(*nz)
    # for every plane compute y[m][k] linear form on KL basis and selectors
    t0=time.time(); ycount=0
    for li,bas in enumerate(KL):
        # selector among 9 (b,c)
        sel=[]
        for b in range(3):
            for cc in range(3):
                s=c.new(); sel.append((b,cc,s))
        c.add(*[s for _,_,s in sel])
        for i in range(len(sel)):
            for j in range(i+1,len(sel)):
                c.add(-sel[i][2],-sel[j][2])
        # for each basis vector k compute y0,y1,y2
        for bv in bas:
            termbase=[(i,coef%p) for i,coef in enumerate(bv) if coef%p]
            ys=[]
            for m in range(3):
                terms=[(F[m][i],coef) for i,coef in termbase]
                y=c.add_linear_terms(terms,None); ys.append(y); ycount+=1
            # impose for each selector choice and each violating triple (a0,a1,a2)
            for b,cc,s in sel:
                for a0,a1,a2 in itertools.product(range(3),repeat=3):
                    if (a0 + b*a1 + cc*a2)%3 !=0:
                        c.add(-s, -ys[0][a0], -ys[1][a1], -ys[2][a2])
    if verbose:
        print('built vars',c.n,'clauses',len(c.cl),'ycount',ycount,'time',time.time()-t0,flush=True)
    return c,F

if __name__=='__main__':
    c,F=build()
    t0=time.time()
    with Solver(name='cadical195', bootstrap_with=c.cl) as s:
        r=s.solve()
        print('result',r,'time',time.time()-t0,flush=True)
        if r:
            model=s.get_model(); pos={abs(x) for x in model if x>0}
            for m in range(3):
                v=[next((a for a in range(3) if F[m][i][a] in pos),None) for i in range(23)]
                print('f',m,v)
