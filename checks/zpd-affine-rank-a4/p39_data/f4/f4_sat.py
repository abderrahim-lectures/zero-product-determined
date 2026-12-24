import sys,time
from pysat.formula import CNF, IDPool
from pysat.solvers import Solver
from f4_tools import enumerate_gr24_f4, KL_basis_f4, mul

class Builder:
    def __init__(self,vpool_prefix='v'):
        self.pool=IDPool(); self.cnf=CNF(); self.n=0
    def new(self):
        self.n+=1; return self.pool.id(('x',self.n))
    def add(self,*lits): self.cnf.append(list(lits))
    def xor2(self,a,b):
        z=self.new()
        self.cnf.append([-a,-b,-z]); self.cnf.append([a,b,-z]); self.cnf.append([a,-b,z]); self.cnf.append([-a,b,z])
        return z
    def xor_list(self,lits):
        # parity of lits; 0 if empty
        if not lits: return None
        if len(lits)==1: return lits[0]
        cur=lits[0]
        for x in lits[1:]: cur=self.xor2(cur,x)
        return cur
    def and2(self,a,b):
        z=self.new(); self.cnf.append([-a,-b,z]); self.cnf.append([a,-z]); self.cnf.append([b,-z]); return z
    def const_or_new(self,b):
        # helper not needed
        pass
    # multiplication of two GF4 elements represented by bit pairs (a0,a1),(b0,b1), returning (c0,c1)
    def f4mul(self,a0,a1,b0,b1):
        p00=self.and2(a0,b0); p11=self.and2(a1,b1); p01=self.and2(a0,b1); p10=self.and2(a1,b0)
        # c0 = p00 xor p11 ; c1 = p01 xor p10 xor p11
        c0=self.xor2(p00,p11)
        t=self.xor2(p01,p10); c1=self.xor2(t,p11)
        return c0,c1
    def f4_linear(self,coefs,bits,f):
        # coefs list length23 in F4; bits f[k]=(b0,b1) var ids; return (out0,out1) linear combination constant coefs
        # multiplication by constant c: if c=0 skip; c=1 -> same; c=2 (t): (a0,a1)->(a1, a0^a1)? check mul c*(a0+a1 t)
        # compute via table symbolically: mul(c, a) bits linear in a bits
        terms0=[]; terms1=[]
        for k,c in enumerate(coefs):
            if not c: continue
            b0,b1=bits(k)
            # c=1: out0 b0, out1 b1; c=2: mul(2,(b0,b1)) = (b1, b0^b1)? check t*(b0+b1 t)=b0 t + b1(t+1)= b1 + (b0+b1)t -> (b1, b0^b1)
            # c=3=1+t: multiply by3: t? 3*b = b + t*b = (b0+b1, b1^b0^b1=b0) -> (b0^b1, b0)
            if c==1: terms0.append(b0); terms1.append(b1)
            elif c==2: terms0.append(b1); terms1.append(self.xor2(b0,b1)) # introduces aux per term; could optimize but ok
            elif c==3: terms0.append(self.xor2(b0,b1)); terms1.append(b0)
        o0=self.xor_list(terms0); o1=self.xor_list(terms1)
        return o0,o1

def build(fixed_planes=None, with_indep=False):
    planes=enumerate_gr24_f4()
    if fixed_planes is not None: planes=[planes[i] for i in fixed_planes]
    KL=[KL_basis_f4(L) for L in planes]
    B=Builder()
    # f variables: f[k][0], f[k][1] for k=0..22? use 3 functionals -> f[3][23][2]
    F=[[[B.new(),B.new()] for k in range(23)] for i in range(3)]
    # define linear form evaluator for bits f[i] on vector vec (list 23 of F4)
    def eval_vec(i,vec):
        terms0=[]; terms1=[]
        for k,c in enumerate(vec):
            if not c: continue
            b0,b1=F[i][k]
            if c==1: terms0.append(b0); terms1.append(b1)
            elif c==2: terms0.append(b1); terms1.append(B.xor2(b0,b1))
            elif c==3: terms0.append(B.xor2(b0,b1)); terms1.append(b0)
        o0=B.xor_list(terms0); o1=B.xor_list(terms1)
        # o0/o1 may be None if zero vector value; represent zero bit constant? Return None for 0
        return o0,o1
    # For each plane: a1,a2 variables 2 bits each
    for li,bas in enumerate(KL):
        a1=[B.new(),B.new()]; a2=[B.new(),B.new()]
        for bv in bas:
            e0=eval_vec(0,bv); e1=eval_vec(1,bv); e2=eval_vec(2,bv)
            # product a1*e1
            # handle None bits (constant0): convert None to 0 via functions; our xor_list returns None only if no terms
            # define helper bit to literal or const0: use a fresh var forced false? Better handle None in f4mul by returning None
            def mul_with_const(bits_a,bits_b):
                # bits_a tuple of var/None, bits_b tuple var/None; product in GF4; None=0
                A0,A1=bits_a; B0,B1=bits_b
                if A0 is None and A1 is None: return (None,None)
                if B0 is None and B1 is None: return (None,None)
                # make helper for AND with None=0
                def AND(x,y):
                    if x is None or y is None: return None
                    return B.and2(x,y)
                def XOR(x,y):
                    if x is None: return y
                    if y is None: return x
                    return B.xor2(x,y)
                p00=AND(A0,B0); p11=AND(A1,B1); p01=AND(A0,B1); p10=AND(A1,B0)
                c0=XOR(p00,p11)
                c1=XOR(XOR(p01,p10),p11)
                return (c0,c1)
            p1=mul_with_const((a1[0],a1[1]),e1)
            p2=mul_with_const((a2[0],a2[1]),e2)
            # sum e0+p1+p2 =0
            for d in [0,1]:
                lits=[]
                if e0[d] is not None: lits.append(e0[d])
                if p1[d] is not None: lits.append(p1[d])
                if p2[d] is not None: lits.append(p2[d])
                # constraint XOR(lits)=0: add parity clause encoding? Easier create parity var p and add [-p]
                if len(lits)==0: continue
                if len(lits)==1: B.add(-lits[0])
                else:
                    z=B.xor_list(lits)
                    B.add(-z) # z must false in GF2 meaning XOR lits=0? xor_list returns var true iff parity1; -z forces parity0 correct
    if with_indep:
        # add independence of f0,f1,f2 over F4: for each projective coeff (c0,c1,c2) in P^2(F4) (21), require combo !=0
        proj=[]
        for c0 in range(4):
            for c1 in range(4):
                for c2 in range(4):
                    if not any([c0,c1,c2]): continue
                    first=next(x for x in (c0,c1,c2) if x); inv={1:1,2:3,3:2}[first]
                    cc=tuple(mul(x,inv) for x in (c0,c1,c2))
                    if cc not in proj: proj.append(cc)
        # wait this gives 21? normalize first nonzero=1 -> count 4^2? 16? P^2(F4)=(16-1)/3=5? Actually (4^3-1)/3=21 yes; normalization first nonzero1 leaves? first can positions; 21.
        for c in proj:
            bits=[]
            for k in range(23):
                # combo bit0/1
                # compute linear combination of F_i[k]
                t0=[];t1=[]
                for i,ci in enumerate(c):
                    b0,b1=F[i][k]
                    if ci==1: t0.append(b0);t1.append(b1)
                    elif ci==2: t0.append(b1); t1.append(B.xor2(b0,b1))
                    elif ci==3: t0.append(B.xor2(b0,b1)); t1.append(b0)
                o0=B.xor_list(t0); o1=B.xor_list(t1)
                if o0 is not None: bits.append(o0)
                if o1 is not None: bits.append(o1)
            B.add(*bits) # at least one nonzero
    return B,planes,KL,F
if __name__=='__main__':
    t0=time.time(); B,planes,KL,F=build(with_indep=False)
    print("built vars",B.pool.top,"clauses",len(B.cnf.clauses),"time",time.time()-t0,flush=True)
    import pickle
    # solve maybe skip if huge
    if len(sys.argv)>1 and sys.argv[1]=='solve':
        with Solver(name='cadical195', bootstrap_with=B.cnf.clauses) as s:
            r=s.solve(); print("result",r,"time",time.time()-t0,flush=True)
            if r:
                model=s.get_model()
                pos=set(x for x in model if x>0)
                # print f bits
                for i in range(3):
                    vals=[]
                    for k in range(23):
                        b0=1 if F[i][k][0] in pos else 0; b1=1 if F[i][k][1] in pos else 0
                        vals.append(b0|(b1<<1))
                    print("f",i,vals)
