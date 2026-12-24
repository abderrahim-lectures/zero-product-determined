import random,time
from f4_sat import build
from f4_tools import enumerate_gr24_f4, KL_basis_f4, mul
from pysat.solvers import Solver
B,planes,KL,F=build(with_indep=False)
def direct(f):
    # f[3][23] F4 ints; avoidance iff for all planes exists a1,a2 with f0+a1 f1+a2 f2 vanishes on KL
    for bas in KL:
        ok=False
        for a1 in range(4):
            for a2 in range(4):
                good=True
                for bv in bas:
                    for i in range(3):
                        pass
                    val=0
                    for k in range(23):
                        if bv[k]:
                            # f0[k]+a1 f1[k]+a2 f2[k]
                            coef=(f[0][k]^mul(a1,f[1][k])^mul(a2,f[2][k]))
                            val^=mul(bv[k],coef)
                    if val: good=False; break
                if good: ok=True; break
            if ok: break
        if not ok: return False
    return True
rng=random.Random(42)
for trial in range(10):
    f=[[rng.randrange(4) for _ in range(23)] for _ in range(3)]
    d=direct(f)
    units=[]
    for i in range(3):
        for k in range(23):
            v=f[i][k]
            b0=v&1; b1=(v>>1)&1
            v0,v1=F[i][k]
            units.append(v0 if b0 else -v0); units.append(v1 if b1 else -v1)
    with Solver(name='cadical195', bootstrap_with=B.cnf.clauses) as s:
        sol=s.solve(assumptions=units)
    print("trial",trial,"direct",d,"sat",sol,"match",d==sol)
    assert d==sol
print("encoding verified")
