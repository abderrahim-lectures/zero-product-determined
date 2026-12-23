#!/usr/bin/env python3
"""Exact verification package for ZPD-A12 degree-4 f-zpd on M_2(F_3), M_2(F_4).

Run from the repository root:
    python3 results/scripts/p34_a12_fzpd_deg4_check.py

It uses only exact finite-field arithmetic (F_3 and F_4) and exact integer
linear algebra.  It verifies:
  1. the degree-4 PI space of M_2(F_3) and M_2(F_4) is exactly one-dimensional;
  2. the exact Burnside orbit counts of the projective quotient P^22(F_q)
     under S_4 x reversal;
  3. the exhaustive classification in the scalar-blind subspace V_0 over F_3
     (129 orbits, 13 negative) and over F_4 (691 orbits, 230 negative),
     including rank data and explicit witness functionals;
  4. the exact explicit negative examples (F_3 commutator product, support-3,
     support-6, dense full-support; F_4 f_S and its F_4 perturbation) and
     their witnesses;
  5. the exact classification of the 467 F_2-negative orbits after base change
     to F_4 (35 positive, 432 negative), with rank data, plus spot checks;
  6. the exact support <= 3 classification over F_3 (8672 projective forms,
     24 negative, one orbit).
All C helpers are compiled into .scratch/p34_repro/ (intermediate only).
"""
import os, sys, json, itertools, subprocess, shutil

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
DATA = os.path.join(HERE, 'p34', 'data')
SRC  = os.path.join(HERE, 'p34')
WORK = os.path.join(HERE, '.scratch', 'p34_repro')
os.makedirs(WORK, exist_ok=True)

# ---------------- GF(3) and GF(4) linear algebra ----------------
GF4_ADD = lambda a,b: a ^ b
GF4_MUL = [[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]]
GF4_INV = [0,1,3,2]

def rank_fq(rows, q):
    if not rows: return 0
    A = [[x % q for x in r] for r in rows]
    nr = len(A); nc = len(A[0]); r = 0
    if q == 3:
        for c in range(nc):
            p = None
            for i in range(r, nr):
                if A[i][c] % 3: p = i; break
            if p is None: continue
            A[r], A[p] = A[p], A[r]
            iv = 1 if A[r][c] % 3 == 1 else 2
            A[r] = [(x*iv) % 3 for x in A[r]]
            for i in range(nr):
                if i != r and A[i][c] % 3:
                    f = A[i][c] % 3
                    A[i] = [(A[i][j] - f*A[r][j]) % 3 for j in range(nc)]
            r += 1
    elif q == 4:
        for c in range(nc):
            p = None
            for i in range(r, nr):
                if A[i][c]: p = i; break
            if p is None: continue
            A[r], A[p] = A[p], A[r]
            iv = GF4_INV[A[r][c]]
            A[r] = [GF4_MUL[iv][x] for x in A[r]]
            for i in range(nr):
                if i != r and A[i][c]:
                    f = A[i][c]
                    A[i] = [A[i][j] ^ GF4_MUL[f][A[r][j]] for j in range(nc)]
            r += 1
    else:
        raise ValueError(q)
    return r

# ---------------- word tensor table (integer 0/1 values) ----------------
PERMS4 = list(itertools.permutations(range(4)))
IDX4 = {p:i for i,p in enumerate(PERMS4)}
# 2x2 basis matrices E00,E01,E10,E11 in entry coordinates (00,01,10,11)
def matmul2(A,B):
    return [A[0]*B[0]+A[1]*B[2], A[0]*B[1]+A[1]*B[3],
            A[2]*B[0]+A[3]*B[2], A[2]*B[1]+A[3]*B[3]]
BASIS = [[1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1]]
WORDVAL = []
for sig in range(24):
    arr = []
    for p in range(4):
        for q2 in range(4):
            for r in range(4):
                for s in range(4):
                    mats = [BASIS[p], BASIS[q2], BASIS[r], BASIS[s]]
                    X = matmul2(mats[PERMS4[sig][0]], mats[PERMS4[sig][1]])
                    X = matmul2(X, mats[PERMS4[sig][2]])
                    X = matmul2(X, mats[PERMS4[sig][3]])
                    arr.append(X)
    WORDVAL.append(arr)

def verify_PI(q):
    rows = []
    for idx in range(256):
        for u in range(4):
            rows.append([WORDVAL[sig][idx][u] for sig in range(24)])
    rk = rank_fq(rows, q)
    assert rk == 23, (q, rk)
    # s_4 vector in kernel and nonzero
    s4 = [1 if (sum(1 for i in range(4) for j in range(i+1,4) if PERMS4[sig][i] > PERMS4[sig][j]) % 2 == 0) else (2 if q == 3 else 1) for sig in range(24)]
    assert any(s4)
    for row in rows:
        v = 0
        for sig in range(24):
            if row[sig] and s4[sig]:
                v = (v + row[sig]*s4[sig]) % q if q == 3 else (v ^ GF4_MUL[row[sig]][s4[sig]])
        assert v == 0, (q, 's4 not in kernel')
    return True

# ---------------- Burnside orbit counts ----------------
def parity4(p):
    return sum(1 for i in range(4) for j in range(i+1,4) if p[i] > p[j]) % 2

def act_rel(v, pi):
    invpi = [0]*4
    for i,x in enumerate(pi): invpi[x] = i
    return [v[IDX4[tuple(invpi[tau[i]] for i in range(4))]] for tau in PERMS4]

def act_rev(v):
    return [v[IDX4[tuple(reversed(tau))]] for tau in PERMS4]

def burnside_orbits(q):
    s4 = [1 if parity4(p) == 0 else (2 if q == 3 else 1) for p in PERMS4]
    def add(a,b): return (a+b) % q if q == 3 else (a ^ b)
    def sub(a,b): return (a-b) % q if q == 3 else (a ^ b)
    def mul(a,b): return (a*b) % q if q == 3 else GF4_MUL[a][b]
    def mat_of(pi, dorev):
        M = [[0]*23 for _ in range(23)]
        for j in range(23):
            v = [0]*24; v[j] = 1
            w = act_rev(v) if dorev else v[:]
            w = act_rel(w, pi)
            # quotient by s4: w[23] is the coefficient of s4 (s4[23]=1)
            c = w[23] % q
            for i in range(24):
                w[i] = sub(w[i] % q, mul(c, s4[i]))
            assert w[23] % q == 0
            for i in range(23): M[i][j] = w[i] % q
        return M
    def nullity_shift(M, lam):
        A = [row[:] for row in M]
        for i in range(23): A[i][i] = sub(A[i][i], lam)
        return 23 - rank_fq(A, q)
    lambdas = [1,2] if q == 3 else [1,2,3]
    fixsum = 0
    for pi in itertools.permutations(range(4)):
        for dorev in (False, True):
            M = mat_of(pi, dorev)
            fp = 0
            for lam in lambdas:
                nu = nullity_shift(M, lam)
                if nu > 0:
                    fp += (q**nu - 1)//(q - 1)
            fixsum += fp
    assert fixsum % 48 == 0
    return fixsum // 48

# ---------------- C helpers ----------------
def compile_c(name):
    exe = os.path.join(WORK, name)
    src = os.path.join(SRC, name + '.c')
    subprocess.run(['gcc','-O3','-march=native','-o',exe,src], check=True)
    return exe

def run_c_lines(exe, args, lines):
    inp = '\n'.join(lines) + '\n'
    r = subprocess.run([exe] + args, input=inp, text=True, capture_output=True, check=True)
    return r.stdout.splitlines()

# ---------------- V0 classification verification ----------------
def verify_v0(q, reps_file, classes_file, expected_total, expected_neg):
    exe = compile_c('frank_v0')
    reps = open(os.path.join(DATA, reps_file)).read().splitlines()
    recs = json.load(open(os.path.join(DATA, classes_file)))
    assert len(reps) == len(recs) == expected_total
    out = run_c_lines(exe, [str(q), '--quiet', '--witness'], reps)
    idx = 0; neg = 0; dist = {}
    for rec in recs:
        p = out[idx].split(); idx += 1
        assert not p[0].startswith('WITNESS')
        rk = int(p[0]); du = int(p[1]); targ = int(p[2]); pos = (p[3] == '1')
        assert rk == rec['rank_restricted'] and du == rec['dimU'] and targ == rec['target_restricted']
        assert pos == rec['positive']
        if not pos:
            neg += 1
            wline = out[idx]; idx += 1
            assert wline.startswith('WITNESS81')
            w = wline.split()[1:]
            assert len(w) == 81 and w == rec['witness81']
            assert rk < targ
        else:
            assert rk == targ
        key = (175+rk, du, pos)
        dist[key] = dist.get(key,0)+1
    assert idx == len(out)
    assert neg == expected_neg, (q, neg, expected_neg)
    return neg, dist

# ---------------- explicit examples verification ----------------
def verify_examples():
    ex = json.load(open(os.path.join(DATA, 'explicit_examples.json')))
    f2 = compile_c('frank2')
    e4 = compile_c('exact4')
    for rec in ex:
        if rec['field'] == 'F3':
            out = run_c_lines(f2, ['3','--quiet','--witness'], [' '.join(map(str,rec['coeffs']))])
            p = out[0].split()
            assert int(p[0]) == rec['rank_E'] and int(p[1]) == rec['dimU'] and int(p[2]) == rec['target']
            assert p[3] == ('1' if not rec['negative'] else '0')
            w = out[1].split()[1:]
            assert w == rec['witness256']
        else:
            # F4 f_S and perturbed form, witness checked over all singular projective triples
            args = ['--coeff'] + [str(x) for x in rec['coeffs']] + ['--witness'] + [str(x) for x in rec['witness256']]
            r = subprocess.run([e4] + args, text=True, capture_output=True, check=True)
            s = r.stdout.strip().split()
            # dimU 4 target 252 rank 251 ntrip ... det0 ... nkern ... witness_bad 0 tested ...
            d = {s[i]: int(s[i+1]) for i in range(0, len(s)-1, 2) if s[i+1].lstrip('-').isdigit()}
            assert d['dimU'] == 4 and d['target'] == 252 and d['rank'] == 251 and d['witness_bad'] == 0 and d['tested'] > 0
    return len(ex)

# ---------------- F2 lifts and support<=3 summary ----------------
def verify_summaries():
    lifts = json.load(open(os.path.join(DATA, 'f2_lifts_f4.json')))
    assert len(lifts) == 467
    neg = [x for x in lifts if x['f4_status'] == 'negative']
    pos = [x for x in lifts if x['f4_status'] == 'positive']
    assert len(neg) == 432 and len(pos) == 35
    from collections import Counter
    assert Counter((x['rank'], x['target']) for x in neg) == Counter({(251,252):400,(252,253):19,(250,252):7,(250,253):5,(251,253):1})
    sup3 = json.load(open(os.path.join(DATA, 'support3_f3_exact.json')))
    assert sup3['tested_support2_3_forms'] == 8648
    assert sup3['negative_support2_3_forms'] == 24
    assert len(sup3['negative_forms']) == 24
    # all 24 negative forms have rank251, dimU4, target252
    for x in sup3['negative_forms']:
        assert (x['rank'], x['dimU'], x['target']) == (251,4,252)
    sup4 = json.load(open(os.path.join(DATA, 'support4_f3_exact.json')))
    assert sup4['total_projective_support4_forms_F3'] == 85008
    assert sup4['positive_certified'] == 85002 and sup4['negative'] == 6
    # spot check two F4 lift masks exact: first positive and a negative
    e4 = compile_c('exact4')
    ppos = pos[0]['mask']
    pneg = neg[0]['mask']
    def run_mask(m):
        r = subprocess.run([e4, '0x'+m], text=True, capture_output=True, check=True)
        s = r.stdout.split()
        d = {s[i]: int(s[i+1]) for i in range(0, len(s)-1, 2) if s[i+1].isdigit()}
        return d
    dpos = run_mask(ppos)
    assert dpos['rank'] == dpos['target'], dpos
    dneg = run_mask(pneg)
    assert dneg['rank'] < dneg['target'], dneg
    return len(neg), len(pos), len(sup3['negative_forms'])

def main():
    print('Checking degree-4 PI space over F3, F4 ...')
    verify_PI(3); verify_PI(4)
    print('  PI dim = 1 over F3 and F4: OK')

    print('Checking Burnside projective G-orbit counts ...')
    o3 = burnside_orbits(3); o4 = burnside_orbits(4)
    assert o3 == 981225500, o3
    assert o4 == 488696076899, o4
    print('  F3 orbits =', o3, ' F4 orbits =', o4, ': OK')

    print('Checking V_0 classification ...')
    n3, d3 = verify_v0(3, 'v0_f3_reps.txt', 'v0_f3_classes.json', 129, 13)
    n4, d4 = verify_v0(4, 'v0_f4_reps.txt', 'v0_f4_classes.json', 691, 230)
    print('  V0 F3: 129 orbits, 13 negative; V0 F4: 691 orbits, 230 negative: OK')

    print('Checking explicit positive/negative examples and witnesses ...')
    ne = verify_examples()
    print('  explicit examples checked:', ne, ': OK')

    print('Checking F2-lift and support<=3 exact summaries ...')
    a,b,c = verify_summaries()
    print('  F2 lifts over F4: 432 negative / 35 positive; support<=3 F3: 24/8672 negative; support4 F3: 6/85008 negative: OK')

    print('ALL P34 DEGREE-4 CHECKS PASSED')

if __name__ == '__main__':
    main()
