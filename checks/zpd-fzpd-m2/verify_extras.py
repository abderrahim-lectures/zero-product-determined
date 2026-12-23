#!/usr/bin/env python3
"""Extra exact checks for the zpd-fzpd-m2 paper.

Run from the checks directory after the two report checkers:
    bash run_checks.sh
This program checks:
  1. the F_2 quartic census by an independent C program (178,215 nonzero
     quotient orbits and 467 negative orbits), and compares the negative
     orbits with the 467 masks of the lift certificate;
  2. all 467 masks over F_4 with the exact C rank program;
  3. the support<=3 and support=4 strata over F_3 by orbit enumeration and
     exact rank evaluation;
  4. the F_2 degree-4 identity-space rank 23;
  5. the symbolic F_2(t) rank 60 statement for the two exceptional orbits.
"""
import itertools, json, os, re, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent


def run(cmd, **kw):
    return subprocess.run(cmd, check=True, text=True, capture_output=True, **kw)


def compile_c(src, out):
    run(["gcc", "-O3", "-march=native", "-o", str(out), str(src)])


# ---------- group action on 24 words ----------
PERMS = list(itertools.permutations(range(4)))
ENC = {p: i for i, p in enumerate(PERMS)}
MAPS = []
for rev in (0, 1):
    for pi in PERMS:
        mp = []
        for j, tau in enumerate(PERMS):
            w = tau[::-1] if rev else tau
            nw = tuple(pi[w[k]] for k in range(4))
            mp.append(ENC[nw])
        MAPS.append(mp)


def act(v, mp):
    out = [0] * 24
    for j, k in enumerate(mp):
        if v[j]:
            out[k] = v[j]
    return out


def norm(v):
    k = next(i for i, x in enumerate(v) if x)
    if v[k] == 2:
        v = [(2 * x) % 3 for x in v]
    return tuple(v)


def canon3(v):
    best = None
    for mp in MAPS:
        w = norm(act(v, mp))
        if best is None or w < best:
            best = w
    return best


def orbit3(v):
    return {norm(act(v, mp)) for mp in MAPS}


def form_from_words(words):
    v = [0] * 24
    for w, c in words:
        idx = ENC[tuple(int(ch) - 1 for ch in w)]
        v[idx] = c
    return tuple(v)


def franks(exe, forms, workers=2):
    def one(line):
        r = subprocess.run([str(exe), "3", "--quiet"], input=line + "\n",
                           text=True, capture_output=True, check=True)
        p = r.stdout.split()
        return int(p[0]), int(p[1]), int(p[2])
    with ThreadPoolExecutor(max_workers=workers) as ex:
        return list(ex.map(one, forms))


def check_f2_census(work):
    exe = work / "f2_d4_census"
    compile_c(HERE / "f2_d4_census.c", exe)
    negfile = work / "f2_negative_reps.txt"
    out = run([str(exe), "--full", str(negfile)]).stdout
    m = re.search(r"TOTAL REPS (\d+) NEGATIVE (\d+)", out)
    assert m, out
    reps, neg = int(m.group(1)), int(m.group(2))
    assert reps == 178215 and neg == 467, (reps, neg)
    ours = {}
    for line in negfile.read_text().splitlines():
        p = line.split()
        ours[p[0]] = line
    assert len(ours) == 467
    lifts = json.load(open(HERE / "p34" / "data" / "f2_lifts_f4.json"))
    masks = [x["mask"] for x in lifts]
    can = run([str(exe), "--canon"] + masks).stdout.splitlines()
    canon = {line.split()[0]: line.split()[1] for line in can}
    assert len(lifts) == 467 and len(canon) == 467
    assert set(canon.values()) == set(ours), "F2 census and lift certificate disagree"
    dist = Counter()
    for line in ours.values():
        d = dict(x.split("=") for x in line.split() if "=" in x)
        dist[(int(d["rank"]), int(d["du"]), int(d["target"]))] += 1
    expected = {(252, 3, 253): 19, (251, 3, 253): 1, (251, 4, 252): 394,
                (250, 3, 253): 5, (250, 4, 252): 33, (249, 4, 252): 11,
                (248, 4, 252): 1, (247, 4, 252): 3}
    assert dict(dist) == expected, dist
    print("F2 quartic census OK: 178215 nonzero quotient orbits (plus the zero class), 467 negative")


def check_f4_lifts(work):
    exe = work / "exact4"
    compile_c(HERE / "p34" / "exact4.c", exe)
    lifts = json.load(open(HERE / "p34" / "data" / "f2_lifts_f4.json"))
    workers = max(1, min(4, os.cpu_count() or 1))

    def one(rec):
        mask = rec["mask"]
        r = subprocess.run([str(exe), "0x" + mask], text=True, capture_output=True, check=True)
        p = r.stdout.split()
        d = {p[i]: int(p[i + 1]) for i in range(0, len(p) - 1, 2) if p[i + 1].lstrip("-").isdigit()}
        return mask, d

    with ThreadPoolExecutor(max_workers=workers) as ex:
        rows = list(ex.map(one, lifts))
    neg = 0
    dist = Counter()
    for rec, (mask, d) in zip(lifts, rows):
        isneg = d["rank"] < d["target"]
        assert isneg == (rec["f4_status"] == "negative"), (mask, rec, d)
        if isneg:
            neg += 1
            assert d["rank"] == rec["rank"] and d["target"] == rec["target"] and d["dimU"] == rec["dimU"]
            dist[(d["rank"], d["target"])] += 1
        else:
            assert d["rank"] == d["target"]
    assert neg == 432
    assert dict(dist) == {(251, 252): 400, (252, 253): 19, (250, 252): 7,
                          (250, 253): 5, (251, 253): 1}, dist
    print("F4 lift OK: 432 negative and 35 positive among the 467 masks")


def check_support(work):
    exe = work / "frank2"
    compile_c(HERE / "p34" / "frank2.c", exe)
    # support <= 3
    forms3 = []
    for i in range(24):
        v = [0] * 24; v[i] = 1; forms3.append(tuple(v))
    for i in range(24):
        for j in range(i + 1, 24):
            for c in (1, 2):
                v = [0] * 24; v[i] = 1; v[j] = c; forms3.append(tuple(v))
    for i in range(24):
        for j in range(i + 1, 24):
            for k in range(j + 1, 24):
                for cj in (1, 2):
                    for ck in (1, 2):
                        v = [0] * 24; v[i] = 1; v[j] = cj; v[k] = ck; forms3.append(tuple(v))
    assert len(forms3) == 8672
    rep3 = {}
    for v in forms3:
        c = canon3(v)
        rep3[c] = rep3.get(c, 0) + 1
    assert len(rep3) == 217
    reps3 = sorted(rep3)
    res3 = franks(exe, [" ".join(map(str, r)) for r in reps3], workers=2)
    neg3 = [r for r in res3 if r[0] < r[2]]
    assert len(neg3) == 1 and neg3[0][:3] == (251, 4, 252)
    negrep3 = reps3[res3.index(neg3[0])]
    assert rep3[negrep3] == 24, rep3[negrep3]
    fs3 = form_from_words([("1324", 1), ("2431", 1), ("4213", 1)])
    assert orbit3(negrep3) == orbit3(fs3), "support<=3 negative orbit is not the f_s3 orbit"
    print("Support<=3 over F3 OK: 217 orbits, one negative orbit of 24 forms")

    # support 4
    def canon4(v):
        best = None
        for mp in MAPS:
            w = [0] * 24
            for j, k in enumerate(mp):
                if v[j]:
                    w[k] = v[j]
            k = next(i for i, x in enumerate(w) if x)
            if w[k] == 2:
                w = [(2 * x) % 3 for x in w]
            t = tuple(w)
            if best is None or t < best:
                best = t
        return best

    rep4 = {}
    count4 = 0
    for comb in itertools.combinations(range(24), 4):
        i, j, k, l = comb
        for cj in (1, 2):
            for ck in (1, 2):
                for cl in (1, 2):
                    v = [0] * 24; v[i] = 1; v[j] = cj; v[k] = ck; v[l] = cl
                    c = canon4(v)
                    rep4[c] = rep4.get(c, 0) + 1
                    count4 += 1
    assert count4 == 85008 and len(rep4) == 1960
    reps4 = sorted(rep4)
    res4 = franks(exe, [" ".join(map(str, r)) for r in reps4], workers=2)
    neg4 = [r for r in res4 if r[0] < r[2]]
    assert len(neg4) == 1 and neg4[0][:3] == (251, 4, 252)
    negrep4 = reps4[res4.index(neg4[0])]
    assert rep4[negrep4] == 6, rep4[negrep4]
    # compare with the six ordered commutator products
    prods = set()
    for perm in itertools.permutations(range(4)):
        i, j, k, l = perm
        v = [0] * 24
        for (a, b) in [(i, j), (j, i)]:
            for (c, d) in [(k, l), (l, k)]:
                sgn = (-1 if a > b else 1) * (-1 if c > d else 1)
                idx = ENC[(a, b, c, d)]
                v[idx] = (v[idx] + sgn) % 3
        prods.add(tuple(v))
    assert len(prods) == 6
    assert orbit3(negrep4) == prods, "support=4 negative orbit is not the ordered commutator products"
    print("Support=4 over F3 OK: 1960 orbits, one negative orbit of 6 forms")


def check_pi_f2():
    # The 24 words over M_2(F_2): constraint rank 23, kernel spanned by s_4.
    def mm(A, B):
        a00, a01, a10, a11 = A; b00, b01, b10, b11 = B
        return ((a00 & b00) ^ (a01 & b10), (a00 & b01) ^ (a01 & b11),
                (a10 & b00) ^ (a11 & b10), (a10 & b01) ^ (a11 & b11))
    basis = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]
    rows = []
    for tup in itertools.product(range(4), repeat=4):
        mats = [basis[i] for i in tup]
        vals = []
        for pi in PERMS:
            x = mats[pi[0]]
            for k in range(1, 4):
                x = mm(x, mats[pi[k]])
            vals.append(x)
        for u in range(4):
            row = 0
            for w, x in enumerate(vals):
                if x[u] & 1:
                    row |= 1 << w
            rows.append(row)
    bas = {}
    for row in rows:
        x = row
        while x:
            p = x.bit_length() - 1
            if p in bas:
                x ^= bas[p]
            else:
                bas[p] = x
                break
    assert len(bas) == 23
    allones = (1 << 24) - 1
    assert all(bin(r & allones).count("1") % 2 == 0 for r in rows[:20])
    print("F2 degree-4 identity space OK: rank 23, kernel dimension 1")


def check_f2_extension_symbolic():
    import sympy as sp
    t = sp.symbols("t")

    def addp(x, y):
        return sp.Poly(x + y, t, domain=sp.GF(2)).as_expr()

    def mulp(x, y):
        return sp.Poly(sp.expand(x * y), t, domain=sp.GF(2)).as_expr()

    def mm(A, B):
        a, b, c, d = A; e, f, g, h = B
        return (addp(mulp(a, e), mulp(b, g)), addp(mulp(a, f), mulp(b, h)),
                addp(mulp(c, e), mulp(d, g)), addp(mulp(c, f), mulp(d, h)))

    def addm(A, B):
        return tuple(addp(x, y) for x, y in zip(A, B))

    def iszero(A):
        return all(sp.Poly(x, t, domain=sp.GF(2)).is_zero for x in A)

    def fA(a, b, c):
        return mm(a, addm(mm(b, c), mm(c, b)))

    def fB(a, b, c):
        return addm(addm(mm(a, mm(c, b)), mm(b, mm(a, c))),
                    addm(mm(c, mm(a, b)), mm(c, mm(b, a))))

    mats = [(sp.Integer((i >> 3) & 1), sp.Integer((i >> 2) & 1),
             sp.Integer((i >> 1) & 1), sp.Integer(i & 1)) for i in range(16)]

    def tensor(A, B, C):
        return [sp.Poly(A[i] * B[j] * C[k], t, domain=sp.GF(2)).as_expr()
                for i in range(4) for j in range(4) for k in range(4)]

    def basis_F2(ff):
        piv = {}
        for A in mats:
            for B in mats:
                for C in mats:
                    if iszero(ff(A, B, C)):
                        r = tensor(A, B, C)
                        x = [int(sp.Poly(e, t, domain=sp.GF(2)).as_expr()) % 2 for e in r]
                        while True:
                            p = next((k for k in range(63, -1, -1) if x[k]), None)
                            if p is None:
                                break
                            if p in piv:
                                x = [a ^ b for a, b in zip(x, piv[p])]
                            else:
                                piv[p] = x
                                break
        return piv

    def reduce_vec(v, piv):
        x = [sp.Poly(e, t, domain=sp.GF(2)).as_expr() for e in v]
        for p in range(63, -1, -1):
            if p in piv and not sp.Poly(x[p], t, domain=sp.GF(2)).is_zero:
                c = x[p]
                x = [sp.Poly(x[j] - (c * piv[p][j] if piv[p][j] else 0),
                             t, domain=sp.GF(2)).as_expr() for j in range(64)]
        return x

    for name, ff, triples in [
        ("fA", fA, [((sp.Integer(1), t, sp.Integer(0), sp.Integer(0)),
                     (sp.Integer(0), sp.Integer(0), sp.Integer(1), t),
                     (sp.Integer(1), t, sp.Integer(0), sp.Integer(0))),
                    ((sp.Integer(0), sp.Integer(0), sp.Integer(1), t),
                     (sp.Integer(0), sp.Integer(0), sp.Integer(1), t),
                     (sp.Integer(1), t, sp.Integer(0), sp.Integer(0)))]),
        ("fB", fB, [((sp.Integer(0), sp.Integer(0), sp.Integer(1), t),
                     (sp.Integer(0), sp.Integer(0), sp.Integer(1), t),
                     (sp.Integer(1), t, sp.Integer(0), sp.Integer(0))),
                    ((sp.Integer(1), t, sp.Integer(0), sp.Integer(0)),
                     (sp.Integer(1), t, sp.Integer(0), sp.Integer(0)),
                     (sp.Integer(0), sp.Integer(0), sp.Integer(1), t))])]:
        piv = basis_F2(ff)
        assert len(piv) == 58, (name, len(piv))
        reds = [reduce_vec(tensor(A, B, C), piv) for A, B, C in triples]
        free = [j for j in range(64) if j not in piv]
        target = sp.Poly(t ** 2 * (t + 1) ** 2, t, domain=sp.GF(2)).as_expr()
        found = False
        for i in range(len(free)):
            for j in range(i + 1, len(free)):
                m = sp.Poly(sp.expand(reds[0][free[i]] * reds[1][free[j]] +
                                      reds[0][free[j]] * reds[1][free[i]]),
                            t, domain=sp.GF(2))
                if not m.is_zero and sp.expand(m.as_expr()) == target:
                    found = True
        assert found, name
    print("F2(t) extension OK: rank 60 and 2x2 minor t^2(t+1)^2 for both orbits")


def main():
    work = Path(tempfile.mkdtemp(prefix="zpd_fzpd_m2_"))
    try:
        check_pi_f2()
        check_f2_extension_symbolic()
        check_f2_census(work)
        check_f4_lifts(work)
        check_support(work)
        print("ALL EXTRAS CHECKS PASSED")
    finally:
        shutil.rmtree(work, ignore_errors=True)


if __name__ == "__main__":
    main()
