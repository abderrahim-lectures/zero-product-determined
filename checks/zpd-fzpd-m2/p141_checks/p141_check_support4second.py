#!/usr/bin/env python3
"""Independent exact checker for certificate_071623.json.

This repeats the coded arithmetic rather than importing the generator.  It is
only a data sanity check; the kernel proof is in Support4Second*.lean.
"""
import itertools
import json
from pathlib import Path

CERT = Path(__file__).resolve().parent / "p141_support4second_certificate.json"
DATA = json.loads(CERT.read_text())
PERMS = list(itertools.permutations(range(4)))
SUPPORT = [0, 7, 16, 23]


def mm(a, b):
    return [(a[0]*b[0]+a[1]*b[2]) % 3,
            (a[0]*b[1]+a[1]*b[3]) % 3,
            (a[2]*b[0]+a[3]*b[2]) % 3,
            (a[2]*b[1]+a[3]*b[3]) % 3]


def word(j, point):
    p = PERMS[j]
    out = point[p[0]]
    for s in p[1:]:
        out = mm(out, point[s])
    return out


def coeff(j):
    return 1 if j in SUPPORT else 0


def eval_vec(point):
    out = [0, 0, 0, 0]
    for j in range(24):
        if coeff(j):
            w = word(j, point)
            out = [(out[k]+w[k]) % 3 for k in range(4)]
    return out


def digits(q):
    return [(q // 64) % 4, (q // 16) % 4, (q // 4) % 4, q % 4]


def eval_terms(terms, point):
    total = 0
    for q, c in terms:
        value = 1
        for s, d in enumerate(digits(q)):
            value = value * point[s][d] % 3
        total = (total+c*value) % 3
    return total


def tensor(point):
    return [eval_terms([[q, 1]], point) for q in range(256)]


def rank(rows):
    basis = {}
    for original in rows:
        row = original[:]
        for i in range(256):
            value = row[i]
            if not value:
                continue
            if i in basis:
                b = basis[i]
                for j in range(i, 256):
                    row[j] = (row[j]-value*b[j]) % 3
            else:
                inverse = 1 if value == 1 else 2
                for j in range(i, 256):
                    row[j] = row[j]*inverse % 3
                basis[i] = row
                break
    return len(basis)


def main():
    assert DATA["support"] == SUPPORT
    common = DATA["common"]
    residual = DATA["residual"]
    ct = DATA["commonTests"]
    rt = DATA["residualTests"]
    assert len(common) == len(ct) == 242
    assert len(residual) == len(rt) == 10
    counts = dict(commonZero=0, commonDiag=0, commonTri=0,
                  residualZero=0, residualDiag=0, residualTri=0, cross=0)
    for point in common:
        for j in SUPPORT:
            assert word(j, point) == [0, 0, 0, 0]
            counts["commonZero"] += 1
    for i, point in enumerate(common):
        assert eval_terms(ct[i], point) == 1
        counts["commonDiag"] += 1
        for j in range(i):
            assert eval_terms(ct[j], point) == 0
            counts["commonTri"] += 1
    for i, point in enumerate(residual):
        assert eval_vec(point) == [0, 0, 0, 0]
        counts["residualZero"] += 1
        assert eval_terms(rt[i], point) == 1
        counts["residualDiag"] += 1
        for j in range(i):
            assert eval_terms(rt[j], point) == 0
            counts["residualTri"] += 1
        for other in common:
            assert eval_terms(rt[i], other) == 0
            counts["cross"] += 1
    common_rank = rank([tensor(p) for p in common])
    total_rank = rank([tensor(p) for p in common+residual])
    assert common_rank == 242 and total_rank == 252
    total = sum(counts.values())
    assert total == 32856, total
    print("SUPPORT-071623 EXACT DATA CHECKS PASSED")
    print("counts", counts, "total", total)
    print("common rank", common_rank, "total rank", total_rank,
          "common terms", sum(map(len, ct)), "residual terms", sum(map(len, rt)))


if __name__ == "__main__":
    main()
