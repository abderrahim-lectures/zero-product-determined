#!/usr/bin/env python3
"""Exact certificate check for the degree-two and degree-four results of zpd-nullstellensatz-m2.

Verifies, in exact integer arithmetic, the finite data used by
lean-omm/Research/Zpd/MultilinearNullstellensatzM2Deg4.lean:
  * the 24 words `w4` and the sign vector `s4Sign` parsed from the
    module's Lean source agree with itertools.permutations(range(4))
    in lexicographic order and with permutation sign;
  * the 23 selected rows of the 24x24 matrix-unit evaluation matrix
    have 23x23 minor det = -1.
Exits 0 and prints ALL P23 CERTIFICATES VERIFIED.
"""
import itertools
import re
from fractions import Fraction
from pathlib import Path
import sympy as sp

ROOT = Path(__file__).resolve().parents[2]
LEAN_SRC = ROOT / "lean-omm" / "Research" / "Zpd" / "MultilinearNullstellensatzM2Deg4.lean"

perms = list(itertools.permutations(range(4)))
expected_w4 = [list(p) for p in perms]
expected_sign = []
for p in perms:
    inv = sum(1 for i in range(4) for j in range(i + 1, 4) if p[i] > p[j])
    expected_sign.append(-1 if inv % 2 else 1)

text = LEAN_SRC.read_text(encoding="utf-8")

m_w4 = re.search(r"def w4\s*:[^\n]*:=\s*!\[(.*?)\]", text, re.S)
assert m_w4 is not None, "w4 definition not found"
w4 = []
for entry in m_w4.group(1).split(","):
    mt = re.search(r"tr4\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)", entry)
    assert mt is not None, entry
    w4.append([int(x) for x in mt.groups()])
assert w4 == expected_w4, (w4, expected_w4)

m_sign = re.search(r"def s4Sign\s*:[^\n]*:=\s*!\[(.*?)\]", text, re.S)
assert m_sign is not None, "s4Sign definition not found"
s4sign = [int(x) for x in re.findall(r"-?\d+", m_sign.group(1))]
assert s4sign == expected_sign, (s4sign, expected_sign)

# Independent rebuild of the 24x24 matrix-unit evaluation matrix;
# verify the selected 23x23 minor.
units = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]

def mm(X, Y):
    a, b, c, d = X
    e, f, g, h = Y
    return (a*e + b*g, a*f + b*h, c*e + d*g, c*f + d*h)

rows = []
meta = []
for inds in itertools.product(range(4), repeat=4):
    M = [units[i] for i in inds]
    prods = []
    for perm in perms:
        X = M[perm[0]]
        for j in range(1, 4):
            X = mm(X, M[perm[j]])
        prods.append(X)
    for rr in range(4):
        row = [X[rr] for X in prods]
        if any(row):
            rows.append(row)
            meta.append((inds, rr))

sel = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16,
       18, 19, 20, 21, 22, 28, 29]
B = sp.Matrix([[rows[i][j] for j in range(23)] for i in sel])
det = int(B.det())
assert det == -1, det
C = B.inv()
assert all(x.is_integer for x in C), "inverse not integral"

# sign vector of s4 is in the integer kernel of all 24 evaluation rows
assert all(sum(row[j] * expected_sign[j] for j in range(24)) == 0 for row in rows)

print(f"w4/s4Sign table: OK ({len(w4)} words)")
print(f"23x23 minor det = {det}, inverse integral: OK")

# Verify the 23 Lean eval_row declarations against the selected rows of B.
entries = {0: "0 0", 1: "0 1", 2: "1 0", 3: "1 1"}
for k, i in enumerate(sel):
    mt = re.search(rf"lemma eval_row{k}\b[\s\S]*?:= by", text)
    assert mt is not None, f"eval_row{k} not found"
    block = " ".join(mt.group(0).split())
    assert f"tr4 {meta[i][0][0]} {meta[i][0][1]} {meta[i][0][2]} {meta[i][0][3]}" in block, k
    assert f") {entries[meta[i][1]]} =" in block, k
    supp = [j for j in range(24) if rows[i][j]]
    rhs = block.split("=", 1)[1]
    got = [int(x) for x in re.findall(r"g (\d+)", rhs)]
    assert got == supp, (k, got, supp)
print("23 eval_row declarations match the selected certificate rows: OK")

print("ALL P23 CERTIFICATES VERIFIED")
