#!/usr/bin/env python3
"""Exact check of the F_2 form with the core lemma that is not f-zpd.

Run from this directory:
    python3 verify_p40_core.py

It checks, with exact arithmetic over F_2:
  1. the coefficient sum of the explicit quartic form is zero;
  2. an explicit regular zero of the form;
  3. dim E_f = 250 and dim U_f = 4, so the target 252 is not reached;
  4. the projected zero tensors span V^{tensor 4} of dimension 81.

The C helpers are compiled into .scratch/p40_core/ (intermediate only).
"""
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
P40 = os.path.join(HERE, "p40")
CACHE = os.path.join(HERE, ".scratch", "p40_core")
os.makedirs(CACHE, exist_ok=True)

# Coefficient vector in lexicographic order of S_4, over F_2.
ALPHA = [0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]

PERMS = [
    (0, 1, 2, 3), (0, 1, 3, 2), (0, 2, 1, 3), (0, 2, 3, 1), (0, 3, 1, 2), (0, 3, 2, 1),
    (1, 0, 2, 3), (1, 0, 3, 2), (1, 2, 0, 3), (1, 2, 3, 0), (1, 3, 0, 2), (1, 3, 2, 0),
    (2, 0, 1, 3), (2, 0, 3, 1), (2, 1, 0, 3), (2, 1, 3, 0), (2, 3, 0, 1), (2, 3, 1, 0),
    (3, 0, 1, 2), (3, 0, 2, 1), (3, 1, 0, 2), (3, 1, 2, 0), (3, 2, 0, 1), (3, 2, 1, 0),
]


def mmul(a, b):
    return [[(a[i][0] * b[0][j] + a[i][1] * b[1][j]) % 2 for j in range(2)] for i in range(2)]


def fval(alpha, mats):
    out = [[0, 0], [0, 0]]
    for sig, perm in enumerate(PERMS):
        if alpha[sig] % 2 == 0:
            continue
        x = [row[:] for row in mats[perm[0]]]
        for k in range(1, 4):
            x = mmul(x, mats[perm[k]])
        for i in range(2):
            for j in range(2):
                out[i][j] = (out[i][j] + alpha[sig] * x[i][j]) % 2
    return out


def rank2(rows):
    m = [list(map(int, row)) for row in rows]
    r = 0
    for c in range(len(m[0])):
        piv = next((i for i in range(r, len(m)) if m[i][c] % 2), None)
        if piv is None:
            continue
        m[r], m[piv] = m[piv], m[r]
        for i in range(len(m)):
            if i != r and m[i][c] % 2:
                m[i] = [(m[i][j] - m[r][j]) % 2 for j in range(len(m[0]))]
        r += 1
    return r


def compile_c(name):
    src = os.path.join(P40, name + ".c")
    exe = os.path.join(CACHE, name)
    subprocess.run(["gcc", "-O3", "-o", exe, src], check=True)
    return exe


def main():
    assert len(ALPHA) == 24 and sum(ALPHA) % 2 == 0
    i2 = [[1, 0], [0, 1]]
    mats = [
        [[0, 0], [0, 1]],
        [[0, 1], [1, 0]],
        [[1, 0], [1, 0]],
        [[0, 1], [1, 1]],
    ]
    assert fval(ALPHA, mats) == [[0, 0], [0, 0]], "the chosen quadruple is not a zero"
    vs = []
    for i in range(4):
        m2 = [row[:] for row in mats]
        m2[i] = i2
        v = fval(ALPHA, m2)
        vs.append([v[0][0], v[0][1], v[1][0], v[1][1]])
    assert rank2(vs) == 4, "the chosen zero is not regular"

    frankp = compile_c("frankp")
    core81 = compile_c("core81")
    line = " ".join(map(str, ALPHA)) + "\n"

    out = subprocess.run([frankp, "2", "--fast", "200000"], input=line, text=True,
                         capture_output=True, check=True).stdout.splitlines()
    cols = list(map(int, out[0].split()))
    dim_e, dim_u, target, positive = cols[:4]
    assert (dim_e, dim_u, target, positive) == (250, 4, 252, 0), cols

    out = subprocess.run([core81, "2", "81"], input=line, text=True,
                         capture_output=True, check=True)
    assert "core_rank=81" in out.stdout and "OK" in out.stdout, out.stdout

    print("P40 core example: S=0, regular zero, dimE=250, dimU=4, target=252, core_rank=81")
    print("ALL P40 CORE CHECKS PASSED")


if __name__ == "__main__":
    sys.exit(main())
