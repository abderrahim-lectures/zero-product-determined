#!/usr/bin/env python3
"""Exact counterexample to the un-submitted 0x52753 output-rank certificate.

This mirrors `F2V0CertCore.evalVec2`: 24 lexicographically ordered permutation
words, packed row-major 2x2 matrices, and arithmetic modulo two.  It is an
arithmetic audit only, not a Lean proof or a claim about all inputs.
"""
import itertools

PERMS = list(itertools.permutations(range(4)))
E00 = [1, 0, 0, 0]
E01 = [0, 1, 0, 0]
E10 = [0, 0, 1, 0]


def mm(a, b):
    """Row-major 2x2 matrix product modulo two."""
    return [
        (a[0] * b[0] + a[1] * b[2]) % 2,
        (a[0] * b[1] + a[1] * b[3]) % 2,
        (a[2] * b[0] + a[3] * b[2]) % 2,
        (a[2] * b[1] + a[3] * b[3]) % 2,
    ]


def eval_vec2(mask, x):
    """Evaluate the packed binary quartic on four packed matrices."""
    out = [0, 0, 0, 0]
    for j, p in enumerate(PERMS):
        if (mask >> j) & 1:
            w = mm(mm(mm(x[p[0]], x[p[1]]), x[p[2]]), x[p[3]])
            out = [(out[r] + w[r]) % 2 for r in range(4)]
    return out


def image_vec(n):
    """The final module's row-major code conversion."""
    return [n % 2, (n // 2) % 2, (n // 4) % 2, (n // 8) % 2]


# Sanity-check the evaluator on E00*E01*E10*E00 = E00.
assert eval_vec2(1, [E00, E01, E10, E00]) == E00

rows = [eval_vec2(0x52753, [image_vec(code) for _ in range(4)])
        for code in [18568, 10376, 9352, 17032]]
print("Evaluation rows for the four proposed rank witnesses:")
for row in rows:
    print(row)
assert rows == [[0, 0, 0, 0]] * 4
print("The proposed evaluation matrix is zero; imageInv is not a left inverse.")
