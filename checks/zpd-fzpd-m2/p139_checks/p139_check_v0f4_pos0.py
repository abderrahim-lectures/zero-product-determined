#!/usr/bin/env python3
"""Independent exact-arithmetic check of the P139 V0/F4 representative-zero data.

This is a cross-check, not a replacement for the Lean kernel certificates.  It
parses the canonical Lean data and recomputes every coded zero, every checked
lower-triangular/diagonal dual pairing, and the four-by-four image matrix.
"""
from itertools import permutations
from pathlib import Path
import re

SOURCE = Path(__file__).resolve().parents[3] / "lean/Research/Zpd/V0F4Positive0Data.lean"
RANK_SOURCE = SOURCE.with_name("V0F4Positive0Rank.lean")
CA = ((0, 1, 2, 3), (1, 0, 3, 2), (2, 3, 0, 1), (3, 2, 1, 0))
CM = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))
WORDS = list(permutations(range(4)))


def split_top(text):
    parts, start, depth = [], 0, 0
    for i, ch in enumerate(text):
        if ch in "([":
            depth += 1
        elif ch in ")]":
            depth -= 1
        elif ch == "," and depth == 0:
            parts.append(text[start:i])
            start = i + 1
    assert depth == 0
    parts.append(text[start:])
    return [p.strip() for p in parts if p.strip()]


def parse_value(text):
    text = text.strip()
    if text.startswith("!["):
        assert text.endswith("]")
        return [parse_value(p) for p in split_top(text[2:-1])]
    if text.startswith("["):
        assert text.endswith("]")
        return [parse_value(p) for p in split_top(text[1:-1])]
    if text.startswith("("):
        assert text.endswith(")")
        return tuple(parse_value(p) for p in split_top(text[1:-1]))
    if re.fullmatch(r"\d+", text):
        return int(text)
    return text


def rhs(text, declaration, next_doc):
    start = text.index(declaration)
    start = text.index(":=", start) + 2
    end = text.index(next_doc, start)
    return parse_value(text[start:end].strip())


def add(x, y):
    return CA[x][y]


def mul(x, y):
    return CM[x][y]


def madd(x, y):
    return [add(a, b) for a, b in zip(x, y)]


def mscale(s, x):
    return [mul(s, a) for a in x]


def mmul(x, y):
    return [
        add(mul(x[0], y[0]), mul(x[1], y[2])),
        add(mul(x[0], y[1]), mul(x[1], y[3])),
        add(mul(x[2], y[0]), mul(x[3], y[2])),
        add(mul(x[2], y[1]), mul(x[3], y[3])),
    ]


def eval_terms(terms, z):
    out = [0, 0, 0, 0]
    for j, coeff in terms:
        p = WORDS[j]
        word = mmul(mmul(z[p[0]], z[p[1]]), mmul(z[p[2]], z[p[3]]))
        out = madd(mscale(coeff, word), out)
    return out


def coord(q, z):
    digits = [(q // (4 ** (3 - s))) % 4 for s in range(4)]
    return mul(mul(mul(z[0][digits[0]], z[1][digits[1]]), z[2][digits[2]]), z[3][digits[3]])


def eval_form(form, z):
    out = 0
    for q, coeff in form:
        out = add(mul(coeff, coord(q, z)), out)
    return out


def main():
    text = SOURCE.read_text()
    terms = rhs(text, "def pos0Terms", "\n\n/-- The 252 zero quadruples")
    zeros = rhs(text, "def pos0Zeros", "\n\n/-- Triangular dual forms")
    forms = rhs(text, "def pos0Forms", "\n\n/-- Explicit normalized coefficient")
    alpha = rhs(text, "def pos0Alpha", "\n\n/-- Reconstruction")
    assert len(terms) == 8
    assert len(zeros) == len(forms) == 252
    assert all(len(z) == 4 and all(len(x) == 4 for x in z) for z in zeros)
    assert len(alpha) == 24

    reconstructed = [0] * 24
    for j, coeff in terms:
        reconstructed[j] = add(reconstructed[j], coeff)
    assert reconstructed == alpha, "sparse terms do not reconstruct pos0Alpha"

    for i, z in enumerate(zeros):
        assert eval_terms(terms, z) == [0, 0, 0, 0], f"nonzero evaluation at row {i}"

    pairs = 0
    for i, z in enumerate(zeros):
        for j in range(i + 1):
            value = eval_form(forms[j], z)
            expected = 1 if i == j else 0
            assert value == expected, f"dual pairing ({j},{i}) = {value}, expected {expected}"
            pairs += 1

    rank_text = RANK_SOURCE.read_text()
    image_rhs = rank_text.split("def pos0ImageX", 1)[1].split("/-- Evaluation matrix", 1)[0]
    names = re.findall(r"mE(00|01|10|11) GF4c", image_rhs)
    assert len(names) == 16
    units = {
        "00": [1, 0, 0, 0], "01": [0, 1, 0, 0],
        "10": [0, 0, 1, 0], "11": [0, 0, 0, 1],
    }
    image_x = [[units[n] for n in names[4 * k:4 * k + 4]] for k in range(4)]
    image_matrix = [eval_terms(terms, z) for z in image_x]
    anti_diagonal = [[int(r + c == 3) for c in range(4)] for r in range(4)]
    # The row vectors are entries (00,01,10,11), exactly the columns of entryForms.
    assert image_matrix == anti_diagonal, image_matrix

    dual_terms = sum(len(f) for f in forms)
    print(
        "P139 V0/F4 representative-zero exact cross-check passed: "
        f"252 zeros, {pairs} triangular pairings, {dual_terms} dual terms, "
        "and the anti-diagonal 4x4 image matrix"
    )


if __name__ == "__main__":
    main()
