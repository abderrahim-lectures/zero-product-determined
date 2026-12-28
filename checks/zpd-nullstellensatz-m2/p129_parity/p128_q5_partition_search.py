#!/usr/bin/env python3
"""Exact F2 PartitionProp search on q=5 cube-span vectors.

For a fixed nonzero alpha, beta is restricted to the support of alpha. Every
staircase block equation is imposed for every retained set of cardinality <7.
A detected retained set receives one local scalar variable. Detected sets
determine their local scalar uniquely, so nullity greater than one produces a
genuinely non-proportional partner. All arithmetic is exact.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
from itertools import combinations, product
import json
import random
import time

M = 10
D = 7
SUBSETS = [sum(1 << x for x in c)
           for r in range(D) for c in combinations(range(M), r)]
LABELS = {u: tuple(x for x in range(M) if (u >> x) & 1) for u in SUBSETS}


def cube(edges, base):
    """Signed adjacent-transposition cube with integer coefficients."""
    out = {}
    for bits in product((0, 1), repeat=len(edges)):
        word = list(base)
        sign = 1
        for bit, edge in zip(bits, edges):
            if bit:
                word[edge], word[edge + 1] = word[edge + 1], word[edge]
                sign = -sign
        word = tuple(word)
        out[word] = out.get(word, 0) + sign
    return {w: c for w, c in out.items() if c}


def add_cubes(terms, modulus=2):
    out = defaultdict(int)
    for scalar, edges, base in terms:
        for word, coefficient in cube(edges, base).items():
            out[word] = (out[word] + scalar * coefficient) % modulus
    return {w: c for w, c in out.items() if c}


def block_key(retained, word, position=None):
    """Canonical staircase block key, including order through retained ranks."""
    if position is None:
        position = [0] * M
        for i, label in enumerate(word):
            position[label] = i
    return tuple(sum(position[u] < position[j] for u in retained)
                 for j in range(M))


def alpha_blocks(alpha, modulus=2):
    """Return (support words, per-U block words and alpha block masses)."""
    words = sorted(alpha)
    positions = []
    for word in words:
        position = [0] * M
        for i, label in enumerate(word):
            position[label] = i
        positions.append(position)
    result = {}
    for u in SUBSETS:
        retained = LABELS[u]
        blocks = defaultdict(list)
        masses = defaultdict(int)
        for word, position in zip(words, positions):
            key = block_key(retained, word, position)
            blocks[key].append(word)
            masses[key] = (masses[key] + alpha[word]) % modulus
        result[u] = (dict(blocks), {k: v for k, v in masses.items() if v})
    return words, result


def partition_rows_f2(alpha, block_data=None):
    """Binary dense-bit rows for all PartitionProp equations."""
    if block_data is None:
        words, block_data = alpha_blocks(alpha, 2)
    else:
        words = sorted(alpha)
    word_index = {w: i for i, w in enumerate(words)}
    next_column = len(words)
    lam_column = {}
    for u in SUBSETS:
        if block_data[u][1]:
            lam_column[u] = next_column
            next_column += 1
    rows = []
    for u in SUBSETS:
        blocks, masses = block_data[u]
        detected = bool(masses)
        for key, block in blocks.items():
            row = 0
            for word in block:
                row ^= 1 << word_index[word]
            if detected and masses.get(key, 0):
                row ^= 1 << lam_column[u]
            if row:
                rows.append(row)
    return words, lam_column, next_column, rows


def rref_f2(rows):
    """RREF with highest-set-bit pivots; rows are equations equal to zero."""
    basis = {}
    for original in rows:
        row = original
        while row:
            pivot = row.bit_length() - 1
            if pivot in basis:
                row ^= basis[pivot]
            else:
                basis[pivot] = row
                break
    # Eliminate all non-own pivots from high to low. A pivot row has no
    # columns above its pivot, so this order leaves a genuine RREF.
    for pivot in list(basis):
        row = basis[pivot]
        for other in sorted(basis, reverse=True):
            if other != pivot and ((row >> other) & 1):
                row ^= basis[other]
        basis[pivot] = row
    return basis


def nullspace_f2(rows, nvars):
    basis = rref_f2(rows)
    pivots = set(basis)
    vectors = []
    for free in range(nvars):
        if free in pivots:
            continue
        vector = 1 << free
        for pivot, row in basis.items():
            if (row >> free) & 1:
                vector |= 1 << pivot
        assert all((vector & row).bit_count() % 2 == 0 for row in rows)
        vectors.append(vector)
    return vectors, basis


def check_solution_f2(alpha, words, lam_column, rows, solution):
    assert all((solution & row).bit_count() % 2 == 0 for row in rows)
    beta = {w: (solution >> i) & 1 for i, w in enumerate(words)}
    beta = {w: c for w, c in beta.items() if c}
    scalars = {u: (solution >> col) & 1 for u, col in lam_column.items()}
    return beta, scalars


def nonproportional_witness_f2(alpha, block_data=None):
    if block_data is None:
        _, block_data = alpha_blocks(alpha, 2)
    assert all(not block_data[u][1] for u in SUBSETS if u.bit_count() < 4)
    words, lam_column, nvars, rows = partition_rows_f2(alpha, block_data)
    assert words and all(coefficient == 1 for coefficient in alpha.values())
    # The pair (beta=alpha, every local scalar=1) must satisfy every row.
    # This catches equation-construction and elimination regressions: a
    # purported nullity zero would otherwise look like a successful check.
    alpha_solution = (1 << len(words)) - 1
    for column in lam_column.values():
        alpha_solution |= 1 << column
    assert all((alpha_solution & row).bit_count() % 2 == 0 for row in rows)
    nullity = nvars - len(rref_f2(rows))
    assert nullity >= 1
    if nullity == 1:
        return {"nullity": nullity, "equations": len(rows), "variables": nvars}
    assert lam_column, "a nonzero alpha with nullity >1 must detect some U"
    vectors, _ = nullspace_f2(rows, nvars)
    u0 = next(iter(lam_column))
    lam_bit = 1 << lam_column[u0]
    zero_lam = [v for v in vectors if not (v & lam_bit)]
    one_lam = [v for v in vectors if v & lam_bit]
    witness = next((v for v in zero_lam if v), None)
    if witness is None:
        assert len(one_lam) >= 2
        witness = one_lam[0] ^ one_lam[1]
    assert witness and not (witness & lam_bit)
    beta, scalars = check_solution_f2(alpha, words, lam_column, rows, witness)
    assert beta
    # lambda_U=0 with beta nonzero is incompatible with beta=c*alpha.
    return {"nullity": nullity, "equations": len(rows), "variables": nvars,
            "beta": [list(w) for w in sorted(beta)],
            "scalars": {str(u): c for u, c in scalars.items()},
            "separator_U": LABELS[u0]}


def all_depth_edge_sets(depth):
    return [e for e in combinations(range(M - 1), depth)
            if all(b > a + 1 for a, b in zip(e, e[1:]))]


def swap_word(base, edges):
    w = list(base)
    for e in edges:
        w[e], w[e + 1] = w[e + 1], w[e]
    return tuple(w)


def structured_cube_pool(depth=4):
    identity = tuple(range(M))
    bases = [identity, swap_word(identity, (1,)), swap_word(identity, (1, 5)),
             swap_word(identity, (0, 3, 7)), tuple(reversed(identity))]
    return [(edges, base) for base in bases
            for edges in all_depth_edge_sets(depth)]


def named_terms(name):
    identity = tuple(range(M))
    if name == "p126":
        return [(1, (0, 2, 4, 6, 8), identity),
                (1, (0, 2, 5, 7), identity),
                (1, (0, 3, 5, 7), identity)]
    if name == "p116":
        base5 = (0, 2, 1, 3, 4, 7, 5, 8, 6, 9)
        base4 = (0, 4, 1, 5, 2, 7, 3, 8, 6, 9)
        return [(1, (0, 2, 4, 6, 8), base5),
                (1, (0, 2, 4, 6), base4)]
    raise ValueError(name)


def named_example(name):
    return add_cubes(named_terms(name))


def run_named():
    for name in ("p116", "p126"):
        alpha = named_example(name)
        started = time.time()
        result = nonproportional_witness_f2(alpha)
        result.update(name=name, support=len(alpha), seconds=time.time() - started)
        print(json.dumps(result, sort_keys=True), flush=True)


def run_structured(top_seed=False):
    fixed_edges = (0, 2, 4, 6, 8) if top_seed else (0, 2, 4, 6)
    identity = tuple(range(M))
    fixed = (fixed_edges, identity)
    others = [c for c in structured_cube_pool(4) if c != fixed][::3]
    checked = 0
    started = time.time()
    for c1, c2 in combinations(others, 2):
        alpha = add_cubes([(1, *fixed), (1, *c1), (1, *c2)])
        if not alpha:
            continue
        result = nonproportional_witness_f2(alpha)
        checked += 1
        if result["nullity"] > 1:
            result.update(cubes=[fixed, c1, c2], support=len(alpha), checked=checked)
            print("COUNTEREXAMPLE " + json.dumps(result, sort_keys=True), flush=True)
            return result
        if checked % 10 == 0:
            print(f"checked={checked} support={len(alpha)} nullity={result['nullity']} "
                  f"seconds={time.time()-started:.1f}", flush=True)
    print(json.dumps({"checked": checked, "counterexamples": 0,
                      "seconds": time.time() - started}), flush=True)
    return None


def run_broad(count, cube_count):
    """Deterministic adversarial search; individual certificates are exact.

    No statistical or general claim is made from the absence of a hit.
    """
    rng = random.Random(1260502 + cube_count)
    edge_sets = all_depth_edge_sets(4) + all_depth_edge_sets(5)
    started = time.time()
    for index in range(1, count + 1):
        terms = []
        for _ in range(cube_count):
            base = list(range(M))
            rng.shuffle(base)
            edges = edge_sets[rng.randrange(len(edge_sets))]
            terms.append((1, edges, tuple(base)))
        alpha = add_cubes(terms)
        if not alpha:
            continue
        result = nonproportional_witness_f2(alpha)
        if result["nullity"] > 1:
            result.update(cubes=terms, support=len(alpha), checked=index,
                          cube_count=cube_count)
            print("COUNTEREXAMPLE " + json.dumps(result, sort_keys=True), flush=True)
            with open("broad_counterexample.json", "w") as handle:
                json.dump(result, handle, indent=2, sort_keys=True)
            return result
        if index % 100 == 0:
            print(f"checked={index}/{count} cubes={cube_count} support={len(alpha)} "
                  f"nullity={result['nullity']} seconds={time.time()-started:.1f}",
                  flush=True)
    print(json.dumps({"checked": count, "cube_count": cube_count,
                      "counterexamples": 0, "seconds": time.time() - started}),
          flush=True)
    return None


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("mode", choices=("named", "structured", "top", "broad"))
    parser.add_argument("--count", type=int, default=1000)
    parser.add_argument("--cubes", type=int, default=4)
    args = parser.parse_args()
    if args.mode == "named":
        run_named()
    elif args.mode == "broad":
        run_broad(args.count, args.cubes)
    else:
        run_structured(args.mode == "top")


if __name__ == "__main__":
    main()
