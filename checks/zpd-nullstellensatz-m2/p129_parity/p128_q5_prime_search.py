#!/usr/bin/env python3
"""Exact prime-field PartitionProp search for the q=5 cube-span examples.

This independently implements sparse Gaussian elimination over F_p. It checks
that (alpha, all local scalars=1) is in the row kernel before reporting rank.
A nullity above one yields an explicit beta and all local scalars; the chosen
witness has lambda_U=0 at a detected U and beta nonzero, hence is not a scalar
multiple of alpha. Canonical source-range support inclusion makes the support
restriction exhaustive for every actual PartitionProp partner.
"""
from __future__ import annotations

import argparse
import json
import random
import time

import p128_q5_partition_search as base


def partition_rows_prime(alpha, modulus):
    words, block_data = base.alpha_blocks(alpha, modulus)
    assert all(not block_data[u][1] for u in base.SUBSETS if u.bit_count() < 4)
    word_index = {w: i for i, w in enumerate(words)}
    next_column = len(words)
    lam_column = {}
    for u in base.SUBSETS:
        if block_data[u][1]:
            lam_column[u] = next_column
            next_column += 1
    rows = []
    for u in base.SUBSETS:
        blocks, masses = block_data[u]
        detected = bool(masses)
        for key, block in blocks.items():
            row = {word_index[w]: 1 for w in block}
            mass = masses.get(key, 0)
            if detected and mass:
                row[lam_column[u]] = (-mass) % modulus
            if row:
                rows.append(row)
    return words, lam_column, next_column, rows


def subtract_scaled(work, row, factor, modulus):
    for j, value in row.items():
        updated = (work.get(j, 0) - factor * value) % modulus
        if updated:
            work[j] = updated
        elif j in work:
            del work[j]


def rref_prime(rows, modulus):
    basis = {}
    for original in rows:
        work = {j: value % modulus for j, value in original.items()
                if value % modulus}
        while work:
            pivot = max(work)
            if pivot in basis:
                subtract_scaled(work, basis[pivot], work[pivot], modulus)
            else:
                inverse = pow(work[pivot], -1, modulus)
                basis[pivot] = {j: value * inverse % modulus
                                for j, value in work.items()}
                break
    for pivot in list(basis):
        work = basis[pivot]
        for other in sorted(basis, reverse=True):
            if other != pivot and other in work:
                subtract_scaled(work, basis[other], work[other], modulus)
        basis[pivot] = work
    return basis


def dot(row, vector, modulus):
    return sum(value * vector.get(j, 0) for j, value in row.items()) % modulus


def nullspace_prime(rows, nvars, modulus):
    basis = rref_prime(rows, modulus)
    vectors = []
    for free in range(nvars):
        if free in basis:
            continue
        vector = {free: 1}
        for pivot, row in basis.items():
            value = (-row.get(free, 0)) % modulus
            if value:
                vector[pivot] = value
        assert all(dot(row, vector, modulus) == 0 for row in rows)
        vectors.append(vector)
    return vectors


def analyze_prime(alpha, modulus):
    words, lam_column, nvars, rows = partition_rows_prime(alpha, modulus)
    assert words
    alpha_solution = {i: alpha[w] for i, w in enumerate(words)}
    for column in lam_column.values():
        alpha_solution[column] = 1
    assert all(dot(row, alpha_solution, modulus) == 0 for row in rows)
    rank = len(rref_prime(rows, modulus))
    nullity = nvars - rank
    assert nullity >= 1
    result = {"modulus": modulus, "support": len(alpha), "variables": nvars,
              "equations": len(rows), "rank": rank, "nullity": nullity}
    if nullity == 1:
        return result
    assert lam_column
    vectors = nullspace_prime(rows, nvars, modulus)
    u0 = next(iter(lam_column))
    column = lam_column[u0]
    witness = next((v for v in vectors if v and v.get(column, 0) == 0), None)
    if witness is None:
        nonzero = [v for v in vectors if v.get(column, 0)]
        assert len(nonzero) >= 2
        first = nonzero[0]
        for second in nonzero[1:]:
            factor = second[column] * pow(first[column], -1, modulus) % modulus
            candidate = {j: value % modulus for j, value in second.items()}
            subtract_scaled(candidate, first, factor, modulus)
            if candidate:
                witness = candidate
                break
    assert witness and witness.get(column, 0) == 0
    assert all(dot(row, witness, modulus) == 0 for row in rows)
    beta = {w: witness.get(i, 0) for i, w in enumerate(words)}
    beta = {w: value for w, value in beta.items() if value}
    assert beta
    result.update(beta=[[list(w), coefficient] for w, coefficient in sorted(beta.items())],
                  scalars={str(u): witness.get(column, 0)
                           for u, column in lam_column.items()},
                  separator_U=base.LABELS[u0])
    return result


def random_terms(rng, cube_count):
    edge_sets = base.all_depth_edge_sets(4) + base.all_depth_edge_sets(5)
    terms = []
    for _ in range(cube_count):
        word = list(range(base.M))
        rng.shuffle(word)
        scalar = 1 if rng.randrange(2) == 0 else -1
        terms.append((scalar, edge_sets[rng.randrange(len(edge_sets))], tuple(word)))
    return terms


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--modulus", type=int, default=3)
    parser.add_argument("--count", type=int, default=0)
    parser.add_argument("--cubes", type=int, default=4)
    args = parser.parse_args()
    p = args.modulus
    assert p in (2, 3, 5, 7)
    started = time.time()
    for name in ("p116", "p126"):
        alpha = base.add_cubes(base.named_terms(name), p)
        result = analyze_prime(alpha, p)
        result["name"] = name
        print(json.dumps(result, sort_keys=True), flush=True)
    rng = random.Random(1260502 + 100 * p + args.cubes)
    for index in range(1, args.count + 1):
        terms = random_terms(rng, args.cubes)
        alpha = base.add_cubes(terms, p)
        if not alpha:
            continue
        result = analyze_prime(alpha, p)
        if result["nullity"] > 1:
            result.update(cubes=terms, checked=index)
            print("COUNTEREXAMPLE " + json.dumps(result, sort_keys=True), flush=True)
            with open(f"prime{p}_counterexample.json", "w") as handle:
                json.dump(result, handle, indent=2, sort_keys=True)
            return
        if index % 10 == 0:
            print(f"p={p} checked={index}/{args.count} support={len(alpha)} "
                  f"nullity={result['nullity']} seconds={time.time()-started:.1f}",
                  flush=True)
    print(json.dumps({"modulus": p, "checked": args.count,
                      "counterexamples": 0, "seconds": time.time()-started}),
          flush=True)


if __name__ == "__main__":
    main()
