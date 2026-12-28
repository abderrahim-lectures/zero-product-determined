#!/usr/bin/env python3
"""Exact detection-only tests of the mixed-rank parity-cover invariant.

Given alpha in the depth-four cube span at q=5, look for a supported word
whose six parity covers are all inclusion-minimal detected five-sets and for
a detected four-set meeting every one of those covers in exactly two labels.
An unequal-scalar split-two certificate would give such a configuration once
all minimal four-sets are known to synchronize. No nonexistence claim is
inferred from finite samples.
"""
from __future__ import annotations

import argparse
import json
import random

import p128_q5_partition_search as base

FULL = (1 << base.M) - 1


def parity_masks(word):
    return [sum(1 << word[2 * i + (i < k)] for i in range(5))
            for k in range(6)]


def runs(word, retained):
    cost = retained.bit_count()
    odd = 0
    run = 0
    gaps = []
    for x in word:
        if (retained >> x) & 1:
            cost += run // 2
            odd += run % 2
            gaps.append(run)
            run = 0
        else:
            run += 1
    cost += run // 2
    odd += run % 2
    gaps.append(run)
    return cost, odd, tuple(gaps)


def detection_data(alpha, modulus=2):
    _, data = base.alpha_blocks(alpha, modulus)
    assert all(not data[u][1] for u in base.SUBSETS if u.bit_count() < 4)
    det4 = {u for u in base.SUBSETS if u.bit_count() == 4 and data[u][1]}
    det5 = {u for u in base.SUBSETS if u.bit_count() == 5 and data[u][1]}
    min5 = {u for u in det5 if not any((v & u) == v for v in det4)}
    return det4, min5


def analyze(alpha, modulus=2, stop_first=True):
    det4, min5 = detection_data(alpha, modulus)
    words_tested = 0
    hits = []
    for word in sorted(alpha):
        covers = parity_masks(word)
        if not all(u in min5 for u in covers):
            continue
        words_tested += 1
        for a in sorted(det4):
            if all((a & u).bit_count() == 2 for u in covers):
                certificate = runs(word, a)[:2] == (7, 0)
                hit = {"word": list(word), "covers": [base.LABELS[u] for u in covers],
                       "A": base.LABELS[a], "max_run_certificate": certificate}
                hits.append(hit)
                if stop_first:
                    return {"support": len(alpha), "det4": len(det4), "min5": len(min5),
                            "all_minimal_parity_words": words_tested, "hits": hits}
    return {"support": len(alpha), "det4": len(det4), "min5": len(min5),
            "all_minimal_parity_words": words_tested, "hits": hits}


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
    parser.add_argument("--count", type=int, default=0)
    parser.add_argument("--cubes", type=int, default=12)
    parser.add_argument("--modulus", type=int, default=2)
    parser.add_argument("--seed", type=int, default=1290501)
    args = parser.parse_args()
    for name in ("p116", "p126"):
        result = analyze(base.add_cubes(base.named_terms(name), args.modulus), args.modulus)
        result["name"] = name
        print(json.dumps(result, sort_keys=True), flush=True)
    rng = random.Random(args.seed + 100 * args.modulus + args.cubes)
    total_words = 0
    for index in range(1, args.count + 1):
        terms = random_terms(rng, args.cubes)
        alpha = base.add_cubes(terms, args.modulus)
        result = analyze(alpha, args.modulus)
        total_words += result["all_minimal_parity_words"]
        if result["hits"]:
            result.update(cubes=terms, checked=index)
            print("INVARIANT CONFIGURATION " + json.dumps(result, sort_keys=True), flush=True)
            with open("parity_invariant_configuration.json", "w") as handle:
                json.dump(result, handle, indent=2, sort_keys=True)
            return
        if index % 25 == 0:
            print(json.dumps({"checked": index, "all_minimal_parity_words": total_words,
                              "hits": 0}, sort_keys=True), flush=True)
    print(json.dumps({"checked": args.count, "all_minimal_parity_words": total_words,
                      "hits": 0}, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
