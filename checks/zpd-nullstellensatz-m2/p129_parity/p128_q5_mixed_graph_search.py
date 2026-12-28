#!/usr/bin/env python3
"""Exact mixed-rank short-link graph census for q=5 cube-span vectors."""
from __future__ import annotations

import argparse
from collections import defaultdict
import json
import random
import time

import p128_q5_partition_search as base


def components(vertices):
    """Components under Disjoint or union-cardinality <=6."""
    vertices = set(vertices)
    adjacency = {u: set() for u in vertices}
    listed = list(vertices)
    for i, u in enumerate(listed):
        for v in listed[i + 1:]:
            if (u & v) == 0 or (u | v).bit_count() <= 6:
                adjacency[u].add(v)
                adjacency[v].add(u)
    unseen = set(vertices)
    result = []
    while unseen:
        root = unseen.pop()
        stack = [root]
        component = []
        while stack:
            u = stack.pop()
            component.append(u)
            for v in adjacency[u] & unseen:
                unseen.remove(v)
                stack.append(v)
        result.append(component)
    return sorted(result, key=len, reverse=True)


def mixed_analysis(alpha, data=None):
    if data is None:
        _, data = base.alpha_blocks(alpha)
    assert all(not data[u][1] for u in base.SUBSETS if u.bit_count() < 4)
    det4 = {u for u in base.SUBSETS if u.bit_count() == 4 and data[u][1]}
    det5 = {u for u in base.SUBSETS if u.bit_count() == 5 and data[u][1]}
    min5 = {u for u in det5 if not any((v & u) == v for v in det4)}
    minimal = det4 | min5
    cc = components(minimal)
    return {"mixed": bool(det4 and min5), "det4": len(det4),
            "det5": len(det5), "min5": len(min5),
            "components": list(map(len, cc)),
            "minimal_vertices": sorted(minimal),
            "component_vertices": [sorted(c) for c in cc]}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--count", type=int, default=1000)
    parser.add_argument("--cubes", type=int, default=4)
    parser.add_argument("--seed", type=int, default=1260502)
    parser.add_argument("--rank", action="store_true",
                        help="also compute the full support-restricted PartitionProp nullity")
    args = parser.parse_args()
    rng = random.Random(args.seed + args.cubes)
    edge_sets = base.all_depth_edge_sets(4) + base.all_depth_edge_sets(5)
    started = time.time()
    mixed = 0
    disconnected = 0
    max_components = 0
    for index in range(1, args.count + 1):
        terms = []
        for _ in range(args.cubes):
            word = list(range(base.M))
            rng.shuffle(word)
            terms.append((1, edge_sets[rng.randrange(len(edge_sets))], tuple(word)))
        alpha = base.add_cubes(terms)
        if not alpha:
            continue
        _, data = base.alpha_blocks(alpha)
        if args.rank:
            rank_result = base.nonproportional_witness_f2(alpha, data)
            if rank_result["nullity"] > 1:
                rank_result.update(cubes=terms, support=len(alpha), checked=index)
                print("COUNTEREXAMPLE " + json.dumps(rank_result, sort_keys=True),
                      flush=True)
                with open("combined_counterexample.json", "w") as handle:
                    json.dump(rank_result, handle, indent=2, sort_keys=True)
                return
        result = mixed_analysis(alpha, data)
        if result["mixed"]:
            mixed += 1
            ncomponents = len(result["components"])
            max_components = max(max_components, ncomponents)
            if ncomponents > 1:
                disconnected += 1
                result.update(cubes=terms, support=len(alpha), checked=index)
                print("DISCONNECTED " + json.dumps(result, sort_keys=True), flush=True)
                with open("mixed_graph_disconnected.json", "w") as handle:
                    json.dump(result, handle, indent=2, sort_keys=True)
                return
        if index % 100 == 0:
            print(f"checked={index}/{args.count} mixed={mixed} "
                  f"max_components={max_components} seconds={time.time()-started:.1f}",
                  flush=True)
    print(json.dumps({"checked": args.count, "mixed": mixed,
                      "disconnected": disconnected,
                      "max_components": max_components,
                      "seconds": time.time()-started}), flush=True)


if __name__ == "__main__":
    main()
