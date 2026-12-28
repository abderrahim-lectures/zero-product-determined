#!/usr/bin/env python3
"""Independent exact verification of parity_invariant_configuration.json.

This checks the claimed vector directly through canonical before-count
staircase blocks. The configuration is a counterexample only to the proposed
 detection-only exclusion of all-minimal parity covers, not to PartitionLemma.
"""
from __future__ import annotations

import json

import p128_q5_partition_search as base
import p128_q5_prime_search as prime
import mixed_parity_invariant as inv


def main():
    with open("parity_invariant_configuration.json") as handle:
        certificate = json.load(handle)
    terms = [(s, tuple(e), tuple(w)) for s, e, w in certificate["cubes"]]
    hit = certificate["hits"][0]
    word = tuple(hit["word"])
    a = sum(1 << x for x in hit["A"])
    expected_covers = inv.parity_masks(word)
    assert [list(base.LABELS[u]) for u in expected_covers] == hit["covers"]

    alpha = base.add_cubes(terms, 2)
    assert len(alpha) == 96 and alpha[word] == 1
    words, data = base.alpha_blocks(alpha, 2)
    for u in base.SUBSETS:
        if u.bit_count() < 4:
            assert not data[u][1], ("low-margin failure", base.LABELS.get(u, u))
    det4 = {u for u in base.SUBSETS if u.bit_count() == 4 and data[u][1]}
    det5 = {u for u in base.SUBSETS if u.bit_count() == 5 and data[u][1]}
    min5 = {u for u in det5 if not any((v & u) == v for v in det4)}
    assert a in det4
    assert inv.runs(word, a)[:2] == (7, 0)

    for u in expected_covers:
        assert u in min5
        assert (a & u).bit_count() == 2
        retained = base.LABELS[u]
        key = base.block_key(retained, word)
        blocks, masses = data[u]
        # Position-cover isolation is checked at the canonical block itself:
        # the detecting block is exactly the singleton {word}.
        assert blocks[key] == [word], (base.LABELS[u], "not isolated", blocks[key])
        assert masses[key] == alpha[word] == 1

    print("PASS genuine F2 cube expansion: support=96 and LowMarginKernel at level 4")
    print("PASS detected A=(1,4,6,7), runCoverBound=7, oddGapCount=0")
    print("PASS all six canonical parity blocks are singleton detecting blocks")
    print("PASS all six parity covers are inclusion-minimal detected 5-sets")
    print("PASS A meets every parity cover in exactly two labels")
    for p in (2, 3, 5, 7):
        alpha_p = base.add_cubes(terms, p)
        rank = prime.analyze_prime(alpha_p, p)
        assert rank["nullity"] == 1
        print(f"PASS full PartitionProp system over F{p}: "
              f"support={rank['support']} equations={rank['equations']} "
              f"variables={rank['variables']} rank={rank['rank']} nullity=1")
    print("PARITY CERTIFICATE OK (no counterexample to PartitionProp/PartitionLemma)")


if __name__ == "__main__":
    main()
