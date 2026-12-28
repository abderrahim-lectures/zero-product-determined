#!/usr/bin/env python3
"""Exact F2 check for the relation-space formulation of PartitionProp.

The source is the five-cube P138 supported-minimal-connectivity example.
All arithmetic and all SameBlock keys are recomputed here; no detection graph
or abstract set-family approximation is used.
"""
from collections import defaultdict
from itertools import combinations, product

N = 10
BASE = (8, 5, 6, 2, 7, 4, 1, 3, 0, 9)
TERMS = [
    ((1, 4, 6, 8), (5, 3, 4, 6, 9, 0, 2, 8, 1, 7)),
    ((0, 2, 4, 7), BASE),
    ((0, 2, 4, 8), BASE),
    ((0, 2, 5, 7), BASE),
    ((0, 2, 5, 8), BASE),
]


def cube(edges, base):
    out = defaultdict(int)
    for bits in product((0, 1), repeat=len(edges)):
        word = list(base)
        for bit, edge in zip(bits, edges):
            if bit:
                word[edge], word[edge + 1] = word[edge + 1], word[edge]
        out[tuple(word)] ^= 1
    return {word: value for word, value in out.items() if value}


def retained(mask):
    return tuple(x for x in range(N) if (mask >> x) & 1)


def block_key(mask, word):
    """Literal SameBlock key: retained order and every outside gap."""
    pos = [0] * N
    for i, x in enumerate(word):
        pos[x] = i
    keep = retained(mask)
    order = tuple(x for x in word if (mask >> x) & 1)
    gaps = tuple(sum(pos[u] < pos[j] for u in keep)
                 for j in range(N) if not ((mask >> j) & 1))
    return order, gaps


def blocks(alpha, mask):
    result = defaultdict(list)
    for word in alpha:
        result[block_key(mask, word)].append(word)
    return list(result.values())


def relation_rows(alpha):
    """Return cross-multiplication relation rows on target coefficients.

    For source block sums A_i, target block sums must span the same line.
    Each returned bitset is one row R with sum_i R_i beta_i = 0 over F2.
    """
    words = list(alpha)
    index = {word: i for i, word in enumerate(words)}
    rows = []
    for card in range(7):
        for labels in combinations(range(N), card):
            mask = sum(1 << x for x in labels)
            bs = blocks(alpha, mask)
            masses = [sum(alpha[w] for w in block) & 1 for block in bs]
            masks = [sum(1 << index[w] for w in block) for block in bs]
            nonzero = [i for i, value in enumerate(masses) if value]
            if not nonzero:
                # Zero source blocks are zero target blocks.
                rows.extend(masks)
                continue
            pivot = nonzero[0]
            for i, row in enumerate(masks):
                if i == pivot:
                    continue
                # A_p B_i - A_i B_p = 0; all arithmetic is in F2.
                relation = row ^ (masks[pivot] if masses[i] else 0)
                if relation:
                    rows.append(relation)
    return rows


def binary_rank(rows):
    pivots = {}
    for row in rows:
        while row:
            col = (row & -row).bit_length() - 1
            if col in pivots:
                row ^= pivots[col]
            else:
                pivots[col] = row
                break
    return len(pivots)


def main():
    alpha = defaultdict(int)
    for edges, base in TERMS:
        for word, value in cube(edges, base).items():
            alpha[word] ^= value
    alpha = {word: value for word, value in alpha.items() if value}
    assert len(alpha) == 32

    # Independent LowMarginKernel 4 check: every block sum below depth four
    # vanishes, not merely every detection predicate.
    lower_blocks = 0
    for card in range(4):
        for labels in combinations(range(N), card):
            mask = sum(1 << x for x in labels)
            for block in blocks(alpha, mask):
                assert sum(alpha[w] for w in block) & 1 == 0
                lower_blocks += 1

    rows = relation_rows(alpha)
    rank = binary_rank(rows)
    assert rank == 31
    # Every row is itself a zero source relation, a useful independent guard
    # against generating target-only equations.
    for row in rows:
        assert row.bit_count() & 1 == 0
    print("P138 EXACT RELATION CHECK OK")
    print(f"field=F2 support=32 lower_blocks_checked={lower_blocks}")
    print(f"relation_rows={len(rows)} rank={rank} target_nullity={32-rank}")
    print("Conclusion: this source admits only its scalar line as PartitionProp targets;")
    print("no non-proportional pair or normalized counterexample is obtained.")


if __name__ == "__main__":
    main()
