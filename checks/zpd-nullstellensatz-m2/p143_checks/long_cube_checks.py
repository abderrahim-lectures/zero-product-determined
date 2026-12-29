#!/usr/bin/env python3
"""Independent exact check of the four-cube higher long-lower grid.

Uses permutations as tuples mapping positions to labels and the literal
`before` vector defining `SameBlock`.  No retained-position-only proxy is used.
"""
from collections import defaultdict
from itertools import combinations

M = 12
Q = 6
EDGES = ((0, 1), (3, 4), (6, 7))
PAIRS = (frozenset((0, 1)), frozenset((3, 4)), frozenset((6, 7)))
GAP_A = frozenset((8, 9))
GAP_B = frozenset((10, 11))
ALL_PAIRS = PAIRS + (GAP_A, GAP_B)


def swap(word, i, j):
    word = list(word)
    word[i], word[j] = word[j], word[i]
    return tuple(word)


def make_base(flips):
    base = tuple(range(M))
    for i, j in flips:
        base = swap(base, i, j)
    return base


def cube_words(base):
    """The 2^3 support words and their signs in cubeVec."""
    result = []
    for mask in range(1 << len(EDGES)):
        word = base
        sign = 1
        for k, (i, j) in enumerate(EDGES):
            if (mask >> k) & 1:
                word = swap(word, i, j)
                sign = -sign
        result.append((word, sign))
    return result


def before_key(word, retained):
    """The function j |-> before U word j, encoded as one tuple."""
    position = [0] * M
    for i, label in enumerate(word):
        position[label] = i
    return tuple(sum(position[u] < position[j] for u in retained)
                 for j in range(M))


def block_sums(words, retained):
    sums = defaultdict(int)
    for word, sign in words:
        key = before_key(word, retained)
        sums[key] = (sums[key] + sign) % 2
    return sums


def detected(words, retained):
    return any(block_sums(words, retained).values())


def pair_cover(pairs, retained):
    retained = frozenset(retained)
    return all(pair & retained for pair in pairs)


def recursive_terms(competitors, retained):
    """Literal RecursivePositionTerms at the identity source base."""
    terms = list(competitors)
    for r in sorted(retained):
        terms = [positions for positions in terms if r in positions[r]]
    return terms


def main():
    identity = make_base(())
    base_a = make_base(((8, 9),))
    base_b = make_base(((10, 11),))
    base_ab = make_base(((8, 9), (10, 11)))
    bases = (identity, base_b, base_a, base_ab)
    per_cube = [cube_words(base) for base in bases]
    words = [item for cube in per_cube for item in cube]

    assert all(len(cube) == 8 for cube in per_cube)
    support = {word for word, _ in words}
    assert len(support) == 32
    for i in range(4):
        for j in range(i + 1, 4):
            assert {w for w, _ in per_cube[i]}.isdisjoint(
                {w for w, _ in per_cube[j]})

    expected_matching = frozenset(PAIRS)
    for base in bases:
        matching = frozenset(frozenset((base[i], base[j])) for i, j in EDGES)
        assert matching == expected_matching

    # The position images used by RecursivePositionTerms.
    position_images = []
    for cube in per_cube:
        images = [set() for _ in range(M)]
        for word, _ in cube:
            for r in range(M):
                images[r].add(word.index(r))
        position_images.append(images)
    competitors = position_images[1:]

    detected_sets = []
    bad_characterization = []
    bad_recursive = []
    cover_count = 0
    for card in range(M + 1):
        for retained_tuple in combinations(range(M), card):
            retained = frozenset(retained_tuple)
            det = detected(words, retained)
            cover = pair_cover(ALL_PAIRS, retained)
            if det != cover:
                bad_characterization.append(retained)
            if det:
                detected_sets.append(retained)
            if cover:
                cover_count += 1
                # Each nonidentity cube is removed at a flipped coordinate,
                # so recursive compatibility filtering ends empty.
                if recursive_terms(competitors, retained):
                    bad_recursive.append(retained)

    assert not bad_characterization, bad_characterization[:2]
    assert not bad_recursive, bad_recursive[:2]
    assert len(detected_sets) == 972
    assert cover_count == 972
    assert all(len(u) > 3 for u in detected_sets)

    detected_set = set(detected_sets)
    minimal = [u for u in detected_sets
               if not any(v < u for v in detected_set)]
    assert len(minimal) == 32
    assert {len(u) for u in minimal} == {5}
    witness = frozenset((0, 3, 6, 8, 10))
    assert witness in minimal
    assert len(witness) < Q

    # Independently check both external-edge cancellation premises.
    for card in range(M + 1):
        for retained in combinations(range(M), card):
            retained = frozenset(retained)
            if not (GAP_A & retained) or not (GAP_B & retained):
                assert not detected(words, retained)

    print("LONG CUBE EXACT CHECK OK")
    print("  support=32 (four pairwise-disjoint supports of size 8)")
    print("  retainedSets=4096 detected=972 fivePairCovers=972")
    print("  detectedTriplesOrSmaller=0 minimalDetected=32 minimalCard=5")
    print("  recursivePrivacyCovers=972 failures=0")
    print("  minimalWitness={0,3,6,8,10} q=6 shortExpansionImpossibleSince32>16")


if __name__ == "__main__":
    main()
