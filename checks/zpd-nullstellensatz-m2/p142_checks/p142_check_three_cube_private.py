#!/usr/bin/env python3
"""Independent exact finite checks for the three-cube position alternative."""
from itertools import combinations, combinations_with_replacement, permutations, product


def inverse(word):
    out = [0] * len(word)
    for i, label in enumerate(word):
        out[label] = i
    return out


def position_matchings(m, k, start=0, prefix=()):
    if k == 0:
        yield prefix
        return
    for i in range(start, m - 1):
        yield from position_matchings(m, k - 1, i + 2, prefix + ((i, i + 1),))


def check_dominoes():
    tested = 0
    for m in range(2, 13):
        edges = [(i, i + 1) for i in range(m - 1)]
        sets = [frozenset(e) for e in edges]
        for inds in combinations_with_replacement(range(len(edges)), 3):
            a, b, c = (sets[i] for i in inds)
            covers = (
                all(x in b or x in c for x in a),
                all(x in a or x in c for x in b),
                all(x in a or x in b for x in c),
            )
            if all(covers):
                assert a == b == c, (m, inds)
            tested += 1
    print(f"DOMINO ALTERNATIVE OK ({tested} triples, m=2..12)")


def make_cubes_q4():
    m = 8
    label_pairs = ((0, 1), (2, 3), (4, 5))
    free = (6, 7)
    supports = {}
    for positions in position_matchings(m, 3):
        occupied = {i for edge in positions for i in edge}
        remaining = sorted(set(range(m)) - occupied)
        for assigned in permutations(label_pairs):
            for flips in product((0, 1), repeat=3):
                for free_perm in permutations(free):
                    base = [None] * m
                    for (i, j), (a, b), flip in zip(positions, assigned, flips):
                        base[i], base[j] = ((b, a) if flip else (a, b))
                    for i, label in zip(remaining, free_perm):
                        base[i] = label
                    words = []
                    for bits in product((0, 1), repeat=3):
                        word = list(base)
                        for bit, (i, j) in zip(bits, positions):
                            if bit:
                                word[i], word[j] = word[j], word[i]
                        words.append(tuple(word))
                    supports.setdefault(tuple(sorted(words)), None)
    assert len(supports) == 120
    return list(supports)


def check_cubes_q4():
    cubes = make_cubes_q4()
    m = 8
    images = []
    for words in cubes:
        per_cube = []
        for label in range(m):
            mask = 0
            for word in words:
                mask |= 1 << inverse(word)[label]
            per_cube.append(mask)
        images.append(per_cube)

    def has_private(triple):
        for slot, cube in enumerate(triple):
            for label in range(m):
                others = 0
                for other_slot in range(3):
                    if other_slot != slot:
                        others |= images[triple[other_slot]][label]
                if images[cube][label] & ~others:
                    return True
        return False

    tested = 0
    for triple in combinations_with_replacement(range(len(cubes)), 3):
        if not has_private(triple):
            # This is the finite shadow of scalar collapse: all unsigned supports agree.
            assert triple[0] == triple[1] == triple[2], triple
        tested += 1
    distinct_tested = 0
    for triple in combinations(range(len(cubes)), 3):
        assert has_private(triple), triple
        distinct_tested += 1
    print(f"CUBE POSITION ALTERNATIVE OK (q=4, {len(cubes)} supports; "
          f"{tested} all triples; {distinct_tested} distinct triples)")


if __name__ == "__main__":
    check_dominoes()
    check_cubes_q4()
    print("M4 THREE-CUBE FINITE CHECKS OK")
