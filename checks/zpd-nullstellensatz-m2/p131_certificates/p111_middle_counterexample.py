"""Exact F2 certificate: middle-level solid coverage is false, but the
middle and active graphs of the lifted P107 example are connected.

Run from .ultramath/smy5i39pj/m11:
    python3 middle_solid_counterexample.py
"""
import itertools

M = 8
T = 3
Q = M // 2
U = 5

BASE_WORDS = [
    (1,3,4,0,5,2),(1,3,4,2,0,5),(1,3,4,2,5,0),(1,3,4,5,0,2),
    (1,4,3,0,2,5),(1,4,3,0,5,2),(1,4,3,2,5,0),(1,4,3,5,0,2),
    (1,4,5,3,0,2),(1,4,5,3,2,0),(3,1,4,0,2,5),(3,1,4,2,0,5),
    (3,1,4,5,0,2),(3,1,4,5,2,0),(3,4,1,0,2,5),(3,4,1,0,5,2),
    (3,4,1,2,5,0),(3,4,1,5,2,0),(4,1,3,0,2,5),(4,1,3,2,0,5),
    (4,1,5,3,0,2),(4,1,5,3,2,0),(4,3,1,0,5,2),(4,3,1,2,0,5),
    (4,3,1,2,5,0),(4,3,1,5,0,2),
]
WORDS = [w + tail for w in BASE_WORDS for tail in ((6,7),(7,6))]
assert len(WORDS) == 52 and len(set(WORDS)) == 52


def key(w, labels):
    """The ordered-gap staircase key used in PartitionKernel."""
    retained = set(labels)
    order = tuple(x for x in w if x in retained)
    gaps = {}
    count = 0
    for x in w:
        if x in retained:
            count += 1
        else:
            gaps[x] = count
    return order, tuple(gaps[x] for x in sorted(gaps))


def is_zero(labels):
    groups = {}
    for w in WORDS:
        k = key(w, labels)
        groups[k] = groups.get(k, 0) + 1
    return all(value % 2 == 0 for value in groups.values())


def subsets(r):
    return list(itertools.combinations(range(M), r))


def label_matchings(labels):
    if not labels:
        yield ()
        return
    a, rest = labels[0], labels[1:]
    for j, b in enumerate(rest):
        for pairs in label_matchings(rest[:j] + rest[j+1:]):
            yield ((a,b),) + pairs


def all_matchings():
    for covered in itertools.combinations(range(M), 2*T):
        yield from label_matchings(covered)


def covers(pairs, r):
    return [s for s in subsets(r)
            if all(any(x in s for x in pair) for pair in pairs)]


def components(vertices, edge):
    unseen = set(vertices)
    result = []
    while unseen:
        start = next(iter(unseen))
        unseen.remove(start)
        stack = [start]
        component = []
        while stack:
            a = stack.pop()
            component.append(a)
            for b in list(unseen):
                if edge(a, b):
                    unseen.remove(b)
                    stack.append(b)
        result.append(sorted(component))
    return result


# Independent low-marginal and minimal-level checks from P107.
for r in range(T):
    assert all(is_zero(s) for s in subsets(r))
DETECTED = {r: {s for s in subsets(r) if not is_zero(s)} for r in range(M+1)}
EXPECTED_3 = sorted({tuple(sorted(t + (a,)))
    for t in ((0,1),(0,3),(1,2),(2,4),(3,5),(4,5)) for a in (6,7)})
assert sorted(DETECTED[3]) == EXPECTED_3
MATCHINGS = list(all_matchings())
assert len(MATCHINGS) == 420
assert not [p for p in MATCHINGS if all(s in DETECTED[3] for s in covers(p, 3))]

# New check: even the weaker requirement that all q-covers be detected has
# no witness.  Thus middle-level solid coverage is false as well.
MIDDLE_SOLID = [p for p in MATCHINGS
                if all(s in DETECTED[Q] for s in covers(p, Q))]
assert len(DETECTED[Q]) == 42
assert not MIDDLE_SOLID

# This is not a counterexample to connectivity.  Verify both graphs and the
# detected-subset cover used in MiddleLevel.lean.
MIDDLE_COMPONENTS = components(DETECTED[Q],
    lambda a,b: len(set(a) | set(b)) <= U)
ACTIVE_COMPONENTS = components(DETECTED[U],
    lambda a,b: tuple(sorted(set(a) & set(b))) in DETECTED[len(set(a) & set(b))])
assert list(map(len, MIDDLE_COMPONENTS)) == [42]
assert list(map(len, ACTIVE_COMPONENTS)) == [48]
assert all(any(set(t) <= set(w) for t in DETECTED[Q]) for w in DETECTED[U])

print("PASS: 52-word F2 vector; all block sums below level 3 vanish")
print("detected 3-sets:", len(DETECTED[3]))
print("detected 4-sets:", len(DETECTED[Q]))
print("label 3-matchings checked:", len(MATCHINGS))
print("minimal-level solid matchings: 0")
print("middle-level solid matchings:", len(MIDDLE_SOLID))
print("middle graph component sizes:", list(map(len, MIDDLE_COMPONENTS)))
print("active graph component sizes:", list(map(len, ACTIVE_COMPONENTS)))
print("detected-subset cover: True")
