#!/usr/bin/env python3
"""Independent exact bitmask checks for TargetFourStratum.lean."""
from itertools import combinations

U = frozenset(range(10))
A = frozenset((0, 1, 2, 3))
C = frozenset((0, 4, 5, 6))
R = U - (A | C)
FOUR = [frozenset(x) for x in combinations(range(10), 4)]
FIVE = [frozenset(x) for x in combinations(range(10), 5)]

def geometry(B, D):
    return (B <= U - A and D <= U - C and B & D == R
            and len(C & B) == 2 and len(A & D) == 2)

def candidate(B, D, E):
    return (len(A & E) == 1 and len(C & E) == 1
            and len(E & B) == 2 and len(E & D) == 2)

geometries = [(B, D) for B in FIVE for D in FIVE if geometry(B, D)]
assert len(geometries) == 9
incidences = 0
pairs = 0
for B, D in geometries:
    candidates = [E for E in FOUR if candidate(B, D, E)]
    assert len(candidates) == 3, (B, D, candidates)
    incidences += len(candidates)
    for i, E in enumerate(candidates):
        for G in candidates[i + 1:]:
            pairs += 1
            assert len(E & G) == 3, (B, D, E, G)
assert incidences == 27 and pairs == 27

B = frozenset((4, 5, 7, 8, 9))
D = frozenset((1, 2, 7, 8, 9))
canonical = [E for E in FOUR if candidate(B, D, E)]
assert canonical == [frozenset((3, 6, 7, 8)),
                     frozenset((3, 6, 7, 9)),
                     frozenset((3, 6, 8, 9))]

# Check that the original nonzero five-set does not remove these candidates
# using only the proved unequal-scalar intersection rules.  H is the unique
# five-set complement partner satisfying those rules for each third class.
def compatible_H(E, H):
    return (H <= U - E and len(H & A) == 2 and len(H & C) == 2
            and len(H & B) <= 3 and len(H & D) <= 3)

t_counts = []
for E in canonical:
    hs = [H for H in FIVE if compatible_H(E, H)]
    assert len(hs) == 1, (E, hs)
    H = hs[0]
    counts = {}
    for case in ('mu=lambda', 'mu=nu', 'mu=other'):
        good = []
        for T in FIVE:
            if len(A & T) != 2 or len(B & T) > 3:
                continue
            if case == 'mu=lambda':
                # T and E have different scalars; T and H do too.
                ok = len(E & T) == 2 and len(H & T) <= 3
            elif case == 'mu=nu':
                # T and C have different scalars; T and D do too.
                ok = len(C & T) == 2 and len(D & T) <= 3
            else:
                ok = (len(C & T) == 2 and len(D & T) <= 3
                      and len(E & T) == 2 and len(H & T) <= 3)
            if ok:
                good.append(T)
        counts[case] = len(good)
    assert all(n > 0 for n in counts.values()), (E, counts)
    t_counts.append(counts)

print('SELF-DUAL THIRD-CLASS CHECK OK geometries=9 candidateIncidences=27 pairs=27 bad=0')
print('CANONICAL CANDIDATES', [tuple(sorted(E)) for E in canonical])
print('SET-LEVEL T SURVIVORS', t_counts)
