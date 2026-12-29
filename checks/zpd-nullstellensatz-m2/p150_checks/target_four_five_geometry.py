from itertools import combinations

U = frozenset(range(10))
A = frozenset((0, 1, 2, 3))
B = frozenset((4, 5, 7, 8, 9))
C = frozenset((0, 4, 5, 6))
D = frozenset((1, 2, 7, 8, 9))


def third_profile(E):
    return (
        len(E) == 4
        and len(A & E) == 1
        and len(C & E) == 1
        and len(E & B) == 2
        and len(E & D) == 2
    )


def split_two(S, V):
    return len(S & V) == 2


subsets = [frozenset(s) for k in range(11) for s in combinations(sorted(U), k)]
third = [E for E in subsets if third_profile(E)]
assert len(third) == 3, third
assert A.isdisjoint(B) and C.isdisjoint(D)
assert len(A) == len(C) == 4 and len(A & C) == 1
assert len(C & B) == len(A & D) == 2
assert B & D == U - (A | C)
assert len(U - (A | C)) == 3

five_ac = [
    V for V in subsets
    if len(V) == 5 and split_two(A, V) and split_two(C, V)
]
five_all = [
    V for V in five_ac
    if all(split_two(E, V) for E in third)
]
assert len(five_ac) == 54, len(five_ac)
assert not five_all, five_all
print("canonical geometry: OK")
print(f"third profiles: {len(third)}; A/C split-two five-sets: {len(five_ac)}; saturated survivors: {len(five_all)}")
