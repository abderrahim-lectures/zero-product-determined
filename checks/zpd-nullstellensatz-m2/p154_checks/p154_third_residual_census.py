#!/usr/bin/env python3
"""Exact census for the P154 common-third-residual word conditions.

This is independent exact computation, not a Lean proof and not used by any
Lean declaration.  The odd/run functions are direct transcriptions of the
canonical oddRunCount/runCoverCost recursions, including both endpoint runs.
"""
from itertools import permutations

LABELS = tuple(range(10))
S = {
    "A": frozenset((0, 1, 2, 3)),
    "C": frozenset((0, 4, 5, 6)),
    "E": frozenset((3, 6, 7, 8)),
    "G": frozenset((3, 6, 7, 9)),
    "B": frozenset((4, 5, 7, 8, 9)),
    "D": frozenset((1, 2, 7, 8, 9)),
    "PE": frozenset((1, 2, 4, 5, 9)),
    "PG": frozenset((1, 2, 4, 5, 8)),
    "HE": frozenset((0, 3, 6, 7, 8)),
    "HG": frozenset((0, 3, 6, 7, 9)),
}
THIRD = ("E", "G", "PE", "PG", "HE", "HG")
ALL_TEN = ("A", "C", "E", "G", "B", "D", "PE", "PG", "HE", "HG")
ZERO = ("A", "C", "E", "G")
ONE = ("B", "D", "PE", "PG", "HE", "HG")


def run_and_odd(word, forced):
    """Return (runCoverCost, oddRunCount), starting with open run length 0."""
    run = odd = k = 0
    for a in word:
        if a in forced:
            odd += k % 2
            run += k // 2 + 1
            k = 0
        else:
            k += 1
    return run + k // 2, odd + k % 2


def good(word, names):
    values = {name: run_and_odd(word, S[name]) for name in names}
    for name in names:
        run, odd = values[name]
        assert 2 * run + odd == 10 + len(S[name]), (word, name, values[name])
    return values


def has_third_package(word):
    values = good(word, THIRD)
    return all(values[name][1] == (0 if name in ("E", "G") else 1)
               for name in THIRD)


def has_all_ten(word):
    values = good(word, ALL_TEN)
    return (all(values[name][1] == 0 for name in ZERO)
            and all(values[name][1] == 1 for name in ONE))


def main():
    third = full = ratio_zero = ratio_c = 0
    first = {}
    for word in permutations(LABELS):
        if not has_third_package(word):
            continue
        third += 1
        if has_all_ten(word):
            full += 1
        # Third package + C,D constraints; zero-scalar A,B are unconstrained.
        values = good(word, ("C", "D"))
        if values["C"][1] == 0 and values["D"][1] == 1:
            ratio_zero += 1
            first.setdefault("ratioZero", word)
        # Third package + A,B constraints; lamC-scalar C,D are unconstrained.
        values = good(word, ("A", "B"))
        if values["A"][1] == 0 and values["B"][1] == 1:
            ratio_c += 1
            first.setdefault("ratioC", word)
    assert third == 44928, third
    assert full == 0, full
    assert ratio_zero == 2368, ratio_zero
    assert ratio_c == 2368, ratio_c
    assert first["ratioZero"] == (1, 2, 4, 0, 6, 3, 8, 5, 9, 7)
    assert first["ratioC"] == (1, 0, 3, 2, 4, 6, 7, 8, 5, 9)
    print("permutation words checked: 3628800")
    print(f"third+four-complement package survivors: {third}")
    print(f"full ten-condition survivors: {full}")
    print(f"ratio-zero-compatible one-sided survivors: {ratio_zero}")
    print(f"ratio-lamC-compatible one-sided survivors: {ratio_c}")
    print(f"first ratio-zero witness: {first['ratioZero']}")
    print(f"first ratio-lamC witness: {first['ratioC']}")
    print("P154 EXACT THIRD-RESIDUAL CENSUS OK (external, not a Lean proof)")


if __name__ == "__main__":
    main()
