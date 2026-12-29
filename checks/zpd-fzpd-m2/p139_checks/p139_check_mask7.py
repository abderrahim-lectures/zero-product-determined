#!/usr/bin/env python3
"""Independent exact cross-check of the P139 mask-0x7 Lean certificate data.

This is only a sanity check, not a proof dependency: the canonical Lean modules
kernel-check the same 81 zero evaluations and all 6561 inverse entries.
"""
from pathlib import Path
import itertools
import re

ROOT = Path(__file__).resolve().parents[3]
DATA = ROOT / "lean/Research/Zpd/F2UniversalCoreMask7Data.lean"
UNIVERSAL = ROOT / "lean/Research/Zpd/F2UniversalCoreData.lean"


def array(text: str, name: str) -> list[int]:
    match = re.search(r"def " + re.escape(name) + r"\s*:[^:=]+:=\s*!\[([^]]*)\]", text)
    assert match, name
    return [int(x.strip()) for x in match.group(1).split(",")]


def bits(x: int) -> list[int]:
    return [(x >> i) & 1 for i in range(4)]


def multiply(x: int, y: int) -> int:
    a, b = bits(x), bits(y)
    out = 0
    for i in range(2):
        for j in range(2):
            value = (a[2 * i] & b[j]) ^ (a[2 * i + 1] & b[2 + j])
            out |= value << (2 * i + j)
    return out


def main() -> None:
    text = DATA.read_text()
    rows_z = list(zip(*(array(text, f"coreZ{i}") for i in range(4))))
    left = array(text, "coreLeftMask")
    assert len(rows_z) == len(left) == 81
    universal_text = UNIVERSAL.read_text()
    prefix = list(zip(*(array(universal_text, f"universalZ{i}") for i in range(4))))
    assert len(prefix) == 47 and list(rows_z[:47]) == prefix

    multiplication = [[multiply(x, y) for y in range(16)] for x in range(16)]

    def word(permutation: tuple[int, ...], z: tuple[int, ...]) -> int:
        return multiplication[multiplication[multiplication[z[permutation[0]]][z[permutation[1]]]][z[permutation[2]]]][z[permutation[3]]]

    permutations = list(itertools.permutations(range(4)))

    def evaluate(z: tuple[int, ...]) -> int:
        value = 0
        for j, permutation in enumerate(permutations):
            if (0x7 >> j) & 1:
                value ^= word(permutation, z)
        return value

    assert all(evaluate(z) == 0 for z in rows_z)

    def traceless_coordinates(x: int) -> tuple[int, int, int]:
        b = bits(x)
        return b[0] ^ b[3], b[1], b[2]

    coordinates = [traceless_coordinates(x) for x in range(16)]

    def coordinate_row(z: tuple[int, ...]) -> int:
        out = 0
        for q in range(81):
            n, value = q, 1
            for slot in range(4):
                digit = n % 3
                n //= 3
                value &= coordinates[z[slot]][digit]
            out |= value << q
        return out

    coordinate_rows = [coordinate_row(z) for z in rows_z]
    for i in range(81):
        for j in range(81):
            value = 0
            for k in range(81):
                value ^= ((left[i] >> k) & 1) & ((coordinate_rows[k] >> j) & 1)
            assert value == (i == j), (i, j)
    print("P139 mask 0x7 exact cross-check passed: 81 zeros, 47 universal prefix rows, 6561 inverse entries")


if __name__ == "__main__":
    main()
